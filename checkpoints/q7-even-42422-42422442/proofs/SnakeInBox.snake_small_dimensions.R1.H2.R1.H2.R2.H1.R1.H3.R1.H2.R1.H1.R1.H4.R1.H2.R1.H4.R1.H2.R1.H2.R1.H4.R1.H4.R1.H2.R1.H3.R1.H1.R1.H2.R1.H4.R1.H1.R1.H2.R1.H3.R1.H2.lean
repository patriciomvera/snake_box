import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s29534 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424567) (lf 57349) (lf 57349)) (node (lf 12685025453) (lf 9298275989428408090648) (lf 12685025453) (lf 12685025453)) (node (lf 128107668971721) (lf 828750301493657608) (lf 128107668971721) (lf 128107668971721)) (lf 16175145161)) (node (node (lf 13490135177) (lf 3178857) (lf 13490135177) (lf 13490135177)) (node (lf 12684927125) (lf 1117024657037197358) (lf 12684927125) (lf 12684927125)) (node (lf 132505178579145) (lf 1153024868632461332) (lf 132505178579145) (lf 132505178579145)) (lf 1657386792662138928)) (node (node (lf 10268893331) (lf 138549404860462) (lf 10268893331) (lf 10268893331)) (node (lf 67624059232299) (lf 8265096213702441074752) (lf 67624059232299) (lf 67624059232299)) (node (lf 9150593986187708924056) (lf 1071984265401319528) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 7986798647)) (node (node (lf 1315106069256880132) (lf 1080987068958376032) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 141300197744825) (lf 114358336872456) (lf 141300197744825) (lf 141300197744825)) (node (lf 1990851) (lf 1153029269094957112) (lf 1990851) (lf 1990851)) (lf 141303956119745))) (node (node (node (lf 1335431) (lf 3547567) (lf 1335431) (lf 1335431)) (node (lf 25841409253391) (lf 954865387127341114) (lf 25841409253391) (lf 25841409253391)) (node (lf 13893197963) (lf 936846588155150344) (lf 13893197963) (lf 13893197963)) (lf 16040943787)) (node (node (lf 1679533) (lf 3482023) (lf 1679533) (lf 1679533)) (node (lf 34638307581975) (lf 105565330604086) (lf 34638307581975) (lf 34638307581975)) (node (lf 102762974726248130400632900) (lf 1071947981517602854) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 141303419347121)) (node (node (lf 84628054252196339615170568) (lf 1080966176089964602) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 173727132655674) (lf 9150593976835685220424) (lf 173727132655674) (lf 173727132655674)) (node (lf 6510321741) (lf 140751448342564) (lf 6510321741) (lf 6510321741)) (lf 141303956299961)) (node (node (lf 11879637157) (lf 819749700382408728) (lf 11879637157) (lf 11879637157)) (node (lf 1614019) (lf 134154579869812) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 1153049060572987452) (lf 15638241477) (lf 15638241477)) (lf 3449251))) (node (node (node (lf 11074084997) (lf 3539277) (lf 11074084997) (lf 11074084997)) (node (lf 16174686381) (lf 1080987067414872160) (lf 16174686381) (lf 16174686381)) (node (lf 14027432133) (lf 9002893888271801679880) (lf 14027432133) (lf 14027432133)) (lf 139104396091565)) (node (node (lf 18254004232) (lf 3219847) (lf 18254004232) (lf 18254004232)) (node (lf 9076653869361651925142) (lf 9298167919530025418806) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777875) (lf 1062946279820984368) (lf 1777875) (lf 1777875)) (lf 16577880243)) (node (node (lf 1810581) (lf 1135014321366990912) (lf 1810581) (lf 1810581)) (node (lf 12953559213) (lf 138552156323916) (lf 12953559213) (lf 12953559213)) (node (lf 778319) (lf 8707709972986590625834) (lf 778319) (lf 778319)) (lf 16980598971)) (node (node (lf 15637881009) (lf 7822239225953552613400) (lf 15637881009) (lf 15637881009)) (node (lf 8412634141899923931268) (lf 116012436766762) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6912794663) (lf 1071984268622545000) (lf 6912794663) (lf 6912794663)) (lf 3293461))) (node (node (node (lf 13355786375) (lf 3473755) (lf 13355786375) (lf 13355786375)) (node (lf 8929061901273685835922) (lf 927847081589604398) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 131405666967695) (lf 140748226936846) (lf 131405666967695) (lf 131405666967695)) (lf 13503516619794991923246)) (node (node (lf 10268876947) (lf 1135014318682636312) (lf 10268876947) (lf 10268876947)) (node (lf 136901614297241) (lf 9298113878533520130106) (lf 136901614297241) (lf 136901614297241)) (node (lf 6510288969) (lf 882808891795603516) (lf 6510288969) (lf 6510288969)) (lf 139104664576213)) (node (node (lf 12953329817) (lf 1135019267223158860) (lf 12953329817) (lf 12953329817)) (node (lf 12819325111) (lf 9298276029010826690656) (lf 12819325111) (lf 12819325111)) (node (lf 876647) (lf 1153029268558086192) (lf 876647) (lf 876647)) (lf 139105067245805)) (node (node (lf 102815948431499) (lf 9298077831044803428376) (lf 102815948431499) (lf 102815948431499)) (node (lf 57729259986953) (lf 1071972722408276028) (lf 57729259986953) (lf 57729259986953)) (lf 13282160193960349040712) (lf 3309863)))) (node (node (node (node (lf 155655) (lf 3178813) (lf 155655) (lf 155655)) (node (lf 8707709976289488486564) (lf 105564659515438) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7969930299079227113608) (lf 140748226887688) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 7449976939)) (node (node (lf 2885902347) (lf 3309929) (lf 2885902347) (lf 2885902347)) (node (lf 1098981675520901284) (lf 16912449582) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 1080978823360118984) (lf 1153049057888632852) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 132507192107217)) (node (node (lf 1237139) (lf 878307492667850806) (lf 1237139) (lf 1237139)) (node (lf 103916399648939) (lf 9150593972437638709312) (lf 103916399648939) (lf 103916399648939)) (node (lf 680011) (lf 140753461575790) (lf 680011) (lf 680011)) (lf 16577880247)) (node (node (lf 15369347237) (lf 15033983072) (lf 15369347237) (lf 15369347237)) (node (lf 141300197728441) (lf 950362884998135822) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315726437) (lf 1153051259327840312) (lf 7315726437) (lf 7315726437)) (lf 1157563659344150720))) (node (node (node (lf 1597579) (lf 3260741) (lf 1597579) (lf 1597579)) (node (lf 61026049810447) (lf 1080969475228827712) (lf 61026049810447) (lf 61026049810447)) (node (lf 59929625468997) (lf 936849886690082824) (lf 59929625468997) (lf 59929625468997)) (lf 68727060930661)) (node (node (lf 5301723147) (lf 3195253) (lf 5301723147) (lf 5301723147)) (node (lf 105015777091763) (lf 109963377180726) (lf 105015777091763) (lf 105015777091763)) (node (lf 134704470204565) (lf 828755800662409258) (lf 134704470204565) (lf 134704470204565)) (lf 132506789224625)) (node (node (lf 119309428007049) (lf 1135014320964337722) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953559227) (lf 136352864600136) (lf 12953559227) (lf 12953559227)) (node (lf 8389369933) (lf 1153055656032239652) (lf 8389369933) (lf 8389369933)) (lf 141303956054201)) (node (node (lf 12416589991) (lf 1116987275789402136) (lf 12416589991) (lf 12416589991)) (node (lf 46734412161093) (lf 950362886474530852) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676901) (lf 1153052359107919932) (lf 15906676901) (lf 15906676901)) (lf 3383707))) (node (node (node (lf 1613957) (lf 3375445) (lf 1613957) (lf 1613957)) (node (lf 1466419) (lf 16107536496) (lf 1466419) (lf 1466419)) (node (lf 15906480325) (lf 1071971069651173384) (lf 15906480325) (lf 15906480325)) (lf 9298240007368016167116)) (node (node (lf 3422724115) (lf 3441021) (lf 3422724115) (lf 3422724115)) (node (lf 35737953558553) (lf 136351656640566) (lf 35737953558553) (lf 35737953558553)) (node (lf 1728711) (lf 855781796473192498) (lf 1728711) (lf 1728711)) (lf 66528306159701)) (node (node (lf 12819112079) (lf 13087801408) (lf 12819112079) (lf 12819112079)) (node (lf 16980091053) (lf 123159127523406) (lf 16980091053) (lf 16980091053)) (node (lf 1585320401457348696) (lf 1062963872678117418) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 2072701)) (node (node (lf 1044936280432230564) (lf 100065759117336) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 5302198343) (lf 1098994318964588586) (lf 5302198343) (lf 5302198343)) (node (lf 15638257831) (lf 140753461969006) (lf 15638257831) (lf 15638257831)) (lf 3473689))) (node (node (node (lf 13356032135) (lf 3408225) (lf 13356032135) (lf 13356032135)) (node (lf 16443187379) (lf 1135012667535654958) (lf 16443187379) (lf 16443187379)) (node (lf 1071971074416656582) (lf 1153019370671587342) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 131957436268774)) (node (node (lf 1253525) (lf 13087473688) (lf 1253525) (lf 1253525)) (node (lf 1515673) (lf 9298276008120105762874) (lf 1515673) (lf 1515673)) (node (lf 5973286937) (lf 114361961283646) (lf 5973286937) (lf 5973286937)) (lf 139104933028053)) (node (node (lf 319523) (lf 13690830915) (lf 319523) (lf 319523)) (node (lf 35738356260913) (lf 138554572243056) (lf 35738356260913) (lf 35738356260913)) (node (lf 1892581) (lf 140751448440880) (lf 1892581) (lf 1892581)) (lf 9445872513900345000124)) (node (node (lf 1053936882281627786) (lf 113259898847256) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 12101460469257547055112) (lf 140751649931332) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 132506789404873) (lf 3244331)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162431) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 61026184060971) (lf 131952938975278) (lf 61026184060971) (lf 61026184060971)) (node (lf 8560262142083443753096) (lf 6789149491433807593480) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 7449960491)) (node (node (lf 1663115) (lf 3244397) (lf 1663115) (lf 1663115)) (node (lf 1098981675520786580) (lf 9150422830154240180278) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 1728595) (lf 846766900637040676) (lf 1728595) (lf 1728595)) (lf 132507192074417)) (node (node (lf 12282159239) (lf 1116999922186387510) (lf 12282159239) (lf 12282159239)) (node (lf 138001528610987) (lf 136352327729216) (lf 138001528610987) (lf 138001528610987)) (node (lf 1810635) (lf 6789194542823244169252) (lf 1810635) (lf 1810635)) (lf 66528306077753)) (node (node (lf 10847144912193109418018) (lf 1135039060579942512) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 141300197695665) (lf 116009483894820) (lf 141300197695665) (lf 141300197695665)) (node (lf 7852630117) (lf 1153025970828460092) (lf 7852630117) (lf 7852630117)) (lf 3162371))) (node (node (node (lf 1409359877) (lf 3375433) (lf 1409359877) (lf 1409359877)) (node (lf 91277957943849737030778894) (lf 13691617356) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1495254456089550922) (lf 9002839845076273135624) (lf 1495254456089550922) (lf 1495254456089550922)) (lf 13429788193594314408036)) (node (node (lf 13892706443) (lf 3252619) (lf 13892706443) (lf 13892706443)) (node (lf 135802505339063) (lf 9298086854736732602422) (lf 135802505339063) (lf 135802505339063)) (node (lf 9002984002601856041108) (lf 1062942981286101034) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 9445818464107209818288)) (node (node (lf 7969822186296669536392) (lf 918839888039215168) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12685107373) (lf 8855446073854818779212) (lf 12685107373) (lf 12685107373)) (node (lf 1843421) (lf 1153024869840420902) (lf 1843421) (lf 1843421)) (lf 9187586568371679461560)) (node (node (lf 15637880999) (lf 918817891967942680) (lf 15637880999) (lf 15637880999)) (node (lf 97926681115941660810297348) (lf 950362886608748582) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003074085041038983332) (lf 1071971073275052094) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3293455))) (node (node (node (lf 1006706695) (lf 3490133) (lf 1006706695) (lf 1006706695)) (node (lf 11289920815357025861650) (lf 927841584031383598) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 12322920488879339946054) (lf 1153051256106614792) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 9298240007367613317292)) (node (node (lf 12013723795) (lf 878304192119652376) (lf 12013723795) (lf 12013723795)) (node (lf 1405158271937331224) (lf 8265006138411358617658) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1630359) (lf 855785095008075832) (lf 1630359) (lf 1630359)) (lf 66528306045013)) (node (node (lf 12751995022) (lf 1080973874818842696) (lf 12751995022) (lf 12751995022)) (node (lf 35738356244535) (lf 9298167936022699835476) (lf 35738356244535) (lf 35738356244535)) (node (lf 141302345441441) (lf 1153019372953288752) (lf 141302345441441) (lf 141302345441441)) (lf 14020088513050675347548)) (node (node (lf 1044936280432214152) (lf 7822284261949826400280) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 13490512007) (lf 1071972721602969648) (lf 13490512007) (lf 13490512007)) (node (lf 16577781927) (lf 1153055660595642472) (lf 16577781927) (lf 16577781927)) (lf 3195173))) (node (node (node (lf 1677795333) (lf 3514795) (lf 1677795333) (lf 1677795333)) (node (lf 16443138213) (lf 13690830894) (lf 16443138213) (lf 16443138213)) (node (lf 1071970524325265550) (lf 936856484162600974) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 131407344877774)) (node (node (lf 1220741) (lf 1409059) (lf 1220741) (lf 1220741)) (node (lf 16711622809) (lf 9150485886046581620800) (lf 16711622809) (lf 16711622809)) (node (lf 16711885013) (lf 1062957274937262148) (lf 16711885013) (lf 16711885013)) (lf 139104664461525)) (node (node (lf 1368227) (lf 1008922877850550356) (lf 1368227) (lf 1368227)) (node (lf 1441187619047702584) (lf 950352988990685192) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876131) (lf 1153052358302613552) (lf 1876131) (lf 1876131)) (lf 141304224751857)) (node (node (lf 11879686315) (lf 9298113859841822457880) (lf 11879686315) (lf 11879686315)) (node (lf 110514274869385) (lf 17181573215) (lf 110514274869385) (lf 110514274869385)) (lf 15638257865) (lf 3211569)))) (node (node (node (node (lf 1335429) (lf 3440961) (lf 1335429) (lf 1335429)) (node (lf 34637904994319) (lf 1008906383632629814) (lf 34637904994319) (lf 34637904994319)) (node (lf 5167996939) (lf 6789194527430081380360) (lf 5167996939) (lf 5167996939)) (lf 15906726091)) (node (node (lf 1417355) (lf 3285391) (lf 1417355) (lf 1417355)) (node (lf 34638441930791) (lf 7822284278442500816950) (lf 34638441930791) (lf 34638441930791)) (node (lf 1990867) (lf 792724804620124198) (lf 1990867) (lf 1990867)) (lf 141303419347177)) (node (node (lf 31337759285257) (lf 900827140340645946) (lf 31337759285257) (lf 31337759285257)) (node (lf 1126004373065261226) (lf 8265096218100487585864) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 2056395) (lf 8707709969688055742500) (lf 2056395) (lf 2056395)) (lf 13872496543862660726840)) (node (node (lf 12282290311) (lf 16644333688) (lf 12282290311) (lf 12282290311)) (node (lf 9445602263833815416992) (lf 116010826072120) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 7852564517) (lf 1062963873886076988) (lf 7852564517) (lf 7852564517)) (lf 3285391))) (node (node (node (lf 4630683653) (lf 3490121) (lf 4630683653) (lf 4630683653)) (node (lf 7583703087) (lf 1080980470345105492) (lf 7583703087) (lf 7583703087)) (node (lf 13758980293) (lf 1153024867827154952) (lf 13758980293) (lf 13758980293)) (lf 132507057873069)) (node (node (lf 18253725704) (lf 3449251) (lf 18253725704) (lf 18253725704)) (node (lf 100617327796375) (lf 9150539923744552026166) (lf 100617327796375) (lf 100617327796375)) (node (lf 974919) (lf 846773497706807344) (lf 974919) (lf 974919)) (lf 7852679219)) (node (node (lf 12684894357) (lf 1080971125838446656) (lf 12684894357) (lf 12684894357)) (node (lf 16980091067) (lf 9150666036628746534988) (lf 16980091067) (lf 16980091067)) (node (lf 16980353229) (lf 936845490925207594) (lf 16980353229) (lf 16980353229)) (lf 8389615731)) (node (node (lf 15637815461) (lf 1116976278525034520) (lf 15637815461) (lf 15637815461)) (node (lf 117111478853765) (lf 950360687853895722) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274567) (lf 1153052359242137662) (lf 7047274567) (lf 7047274567)) (lf 3457297))) (node (node (node (lf 4765048839) (lf 3424599) (lf 4765048839) (lf 4765048839)) (node (lf 12550824083) (lf 864793387331960878) (lf 12550824083) (lf 12550824083)) (node (lf 114912858300615) (lf 114359947870222) (lf 114912858300615) (lf 114912858300615)) (lf 62129856700463)) (node (node (lf 1243006692703223812) (lf 1008895936929988632) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12416639129) (lf 9150503897146556252218) (lf 12416639129) (lf 12416639129)) (node (lf 6510288981) (lf 1071957877122252856) (lf 6510288981) (lf 6510288981)) (lf 13724936101522781798484)) (node (node (lf 1843361) (lf 13423370312) (lf 1843361) (lf 1843361)) (node (lf 1432179870104207406) (lf 9298276022413756923988) (lf 1432179870104207406) (lf 1432179870104207406)) (node (lf 1153045214430691488) (lf 936852088397725744) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 14020088509751603462204)) (node (node (lf 10994736881380318601250) (lf 8855337958876459368472) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 8486430125394151096454) (lf 140751649833016) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 66528037642343) (lf 3326245))) (node (node (node (lf 110511187370119) (lf 3228003) (lf 110511187370119) (lf 110511187370119)) (node (lf 16443220153) (lf 14227767342) (lf 16443220153) (lf 16443220153)) (node (lf 123709085573321) (lf 1153011674492731412) (lf 123709085573321) (lf 123709085573321)) (lf 62129856913457)) (node (node (lf 1237015) (lf 107215269134382) (lf 1237015) (lf 1237015)) (node (lf 33539064487979) (lf 112163071557696) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101272217) (lf 130855843659886) (lf 15101272217) (lf 15101272217)) (lf 9298276040563618513108)) (node (node (lf 160531180961796) (lf 1117009268907638868) (lf 160531180961796) (lf 160531180961796)) (node (lf 106115691421881) (lf 828737104602660872) (lf 106115691421881) (lf 106115691421881)) (node (lf 1892515) (lf 140751448457266) (lf 1892515) (lf 1892515)) (lf 141304224686273)) (node (node (lf 130303739125925) (lf 123155503644696) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107132035269) (lf 936826796945555464) (lf 128107132035269) (lf 128107132035269)) (lf 16712016101) (lf 3227955))))) (node (node (node (node (node (lf 90117) (lf 3178809) (lf 90117) (lf 90117)) (node (lf 15906250925) (lf 136349643374616) (lf 15906250925) (lf 15906250925)) (node (lf 119311039013001) (lf 846764700003172360) (lf 119311039013001) (lf 119311039013001)) (lf 16712016073)) (node (node (lf 900803497552822404) (lf 3211625) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 16443220133) (lf 16107044910) (lf 16443220133) (lf 16443220133)) (node (lf 132506252353741) (lf 1153029266679037972) (lf 132506252353741) (lf 132506252353741)) (lf 1657386792527921200)) (node (node (lf 1253527) (lf 1335342) (lf 1253527) (lf 1253527)) (node (lf 34638576115755) (lf 9150539929242110165056) (lf 34638576115755) (lf 34638576115755)) (node (lf 761931) (lf 140753058922600) (lf 761931) (lf 761931)) (lf 16712130803)) (node (node (lf 1417381) (lf 1117015865977405536) (lf 1417381) (lf 1417381)) (node (lf 106115691323553) (lf 140751649439752) (lf 106115691323553) (lf 106115691323553)) (node (lf 1990819) (lf 1071971072872398904) (lf 1990819) (lf 1990819)) (lf 141303419248833))) (node (node (node (lf 1597575) (lf 3178821) (lf 1597575) (lf 1597575)) (node (lf 61026049810471) (lf 1080966176693944378) (lf 61026049810471) (lf 61026049810471)) (node (lf 8634004080183119200394) (lf 6936804508817045258248) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16846250155)) (node (node (lf 112161729888388) (lf 3506545) (lf 112161729888388) (lf 112161729888388)) (node (lf 93696104730989123407855638) (lf 8265042165009354391606) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762089264516544363790356) (lf 140748629737510) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 132507057660081)) (node (node (lf 10330573028832560988168) (lf 1116994973108994106) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1423205656265465914) (lf 123158724870216) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 8389402717) (lf 1153049058962374692) (lf 8389402717) (lf 8389402717)) (lf 141303956283625)) (node (node (lf 12416508069) (lf 954857689203769368) (lf 12416508069) (lf 12416508069)) (node (lf 1630403) (lf 17181597856) (lf 1630403) (lf 1630403)) (node (lf 15638241445) (lf 8781713131959281877052) (lf 15638241445) (lf 15638241445)) (lf 3482023))) (node (node (node (lf 13221568645) (lf 3359055) (lf 13221568645) (lf 13221568645)) (node (lf 132504104607917) (lf 1117015864433901664) (lf 132504104607917) (lf 132504104607917)) (node (lf 14832771277) (lf 1153029265873731592) (lf 14832771277) (lf 14832771277)) (lf 132507057627309)) (node (node (lf 1204243) (lf 3375485) (lf 1204243) (lf 1204243)) (node (lf 9076626847213796245654) (lf 123157516910646) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777863) (lf 1071953479075741744) (lf 1777863) (lf 1777863)) (lf 16846315699)) (node (node (lf 120958896832660) (lf 12885426211) (lf 120958896832660) (lf 120958896832660)) (node (lf 139101174472877) (lf 9150539936938691559502) (lf 139101174472877) (lf 139101174472877)) (node (lf 1843297) (lf 1153024870108856362) (lf 1843297) (lf 1843297)) (lf 16846315707)) (node (node (lf 15637815433) (lf 8264961083723387158552) (lf 15637815433) (lf 15637815433)) (node (lf 8412670170696942895236) (lf 1044951123436044330) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040927463) (lf 140753059315816) (lf 16040927463) (lf 16040927463)) (lf 3375385))) (node (node (node (lf 11208351879) (lf 3490139) (lf 11208351879) (lf 11208351879)) (node (lf 12685090995) (lf 954868679756480558) (lf 12685090995) (lf 12685090995)) (node (lf 113813078204559) (lf 6125057700878335901710) (lf 113813078204559) (lf 113813078204559)) (lf 132507192090831)) (node (node (lf 1220755) (lf 10200834072) (lf 1220755) (lf 1220755)) (node (lf 1581241) (lf 116560715481146) (lf 1581241) (lf 1581241)) (node (lf 8120967257) (lf 114361827065916) (lf 8120967257) (lf 8120967257)) (lf 16980549875)) (node (node (lf 15100813465) (lf 1135019269370642508) (lf 15100813465) (lf 15100813465)) (node (lf 105565935583414) (lf 136354475212896) (lf 105565935583414) (lf 105565935583414)) (node (lf 942183) (lf 1044949474571255856) (lf 942183) (lf 942183)) (lf 141304224719085)) (node (node (lf 129205167038635) (lf 112160387203096) (lf 129205167038635) (lf 129205167038635)) (node (lf 57730333745221) (lf 140750105501756) (lf 57730333745221) (lf 57730333745221)) (lf 13282196222757368004680) (lf 3326247)))) (node (node (node (node (lf 548871) (lf 3195197) (lf 548871) (lf 548871)) (node (lf 26941189349415) (lf 109962706092078) (lf 26941189349415) (lf 26941189349415)) (node (lf 8560226109437932765320) (lf 6789140484234552836104) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 8255283307)) (node (node (lf 5033517067) (lf 3342697) (lf 5033517067) (lf 5033517067)) (node (lf 1098981675520901268) (lf 7084387493895012302902) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 1080987069898670284) (lf 1153051256911921172) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 132507192107185)) (node (node (lf 12282159251) (lf 900827140072210486) (lf 12282159251) (lf 12282159251)) (node (lf 138001394393267) (lf 123158187999296) (lf 138001394393267) (lf 138001394393267)) (node (lf 1007691) (lf 140753864228980) (lf 1007691) (lf 1007691)) (lf 16577781943)) (node (node (lf 1368103) (lf 1117024659922944112) (lf 1368103) (lf 1368103)) (node (lf 106115557105825) (lf 140751649488910) (lf 106115557105825) (lf 106115557105825)) (node (lf 7852597349) (lf 1153052358839484472) (lf 7852597349) (lf 7852597349)) (lf 1157563658807279808))) (node (node (node (lf 1597587) (lf 3293509) (lf 1597587) (lf 1597587)) (node (lf 34637770711055) (lf 12886310976) (lf 34637770711055) (lf 34637770711055)) (node (lf 12249124504285601153092) (lf 8560117987306438590472) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 62129722662989)) (node (node (lf 3154239495) (lf 3277173) (lf 3154239495) (lf 3154239495)) (node (lf 101717107957927) (lf 8265060179407863906358) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002018649834406084) (lf 846770199171924010) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 141303419117745)) (node (node (lf 6789122479188201341064) (lf 12483584058) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106115557187757) (lf 138551887888456) (lf 106115557187757) (lf 106115557187757)) (node (lf 15101305045) (lf 1153018272770555942) (lf 15101305045) (lf 15101305045)) (lf 9445854497302812360920)) (node (node (lf 11879637129) (lf 11543969816) (lf 11879637129) (lf 11879637129)) (node (lf 55530505183301) (lf 140751649669156) (lf 55530505183301) (lf 55530505183301)) (node (lf 16443547845) (lf 1153055657642852412) (lf 16443547845) (lf 16443547845)) (lf 3178761))) (node (node (node (lf 13221666949) (lf 3391829) (lf 13221666949) (lf 13221666949)) (node (lf 11289668611578869858322) (lf 16644407416) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 15906611405) (lf 1098992667415445512) (lf 15906611405) (lf 15906611405)) (lf 9298240007368016167084)) (node (node (lf 3422740499) (lf 3506557) (lf 3422740499) (lf 3422740499)) (node (lf 66524816023607) (lf 138550679928886) (lf 66524816023607) (lf 66524816023607)) (node (lf 2023635) (lf 114361155977266) (lf 2023635) (lf 2023635)) (lf 68727329415253)) (node (node (lf 12819030159) (lf 918844288233209928) (lf 12819030159) (lf 12819030159)) (node (lf 2072765) (lf 136353267253326) (lf 2072765) (lf 2072765)) (node (lf 193520556818524) (lf 1071971071932874794) (lf 193520556818524) (lf 193520556818524)) (lf 68727732019261)) (node (node (lf 1044931881714614408) (lf 7822257240352062128152) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 98531217785703672605851654) (lf 140751649718314) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577847527) (lf 140753864622196) (lf 16577847527) (lf 16577847527)) (lf 3490073))) (node (node (node (lf 7305658333200028598407) (lf 3440993) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12685041829) (lf 12885426222) (lf 12685041829) (lf 12685041829)) (node (lf 936862535504150670) (lf 1153022669206519822) (lf 936862535504150670) (lf 936862535504150670)) (lf 1080995317913796814)) (node (node (lf 14295441557) (lf 107215270019136) (lf 14295441557) (lf 14295441557)) (node (lf 2039993) (lf 136351925076026) (lf 2039993) (lf 2039993)) (node (lf 8120901657) (lf 1071961175657136190) (lf 8120901657) (lf 8120901657)) (lf 16980582645)) (node (node (lf 352291) (lf 13691805772) (lf 352291) (lf 352291)) (node (lf 35738356228145) (lf 138555109113976) (lf 35738356228145) (lf 35738356228145)) (node (lf 1925349) (lf 1153049059767681072) (lf 1925349) (lf 1925349)) (lf 9445872513899808129212)) (node (node (lf 8633913990596238000266) (lf 8265096191712208519192) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12101532535098123534344) (lf 130856045379694) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 16175145191) (lf 3326251)))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 1106053) (lf 1106053)) (node (lf 34637904994343) (lf 136350985551918) (lf 34637904994343) (lf 34637904994343)) (node (lf 1663051) (lf 936839991085285384) (lf 1663051) (lf 1663051)) (lf 7181262891)) (node (node (lf 11476787339) (lf 3309933) (lf 11476787339) (lf 11476787339)) (node (lf 1499191) (lf 9297996782744185028662) (lf 1499191) (lf 1499191)) (node (lf 696403) (lf 114360216453156) (lf 696403) (lf 696403)) (lf 141303419363537)) (node (node (lf 1253401) (lf 12215148598) (lf 1253401) (lf 1253401)) (node (lf 138001260109995) (lf 138551351017536) (lf 138001260109995) (lf 138001260109995)) (node (lf 2056413) (lf 1153018272636338212) (lf 2056413) (lf 2056413)) (lf 13872496543863466164312)) (node (node (lf 10847144907794593103878) (lf 16107462768) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 141300197630113) (lf 116009618112550) (lf 141300197630113) (lf 141300197630113)) (node (lf 7315693637) (lf 8707746011679214305340) (lf 7315693637) (lf 7315693637)) (lf 3187075))) (node (node (node (lf 2483101701) (lf 3408201) (lf 2483101701) (lf 2483101701)) (node (lf 1450033) (lf 1117005968829251662) (lf 1450033) (lf 1450033)) (node (lf 1495254456089550916) (lf 1153022668803866632) (lf 1495254456089550916) (lf 1495254456089550916)) (lf 13429734148749317144652)) (node (node (lf 13892706439) (lf 3375481) (lf 13892706439) (lf 13892706439)) (node (lf 105015642841255) (lf 113261912113206) (lf 105015642841255) (lf 105015642841255)) (node (lf 9003002017000365523092) (lf 140748898172970) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 9445818464106941382832)) (node (node (lf 7969822190145161576584) (lf 918841539252813888) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1548475) (lf 9150593979034708475980) (lf 1548475) (lf 1548475)) (node (lf 14832804045) (lf 1071971071664439334) (lf 14832804045) (lf 14832804045)) (lf 9445854497302006923448)) (node (node (lf 15637733513) (lf 927825091356901400) (lf 15637733513) (lf 15637733513)) (node (lf 97926681115943859833552900) (lf 140751649685542) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892455) (lf 140751448555582) (lf 1892455) (lf 1892455)) (lf 3375377))) (node (node (node (lf 2617319431) (lf 3539285) (lf 2617319431) (lf 2617319431)) (node (lf 12550856883) (lf 954863182198259758) (lf 12550856883) (lf 12550856883)) (node (lf 12322848423038629232654) (lf 1153055654153191432) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 1957999)) (node (node (lf 945853788350218387) (lf 878307490654584856) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1405189058732695606) (lf 9298023806540972556346) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 2023575) (lf 882806692772347960) (lf 2023575) (lf 2023575)) (lf 68727329300565)) (node (node (lf 12751913102) (lf 1117002671837872200) (lf 12751913102) (lf 12751913102)) (node (lf 35738356244527) (lf 123159530176596) (lf 35738356244527) (lf 35738356244527)) (node (lf 141302345375905) (lf 936849889374437424) (lf 141302345375905) (lf 141302345375905)) (lf 14020088513050675347516)) (node (node (lf 1400875) (lf 9150449835259330035736) (lf 1400875) (lf 1400875)) (node (lf 15503843527) (lf 140751649767472) (lf 15503843527) (lf 15503843527)) (node (lf 15503777959) (lf 1153052362329145452) (lf 15503777959) (lf 15503777959)) (lf 3227941))) (node (node (node (lf 4899151881) (lf 3539297) (lf 4899151881) (lf 4899151881)) (node (lf 16443138197) (lf 1008922871206674478) (lf 16443138197) (lf 16443138197)) (node (lf 114912858317001) (lf 1071971070053826574) (lf 114912858317001) (lf 114912858317001)) (lf 1974385)) (node (node (lf 14295408773) (lf 1409187) (lf 14295408773) (lf 14295408773)) (node (lf 1531963) (lf 109964048269376) (lf 1531963) (lf 1531963)) (node (lf 14564368537) (lf 140750643003460) (lf 14564368537) (lf 14564368537)) (lf 16980549861)) (node (node (lf 1400995) (lf 1080980469741125716) (lf 1400995) (lf 1400995)) (node (lf 1441187619047702576) (lf 950356287525617672) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1925351) (lf 1153055656837546032) (lf 1925351) (lf 1925351)) (lf 141304224751841)) (node (node (lf 130304007577771) (lf 116558433779736) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107132035271) (lf 140753059340392) (lf 128107132035271) (lf 128107132035271)) (lf 132506789388489) (lf 3244337)))) (node (node (node (node (lf 1597573) (lf 3473729) (lf 1597573) (lf 1597573)) (node (lf 61027123601455) (lf 12215222326) (lf 61027123601455) (lf 61027123601455)) (node (lf 7181295691) (lf 7231916385199915925512) (lf 7181295691) (lf 7181295691)) (lf 15906726059)) (node (node (lf 1679499) (lf 3342703) (lf 1679499) (lf 1679499)) (node (lf 31339772698647) (lf 8265006136212335362102) (lf 31339772698647) (lf 31339772698647)) (node (lf 1728659) (lf 828753601639153702) (lf 1728659) (lf 1728659)) (lf 132507057856721)) (node (node (lf 10330428896601853558792) (lf 918841538850160698) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1126003273486450858) (lf 8855392028460266979400) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 137453719142602) (lf 1153024869706203172) (lf 137453719142602) (lf 137453719142602)) (lf 13872496542763149099064)) (node (node (lf 15503646887) (lf 16644595832) (lf 15503646887) (lf 15503646887)) (node (lf 565315) (lf 14161674400) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 1071971073140834364) (lf 6778560549) (lf 6778560549)) (lf 3318163))) (node (node (node (lf 4630814725) (lf 3391821) (lf 4630814725) (lf 4630814725)) (node (lf 7583834161) (lf 1117009267364134996) (lf 7583834161) (lf 7583834161)) (node (lf 15906480331) (lf 936853185225015304) (lf 15906480331) (lf 15906480331)) (lf 139104127639725)) (node (node (lf 149536802717704) (lf 3473785) (lf 149536802717704) (lf 149536802717704)) (node (lf 135801968418983) (lf 9298113876334496874550) (lf 135801968418983) (lf 135801968418983)) (node (lf 581655) (lf 882802294725836848) (lf 581655) (lf 581655)) (lf 16577896691)) (node (node (lf 1548449) (lf 1116998268757737507) (lf 1548449) (lf 1548449)) (node (lf 12953559213) (lf 131955086458956) (lf 12953559213) (lf 12953559213)) (node (lf 1810637) (lf 1153018273038991402) (lf 1810637) (lf 1810637)) (lf 8389615675)) (node (node (lf 15637880997) (lf 10200924184) (lf 15637880997) (lf 15637880997)) (node (lf 125907571875973) (lf 950362886877184042) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047274535) (lf 140751448604740) (lf 7047274535) (lf 7047274535)) (lf 3522833))) (node (node (node (lf 9597689991) (lf 3359067) (lf 9597689991) (lf 9597689991)) (node (lf 16308986035) (lf 954865381221548078) (lf 16308986035) (lf 16308986035)) (node (lf 131405666967755) (lf 1044923084010487822) (lf 131405666967755) (lf 131405666967755)) (lf 13503521126143666995278)) (node (node (lf 1243039678052057092) (lf 1008913529116033048) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 16711622839) (lf 9298077849736501100602) (lf 16711622839) (lf 16711622839)) (node (lf 5973385289) (lf 1098979474886524984) (lf 5973385289) (lf 5973385289)) (lf 13724936103172250566740)) (node (node (lf 12953329817) (lf 1008918479804039244) (lf 12953329817) (lf 12953329817)) (node (lf 106115691405495) (lf 136353669906516) (lf 106115691405495) (lf 106115691405495)) (node (lf 1153045214430625952) (lf 8707709976285125509168) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 141304224768245)) (node (node (lf 10994736874783047434250) (lf 109961363914776) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1646665) (lf 140749837164600) (lf 1646665) (lf 1646665)) (lf 66528037642341) (lf 3162407))) (node (node (node (lf 13490004103) (lf 3260771) (lf 13490004103) (lf 13490004103)) (node (lf 12416491669) (lf 1117015860944044078) (lf 12416491669) (lf 12416491669)) (node (lf 132505178595529) (lf 936845489448812564) (lf 132505178595529) (lf 132505178595529)) (lf 62129722695729)) (node (node (lf 1677910035) (lf 123156241842222) (lf 1677910035) (lf 1677910035)) (node (lf 33539064487963) (lf 8265069192104676802624) (lf 33539064487963) (lf 33539064487963)) (node (lf 16711885001) (lf 134154378543220) (lf 16711885001) (lf 16711885001)) (lf 2023543)) (node (node (lf 160535408844834) (lf 1135023667417153620) (lf 160535408844834) (lf 160535408844834)) (node (lf 106115691421873) (lf 950363984107126792) (lf 106115691421873) (lf 106115691421873)) (node (lf 1990891) (lf 1153052358436831282) (lf 1990891) (lf 1990891)) (lf 141304224555201)) (node (node (lf 15906218155) (lf 9150666008041444212760) (lf 15906218155) (lf 15906218155)) (node (lf 114912455598217) (lf 6789068426640514777096) (lf 114912455598217) (lf 114912455598217)) (lf 15638241481) (lf 3277107))))) (node (node (node (node (node (lf 155653) (lf 3211577) (lf 155653) (lf 155653)) (node (lf 12684992677) (lf 138548666662936) (lf 12684992677) (lf 12684992677)) (node (lf 128107132035209) (lf 882793497022201864) (lf 128107132035209) (lf 128107132035209)) (lf 9150666052579048063176)) (node (node (lf 1138699) (lf 3228009) (lf 1138699) (lf 1138699)) (node (lf 16443023509) (lf 1135043453861691438) (lf 16443023509) (lf 16443023509)) (node (lf 132506252353737) (lf 1071971070456479764) (lf 132506252353737) (lf 132506252353737)) (lf 132507192107241)) (node (node (lf 10268893319) (lf 1597486) (lf 10268893319) (lf 10268893319)) (node (lf 105016045559987) (lf 9298113881832055013440) (lf 105016045559987) (lf 105016045559987)) (node (lf 1007709) (lf 1071986464424575084) (lf 1007709) (lf 1007709)) (lf 16712130791)) (node (node (lf 1351813) (lf 1135030264486920288) (lf 1351813) (lf 1351813)) (node (lf 141300197744817) (lf 950352989393338382) (lf 141300197744817) (lf 141300197744817)) (node (lf 8929278100447367282850) (lf 140751448506424) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 1157563659344281824))) (node (node (node (lf 1204363) (lf 3195205) (lf 1204363) (lf 1204363)) (node (lf 34637770743823) (lf 1116994973712973882) (lf 34637770743823) (lf 34637770743823)) (node (lf 1679437) (lf 7010591485112017682440) (lf 1679437) (lf 1679437)) (lf 15772246187)) (node (node (lf 1171471) (lf 3539313) (lf 1171471) (lf 1171471)) (node (lf 93696104703966975552176150) (lf 8855337975369133785142) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 102762974726248130400632852) (lf 792727003643379754) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 141303419314385)) (node (node (lf 10330573028832560971784) (lf 1116999922454822970) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 173731159187514) (lf 9298239987019668127816) (lf 173731159187514) (lf 173731159187514)) (node (lf 6241820749) (lf 1153051257985663012) (lf 6241820749) (lf 6241820749)) (lf 141303956185305)) (node (node (lf 11208532105) (lf 1008900884732313624) (lf 11208532105) (lf 11208532105)) (node (lf 1663171) (lf 950352990869733412) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 9003074060844199149628) (lf 16443613413) (lf 16443613413)) (lf 3514795))) (node (node (node (lf 1220741) (lf 3440975) (lf 1220741) (lf 1220741)) (node (lf 16174817457) (lf 15033794656) (lf 16174817457) (lf 16174817457)) (node (lf 15906513101) (lf 1044949471886901256) (lf 15906513101) (lf 15906513101)) (lf 139104127590573)) (node (node (lf 1543675923) (lf 3391869) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651826838) (lf 9298239977124063477814) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2023641) (lf 140749300826160) (lf 2023641) (lf 2023641)) (lf 9224480056519836713138)) (node (node (lf 10805764239) (lf 12886237248) (lf 10805764239) (lf 10805764239)) (node (lf 16980123837) (lf 116562057658446) (lf 16980123837) (lf 16980123837)) (node (lf 1585320401457348696) (lf 1153025969620500522) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 16846250171)) (node (node (lf 15637880969) (lf 9150404799263056248856) (lf 15637880969) (lf 15637880969)) (node (lf 8412670172895966150788) (lf 1062965521945559082) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577798375) (lf 1071986467645800556) (lf 16577798375) (lf 16577798375)) (lf 3408153))) (node (node (node (lf 13355835527) (lf 3318163) (lf 13355835527) (lf 13355835527)) (node (lf 12416606373) (lf 1008911876090232878) (lf 12416606373) (lf 12416606373)) (node (lf 131405532717199) (lf 6272631653468280750094) (lf 131405532717199) (lf 131405532717199)) (lf 132507192058063)) (node (node (lf 14295408787) (lf 10939990040) (lf 14295408787) (lf 14295408787)) (node (lf 12953526425) (lf 123157785346106) (lf 12953526425) (lf 12953526425)) (node (lf 6510288921) (lf 1062952876890751036) (lf 6510288921) (lf 6510288921)) (lf 16443662549)) (node (node (lf 15101075617) (lf 13690830883) (lf 15101075617) (lf 15101075617)) (node (lf 1581121) (lf 138553498501216) (lf 1581121) (lf 1581121)) (node (lf 942187) (lf 1062963873080770608) (lf 942187) (lf 942187)) (lf 141304224653533)) (node (node (lf 837764100167843978) (lf 9150512885654113337368) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 57729259970569) (lf 140751649865788) (lf 57729259970569) (lf 57729259970569)) (lf 13282196226605860044872) (lf 3162411)))) (node (node (node (node (lf 155659) (lf 3244349) (lf 155659) (lf 155659)) (node (lf 34637904994347) (lf 112161729380398) (lf 34637904994347) (lf 34637904994347)) (node (lf 8560262138234951729288) (lf 936838891573641224) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 7315742795)) (node (node (lf 1171595) (lf 3178861) (lf 1171595) (lf 1171595)) (node (lf 1098979476094877844) (lf 7527109351664846848054) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 1080987069898670280) (lf 1153052356423565332) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 141303419363561)) (node (node (lf 1237127) (lf 954863187500105782) (lf 1237127) (lf 1237127)) (node (lf 105015911276715) (lf 9150666030031676768320) (lf 105015911276715) (lf 105015911276715)) (node (lf 104576584825608356753915930) (lf 6272640672762163413028) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1117028513516142774)) (node (node (lf 56628540203047) (lf 1117024662070427760) (lf 56628540203047) (lf 56628540203047)) (node (lf 141300197728433) (lf 950352989795991572) (lf 141300197728433) (lf 141300197728433)) (node (lf 7047258181) (lf 1153055657374416952) (lf 7047258181) (lf 7047258181)) (lf 1157561459784024256))) (node (node (node (lf 7158066364012550996100) (lf 3342661) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61027123585063) (lf 13423181896) (lf 61027123585063) (lf 61027123585063)) (node (lf 1495245658989871172) (lf 8707691939896383438856) (lf 1495245658989871172) (lf 1495245658989871172)) (lf 68727060930637)) (node (node (lf 5301985295) (lf 3309941) (lf 5301985295) (lf 5301985295)) (node (lf 135802102669491) (lf 9298077847537477845046) (lf 135802102669491) (lf 135802102669491)) (node (lf 8117540287063797563540) (lf 855777398426681386) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 9445818464107210014896)) (node (node (lf 7969714099905612644488) (lf 13087752250) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12953559227) (lf 113263388508236) (lf 12953559227) (lf 12953559227)) (node (lf 15101305037) (lf 1153019372282200102) (lf 15101305037) (lf 15101305037)) (lf 9445854497302812360888)) (node (node (lf 15637815463) (lf 819738698689396760) (lf 15637815463) (lf 15637815463)) (node (lf 55531042086981) (lf 950352991003951142) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443547813) (lf 1044949475510779966) (lf 16443547813) (lf 16443547813)) (lf 3293449))) (node (node (node (lf 13221798021) (lf 3424597) (lf 13221798021) (lf 13221798021)) (node (lf 11289920815357227327522) (lf 16912842876) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 8707854109071898132676) (lf 140751448113160) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 8855504637150434525356)) (node (node (lf 10134659219) (lf 3539325) (lf 10134659219) (lf 10134659219)) (node (lf 66524279136281) (lf 7527136375461634375738) (lf 66524279136281) (lf 66524279136281)) (node (lf 1728663) (lf 140749435043890) (lf 1728663) (lf 1728663)) (lf 68727597867109)) (node (node (lf 10738647182) (lf 954873085252239432) (lf 10738647182) (lf 10738647182)) (node (lf 16980091053) (lf 138552290541646) (lf 16980091053) (lf 16980091053)) (node (lf 193520556818520) (lf 140751448391722) (lf 193520556818520) (lf 193520556818520)) (lf 68727329366077)) (node (node (lf 1044936279761125512) (lf 9150422813661565763608) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 13893181639) (lf 950367285326413872) (lf 13893181639) (lf 13893181639)) (node (lf 16040911047) (lf 1153051262549065832) (lf 16040911047) (lf 16040911047)) (lf 3522841))) (node (node (node (lf 1122313) (lf 3473761) (lf 1122313) (lf 1122313)) (node (lf 16443220147) (lf 13422362670) (lf 16443220147) (lf 16443220147)) (node (lf 1071971074416656526) (lf 8707709957593427836942) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 131957436268750)) (node (node (lf 10268876933) (lf 123158389948512) (lf 10268876933) (lf 10268876933)) (node (lf 16711622809) (lf 138550948364346) (lf 16711622809) (lf 16711622809)) (node (lf 15101272277) (lf 140750240350270) (lf 15101272277) (lf 15101272277)) (lf 16712114405)) (node (node (lf 417827) (lf 1135020366734786638) (lf 417827) (lf 417827)) (node (lf 35738222010417) (lf 116009886015530) (lf 35738222010417) (lf 35738222010417)) (node (lf 1990885) (lf 9003074054247129382960) (lf 1990885) (lf 1990885)) (lf 9335178535360133824700)) (node (node (lf 1053944578863022218) (lf 8855392002071987912728) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12101532535098123517960) (lf 17181573203) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 136904835915977) (lf 3359023)))) (node (node (node (node (lf 1138821) (lf 3375425) (lf 1138821) (lf 1138821)) (node (lf 26941189316623) (lf 1409070) (lf 26941189316623) (lf 26941189316623)) (node (lf 5302231115) (lf 6789167505832317108232) (lf 5302231115) (lf 5302231115)) (lf 16040960235)) (node (node (lf 13624270987) (lf 3342701) (lf 13624270987) (lf 13624270987)) (node (lf 34638441930803) (lf 102266795671606) (lf 34638441930803) (lf 34638441930803)) (node (lf 1745107) (lf 1062939682751217700) (lf 1745107) (lf 1745107)) (lf 141303419363505)) (node (node (lf 31337759301653) (lf 13087719478) (lf 31337759301653) (lf 31337759301653)) (node (lf 855787295844221098) (lf 112163608428616) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1728715) (lf 1153019372147982372) (lf 1728715) (lf 1728715)) (lf 13872496543863466164280)) (node (node (lf 10847144912192639614982) (lf 16107724912) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7121298999747529801888) (lf 116009886548010) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7315693605) (lf 1153029269363392572) (lf 7315693605) (lf 7315693605)) (lf 3219847))) (node (node (node (lf 4630585349) (lf 3424585) (lf 4630585349) (lf 4630585349)) (node (lf 4362477615) (lf 13825835086) (lf 4362477615) (lf 4362477615)) (node (lf 114912724082885) (lf 936852085713371144) (lf 114912724082885) (lf 114912724082885)) (lf 13429788191944845590604)) (node (node (lf 113259295359110) (lf 3408249) (lf 113259295359110) (lf 113259295359110)) (node (lf 105015642841239) (lf 8265096208204882935862) (lf 105015642841239) (lf 105015642841239)) (node (lf 974937) (lf 801737501433020464) (lf 974937) (lf 974937)) (lf 9445818463007429755056)) (node (node (lf 7969822190145161560200) (lf 954870336271843392) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 16980091067) (lf 9298167931624653324364) (lf 16980091067) (lf 16980091067)) (node (lf 16980353237) (lf 140751448358950) (lf 16980353237) (lf 16980353237)) (lf 9445854496202495295672)) (node (node (lf 12416589989) (lf 954846689523777560) (lf 12416589989) (lf 12416589989)) (node (lf 117111747322053) (lf 950356289807319082) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449944167) (lf 1153049060707205182) (lf 7449944167) (lf 7449944167)) (lf 3408145))) (node (node (node (lf 4764803079) (lf 3359063) (lf 4764803079) (lf 4764803079)) (node (lf 12282388627) (lf 1008906378532012078) (lf 12282388627) (lf 12282388627)) (node (lf 12322920488879339945998) (lf 747685508603494414) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 62129856929839)) (node (node (lf 1220629) (lf 954852741401444376) (lf 1220629) (lf 1220629)) (node (lf 1405189058732695576) (lf 105565599039546) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 1108004269683425430) (lf 114361558630456) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 13724936103172250681444)) (node (node (lf 1319065) (lf 1135017070347386952) (lf 1319065) (lf 1319065)) (node (lf 35738356211759) (lf 9150666041026793046100) (lf 35738356211759) (lf 35738356211759)) (node (lf 1153045214430691536) (lf 8781478938181588418608) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 14020088513050675216444)) (node (node (lf 58827831894059) (lf 9298023787849274884120) (lf 58827831894059) (lf 58827831894059)) (node (lf 13893165191) (lf 116012436881464) (lf 13893165191) (lf 13893165191)) (node (lf 9076870068535266164902) (lf 1153055660864077932) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3260709))) (node (node (node (lf 9740205143286557491204) (lf 3162467) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12685090981) (lf 1117009263874179118) (lf 12685090981) (lf 12685090981)) (node (lf 123709085573325) (lf 140751448162318) (lf 123709085573325) (lf 123709085573325)) (lf 62129856946281)) (node (node (lf 1745045) (lf 1409091) (lf 1745045) (lf 1745045)) (node (lf 34638710399027) (lf 9150503900445091135552) (lf 34638710399027) (lf 34638710399027)) (node (lf 15101272265) (lf 127557308776552) (lf 15101272265) (lf 15101272265)) (lf 16980549845)) (node (node (lf 1466531) (lf 1080980471888609364) (lf 1466531) (lf 1466531)) (node (lf 1441187619047669808) (lf 828737103797354504) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990887) (lf 1153024870645727282) (lf 1990887) (lf 1990887)) (lf 141304224751809)) (node (node (lf 103915460059301) (lf 9150593950447406153752) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912455614601) (lf 140753327775852) (lf 114912455614601) (lf 114912455614601)) (lf 16175145189) (lf 3162419)))) (node (node (node (node (lf 1138823) (lf 3506497) (lf 1138823) (lf 1138823)) (node (lf 61026184060943) (lf 864793394579767354) (lf 61026184060943) (lf 61026184060943)) (node (lf 13893214411) (lf 936845488643506184) (lf 13893214411) (lf 13893214411)) (lf 16846282987)) (node (node (lf 1417349) (lf 3375473) (lf 1417349) (lf 1417349)) (node (lf 65424767508519) (lf 9150449851752004452406) (lf 65424767508519) (lf 65424767508519)) (node (lf 1744981) (lf 114360350670886) (lf 1744981) (lf 1744981)) (lf 132507057856689)) (node (node (lf 10330573011789929414664) (lf 954870335869190202) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1548349) (lf 9150539933640156676168) (lf 1548349) (lf 1548349)) (node (lf 1810525) (lf 1153029267752779812) (lf 1810525) (lf 1810525)) (lf 141303956300021)) (node (node (lf 15503515783) (lf 16912769148) (lf 15503515783) (lf 15503515783)) (node (lf 581699) (lf 129756533358700) (lf 581699) (lf 581699)) (node (lf 15906709733) (lf 140751448539196) (lf 15906709733) (lf 15906709733)) (lf 3326211))) (node (node (node (lf 1122437) (lf 3440973) (lf 1122437) (lf 1122437)) (node (lf 1369155863667154990) (lf 1135023665873649748) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 121510062301381) (lf 936856483759947784) (lf 121510062301381) (lf 121510062301381)) (lf 132507057823917)) (node (node (lf 18254004238) (lf 3506553) (lf 18254004238) (lf 18254004238)) (node (lf 135802505322663) (lf 116560447045686) (lf 135802505322663) (lf 135802505322663)) (node (lf 974871) (lf 114361021759536) (lf 974871) (lf 974871)) (lf 16846332147)) (node (node (lf 1810593) (lf 1116998268757762112) (lf 1810593) (lf 1810593)) (node (lf 1581245) (lf 9298276018015710412876) (lf 1581245) (lf 1581245)) (node (lf 2072797) (lf 1153019372550635562) (lf 2072797) (lf 2072797)) (lf 16980599027)) (node (node (lf 15637717129) (lf 7379517368183718068248) (lf 15637717129) (lf 15637717129)) (node (lf 8412670172896167502018) (lf 950363986388828202) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449927719) (lf 1153055658179723332) (lf 7449927719) (lf 7449927719)) (lf 3195157))) (node (node (node (lf 10134560903) (lf 3391835) (lf 10134560903) (lf 10134560903)) (node (lf 102816619585683) (lf 1116994970222805038) (lf 102816619585683) (lf 102816619585683)) (node (lf 114912858300559) (lf 1062937482520002574) (lf 114912858300559) (lf 114912858300559)) (lf 13503521126143666995246)) (node (node (lf 1243039678253408260) (lf 1116999920173121560) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 106115288719513) (lf 112162668904506) (lf 106115288719513) (lf 106115288719513)) (node (lf 8120901717) (lf 140749837697080) (lf 8120901717) (lf 8120901717)) (lf 139104933028083)) (node (node (lf 15100813465) (lf 1117004868713644108) (lf 15100813465) (lf 15100813465)) (node (lf 12953575611) (lf 138552693194836) (lf 12953575611) (lf 12953575611)) (node (lf 843877) (lf 1153024870511509552) (lf 843877) (lf 843877)) (lf 141304224768237)) (node (node (lf 10994736881380117200906) (lf 8265060162915189489688) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 57729259987013) (lf 950367286131720252) (lf 57729259987013) (lf 57729259987013)) (lf 66528037642313) (lf 3211559))) (node (node (node (lf 10268778629) (lf 3309923) (lf 10268778629) (lf 10268778629)) (node (lf 16443187365) (lf 1135030259721961518) (lf 16443187365) (lf 16443187365)) (node (lf 132506252353743) (lf 1153018271562596372) (lf 132506252353743) (lf 132506252353743)) (lf 1657386792662171752)) (node (node (lf 1677910023) (lf 123158389325870) (lf 1677910023) (lf 1677910023)) (node (lf 67624059232307) (lf 9298086860234290741312) (lf 67624059232307) (lf 67624059232307)) (node (lf 14564270233) (lf 17181573280) (lf 14564270233) (lf 14564270233)) (lf 8121147447)) (node (node (lf 1315106069256880132) (lf 14228414548) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 141300197744829) (lf 114358336774152) (lf 141300197744829) (lf 141300197744829)) (node (lf 1925315) (lf 8707709980683172020280) (lf 1925315) (lf 1925315)) (lf 141303956250849)) (node (node (lf 11879686309) (lf 9298239960631389061144) (lf 11879686309) (lf 11879686309)) (node (lf 119310502109321) (lf 936830095480487944) (lf 119310502109321) (lf 119310502109321)) (lf 136905372803273) (lf 3326259))))) (node (node (node (node (node (lf 90119) (lf 3277113) (lf 90119) (lf 90119)) (node (lf 15906218149) (lf 100067101294638) (lf 15906218149) (lf 15906218149)) (node (lf 8560262142083443769540) (lf 114359947821064) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1925227)) (node (node (lf 2885804043) (lf 3260777) (lf 2885804043) (lf 2885804043)) (node (lf 846777896962130068) (lf 16643981358) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 1008921229322191048) (lf 140751448211476) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 141303419363565)) (node (node (lf 12282175639) (lf 878304194132918326) (lf 12282175639) (lf 12282175639)) (node (lf 105016045559979) (lf 116561118134336) (lf 105016045559979) (lf 105016045559979)) (node (lf 778315) (lf 140753327358060) (lf 778315) (lf 778315)) (lf 16712130743)) (node (node (lf 1876133) (lf 15033720928) (lf 1876133) (lf 1876133)) (node (lf 141300197744801) (lf 950356287928270862) (lf 141300197744801) (lf 141300197744801)) (node (lf 1876069) (lf 1153049060304551992) (lf 1876069) (lf 1876069)) (lf 1157563659344281792))) (node (node (node (lf 1335435) (lf 3227973) (lf 1335435) (lf 1335435)) (node (lf 61027123585067) (lf 12483657786) (lf 61027123585067) (lf 61027123585067)) (node (lf 59928551710789) (lf 7231952413996934955016) (lf 59928551710789) (lf 59928551710789)) (lf 1941613)) (node (node (lf 3154239499) (lf 3178869) (lf 3154239499) (lf 3154239499)) (node (lf 93696104730989123407757334) (lf 9298059833138968330294) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704738771141) (lf 801734202898137130) (lf 134704738771141) (lf 134704738771141)) (lf 141303419314353)) (node (node (lf 101715631349897) (lf 1135009371618508858) (lf 101715631349897) (lf 101715631349897)) (node (lf 173731159212093) (lf 131954818023496) (lf 173731159212093) (lf 173731159212093)) (node (lf 8389369941) (lf 1153052357497307172) (lf 8389369941) (lf 8389369941)) (lf 141303956185273)) (node (node (lf 15637733541) (lf 1080958478770372632) (lf 15637733541) (lf 15637733541)) (node (lf 1613893) (lf 950356289404665892) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 1153051259596275772) (lf 15906676933) (lf 15906676933)) (lf 3547567))) (node (node (node (lf 1351813) (lf 3490127) (lf 1351813) (lf 1351813)) (node (lf 131954281685164) (lf 1117024660526923888) (lf 131954281685164) (lf 131954281685164)) (node (lf 14832738501) (lf 1062963870396416008) (lf 14832738501) (lf 14832738501)) (lf 139104127393965)) (node (node (lf 1812111379) (lf 3416479) (lf 1812111379) (lf 1812111379)) (node (lf 1515577) (lf 131953610063926) (lf 1515577) (lf 1515577)) (node (lf 1777815) (lf 846774597218435122) (lf 1777815) (lf 1777815)) (lf 2007157)) (node (node (lf 12819112087) (lf 12885450816) (lf 12819112087) (lf 12819112087)) (node (lf 1548461) (lf 9298167932724164952142) (lf 1548461) (lf 1548461)) (node (lf 1585320401457348696) (lf 1044949474168602666) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 1135045111048913082)) (node (node (lf 828759099600830600) (lf 9297978751853001097240) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1630279) (lf 1071972721200316458) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 140753327751276) (lf 15638257863) (lf 15638257863)) (lf 3424537))) (node (node (node (lf 11208417415) (lf 3375457) (lf 11208417415) (lf 11208417415)) (node (lf 12416606357) (lf 1116998268757737518) (lf 12416606357) (lf 12416606357)) (node (lf 131405532684431) (lf 1153018271159943182) (lf 131405532684431) (lf 131405532684431)) (lf 1080995317913796814)) (node (node (lf 10268876933) (lf 10201096216) (lf 10268876933) (lf 10268876933)) (node (lf 16711688377) (lf 131953878499386) (lf 16711688377) (lf 16711688377)) (node (lf 8120901705) (lf 140750106132540) (lf 8120901705) (lf 8120901705)) (lf 139104933028069)) (node (node (lf 303139) (lf 13691543628) (lf 303139) (lf 303139)) (node (lf 35738356260921) (lf 136355548954736) (lf 35738356260921) (lf 35738356260921)) (node (lf 106994141370981130044981282) (lf 1071971072335527984) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 9445872513900345131196)) (node (node (lf 1053944578930204834) (lf 9298086838244058185752) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 12101532535098123534404) (lf 140750105600060) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 13282196226605860028488) (lf 3195179)))) (node (node (node (node (lf 548875) (lf 3277117) (lf 548875) (lf 548875)) (node (lf 26941189349391) (lf 116559775957038) (lf 26941189349391) (lf 26941189349391)) (node (lf 8560262142083443769480) (lf 1153011673687425032) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 7315742763)) (node (node (lf 1400971) (lf 3195245) (lf 1400971) (lf 1400971)) (node (lf 1098981675118133396) (lf 7822257256844736544822) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1080987069898653896) (lf 792723705108496420) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 132507192074449)) (node (node (lf 1499287) (lf 1116992774085738550) (lf 1499287) (lf 1499287)) (node (lf 138001528610995) (lf 131954281152576) (lf 138001528610995) (lf 138001528610995)) (node (lf 1810643) (lf 1153014974101405732) (lf 1810643) (lf 1810643)) (lf 2039929)) (node (node (lf 10846928735012479320070) (lf 1135039058432458864) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 106115288670369) (lf 140751649538068) (lf 106115288670369) (lf 106115288670369)) (node (lf 7047258149) (lf 8707718990081450033212) (lf 7047258149) (lf 7047258149)) (lf 9482761497348356702400))) (node (node (node (lf 1089541) (lf 3293511) (lf 1089541) (lf 1089541)) (node (lf 61026049777679) (lf 1008918478260535372) (lf 61026049777679) (lf 61026049777679)) (node (lf 1495254455082893380) (lf 8781478916191355863048) (lf 1495254455082893380) (lf 1495254455082893380)) (lf 110016824881924623630630988)) (node (node (lf 9961593105863866925062) (lf 3342709) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 105015777091735) (lf 112162400469046) (lf 105015777091735) (lf 105015777091735)) (node (lf 9003002018649834406036) (lf 114360619106346) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 8892402629997261095088)) (node (node (lf 7969822190145161576596) (lf 900827140743299136) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 139101174472891) (lf 116561923440716) (lf 139101174472891) (lf 139101174472891)) (node (lf 16980386013) (lf 8707709970787567370278) (lf 16980386013) (lf 16980386013)) (lf 9445854497302812229816)) (node (node (lf 12416508041) (lf 837753097467314200) (lf 12416508041) (lf 12416508041)) (node (lf 97926681079912863791333380) (lf 950356289538883622) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369543845) (lf 1062963874020294718) (lf 15369543845) (lf 15369543845)) (lf 3162383))) (node (node (node (lf 1105927) (lf 3473749) (lf 1105927) (lf 1105927)) (node (lf 11289920813158002606098) (lf 918834384642424878) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1695823) (lf 1153049057083326472) (lf 1695823) (lf 1695823)) (lf 9298240007368015970476)) (node (node (lf 12013707411) (lf 3383707) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023577) (lf 7822284280641524072506) (lf 66524816023577) (lf 66524816023577)) (node (lf 2023623) (lf 846777895753318456) (lf 2023623) (lf 2023623)) (lf 68727597867093)) (node (node (lf 12751995030) (lf 1008916280780783688) (lf 12751995030) (lf 12751995030)) (node (lf 1564735) (lf 9150593983432754987092) (lf 1564735) (lf 1564735)) (node (lf 141302345441489) (lf 936846590839504944) (lf 141302345441489) (lf 141302345441489)) (lf 68726792364093)) (node (node (lf 1044936280432230536) (lf 102264782405656) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 15503794375) (lf 116012436815920) (lf 15503794375) (lf 15503794375)) (node (lf 16040911015) (lf 1153052362060709992) (lf 16040911015) (lf 16040911015)) (lf 3178789))) (node (node (node (lf 1677795335) (lf 3490145) (lf 1677795335) (lf 1677795335)) (node (lf 12013838485) (lf 1117004865827602478) (lf 12013838485) (lf 12013838485)) (node (lf 1071971074416623758) (lf 1153024868229808142) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 131957436235982)) (node (node (lf 14295441557) (lf 131952938975299) (lf 14295441557) (lf 14295441557)) (node (lf 16711688377) (lf 8855337980866691924032) (lf 16711688377) (lf 16711688377)) (node (lf 14564368585) (lf 114362363936836) (lf 14564368585) (lf 14564368585)) (lf 16712114389)) (node (node (lf 1351843) (lf 13826023502) (lf 1351843) (lf 1351843)) (node (lf 11806208975238779568176) (lf 116009215262728) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1876163) (lf 1153051258790969392) (lf 1876163) (lf 1876163)) (lf 9445872510601273245884)) (node (node (lf 97318390292645) (lf 9150539907251877609496) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912455614661) (lf 17181597904) (lf 114912455614661) (lf 114912455614661)) (lf 16712016103) (lf 3178801)))) (node (node (node (node (lf 1204357) (lf 3408193) (lf 1204357) (lf 1204357)) (node (lf 61026184060967) (lf 864791195556511798) (lf 61026184060967) (lf 61026184060967)) (node (lf 7181279307) (lf 936842190108573704) (lf 7181279307) (lf 7181279307)) (lf 16846266603)) (node (node (lf 13624500363) (lf 3162479) (lf 13624500363) (lf 13624500363)) (node (lf 31339772796967) (lf 7527136373262611120182) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728707) (lf 140748495519780) (lf 1728707) (lf 1728707)) (lf 132507191877809)) (node (node (lf 31337759301641) (lf 864793393975787578) (lf 31337759301641) (lf 31337759301641)) (node (lf 1126004373065261234) (lf 113263120072776) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 2056403) (lf 1153022670682914852) (lf 2056403) (lf 2056403)) (lf 13872496543863466033208)) (node (node (lf 88859811120685952352403462) (lf 1135043458626453624) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 9445602264933595480224) (lf 116010289201200) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 7852564549) (lf 1044949475376562236) (lf 7852564549) (lf 7852564549)) (lf 3252619))) (node (node (node (lf 2483200005) (lf 3457353) (lf 2483200005) (lf 2483200005)) (node (lf 62126769446959) (lf 1008922876307046484) (lf 62126769446959) (lf 62126769446959)) (node (lf 14027432139) (lf 8707709954294892953608) (lf 14027432139) (lf 14027432139)) (lf 13429788193594314358860)) (node (node (lf 3288457225) (lf 3424633) (lf 3288457225) (lf 3288457225)) (node (lf 135802505322675) (lf 8855392018564662329398) (lf 135802505322675) (lf 135802505322675)) (node (lf 729111) (lf 828759099197292592) (lf 729111) (lf 729111)) (lf 1990771)) (node (node (lf 1319061) (lf 1008913531800387648) (lf 1319061) (lf 1319061)) (node (lf 139100906021037) (lf 123158993305676) (lf 139100906021037) (lf 139100906021037)) (node (lf 1810645) (lf 1153051258119880742) (lf 1810645) (lf 1810645)) (lf 2056315)) (node (node (lf 11879620745) (lf 1008889885857529880) (lf 11879620745) (lf 11879620745)) (node (lf 125908377215173) (lf 950357389318963242) (lf 125908377215173) (lf 125908377215173)) (node (lf 7986815079) (lf 1153051259730493502) (lf 7986815079) (lf 7986815079)) (lf 3440913))) (node (node (node (lf 2617368583) (lf 3408215) (lf 2617368583) (lf 2617368583)) (node (lf 16308953267) (lf 12214255662) (lf 16308953267) (lf 16308953267)) (node (lf 12322920488879339913230) (lf 792721504877281294) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 62129856897071)) (node (node (lf 46730922074131) (lf 954870333587488792) (lf 46730922074131) (lf 46730922074131)) (node (lf 1515703) (lf 109963645616186) (lf 1515703) (lf 1515703)) (node (lf 1777753) (lf 1044936279357980728) (lf 1777753) (lf 1777753)) (lf 13724918087124272316500)) (node (node (lf 1581217) (lf 13423108168) (lf 1581217) (lf 1581217)) (node (lf 34638576148527) (lf 131955623329876) (lf 34638576148527) (lf 34638576148527)) (node (lf 1013430876934635680) (lf 1153022671488221232) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 14020088513050138345532)) (node (node (lf 10994520702000933650442) (lf 105563317338136) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 15503777927) (lf 140749837066296) (lf 15503777927) (lf 15503777927)) (node (lf 1908841) (lf 1153055660998295662) (lf 1908841) (lf 1908841)) (lf 3309861))) (node (node (node (lf 10268778631) (lf 3195235) (lf 10268778631) (lf 10268778631)) (node (lf 12685090965) (lf 1135023662652096558) (lf 12685090965) (lf 12685090965)) (node (lf 132505178595533) (lf 1153051256509267982) (lf 132505178595533) (lf 132505178595533)) (lf 62129856946225)) (node (node (lf 14295408773) (lf 1597612) (lf 14295408773) (lf 14295408773)) (node (lf 34638710399019) (lf 9298077853035035983936) (lf 34638710399019) (lf 34638710399019)) (node (lf 16711950553) (lf 129756332032108) (lf 16711950553) (lf 16711950553)) (lf 16443547861)) (node (node (lf 1351717) (lf 1117009266760155220) (lf 1351717) (lf 1351717)) (node (lf 1441187618913452080) (lf 950360685572194312) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1892547) (lf 1153025970157371442) (lf 1892547) (lf 1892547)) (lf 141304224686305)) (node (node (lf 11611234469) (lf 9298167903037351002136) (lf 11611234469) (lf 11611234469)) (node (lf 119311039013061) (lf 6789041405042750504968) (lf 119311039013061) (lf 119311039013061)) (lf 136904835899593) (lf 3195187)))) (node (node (node (node (lf 1204359) (lf 3522881) (lf 1204359) (lf 1204359)) (node (lf 34637770743847) (lf 900822191598796858) (lf 34637770743847) (lf 34637770743847)) (node (lf 15772278987) (lf 6789203534629336137736) (lf 15772278987) (lf 15772278987)) (lf 16040943819)) (node (node (lf 1679493) (lf 3457393) (lf 1679493) (lf 1679493)) (node (lf 30239992635415) (lf 9298023804341949300790) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327135043605) (lf 1062940782262845478) (lf 64327135043605) (lf 64327135043605)) (lf 141303419347153)) (node (node (lf 10330573028832560988180) (lf 1008913531397734458) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 68723839311931) (lf 116561655005256) (lf 68723839311931) (lf 68723839311931)) (node (lf 6510321749) (lf 1071971071530221604) (lf 6510321749) (lf 6510321749)) (lf 141303956300009)) (node (node (lf 1035927981061849222) (lf 16913031292) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 614467) (lf 130856044986478) (lf 614467) (lf 614467)) (node (lf 16443580645) (lf 8707908141265799938108) (lf 16443580645) (lf 16443580645)) (lf 3350935))) (node (node (node (lf 10000343173) (lf 3457357) (lf 10000343173) (lf 10000343173)) (node (lf 12953460909) (lf 14228488276) (lf 12953460909) (lf 12953460909)) (node (lf 130306155323589) (lf 8560172030501967134728) (lf 130306155323589) (lf 130306155323589)) (lf 139104396091597)) (node (node (lf 149536802717704) (lf 3187075) (lf 149536802717704) (lf 149536802717704)) (node (lf 9076653869361651925158) (lf 9150593966940080570422) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038938879508502) (lf 1044931881311469616) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16443662515)) (node (node (lf 1548437) (lf 1116999922857476160) (lf 1548437) (lf 1548437)) (node (lf 16980123837) (lf 136353133035596) (lf 16980123837) (lf 16980123837)) (node (lf 794719) (lf 1153022671085568042) (lf 794719) (lf 794719)) (lf 16980599019)) (node (node (lf 12416589961) (lf 7527091320773662916632) (lf 12416589961) (lf 12416589961)) (node (lf 7822338331541218279556) (lf 950367284923760682) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7986798631) (lf 1062977069367787624) (lf 7986798631) (lf 7986798631)) (lf 3277077))) (node (node (node (lf 11208302727) (lf 3440987) (lf 11208302727) (lf 11208302727)) (node (lf 133603213631667) (lf 12482723886) (lf 133603213631667) (lf 133603213631667)) (node (lf 131405666967751) (lf 1071944681774759950) (lf 131405666967751) (lf 131405666967751)) (lf 110620845065368920025317422)) (node (node (lf 10268876947) (lf 1134996726496591896) (lf 10268876947) (lf 10268876947)) (node (lf 16711622839) (lf 9150539925943575281722) (lf 16711622839) (lf 16711622839)) (node (lf 5973385241) (lf 855787294031331388) (lf 5973385241) (lf 5973385241)) (lf 16712114419)) (node (node (lf 15101075617) (lf 1117004870861127756) (lf 15101075617) (lf 15101075617)) (node (lf 12953575607) (lf 131956428636256) (lf 12953575607) (lf 12953575607)) (node (lf 876645) (lf 936853187909369904) (lf 876645) (lf 876645)) (lf 141304224768189)) (node (node (lf 90068884532267569981440010) (lf 9150503878454858579992) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 40136939708425) (lf 1062965523153518652) (lf 40136939708425) (lf 40136939708425)) (lf 13282196226605860044900) (lf 3227943))) (node (node (node (lf 13490004101) (lf 3342691) (lf 13490004101) (lf 13490004101)) (node (lf 16443187349) (lf 15033172014) (lf 16443187349) (lf 16443187349)) (node (lf 123709085556937) (lf 8707709960891962720276) (lf 123709085556937) (lf 123709085556937)) (lf 1657386792662171696)) (node (node (lf 3691192343) (lf 136350381572142) (lf 3691192343) (lf 3691192343)) (node (lf 33539064422427) (lf 113262583201856) (lf 33539064422427) (lf 33539064422427)) (node (lf 16711884953) (lf 1062977066146562152) (lf 16711884953) (lf 16711884953)) (lf 7986896951)) (node (node (lf 1315106069256880132) (lf 14228676692) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 106115691389105) (lf 116012436488200) (lf 106115691389105) (lf 106115691389105)) (node (lf 1925283) (lf 1153024871048380472) (lf 1925283) (lf 1925283)) (lf 141303956250817)) (node (node (lf 130304007577765) (lf 131951596797976) (lf 130304007577765) (lf 130304007577765)) (node (lf 128106595131529) (lf 792721504474628104) (lf 128106595131529) (lf 128106595131529)) (lf 16712081641) (lf 3359031))))))
set_option maxRecDepth 524288 in
private def p29534 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x144c3b74e4387420f12720c06909a920a64148e3f913222aa71bc8c10fe138766248bf9012619b2709c36d064122563cf8894970322fc3ed47df8d0e31323cbc7970fbd21fe2b3879f10fd2df630781d8947b19cc3344a378c9222a630b86190a35200e3c38c4c8f83185433447bd982e307470f820d056630ea3d4c23d0cc31f6c45f87ee8c5f044416245af8c2a311a1eec1a107b9164617b83031c8630822a2c7f50f26202419043e38c3607a21eec3dd18960f8c2a244118192092a115c21f0456305a1f1c5af18760f74625841105ea0f8a208c1fd0b5e198460b83dd18961ea460981b5185216bc61d829907ba312c0b4859117fa024c5fc81b904e2015c6228c210822032431747a982de0c740f28e1304e20c5a115c22d045638aa3d0c1e90c423122330c1b5185216bc61d8c1305320f7462581690b222ff410f82f7037209c46228c210b7603240c8862f9c7e092a2d7c3dd18960a0c61a85af182e304c0b4859117fa06d461481b904e2311461085bb01920a5c17c824b0fee1e543ee8e37032116be1ee8c4b182616440fe81b5185205bc02381b904e231146108297011e2ff461080c90b7605a45bf81e903ca15f431082f31892092c3fb87950fba0644208822f009e2fe4016814b01a515161418c3489631a8462643e384e230821eecc130c5e0f740dc8c4487bb07f44018c21036a30a414c8c3b04d630d41ee874d188e31341c287bc87bb06d461485bb0e22162c2c88bfd0f82178c1ed888f0db6229c3c987db036a30a4388858b0b222ff42dd87c10bc60f6c44786db11561e6441485df053a0a6c36388a9009a0f7461e404d874201342d783c087bb16445fe83db111e07f40da8c290e22162c3638b8116fa2dfc1cd83a700720f8c1ee83b3097e215442c87a90f42219c42284b11c82198462384290a8a28f46268773146d198644b86730b762e042d4864d0c0e185430d8c49182e38747138661082a114a720c1fd147512c625984b10a3a14d429584f10a8e2d82454c59117fa10944548c3d073600e41d948a9836a30a414c8c3b0b222dfc1d0804d0b5e0f0c29984af09e213b43398c4d070a1e32447c49d093e30f4405c3a1009a16bc1e147c183fa06d461487110b16200c610859117fa220c3ca880b111e22a436d86d5093a127c2b28c3d074201342d783c5084a09ac3e08635188d221e186866c8f8330d41938365189a1ef635082468c5f304c4018c210b222ff40fe81b5185206e4622858b0e2216ec3de849d093e30f41d0804d0b5e0f141e1842507b609ac2f18c351106221c3ca8799111e201c6268e450ce61a8434a8c4718921d34304862e8f7b304c0dc8c450b7606d461487110b161b1c2c88bfd16fe1f0461e83a1009a16bc3de85df0bc619cc1ed83c3078214cc25784f109da390416988050f2a22a436d8749189a301c1c9878e9c8319cc1b2878d18991ef60b4888111061e4c3ca87db0f7a10440008e408f8306e462285bb036a30a4388858b02d216445fe80390f8219cc2ef888111061e4c3ca87db0f7a1044720c00901b51f062c88bfd007206e462285bb03fa06d461487110b1605a43e087930fb6064472288050f2a22a472086da9c8b30a41698365048d39060fe880318421d247208c470e9a390e1358c349c8316a432586150c3638723e0c39b0b16208c44088a70766177c36d84250c5a1d243278c468f371e6c3e04e3d917e1f92401c1fd036a30a414b81690d7216445fe80c9049e1fd43c98881100606e4622858b0e2216ec16985df06ca19cc123459183fa06d46148591188e16a40d081b9050209bc1428c13188a30d46108c4b02d216ec14b858b0d7238f43a48c4d0d42192c30a861b1892305c11182f90322093471fc7dd11821fda71ec6b902da06d471e8c288b2306d4614828104de0a1461a8c2118961d340b686b90b2238f60d081b91826311414b87110daa229c3c987db0fea1044004824e9c7713bc71cc537095d209e45888269c6f088c6248e370d2a313271bc21f187607f471ac2470706301a719c8911c6322c43e94e2f8b2a00dc0c04e2d8c4a025c0f548798f2e21e42b34e2b97f231240498e298c4207a2328c52b09da155a327c64f0ad61942713c16b00ae08840c94dd79b0a36741b38db29ba3375c6e84e2580a616ec0c94e23873600ec1d98c4b093e2ff26ebcdd50cea375a41bc6bf0b3e1be23d2c3750f4722dc45c8818824322ec45e87a30f4a20dc3e583eb09760482710c8a1106d387e6098c1d0416305a70ecc170446312270dc49509da135270cc4f70efa156270bc30d04c215ec0f64e158af6079a709c62303d1384630f86669c1f0c6c706c7450e861612208c5bb0329102e20884c30815382e1d084a90b560f1230fc61f0c3a146a704c41f0a3618742384e0789fa04ca702c8690bcf231c42545e58bce15742f24e03918e21a2700c415085937fe21084709bfb05bc0b881cc908f1e944234dfb86c229526fcc7410ed919be20e844c8cdb18840f641358cde15cc336412b826a131c0954df78c1e18c26fac5b50c22197a6f9c10902a537c631d86450b0937be040840c9bdb13ac16687169bd714fc26c851f0a9137a6290854a9bcf14842164de59892311c33b8c1c9bc714fc272854c9bc3148429f8ddf89ca15126eec0910a35376e0b5822705ee07626ecc16702f9) (ReplayFast.packedGroup 6 0x1f7c335844f015d284e0ba82ab0e6a0984131801f186a067c0d882e30b9e3114624867911d61dba508c1750ae615ec0cf801f04c1003e30885b5001d28263088dda91d7223c1b488af8fa238dc11e48ad8556221e0ba88868e6b05d439a8887803a00940cf857504c11cd60ba8887033e007c031826117f215ec1078734910f15cc2e781ed1892084460b4307983a05d46098307042a387c10b821317f2312461d8093110d0c1e18388bf0f9e223a09fc037027e2ff2447c00b181a16441348c4a8fe716940058c0d005e00ec01b8c3d17fa0e842548e4c8b23059c2cc817a860f304c60e8175001630340b3859104ce098c1348bfd186a312c3f98307182e1fbc17b8c3b115a31323fbcc3d00923942183c00b181a059c61a803702f21f4c45888910b32223c310861b060e1fda447c08f03d91fde6238c491bca1fd630486308fe7002c6068167183a2ff401b81790fa622c44068c1305e61fbc3d08c168b231f943ed8175001630340b382930b220aa40c785b30aba15842de8c3b0002001c02b8c4917f205f40ed87d1182e230431080930fe207b41848c3506d228f411e47ef8fca1f6c0ec81d70ac2001c0c947a185e60c3461d836906411e7e3e988b1101a0c823c9c16703ad1cd60f68c168b5f19cc3244591801630340b382930556064460943dd82ce05e21adc1670b1e06020eac04b1c15002e0c185910ac21e840d18c290016305c1ee8c1d0b5e075410688eb18760a4c3de8c21111e30d41b6835a8daf1e7c45745af8f42002c60b85910c2231242e7860f188e181c51e87df142116463d081a7188a068c61483dd183a1fcc2da8c490b5e30d41b687f70b2209c461d8a0905660bcc47587ee8b5f1fcc2b1855d0f42069c62281a31852002c60b816b04d60a041418c2117fa312c0648711142a23ac14985af049e1fd43c98881114e1b5c2f2472d8e5a131439a47f38fe630d41358c21142623ac149888f8016305c0b5828105062ff462580c90d72392c4474a138fe630d41358c210f42069c622800b182e05ac140828317fa312c35c858b111e1e4c3f28875001f076c0078566911f1e840d18c29034e3114388858b1102229c2f186d78dae0f6c44747f38f42069c62281a318520f7460e836d0fee09c4625858b0e22164461d82b311d61fbc1798a09189219e411e85df0fe62216458888494131e8415988eb034630a40d38c4518961c440b785cf1412284c0cf801f04c215ec3608a3d0e5a1dfc50848eb8f42002c60b83dd183a05bc50b45918016305c1ee8c1d041a16443f747f787ba30743d081a318520db418e800b182e308417c87ef041a0d6c61d47ef830e0f7460e87a1034630a41b681a7188a002c60b816b03b21f943c987ef101208f419186730cf219ec3a48c49188e1854325435b830e1e840d3800b182e0f7460e816f0422083c6248bf90b9e018c0cf835b143a16bc51187df0fed16be3d0800b182e0f7460e82111892173c0d38c450cf616bc51e435b86b623ac7074a178422083c6248a0797f2173c477c063033d21ee0b587db0fca064c00381da8ff70db411e47a183060f740058e1f14291e463f487971c4d0c1e3a68c4683eb1e44008400b801630a41ee8c1d03ea0dac61d836d186a0c1c0c1816f065f023c0f241f5811e07d461d832f1826069c0c183dd183a05bc43d81e503d2186c3108c490d5e28a4508835b043a1fec5fc432f83ea30ec0c1800b185205bc197829718420c340f281f51876002c614832f052e30841868293030605bc0128e1504c10cbe04781f51876060c1ee8c1d02de07940f486211892085c504835b140d07d60c1800b18520f7460e816f03ea1e4c3ed832f182605a410982990322063c2de80571c550cbe3d0808f03060f7460e816f10f60cbc508487b834e31140c183dd183a05bc33d83e3188d1fee03181e90ae6067a3d0c08f03ea1e4c3ed887b001630a41ee8c1d0c36188462486af0436069c6098169053216f40c841f583060f7460e816f0fde023c0fa8673047a0cbe10d87a083eb023c40481870306002c1ee8c1d02de0cbc51488eb0ff6311c6f2867b0c4231140f585c30b0a096c0d3834f1852304c14c81f5142d1fee0c3818302de186c0f5864b05e61d2419a87fa865f20243f783dd183a0cbc43d86211892379410d823c90f7060c72b432f830e060c0b7861b03d6192c3a482f3065e1fee1918c348fef1ad41c38c068f33313415fc5c30d1a19a20fac709057d06ee0b482970499002e0dd8621001506ee0d18c1302d206ec62283dd183a312433c818304ea09f41328c35189630842c586b90016186c62386af0e9a23bc722400b8016060c179816f03cd002e723800b03e91e56458880c83f3052460341f58346304c0b4827d04f6312c5fe86b901920942005c1a318260f7460e816f0016085410b8bf91892024c310818303d1002e005827d1895002e0d18c130fee1e543ee8169037631142dd819300ae2fe4049800b0ff61e6443d87f50f2620240b7858b0d72159c30381e903ea07e461a8c471cb31d341924e5782de07a272ac6230a35394e09d8c069ca3127424f8c3d1c9f0e84726c4490789392e3c987f5049d392645f87f48f9b048c3d3c7a70f99391e1328c20915b0e041b1479b8db2036c3cd88ac9c8b18242da86310ace223445f88748edf0d8c61d47678ece)) (q (ReplayFast.packedGroup 6 0x2c6068167027e305c0f38c1304561fbc45f87cf02f1079e0d6800b181a31142c7813f182e009412982f3187605d40058c0d02ce05fc0cf85cf1892184411387a082ff018c0338152827f009461d8197001e30a41848c3506ce28aa012cc3b032e003c6148175001600940e6813f186a0d9c3f38a1d05ee305c0f381e51422024c15c8152827f30ec012880f001e30a4622826d18961c440058c0d0b1e04fc3e888c1110605fc626800b181a163c33986950bbe16d4624417f832e091a09fc00b181a059c09f817e804b06b46098025186a31340cb86a7071a091a012c175032e08ac0078c290532002c606816702f21f3c45f87db004a064460b85bd189218840f3480f871a31323f3cc07072631323d7c2f3064115463088229010e076a0cbc17503e2305c3f38c130f5e018c1008c35047e065c233c80f033d065e0cb87e7182607c460b800f18520acc61d8201186a0d9c17b825314b1065e0ba87e718261ebc031819703e2305c0078c2916fe080461a81790fa21f4c46088b1100a203411f8241101e067c14982b305720aec61d836705ee089c169832318921c3c62687490cd61e3c23384d50aa2301a407c1790f9e22fc3f285cf189228240fc8c3a8fe70dec1b147af8fce304c0cb81f1182e2fe43d782291892173c12086688f5f07c460b80870fce304c0cb8175001630340b38201186a1fcc15981790f9e22fc3f287af03b6183c3088c4718921a2c2e7866b033e113c02780ae82f3002c606816702f11fce0058c0d02ce30ec17b81d70fd222c43e9817b0b2a080c62347e783e2305c0078c29001630343f981f917f20c2e02b822102ce1f9c0c9855d0ac205ec18587f68fcf059c3ed87dd117e23043e787e702f6157c3fb47f3801630340b38c3b0532080461a8025117e1f3c0bcc17b0b2205e42ca8c4b0fe6311a3b2c899101d065e0f88c17001e30a40058c0d02ce181c1018201188e30d42ca8765182605ec3e788bf0fb61f940cb8c3b0fee200e0fc8bf88fef021c11081da8edf088c2de887a832f0a640cb4765801630341018c470b2a07c460b816702f6080461a8607001630340b387cf117e1f943b281dd05e6192a3b2c7d3116220343e888c1100a003c6148201186a15cc0ba808717f2018c0cf823f04820a4c1598c3b06ce0bdc19182d30e921c3c401464b8c0e002c606816703ba0bdc61d82b31421112e3df88990fa910e6383837f89f6180c398418182ce08b40c8402f812607a2012c7db0fca065a007c02f188e002c60682691896166401282f3001e059c0c08201186a1d34225800b0fee30320c0c00b181a1fdc0178c47001630341348c4b0b320094179816703021f4c458880d06fe305c1848e5918690dfe3e988b111221f3c45f87e5005e311c0058c0d04d2312c2cc802505e6003c0b38b7d087230ec1bf8305186a091c3a686731bed0c2e71e87ce805f00bc012800f001630340b3861706160c4c3a0830f186a305c61d826704d22ff462580370b3206043e787d7117e21943f2882b1412312434582030016303462585990c96193c2d384251c4630f2017cb7f088e00ba350c865105500be0078203005d12c63a486490ad219a2017c00f02ea2dfc017861b03d2025c28d84b10c9e1d9462643c597021f3a017c6a1005e305c01282f3001e098c18c837f048e002c60681670d3a1a2c6228c490ede18443e788bf0fca076411183c48d43028c0428c17004a0bcc007800b181a059c350864f0d3a1a2c6228c490c2207743f488b10fa61dbc3fbc03704ce2ff23b7c00b06b63032350c0a316fe14f46ee444b83021f4c458880d0649111e21d844b0a3510e610f83c58352304a155c4390a3500960058c0d04d2312c2cc826717fa00dc1318c35001e05d40b381810f9e22fc3ed87e50d420094130829305520aac61d8c13032e305c0f5c1f1065d065e10f82f703b2075c2b08007032d00960058c0d02ce166401b81810faa22643df81750186095406d802b002e00945bf849d093e30f40f5876f182d07ae0f881eb1c5a15ac31183c5088e146a3b7c49f187a002c60681670b3200dc0c087d31162203444887f70b4e311c3a68325064e0bdc1b2876e8fef127c61e849d0056005c0058c0d0b320f147288425188e1d343fac60f0c691a860058c0d02ce09a4625859904ce2ff401b81810fa622c44488263186a003c2b685750af607046228c4d0d421fd462387f70e92080c32547f7801e099c5fe8263186a09a4625856d0aea15ec35b81c1188a31343fa8c47001630340b38599006e06043ea889911561b6424f87f68feb002c60681670b3200dc0c087d311622244350874d0fe907ae0f881ea8feb002c6068167006e06043e988b111221e4c3348c488f2719d43fa46a1801630342cc86730d2a1a843c9488f87a200b23c9cc49188e1d343fa43078736127c1d8400f983a0c1c00782f3055605d40058c0d0f26067c0d885cf188a31242c78679111e305c184830d186a30ec10d88ea911f002c6068167042218443d0c1d90fd222c43e9817a8f270bcc0058c0d00c62fe41318c35111e1f3c3e988bf11621f9440687a1182e083c0438792801f0c1c1558c1d02ea002c60681670e6a22b450881ed182e284c2ba86b70d7e067c625804f00c606c42cc8bf9188a021c0bd87cf117e1f943d7887503b6003c3078c49188e) (ReplayFast.packedGroup 6 0x7b20f4c17303d130860078c2084c305d41304e6d89ea39b2725c3611c9539e60ab880e895f13c429b849501ea12ba73bc3cf09a91bbe3168dc6895f1bbc2574ddf89ca14fc0918b7f1bbd39d62728deb0f9b1f344394e7381fe0a9a71cc537092a03d471c4e71879a1352737c361021e0b02736c52d08fe155a735c82111951a2e1e48e0107d21a2c41d47358e6a0f9a2a4c53f0a9139a637e8716871b1cec1c64e678a5a11d42264e6581aa281a731c73f0e7a161241ac8b9106939865bf811a8f8f1f1c45c881906e121be297886e916314bc3bb85588ff322c43fc472f8e0e1bac3974e5f8dfa1c6272ec6270ed5231627988c49cb720cc41844a38926128a72cc52f09f205742ac4e5787920faa729c8330f6530362788c0c918b1bd44624e2982e638a2428c49301aa1292410c87110a11eee41087ba9087046c52c87b69067233c42143358e820cd4375876887c71d0419a8832824b05cc1f1411b824a12dc08d486f8eee21ba728c7ff1029393652c8818981b125460644ab892a12aa115c4950455227e450889e981b1ba460648c5892a14d44624e478f2a205a71ac4eb1c8d285e71a871681ef03dc50b4e4b821e054a705c4950a6e382a723c11f032e1c5a61dcc3b0e253916279812e9c77124c36784a49c731bd42574e37863e0dc261ac4f9020e0b6461a4e358bce22d21c6c53f09c6148c1c64e2d892a38ea408c493075212823ffc8cf0ffd0e0645a871686fb14c408184f9029e05342ac837d070220440a147cb8a6e1f2a42ac8cf10aa12fa715c2490545388e3f383749c3f0ce418b4e1d892a38e270ac4951c1703ac27984ae90df121427a8554903f208440f47e590de0c7c3f24e0381d237926fbc23506e9379629e834b0285376e039812298970b940954c478ef614bc2ac4c4589ce177438c4c3d8932146a61dc4b907d530d6074812e983b01cc08e454789c2151a60bc4d318270d740a74c0d8a6a12ba400c8b910012ff608f8b7f90d6296645c87c6945318b46ea4a238e0a1c0c2c24a1d8a62281a50bc0e50059284e29e874106721da23f2c7e506e1282611a8cc4940f125425744ab876a12aa477c495095523ae438886e918b03ac257472f85b61cba457c34b0ed122b6164837491571b7c376858490f708dc1ba484d84a60c52425c73b063e1d52419c253062d20ae27f812e902304cc046805b01bd203e1af87a09007058c298814288cf137c24984668fdf37ac1b887e790de1f96438881c8fbf0404082802c8f0313dc3c047db8e0e043c12982db05811f4e07481428f9703ac0a147bd86c21e86087814e8f0305943c040df81ce037c016479f879a103a3ccc3590ea91e5646388c48f0314c43c085588edf0fb439ac84b0d17231c419464b917221322e9c49309b21294258ce051bd5119e252811f1096231c3e2432f89ee0cba21dc103025d0e363aa854906b3380c462432f8a5e1dcc2ac430980da02fa15cc86f10e222f20bec03b02f909b62778537095908ae29983b50959089e16784eb0245086e0478e28841b174c2e884d483cf18843344197917a05e643887ca80d339243e740258b3a1932007c00b004a003c0e3819702f21f3c45f87e5004a003c0ba800b181a059c0348c3b0566284444381e703da2fe460b855118921e640e841e783f20742034c06903ce305c0128c1d032e0834149873502f21f3c45f87e5001e05d40058c0d02ce0bdc0eb81d1010e07e45fc420d801e30a40128c1d03ce305c106836b02f21f3c45f881106b1079e0078c29004a30741b581e7011e065c0128c1d02ea19b40f6861b1bca22bc0bc41e7832e009460e81750436086470e4197801e30a40128c1d05e6065c61d836b03ce305c1848c350f3e05e20c0c2990b7a06020fcc5c911dd079e0078c29004a30740cb8c3b06d60bcc0058c0d02ce08340f381790f9e1f4445f88c10fca1fbc3f881d9182608f430385cf1479079e0cb8c3b004a3074106800b181a0bcc0b38c490c2207643f488b10fa605e20cbc2f3001630340128c1d02ce0c34182830f182e05e43e788bf0fca065c62482110c2207620cbc00f185230d40128c1d182e0db40bc87d31162203419187cf117e1f945bf81970c0e183c62387df088e12c20cbc0250016303460b817502ce07740ec80871c3e1ef4503402582ea065c0f3832f182e0094034ce53186900960fc8c4702f21f3c45f802502ea01a41138c490c221dbc60982b300c6119a113c025032e1a2c71a406983f2311c0f381790f9e22fc3f28025032e05d40058c0d02ce2fe4043830b18260acc32585511892173c345819f0cd6007c034826108d615b421d864c83f305e43e788bf0fca00940ba800b181a059c3078227003a021404681f903b5089e0128803044e183c0bc87cf117e1f94012819702ea002c6068167010e0c2c0ed8c1304520acc62485cf033e004c05142278c1e002c606859502f21f4c4588891004a065c11541e7804a002c606816705e60c3460b81790f9e22fc3f281e7188e183c11381dc8457109431986731c69079e012830d182e002c60682f302f21f3c45f87e502ce079c0eb8227810e200a0f3c025061a079c60b41f997f208a41108c491826173c159819e83cf07e45fc822903ce185462441e7845208846248c130b9e1a2c334413f8f2a1f4a012c7e7004a0bcc61d819702ea))) (q (q (ReplayFast.packedGroup 6 0x62c1534f838a7a0d140a14f818f5a22227bfc46109153df620a84549d1704347454f4b8a5a3d2a7bdc62d0ead3de6316873b0ead3dde1d48cf29eeb0cb40a14f138a4a0ea47894f738a4e119a7b8c6fd1e993dbe37e8aca9ed3138c7b44f6d8c8208227b5c04b1c853da626e84eb13d53d9e29284a487e710041f984d48b8f171c2e284d49ecb147c2524f6393de13945a74f61907610c27afc16b02f93d760bd813f827e0c9a5fecbfd1bc13d6e07f811e9eb30ea42514f578dfa2af27aac717057215227a9c4eb10ca296438c84bd023d38061d48e009ea311f42ad412583f604927a7c1e30b093d3626e8a178d9e149c50b4e3581fe38d27a5c4830ab53d2627a85589e673ccc2034f47912a18ca337c63f0cdd3d1629c863f08993d0e36787169e8317240cf4f3f802a020a79ec09300593cee2eb82330d0521fe11c80be802321fc0378010805f094c0174f3988c2123279bce9b0bc53cd6301848e83d3023c0f447c38ffe1f0a799c0431c853cc61d2851a9e5f16b437c4f2d91820ae46f54f2b90e61eec05f4f298bf21cb20cbc0730bba065a793c18705213c962d286150b093c8e0bc81229e43180c3994f1f82ae28aa0e7c86b14b2219c3ff80ff023e048c06a806d0516073c124818b05493c766ec882d905a1f6278dcd61093e31f278cc5ff0e593c5e2d383c09e2b02c40a64f13894220fc2194e018a4a380441f84a09e23016c05a4f0f91d61522786c2e902553c2e08381329e130f342344edf8a1610c2215c62d1dbe10aa783c8cb11d6152a782c41510ad3c0e02483be9e0316ac1e144518792114277fc51f09b20ea47474e918e823a42337c4770cdd3bf603682c702553bee12f86c49df317e42c24ef7850e20dc1484ef5820604ca777c0e91ddd3bce1e6848a9de318543264eef85da04aa3b7c3a90a4a1dbc2514a17942e1292776cbfd0a913bae02483c09cd739ac3a84ee981660532773c08d01453b96242853109ea155a771c83507d13b862188edf8a161d4276ec27f04f2050a76dc11909493ac627486c709660e9c1f68eb107d13b6625d81229daf066c38585d49dab1c1c3994ed38086020a768c6030bf20f02765c3390e823b2a767c05b01053b3617587329d971dac3b4851b0b4a186432648518d8e2142764c4bd0e2d3b1e26787329d8b1c2412b86c49d8737740514ec189da38e275fc5851d7b107c33184689d77094c725802f862e0c543a2802e832f3a7c0cb8e5e9d7300fc0414eb78aea1be212ac10b04a93ad60498e289d673a7c0cb8dec8c5318a43a84eb189761c440914eaf89760fa2756c03d014600740414eab8c4e19fa732c6c71cc9119630f84650845397e1668e5e9d5313bc71c4ea7815a31ca752c78d0ecd3a8e1a5876c9d43026c0164e9f81fe0b340914e9d8792114a74dc85d11053a6602183be9877177461d487d822221f274bc4f70efa155274ac4f70ee61552749ce430b4e16ac3b64e9186721db2702cdeb1c0a128241fc83f109d3a3e25185e710d2152239ac52507521cd42514847908e228a746c0f50df13a2e084802c9d1318b433f4e87898e0532742c4fb0c063a0e450840c84ab09540694e818b560f0220ec41d08d10e0626f86cf0a4e129423385e7097a0e0273fc4f7116714c42ab43df8dfa137c24986cf0a4e37b445988b510aa179c1ef84a09cfb10542294e2f8a3e1b3c70fc5491c0a129270bc10901a537a62e7819e85fb12cc0268290801f0bf442b400b801e002c1444b7d87c22152467c5a1078118be0cc862e87cf0f9c38948c78bba0fb2460c6cf1bd922fe0918a59117d0f9e25c83e6917f21ac2a648b98e82387a228c41508a122de2eb81d09143133c3984187830e0614721489b8e0e1cc244cc3cd080d225e03084d491171b1c313875090fb042c01648778a7e37a2090c4e90241174e28f85d286fb05841be47f782ea385a0bec59b02f91e4e2c48792882305a43fb416d82da104243ac16b16f921c60b38e2e831f05a40c7454d8a7e1532127c16d049d09360b6824c84a305b4128424b82da092a0c9c169032506460b4819083b705ac0ed41d782d6075a0eec16b03b907660b581d883bf05ac0ef43af87360eba1d8c39b07610ece1cd83b282f7059c0bd44538a82114a252c4930949128624984a08a9714fc2a544578a82115a228c54108a111562a0845490b321c442c483990e220e242ec8c110b9209646088248fa323043e8483f914220fa3dcc8a10f7112fe45c84be90cb22e445b482f918e20ba41dc8c71075215e46788568fdb233c3f648139026226a431c813111520b6409882c879721941e547b190ca1ec23d6c8650f59201e44c88068f7f22643df4567917e159a0fac8bf03e9218645f88968acf21d42b3485f90fa159a42ec8770acd1436430850c90b7217c286485990c6143242bc85b0a1920be42e850c897f216425f479d90ae12fa1e5c82f079500463ce80108a8f16ec0cac169032914ce29f8546895713bc29984aa9cf70554081814e9bdb1bf46f64c3582c630d2136c49504d907e60b881f88aa305ac2a8402f82e600ba21cc2df0871086e0b9821a8cdb05cc33643bd87420ef21e1c3a107851b1624c86c481a7126c069419f82e2067a0f2c17303c912ce24a84b2895b12542564423874a108a1dfc3a1077d0f061d083c087b30e8c1ec41ed82e6) (ReplayFast.packedGroup 6 0x403418a4aa584a60c54143808f008e028a4ecc9d9161e03a40aa84250e1e3e0c3c281550206053419e82e518960e6401e808d047e028a4f6c34b212527665878cd316be2adc55289d901ea27b255bcaa513b2429a552c33d13b22a940ab81430a6e27b64f68fb116352a960ab8e79156e14dc4fec33d0285276673c89fd01aa3bfc4ec8eed154927f627185211cf2055c7c18ac5164a38143678fb113f92c9673c81571f062b145928f2d13b12b1624e84e30a4242843678ac499a72d7c6698f27214e035427180f513da0b34854c0ff17f9429e73c80f5156d3c9e66990a70d8e39e471689ed156e0b340ab8f830e1e0b8c3c28cdc99a7334c79380d513fe3bb616680ff1dd93c9e73c8ac6819b03340a74cd3867a429c3678e7902ae3e0c56289fd059a03fc24e86c7084a3bb424f82e31e4e334a066c151011a0332853c4e30a42152443588651cf22b1c6f689fe9de71034779840aa12b148484a50a59d52393c20550a391d63eda625c16101d2312a7b5c5a71ed5428655b8aa51c0b0ea4702509f88da11c41e6848ea13b01cc758509b874e12ca17eca0709de0bf284cc05f033d425e0b78286a12b0f9421950938a7a03d437a82fca1230dd4847c81b0f7202f2846c6591efa211c33f508b8cb23df44238e889efb19647be4e479c8e0dca3cfc4f508f21e7a728c3751ca20a8a844c249051d3b7e8448ce48a0b141476f50899b4e154c6cc50558a6213b482a4cd189d60b3c38c4ccf99a2333c17b8ca8a10f1bf4550508585ae060c0e350838746125c26a50759fa213cc7409074a1031304266812ea0ff05d40b882c28ebf14f43af81429af31684721471b9a9a35e417c8d9c8e2b3df44238680896b1c5425a871aa0fb17743b7507b85220a1c35f8260a0f30ccc3e9507781023c3283ac0eb1c3941ce07482e9025d40868108de4a0e314dc199906f81ea050a836c4f508f2155a835c6c720d314c427680f5140d419e2928f58819b0434066802c9d6713ac75944658a2211923b7c4db0edd1cd626d8734a0cb163c0bd4f639ed23d8a72fc4eb1cbd3a7e2758e9ea0a70cfc8294fbf82063efa0f2c09303c905f61b083e282cf059c0be41eb82e607aa747c4d90a3e3a3a813c4ed204d40960b190249d2b14bc74a4f9988de11b41ea8f98a0c705540a150618a66417e436889f0d05417628d8465812a119221dc1550875416e14882870d7e1be282cc3a120af14dc82ac0f509593a7620a8e9c9ef30c7c7bc50538eea1bac3b350518efe0e62827c5291dc13f4629b8fd09ccf0e841d28e668a5713b429588eea09b0cec1cc504b8e8e146a824c0f51bc936fe6df8d630cee3702823c66908e141164ca90438cb224127e2cfc51301410612283989faf3f5c1044def89fa0e841d186011bdd40fe29e903d874a125c81dc7410a353d161d083a51e893f462798fd09ec3148420a8f611bd540e632083490ecd40de27890358a6e12b2819c4ff092e0e8c383810709a940c6092831aa05f24cc1d48934a05b25ac4ac83a912fd40ae1678fa4a0530cc4735c183051112962938e6b0949226623d8898a04f14ac2564ef98bde3be23acc5c30c3a16123a9c7530a0a1d62812c5311fd938be2718e2e9c9f01242d38e4ea0471a5409a5021808a038c0164e2582ea05cc18d4125811e04920b4c1691c491e6e35c879a80d301a41284f8f9f1e177a225c44b01b1407e80c8dd8a03b01ac016501b8d72094236bc6d70fb140663d687d6a02f15cc32650158c1e076a809c8351cad40460618e490495403e3048632a01b07dc14342fb878a3ff2007c2fb001d402e0298ffa844b089404381daa013014c0ca5007878a05ea802c61103b53e462c786790b6a3e440bd50038cf240062da85e09fff1e2c375878c9ffb015c1178ffb8b7a064a7fcc6731fc93fde02b85bb03253fd634981349fe7024c3364ff190c61f8a7f7c67302693fb627c85589fd700cc6ec4fe987f601327f3c55d0ac218ca22ac65908a93f9630a86489fc713c429a86e911dd3f8632984709fbf0ffc2d0804307853a0e27d8e829fbb058c7724f1389b63c4a7edc4e11f4d3f66270854c9faf023c0f64fd58bf21cc27e9c0430b420ffc1e04d019a0a330c33d8d009fa303ac2564fcf913e21b27e6c3db0c093f2e2d385ab0ecd3f261488fc7819e09827e2c9830bba253a7e1c80d1c6237626a2c2f91a893f063dd88729f7f056c0a74d0f82de05cc6874fbd8a5613b42ac45c58b8a1c327ddc407038a10227dcc4e30a913ede29085489f6b02cc058802c9f6702dc6304fb189ca01cc2a68b7f1d3d0f2e4358de0873b0e742dc83cb111217827d7c4871f5b1ad423086ac9d373a6c2f04fab82e205bc0e54fa98ad619aa732c53711dd38d64328a591cc908ae27784ab04561b1c06a8e349ec33d844344fa78a4615227d2c4eb023d065e27581969ccb13ac6f68e65023d38d637e8e349f4737c43b54fa18a260c627cfc20d033d3e766f981531f371344086846b1f3310840164f978c32108a7cac4ef081d3e4e069802c99430854650485f808a012425645098e761d5220bc08d01690e5e2848415082e215442f805507950cb619683969f2317847c7c8630fb13e3629d8142996b32d465c82f919493e2e26384d108193e262c78dd9078a064a70fc51f1c3d3e1e0ab8f829ddb147c26c8eec9f0b)) (q (ReplayFast.packedGroup 6 0x10428edc677201d476635d86c1051d1ae635c824ea3af166401b8dd8a36f0a5c8db47eb8fc61fac8eac193000e076a8e9c2c922e13d6e1648f5a9bb713a46ed51d18f063d428e7c05b082d3016212849d07523c0c60251cd8eee3d428e5ce0b04f21f2a8e4c0c901b1471e8e08ef3091d471661c83e51b29470e1e7840ca38313ec27b848ea37f107c23851bd8cf219ec6e951bb84121db46fc873f03d946e643b8fc19f8202f28dbcb811c9240242b1824ea36b35a433c8dc2819b04dc06648258b1a05a41d788250fb946ce3e88dd8a363024c0f651af80b6020c00a80b4896f12dc25d83ea93fb055c4fe411789d212ec08b83ea9897040c625833d01d2053401e8f8d1dcd27f629b80f513f946b627582cf0e2d0de673d906306f210ea8d5cee7029946a602b82150325469e29e874106721daa782c5410a423c12861d0c313c546961aa887aa347056477251a18a6205942ac519582b2053a8bfc3e5075d4106186866c85df0bbc820517186a238da797c0e91f0d0a2e797828aa0cf45c48ca4f9b89b245fa77dc7091df52c662718b189ef3136c83344338c4a10ca283c2b3061a221c50881ec872f141c1cb4e35859a38d2765c53d1d950f7e07f83de84570b341154ec782123e6a374c5291ef112ae37484aa9b5f130c7634dad9b6236bc33a8daca33f173c0f35139a27221ca8cec5ff0e65466e3828732a33323ac7d34f6589b23d928cbc4e51f4d464e0409192a2bf17748af51958a7a03d437a90ad1d213a4e0248e92918f0ea4463519389fa3e2c09851918e823a4434f8768a31f0b5c0e8518d830629328c5c183146146260c18a149e63125c7984f2f9e5e0a1a7b2c6c71ec9461e2e6866a889b18fc240844ca12f05d484b51858c8e1db28c1c441081946060c18286a2ff147c250517d893612641304ab7893e2aea552cab7154945ee3008406917f01cc45f51799b3a1d346e351718e821bd48b8517788921d9a8bac4cf00d545ce4128882a2e314ec24a80f5055612ca8b7c0e304a930ee0398c3aa13b03d484e516d85ee34e28b5c6cf0e2545a603980be987b16147068c3ca2cf0d2c37a80f5215a1d9a12ec25d01a53b8e7718532a0c31774830407d85d201f28b2c3d309a9458e16c80e9025545862d38e42a2b7456c66e515f80da0faa8aec59502f5270e16582cf1385456e662836d19cd281e40987e2895b12b47408a069e1f3c3c40e5159801e0a8a8abcfcf0d0145560ba81730629454e7e58e42a2a30f241f448ef8b4e169447748478cb2211a8a7c8bd11d644b28a6c6a70f1d452e02d802c9e8713747a143e78d9e0f9a215c5290855077e11481de81db41941e2854680fb01f4076812aa29311047815147903e37da8a2c52722871b3c4255141846a02fa89fc56f00590e3618f838ca27b1b1c827513b8c5a2922813c441204d44e640f8372a26f14b42418556a26b14c4899c333028544c66ee8422a25f03547a6512d89c63e9a895c0d51c77149c71d51298a4e212a893c31f0e76391c3aa512588ea155a771cee310d5448e40987d89eab138c7aa48478d02211c22b4ec9896e3b22890c3a922410f9e29283a90bba0f9a86ec2e921b941e6298816320f1448626e85250941447e1d48ab4a23b0d2c86e4e778e1639da88dc23b16bd446624c870909a9445e11a8a7ea22b07dc84943e789ce0f9a889c6f30dc616127e1c3cd08f213d43cf84070b563f0c3b6511186961daa2aac4f508f21552887c2090c4e10c21f3c4a1109e179c71088b507cd1e963d28716a21b0c64885c6250845442611a80bca20f08d44d7510584a640a2827c7951076413a50ec4ed1439440e27a83cd08f21022447c3a3111d3b8641d87951dc144063d980bea11b08e48464f598c4e10ba39ac5250bba3d6439a85e7097222d462250ff830628aa799c0f510bf14c4276885f21ad1e7e23c83cd09ea3ccc3cf4fc38b4e167420343279f860c9a87ec81906e921063d38840a1f7154c20750f9814a02f287bc6411d2143d637e82cb0e2d43c607a90f0a1e71b3c3aa50f18dee3872877c6f10c8a1db2876c51508e143362b490cca1d715dc2c0870d2105412e2c0857d074a412a874c1c703f20742823c577074615f41d29046a1cf15c42bc817102de18140e450e588e21a4c23550e38d9e2d4a870c2e321bf08fc1cc485b80e6302225fc4bf10b51dee0b283450ef60e6286ec18305213f267e48288a15b14dc2598e2d215a3baa86dc5690e194366360870ca1af13b450e8e81204d10ce04b81ec885f10bc2818432a1ab17746e148cf87f2233a7e1c59b1f8538ee26e8e3aa1a719cc3c250d188ba146a867c03b0b363c741d850cd8ae6192230dc61b03d93ece6048fb31989432e3c190c984860e62863c6bd0e8d43161e8807b0819430e4f983a913b54306103864ea17f15ac2bd86f8a17b07fc32750bb839242640e850b983e2424a85bc5ab216b01247214f83a1563e0a15ac2b7056a1352859c9f9059a2b0a858cd571b1619e46c350af8406193a856c5a50b4e12ca855c56d0af6192258cc4dd09ce2c62853c3d1081d428636385d2a127023c051500d83c20c627c1c5a50df1200616686fd10ca20046f682a30d8e09241454f278a6e146a285c8690a1620ec2164eed8a6e12ca669c073154d2c9615981c8963718e42c24ac5850e0c4c1044ab784a6) (ReplayFast.packedGroup 6 0x2d04538823501fa2cdc0ac826d0f7a2abc1aa8ec11f860dd2136c0fd166e05645388235039e278c07d8b410a7a0b3c1b28add06a609b458a80730c5e2cec45891cd098e46540a68363235e0b5c600462f80e60b3c2ee8375103220d452c8503896e376a136ca710a7a21bc8368b3b026a2cb432c8cd919d60b5c1b140fd839e278c07d8b4106ca03f47ec8deb162a3aa459741cf81f648645a040fb81f6073c59740fb84da03ec4f184f301d6472c21d426d82aa03ec4f141cf81f6278c26e86cf039e2cdc6f5886910d61e54432912921ea2b748ef8aae839f03ec4f1874909f203a483c8755087503ee3a4870f06ca0b3c275826d165e1b3c29381cf15ba1d5489480fb1196232459b81791042219487d84a11d9212d458a83e5044d09b61b2850302b2044c3a4870f06ca09b487d86511f7a2c543c3847d0d5601cc8358eb3155e043c0a68a71235e08d45ff426d86ca140a0e7caf9039e278c13681590a072cdc07e912c84db073c4f184eb059e41c43de8b2f155e1b3c37e8ded142e22f406a88eb226a44b459b41cf866605548ef90790f962abc59b8b2f030b1bf4165914f1e8503f64358a5901fa035407a81cf165d03f61368aaf10d6296441a886515f20b3c0c28b2f01fa14dc58a80731bb63ac4764426d90d6296443288670ffe2be42a184eb059e1c3c37e80ff21ea397c74f8f5b1f621b1c2eb806d01aa2c547168b2f1e5a2d041a5826d15ba0d44151918b211109b61a5853d142637e43c69191214906163878184839f2be4275870f1eb62abc0c2c2d701f503f607a886b10ca2be41678e2d04da1b1c2d58ded235a2abc37d84b90a6e13bc24a8873103e21a43ca8867106625ac4b3810f0e2e39dc7388153165a029422985030826146c7068e6315ba212c5a040fb95f22cfc07d8aaf1e5a2d041a5818481f72cfc57c8deb10e6207c4358a5910d2179c28f82cf09c625ac4b2896712d245bc0e780d501e240ac7308f53094603ec07e85d7074e00d41f2917f162a208c0fa8717010a00b431784c52189073e4358865167e2be416781cf0df6043c8b78873103e0b3c4b589670e2e054c317808d005a02745184717869e48f41ba41cf9e861c5c5a086c70696462c14841859bd621ac52c8865093a0b3c27186fd21ea03fc7d88e5f1d3e3d6c3638b150bae01b406a81cf052220040fe8187030a0d3c0518f8b011a054a3aacadd16821d543b98b368eab0b1c18f85270e7637ac3f7886906a21e54557875505b61b3c59f4773858e1e8c4f1923f155e0b6c59f86cf0ee644a291fc4df22e2206452c8f5b01aa14c40ac8143068e28c23d1c2c705da0b6459f8aaf09ba1b3c8b887a321e91dce466881f0ee629c287dc4f523461e1c8f24fc39032296416780ff1f8613d46ed8b149f8703fc37e881914b2219440a82cf06722cbc26e84930e8214bc72f90f50bae1b1c50987771676311458a8fc3165a15048158e9f10aa035403683c721f6379271ac0ff1c6948f611a8a70a47741d41df48b382c622ca790c4fb0e0e0b7c7905239905a059a91bc063016900460388010a46b00f4041523380e602e2918ce8b09a904ce27f81329c0f0f2422b42f18f76207c1ba80bf058e01b4703413385e204ca917c23506e50de629b80eb09e60de2916c2cb22e148ae0a69229804600a405a51778e7a3b128b3c53d0dea03d4259834b22ee459a913ce4d02354836301920ca44b057c62352239d62035408d811d0e22045a910c3db07523c0c6774e0189ce1b3c700521f9f82152a90ec3a922a1486e03980c0a4330554701521782aa478a90ac1631c05484e07a8e1ca1fb296487e52118f0e4092907c4fb1ce105860b08c4aa41b13ec207520b88c204d28bfc58d22fd48262b18194a3ab16f4308822323a910465c08e3d1c4e1584208520782aa05325fccbf907ca31c2902cd35045e31d2901c59d0c9148066d48d43044634c2415c2e90203020470340e1820203844154105820a3ba2730ce610a913cee375839985d63c6219fc33f0eea414c39683990c4e3cea8ffc021004e02d2897c6fd225d3b86292862d1e861b3c77088b4a3fb040c0a64847815a211a8fdcb0d0472299a540c2351501025604a80b4a3f303a478651f7a262146a8c3c5991fd5366e26a861f230d108e30f845b08451f6e1b087da9b2f366c6cb86751b3147d606a8f869e3b00ec1d7cf1d075d45ce806802c876300c42c583e5093e0ec48b985e2a3e700cc80491f1878a3762892c2170cbd14b62969124a333466446551ef8f063d2a066c0f1019947b60c1905b1dee15a485d4f0f9e1e0dca3b9c31f06a60dc219ac7730a5e0cd28f5c1590f7947a627b877323c9479e27b91e58a6205642ac51d38a46139478791d28fbf05848f0809d01321f7a459c4f91165478e08191e181d220ae176882aa3bf0d8473d4ee38ee20cd23c8c3631cf51dae08791948e5f13dc3b9872e80f3041403c8e068abf03fc166811e866f0d3412341d98e820cdc3b541d789c20f2477140698f221042006c1d703b2000c006855f0aca01a46ec48298b2e20a2112c60f044920a624f830710521b6a655ccad19be0bd41818caaa16b168485a4cad85ea0be465641dd8c1e0772650ce331bb10bee17d8dd898ab31546618ca118bd315662a8c57843a08bc64c4c5598ae085c62a51dd8b2a37643e78e3d0c1e)))) (q (q (q (ReplayFast.packedGroup 6 0x121c46d83a1003600a401190cb010623f405a80ad17f1432e1e490cb09ce0e84422883507d20ea47e88970a19710541e490ca91b7105427383c911b60fac41888332197114c855c0ad11f9236e036807311b605548fc505389de4162819c6cf12693816276905899930e841d184f5090a45ea323c4d91c09075e4b781d72066191a656ccdf195a33227b0c4af12e1191e4a4898905e615f42c084af12fe191c3a38f6112d614ec7984f619bd621a441d851f067a0bcc2be8029082a23dc11f818303da443a323c989095e25fc82986270c8e3d844b546478c8e23da841c8671f6d410e6738cb305f23332722c1030052008c722503383ae3e963c089488f231df44ca41d783ae23a41b282f320661e427b2c10f24553a9e25789748a3b08ec4ca41d78b020bcc2be8ea70e921d1c18f896f1e62147429885370a7626244bf896b23a6245471984fb1f4a256481687ef1dfe04640eb4ea787420e8c4cf8f6509be47a44c48deb10d621cc52c881f1d4e26543b890430bfa13ec2068e3300da245407f82c90245410e4ac81130036008c039808311ee313405084869d4f3a9c7d2c35312093a9e4b791e90afa15dc33986670052008c11d83750592245437584392086241405a848d1d4d3d961d0897f1fc6267a72bc989122a043c72b477f80e61dfa72bc7071cad3d162418f449e9705747a0c103245539de7a186cf116a1e548944e5b82ca105c0a64e5789ee420a722c0b5240d38ce383810f2105380e28b84d49a2b138472b4d0f8c1216543188e331fd5311e7e08548963729fc1a98ae48e272bfc32c8a6a86bf18f458d433f8e0e1e320cbc58b07ca0c1a08fc15706ba297c1af835d067e065c19e89fd0a4618fc3a4811f0e762a0c5438a7905ce37ac4348795142a4624050823f14e218b43a886c71f9215ec8558fd6832f065c53f463f867e047c3a481970e1e1e1450a84a58676438219fc9fd023e2a0c0cb8a7f14f22a2426c833f1bd621ac52c8a8706be295c7c38e0301aa157c4dd433f832e29fc6f582e70dd621b444f833e832f065c27a8c47151227f408f8a830c7e1cec0cb8d151a1e0d7c52b8a7914e21bf426e85270d9e18b4252875101aa232c464882110ca12847a187131bda0e9c16385d7232626ea0cbc19714d934560508a14832f065c687c781150d065e4828903032e0df44dd419786be295c08f81971505312e26d85dd22d5047e171811e82bf1aec86d86f8823f047c0af87831e9614c48f284c716fe0cf473b4b7f8682432a3bfc3c9075210548a88e5b08a5047e0ab811e8c7f0d7452f42e581fe0b347d28b7f1f71047e177835f023e0de419e80e918960b94701824323d903be0778e44823f0cf4177811f14fe26ec1af8a5715122a1c4fe8f2d14f1047e1778a7f1f0e03543bc835f14ae2a1c4dd84e3059a03fc08f87c514b2179c4358de114e227f431f8a791eca1d9a177c33d0efe0bba61ac16f02ea34540b78d1b05f2343a523c1c71e820742519c2c9234922ee5268c351176056490a8fdd0eee47a48bf48bb949a46bc8f4852f239628ac0b29225098e22ec7a58a3291774894263852f117628ce1a28e76917746dc297855b08ea489426b84c7098a130c2608fdd1cb20d147c3814d014a01142228417142a04d48ff91770ece008c031873f0d8e3b74889877b0baa08cc2eb88bb0e26291c51983c9108d22ee45d87b9017601cc4d551cb82b23f7450a8355046a472c8c8c0ff2321472e72c89aaa36f1bf452551af986a286a8d5c375233b39346ed519180e613a416490fda1fa048a8bfca4b143626ac0cb8a48986b293461a8e79145530d68bf810f02b21dac0a6834f186a285411a8fdd07b614bc4d580730c5e29243bb91cd235e30228bfc72f149545de28d84371d85453e3719176a113187c338502b8e0e0b7c8155079821e05640a64b7d81fe1bf472f8b7d1d3d3c2e0368ef29c17029490f44f38a6e03ac70584f302aa3b7421d42dd85ba3c2a835c4f90f064682815c4f70efa4672099c08102653f765168ee120563f74812921523c61e1a815c8f711e60df280dc103240d3d4e03c84169dc33b845164f49846a2852770d01b09ea3b842988f4920da155c51a8a2b047619cc50a8ff5048e3d4c661501b9dca292274dc6d10d923a6a770ca2d1cda28c427a8c47234629345248781149639e44d58a1b0dfa0b344fe8ee1147d3d4e32c8a48983b13a460e412b9ea63a640954fc382e205bc0e44f8b880a123a337c5390cdd3e0601a917e88af01cc1e480ad017e394c22b468b87521a2a7a9c04b077d3ac607f8dda865b055c1964e77a35601140a14e2d81aa3d6a675cb7f1eb50a3686387470d860a32467c441119d28762d08eea942f04640188074895b0efc7408a1d095a123c24384c30d2e11c2155c5bb055525a62da85e111022e041118168855717847f88e2683eb01241558ec282d705ac043805103e92596430865e917b0bcc13048b190c61782183c039060d229e06491b690472e04453480187f648ec04147a38192406a36ac59907ca461c3ea87d91c7e218c36a85630bc51a7602483c11c5a390a012c69d00491e6e0218f168e57133c39547738bc63e0403a47559a16340c3888cdc8e2f0f6c041426d8c9e193429e873f1bb9076624f803901921e6a0e7c64103b103f6167837481f7073c4f182cf01f6) (ReplayFast.packedGroup 6 0x5dc18e851509922e1417d8f75178e0a445e5813508d6154c7ff4f7b848e070c5e18f758b1e0bec5e38f658d2a2f2a7a5c2c7212d3d16260851a8cbf16f47fe8a070cbd229e45387aa9e8306241444f279df62be278dc5690ad619a278bc4951e4d204626d8810855f0abc1588e0288c71324231851a9df703ec59f4eed8b7a47ca74bc7d11ccf00cc1ee4e578622146a722c78d0f161c8c3b64e4180e6310a70fc1d708fa14c474b4df78d9e448261fc073187d34060c190ba91f302940a9451d8a3a24e411c88f8827f04fc6ec48bd85a60c8c14988bc99ff0234230923690531a5c7bf4825807220a201ac035104922fe27488be98ab08e462a43af80760eba2afc4eb0abd2dfe0b28b7e83b3165c0ec432d86ba0cb23fac5950fe927b675489ec8c8f148432349758b3625d2082c15502090c1e2cb83068a5f14bc8e64cc9a08e075a232c51508c9025e04b910a873f399c0eb4397873e0e5a61dc4e718752b161988ac4954b0ccc55248c789ba231a39ac4dd0e692ff62728bfc997f13948544c55815a422a620c0ad21192fe624b904a92eb00ec1d9496f833e019c72049378e863bea494c11900e90ebe2cd83ae923b047c1b149198092393c2248f951e2d242e2ca8dd8920f083c043901491af341c33a8d0291a33c6c6b948418a3613340a74791812605423bfc5951fd5199e68086670cee19e467f4667998219d465f4661847a19840c8454186a6294a29dc77f130913860c18ef686ef370c6e386751b910bc627a91a083af075c49682f10a762622178c02900460bc42708e4506ee1c3c3c884c702b2150429891e520b21e1c7ba80d5133e245447486fd059a3d344bf45418cce25bc1bb8e450f22056426384e10a8244dc38783a10b0215bc01191e5199241643c1892f0df224d44698941121240bc91a86cf07be3102333c79102b2131c2bb80230cce479429885570d561a4c914819f18aa2412333c37709c20d944b781590e1e15f42bb86670f0e4114684479182b248aa29dc53b1c8a0ddc0eb87911216234448c8e791f62241a407c6fd01fe21523c8c90b06ee075c4688791101e24a4829891d1cf23cb4483480f901e3aa448e480f89c647d470f479183ae0ddc3c8891d0d9e24a48fa81d7123a37ac4358a5906ee2344271855f1cf2241a3c8c6c707422fe229dc8d70a760ddc82c84ef07423f440148023016a392c47489591f62245229dc53b06ee40f44a4845306ee1e4447e80fa8f230ddc2718fb710d6219487a880f122914ee29d894912d60ddc2718fb710d621940148023207e114c87a82f112290d161a2894c89c30e9424b852f20750dde6fb898902b213846fb899b12de0cbc3c88e57133e3d0447482c901fe14c4798873706ee0c740a188f701aa12bc050897f12d6149426f84150c5a3d6c420843086ef08ec1bb881710321e5452c8ddb12b239b44b585291ef51e4627b879123c913864cd8fa51bee24dc0ab8df703ae25d448f445189c2114441990829dc321cc3dd80b89bef235c81f899b11fa267c0eb892d0e9237dc2a1848b1dc225d43c58cfc92eb00a401189749dc3055c4a487490ade15f46fb86490a86122c1b2896b0f161bbc4ca4df79bee25240eb892d0a46152c407886b14b20e841d18e4511d2139448a80ff0592376c091895900da17fc758c4fb0819396e039921c9c5b08d4456c355115937de46b890b8052008c1ae8157121525d61ae890b816a054246bc1d71259203e014802305e302d472541d783ae0bc44cd477f8d9e25c23afc80f0efd18fe46b86cf11c1114e4bf86cf133d11364ba86cf13210d16367895485e311341788029004639e40ab8e4508a60d1405a814d098e41644cf8915131223a4796897e868b0bc41a287790052055c73c857d05e607b4015858104c2410a229c2f100461e0c8f284c71cb511361788029004602d42be85770cce055c4b781510c7e2654056865918bd0bc62268f6502b20bc44c4444d922a11344ca81d71292114c48582f106a20b2c6f7881914b2262427a853102b247947228f3121f623a43af84eb1c5937be11d837498e308ec43dc2cb06e90bc6226890b08a6252443d84e30a9a21cc4ca823b05e121ee474890b12920b3c22689951292242c271854d10e6207c482835310f511362298def11d22524229890b18e21134271854d10d21e541798497133e412c29191430a6e25fa226c2cf09c60e841d2853d089a03ec7db8873103e24141a98df698e3114c664898897f313bc73242f1820639ec0aa814d069e029417848db81ea14d41d086f50965114e4ac845311b51dfe08190ea88a7114c4a4877f1217075c4cd48458592376a3bfc99502b23d947a58959122a23a411d83510c5d114e4a48bf9121614c4179857d0b02114c3bb87471e61114e29882f3092e114c7a2904a88a7114c81288e888a713a40eb896f02b23d948f28fbd098e0534052845312be1dfc4bc445387922114229841512d52116167884514b23ac448a490b97f225240eb895302b23d9448582cb0a620564179849720961ddc72c8cdd1dc23b7481c4bf992b2236e46d8bf912de13847db886710663a74056890497f325240eb88fd01f6257a47ec0a111ed23b607a8eec91b7236c4ad80a111d9236e0eb898312de109424388db11fa0f9485583a10052008c05a8c7091fb25bc0eb8983084a)) (q (ReplayFast.packedGroup 6 0x2efc7dd8b8d176e0c6c01d8a1f049628920ddcbc717720b8c5e5874911761e343498bc082ef00245e1858f177600045dc82e3145605ec3ec8863112a1f543df87cf1c922f2c5b686790b6a3e442ef82d705d206ec363827f04d22e345db803702ee092e0648a4d063e472406d816d07be3aca0ddcbcb177612545e4824b149a1d343678bc5037628e2125c4e717962db428b8491092a143c3a4876d117606ec4d38a39158e290407f8deb1cea219c1f0880e83771a7c5e041778e921d8c3c98bc480132f2c0008bb90e4e00245d681c505c62dc40198177178e085c80587dd0fa20f720bbc68d0f0e1e343a488ba801300040d88bb8800300045d6824b049a00240dd87d5100e05da127c387179505de5ca8bb5049e05dc5c2424f816e06cc5b8417797762ed41b680630b92067c0d9829316e20b4408c8328801309345da824b17760db40008bad02e20b1c0bb8bc30b1e05ec3e887f100122f14104867b145608f45e581d1049e3e545c2424f84322e541c38bbc80132e5424a8e4f049e2dc45e18bbf00022eb40b88f95026e2e3416983db178211140048bca85a709345da858f02f61f5c3508001175a05c424c84971f220c1c5e38bc90b9e3c92127c24d058e05dc03681d0849b093c1c98001175a0c145e381ab16e200cc2e7824b1776145c28a84950992143c1268367172a2ef45e581490d2a11ac33485530c0e18540d6878b0f1a2f141ee87490eda16543ec88950c6a109485b91c6849b00045d68305178e06ac5b885cf02e20b1c24c84970992132c260824d0c2a16142ce85a50b4e2f0c5e48731177e103438883e515e109360008bad060a2f1c0d58b710066092c5dd8bc507ba1f543eb88070eca1eb40d68bc3091a0e0c5e08cff170a014412685dd066d093619182f30932126c16988bd05260d8c126438380022eb40d58b7100660f743ec88950b2a0e0c2b08630891b13241258bbb00022eb41828bc703562dc45e58695035a2f0c01983dd0fb222543eb86a1178a1254260874d179212341c18fe7084a42dc5df840d07ca2bba246c4950c5a2f047c08bbf088242da1c9cbcb060a408c5e34329826e2e32182cbcb0ca60e4c264851508e20c143ce824b1776145c5de831906ce2b54194835714d50e4e5e58001175a06b45e181ab0b6a0e0c339867517822f145ca84c90982154c245848d087e10321c1cb7100660d6c3ec88630b1e12542ef85e10e220f6c1f28bc9177e0124780437b8d562f02194c001175a14542648469035a1aac5e1858f02f61f5440382d30e1e2e542a9878c860b0e4c5ca424f9f8e2e52126cbbd06ce0b1c26584cd176e0b0417a82951515092e09d8b9484030f6c1f28bbf22922f02004c5150992154c24390e5091d000624a824d00021e745ca81bb0002002414b8bb709320a4c24d8261060a2eec17987d50eca08047098bb4840308040dd8329177e00ec5c2800100120a5c5db84990526126c130830517760e0c7bd8203178a3dd40e18bc2840306ec1948bbf00762e1417d8bc70002002414b8bb709320a4c24d8261060a062c16381770a2e143c5b880b717822e545da83830d2e091c10181cd0aba2f2a004c1bb0f9e39245c08001058e05dc3488bbb049600245b880532012063c2de8bc70f3a2e1410a8bb506f60804817400983862ed43f98191031e158c0048057049e2e145db81751f291fce10a8b850f3b05245ca424b8316132c2668bc30b76151c804800900ae2dc45c28f9502ea41fc5db824b03920bcc3f94691972a0c740dd87d5100e1f3c5c0869105a204dc5c68f4b02322dc47ca8b8500ae151c0c78bc3042a070c5da4691863a06ec1948bbf00761f3c5c080010a2e1454264850f06ca0db45da8bcb02922e1402b82fb0a8e2f1c5e18691057e04d430a846b0abb154c722438b8eda1d3452643298fb2218c1948bc0866f24a40654329809212544678441178642dc1df85bb17920f6c38885e2837706ec24a824c80031254000824d8b3616545df8e4f1789000600087dd0fa206ee6ec803701972e34002c137172900065de8299092a001472487cf0002151c0ca8bc30aba376401d8033177e3f7c5b84001892a00040298dd906b62dc42cd8bc31fbe2efa002cbbd053200140c88213176a3d945ca4005849a2eec5de8181178e0a6426582c7099a062c1628b6d0a2e1454248850f0aba158c2dd85c10b7e2f0c1948bb7049e06ec0028009019603246ec818f0faa084c1a98807176a0b4c168869109d61e742f383370716210219bc495153238ec19b8a9e865316ec5e18bbd03022f1c14c84cb058e13340c582c50932126c0ba826106520cc47ff818f04262ed4817c691048d3ffe02b8053170a3e545b84f65849a2eec1c58bbd03022f1c14c84cb058e13340c582c50932126c0c8819500123ffc5db826106623d941234fff977a0a6426582c7099a062c162824b06a62a82126cbbd0532132c16384cd03160b1428b849909360c7418c8261176e0bd4125824d001248227bacf751f8f0e4c5e54f7583160b1c18e85170932126c26584cd1eea052418c82c5177a09841b38299176e0bd45454f758bae16540bd87cf1702189c163831d0932132c28784c1170a3dd402b8ffd171a151c5e38293052e2edc7e382731bf21cc45e58fa58d2a1e1a7cac03d092e126c046914a9eeb00dc2ca80d5058e) (ReplayFast.packedGroup 6 0xc6a34ac3a3074a11a40eb469184b20c5a2cec4c30e55165e29288108ac700ec2cd82fa8abb14d439e86e10ed115161d4842e8a731b5c36d44978ad23ada248c23f072912367958de287d33f046f143df816237fa1e1c539230909ae6568cab04d60bdc65343b184b61b121c9c5570ab613dc3c343918a463c1c374438f8f4605a4152438b9cf626ba1c4c10302aa04b21c3cee11bd50e0e24f875086f708d41aa8e5086b341740a943378a7a3a42194ce8b1dd24082191c4e9106a296476c83e88607016c230809285a319d48074093812602d214ac569202d0a0e36e86c485033d8c7b484d909be27d213ac5bb00d109ae6558cc684cb36446ba83031a85098e1ac8750849f138c26c8b58840b391c3ab420180c63e7a0ecc595194218ca0cac2eb1fa905b61aa8a8282730fec74c4131856637a2018c4611fe900161089004800300045d28031037a00145ca8139171a093c5df8bc300022e9424a84cb09820a0c13a8bc917721cc424f8711030628ea018c00500022e9401882751771032e350889311123f9c2f0403180622f0c5b88001174a00141638281171a046426084cd0262132c1418bc90e621c440c189a8806300045d28b71058e001426584cd0982081414081a704d62e340988bad05862edc08c8297134100160028bbb00622ed40008ba50a2e12545c680cb02da0db418f8bb904ca09f418d8bc90e9a2f141038e4f1442127c5df416d82da000487f8ba482ef19cc86040cb82da2eec0188bb500022e940658b8d02ee00045d28265176e145c13e8bc90a1e1db45268001032a2e920bbcb8d00022e9424a8e4f177e05dc132827d176e07645e4417780022e940b68bbb00622ed426584cd17720db40bb8271176e098c0d28bad05860a5c1008a9e84c72e340bb816d177600c45da8bb906da13342608b71026204644ea82018ec62f2a0bbcbbb00622ed45dc836d092a393c5df816d171a13342608bc90402127c2cb89d1052a04c20b6cb8d00022e9424a84cd09820b8c5dc816d04e22f240bb8201049e2efc24f859704c6081c14a813113450a560188bb500022e940b78f95037a06945c28bc3175a1c4412688230db5098e5c68001174a05b41388bc905c605dc100824f177e127c28b84950a1e1db44f8815b2101093e0008ba5092a061c2208bc084032ee40008ba5092a04645b88201177e0b444054201979200045d285170a1e08043b6918c840300045d2811916e22f040898207088a06f47568bc307b61c44412417797920d945dd8001174a1d345e282071e3e2e520b6cbbb171a0d941718bb9176e05dc14a82f50a8a05b20cac49503b22efc050818682ef2e541278bbc81972ee41b690fe806300045d2818301962dc40008ba502ee0a145c68031034206d40dc8bad17722f0c02985bb04022efc1f289290f562e040ca829704e22eda100c05300022e941428b8d0062125440583db04e224a44538bb682ef032c0008ba50a2e1254264850f09822f240bb81a1036a06e45d68bb91786162c3888201030e202c2078281087e2eec1c58bc484032f0c2dd8b7100a600045d28bbf07ca178c4408b81032a0a5c1378bb682ef00045d28177036a2ee20bbc0cb16e22e340188001174a125408c81a103722eb45e180530b76162c38883b1177e202c1ed8772819700040db8ba48003000406540098d3e1922000c00900022ee40df8001177200241008b85006e05dc5e18bb507ba1f3c5c08323049b16ec8d44201806e05dc5e1858f001200045dc84c9098208045ca812706522ed41ee87d910c600f47ca8ecf02e20f6c7dd8bad2006098c0dd8bc70ce609347bf432980022ee40df8008840300045dc8009006e06fc004800117720f741008323835e2eb2182c04322c108060bb8bc30b76002402187cf170212545da91a9170a08041e182d187f62f02100c5711f2906ee2c785bb0bc105de0048001038a2ee2004c00904022ed400081c1177100265b88bc302ee2f0c5b8803307ba1f64431858f04022ed40dd800117722f040048bc70b6a17842f186730e1e2f2c1c8878c801308045da81bb001200045dc8497092a126c26484cd09821a5c1688263091e027404c840d1c8606a42b8901c85a308045da86970376098c7bf420197822dc410080b7170908065b882d102ee2f0c100868f07b606ec79c420196e20b440bb820085a32dc405b8b8503760b445e1826304020b4e3478f7e84032f0c5b8803307ba1f3c5c0800117722f1c125820085a300cc1ee80b7170a1f6443187cf1702163c8018bc719fe2eb42dd816904721782131c42508820ebc5df424d8aa62f2a125c217201508060d88bac82ef12541004009979600241bd800902ee091a01ac3e5006905de004800117720e3c5ca400980022ee45da800902ee09e45e44177976a05dc004834b149905de00481770b3200045dc817b0f9e1f5472487bf04ee2e3401b824b04c62eda125cbb904ee2e345e58389145603243d186b92392036c8e986cf148606ee0ac8b9482ef00041758bb8801300045dc82eb177600045dc82e31796145c2878177178e00245e481bb0e921db445d86870f1906ee5e58a4d0f0e1d343438bc480132eec5e5849500022ee40048bc305c628ac0bb858f02f61f543df87cf1c922e545b685170932132426086c70376293437c8789063e16ac13f82690aa6))) (q (q (ReplayFast.packedGroup 6 0x1a3c6d4824b1a1e34c43a485ff0362339c09b8ef682d7346c6d38d9d143a36543bf87d9112a1f543df8595005e150c24786730d1e36a43048633075200cc0398ce7026e037464041339b4e346c2ca8c390a862f946ce877f02661f3c3ec88cf009221844318da12172350c0b583db07de1b846d486971052122c63784111a62173c673813d1c1219a20b5c60f1b3a150c24784870ce61a5c2278da90b6a196a099cd95073636742ca8c390066150c0b387cf0fae1f643d688630b66123c1ed90cf02d6005404e8045190217046d086e11b5220a47148c6f0266350a370c675200117060d681c11a6235fc0298a1682d736546ce8543187216540b387d910c616cc24783db219e1f5c3d687cf073600cc6ce90b91a8637ac43987bb0a86123c1ed8233017a04ce028816b00ea035c09945b38ce61aa434b8da11b520f948004547834a34c21f0d00318de36a41b7c6891efd0dae8ea8caa865b20a40d58c6f1a62097e20882458f9e059a0f5c1bd1f5906d62d38eea832702dc6374133990204dc6734101811a31ba017cca1026607ac08083611c96331c01782411aba0b5c1b5412b87b6121a080c13303d60404122832c82032c2c0998101242e0bac6bf812b10562862095c5ff1b421c3c3398825030616cc68d858f0f31040609981931afe270c08181550f9604040958d95145e0b2c590419385d219cc0c981b51e9235720dac2c717c62f9c11981bf036a07040d48c391a36368469880530066163c2dd835b0f9e1f645c088630a8e05a42ef85e106aa0f841b78815101e26920c9c241222e3572099c1eb0266329c72580b301620d848aa86e103263c845e5419386c20f8c8b782d7154a269c07880f504be44fc37c413383d617040c9810302aa04cc5e541938b82064c1758d7f158620ae16489f88b83064c88d85c11056270c6bf482b8dc2060c68d8d5d037e07040d48c391b4234c45b885bb0b1e1f3c8f98b8102d20d546c88ce7029231bc11081f11a851706081815510562f2a0c9cb0b0dc208fc19640598b8201640c949f5849a34c24e1c9c313ea0b2455f4a2f9556447c55146e197ca3b2c51741eb99421b840f58d5d1a022d3c73c8c6f2036445c5328215015a02dc6988d9d15f630e40cc847b246907ae0f58d019a022c6c6564d01969e331e73c8b0a995b36440a48ce683d71b8453f8c6f1b3a1a5c6d4822903d6350a655c1ab1a611b863708ca182b2339a602c62323611b8665386e11b392d3e6508b4e8dc3123c6508be5169e043c3708c050e0e47047384c05969e2c2c4fc8c0516c52d3e1b18b4f1b212d265a4865914fd329e2458d9c9943055c6734b4f95ca2b0c1ab8a7e966703fc164919d06e12c865998b4f07522c82602c2cf05ae35fa517c64f145e369a5e5c48f1b392f262c791f0948310cc72a4a2f949a29043168a2e978f188c3a34bc580e613a441a8a591d5e307212fc70904be39ba5e1c0ad1d392f06121905097771bf407f8bba977f175c6684bbd830609040e54bbb86aa0a8a38cc6fd05961c625dcc2531161281e019807520322dc22dec61100a616f41118193140e19725dbc2cb0e550fce1f986048e6b0b3c39a4bb586a629b25d6c23b174b08d45414b958dfa0b2c3d243c98bba0f22198c33106be09040c181e104112e360b68ac68ffb1ff48fd4b858b7a4492211c5150845268e34a8f98832b1bb40ca43498692268a5bec5cb0d750b462c482d096e300cc1ad43b18e860ec2467c049119d2db62758b7c969b139c911426d813209b2578c33320612bbe24e92208ebf0f6c602415b82b61d7a211c5110845203e275880e8c5f08ec31740ef9c2a09e40774a8b8e162a2a447c88f081d2a7e11a8a5e9517133c3848ebe8cbf08bc32f4a8184b2385a521ce9d1ca648ca51dc2531cdd28e638591648eaf0e8c1d28756822304440cc82c2944b20cc73e4a218ee23cea50fc353224d275638382db0e6123be24a88ef146d26be23581d6934f0b5c882485190a20a224d1c6f31e81268611a8a7a92ff1c14381835e91630cc4458497d91262a541a98a5691270d544494825848220924bac20d039122662fe84fb113124a616f8f1885071d04381825b050522f61a48e6a9163060c814885190a20a1a20ec4750839229e80987b691270d4452f47fd84762a021b5cd9106d635fa153c241054d1e667c7817a8b9b1e647d34117822e307222ac0ad08a90b162e685cf09aa1ca416247c785921f1c7ad4205846e18b4102437b9e2a02cc01642a78c7a17d435a418d846a13ac167835501fe1bf48c8837506f61e9440a88190ffe219452c82a719a23d6c0c6858b0ffa1e8a444c81b06e91ff645887fc9087210c05c48598cb202b47034847814a0fa2420c33123011eae42c881c87930f243d542c18e120b02412c5ff1a01208e1018d0690230d0c864480b814a46e2403c67b19e919ae2bc857f0cd51fce28c83168f5708e4423472b89c61caa3cec353245d1c9e393854a8f2725fc4be802c8ee7090c82642b9857243d22d6c5a30b5a1cc23abc47103ad09c613882088e5715343f38dee8ab714c40ac855a8e4f08ec89c46e182aa339a231c0971cad0cee19d8fd682bb2d3432c8a88825b13e40ae81030259025603284c90a36118c04a46dda47225d236dc16523dd1b5e2728e608d771aec38646c5898613142ea46b98e82) (ReplayFast.packedGroup 6 0x36a4002842505a22244718888d1c7a2e040038d1b16e230e406c836b1a850366002842505a222447188d1b16e230e4442888d170219d40b980d91a6206ec4858ffd02ce0f6c01b8c6f1b2a023c640805b0742037c76940d99a362dc461c81ab000d032e0f881e8810b001c0dc80071b4e0214063c1c31871021668d85951b5202140178d30810b3fac3e78b8120163ff41168cad18dd00be0d680079b3a024c0638007005e00146d38da1084a032c2c48d5d0cf610940d28d310b7602146a181f70435032e6d38da11aba36a40d28d31042e16d4304867b05a22234430865c818f001c0de802e810b183c1058f470fd5001e6ce8da71aba346c2ca802f000a10945f18be7007a11046ca803b000e368433d890b075e1b743e787d50fb20f6c5c087bf112a218c1688fe70c6e18cc6d485df0a4e183c305860d1a8643cc18188c3119631bc42b8821049a38ec69880c701b2017c0898082800f346c01d8da71aba16545f18be70bae06cc698890b075e1b743e787d909b62e0471e889523b636a40658d430416405402c81c5000e02146bf40cb80da2f8c5f3808f060631bc10a8057235201640c785bf07d620c442a82a1053e36448208d74805f00bc062cd9d0127111400240479cae0792017cd9d1b4e00bc61c8d5d000a10942208d950b26011c6d0867b238a032c7c040479aba369c0238da90d1e170c2218be5016e31bc2308e10810b183c2c987cf0fae1f645c08e3d0d4222540c7901510ea0ecc31a829d0536022404585270e7612fa023c4411b2a164c21291db111a22445c0882704963e0469881a71b4100be002802f088a3672017cd9d000a10946ae8da71a36165461c803312161f6444a91db1b521f3c71e802f008e31bc483821b1a85011e6ae8eb519fe350c698820b142900be0508004804b018c0494005805e03140028025008e06dc68d40479b3a00941018005007a028c0468c6f2172350c2a18be50d4604540b590af1b423f2c6ca81ab007634c42dd8bc91c4d00960028025040e06f46d081a51a6216a46ae803d0a862f9488a80a31a860234136820b18de19cc12687e3102636740de8da10b523fa40998d951b5216346fa82ab089e04aa012c0051b3a346c6ae803d0c4e150c0c990930146350c042808d004a31bc6d4820f0d123bc4247864f1f960f6c02341938a86189c0fd8d43004a36a43448f7f091e31bc1ed83fb041e021c023cd951ebe433c1d787cf0a3e37ac71e886903b620ec3098430804b00946d0858f008e0f6c1fd90031b2a220c3e88f5e808f08440128da10cf2121c3cd844f1b2a37d48918f5e804b1a6c7c5400597ca001401280470b5236740b5c2030d4609b405140259b3a346c00282030a861a8c24582950f820092080cfcf1f6d009661c90af0a7a00946d08203020216947e58dab0ed2365428c909f011a028c0228c8123ae20b40cb4101a15e14f41018be511521932012c20317ca22a4012400582020012099c6891de1040602382071aba30e4051808d032500166ce8c391aba346c2a180051b4204041ed8b710b1e1f6443180b707c1040668d858f1aba123c3448da9036a36548e2900311061f440b340059a3635744678d950b36150c34d848f07b6189c7f590cf075e1f3c28f8deb1c7a21a405b883b18de10c41b784191b5200140928d42818b00bc09980c5036e346c6d385431b3a00f485c8d430b2a183c08a8da102020f6c1fd8d95065a059c6d487d910c61b82080c1151b42123c34b8da90b6a00f485c8d430356090469880a300d2040208ac6a91f150316099802f018a150c6ce8d5d007a369c7f48d950b2644546a1811507b610141cd8da118de19ec1558546822b00f488a8d431aba369c247848703d631bc0de89071b421fa43cb81a513e903166d38d5d1a3604cc017816b1b3a0f6c2ca8be317ce0fec2028d951b4200ec0b390cf0cf61f543ec84d91bd61efc44a886310ce21ac2f085e510ca15842db85b90c6221547178f43022a031406c416b9b3a369c6ae8d1b007a150c2478487089e05ac0fc8c6f04ea424c7568d4324763f441078d95141e282c1d48a0c84eb150c24784871b4e00f46ae8d1b089e05ac356866308b607e45f282091fae09d46ca83bf247614dc0418e5700ba054a13acc6f1b42357468d81670f9e2e041268d31035e2f946738137027a2b1428d416b8ce63f4c3478d951b52059c30487cf10c22e140d98d30826704cc0b58da7037236840fe80472172028c6a1808d0c1e31bc0d082751a6105ae099802f0a8605ac6ce8d5d18720b4c1ed81930737369c6d085891aba19ec023808d014607dc6a1860f073634c467f8da90d5a400c2da82110916220422789648737082c2dd85e110c61faa169cd5d073630e20fccfaf091d05ae6d38d9d1aba30e40c985431872011c04682d3014636a40fb8d4302d619dc2de416b834e34c2099cc391b4e00bc68d8595026635743bf87d910c605ac1ed80b718de07e46d0867b200606ec6d48d3119fe36720fccd9d07b602dc6378543119e365486784d91bd621ac43282d31b5219dc2eb877f016e31bc3e78b8117ca092c6878d310b9207e42fd86030c0239e408783f30ffa1bec8b5416b987200bc09985431b3a05ac6ae839b891e121c7d6819282d700bc68d8d5d1b4e1dfc6ce87cf1702150c50e8d9502d6433c24e848f0ce6)) (q (ReplayFast.packedGroup 6 0xb8c3c2823f2099098e31682631f6d0a7652081ec83f717bc8cd41c780f6429a020c6030bde1c94391871f0c160a44144858d22fa16044b781c7053a3ae402081fa819f0a4406782888f331e6426881528f3337fc0dd477f9e3611c2054c7c301511df66a882f91a751de6290851f165d1da64ec8b3a8dc335146bb446d88d611b41e981e68657055c04e8c1309a213342638c1706560d748aa809924611b765948b5b1dfe2cfa354d15522e51a5e5e2886a8d23455c2a4468b8dfa312a338c31d0522222c104465b863a1a42020c041007f00fc148464f875a1b447cd46298da618a2326c6ed052118de1b091548c6b15dc2be86338cd21a5230ec78d1b91184e056921e8c1b36cc17b8d4c8c1705d40b782888c131de440845e58cea359a2efc1750ae205bc2c186f9051117360c1828e86ff0bac0c186eb117a1634360837e8b930bac14842c186c20c7475d425784ae0b022e0c31d0b7f15ac0c4863d1fad16f606a909a871f1fe43cb838e8b6f15d42bd90bb0d323f5a2d9c6c70b5303541484593808620021a5c4cb0695163618e8fc88b130c7483d42fd863a0bf22b0c05d1dbd151e14f8ec68a5b0a7c7ce400b863a002a054c2cd01510aae24d82aa8a130c7486e44e1863a213225fc31d23b1122602e8802851f0c741474291863a0a42144c31d05110a1e18e828689070c7484b42058a520812162c7050589118618e84e088af0bac4124419863a21421a5c4c11d990a2e2128aee81df03bc1454347863a3a4a19ec0ef20b50cce11c86828613029418490e8863b0d2c0774303864621aa077c30300ba115c19980ef068e289a077c33d02060c740aa80ee863b118418e8347149628fc27186cf0831118690b833d868e0cf451589ab09ca3e9c439881f063a1e7450a4457868e2912221c2eb0dda3ca221ac35106a6295220cc36b14990dbe29185cc86d7148c8cc8508851b0d44165837084f3124c293882e81df14dc077427780e6219441a8a59169a30ea04ace4d2459017602e91e7067a0174812809504ed091e5e287b7243502561b78247012a01748f2815909da13d478190c319e5091e1a5805d048e05647de4247859e0174123828d00ba056421e8cdd181209e40398d0b0d9e2c7a146cb2b02b210f442d424780ba13d48f2409580ba409421a8159012a01741a38247181104ee11c865908ad038616b8a3a8147149c1b5409582b239b421e405d851a0d2c19980951166028c070834b06660a3404a80a303ae03a402e4095812a0d1c09d841908790a363be844281470cf404a853109f2058c3c3852d068e478407482ed099a1344269803d01463b0c0468dff0c3a431c14681bd0e61038624483db02c6118202ec347067a1e1c0b188b3012a478407082ed099a0174298803d22ee3a840b7857f051911861a38fdc887b10f4011923488870564298833d012a0d2c199878717f23b9421e84f9020641ca21ed235053a004c010805b03b50cb627582cf228a39dc46584bd1e45025619e809504ed04862ee807302423112096c6fd1e8502a637e8e72812b0cb43a48365025a1e1c19680a902b213dc19983471cda14b404a8eef086b0d1c4d540958e9202547ee8a1b059210f204ac4f70a62043c383814d012a13545b7824780e63f72054c32d025a10d40ac83471dde02a43a4864f13c618b41b2823b048d02a61a38fdd06ca08ec03980a8887b01cc1758c00886b04b41a38a4888330f6c7ee43d9821e41fc1bd814c848f091c660409580ca02541ec85730aea1d1a054c24717fd0046054801087d70f1c25c8bbf081d0f863438694825b0d1c096878314550e6e0398c06825b04b43be836f868e292a181c347149904b60ac812d02b23b9418e832d068e0ccc1818f3313560b3c51f8a271cee451425e88cb02f2376c7ee430389061944181834f13560b3c1b888170f2a28fc8a28a2686d714a4597432d868e22ea13bc347145504b627c812d04ee3bd2181c53102b24654263855685a714c40ac8e870aad0b4604c81371f250aae29e851a8543425c45541e182e605440a681e106c50a7e1d183a5135d0a7600e8f3e8537117404b42958a7a40ea13ac4d322e909b610f81491b1d08b61ed848e843710443e7877e8417017444b41fb80c248c20fcc61d0cd107be031841683d7187c0da41e9a17e125c33841e58b86079a0f0c1e11d15076e745814c83773a2c0a941b5827a44c400341978392173c85d419385be3b520b5cff102d104ce43e82c2822b137c29280730d15036671e91d48127092c10b87a880d30f6c24440479b1e05246724035842e3fea017c3db0781001e09e851a800b36740498005000e011c6d3802f1b4201a468d811500d2346c0d08d311b3a02146a184250882365401a822118de031634b920a80d3031461c81ab1a6216ec0428d430c1e01a4637805b082e11846ce40c78c662244718817a818b10945b887d70d423e046ca84411b3900be0038047005e34c46d381b91a3602146a18595018a31bc20887cf0efe031a062c0851a8606e468d81c11afe031c7f587cf1702014c67381491b22087c14c818e810b18840654047818a369c00380851b4203640238115836e30e2023c0d91b52001421282d11122209c4468b81000e2f947c08d95022a34c40b48ffd1b3a48041168c6f086a10f40f780471b2104560d0800681b3) (ReplayFast.packedGroup 6 0x1c3c37e822b147e124c28f8deb1e5a39d4433886910d621cc526806d0ffe203c41d886514b2207c29e80551bda397c7ad8b6d0d8e127c36486d10bae16e451682e71e4e0bbc2608309081642940fa8767144e1e341a8828d0ce60a8c74d839d0836003a184c44509023a92177c3c723060faa173c3971bcd08ae29b80e71f6228b4277822b1c6a0f2c07d415782ae286c17389fd147d0b9e0738deb1e5a21ac5268a5923ea157a0abca1b01fe055c07384e5149627f451f851f1bd621a4435883b0bce1e5452c82e705de0cac25185d3023a0e9c363806d06110cae06a8de51f1a293451880e70a4644ec217850507050c267428073145907d63a081f485bb14dc18e906e84c71a5c7ec4165863a339a0b1c53d1eb237e2075c4d90a3e098a073ca4502c60c2445d832b01aa38ec4278e2101d6039c51581651fba14c416e8a4920d61b6c8e889ab1462396c51a42dd948a058c18488bb0656035471d85e7116a213c71086cf01d6039c51581651fba1a2c61d8c4b143626ac25c84f922be0b72195ca4501ce28ac0b2853100ba050a0b1ca4501ce28ac3c08a4a81d729140738a2b02ca3f743c084db09ce13a451f80eb1351039e0738a4b02c6485c4d54163948a22ec0b18a27063e044c522805d02b23f741ed8073087a300a0b1ca4511e623dc298805d02b247ac7ee81431436033407f82c9069e3d248d540e781ce0b3c0b18a27148a0c2429888bb00ba05648f58143225e286a0b1ca45061214c445d805d228a056446588212256050a073c70f06ca291445d8749135613e40b19211091244dc0738ee7203505ae0b585e0860701cc1818fd886130c2451f40eb82c603ac7ee832b07b6217a184c30902b23f72184c3db02b20c22195d0270ca10c2632880f520aa110442f415b8466056c6df42f18a6a43ba171c0eb20c50b560b98f4e8447088c686822918c5088e117822318c9090e8da8dc8847f358c2f28d6482b719e46e2411f8a2e171c73140799cc63e8a020c157008201e43ba82e30686437a03cc2e3008201e4121804100f20b8c304823f02b60d94050811e847f0104171815b008201e4797809905c6182473c80a11f0e0b5404e82f1047208fc56189f91312261c1668d530652122a178c8fb120a0c2203cc0411f0e035404e82d5014239e404c82e30c120cac1788b671336266411c81db014a0fa4501837901be01e436e42f19cf201047c382d5065602842a182e30c120d941788768865724144818309923a0332178c0a100823e1c04e80e901320b8c3048239047e0bc4664884711d10bc611c8e7905e20fa465b80a5059a244c0ed42f184723e1c07488e513c6202c0ed42d5a07e0caa121cb6302b708fc3bd40419cf20102090c5a91839047e4ec8b30808301043c0811f15920b8c0208b7f06820594298811f0142050c090815b01aa2b1c4fe8243154e334c556907d1575090e5548aaf07ce2af20adc2e300822dfc0b28531023e0284563906d15962abc52b8c55156504863c081211222243c1be89c482432b1c090815b137a27f44e389bf07ce2702090c53102ca41b416a89c8823f0104121878116d60b8c0208b7f0a620d0412182f102ca050c06a86fd059a047c1848b2b02422da2184c34102ca14c40a182e316fe13d483685571fea075c4ce8b691512033411c815d06750bc60b282f102b62812178c53120da0b545024243868201040b28531028602841718b7f0f020c2408982f1048610f44fe8f03023e2ca459f8b671332266c5438b5b00e6033411c83a9070a306a121c2f10a6202841718b7f0f020594836824285e30d040b28531028603541718b7f0dfa0b347a682f113fa2c7c0908b5685e30d040b2853102861bf416680a105c62dfc17884f520da155c7fa80d51e9a0d741ca89fd16ad0e564fe8b4518aa29e21aec1d7165a2cec4b38a71019a08e432c833b870a3552184c04101420b8c5bf878102ca0c2419d815b14050cee298906d05aa27944fd89b918aa277a184c341008205942988143013a028404c82e316fe0d740ad89db13c6239447489ff06760f9c74581db06f603944f9415b8f0213e4812815b06110d760b2853101420b8c5bf906d05aa0cee4f189ff137631544f443098f023efc1be838521cd0b567a9901a84872cfc5a58b6718aa2a1a08fc165094901060ab834105c6090c5e080a105aa044c08f8989065608fc8708183008242ec2b990cd06750b5608f824313f226244c387de823f0d04171824302ae2f0405082d50226047c5b4835d21c208fc0c18041032e42ec866866685ab047c12192171409047e16a835d09ca055c04e834105c6090c5e09217014212bc2918fa710d221cc43685e70f76227c1ca90e1047e047c184859716ae060c0208419039242ec28390cd0411165e11c862d1d1232f41998cc10bae43348b091c700da426462b887e8613485c257896b12ce2cec597918b0472010420c81c90612221c0ed435d82ae0d041ae839485ab0d04171824302ae2f0490b80a1095e148c1b289f311ce238c47489e3137627fc26c832b1f6e18b411c89cf10d221b439d8795113e18a43a883331d121b2c2da865510ba159c40287cf047e485c4dd82390e1e0b542c881831a2112462cb85b31dfd0e561718490848727f4171815706821c941218773072a0d742e081830b6e0cf4746858c8e4b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21ac25e8865106a296484e91ac803700ac702898900560e847e8801b11d1008e18f836a8037006c14f802b225a21cc3dd881f20b213bc263829f059e241411a8375069e054c052916912b1006e291802b0a6e3cc439b801b20b213bc26283a11fa2039c14f857d005224bc4698fb11fb224244348795001e090407a82d701c2060c0f68670803700ac1d08fd1005638142b782e301ce0a7c01581570aee1e3c07e905909de006c302848f12aa43544c8401b8056055c1d0801b0aee15bc01184d709de020c302848f1b8636ec62686951f8a0f94329894b12a208ec08040fd82ae039c3c7856f05c615f4324802b128224cc49c86ef20a6123a050c0e70f11010646d802b83ae058405090250036008c2988555010615bc2bb819f02ae1814015827100820a8c15c80730542313c07e8996857302840eb81610a6215540158157068a254a150c271054601cc15042a381420584812802b02ae18fc46e42a184e2075c0b080a1204a006c01185310aaa020c0cf805d005615f42b78c4d187211d43a6864918a109c60b080a10ade055c2c0802b0df20564685419f83ae058423e855b014305840eb819f014211f41f040a1833e003c2b7802b0afa0284324419f84e20d9401581570f0e058400781d708fa1a5434681d702c211f42b7839f0f3e00ac2bb80230a6222cc0ac843d17f247ac0cf8bbc84e300ac13880e7128109c6073827102ae40cc49f427182c209c415082a3073e190c00742a184e20a84151c0e712650a860b081d70afa0e8c2bb8669083909c62b7802b084a15f4138864902c216040ab86f903ae0e840738939054218b4881879f0a3a070c6b642a182ae24fc49a892f07ce24e2138c16104e21e0c4a4416182c20a7c073802b02ae1e24229827185c6055c01585810ade1be40eb83a11b7a372c23d902c8203040474441618afa15dc33480e702c209c428e8e0b0ead0a7e0ab899a84e300ac28f852312f5058647e81570056039c4b889830a7616042b786f912b605843c481d7074236f41d48dcb08f6253a0b0c95b02ae260c015853b130a039c2c0856f0df215f44c086490f1e28a207ec02b0bba0d12020c02b02ae11344c6402b801e0284007834d008214f40eb80fd05420564297814301aa058490c899502ae266c4ac8157003600ac01480231df623a439a879282c315bc2bb81570c0a24cc49c9219053d03f60078041207e055c0eb83a50afa0e8c014890503da252411a81610546055413880fd0f1a43944c1880b12bd0a8e0208949046a40fc0ab81d7074a0e8c50482a30f1a439448f880b12350a8e29e834d028608d40208157141232d43c6826f1ed909c681f857d005207b4482834d008214f479881570742055409b8949046a357407e8979124a23443be876104e103f60ab8281207e26243bc854910e6207c49688e906a603f20b0c00f0466090466480a5017a1ee4436816113110a860eb886f08f218d214fc01b0046020c0ab83a1127e24d449788d30bba0ea461f4157853e262470f8156853f0a8c073815705420a7c0eb83a5074625644a480731fb621cc3dd82b921ca02948a089048573055c1508959053e01cc90b801b0046020c0eb83a11886313423b84af20590a8e0ab82a3242e006c01182a101060a7c1d0899f1fc61dc48168e4112b10a8e0eb83a10cde267a150c1d7074222620abc157053f485c4744157853e13dc0738e33120a055c66480a5129202f43dc881b05710a7e073851d053e3a9c14f89811bd621cc40f829f01ce24e41518905115a38cc563429f801e039c050851d13120a8426f854d10e61eec06089890542137c28f82e70ca61a442eb854d10e61eec1d0806d238e43e414f42e793120a8c1d086950eae123c052848d00da180c77942a19ec2003c05082e7054212bc59742e78742006c015802900463f8c3c942a1854212bc4bd42a189ca1534436889f10e61eec15180e7074218b4257893504761a0c33f85d70ca61d5c05280bf1e160a82171c0a1001d0b0618f879c8547003c05082a2857322b448a42a38afa15dc8e08632854325344b88de310e61eec90d422b814a3f820b0c7790a95055e28e80e78082003e18e800f01ce055c5158161149a26ac0aa901b0f96029451f822b0ba603547c68a311e9246e2115c6cf242e292a0fac4e3057244b20b0c53d02ae28ac00780e713560b8c80d8a3f014a147c26c8f49188d055e00781611355035e1a88c7080ab1bb42d68290801f003c1608055145639e4007405580aa289c06b8a4d1e92055c43987bb103e003c1ba82cf14961bac21c921b1459055e0738deb1fb228fc7548a2c81af039c2728523063e3d24787409f8fca3e9a02aca2706a62852008cceb1bd5003e0ab8a1b001e292c51582c901fe039c45f8a2d00aa28c42908bfd1bbe039c51886031bc221a42f38867106601b406a852109f603fc47a88f111ee139429f84af05d628fc24980d7013610348e18e83078e0f3415086c710aa28d430384a10dfe1c0473e83ad0021026e0c390b7052101560078a4b14560b2407380ff117e28b427d88f311ee139404d809f00aa29347d391d310d6289c52c8f5b024603540368603150200b444784412189015607380ff117e28b427d84ab147e39d4036860305d61bac3988e83099e1104906400f94560b2407f88f511e2039c27285430a7e) (ReplayFast.packedGroup 6 0x1aa314c0cd008118262728ceb232d181607f88be8b9b025c7cb81568b870d4459945c18592388a2a2cf79107e15122c0d12d0fce0e8a273d22706e9136e76084e68743182c1d044a18482136a1c2c3851f490c4e361831288fb05c42c0411f82e6047a21ec1750d7e08221e9c31d0ecd07ae09e81ea83c3039c0f0439b85ae1282168c09d05a10cc60138330869b0da46b441158cca0f4a07dc5130635017607d853102b238648d18b2900ba03ec29780e7022a468c145cb1f008203543678e3b09ba179c32588b5119243d48948ad723d62aa202ec0fb00ba1ddc8d18b2a81f7010407480fb0a5e01743bb80e7022a14c40ac8e1923460b8c21e828b14022cf42e18b58851701043bb828b008201140ac82d30d4a1aac04c834c8517029406a8467140903ee297805d0eee039c08a8041008a035429881591c320b8c07d828b0d9e38ec42985e70f4e22d42f2809901c611f41cd81da88fb177c1638ec91bb623921cdc0a5008a03541bd8efb1c02119c4f4428b81f6017407391a300820564074843d0736010407180450a62056470c82e308fa0b4c1bd828b12b90e6e04c804101d2011406a853102b2386417185c105a602942e6839b13bd170635286ab069a02942e68f26869b3eac0ed40fb81320104022853102b238648d182e301f60d342e0907516b5170629881591c32280a1a6c0fb0082011429881591c32468c17181130a5e25dc19d81db01c602941a685c081f7039c08a804101aa05642f280fb05ba0b3c039811b0f921ee490d823514f11796074804081f7056416e89f280bb039c08a804101aa05642988fbd0ab23fb4263814d014a179402e80fb13e6119e03982cf108503ee0ac8fbd00ba0b8c020804523460efc6798183219e325a02ec5e501ce045430281590a621564263814d014a010406a91a305c6119c02e80fa88cf38ec42787b9221229b202ec53102b23fb48d189db234614c40ac8f51162e14942ac84c7029a029426b804101aa01741678b2b033e1d9c3638f6708ce212425d8a248c0b17940ac82e3008201148d18fbd077e039c08a8f7705c603ea2f2c2e3008205642988559098e053405291a31fda10f47a88fbd01aa38642e085e5234614c40ac8e19165117962e6885b13bd17367bc884910663a744f285c380e61d7a2e0c9ef163a2cbc5218b42822b14c40ac8e1916220b8c57c8041008a04540ac85c10132251457f833b03b6038c1a645c18b82468c7008af28b83056416e8b068a5f056416e4115822a056458987771f7a2c1a08ad1a315e62c4c0ac82e30eee396429789d715fe045457c45bf80d600b2189c313178d16de61c8c530e9a3142234c46908de05243f9402980b600a22d6ccbd18b202dc60345a9813a0c4c1684307905a0c1a2cbc0f101c600b22c2c0f721ad0f4e1e985eb1dad077e308808703bd16060468063005915f65b9851a8af71ad421186ac823f170c08f457789c61c4482f8fb6801f094c007456f8dd617222afcdc70cee37222adc6c30e8d15560f781cc81a7034c016453b83b601941b243398e820ce418c45358d063f3c2a6423f950209541b1415b847e056c33d8dbe8a3b175410444b189623e6a284c31d19c9141618e853d0dd637e2079c1590082043c0a680e501e6023470d84f980ca00b2273d167095e1e321cfc7030e0a0ae4138876c800b0c74002400f873e003a178c2f1001d0b5616a800e89b716fc00744cfa01a003a1bcc379001d12f62e6800e89731704007437f86fe003a168c2d1001d07860f0800e89572ef400744a5a1ee003a250cbb9001d1226284800e86630cc400744819082003a0e7c1cf001d115e22b800e86bb0d740074477934e003a1a4c349001d11d6411800e854f0a9c0074461a23a003a229c461001d0d0e1a1800e889b3f5c007442fa21e003a20ed1bb001d106e562800e87d74214007427184e2003a1f3c63b001d081e103800e83ff07fc00741f783ee003a0fec1fd001d080e101800e813b027400741f383e6003a0f8c1f1001d078e0f1800e8307060c00743e18c72003a120c241001d0f66322800e879718f400741898312003a1e3c8b1001d0f0e1e1800e80f301e400743ad8826146472e843085db05d40b780e905da0a1a1d2c4990af61cf40da416b8b7605aa0a1c31d02850e8e1aa887a87430d1439840d9970203621cfc18305ae0a1a1cbc49f1b4905060a0851a872b04641c1d01f00e9047e31082088037006c08f4079803601e216ac01b05a90df600d879886f7006c7da437980361aa21b5c01b07b10b4600d82d083c3006c0f04133803604ca1b2c01b2461076e00d81da8377006c0dd435f80362a2a198c01b06610d7600d897e869b006c1bd432980360ca21a2c01b14450d0e00d835e8683006c889433b80363a2a195c01b1879033600d80cc8613006c81042ef80361d62173c01b1df10ae600d8e628547006c45540df8036037a07bc01b01ed0a8600d8e0c853f006c7074271803637c2104c01b0b0900b600d802c83db006c745814e83af1c1c1b1419f8c82003a0b0cf6d001d03f619c80fc801315fc2b885570ab2111400441578412003a07ec7411c49026604c800e808314c402e8159028500ae2b48fa88053006c0b98f3c8037010414f802b0742039c171801b12c625047e890590a6e381447084ef130a0b3c6f08955117e)) (q (ReplayFast.packedGroup 6 0x37e80d8105089a02c406f402396462cac01181851552160453641858c6e043c72591df016202cc0c28b1f01ee09741b44581846a1602243c5190cd10da604e863e869b0d346d9428b81ce14c40ac839280470a2c591828b00460da44ed82cf232e21cc40f8375046a29b21b4c0e70516008c3a4870f0f12255c4ed919710e61eec1a782e3013a121c04c81a103760da487c418589c6148c4ed91971e5a21a455485e70f2a45141cd8ad6804713cc58c818523be2c8c58f86cf00462b5a0c2cb2309e62aa40c28b1e851714bc145476d81fe2112130c7030e421c7413082888d871b0c35e828e853f10f414f45c9830617223b4c34f0c5111560738b128787105422a431b8e5a1ccc38282a2832300940c8867506350c7618e83c28aff0c742bf4761863a456a33cc31d0cf1192e18e864a8e370c748a94671863a19c235cc31d0fa516de18e85b68b9b0c742e64469863a11a207dc31d01f50eb618e83ac873f0c741cf4161863a05820b1c31d02c518de18e863685e30c741784079863a01e2250c31d0941133e18e84ce86f30c741bc45e3863a1ae22aec31d0ab9099618e82648bab0c7472245a9863a30d2135c31d04d510be18e842e8b270c746cb441d863a10722c2c31d22f1158618e91548a130c7471244ad863a1c6a227c31d199d113618e906288970c747e54411863a11321ebc31d1f410f1618e8dd6853f0c7414f4397863a338218dc31d1b510c6618e8c9082af0c740ab4317863a337a18ac31d06310a6e18e831684db0c746ac424d863a32e2125c31d0635087e18e8314841f0c7461141a1863a36720c8c31d1b41060618e8d7e82d30c7461c40c7958227dc1668b6081870c7467140af82ea0a3a033c3d709aa019c2ea40858df23a3481a40478b2a031a012c2e3063a021463680471ab6030c0fb8d41010e083c3ba80b7186e00946d181bd1b3e15846d386930916113c0d28d2f00ae09343f087b1015d030e18e80251b46011c6ad808518da1dd40ab808f0846346467280b7186e15846d3869301ce2f7c171848f07b60fec09b80071b2631fc3c590cf0eb60e5a042c31d004a368c2b087751b4e1a4c1718f7e808f0c7428480c3186e060418e80471a5e35f402980251b4602146a081fd1a3205a46cf819118da05246c7821f0532063c74b87dc83230c7412f8d93119e36620c0c1c1063a030c61b81fd1a3214240128da3010a35040238d2f1b3e05a618e8b710f9e2e04208816904da31b2061c31d0a1200946d180851a82011c69781fd1a32070c0df8d9f0b76163c0618d8f02920c2c63640c3863a35f468c821f0532401c0c84047863a1dd4672831d004a368c0d58c37034233fc63680511a3206b46cf8b710fae1eb40d48d7d01320b8c04e813d026e108c63f8a1707b60f942568d92804b060c18e80251a5e1424061804702ae19e43ba8bdf028a0b8c0c0829b186e016c1254025863a1424061804702ae19e43ba8bdf00c600940a2845d0497001c2d48c0483030c740238d5b0eea346412583c50895011e18e8047186e1dd40618d1901ce112c0f887cf0fb2350443180d91a5e05c403181ad1b3e163c2da82411b4e06042f1870f0ac21e320c0c31d011a0f6c1f28d93088201241df8585091d011e18e81c31b3e0c7468c858f018606fc6be817b0f9e2e040d58d2f0302011a061c31d18da1da46ad80c3016e30da225c31d0ed9030e18e87691ab634643ba80c3009e017c69780350fba1f440b38d93119e41946cf40c3863a1dd42c9803d0ed2356c68c87611b3e112c061808288970c743b840c3863a19e401e8d1902ae023c01680c30226037c63f803706b600dc2254775863a36623b9c03d0c02020a2c9c31d1b320c743b48d5b1a321dd40d9805f1b3e163c17185931b26059c3ec886320060f6c3b94775863a1da46ad8c6d1a3234bc02b80350fba1f4418e81671b2611041fd87738ac2123a3b8c3db07f6163c8018d93110600ec8d94769863a31b43b88c3703e235042a887e90f2e0c740d587688ee301b418e8c6d1a3230dc6cc81f11a8215443f48e310edb2dc46cf88cf02ce364a3b4cffd1a5d1d9e2cf843c8ec30c743528da68a3b132c28e4563863a2ea45ee8b8917c2158c5d8475f811a165a346c28f05221b0c3464669863a19a23accabb05922c123abca5b14c629dc4da8a5323a629ca39ac24103a11c962e590d88c8700f40468642886f1c946e78dcd0cee35aa211c43708451ac635a86b1054e047a111c2231a4d1c968de8d6f0cea19ec6b847019916323433a8c88878715d42b682b9078515fe2b8857f0c9219e237fd1a703e60ce2310cc73029233e22fcc5f90b610ec61d8820885df167c17742bf8c420afa376cf570d9e3dba28ec4c90932147236ecc5b18be19d462e46db96362c2a364c37b03b51aa60c1845303a113e670b81bb09f20d922afc55f1ad11a5e36384888d2b13a403988a724351a3616b8260870700cc1c1468b81d2120a33cc16f02e6055a338d10d0a351346268814c8cdf453c13846698a7a1db2223c13d1152111c0da42fb80660bea333c0c10f7221b443b464b889a188430a815685fb14dc07a82fc8c8b0c746ae464380b600b2320cb8f17b204645c1463f813200b231ecbab0a3518ee68b8d290e22348a31cc2b70e1918d60a78791067516fe26684c9093616fa319c4c3098e) (ReplayFast.packedGroup 6 0xcda1a4c2b10e121c2c305834900991a3627a91e48cfb055435c46398306124424281c70e6118d6036840c8c070f34235460184821ac21d6c5110759066e2bc819a84c31c1c13045fd8efa1912184c09906110a2e02e828a8bf71b0431c45f782e618d2280c0490ee50bbe35e82ee881f1c1c42f40af82de02ba1edc3db0a010ef61ed83bc877f0f6c1df4023881e008a203c40700451026204802287730ee4011447388e6008a23dc47b00450fe61fc802287f70fec01143b5876a008a1fac3f500450fc61f8802287df0fbc01145f38c02008a2f8c5fd004501fe03f80228bdb17c401145e98bd2008a1dbc3b700450eee1dd80228bb317cc01145758bf6008a2b9c5ed004513ee2fb80228803100401143ff87fe008a202c40500450fde1fb80228807100c01144ef89de008a1e8c3d100450f3e1e78022890b13ec0114395806e0e5223fd19709ca03fc16487cc87fb060c14843e585c621120cdc5750ae60b9c0cd86c513a90f061f28c4c84bb41dc011410b821609721bfc5d90cae19f2182c8a50d010bc626490ec838f180c0114127890a008a068c47f004501ee26984c70e621d8c399404d857209c47514043808603a4021853d009a049c0a1404d8086231404d4043809a010c03d83c11d023a64178874101ea3b4c00f868c80f714f41f883fd060a01340218ea91c8615a42b685710de63a8c7488517038e0dfc386807b09aa02641b4859701a20a3a0e3c0431fa601341fd83fd1d52390c16b86f3052215c404c81c70b2d0c161828ea90f350b3656389ff05920b343e0487b887e45821f2cdc307ca36ea3b9c4411c85102e205887a88f311e4011475f8482060c20841338286011419d83451dba04ca041c4b903060cf4523853709e60a7404184e10ee613bc4ba40a995822d844fb80a91eb513f605680bc876313f40114345829a050c031875e831306241e5815685470a8c1a283b091330bac143457d8a1e2ebc5d38bd1179a15f42cd8eec912f33dc67c86771979224612c828688473ac401140918122108a183c30723ad10362068022809b01347548186911f17944ff488d868a0282445c0a10ec1221e2dd8f888ebb1d7451b48858e3a0282441c08d029921f628981428ebb055c2e6875d0a35099e3a083e7024a47dc2f18267173121ee1f28022894b14f450984a50f19058e32383a90d8e058a194c09d01320ca243acea9004521be03d802290c7060c8c7485f85b641fa42ece231bc50f361e6802290a7483c01144f589ea008a3f2c7e51d1e2042110c2212029214612c828e909b1c3c422484986d2096416847578d761a72073c0e70ead1d6607387588db7039c36d423f81ce08fa26dc0e709b5075e07381d68e27039c389439381ce0e4a422c0e71e4d175607385d4867f039c19f484381ce4532420c0e7210d20fe073893c9063039c49d482f81ce251a416c0e7128520ae0738aa09053039c57a482781ce2a5a412c0e71261208e0738afe9043039c530481381ce2c1a408c0e7159d202e07389d0900b039c54c480381ce2c02400c0e716051e3e073878e8ffb039c57e47f981ce2bda3f9c0e713a51fae07389d68fcf039c56647e581ce2b423f1c0e7122d1e1e07387868f17039c3c5478d81ce1e323f0c0e712891f7e0738a688fbb039c53147d381ce29923e5c0e716211f0e0738a9c8f83039c58647b181ce2c223d4c0e714d51e9e0738b0e8f4b039c585479f81ce2b523cec0e715a51e660738a9a837b06f40e282910bfe07140de8837050d1e5e33286c48f27039c57c45858b0a372a21cc43900451e460c182d705211e26205802285db0bb43c2c57102de160c37c80ae8f03144428c911086370bac18d477b829236ca040c0810045187607381350c390a6e1b08253053518fe78480228b83060c0e845a38b460822270c24103060d0c0ab43a3846a0e8a0f9c2cf177506160738a668047008c59181f300ba2c9a011c18513b618fc2708b29059e13940118ad714da08d41a98375103a23ac7db877a89c318fc0c289db09ca008c56b85c116560c7c2708fa68b8307cc5108b2689c321cc40f879d14d906162798b1f0a3e13642a488690f2a061490b8b28830b18fc2798b1f00462b5c8a292191655008e0f9863f164e0174011818516510fa604c809d07d2123e05281ba840b17046f141f383e62aa431f8205164617944ed82c912ae05643148237813202741a781db047602948484205840a276c31f823b09e6406c1718b1f0ef2029426c8c46840b18fc0f98aa91bc621cc40f8a3314d907ce073878105c62c5433982370f1618fc595820515ae0d84247823b1ad21bbc0f984e08f0308148f58ad6846f08140be8ad6840b08145958781165208dc591810f2432276c31f823b07d202940a68783826e060c2b74781846e2c8c31f8205165648644ed82cf176a1caa11bc5e513b60814595863f23d2043c3b5815916520534536834f059e029411b908f1bdd081639d863f063e29b41a982050ef70b8c58a47778c5a00921b1c0e706c51dd618f80048a4f137c293839a8ee3080c6624735859e1e9231fc0e715e506160c28b23095e18fc5958b1f0a4613642a488690bce0e6a31fc4af1646485c4ed8b1f15520b2407f8e7500da18de2ff82eb03061cd20c2c0230a7a3b8c5944023804619cc90c89db05e605f4554818d14d9))) (q (q (ReplayFast.packedGroup 6 0x27404c848f243d06360c6879e854b101c0218022831b01dc0c68ae512562bac127c2cf046f01740ac8629046e002a0c6caeb05c6211403b84e51f6e21cc40f82cf031a01dc2728fb710e61eec2a18031152a043c1a78153014a2a7c05e418d953e0dd20bcc4ef242504160bc88390a0501de4e780770bca2b9203bc9cf020a06340fa916f00ee0da20fac2d90d15063603685430f3e00c480d84f3014a0e1c54741058a86273c3cf803103ea093c5489219152644b40c6886909e6179c54780e91bee0412127c15522c507d690b89ce831b0b8c546416b830e19347214135801617c41a4410587620e2203ec6370015016613886f107a500c602c8031242e00c4279803101d22b940828ae115d2093c03e4105a43200c203ecdeb10d6219434b90f480b30b8c018921715ca01f402c874d03ea148c01884f320362b7c0528a5d09b208d4623405980622b9402c810515b216040fa86cf09e6296a082d2170061016601880e90d2e2b9443b904f10d100c64e7803115ca041423f806d0c6e2b9401882c901fe139445f847f020a19cc30480d5232e219c3ff886b10ca21cc40f8e2d14ba1bf40fa87190d8e1b3425e824902d60a92018c03115d900460c686fd01fe0b2445f84e50a7e124c6f5801110ce21ac3ff885510ca43d438c86d10b7217844408b811c9201643d182a480632b940188105139d00c603e8325101a273c510867315ca0b2407f84e5117e21d45718deb1cea0044433886b15d61ffc43286fd031a00c2008c4d9002101f603e84f3139e2b9408284e501fe0b2403e8537117e13bc09a84af01ea484c81a86c7074e0ed41c58ae915b2148c8cb850b06dd0e2e57280ff059222fc2778e3503ea21ac43b8ada826b13bc29b8ae514422bac71a886b10ee04d2069c41f0b99020e171802e80fb1024164807d069e0d541c5407d88120b2c16482c70526113c572892315be273426c851f0cfa055480d8103243203a478787270a1e47e403e808d00b6034c244823300161afc041444f95ca102416492171396136428f91071e1d10265718ae50fde0d5452f438f90361ee4060434988f60f342034345830645bc17585ff039206641b4432f8482002a176c3cf080d066e03690fc82db1bac3c5413585c62b72099c3cd08dd041600580f98476224c102400b81f21e9c0828ac702da48644ff800b16be2a0c11a8204820b03e40be80f9243227fc0058b5f0f4e0414099813516ce0b3c42e4135932603e490c89ff0a7a002c5af81830dd601342b7819b026a04dc1944263838e12141e68022809b060c2b780d50dd6453c383866f009a06542fc8485074e098a166c403039904ce3d38a8306a62b9a082cba50f4d03e65b4810501f2055409989fe82a30f34238413382662b1c0058b5f0f4e465c439881f15060b040078ae68267002c5af87a7232e21cc40f8e2d1505041607a80f901aa05544ff800b16be2da48cb8873103e04145738b570f4e002c5af8609158e1f6c7178b66820b1e9c1608a8281f30b8c16e800b0f161e9c5af8779026604144ff84e50a9221ac52c80f901aa03c40718f5b158e043c0a6837b12e6103c4c78e2f131503e608289ff00161e2c09982dd16be1de43d382cd029a054463080f9021e0d3c56382c910ba02dc6ef42cd8286144c16e800b0f161e9c059826f19da1e845c6426f829608fc1b48785081e14241b1410580161e2c09982dd1cf603a4176810504cf08fc1b441338016122c67e4035804635e420440318e320e3c87a400b911e1e9c0058159008247948f38fbd01aa131c27a814d00e6029405c84670f6a2d542f38f7905c62ce2005c9930082038c0998267008a0564005827b04de00c404c81da80630564298855700820114046847d0c8600c4016834916de013c5c88b9f17262e848c387cf1702036401a800103e22e5a137c04101c60564263854f09ea05340398643180d002e02080e30266056413784c70a9e13d40a680730c86002a137c32f0082038c133804502b2044c13791eb059a14ea137c6290266099c1b181590a62155c02080e3008a0a4c087826f20f10cbe02080e30266099c02280d50a620564297832f09ee39fc26285830c520d8c227810f20f20b6c137c3451106190c01882c306922dbc1378b91173e2e4c5d085991dd9160e0ac8133098a13dc02080e304ce01143d391eb158e0b24175853b973202641a444c585d6182a227c7a705922d5c26f8f5b14b220645b4917115cd04ce36382670082011406a853102b214bc071827f04e604cc19784f7089e2b1c087840f068a0b0a227c7a701fe0b245cc8099069225cc7b9898e869314ec0164133808209cc142827f01c6099c022853102b2044c3c380990ec604cc1a4834f117218a43b5817312420b342274349808201140ac8348826708cc33c802d0266076c02d90e8869302641a4899306750d263d38113029a029423e80bd05861ee4166888884cf010429881590f4e131426984cb0df6155c8ca814d014a023417182670d8e0a1438e87870eb6146c86885cd046602f43db8865235a2d9a133c04509a60534071847d0062132c3d3811305c6099c383871f0e422b1c30582c906f6190c66b8cdb193633641b180691802162c4b484631951099e071878704ce0adc1a4426789a6053416682670af2160c386426785c601141bd836304ce) (ReplayFast.packedGroup 6 0xbdc17a8d3c842f05d40b9856100621b841324211826e053a0f6cd891b0e19d46c541e582561a6c34486c5081906ce19a8030831f11e4017418d8a120a8a0adc05d0015052e00e8716818705d40b7889881270f3c011408f886e1ab40054047875e325a017ccfd0126011c65780c3005e0d3c17b803106720f5c1c9878a805f063465e8093005e33bc0238183192632bc5cd80c319d2063c67c902303660b8c29e8099011e327412f8c5908ca0a540188363029602cc0ad82a9056e050c83f8596811f00bc04741b3870a39fc3c5418f8306324c0178cef008e059c3e78caf01b23274047c1ad0356023a0c6c093031a06cc73f818f0f1506ce0c680930f0e063e0c18c93005e33bc2cd803b01861d2409f418d975a024e0c18c93005e33bc0238caf0ce6090465e815702ce1f3c430809319ea33f43438cf9042218442da865c8127060c023824102ae1a6467e402f8306011c0c6802f0366024c0c741b38892055a0c7c00b008e060c0c685d7192632bc11981c3035a301c64e803306160f743e780d9017a1eec182402f8306011c0178157031a16840248e430ca233f43538ed10f1900be0c685a1031e012401785f2831f06347e98c070b42011c0c18c930186399c0248e4f0faa3b44017849d0ca21d9471f85ed19fa1e3c3a48763064a33ec0ad85990db205d435b8270831b011c0c18c9319ea163c0c68cbd02ae393c2d38449009200bc7c8817b19fa33e43ea86871fca38fc0218fab19fa13bc24e8183192633d42c7874907ce1d8c1528cfb079e1b6435b8208831b0b8c120820319ee002c67a867519f233f478d8049031a390c32884ef20461e2c1e682a480070c9440688091c6238f41ad800303b906360c18c930b1e030c2ee8049040633dc171802f077e16ac24e8cfb0e9a14e42c840938d4e33f2047ccf5180e102c6774047813a023c0b981e50126011c0f68ce8808f049467b81f71926063c061821903e232f4171812519ee07dc64980c3031a0db411a82f3061a3354665915d008e1f3c3ea907105d60b5c2b28e490eca2cbc5378a4f04a20c940648f70812707940f88cbd024a33dc0fb8c930186024c0c6836d05e6335467e915d0faa1d9419287490e9a33ec13f91350639024e0f88cbd03ca002c1718125031e02940478173173607b4674809300da190c05c805d0f661ee43f6886d10ee08743e98cf90366085c64e421d811e3fcc23290410622050470b41b3814a074c0c581b30462194c08b409382e6023c0c781e503da33a467e809300c611f428385971c2d024e60381f1197a07dc64e81cb01260afc67c41ed869e07b20f2c1f1197a049467b8673112e07944034219a2ba011c3ea86070eca1ebc8d8418f83e208640478c59197a16b40fb8125192633dc8ae87cf0fa22e043f8821d193a015c7fe8ff7031e33e467a81c519aa0a5c14c8ccb208233a210ec0c3035e06cc66a88070ff508660478c5902e6049467b81f1197a16b410a821d043200f40fb8c9d19f233a464981af00be06cc098864b032e45740168ccb05e60a4c80887ce863b0bac05042ed8e820282145c6b5001509ae2f9800a831b00c40618c9319ee0c7c2ca915d0fb2225431886070821061e29884f50aad05b612582f90061056e65782f91995045e0ad86af001504461358105843e00c2079c5f1001501de2b982ec80630b8c56e803100ee0c74079818d038e12140c982df02da226a079c18d05be071c1208fc3068900c60188a9500ee06340e382df090a226c397870720f20a2c020808d08f209cc08880b480ef01dc52c886b1fb22b941c3879f031a01dc52c886b1fb22b9418e902b001608ec16f84f70f92227c31686830bae03ca03bc07709d200c40c683ed15ca3edc43485e7020a12bc175818309222a3a082c0770f3e13a41f68ae51f6e21a42f38187022e002c11d81010ca601cc24680a5084a08b408287490bae0ff43c5818d05be002c3a484250dde31340c990bd035613c4248920514b50ff6005878b04850fb60c38117001604142eb818d09ee0c7416f80f391361b1c0c687070c5a24ac0798f1315c50c760188a94822f00c40c6831d048204142eb807709d200c40c68fb710d2179c25782eb03063f0c2488116830f00c40c68187001609045108a93124e0d120c3c387030e1e7a1c5c6eb0f21061e03b8ae5047601cc333410580ee01cc3cf8187047604143338ae4820b04141c3c18d00620e1a0c3c031031a002c0c3852106390e1e576872f152904163cf8529030e18b40824187806206340058187063b2b948158a94830f002c120818d0bfe01dc03984e900623edc435883507da12dc1d383a91bbe047416380d51f8640dc08bc345151d041603b807309d2063411d8683114620e408283ed022e0e9c1d480d5206e2b8a018c79f030e01740184187831a12bc0c3800b04762b8c03b84df00620b2402080d51eb6296440c837512561da20c3c00b05261f8c0c38ae506c618a20c3c29300ee378c43485e7030e1e743f1818d0dd612bc175818310221634381831d0c721f9a0c3c0771bc621ac52c886901fe06341758187183a0e1c17187e6830f0b8c03b8de310d629640c681c7090a12bc40882eb10d2139407f87e7030e0e1c08e85d300da1b1c450840c870f18b482780d50d8e0ff20c3c18d095e20442a183a7030e1f942d984b085b3)) (q (ReplayFast.packedGroup 6 0x49c068804b0996125428b8501068e06543c340db863e1dda025c1310092049c1fb809908f203441fc83ef07f6060c29885590082012c06681d501b61e1c19b866906c60abc2aa907881b714c42ac84c503b60d940f78721039903263de8030809303dc09883f70322088c10680f702620fdc1fd83ef07f201240c883b707720ed424a849d026e1a7416b8e3904d2385c1218149028e13545be8885011e09040d4800b091601ac380847106d2146428480310b5200dc1ee87cf0faa2e043df80db019235ec6968ffd18d1090e04c822509160904255867902fe0da2112c47b0f1e085c1bd81ba844714dc76e9212841b12bc0c8410988fa042410040f7832212bc0988191076a0fec0c183f903a209042458dfd039a026429b83b9092a0fbc1fb820d08ba018c23e851b01ee042470b8e0305760802106c13103220ed41fd818307f237f40e6809907ee0fbc1db83b9092a0cec0dd81db06ca083409b82bd0ead0886339878a8323060c09883fb07f201240c885010b560eec110847b013202d403181cb04820642110c5710ad602640ed81bb026e0a3c120820f82ae0c3420841918322110424541918a02083c005804902620fe41fd81830ae20eec0c884cd09362fd45f98b8317560dec33d8b8b029a2f4c04c813700a216fc50381a90c81064678d818302620fdc1fd83ef07f2083c1dd8221203615c4002847300160f7c1be847103b60d3c209813702620fe4024808f03e2060c2d582330896161c1fd83a70136172416381a90502064411287df1eba088a112c375044a207459e90a316c108961ba872b102e2d4459a883b0a4a10b2110c57106f602c41b282210486073415e82bb0449090e15682b1044b033470b42218ae20d942b6856908861c32107c13100920fe41f783fb07ee060c28085710b560eec3c6820f044208941b2833b0e423c6c3c5848708e208040e642259e360f7a110c571093614541bd877e841f0cfc0878e030cd21e2a024c0491c9d019e30a91be809304c4024847b087e169c1fb8537092a38e451b4049809221ec24a818302620fdc1fd83ef07f210fc24586a30d121a7c024887b00ce023405a80630395019e7d9820f026e008422386c30686019c2e88274841f02647d98137215a3ecc09b84470d86083c7d58364841f04dc1f0819f09a612bc3a3884903bb15e42b0848305621aea0ecce4f02ad06460c88dd10e9a16dc6928c771a6e0bec6e941d79b6a36e433a8db6826304c40c181d7088204ac0ec811103ba01240418571079616ac0ab80f51c3a0a3c42884c7061a0dec0a941dd83b2075c0c180830ad60f2c20841d98482075e09884410459074e2d38082826304c42d580838092020a098d0690223012407dc2e3077d029e121800a811711ec005408981f600c2006c18304a20904128800d03e23052006c00b04e230b40448c2f185219d4615800d1862083c3a68c0b04a208cc5ba8b79119e309c0b387cf0faa0a6471e87650852109c2a8832501760c0417f87b90a1902260068c31041e09c4616874d1816022c61285910faa1d9419282f30112305417c8c1f052e09940e6408b801a30c41078271185a1d3460585910faa1d9419282f7182a022614b919f0399003600682a3182900361388c2d057e302c0eb85ab001a1fa4718887117f612a42808c28801b003415f8271185a074c04587d5011202940438221044a04440ee8c11184a04c417982b3003e09cc2c4408b84e230b415f8c0b10e209cc5fd408997ee083c04482f703b23092044c76504e230b4107825104662dd45bc81dd0112022c192874b0e9e09e2006c271185a0afc60581d3041e307c17c800d0062077410f80a717ee07660a48c0083af09c415f8c0b185a083c128823316ea2de461381d70852109c0ec8c1f05f2059c3e787d51c7a1d9400681dd064a0224053874b04f3215c88041d984e230b46138c29057e302c01d825103b230ac61986ab001619d40e68c2f121633fc3e78bf71c7a021c11281dd184a0bcc132c2b306c5076613282511866167c35f8723060a210c276808483af09c461682bf184e076417181d683b3302c01d8595041e09441198b79183e0be40b387cf0faa1f5c71e87650d4200340ee832507660224053808b0e9609e43da80ba83af0afc6058c27007609c461685950c1e09945bb81d902ce3c7433987cf0fae38f43508c29076608b4619849d0a9e0c146158675039a30bc67f85cf17ee021c11281dd184a0bcc17782b303ae25ba182c723106d0afe0fe825084e3080c128426584ca30b41388c2b0546305461982bf0ce619d46178c2901220c1437582ee860b2ddc17ac29500610bbe128820f16ee0bcc17b82f9184a307c811878d06c6117c2a782b4857f094400586ab18510a8e0f8825084e309c4619872304a230cc353878c84e330cc1388c2884a330642e08297185e30a41518c2d0cee094400542a3985230cc13885c118521a6c619878d0b8230a434d84451e690a6610787d9112a080c616874d0fe90a5e6008c29030602445bb8007026e120c177829084e3154c60042658ec630ca128c6a51865086663580b7186504465fb8c150aa230ba066c11102e60332082c031020a0992088c137019a05d4088410584320412118c60b11b2428446a421d87821e2210cc2190dc1085e0ba81730ac200c413282170433) (ReplayFast.packedGroup 6 0xf342a38603084200b4197886f1ad201ac10c81b1051624643c4400d866e1c3c0ad80a1002a04dc219809d06f60a6c006815b0252044c1ed81370132268c01683d508d614541b2815f0e4a12f2006c2e302b604a4089870f07b601cc19b80a1002a04dc219829b059e003401e81390e2e06f40c1832f009e017c1be8b8f17a62fcc5f48bb3175608d401c888686fb0b8c0ad81290e1e0cdc0508015059e001c209884d06470c8c41e886b085a37845a94323825201cc52c83230eda0ea455e41a3825201cc52c83230eda2adc08d400d86fa04f409b800d1706001c6ee845b08b20da4009810d00d60d940d481b10346067425f8343011d0df622e86431706001a00ac129022600bc045885b002a00f40ed80b30e2d0c1607a804b20690bf604c836509360da2098c2e302b61c5c095813100b60bc212ec48510de0f4426a80490045065e197809d030613a2094c1970fd604a40cb921908a904a617184f302aa065c0948793102637ac43485e7242e03a43e58df704b9065e17e8749032e13cc0aa815b242e02840b2831f09110bf60cb9219032e04a42858e7b069e055490b850c832f0b8c0cb812905fa278c4728a05137621dc0cf853d075e08d41a9886910e6280c2f3881f07460dd44e482c722de02741978183084a13144f68e4308da058439f862513e60da428d8491033221bc2be42fd832e0bf40ad8a05137627240cf853d075e0e1c1be823506aa280c363828117290bf600e83051409065e171812913c621dc0cb8a0305fa26ec2c089c9003a0334007419785c6096c09489e310ee21cc3dd881f10d2179c19788e50a4626ec160807d095e0d140c182eb00da27cc1f78491032e07248a084d908320f3c0ce807f015a02c401683df13d10bf61718873103e21a43ca81290a46212c16086c71372451491689b5135a0b5c17e412982b627e490b851301d205547868155089a14f4282815b02520cbc445451381d20e2480d805b089a14f40aa887d1cf613cc137901a887703a421d448981d20ba42298183065e12240e481d1092e003c84c450f82b62d92216c52508591436074815b0a1a08cc174888a8a1b21dc439881f06ea3bf4333450b85c621141d78b40885b10b41d4808a8a130b8c538450582b61e92281c2e30f25140617185230a421fe2278c2e313c513a60e881c900be1c5a09ac485026909c6138846c822f11b408b44e185d61cb226dc149019913560e383d10819134e6798cc51946325c6818c61042a00ec44341dd89360a72018c1dd006107963398f7e8017079400542f385e625f2116c673045901a63398068899f22440184345868a002a0c6c18d0061122e339848a81f30bcc07c44cd8ce63f32176c2ed0061132e2ec800a86930d2400544c585e61d7c005416382c600c2252c4a5006106260c4800a853f0a7c018426185e6098225cc4e1001512ae3cb800a83f319cc0fc44a98a4e00c20dec1bd00151286339861c85370a6c01840e785e6039a14ec2f305391206300800a88f70bcc36d44778dfe00c2239c6730afd11b6179864a88d319c401844638ce6366a015c6730055117e179855a88af19cc3354115822a002a007c00f0061042e0858030889f11a4018444b8af6002a224c67309b5073e01881cf00151116255800a888322e4018443f88ee00c21aec35d001510de2828030833f067c005416182c2002a219ca81006103f607e803085ab0b54018442580160bcc250441b8ce611b2208c65b0061102e267803086f30de4018440980160bcc25c40e181c200c2203d1eb00610fce33983f287370e6c018435f86be002a198c0310662002a1fec48100610a0e141803087330e6400543fb9252002a1e3c3c700610fbe22b800a854f0a9c00543ed8bc600c21f1c46300610e4e339839287c319cc78d43d785e646c21e5c673146d0f0649b8030877f395c01843bb8ce617521a1c34300150cfe339833e87730bcc2c643b795e200c21dac67324050ece3ed8030875f288400543879d2200c21c2d1a700610df6833803086570cac01843639d7a002a1b0c56100610d6e8998030868f439400543398ce6433219bc50900610cd617990c6862b0bcc21943118ce63e0a187c673215d0c3620d803082fb05f4018430587c600c217dce4b00610bbe1798a1083cf19cc0f342a1854200c215fcdfb00610af6179866c85771d1401842b18e8600c2157c74100610ab6188803085470f8400542998d4a002a14bc69f00150a56349800a84f31a3c00542758d12002a138c68500150996331800a84b717fc00542598cca002a129c5eb001509461798746849717d400542438d36002a120c6990015088e18a8030843f092c018420d84b600c2105c30d006107be187803083c7094c01841d98ce61e1a0eac6730f190736179836281630964018401d86c200c200ac01d002a02c48fe8716832b008400c8716800318f40008bb306162e2a0c8c1e3006104c61058716824f164c6d682f71a92351c33a8d4a80bb223402e40a78bd2002a02ec6b3014d010e0938fd30086045c32486b300ba12bc05041278b4e168408b4105843e041207bc58f0729012e02481590095034624a8e4e809704c41fb80490a62156404c8479024e03440c1804b1f2e064410180f68323393c24a829511dd03de2d3861b03b212543ae404b82620fdc02485310ab2)))) (q (q (q (ReplayFast.packedGroup 6 0x7440ce826905a100560ad8001013202740c180f5095e0cbc29b8495002a08d400c84ef04d621bc90990f120ae1b1c372804907e2005c14e8117054600c417e84b90b960172018c90111fe0e3447d401985c601b40ad81290226026404e818301ea12bc1978717032a043402f805b02a6006405080310496094c7e981c5054223b41fe8f1701a61d9a018c2e301ea003c09481130132060c1978537092a065c163803100870efc092844a80630b8c0ad812901ea12bc0c4815701060a8c8569057053e1b1c36284ab0ca6007c07f8eb3117e29ea00fc2e314a20afc2288a4e80330b8c04c8183065e14dc24a801e802b0b8c09481130002026404e818301ea12bc1978537092a005438b8195009e043402f805b02a60d3c8c88019003f109414e808302ae415c47682a30dca12e412986c509560cd40f5401983060cbc0ad80a11a2634ac63380ed061635ac69d81c504160ff200ac0010132027407a84af09de21bc909905707e2005400bc433005a0d8419b8031028e380a00ac2e3000213bc82b815b009243c4909826b0132060c257832f0a6e125414e81170546028419a80430bfa111c12c843c800300542858017002a000400c800d16b1006600c8017003e00e617182d7021e04a427287790a9221a42f3832f03060e6c204849108320cf41358b250421007e0068017802e00545654019802a143a00bc01502b62d941718017025203fc16484e50ef215244358a590032048a00bc2e302520054000811302b62d8414087790a9221cc40f8e2d15090056000815b002e2d8c00b8001002a04a48cb8873103e38b45434017802a04a400b847f003301b403e4017802a04a407f82c902b6007c26f8a7f046a01f41aa819a802b0b8c00a81290226006412d82eb065e060c03e8fc30392017c01c86df00c6005c24d80e3099e1c5c0b58899063e0bcc0e682ef04a204d42628447062d018e12d82eb065e060c03e8fc30392017c1b44039819e0da2013c07d04b60bac19781830392017c7e185c90732033c31c85970e0a1c0c1308330803300540008ac8802b056c00a831f05ae0034007832f1116136c17d4015801a000400a8019065e056c05086448033056c4d0401585c6003416b815b0252044c14080a30002465c43485e7002a08cc11a818314de29d4254849108321094135833d03920acc066401585c6028c094815b022600341408f0f069e04a48cb8873103e0b5c0068001021e033412b80ef03c60b04543400d84b60b6c1978fc30689000600680190252465c439881f002a0b040004015801a005400c8129232e21a43ca811302b600048a280e680330064006802700021bf409480ff059e0c7c8b883510b86205413587ff1f0a1112013c00d002a04a4167815b156a000418f9145119a207c008c43506e100360ad8b65002a2b2c1718063007200547b7812909d61de42a4886b10ca46b4006858b16ba04a4275854910d6296474f806f10e6207c433853f092600444078027082a0e72031c2e3109900e6171812909d61de42a4886b10ca005416781a31d9222fa013c7ff02520b3c07f86fd06a2456414640158e1e006400a832f05ae1aa200fc15b16a5005600c8129002a007c013807304d60cbc431401f85c604a416784eb019a0d3c28787790a9221cc8a38a88802b0b8c06a8019025213ac387811302b6007c066834f00722cd45a88ac101523d6c0c587c50bce3de400a403985c604a4167801909d61de436b854905ca01cc433886910e62ab455d88330bce207c1358bfd09460dd425d83a7016e39f43c4808b1561007e09480d5059e0e04275815b019a0d3c000831f013e1f1c55a401982520b3c0ad806d003e035408d801914b2206401c806307022ad4916800080c700e4094806d059e007c06a811b14b2206400c815b158238b453e4039825201b4167801f01aa00640ad8b65004f04a416780d50236296440c80cd069e38dc00e401f803e1c3c0008183065e009c16b84090679009e094806d004e0b3c19684eb02b62ad42a0809e804f025474f401f82b62d941718129059e13ac3bc854910d621940368a59044e3b243638e9f0f222b2a00cc2e302521de436b400d82520b3c66886ed0969002e63a81a102920d32000c70f02b6003400580a105c6000404b809d066e0a6c0138ba30bee078400c8141003e09ba013c2e3024a025c19b815b026e04f400384331e8a132424c8369090204ac025826b10de1032000c33702b6088c10f80a1041a02c41b4801902920b8c09e809903060cbc25c85cd033a0004003401985c60da404c809d02b600bc0ed812b00b611f400ac26b0889002e094870f059e056c1768015001604dc219809d05620aec04c8369067600640928313019607dc14786f903d2167c04740198e1e0ac40c1832f0972125c129819d097a072c0f78f1102a5002e171815b05da0ac466e802f10fa04ac06680f101c609ec156809906d212e4025832f03b60194031886f0016055a00ac2e3004215c40b88027003205bc0b987851c8602d409b8cf318c2328c64b825f19650036387812902b60034176801502e205bc0b9878501aa04dc0178ca3192e32cc045830b08cd00560ad82ed0562005409b809d08660dec01c81ef055a12f424b84b8807302640dd400d866e04a4167870f02b6028400a8137086602741bd800d0116) (ReplayFast.packedGroup 6 0x43f0401785c600a400686c7003212c41d386e3006209ac2e980d50a7a02646f286f3013a0cbc0c181610b9a00e4206886f06d2077400b403989920f3c15c80068063022c1e6834906c6010a013c10b06d1006601380190002204a00cc1290052378c435886500620b8c00686f50dca1bdc07a8537092a026404e832f030600e401e817307c60b54219833b02a6094c3218018807b026429b8495053900e600080290a0204a46f1886910760034363842f02ae1054313904f0ff900c6171800d0dca03d40948537092a1b1c0008825105237b4413916f05ae02641978183001e0da414e80310971009e17181290052139400686c70002009c4128829165e1bdc37286f50a02152443588651bda209c08a8209083e3c5c31184b8804f0b8c0068129004e01b4039808b079a00e485b84a704d6008a01cc26b0f11009e04c80010f9604a4014887710e61eec05c80a5001a1b1c759800d000220ac3f0881305f6045424a85370dca0a7425c401f81ca04dc364400d82b6003400087a4801b007c00081290a02009c039800d0a6e00e436b85bd060500e60068183058e03d4148400d830600e400f8027001a04a4039800109ca14042a4886b14b220d401e82c70522035408e84b7065e22da01ec2e3025201cc0008ddf060603fc41383a9100900e60c1803d02b600e4017801f026e0c74148403d8002009c01c802f065e00fc6b481831b9634d4690859902f61f443f8823d042a084c3bd8c7480730b8c01c815b004e04ac00f80490252044c197803f032a01cc00084e50a02152443987bb013a02e438b80a5009e00f4048825904ca09d413c818308da16c4269813d065500f617180270252044c00f809d0e2e01840ad800109ca14042a488730f7601cc05c80a5007204ac23884130306009c094801f00e6000427285010a9221ac52c8835007a175c0e284b7024100f6171812909ca00042808549065e21a441d808f0c4e10c43c9403985c6056c013812b003e01240948113065e00fc0ca80730002140414a8299052e00f438b806100b60d1c8df8511030607242d882c7111a1b5c09880d50e5212cc1ed400d8072007c0ad800d014100e601c805d0252009c039815b00be01240378c430756060c0b4832f0002303c7ae85b70486463a037c15b004e00e402f8049065e04541fd8129022600fc0c1879105ae10fc47680cd01e2072414483db04e217ec098405f822a04a40398113189a0a9c0ca835f007e017c0c18d2080bf372c0d0810f003e00042cc8f5d0b0a0b5c07082a306860b0c22f8ec4807f04a4089803e80730b8c094802700e6056c089812b189a00e469a803f80be06940d7803f0e2d00e6171815b004e04ac02e8293000204a4272801f0a021524435883510ce20cc1978d6900722f0c4114039825201cc00088210cc216ec68a402785c6000400f879302f2204c013882b0072121407989d4804f0b8c000801f08aa04a427285010a9221a42f3879310d6219446080270f95018e0d083d70c19017617180010f25010e26580a7041100a60008504803f067c334873f0a7a13141c340158d8e1292000c2e3000214f40cf812902b6005404e832f030619e40ab81370132007c0be916f05ae010c15e84c506d227b404d829d0c0e06642df82f10ac60724437812b0bae2f541b68695175e2e1c32f8bd0803f0054000809d033e0cbc33c8099067604dc0148153047e00041978183033e19e41b4812902b6005429e809d01320cec014815300c60174030886f00da04dc0ab841d039a1fdc36386f3039e06441fe82c7038a01bc28a851d068e194c14a8bcf046a007c302808280df0b8c00081290226056c00a853d013a067c19786790306026419d802902a6073409b83fd058e055c20e86f30dc60b54031805d10de0ebc37a83db00c20d941f183bf0b96113c209806e8107056c00083af02520afc7598a7a80df00043a4812902b60c8c28540638306055c33c819d083a07340c8834080bb0b8c1978099033e19e429e81cb0b7e18cc035824b00360f542e6851a80530b8c02e8001065e060c04c8015026e067c0ab86790a7a04a4089815b013a0ebc0a4806300520dec23e841d21d2072c1d286f504d209ac2e283db00e62dec27c406380020cbc0c18099002a04dc0cf81570a7a126c14e843280bb0054000853d013a067c19786790306026419d813702ae0d3c0a9804300ba0bcc219405d8cf20cec1a781530306055c014841d05e643a41348440808745bc014847d07d500560ad8001075e14f400a835b094a03f418486f30dc609cc76e828507da07c416a8031833a094c0e44015802a0cbc00080990a7a067c018827f04f61072018cde5000100560008de501c60054000819f0252044c197867906d2060c0178299032e21bc0e84015800214f40cf911107a6059443e82731dba33343b082f903e232ca000c001002a0b7200cc47d03950056171815b0002026404e818301ea12bc1978015006210cc02e802d0032072c0ce817f0142010c0ab84b90dca42b2021c2e3013214dc24a8042803309ac1258253010623b437282d500310176094815b065e19e47d580a104d6090c0398c4c80630b8c00a815b000202640c180f5095e0cbc29b8495053a055c85686c70dca00640ba8fab0062090411a85fc8033026404e8183065e0cec25c82530396)) (q (ReplayFast.packedGroup 6 0xa6c415812d0f95058636787ca823f034c082c0610f5103ce05480f3014e200a079c52901520b1c36787511192219416b879909ba39a2053c0f5001a05846e34011863e04840ca88cd103e0b5c008408f9cca14ac11684ee811302240e080890b3e0bac13f827d011e028405386e50a6e05dc0ab800d023e08f2053c27d04d209fc0fb80890b3e0bac85f84970df2084c0e281b1093212fc35e809d0132029c0d28e1706760f341bd8210814f026404e859f03ee0cec0d1802e811f09fc020408984fe0bac020827d0112023c2d2815f014e185c30c8f16811f02840ab808f01e607d400684968113010417580a104fa09a404c809d03e206fc0d480891c2e041416e878502ca1b2411a821c820b385c05081f1020a05240a384ad046a08b400683cd0f0a08460358368811302840828089043e050c28c8149040a08d4116800d079a125c0fc8470840b31d46908d4d061634d2006c22d009600320facdc71ad202dc6e141778b4a057c24a819081af08b406b41158b4a029a062c53102b202640cc809d018a076a083cd691a4231340d68eed1a69035e11a804b079a108a041c3cd0469005600a803d0526034c04181cd01ae033440d80410f72261c06440cf8a7a02640a18045007300e405e40c9813a026424780bc81072d8c149804100ff07340664039814a076a00ac03d002a2a1c07e82cb046e29fa00ac01500fe0b2401c407f802a01fc2f28b6280ff05dc40d87b91032296400a80d316c6280c0ac876d031e13f45a5401586aa03f406982cb0dfa0e8c40c881b10ca1ee408a921900fe13ac12780150e6901fe4fc8159031e13f44f4403d8036034c290803d069e0d4402ac36105b100f60698205042200e690c8a0280370f9400d803901a614241aa8205242e13c201cc09707ca47a401e401b8072006c27885e5012d006e0658039003613c2013c2fb0192136c0598026803701fc462809509b2041c0fa80d307ca13fc38382e101d21bac4ea8055003614f42a188af0cd2013c31384ff1136175c0ec407f807201fc90b83e4807300e41f28241046a08b41e6824b019e1c1c0418485038e097404e82fc849708b40658243890a0b6c375860b113615cc27d82b90cde19a2120c3e501961cbc01e400191ae000211fc3770001049e093800083db07b400040db81b600020ebc1d70001079617181e5000108f62af800084770b8c85a423986fe0002116c2e3045a0002034c00105c601a211ac00105c6122a113c3c3000103e607c800084430b8c1de421585c60a92109c4cd000100d6171803484232edc00041f983f20002106c4a10001082e36e800083ef0004171847283df0b8c38d41eb85c611a20f4c463000100ae015800083cf115c00041e18aee00020eec2e31f2d076629a800083ab112400040eb81d6000206bc0d700010406080800083a321fc00041cf883600020e5c691000107261998000837b09dc000413b82760002051c2e3014506d63898000835f2d2400041a585c606d20d1c3f30001067e1e48000833b1cac000419b8e4e00020aec15d000106661c98000832f0f840004195872200020c8c00105c60f2a0c5c3bb0001062619f800082ff0b8c7b5417d8c5e00020bdc2e3076a00020bbd1a5000105c6463800082df4184000416b80020b8c19c4169988200020b2c2e3216d058617190ac82bf0b8c188800082b70004171817682830b8c1878000827342c4000413598aa0002098c715000104ae7be800082530b8c82e41239d120002090c6e90001046e3778000822f00041718ff8822b3114000411388560002085c2e308c903ce0f3800081e33fbc00040e78cae0002072c655000103862ed800081a708ec00040cf85c62ab2065c2e3155d02e63158000816f19ec00040b18cee0002054c62d0001029e17185af0001027e1718e4281370b8c4ee409785c62cda04ac2e3165d024633f800081171774000408385c6258203fc2e313c101f632c800080df1a0400040618472000202fc1d9000101761108000809f0754000404d85c6259a024c6830001010e1718a4e807f0b8c4d8403985c6211417180010072121403984f709ae130c11d803d166e1534246886710da0294419889f0a122164596846f08d61bac3298eab090d00f61718b4080730b8c5a08e9505c614f459b8967155e0b7c375804d0bde226a018c2e30982131c1ac4029947a000200bc001242612bc37a90d2801b13bc81a4001802e0ebc00084550062005c17584af04b604a401484e500020ebc280854910e61eec43487950bce0034363873b0ea20cbc0c1807d0c4e19e404e8157039201b44098099083202e419d850711f100c61718017001a1b7c257825b005200040ad86c70f26204c3f08647006201f412e848506ba0d0c03f83cf05f900c60148129001a1b1c2e980d50866005c175825b09ca00040ad83af0a02152443485e70c8e0cbc0c183c704ba02740ab830d04160de200cc4af1025005e00c80291bd621ac4328017001a1b1c00081290f9637b44154017825200a400c8deb10d2179c28f84e5073600a400686c700320b5c00b85d301aa12740c184250679005e00c8017098200c400087ca806300a4094800d0d8e14f404c8deb10d6219443485e70a3e13940008ded10560e6c1978183053a058200bc029001a1b1c00c87490062005c323850a8063) (ReplayFast.packedGroup 6 0x1746b44059801e148416c403f801e035409b8545031d007e00f87a502b2003c00f87a5000a12bc409803f08aa02a4298814301aa15140c78823026a1ea201fc01f000a06cc3d2401f803e150c002805900e201e481b88131bd621cc3dd8077012e026c0e3805d000a121401f806d07ea08d403380a5020a02fa04dc54300ba001408a817b09c1025e007854300b2001403c9037102637ac434883b00e21f8400f86270a4214f415783d907ce10c420982ab06560da42b9825c80ef01e40028071090a007c03b8097055e0f641f3818c812f150c02c800500f240dc4098071003e01746438dbb093e372c08a86150c32372431f81b480f3016400f8e4f0b4e03440028537181a0642038c01f03a6003c29085430a6621a441d8059000a40dc4098163075201741168dba80b3003c06a801f0c4e0014066801d10561ea40b48061104603a43f584e5197e03fc6f181d9058e21a443585d7095e060c2f38a5902fe204c248811d090a0f3431a401f801e0164038854310ee21b444f88730f76007c00284550f5202a403081c91ade048c2eb80d700da06ac05f822f1a6d01c6007801f0236115202cc54300ba007e21b80058f96007c007801108aa003c29e80970f4a1f8402785211f72037c43587eb0136001424a84ef0aba38d4415810f1472016403c4005801e1e94290853d012e1f8406f87eb1f7221a42f3804f0022204c3278329013a060c0f780a700e2001409f8d1d026e31e408c849f004a3d5416b8840814f003c3d287a900c2199a04dc00f106a01cc0de81711025007e00780970bca1f2c3f087eb0082056406a8045031e022c039876f1026026400f405f82b214c40cc805f00d21a3204bc09702b2026a051c4f50045026e0078099012e010402287cb0fc2208c3d481b503b6067c05680611e2202d403284f50262175c01140979046003c3d2887710ce20cc11387a8810708b4041409587620204011405b87b21b9c334404d845a214c11a4047846a03c46b340238046012c2064043826e21bc02181cd01fa099a021c0cd1be60da4061804f042d00fe206859d011236ba00dc22d005d003e281801b0086025c00780cb007e140c291854b10e6207c7168508807f011c0aa84f0801f00fc0238137001d010e0ac8046807f011c0ac8097009a140c01f831f0e76148c27280f903360dbc1a783530d8e03343c88042807f140c18f804702b2026c291819b06a600fa026c155008f01343a4802f009608b402e804719e501360178503009602c404a80a7009a0c7c0518041019a034c1a79127072e09341b986d303fa206c18c87b924363c72026c3e509ee140c0538531005e012c04e80d306b6026406683b3069e0134065859703b6464402d84d4816313b41828650814f0f948f184f0808f060c02340558e920172012c01100aa459c0128181040e080c7278d171aae360401d80d3064d00968b3853d17ae2f6c0c08d8901620e14888809d0172355c39b81ef1b0210a421381fd03e2345c69f803b05ee0bfc012813e80ab004402a80b11aae362405c8bd717b606046c2804b1b0210a421381fd03e2345c69f803b02ce04fc3ea8765064a0bdc05340b19b1202dc0588d871b0a362c11681e5080a086202ac0110306345c0c08d850096360401d859b00aa04fa053c30105fe00963d58374802300940088749014203840548d8900ab034c0a08d56804b009402a8b62804b038416787490142004402a8529004a029c85980e503420f1418f80e681cb034c3a480e502be27ac4db843f0d9e287a053c155005e08b4053402580aa03843a480a10152036c0128d0706ce36dc0aa80e7803a42ca072c0f50019038602a87a4814f03a408183b1025d015602a80e101ca029c2948fb910d21e5405487510e6e138c43588650f5243d414d8a56814f14a4070805500221d2405080a90d8e1b3c05386c71f7221cc40f80d303c2355c1ba8d8903fe0d3c066829081cb14a40708fb910d21e5402a874901521cec09087510d9e1b1c05080a7814e1f72070ca8700ab015409a80610a5202a443b886910da20ec44f80910092194c5a591b90cce10c405290950826054202ac0a90a523ee4436889f047221a400887490142018409181c902de194c07285d701c20154073858101e61d540aa80a701de2af44e486cf059e3632077c1e307820bec26d80ee81e702a489e40e78f2a14a4054882f105a039c36387510e7221e440683210ea5039e416882f0f2a20ec29480a901ce044c3a88d731baa1ce40ff8567048a18ea073c179025901562eb85291f7221a43ca80a90e761d4436386cf0e2207b409c8d8503fe012c31d90cf1b0100463a4805501e61d2400880890142047c07340f38e92004404480f302021b3c0c241018e92022405080110fba02a405340f38e7614a40548751119623ac3e98fb71bd63ee426b92131001039e39d80a9014e0b1c16b82e903060a0408080e701d603cc3d8410190062004402880b10ee32fc37e835701fe219c06a87ff1c560a3a073c0a90d9e1b4c36587b1106220fc3e187f30202076407f80e501ce22fc79b412d8f961b3c4094011858e004202ac11f011202a405080a70a520b1c096816102ca152c439881f06ea0d3c02a4165a1c62d8a0b0c0891baa05046b9412d8f4a022405480a1014e21dc435886510260b1c0b080eb0e6e))) (q (q (ReplayFast.packedGroup 6 0x57204dc17d0009025e782800e812b3de4007408f8262003a044c12b001d021e1d4800e810b109c00740818a42003a03fc00711bd019e167800480c70b240024057800e0c92028c429001d00de05c800e8063001c5a3402d800e25b2014c0071201007e00389f08033001c4f34017800e27da009c375000900460038a888003001400080030096034c23c8017014235840098011198a04dc63e85c10112060c6b983071a25004600184790021005e009800308f2035c008c06d001e001c00280d3002100060078005000e004c00180d308f2000406b806d0023199c5b240018026000c23c8011000a003c0038003002e034c23c80010cce03044fb8b610f6e296474f82d71581000600184790142050400983cd00da008c2638019026e00040a681e51a110066003800500260f340368023098e000c00b80890096023c0fe8099013a11e4050814101a61e1400c815300b208940f2843303ae0d4c53e4019801e001c0028089058e034c1a78375102a20743ff88eb10ee27dc5b0828f04920aa456081f314f9005e002800f000611e405081410026034c00c84d707ee0ec427785df013207f400b801f10ee01648dc886910e60d3c05280510bce207c01a8375005202e40168c89072a348a016c00f000e000c23c8013014200a405c802d18f20464502402d800a001c00783950706320c16790cf0daa3d9a014cdcd1a4a03dc64540198876004c1e6802300da005e002800f000611e405080d30cce007a009c005001e000c0698479079a175c20283f9080200c40098017038e07042f685750032043c88c8085011e182c140801f041214848dc81cb083e08aa00cc1ad03e207040dc8019026e40d42294019800a003c00380d319e6302423a8c97196633746518429018e086c90f4013813207dc0018405079a00a4009810d016601ac01a81b1006e00640164037879a000c20280b3021a069c035402d83ee06ec0ab8507050d00a604e81f700060f3423c84010052029401a802d067606ec17e81db0936385c2e3813d1c121b040bd85a3041d00d6022813703b500c6074838880530014007800701a646e45b2401f800a001c00789f716c20b3c012401980ce05ea00bc00308f2071c050400380ae00140698041005e000c6b4805d001e001400b8041005e052406980031abe2f3c05291b9013a02cc00c8519083e007c2088378803f001400b802f0292034c0018d5f04da0f5c8b6401988f60bd2001c005000e005c0f881fd014a00a40698149017a1eec45280190c7e194c0378091003e06846908d4d0c1a000a00fc041002e00a400c863f029205140fe80b3003e06fc131804e803f04f42418369093604a402e82af0e7a1d6c0fc804f058a0ee200cc017029204f40f882030082146420f810b0446049c0c58062802f0274002800f00ae00a416980d3002e35a463a8c8703fa080c0f88d211b8e353401b80b910e2021c8ee87cf1a6a38f40d59015189a02ac13181a9072a009200bc0290c06144402b84210a3204cc16983cd003e06ec018817502e6120c00b8019037e00d200fc0290c06144402b81430a2a0b4c1e68147009e007c02e4029805205540174057826e00ba024c34f05b100fe02b80ec805300a40ac802e8053003c002800701a600a424e84af01ea07540508d690342321c10181fd03e2371c6908d4d22ba00dc3ea87bf0eca0374192807305ee199c0be8b60805300a401f81c1037e0bac04e80fb009e087201fc005001e00fc02480a1078a0d3c02a83a9022236ea02ac007000a27c40be8b588093001c002800f007e060c017809d002a03ec02a83c51b7605241d4804905f601fc18a81ce80ff081415984ac80ab00fc0274049800a2ae448689c10a5a0d3c0be403f830600bc01f81370add00fe007800700ba110c1108dbb07522d72014c005005e034c6b4804f0f06017200fc48510a61c7c10a4019800a034c69c826d02da353a008c083045a0252003c00f000a006406d80a90022001c3a4853102b2101c069802f173a330404e804b0a9e07f46788c9502ce1f3c00f8d05018a187c2bc8028803f00140078e3d0152034c66081f119622e7406d80d903be327c0848c5c8033001400880070e9214c40ac80d3013200bc04e815b028204941268b970096153c64781f7194a0c7c0c88cbb00760f740ed833b080e065c3e782011986036464c401180aa001e00780050152034c00381590ee2341a003c0050eea001c329801f046a020c00c803f08e202940078005002208b424280d3038e01e40c9808100da02fc3dc881b14fe27e47168ac2807f003c008801f046a08b42428519083e0cdc0e3831a800f003c00280d301521d240038d6f1ae205ac30a8028800f003c05480070406374a003c00f0022007c1168485046a02a43a4845b032e0bac0e381fb022e0d2c0fc80071a0d007e007800501a602a400f4019800a003c05487490a8601740698019003f35a41018dc68033003c00280a901a614a42a5886d113e01242eb85430022035c0368666800b0064002801f23d21e9200fc019001e007c00284af0dd60bac409846101aa3bfc21c807e8033003c00f800508aa1cec17580190f4a0174257881301d637ac36388690b921cb42f380d51ef2071a00cc0050032003c22a80a90f5204d4411803f008101e611681c701ad01de43b800e80e3) (ReplayFast.packedGroup 5 0x48f48025800608b412140238002043c005840f23d2047c00a834f00b227e200cc00101e2002c8f48235021e103c08f80191b6201640d7401f8356347c6e0803f1a650066000810f001600642078099006a0e2a00dc1fd0add006600091e9046a0524017400b801641e404c80a50032473c05a80650022175c00d808b0145006e00a8a028023047c00a89bb002227a200cc0010016056483c80b30612003e00a88e48017047c027800b0032000c041822d003e006c8b78cc50292003c0ba81730bf9003e000811f17a6043c29e809906d20a742fe82b3001e0ad200fc019009e043c0668153042e02cc12a83688037000400c853d002a006c0a4814301aa412416b82310651006e0008019000608b4027801510ea0a044fc800105ae060c001822d10ea043c041811f0a7a0054040854b10d221b42f3889f0036194c0e5809113e6175c313841922220acc15b82cd1c05006e0008003010611c410187808033013c005810f023e005411a8bed1ad2068400c820d035e02042a58867005e052463a81f11a9a0c0417f8229012e26ca00cc00103422fbc29e81530c1a023414e400b8002043c07e802705f600740a78235014a11dc00540179066022200ad2190001004603e808e801311e400140018022000400a8159045a000c00480610036005c00c80810c25006e000801502b208b40018061027601cc05e8030802b0b7400d8001002a00bc0348041019a0d3c02280d50012018402a801f00e602ac16380b101c61c1c1b5401b80020054020804501aa00240308087012a091c427809900fe1ee401c401580360002004c0010bca055400d40018052008c00a84f50a6200040ac8025030e473c00481e7005a1014056820a8053008c00a8001005200960208099239e00d2011c001002a13d40ac805f030e012c0e384d50046105c268401580ba00ec0128015000208d40c1802b00a234d46e380371a4208cc8ae87d70f5a03c46e4823f07fe07040838c4d1b0a018c019805300e90146277853700760054000823517de06b40d5823f01264222015c235013a08ec04f802b047d00ee0128001046a169c08b80a11b91009600a8203000208d400a81831a4236ec01d81a117e22fb41198dc7010a01440f88d4d02ce1f3c3ea8b811c7a1d9402b830105fe215c3d9889d004a01b40d580bb23ba34d2012c2330f12175c0d6806f23aa34d200ac001023e08d4038400f880601aa003c025001d00160038015000900f6003803d0009002e005800481830bcc00240bf844e003a05ec667001d02e61278004816f217400240b1800e1d62055c4e7000902a61d6800e814f067400240a1800e)) (q (ReplayFast.packedGroup 4 0xf40068067014e244c024400d800200f45648007801600040878007002200640a6811f00ee21cc40f834f00261eec09b921b017a04640068653001e08d46438c7b0036013a007c001000e01dc434883b0102043c1e682f108e202a4027818910a50036005811f000e01dc439881f021e00441a78013017a04640368019029a04dc03388690bce139404081cb0bae007400180d7001a2d6c0c1800e803b08d40788c848033002c08f88468023002c08f884702a5001e0008007055e007420580fd0a7a009c0f5823501e206bc5f5400780160044003806716c5001e008804f05ae001a008c0010016047c29e810f0e0e0b7c23d801100260e3c036807300f212140018bd503d206bc6c1401180020a4c0088025023e08d407881af1b62011c0db81c3003e1882008c00b00f2000c01780f1035e312408c81371909003e00582c709ca020408f82910d8e3b6c05e400b8002003c02080cd013247a40058015039a03f401a80a500323c4405a80650022175c051808b1405006600081590132010407e8035055e027429e80030d92126c868400f802a27e4000800b0032003c08f80810a9621cc3dd80cf002a26ec00080810a9621cc3dd88671066005405f89e9000608b403c806d008602940e840198002002c00a80051391002e00580230032) (q (ReplayFast.packedGroup 3 0x91c04d8087000d001600080030016056404c811f008247a40048005006a033c05c80a50f662a1c00b8b4a800b0004001800923d200140108913082e41e2003c00100063b045ad40038016001c00180c1023e003405b82c7039a0fa40668482801b002c003800d00c62b0a006c001000e000c06081cd023e0034009881b0f72032406686eb015d000e000800d055e10dc1db800101fa0034141843707ce003c12482eb0005003e173800c800700040058015001a10dc1f380fd0a7a0abc02d86eb073e027403d83a1098212147a2804d00e6000c610814b03b90036000800d000e0014561400d8002002c08f80070102) (ReplayFast.packedGroup 0 0xb000600048f48041023e0354066834f000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29534 : (runProg 6 (evenMask 217) (s29534,get4 s29534 0) p29534).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2102 := (m.sepC 40 (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6567 := (m.poolC false [27, 63] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h40 h63 h64 h70 h78 h79 h84 h87 h90 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u20 := (R u84 Z989 84)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u107 (R u79 Z2421 79) 107) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u79 (R u78 Z648 78) 79) 109)
  have good : Claims4 f s29534 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3575,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u70 Z1135 70),Z5054,(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨Z1880,(R Z6769 u16 16),Z1880,Z1880⟩,(R u84 Z2673 84)⟩,⟨⟨(R u84 Z187 84),Z3793,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u90 Z1350 90),(R Z5581 u87 87),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨Z2087,(R Z7264 u64 64),Z2087,Z2087⟩,(R (R Z2865 u40 40) u64 64)⟩,⟨⟨(R u107 Z542 107),(R Z4414 u87 87),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1475,Z5774,Z1475,Z1475⟩,⟨Z2294,(R Z7389 u16 16),Z2294,Z2294⟩,(R u43 Z3019 43)⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z4696,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1658,(R Z6007 u40 40),Z1658,Z1658⟩,⟨(R u113 Z2518 113),(R Z7753 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3309⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3620,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1160,(R Z5458 u22 22),Z1160,Z1160⟩,⟨(R u109 Z1931 109),(R Z6833 u40 40),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u113 Z2720 113)⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3830,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1377,(R (R Z5671 u63 63) u127 127),Z1377,Z1377⟩,⟨Z2176,(R Z7317 u16 16),Z2176,Z2176⟩,Z2881⟩,⟨⟨Z589,Z4538,Z589,Z589⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),Z5808,(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2331 45),(R (R Z7478 u40 40) u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3085⟩,⟨⟨(R u84 Z1016 84),(R Z4954 u22 22),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6286 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2551 113),(R Z7790 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3679,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1240 84),(R Z5499 u22 22),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u70 Z1982 70),Z6867,(R u70 Z1982 70),(R u70 Z1982 70)⟩,Z2775⟩,⟨⟨(R (R (R u8 (R Z379 u6 6) 8) u16 16) u40 40),Z3868,(R (R (R u8 (R Z379 u6 6) 8) u16 16) u40 40),(R (R (R u8 (R Z379 u6 6) 8) u16 16) u40 40)⟩,⟨Z1409,Z5700,Z1409,Z1409⟩,⟨(R u107 Z2226 107),(R Z7339 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z4584,(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨(R u78 Z1559 78),(R (R Z5837 u63 63) u127 127),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7601,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u109 Z3141 109)⟩,⟨⟨(R u84 Z1033 84),Z4996,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1780,(R Z6426 u40 40),Z1780,Z1780⟩,⟨(R u49 Z2591 49),(R Z7834 u40 40),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3738,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1306,(R Z5544 u87 87),Z1306,Z1306⟩,⟨Z2032,(R (R Z7067 u16 16) u64 64),Z2032,Z2032⟩,(R Z2813 u63 63)⟩,⟨⟨(R u90 Z488 90),Z4116,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1449,Z5741,Z1449,Z1449⟩,⟨(R u43 Z2247 43),(R Z7363 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z2978⟩,⟨⟨(R u78 Z815 78),Z4642,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R u79 Z1610 79),Z5866,(R u79 Z1610 79),(R u79 Z1610 79)⟩,⟨(R u49 Z2495 49),(R Z7672 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3189⟩,⟨⟨Z1076,Z5034,Z1076,Z1076⟩,⟨Z1847,Z6590,Z1847,Z1847⟩,(R Z2651 u20 20),Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3598,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1143,(R (R Z5421 u22 22) u87 87),Z1143,Z1143⟩,⟨Z1885,(R (R Z6778 u16 16) u64 64),Z1885,Z1885⟩,(R u49 Z2682 49)⟩,⟨⟨(R u1 Z211 1),Z3799,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u90 Z1355 90),(R (R (R Z5586 u63 63) u87 87) u127 127),(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨(R Z2098 u72 72),(R Z7286 u64 64),(R Z2098 u72 72),(R Z2098 u72 72)⟩,Z2869⟩,⟨⟨(R u107 (R u79 Z551 79) 107),Z4476,(R u107 (R u79 Z551 79) 107),(R u107 (R u79 Z551 79) 107)⟩,⟨Z1497,Z5780,Z1497,Z1497⟩,⟨(R u45 Z2306 45),(R (R Z7396 u16 16) u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u90 Z927 90),(R (R Z4708 u63 63) u127 127),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1664,Z6134,Z1664,Z1664⟩,⟨(R u49 Z2523 49),(R Z7765 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R Z3313 u127 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3637,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1164,(R Z5469 u22 22),Z1164,Z1164⟩,⟨Z1960,(R Z6842 u40 40),Z1960,Z1960⟩,Z2745⟩,⟨⟨(R u8 Z304 8),Z3843,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨Z1387,(R (R Z5679 u63 63) u127 127),Z1387,Z1387⟩,⟨Z2201,(R Z7322 u16 16),Z2201,Z2201⟩,Z2885⟩,⟨⟨Z611,Z4548,Z611,Z611⟩,⟨(R u90 Z1546 90),(R (R Z5815 u63 63) u127 127),(R u90 Z1546 90),(R u90 Z1546 90)⟩,⟨(R u45 Z2337 45),(R Z7488 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3097⟩,⟨⟨(R u84 Z1020 84),(R Z4963 u22 22),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1742,Z6314,Z1742,Z1742⟩,⟨(R u113 Z2555 113),(R Z7795 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3341⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3707,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1254,(R (R (R Z5505 u22 22) u63 63) u127 127),Z1254,Z1254⟩,⟨(R u70 Z1988 70),(R Z6871 u40 40),(R u70 Z1988 70),(R u70 Z1988 70)⟩,Z2781⟩,⟨⟨(R u1 Z414 1),Z3876,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1419,(R (R Z5706 u63 63) u127 127),Z1419,Z1419⟩,⟨(R u107 Z2232 107),(R Z7345 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2949⟩,⟨⟨(R u79 Z758 79),(R (R Z4588 u63 63) u127 127),(R u79 Z758 79),(R u79 Z758 79)⟩,⟨(R u90 Z1563 90),(R (R Z5846 u63 63) u127 127),(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7619 u40 40),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3158⟩,⟨⟨(R u84 Z1037 84),(R (R Z5001 u63 63) u127 127),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u43 Z1789 43),Z6442,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2605 113),(R (R Z7841 u40 40) u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3759,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u90 Z1337 90),(R Z5549 u87 87),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R Z2043 u111 111),(R Z7127 u64 64),(R Z2043 u111 111),(R Z2043 u111 111)⟩,(R (R Z2835 u87 87) u127 127)⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R (R Z4120 u63 63) u127 127),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u90 (R u84 Z1453 84) 90),Z5750,(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨(R u43 Z2251 43),(R (R Z7371 u16 16) u40 40),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z2984⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4647 u63 63) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1627,(R (R Z5871 u63 63) u127 127),Z1627,Z1627⟩,⟨(R u113 Z2506 113),(R (R Z7677 u40 40) u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3207⟩,⟨⟨(R Z1091 u87 87),(R (R Z5041 u63 63) u127 127),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R Z1859 u40 40),(R Z6650 u64 64),(R Z1859 u40 40),(R Z1859 u40 40)⟩,Z2660,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3606,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1152,(R (R Z5427 u22 22) u87 87),Z1152,Z1152⟩,⟨Z1889,Z6796,Z1889,Z1889⟩,(R u49 Z2694 49)⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3813,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u90 Z1359 90),Z5660,(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨Z2102,(R Z7298 u16 16),Z2102,Z2102⟩,Z2873⟩,⟨⟨(R u107 Z558 107),Z4504,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1507,(R (R Z5787 u63 63) u127 127),Z1507,Z1507⟩,⟨(R u109 Z2315 109),Z7424,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3067⟩,⟨⟨(R Z958 u20 20),Z4716,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1669,(R Z6234 u16 16),Z1669,Z1669⟩,⟨(R u49 Z2527 49),(R Z7775 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3652,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1174,(R (R (R Z5487 u22 22) u63 63) u127 127),Z1174,Z1174⟩,⟨(R (R Z1967 u6 6) u40 40),Z6846,(R (R Z1967 u6 6) u40 40),(R (R Z1967 u6 6) u40 40)⟩,(R Z2756 u22 22)⟩,⟨⟨(R u79 Z341 79),Z3854,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1393,Z5691,Z1393,Z1393⟩,⟨Z2205,(R Z7328 u16 16),Z2205,Z2205⟩,Z2890⟩,⟨⟨Z615,Z4558,Z615,Z615⟩,⟨(R u90 Z1550 90),Z5828,(R u90 Z1550 90),(R u90 Z1550 90)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z7538 u64 64),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3102⟩,⟨⟨(R u84 Z1024 84),(R Z4971 u87 87),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1755,Z6366,Z1755,Z1755⟩,⟨Z2574,(R Z7805 u40 40),Z2574,Z2574⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3713,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1279 u26 26),(R Z5525 u87 87),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R Z2017 u40 40),(R Z6880 u64 64),(R Z2017 u40 40),(R Z2017 u40 40)⟩,Z2786⟩,⟨⟨(R u65 Z446 65),Z4080,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1434 u20 20) u26 26),Z5712,(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨(R u107 Z2239 107),(R Z7354 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z2960⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u111 111),Z4608,(R (R u79 (R Z774 u77 77) 79) u111 111),(R (R u79 (R Z774 u77 77) 79) u111 111)⟩,⟨Z1573,Z5855,Z1573,Z1573⟩,⟨Z2480,(R Z7642 u64 64),Z2480,Z2480⟩,(R Z3179 u64 64)⟩,⟨⟨(R u84 Z1041 84),Z5015,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u107 Z1819 107),Z6482,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2616 113),(R Z7848 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3763,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R u90 Z1342 90),(R (R (R Z5565 u63 63) u87 87) u127 127),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R Z2048 u111 111),(R Z7152 u40 40),(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R (R Z2839 u87 87) u127 127)⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (R (R Z4365 u22 22) u63 63) u127 127),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u84 Z1459 84),Z5758,(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨(R u107 Z2271 107),(R Z7379 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z2989⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4676,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1648 u16 16) u64 64),Z5978,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2510 113),(R Z7686 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3301⟩,⟨⟨(R u70 Z1124 70),Z5045,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1867,(R (R Z6671 u40 40) u64 64),Z1867,Z1867⟩,(R u84 Z2664 84),Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3616,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1156,(R Z5449 u22 22),Z1156,Z1156⟩,⟨(R u45 Z1899 45),Z6819,(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R u113 Z2713 113)⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3823,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1365,Z5666,Z1365,Z1365⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7308 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2877⟩,⟨⟨Z579,Z4520,Z579,Z579⟩,⟨(R Z1516 u77 77),Z5802,(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨(R u109 Z2325 109),Z7457,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u84 Z970 84),(R (R Z4726 u63 63) u127 127),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1677,(R Z6254 u16 16),Z1677,Z1677⟩,⟨(R u49 Z2531 49),(R Z7783 u40 40),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3324⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3658,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u8 Z1211 8),(R Z5495 u22 22),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u70 Z1976 70),(R Z6855 u64 64),(R u70 Z1976 70),(R u70 Z1976 70)⟩,Z2764⟩,⟨⟨(R (R (R u8 (R Z375 u6 6) 8) u16 16) u40 40),Z3861,(R (R (R u8 (R Z375 u6 6) 8) u16 16) u40 40),(R (R (R u8 (R Z375 u6 6) 8) u16 16) u40 40)⟩,⟨Z1400,Z5695,Z1400,Z1400⟩,⟨(R u43 Z2222 43),(R Z7334 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u78 Z709 78),Z4576,(R u78 Z709 78),(R u78 Z709 78)⟩,⟨(R u78 Z1555 78),Z5832,(R u78 Z1555 78),(R u78 Z1555 78)⟩,⟨(R u109 Z2363 109),(R Z7572 u40 40),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u45 Z3111 45)⟩,⟨⟨(R u84 Z1028 84),(R Z4976 u87 87),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1772,Z6410,Z1772,Z1772⟩,⟨(R u49 Z2578 49),(R Z7816 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3719,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u90 Z1286 90),(R Z5532 u87 87),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2023,(R (R Z7062 u16 16) u40 40),Z2023,Z2023⟩,Z2797⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4102,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u90 Z1442 90),Z5729,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u43 Z2243 43),(R Z7359 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R Z2971 u26 26)⟩,⟨⟨(R u79 (R u78 Z807 78) 79),(R (R Z4620 u63 63) u127 127),(R u79 (R u78 Z807 78) 79),(R u79 (R u78 Z807 78) 79)⟩,⟨(R (R Z1597 u15 15) u63 63),Z5860,(R (R Z1597 u15 15) u63 63),(R (R Z1597 u15 15) u63 63)⟩,⟨(R Z2484 u111 111),(R Z7654 u40 40),(R Z2484 u111 111),(R Z2484 u111 111)⟩,(R Z3184 u64 64)⟩,⟨⟨(R Z1064 u22 22),Z5025,(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1833,(R Z6566 u64 64),Z1833,Z1833⟩,Z2633,Z3496⟩⟩,⟨⟨⟨Z176,Z3769,Z176,Z176⟩,⟨(R u90 Z1346 90),(R (R (R Z5576 u63 63) u87 87) u127 127),(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨Z2080,(R Z7201 u64 64),Z2080,Z2080⟩,Z2847⟩,⟨⟨Z512,(R Z4384 u87 87),Z512,Z512⟩,⟨Z1471,(R (R Z5767 u63 63) u127 127),Z1471,Z1471⟩,⟨(R u107 Z2275 107),(R (R Z7385 u16 16) u40 40),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z2993⟩,⟨⟨(R (R (R Z904 u20 20) u22 22) u26 26),Z4684,(R (R (R Z904 u20 20) u22 22) u26 26),(R (R (R Z904 u20 20) u22 22) u26 26)⟩,⟨Z1652,Z5991,Z1652,Z1652⟩,⟨(R u113 Z2514 113),(R (R Z7722 u40 40) u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3305⟩,⟨⟨Z1128,(R (R Z5050 u63 63) u127 127),Z1128,Z1128⟩,⟨Z1875,(R Z6742 u40 40),Z1875,Z1875⟩,(R u84 Z2669 84),Z3557⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3581,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u70 Z1137 70),(R (R Z5055 u63 63) u127 127),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1881,(R Z6770 u16 16),Z1881,Z1881⟩,(R u84 Z2674 84)⟩,⟨⟨(R Z189 u72 72),Z3794,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u90 Z1351 90),(R (R (R Z5583 u63 63) u87 87) u127 127),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨Z2089,(R Z7277 u64 64),Z2089,Z2089⟩,(R (R Z2866 u40 40) u64 64)⟩,⟨⟨(R u107 (R u79 Z545 79) 107),(R (R (R Z4418 u63 63) u87 87) u127 127),(R u107 (R u79 Z545 79) 107),(R u107 (R u79 Z545 79) 107)⟩,⟨Z1477,Z5776,Z1477,Z1477⟩,⟨(R u45 Z2299 45),(R (R Z7391 u16 16) u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u107 Z3028 107)⟩,⟨⟨(R u90 (R u84 Z920 84) 90),Z4700,(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨Z1659,(R Z6026 u64 64),Z1659,Z1659⟩,⟨(R u113 Z2519 113),(R Z7756 u40 40),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3310⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3632,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1161,(R Z5460 u22 22),Z1161,Z1161⟩,⟨Z1939,Z6839,Z1939,Z1939⟩,(R u113 Z2725 113)⟩,⟨⟨(R (R u70 Z296 70) u72 72),Z3831,(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨Z1383,Z5675,Z1383,Z1383⟩,⟨Z2177,(R (R Z7319 u16 16) u64 64),Z2177,Z2177⟩,Z2882⟩,⟨⟨(R Z590 u16 16),Z4542,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1541 u22 22) u26 26),(R (R Z5810 u63 63) u127 127),(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R u45 Z2332 45),(R Z7482 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3089⟩,⟨⟨(R u84 Z1017 84),(R Z4960 u22 22),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z6290 u16 16) u64 64),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2552 113),Z7791,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3680,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1242,(R Z5500 u22 22),Z1242,Z1242⟩,⟨(R u70 Z1984 70),(R Z6868 u64 64),(R u70 Z1984 70),(R u70 Z1984 70)⟩,Z2776⟩,⟨⟨Z406,Z3873,Z406,Z406⟩,⟨Z1410,(R (R Z5701 u63 63) u127 127),Z1410,Z1410⟩,⟨(R u107 Z2228 107),(R Z7340 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u78 (R Z720 u77 77) 78),(R (R Z4585 u63 63) u127 127),(R u78 (R Z720 u77 77) 78),(R u78 (R Z720 u77 77) 78)⟩,⟨Z1560,Z5840,Z1560,Z1560⟩,⟨Z2435,(R Z7604 u64 64),Z2435,Z2435⟩,(R u109 Z3150 109)⟩,⟨⟨(R u84 Z1034 84),Z4997,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1781,Z6430,Z1781,Z1781⟩,⟨(R u113 Z2602 113),(R (R Z7836 u40 40) u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3739,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u90 Z1334 90),(R Z5545 u87 87),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2035,Z7068,Z2035,Z2035⟩,Z2816⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (R Z4117 u63 63) u127 127),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u90 (R u84 Z1450 84) 90),(R (R Z5742 u63 63) u127 127),(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨(R u43 Z2248 43),(R (R Z7364 u16 16) u40 40),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u90 Z2979 90)⟩,⟨⟨(R u78 Z816 78),Z4644,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R (R Z1620 u87 87) u127 127),(R (R Z5867 u63 63) u127 127),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u49 Z2496 49),(R Z7673 u40 40),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3195⟩,⟨⟨Z1077,(R (R Z5035 u63 63) u127 127),Z1077,Z1077⟩,⟨Z1851,(R Z6597 u64 64),Z1851,Z1851⟩,(R Z2652 u20 20),Z3506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3599,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1149,(R (R Z5422 u22 22) u87 87),Z1149,Z1149⟩,⟨Z1886,Z6783,Z1886,Z1886⟩,(R u49 Z2686 49)⟩,⟨⟨(R u1 Z213 1),Z3800,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u90 Z1356 90),Z5653,(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨(R Z2099 u72 72),(R Z7289 u64 64),(R Z2099 u72 72),(R Z2099 u72 72)⟩,Z2870⟩,⟨⟨(R u107 Z554 107),Z4480,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1499,(R (R Z5782 u63 63) u127 127),Z1499,Z1499⟩,⟨(R u45 Z2309 45),(R (R Z7397 u16 16) u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u107 Z3045 107)⟩,⟨⟨Z936,Z4710,Z936,Z936⟩,⟨Z1665,(R Z6166 u64 64),Z1665,Z1665⟩,⟨(R u49 Z2524 49),(R Z7767 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R Z3314 u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3639,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1165,(R (R (R Z5472 u22 22) u63 63) u127 127),Z1165,Z1165⟩,⟨(R Z1964 u40 40),Z6843,(R Z1964 u40 40),(R Z1964 u40 40)⟩,Z2746⟩,⟨⟨(R u8 Z306 8),Z3847,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨Z1388,Z5682,Z1388,Z1388⟩,⟨Z2202,(R Z7323 u16 16),Z2202,Z2202⟩,Z2886⟩,⟨⟨Z612,(R (R Z4550 u63 63) u127 127),Z612,Z612⟩,⟨Z1547,(R (R Z5816 u63 63) u127 127),Z1547,Z1547⟩,⟨(R u109 Z2356 109),(R Z7511 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3099⟩,⟨⟨(R u84 Z1021 84),(R (R (R Z4965 u22 22) u63 63) u127 127),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1743,(R Z6346 u64 64),Z1743,Z1743⟩,⟨(R u113 Z2556 113),(R Z7796 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3708,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1275 u26 26),(R (R (R Z5507 u22 22) u63 63) u127 127),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u70 Z1989 70),(R Z6872 u40 40),(R u70 Z1989 70),(R u70 Z1989 70)⟩,Z2782⟩,⟨⟨(R u1 Z420 1),Z3878,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1420,(R (R Z5707 u63 63) u127 127),Z1420,Z1420⟩,⟨(R u107 Z2233 107),(R (R Z7347 u16 16) u40 40),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2952⟩,⟨⟨(R u79 Z767 79),Z4592,(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u90 (R u78 Z1564 78) 90),(R (R Z5851 u63 63) u127 127),(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z7620 u40 40),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3167⟩,⟨⟨(R u84 Z1038 84),Z5006,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1807,(R Z6446 u64 64),Z1807,Z1807⟩,⟨(R u113 Z2612 113),(R (R Z7842 u40 40) u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3437⟩⟩,⟨⟨⟨Z139,Z3760,Z139,Z139⟩,⟨(R u90 Z1338 90),(R (R (R Z5550 u63 63) u87 87) u127 127),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R Z2044 u111 111),(R Z7136 u64 64),(R Z2044 u111 111),(R Z2044 u111 111)⟩,(R Z2836 u87 87)⟩,⟨⟨(R u78 Z498 78),(R Z4332 u22 22),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u90 (R u84 Z1454 84) 90),(R (R Z5751 u63 63) u127 127),(R u90 (R u84 Z1454 84) 90),(R u90 (R u84 Z1454 84) 90)⟩,⟨(R u43 Z2252 43),(R Z7374 u16 16),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u90 Z2985 90)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4648 u63 63) u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1630,(R (R Z5872 u63 63) u127 127),Z1630,Z1630⟩,⟨(R u113 Z2507 113),(R Z7681 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3208⟩,⟨⟨Z1093,Z5042,Z1093,Z1093⟩,⟨(R Z1862 u40 40),(R Z6662 u40 40),(R Z1862 u40 40),(R Z1862 u40 40)⟩,(R u84 Z2661 84),Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3613,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1153,(R (R Z5428 u22 22) u87 87),Z1153,Z1153⟩,⟨Z1890,(R Z6800 u40 40),Z1890,Z1890⟩,(R u49 Z2700 49)⟩,⟨⟨(R u65 Z232 65),Z3816,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1360,Z5661,Z1360,Z1360⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7301 u16 16) u40 40),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2874⟩,⟨⟨Z565,(R (R Z4510 u63 63) u127 127),Z565,Z565⟩,⟨Z1510,(R (R Z5788 u63 63) u127 127),Z1510,Z1510⟩,⟨(R u109 Z2316 109),(R Z7433 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3073 u64 64)⟩,⟨⟨(R Z959 u20 20),(R (R Z4718 u63 63) u127 127),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1671,(R Z6238 u16 16),Z1671,Z1671⟩,⟨(R u49 Z2528 49),Z7778,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3653,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1201,(R Z5491 u22 22),Z1201,Z1201⟩,⟨(R (R Z1969 u6 6) u40 40),(R Z6847 u64 64),(R (R Z1969 u6 6) u40 40),(R (R Z1969 u6 6) u40 40)⟩,(R Z2757 u22 22)⟩,⟨⟨(R u79 Z344 79),Z3858,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1397,(R (R Z5692 u63 63) u127 127),Z1397,Z1397⟩,⟨Z2206,(R (R Z7331 u16 16) u64 64),Z2206,Z2206⟩,Z2891⟩,⟨⟨Z616,Z4560,Z616,Z616⟩,⟨(R u90 (R u78 Z1551 78) 90),Z5829,(R u90 (R u78 Z1551 78) 90),(R u90 (R u78 Z1551 78) 90)⟩,⟨(R u109 Z2360 109),(R Z7554 u40 40),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3103⟩,⟨⟨(R u84 Z1025 84),(R Z4972 u87 87),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1756,(R Z6398 u64 64),Z1756,Z1756⟩,⟨Z2575,(R (R Z7807 u40 40) u64 64),Z2575,Z2575⟩,Z3392⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3715,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u90 Z1281 90),(R Z5526 u87 87),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R Z2018 u40 40),(R Z6883 u64 64),(R Z2018 u40 40),(R Z2018 u40 40)⟩,Z2787⟩,⟨⟨(R Z455 u77 77),Z4084,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R (R Z1435 u20 20) u26 26),Z5715,(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨(R u107 Z2240 107),(R Z7355 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z2963⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z4612,(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨Z1574,(R (R Z5856 u63 63) u127 127),Z1574,Z1574⟩,⟨Z2481,(R Z7646 u40 40),Z2481,Z2481⟩,(R Z3180 u64 64)⟩,⟨⟨Z1042,Z5018,Z1042,Z1042⟩,⟨(R u107 Z1827 107),(R Z6490 u64 64),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2617 113),(R Z7850 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3764,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u90 Z1343 90),(R Z5572 u87 87),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2076,(R Z7160 u40 40),Z2076,Z2076⟩,Z2840⟩,⟨⟨(R u78 Z503 78),(R (R (R Z4366 u22 22) u63 63) u127 127),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1466,(R (R Z5760 u63 63) u127 127),Z1466,Z1466⟩,⟨(R u107 Z2272 107),(R (R Z7382 u16 16) u64 64),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u90 Z2990 90)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4678,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1649 u16 16) u64 64),Z5982,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2511 113),(R Z7687 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3302⟩,⟨⟨Z1125,(R (R Z5046 u63 63) u127 127),Z1125,Z1125⟩,⟨Z1869,(R Z6686 u64 64),Z1869,Z1869⟩,Z2666,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3617,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1157,(R (R (R Z5453 u22 22) u63 63) u127 127),Z1157,Z1157⟩,⟨(R u45 Z1904 45),Z6822,(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R u113 Z2714 113)⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3825,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1368,Z5667,Z1368,Z1368⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7310 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2878⟩,⟨⟨(R Z586 u16 16),Z4524,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1517 u77 77),Z5803,(R Z1517 u77 77),(R Z1517 u77 77)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),(R Z7460 u64 64),(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u84 Z971 84),(R (R Z4728 u63 63) u127 127),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6270 u16 16) u40 40),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2532 49),(R Z7784 u40 40),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3672,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u8 Z1221 8),(R Z5496 u22 22),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u70 Z1979 70),(R Z6857 u40 40),(R u70 Z1979 70),(R u70 Z1979 70)⟩,Z2769⟩,⟨⟨(R (R u8 (R Z376 u6 6) 8) u40 40),Z3862,(R (R u8 (R Z376 u6 6) 8) u40 40),(R (R u8 (R Z376 u6 6) 8) u40 40)⟩,⟨Z1401,Z5696,Z1401,Z1401⟩,⟨(R u43 Z2223 43),(R Z7336 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u78 (R u70 Z711 70) 78),Z4577,(R u78 (R u70 Z711 70) 78),(R u78 (R u70 Z711 70) 78)⟩,⟨(R u90 Z1556 90),(R (R Z5834 u63 63) u127 127),(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z7577 u64 64),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u84 Z1030 84),(R (R (R Z4978 u63 63) u87 87) u127 127),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1773,Z6414,Z1773,Z1773⟩,⟨(R u49 Z2579 49),(R (R Z7822 u40 40) u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3733,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u90 Z1287 90),(R Z5536 u87 87),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2025,(R Z7063 u16 16),Z2025,Z2025⟩,(R Z2808 u63 63)⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4104,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 Z1443 90),Z5730,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u43 Z2244 43),(R Z7360 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R Z2972 u26 26)⟩,⟨⟨(R u79 Z809 79),Z4632,(R u79 Z809 79),(R u79 Z809 79)⟩,⟨Z1599,(R (R Z5861 u63 63) u127 127),Z1599,Z1599⟩,⟨(R Z2485 u111 111),Z7656,(R Z2485 u111 111),(R Z2485 u111 111)⟩,Z3185⟩,⟨⟨(R Z1065 u22 22),(R (R Z5028 u63 63) u127 127),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1837,(R Z6567 u64 64),Z1837,Z1837⟩,Z2639,Z3498⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3771,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u90 Z1347 90),(R Z5578 u87 87),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2081,(R Z7232 u40 40),Z2081,Z2081⟩,Z2853⟩,⟨⟨(R u43 Z516 43),(R Z4402 u87 87),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1472,Z5769,Z1472,Z1472⟩,⟨(R u107 Z2276 107),(R (R Z7386 u16 16) u40 40),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z2999⟩,⟨⟨(R (R (R Z905 u20 20) u22 22) u26 26),Z4688,(R (R (R Z905 u20 20) u22 22) u26 26),(R (R (R Z905 u20 20) u22 22) u26 26)⟩,⟨Z1653,Z5998,Z1653,Z1653⟩,⟨(R u113 Z2515 113),(R Z7731 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3306⟩,⟨⟨(R u70 Z1131 70),Z5051,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1876,Z6754,Z1876,Z1876⟩,(R u84 Z2670 84),Z3559⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3582,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u70 Z1138 70),(R (R Z5056 u63 63) u127 127),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z1882,(R Z6772 u16 16),Z1882,Z1882⟩,Z2675⟩,⟨⟨Z194,Z3795,Z194,Z194⟩,⟨(R u90 Z1353 90),(R Z5584 u87 87),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2092,(R Z7280 u40 40),Z2092,Z2092⟩,Z2867⟩,⟨⟨(R u107 Z547 107),(R (R (R Z4420 u63 63) u87 87) u127 127),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1493,Z5777,Z1493,Z1493⟩,⟨(R u45 Z2300 45),(R Z7392 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u107 Z3033 107)⟩,⟨⟨(R u90 (R u84 Z923 84) 90),Z4704,(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨Z1660,Z6118,Z1660,Z1660⟩,⟨(R u113 Z2521 113),(R (R Z7758 u40 40) u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R Z3311 u127 127)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3633,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1162,(R Z5461 u22 22),Z1162,Z1162⟩,⟨Z1943,Z6840,Z1943,Z1943⟩,(R u113 Z2726 113)⟩,⟨⟨Z300,Z3832,Z300,Z300⟩,⟨Z1384,Z5676,Z1384,Z1384⟩,⟨Z2178,(R Z7320 u16 16),Z2178,Z2178⟩,Z2883⟩,⟨⟨(R Z591 u16 16),Z4544,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),Z5812,(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2334 45),(R Z7485 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3095⟩,⟨⟨(R u84 Z1018 84),(R Z4961 u22 22),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6298,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2553 113),Z7792,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3337⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3683,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u84 Z1245 84),(R (R (R Z5502 u22 22) u63 63) u127 127),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u70 Z1985 70),(R Z6869 u40 40),(R u70 Z1985 70),(R u70 Z1985 70)⟩,Z2778⟩,⟨⟨(R u1 Z408 1),Z3874,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1411,Z5703,Z1411,Z1411⟩,⟨(R u107 Z2229 107),(R (R Z7342 u16 16) u64 64),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2942⟩,⟨⟨(R u79 Z755 79),(R (R Z4586 u63 63) u127 127),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u78 Z1561 78),(R (R Z5842 u63 63) u127 127),(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z7611 u64 64),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u84 Z1035 84),Z4999,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1782,Z6434,Z1782,Z1782⟩,⟨(R u113 Z2603 113),(R Z7837 u40 40),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3756,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u90 Z1335 90),(R Z5546 u87 87),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2038,Z7069,Z2038,Z2038⟩,Z2819⟩,⟨⟨(R u78 Z492 78),(R (R Z4118 u63 63) u127 127),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u90 Z1451 90),(R (R Z5746 u63 63) u127 127),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u43 Z2249 43),(R Z7366 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u90 Z2982 90)⟩,⟨⟨(R u78 Z819 78),(R (R Z4645 u63 63) u127 127),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1625,(R (R Z5868 u63 63) u127 127),Z1625,Z1625⟩,⟨(R u49 Z2499 49),(R Z7674 u40 40),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3198⟩,⟨⟨(R Z1089 u87 87),Z5039,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1853,(R Z6598 u64 64),Z1853,Z1853⟩,(R Z2653 u20 20),Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3601,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1150,(R (R Z5423 u22 22) u87 87),Z1150,Z1150⟩,⟨Z1887,(R Z6787 u40 40),Z1887,Z1887⟩,(R u49 Z2687 49)⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3810,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u90 Z1357 90),Z5655,(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨(R Z2100 u72 72),(R Z7291 u64 64),(R Z2100 u72 72),(R Z2100 u72 72)⟩,Z2871⟩,⟨⟨(R u107 (R u79 Z556 79) 107),Z4490,(R u107 (R u79 Z556 79) 107),(R u107 (R u79 Z556 79) 107)⟩,⟨Z1503,Z5783,Z1503,Z1503⟩,⟨(R u45 Z2312 45),Z7398,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3047 u127 127)⟩,⟨⟨Z954,Z4712,Z954,Z954⟩,⟨Z1666,Z6182,Z1666,Z1666⟩,⟨(R u49 Z2525 49),(R Z7768 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R Z3315 u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3641,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1166,(R (R (R Z5480 u22 22) u63 63) u127 127),Z1166,Z1166⟩,⟨(R (R Z1965 u6 6) u40 40),Z6844,(R (R Z1965 u6 6) u40 40),(R (R Z1965 u6 6) u40 40)⟩,Z2748⟩,⟨⟨(R u8 Z310 8),Z3848,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1390,Z5685,Z1390,Z1390⟩,⟨Z2203,(R Z7324 u16 16),Z2203,Z2203⟩,Z2888⟩,⟨⟨Z613,(R (R Z4552 u63 63) u127 127),Z613,Z613⟩,⟨(R u78 Z1548 78),(R (R Z5822 u63 63) u127 127),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u109 Z2357 109),(R Z7521 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3100⟩,⟨⟨(R u84 Z1022 84),(R Z4967 u87 87),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1748,Z6350,Z1748,Z1748⟩,⟨(R u113 Z2557 113),(R Z7803 u40 40),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3710,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1276 u26 26),(R (R (R Z5508 u22 22) u63 63) u127 127),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z1990,(R (R Z6873 u40 40) u64 64),Z1990,Z1990⟩,Z2783⟩,⟨⟨(R u65 Z434 65),Z3879,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1423,Z5709,Z1423,Z1423⟩,⟨(R u107 Z2234 107),(R (R Z7352 u16 16) u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z2957⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u111 111),Z4600,(R (R u79 (R Z772 u77 77) 79) u111 111),(R (R u79 (R Z772 u77 77) 79) u111 111)⟩,⟨(R u78 Z1565 78),(R (R Z5852 u63 63) u127 127),(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R Z7622 u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3176⟩,⟨⟨(R u84 Z1039 84),Z5009,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u107 Z1815 107),Z6466,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2613 113),(R Z7845 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3439⟩⟩,⟨⟨⟨Z141,Z3761,Z141,Z141⟩,⟨(R u90 Z1340 90),(R (R (R Z5558 u63 63) u87 87) u127 127),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R Z2046 u111 111),Z7141,(R Z2046 u111 111),(R Z2046 u111 111)⟩,(R (R Z2837 u87 87) u127 127)⟩,⟨⟨(R u90 Z499 90),(R Z4352 u22 22),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1455 90),(R (R Z5752 u63 63) u127 127),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u107 Z2269 107),(R (R Z7376 u16 16) u64 64),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u90 Z2987 90)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4666,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1636,Z5903,Z1636,Z1636⟩,⟨(R u113 Z2508 113),Z7683,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3209⟩,⟨⟨(R Z1094 u87 87),Z5043,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R Z1863 u40 40),(R (R Z6669 u40 40) u64 64),(R Z1863 u40 40),(R Z1863 u40 40)⟩,Z2662,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3614,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1154,(R (R (R (R Z5430 u22 22) u63 63) u87 87) u127 127),Z1154,Z1154⟩,⟨(R u45 Z1892 45),Z6808,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u113 Z2708 113)⟩,⟨⟨(R u65 Z233 65),Z3817,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1361,(R (R Z5662 u63 63) u127 127),Z1361,Z1361⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7303 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2875⟩,⟨⟨Z568,(R (R Z4512 u63 63) u127 127),Z568,Z568⟩,⟨(R Z1513 u77 77),(R (R Z5795 u63 63) u127 127),(R Z1513 u77 77),(R Z1513 u77 77)⟩,⟨(R u109 Z2322 109),(R Z7443 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3074 u64 64)⟩,⟨⟨(R Z960 u20 20),(R (R Z4720 u63 63) u127 127),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1672,(R Z6242 u16 16),Z1672,Z1672⟩,⟨(R u49 Z2529 49),(R Z7781 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3654,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u8 Z1209 8),(R (R (R Z5493 u22 22) u63 63) u127 127),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1970,(R Z6850 u40 40),Z1970,Z1970⟩,(R Z2759 u22 22)⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3859,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1398,Z5693,Z1398,Z1398⟩,⟨(R u43 Z2213 43),(R Z7332 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2892⟩,⟨⟨Z617,Z4568,Z617,Z617⟩,⟨(R u90 Z1552 90),Z5830,(R u90 Z1552 90),(R u90 Z1552 90)⟩,⟨(R u109 Z2361 109),(R (R Z7556 u40 40) u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3104⟩,⟨⟨(R u84 Z1026 84),(R Z4973 u87 87),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1768,Z6402,Z1768,Z1768⟩,⟨(R u49 Z2576 49),(R Z7811 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3393⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3716,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u90 Z1283 90),(R Z5527 u87 87),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R Z2020 u40 40),(R Z7054 u16 16),(R Z2020 u40 40),(R Z2020 u40 40)⟩,Z2791⟩,⟨⟨Z459,Z4098,Z459,Z459⟩,⟨(R (R Z1439 u20 20) u26 26),(R (R Z5716 u63 63) u127 127),(R (R Z1439 u20 20) u26 26),(R (R Z1439 u20 20) u26 26)⟩,⟨(R (R u107 Z2241 107) u111 111),(R (R Z7356 u16 16) u40 40),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(R Z2968 u26 26)⟩,⟨⟨(R u79 (R u78 Z804 78) 79),Z4616,(R u79 (R u78 Z804 78) 79),(R u79 (R u78 Z804 78) 79)⟩,⟨Z1577,Z5857,Z1577,Z1577⟩,⟨(R Z2482 u111 111),Z7649,(R Z2482 u111 111),(R Z2482 u111 111)⟩,(R Z3181 u64 64)⟩,⟨⟨Z1057,Z5019,Z1057,Z1057⟩,⟨(R u107 Z1828 107),(R Z6546 u40 40),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2626,(R Z7851 u64 64),Z2626,Z2626⟩,Z3493⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3765,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u90 Z1344 90),(R Z5574 u87 87),(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨Z2077,(R (R Z7162 u40 40) u64 64),Z2077,Z2077⟩,Z2841⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (R (R Z4367 u22 22) u63 63) u127 127),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1467,Z5765,Z1467,Z1467⟩,⟨(R u107 Z2273 107),(R (R Z7383 u16 16) u40 40),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u90 Z2991 90)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4680,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5989,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2512 113),(R Z7704 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3303⟩,⟨⟨Z1126,Z5048,Z1126,Z1126⟩,⟨Z1870,(R Z6698 u64 64),Z1870,Z1870⟩,(R u84 Z2667 84),Z3553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3618,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1158,(R Z5454 u22 22),Z1158,Z1158⟩,⟨(R u109 Z1918 109),(R Z6823 u40 40),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u113 Z2718 113)⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3826,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1369,Z5669,Z1369,Z1369⟩,⟨Z2155,(R (R Z7314 u16 16) u40 40),Z2155,Z2155⟩,Z2879⟩,⟨⟨(R Z587 u16 16),Z4532,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1519,Z5804,Z1519,Z1519⟩,⟨Z2329,(R Z7473 u64 64),Z2329,Z2329⟩,Z3079⟩,⟨⟨(R u84 Z972 84),(R (R Z4730 u63 63) u127 127),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z6278 u16 16),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2549 113),(R (R Z7786 u40 40) u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3327⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3674,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R (R Z1223 u20 20) u22 22),(R Z5497 u22 22),(R (R Z1223 u20 20) u22 22),(R (R Z1223 u20 20) u22 22)⟩,⟨Z1980,(R Z6863 u40 40),Z1980,Z1980⟩,Z2773⟩,⟨⟨(R (R (R u8 (R Z377 u6 6) 8) u16 16) u40 40),Z3863,(R (R (R u8 (R Z377 u6 6) 8) u16 16) u40 40),(R (R (R u8 (R Z377 u6 6) 8) u16 16) u40 40)⟩,⟨Z1404,(R (R Z5697 u63 63) u127 127),Z1404,Z1404⟩,⟨(R u43 Z2224 43),(R (R Z7337 u16 16) u40 40),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u78 (R u70 Z712 70) 78),Z4579,(R u78 (R u70 Z712 70) 78),(R u78 (R u70 Z712 70) 78)⟩,⟨(R u90 (R u78 Z1557 78) 90),Z5835,(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z7587 u64 64),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u84 Z1031 84),Z4993,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1778,Z6418,Z1778,Z1778⟩,⟨(R u49 Z2588 49),(R Z7832 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3735,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1292,(R Z5539 u87 87),Z1292,Z1292⟩,⟨Z2026,(R Z7064 u16 16),Z2026,Z2026⟩,(R Z2809 u63 63)⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z4112,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1445,(R (R Z5731 u63 63) u127 127),Z1445,Z1445⟩,⟨(R u43 Z2245 43),(R (R Z7361 u16 16) u64 64),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z2973⟩,⟨⟨(R u79 Z810 79),Z4638,(R u79 Z810 79),(R u79 Z810 79)⟩,⟨(R u79 Z1601 79),(R (R Z5862 u63 63) u127 127),(R u79 Z1601 79),(R u79 Z1601 79)⟩,⟨(R u49 Z2490 49),(R Z7659 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3186⟩,⟨⟨(R Z1067 u22 22),Z5031,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1840,Z6574,Z1840,Z1840⟩,Z2645,Z3500⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3773,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u90 Z1348 90),(R Z5579 u87 87),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2083,(R Z7237 u64 64),Z2083,Z2083⟩,(R (R Z2861 u40 40) u64 64)⟩,⟨⟨(R u43 Z521 43),(R Z4404 u87 87),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1473,Z5772,Z1473,Z1473⟩,⟨(R u107 Z2277 107),(R (R (R Z7387 u16 16) u40 40) u64 64),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u43 Z3009 43)⟩,⟨⟨(R (R Z906 u20 20) u22 22),(R (R Z4690 u63 63) u127 127),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z1655,(R Z6005 u40 40),Z1655,Z1655⟩,⟨(R u113 Z2516 113),Z7737,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3307⟩,⟨⟨(R u70 Z1133 70),Z5052,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1878,(R Z6758 u40 40),Z1878,Z1878⟩,Z2671,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3585,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u70 Z1140 70),(R (R Z5419 u22 22) u87 87),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1884,(R (R Z6773 u16 16) u40 40),Z1884,Z1884⟩,Z2681⟩,⟨⟨(R u1 Z206 1),Z3797,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u90 Z1354 90),(R (R (R Z5585 u63 63) u87 87) u127 127),(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨(R Z2097 u72 72),(R (R Z7282 u40 40) u64 64),(R Z2097 u72 72),(R Z2097 u72 72)⟩,Z2868⟩,⟨⟨(R u107 Z548 107),Z4472,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1494,(R (R Z5778 u63 63) u127 127),Z1494,Z1494⟩,⟨(R u45 Z2303 45),(R (R Z7394 u16 16) u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u107 Z3035 107)⟩,⟨⟨(R u90 (R u84 Z924 84) 90),(R (R Z4706 u63 63) u127 127),(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z1661,Z6122,Z1661,Z1661⟩,⟨Z2522,(R Z7762 u64 64),Z2522,Z2522⟩,(R Z3312 u127 127)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3635,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1163,(R (R (R Z5463 u22 22) u63 63) u127 127),Z1163,Z1163⟩,⟨Z1949,Z6841,Z1949,Z1949⟩,Z2734⟩,⟨⟨(R u8 Z303 8),Z3842,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1385,Z5678,Z1385,Z1385⟩,⟨Z2195,(R Z7321 u16 16),Z2195,Z2195⟩,Z2884⟩,⟨⟨Z608,Z4546,Z608,Z608⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R Z5813 u63 63) u127 127),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2335 45),(R Z7487 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3096⟩,⟨⟨(R u84 Z1019 84),(R Z4962 u22 22),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1731,Z6302,Z1731,Z1731⟩,⟨(R u113 Z2554 113),(R Z7793 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3339⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3686,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R (R Z1251 u72 72) u87 87),(R Z5503 u22 22),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨(R u70 Z1987 70),(R Z6870 u40 40),(R u70 Z1987 70),(R u70 Z1987 70)⟩,Z2780⟩,⟨⟨(R u1 Z411 1),Z3875,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1413,(R (R Z5704 u63 63) u127 127),Z1413,Z1413⟩,⟨(R u107 Z2230 107),(R Z7344 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2946⟩,⟨⟨(R u79 Z756 79),(R (R Z4587 u63 63) u127 127),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R u90 (R u78 Z1562 78) 90),Z5845,(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z7618 u40 40),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,(R Z3153 u127 127)⟩,⟨⟨(R u84 Z1036 84),Z5000,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1784,Z6438,Z1784,Z1784⟩,⟨(R u113 Z2604 113),(R (R Z7839 u40 40) u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3758,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u90 Z1336 90),(R Z5548 u87 87),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2041,(R Z7117 u64 64),Z2041,Z2041⟩,(R Z2834 u127 127)⟩,⟨⟨(R u78 Z496 78),(R (R Z4119 u63 63) u127 127),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u90 Z1452 90),(R (R Z5749 u63 63) u127 127),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u43 Z2250 43),(R (R Z7369 u16 16) u64 64),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z2983⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4646 u63 63) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1626,(R (R Z5870 u63 63) u127 127),Z1626,Z1626⟩,⟨(R u49 Z2505 49),(R Z7675 u40 40),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3206⟩,⟨⟨(R Z1090 u87 87),Z5040,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R Z1858 u40 40),(R Z6599 u64 64),(R Z1858 u40 40),(R Z1858 u40 40)⟩,(R Z2654 u20 20),Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3602,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1151,(R (R Z5425 u22 22) u87 87),Z1151,Z1151⟩,⟨Z1888,(R Z6792 u64 64),Z1888,Z1888⟩,(R u49 Z2688 49)⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3811,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u90 Z1358 90),Z5657,(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R Z2101 u72 72),(R Z7295 u16 16),(R Z2101 u72 72),(R Z2101 u72 72)⟩,Z2872⟩,⟨⟨(R u107 (R u79 Z557 79) 107),Z4502,(R u107 (R u79 Z557 79) 107),(R u107 (R u79 Z557 79) 107)⟩,⟨Z1505,(R (R Z5785 u63 63) u127 127),Z1505,Z1505⟩,⟨(R u109 Z2314 109),(R Z7422 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3052⟩,⟨⟨(R Z957 u20 20),Z4714,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1668,(R Z6230 u64 64),Z1668,Z1668⟩,⟨(R u49 Z2526 49),Z7772,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3316⟩⟩,⟨⟨⟨Z35,Z3649,Z35,Z35⟩,⟨Z1167,(R Z5483 u22 22),Z1167,Z1167⟩,⟨(R (R Z1966 u6 6) u40 40),Z6845,(R (R Z1966 u6 6) u40 40),(R (R Z1966 u6 6) u40 40)⟩,Z2755⟩,⟨⟨(R Z326 u15 15),Z3849,(R Z326 u15 15),(R Z326 u15 15)⟩,⟨Z1392,(R (R Z5686 u63 63) u127 127),Z1392,Z1392⟩,⟨Z2204,(R (R Z7326 u16 16) u40 40),Z2204,Z2204⟩,Z2889⟩,⟨⟨Z614,Z4556,Z614,Z614⟩,⟨Z1549,(R (R Z5827 u63 63) u127 127),Z1549,Z1549⟩,⟨(R u109 Z2358 109),Z7535,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3101⟩,⟨⟨(R u84 Z1023 84),(R Z4968 u87 87),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1754,Z6354,Z1754,Z1754⟩,⟨(R u113 Z2558 113),(R Z7804 u40 40),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3382⟩⟩,⟨⟨⟨Z88,Z3712,Z88,Z88⟩,⟨(R Z1278 u26 26),(R Z5524 u87 87),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z1996,(R Z6877 u64 64),Z1996,Z1996⟩,Z2784⟩,⟨⟨(R u65 Z440 65),Z3881,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1432,Z5711,Z1432,Z1432⟩,⟨(R u107 Z2238 107),(R Z7353 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z2958⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u111 111),Z4604,(R (R u79 (R Z773 u77 77) 79) u111 111),(R (R u79 (R Z773 u77 77) 79) u111 111)⟩,⟨Z1572,Z5854,Z1572,Z1572⟩,⟨Z2478,(R Z7637 u40 40),Z2478,Z2478⟩,Z3178⟩,⟨⟨(R u84 Z1040 84),(R (R Z5011 u63 63) u127 127),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u107 Z1818 107),(R Z6470 u40 40),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2614 113),(R Z7847 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3762,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R u90 Z1341 90),(R Z5563 u87 87),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R Z2047 u111 111),(R Z7144 u64 64),(R Z2047 u111 111),(R Z2047 u111 111)⟩,(R (R Z2838 u87 87) u127 127)⟩,⟨⟨(R u90 Z501 90),(R Z4355 u22 22),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u84 Z1457 84),Z5757,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u107 Z2270 107),(R (R Z7377 u16 16) u40 40),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u90 Z2988 90)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4672 u63 63) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1647 u64 64),(R Z5966 u16 16),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u113 Z2509 113),(R Z7684 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3210⟩,⟨⟨Z1122,Z5044,Z1122,Z1122⟩,⟨Z1864,(R (R Z6670 u40 40) u64 64),Z1864,Z1864⟩,(R u84 Z2663 84),Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3615,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1155,(R Z5444 u22 22),Z1155,Z1155⟩,⟨(R u45 Z1898 45),(R Z6812 u40 40),(R u45 Z1898 45),(R u45 Z1898 45)⟩,(R u113 Z2712 113)⟩,⟨⟨(R u65 Z239 65),Z3818,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1362,Z5664,Z1362,Z1362⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7306 u16 16) u64 64),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2876⟩,⟨⟨Z573,Z4514,Z573,Z573⟩,⟨(R Z1515 u77 77),(R (R Z5801 u63 63) u127 127),(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨(R u109 Z2323 109),(R Z7452 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3075 u64 64)⟩,⟨⟨Z962,Z4724,Z962,Z962⟩,⟨Z1675,(R Z6246 u16 16),Z1675,Z1675⟩,⟨(R u49 Z2530 49),(R Z7782 u40 40),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3656,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1210,(R Z5494 u22 22),Z1210,Z1210⟩,⟨(R u70 Z1973 70),Z6852,(R u70 Z1973 70),(R u70 Z1973 70)⟩,(R Z2760 u22 22)⟩,⟨⟨(R u8 Z359 8),Z3860,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1399,Z5694,Z1399,Z1399⟩,⟨(R u43 Z2214 43),(R Z7333 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2893⟩,⟨⟨(R u78 (R u70 Z708 70) 78),Z4572,(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨Z1554,(R (R Z5831 u63 63) u127 127),Z1554,Z1554⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z7563 u64 64),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3105⟩,⟨⟨(R u84 Z1027 84),(R Z4974 u87 87),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1771,Z6406,Z1771,Z1771⟩,⟨(R u49 Z2577 49),(R Z7814 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3394⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3718,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u90 Z1284 90),(R (R (R Z5531 u63 63) u87 87) u127 127),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R Z2021 u40 40),(R Z7056 u16 16),(R Z2021 u40 40),(R Z2021 u40 40)⟩,Z2794⟩,⟨⟨Z463,Z4100,Z463,Z463⟩,⟨(R u90 (R u84 Z1441 84) 90),(R (R Z5724 u63 63) u127 127),(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨Z2242,(R Z7357 u16 16),Z2242,Z2242⟩,(R Z2970 u26 26)⟩,⟨⟨(R u79 (R u78 Z806 78) 79),(R (R Z4618 u63 63) u127 127),(R u79 (R u78 Z806 78) 79),(R u79 (R u78 Z806 78) 79)⟩,⟨Z1583,(R (R Z5859 u63 63) u127 127),Z1583,Z1583⟩,⟨(R Z2483 u111 111),(R Z7651 u64 64),(R Z2483 u111 111),(R Z2483 u111 111)⟩,(R Z3182 u64 64)⟩,⟨⟨(R Z1063 u22 22),(R (R Z5020 u63 63) u127 127),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨(R u107 Z1830 107),(R Z6565 u64 64),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2628,(R Z7852 u64 64),Z2628,Z2628⟩,Z3495⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3767,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u90 Z1345 90),(R Z5575 u87 87),(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨Z2078,(R Z7169 u64 64),Z2078,Z2078⟩,Z2844⟩,⟨⟨(R u90 Z505 90),(R (R (R Z4368 u22 22) u63 63) u127 127),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1468,Z5766,Z1468,Z1468⟩,⟨(R u107 Z2274 107),(R (R Z7384 u16 16) u40 40),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u90 Z2992 90)⟩,⟨⟨Z883,Z4682,Z883,Z883⟩,⟨(R (R Z1651 u16 16) u64 64),Z5990,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2513 113),(R Z7711 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3304⟩,⟨⟨(R u70 Z1127 70),Z5049,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1874,Z6738,Z1874,Z1874⟩,Z2668,Z3555⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3619,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1159,(R Z5455 u22 22),Z1159,Z1159⟩,⟨(R u109 Z1930 109),Z6829,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u113 Z2719 113)⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3829,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1374,Z5670,Z1374,Z1374⟩,⟨Z2175,(R Z7316 u16 16),Z2175,Z2175⟩,Z2880⟩,⟨⟨(R Z588 u16 16),Z4536,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1523,(R (R Z5806 u63 63) u127 127),Z1523,Z1523⟩,⟨(R u45 Z2330 45),(R Z7476 u40 40),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3083⟩,⟨⟨(R Z988 u87 87),(R (R Z4732 u63 63) u127 127),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z6282 u16 16),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2550 113),Z7787,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3675,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1238 84),(R (R (R Z5498 u22 22) u63 63) u127 127),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1981,Z6864,Z1981,Z1981⟩,Z2774⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),Z3866,(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨Z1408,Z5699,Z1408,Z1408⟩,⟨(R u43 Z2225 43),(R Z7338 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u78 (R u70 Z714 70) 78),Z4580,(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨(R u90 Z1558 90),(R (R Z5836 u63 63) u127 127),(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7596 u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u84 Z1032 84),Z4994,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1779,Z6422,Z1779,Z1779⟩,⟨(R u49 Z2590 49),(R Z7833 u40 40),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3737,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1293,(R (R (R Z5541 u63 63) u87 87) u127 127),Z1293,Z1293⟩,⟨Z2028,(R Z7065 u16 16),Z2028,Z2028⟩,Z2810⟩,⟨⟨(R u78 Z486 78),Z4114,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u84 Z1448 84),Z5740,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u43 Z2246 43),(R Z7362 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u90 Z2976 90)⟩,⟨⟨(R u79 Z813 79),Z4640,(R u79 Z813 79),(R u79 Z813 79)⟩,⟨(R u79 Z1604 79),(R (R Z5865 u63 63) u127 127),(R u79 Z1604 79),(R u79 Z1604 79)⟩,⟨(R u49 Z2491 49),(R Z7661 u40 40),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3188⟩,⟨⟨Z1068,Z5033,Z1068,Z1068⟩,⟨Z1841,Z6586,Z1841,Z1841⟩,(R Z2650 u20 20),Z3501⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3774,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u90 Z1349 90),(R (R (R Z5580 u63 63) u87 87) u127 127),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2086,Z7261,Z2086,Z2086⟩,(R (R Z2864 u40 40) u64 64)⟩,⟨⟨(R u43 Z522 43),(R Z4410 u87 87),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1474,(R (R Z5773 u63 63) u127 127),Z1474,Z1474⟩,⟨(R u107 Z2278 107),(R Z7388 u16 16),(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R u43 Z3015 43)⟩,⟨⟨(R (R Z907 u20 20) u26 26),(R (R Z4692 u63 63) u127 127),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨Z1656,(R Z6006 u40 40),Z1656,Z1656⟩,⟨(R u113 Z2517 113),(R Z7740 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3308⟩,⟨⟨Z1134,(R (R Z5053 u63 63) u127 127),Z1134,Z1134⟩,⟨Z1879,(R Z6767 u16 16),Z1879,Z1879⟩,(R u84 Z2672 84),Z3572⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29534 ok29534)
