import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s36860 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506553) (lf 855785096081817648) (lf 57349)) (node (lf 128105521160359) (lf 927820696129224720) (lf 128105521160359) (lf 128105521160359)) (node (lf 7047028745) (lf 9371954895824997842998) (lf 7047028745) (lf 7047028745)) (node (lf 110016382146554406048989228) (lf 129753110380556) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 110512261111943) (lf 13087211544) (lf 1098982770468175932) (lf 110512261111943)) (node (lf 11476983951) (lf 109959216431128) (lf 11476983951) (lf 11476983951)) (node (lf 12396716473472877395984) (lf 1144026463994839116) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 1153054011731837160) (lf 855771899660582926) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 97317584773257) (lf 918839888039215168) (lf 97317584773257) (lf 97317584773257)) (node (lf 7852236837) (lf 900806794946347038) (lf 7852236837) (lf 7852236837)) (node (lf 104576584825608356753915930) (lf 950367284923760682) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9445881518900173848766) (lf 96767761154096) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 8191210140627843072142) (lf 6198817656675055681552) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114325175) (lf 7822239236948668891180) (lf 17114325175) (lf 17114325175)) (node (lf 15638241445) (lf 1153011673687425032) (lf 15638241445) (lf 15638241445)) (node (lf 3375413) (lf 1062939679261163556) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1335443) (lf 711647910458277904) (lf 1153029268558086192) (lf 1335443)) (node (lf 8560118009301034107016) (lf 900806791724777496) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 7181279307) (lf 9371864829330008408128) (lf 7181279307) (lf 7181279307)) (node (lf 15906676909) (lf 801734195516096524) (lf 15906676909) (lf 15906676909))) (node (node (lf 13624270987) (lf 927848736225869854) (lf 1153049060707205182) (lf 13624270987)) (node (lf 26941055115281) (lf 1144030862041055256) (lf 26941055115281) (lf 26941055115281)) (node (lf 119311307415701) (lf 9372026976508780085344) (lf 119311307415701) (lf 119311307415701)) (node (lf 16443662549) (lf 101165808386068) (lf 16443662549) (lf 16443662549))) (node (node (lf 46730922074117) (lf 918844288233209928) (lf 46730922074117) (lf 46730922074117)) (node (lf 135802505339063) (lf 8855446048566051340318) (lf 135802505339063) (lf 135802505339063)) (node (lf 1040479) (lf 127558315606120) (lf 1040479) (lf 1040479)) (node (lf 3293443) (lf 104464342564924) (lf 3293443) (lf 3293443))) (node (node (lf 1351843) (lf 7527028265980833103888) (lf 1351843) (lf 1351843)) (node (lf 106115288670369) (lf 8265042159511796252716) (lf 106115288670369) (lf 106115288670369)) (node (lf 15638257863) (lf 8560081958509419560968) (lf 15638257863) (lf 15638257863)) (node (lf 3178821) (lf 792724797909237798) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074183301) (lf 954870333050617872) (lf 1098976173398392882) (lf 11074183301)) (node (lf 59926403964941) (lf 92367030124568) (lf 59926403964941) (lf 59926403964941)) (node (lf 15839371466) (lf 7822338331533634011208) (lf 15839371466) (lf 15839371466)) (node (lf 140203907735759) (lf 1062946276330831884) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 9961593097067841052682) (lf 1144006675268616232) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 16174686381) (lf 756691606870229022) (lf 16174686381) (lf 16174686381)) (node (lf 1777863) (lf 122607358050316) (lf 1777863) (lf 1777863)) (node (lf 1693419988264484952) (lf 801722101559345172) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1261021641035644936) (lf 113262784872526) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 105565532897448) (lf 7379517376979811090472) (lf 105565532897448) (lf 105565532897448)) (node (lf 843843) (lf 765686706262343688) (lf 843843) (lf 843843)) (node (lf 3293455) (lf 8560036937906308562980) (lf 3293455) (lf 3293455))) (node (node (lf 10847144912192706764834) (lf 7084369458605781860368) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 97926090784102505085681668) (lf 9371900847131911159852) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108807456308923179341512744) (lf 855758700152324104) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3391835) (lf 792726996932493354) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13356032135) (lf 107214597963800) (lf 1044939579503476798) (lf 13356032135)) (node (lf 1062946280693907620) (lf 1080963973643681816) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 7583948873) (lf 9372026963314640552008) (lf 7583948873) (lf 7583948873)) (node (lf 7584210993) (lf 127550328635404) (lf 7584210993) (lf 7584210993))) (node (node (lf 13892837519) (lf 918841538581725238) (lf 13892837519) (lf 13892837519)) (node (lf 132504104607889) (lf 8264961087021922041886) (lf 132504104607889) (lf 132504104607889)) (node (lf 8120901717) (lf 122606552842276) (lf 8120901717) (lf 8120901717)) (node (lf 16779215084) (lf 792723705108496420) (lf 16779215084) (lf 16779215084))) (node (node (lf 10738679956) (lf 1144046259834699888) (lf 10738679956) (lf 10738679956)) (node (lf 4362592287) (lf 9371846801737359360040) (lf 4362592287) (lf 4362592287)) (node (lf 1597603) (lf 747685508200841224) (lf 1597603) (lf 1597603)) (node (lf 3309861) (lf 8707655926492527198244) (lf 3309861) (lf 3309861))) (node (node (lf 22542605918217) (lf 7527172381168909221904) (lf 22542605918217) (lf 22542605918217)) (node (lf 1630279) (lf 900819989085880374) (lf 1630279) (lf 1630279)) (node (lf 7449976939) (lf 765690004797243404) (lf 7449976939) (lf 7449976939)) (node (lf 3342697) (lf 882798990016872490) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1106053) (lf 3416479) (lf 1098979475960266800) (lf 1106053)) (node (lf 128104984289445) (lf 954842293893496848) (lf 128104984289445) (lf 128104984289445)) (node (lf 128106595147913) (lf 7527172407557188288576) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175177963) (lf 801730896981164044) (lf 16175177963) (lf 16175177963))) (node (node (lf 110512261177481) (lf 878294296917508126) (lf 1071964470836232252) (lf 110512261177481)) (node (lf 16040419471) (lf 1008918473160097816) (lf 16040419471) (lf 16040419471)) (node (lf 680003) (lf 1008919574282502222) (lf 680003) (lf 680003)) (node (lf 1153054011731804336) (lf 765690006005432334) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 96767761850510) (lf 954868685058244672) (lf 96767761850510) (lf 96767761850510)) (node (lf 1387172460260261908) (lf 8265060166213724373022) (lf 1387172460260261908) (lf 1387172460260261908)) (node (lf 1728715) (lf 1098994318964588586) (lf 1728715) (lf 1728715)) (node (lf 17249067201) (lf 101167016443954) (lf 17249067201) (lf 17249067201))) (node (node (lf 15100813471) (lf 7379409277394614468624) (lf 15100813471) (lf 15100813471)) (node (lf 1581121) (lf 9371765739143089799212) (lf 1581121) (lf 1581121)) (node (lf 16443547845) (lf 747672308961034248) (lf 16443547845) (lf 16443547845)) (node (lf 3408183) (lf 8707718976887310499876) (lf 3408183) (lf 3408183)))) (node (node (node (lf 872488965) (lf 819744752043212816) (lf 8781713125362212110384) (lf 872488965)) (node (lf 15772000427) (lf 1008893184392282136) (lf 15772000427) (lf 15772000427)) (node (lf 13758980235) (lf 927847084408291392) (lf 13758980235) (lf 13758980235)) (node (lf 1957999) (lf 882798990016725004) (lf 1957999) (lf 1957999))) (node (node (lf 42334217707533) (lf 1008913529518686238) (lf 1153051260133146692) (lf 42334217707533)) (node (lf 62125695672337) (lf 131949449314328) (lf 62125695672337) (lf 62125695672337)) (node (lf 972894631594852500) (lf 1004392885984198664) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8523817079) (lf 6567779561946705330196) (lf 8523817079) (lf 8523817079))) (node (node (lf 116558232961156) (lf 109964249989192) (lf 116558232961156) (lf 116558232961156)) (node (lf 135802505322675) (lf 9372026940224896368670) (lf 135802505322675) (lf 135802505322675)) (node (lf 2089183) (lf 129756532932668) (lf 2089183) (lf 2089183)) (node (lf 3211529) (lf 17181179964) (lf 3211529) (lf 3211529))) (node (node (lf 1351717) (lf 756683910288834576) (lf 1351717) (lf 1351717)) (node (lf 869299194036617376) (lf 7600977387255553949740) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16577781927) (lf 801715504489578504) (lf 16577781927) (lf 16577781927)) (node (lf 3342661) (lf 101166210318374) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1006706695) (lf 1080971122617221136) (lf 9002866889763781591090) (lf 1006706695)) (node (lf 33538393350157) (lf 900814488306286616) (lf 33538393350157) (lf 33538393350157)) (node (lf 100949364644899552838074382) (lf 9371864833728054919240) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 17114718443) (lf 97860561813516) (lf 17114718443) (lf 17114718443))) (node (node (lf 87420906365063) (lf 878307491996762156) (lf 87420906365063) (lf 87420906365063)) (node (lf 12953460881) (lf 7379472335485979164702) (lf 12953460881) (lf 12953460881)) (node (lf 2023635) (lf 950352989393338382) (lf 2023635) (lf 2023635)) (node (lf 2089211) (lf 101165002358804) (lf 2089211) (lf 2089211))) (node (node (lf 1261056275853262856) (lf 1080980469741125716) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 4094058539) (lf 9371765736944066543656) (lf 4094058539) (lf 4094058539)) (node (lf 1990885) (lf 855758700151930888) (lf 1990885) (lf 1990885)) (node (lf 3424537) (lf 6567806592340562624548) (lf 3424537) (lf 3424537))) (node (node (lf 12282306727) (lf 8264961079325340647440) (lf 12282306727) (lf 12282306727)) (node (lf 117111747322053) (lf 1080958476622889004) (lf 117111747322053) (lf 117111747322053)) (node (lf 132506789404841) (lf 1071931485487333384) (lf 132506789404841) (lf 132506789404841)) (node (lf 3408225) (lf 9002803834970951778346) (lf 3408225) (lf 3408225)))) (node (node (node (lf 40133852209159) (lf 109964249595928) (lf 140750240546878) (lf 40133852209159)) (node (lf 129754184655012) (lf 918839882200645656) (lf 129754184655012) (lf 129754184655012)) (node (lf 7583948817) (lf 8855365009061525962828) (lf 7583948817) (lf 7583948817)) (node (lf 7584161841) (lf 17180360716) (lf 7584161841) (lf 7584161841))) (node (node (lf 26939175854093) (lf 1008906383028650038) (lf 26939175854093) (lf 26939175854093)) (node (lf 133602945163411) (lf 7379562407478526738462) (lf 133602945163411) (lf 133602945163411)) (node (lf 8120901705) (lf 950352991003951142) (lf 8120901705) (lf 8120901705)) (node (lf 14093884496544902529118) (lf 855774099891798052) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1302559) (lf 756683904919994384) (lf 1302559) (lf 1302559)) (node (lf 69823350956063) (lf 9371864816135868874792) (lf 69823350956063) (lf 69823350956063)) (node (lf 7852597349) (lf 855771899257929736) (lf 7852597349) (lf 7852597349)) (node (lf 3227943) (lf 7010564478907416199204) (lf 3227943) (lf 3227943))) (node (node (lf 57727112241161) (lf 8855337954478412857360) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893181639) (lf 8855355989767643299894) (lf 13893181639) (lf 13893181639)) (node (lf 16040960235) (lf 855761998686830604) (lf 16040960235) (lf 16040960235)) (node (lf 3309933) (lf 1098971775351881770) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 1597573) (lf 3441023) (lf 1044931877553012784) (lf 1597573)) (node (lf 101716705222793) (lf 9371954874934276915216) (lf 101716705222793) (lf 101716705222793)) (node (lf 1044953874296258756) (lf 8855337980866691924032) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 130307900154029) (lf 882795691481792524) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 900812293645844612) (lf 878301993499017246) (lf 140753058463804) (lf 900812293645844612)) (node (lf 855780697633505422) (lf 954876376337989656) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1728659) (lf 1144027563506466894) (lf 1728659) (lf 1728659)) (node (lf 16846348531) (lf 855785093800116238) (lf 16846348531) (lf 16846348531))) (node (node (lf 10134659219) (lf 1080969471201902627) (lf 10134659219) (lf 10134659219)) (node (lf 11437512780695877238806) (lf 8265069173412979130398) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1663131) (lf 122607358148656) (lf 1663131) (lf 1663131)) (node (lf 17248952545) (lf 140749435043890) (lf 17248952545) (lf 17248952545))) (node (node (lf 15100813457) (lf 8264852992934283558928) (lf 15100813457) (lf 15100813457)) (node (lf 1441187619047702576) (lf 7822284272944942678060) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7449944167) (lf 6494019600652427411464) (lf 7449944167) (lf 7449944167)) (node (lf 3359035) (lf 1153029267752779812) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483134469) (lf 864770297789153296) (lf 101167015624754) (lf 2483134469)) (node (lf 33538393350187) (lf 774711497837576216) (lf 33538393350187) (lf 33538393350187)) (node (lf 1679437) (lf 9371900858127027437632) (lf 1679437) (lf 1679437)) (node (lf 13503584177088541573198) (lf 1098971775351734284) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 9887797121270329483274) (lf 107212987891742) (lf 1153052362329145452) (lf 9887797121270329483274)) (node (lf 62126769446929) (lf 6715371534432717832222) (lf 62126769446929) (lf 62126769446929)) (node (lf 729111) (lf 122607895642120) (lf 729111) (lf 729111)) (node (lf 16577880247) (lf 9002749779680795328532) (lf 16577880247) (lf 16577880247))) (node (node (lf 3691192343) (lf 1008918477656555596) (lf 3691192343) (lf 3691192343)) (node (lf 9076626847213796245654) (lf 7379472340983537303592) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 141302345441441) (lf 134155384815676) (lf 141302345441441) (lf 141302345441441)) (node (lf 3178765) (lf 1099005863165591656) (lf 3178765) (lf 3178765))) (node (node (lf 125905692598437) (lf 7379472327789397770256) (lf 125905692598437) (lf 125905692598437)) (node (lf 1153027619828400288) (lf 9371864818334892130348) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 66528037642343) (lf 101164197052424) (lf 66528037642343) (lf 66528037642343)) (node (lf 3244369) (lf 140749837746214) (lf 3244369) (lf 3244369)))) (node (node (node (lf 9597689991) (lf 1144003925214478352) (lf 104465953177660) (lf 9597689991)) (node (lf 59927477723173) (lf 94566053412888) (lf 59927477723173) (lf 59927477723173)) (node (lf 1071978770998050958) (lf 927851482454802504) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 17114718415) (lf 107764488110092) (lf 17114718415) (lf 17114718415))) (node (node (lf 113810124972175) (lf 1080958479508570156) (lf 113810124972175) (lf 113810124972175)) (node (lf 97318390276241) (lf 8264916051025648255006) (lf 97318390276241) (lf 97318390276241)) (node (lf 1826967) (lf 116009886548010) (lf 1826967) (lf 1826967)) (node (lf 17114816747) (lf 140749837598740) (lf 17114816747) (lf 17114816747))) (node (node (lf 253979) (lf 1080987068958376032) (lf 253979) (lf 253979)) (node (lf 11585104751533024952346) (lf 8265006128515753967656) (lf 11585104751533024952346) (lf 11585104751533024952346)) (node (lf 1990887) (lf 720654014831771656) (lf 1990887) (lf 1990887)) (node (lf 3359007) (lf 8560054952304818077732) (lf 3359007) (lf 3359007))) (node (node (lf 127005875314855) (lf 7379562399781945344016) (lf 127005875314855) (lf 127005875314855)) (node (lf 117111478853765) (lf 7527136373262611120182) (lf 117111478853765) (lf 117111478853765)) (node (lf 128108474212521) (lf 8707745983091911983112) (lf 128108474212521) (lf 128108474212521)) (node (lf 3539297) (lf 8560090984400371990570) (lf 3539297) (lf 3539297)))) (node (node (node (lf 40134926082057) (lf 116559171977240) (lf 1062977067757174888) (lf 40134926082057)) (node (lf 16040468651) (lf 1080969471201902616) (lf 16040468651) (lf 16040468651)) (node (lf 7584096333) (lf 8855392030659290234956) (lf 7584096333) (lf 7584096333)) (node (lf 132507192107185) (lf 140750239547404) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 3288473615) (lf 100066497855542) (lf 3288473615) (lf 3288473615)) (node (lf 133052920774802) (lf 8265006123018195828766) (lf 133052920774802) (lf 133052920774802)) (node (lf 14564368585) (lf 1044957720237375526) (lf 14564368585) (lf 14564368585)) (node (lf 115457101795695841518534718) (lf 101166211137574) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10551960982613777367054) (lf 900799095143333904) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 69823216672799) (lf 8265096200508301541416) (lf 69823216672799) (lf 69823216672799)) (node (lf 7315693637) (lf 6493992579054663139336) (lf 7315693637) (lf 7315693637)) (node (lf 3195179) (lf 855785095276511268) (lf 3195179) (lf 3195179))) (node (node (lf 57727649128457) (lf 7822338300747308433424) (lf 57727649128457) (lf 57727649128457)) (node (lf 13893165191) (lf 8855364996966898057270) (lf 13893165191) (lf 13893165191)) (node (lf 16846282987) (lf 792714901499052044) (lf 16846282987) (lf 16846282987)) (node (lf 3375473) (lf 8560172049193664806954) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1597575) (lf 89619861536784) (lf 8707718983484380266544) (lf 1597575)) (node (lf 6789194545579406164104) (lf 756691601501437976) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1044953874296258696) (lf 7822338327135587500096) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16175177933) (lf 140748494503948) (lf 16175177933) (lf 16175177933))) (node (node (lf 2885787659) (lf 900827138461597726) (lf 140753461166140) (lf 2885787659)) (node (lf 1071961176731336846) (lf 1144027563506122776) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 102762089264516544363790356) (lf 1080980466855444564) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2007157) (lf 1153025967741452302) (lf 2007157) (lf 2007157))) (node (node (lf 1220629) (lf 105564055994432) (lf 1220629) (lf 1220629)) (node (lf 101717107957911) (lf 8265096195010743402526) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510321741) (lf 140751649783858) (lf 6510321741) (lf 6510321741)) (node (lf 1157564758318907584) (lf 129754721419372) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 303139) (lf 6346436645261274316816) (lf 303139) (lf 303139)) (node (lf 106115691389089) (lf 9371810775139363586092) (lf 106115691389089) (lf 106115691389089)) (node (lf 7449927719) (lf 8560054936911655288840) (lf 7449927719) (lf 7449927719)) (node (lf 3440961) (lf 1153051257985663012) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630814725) (lf 918813493921603600) (lf 140749837844530) (lf 4630814725)) (node (lf 24741897609229) (lf 918826688060915736) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928551661581) (lf 1080969471739166784) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194347) (lf 96761050169356) (lf 16175194347) (lf 16175194347))) (node (node (lf 43432789811215) (lf 878296496611885096) (lf 43432789811215) (lf 43432789811215)) (node (lf 11216124835161333628944) (lf 7600815249972386922526) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 974871) (lf 122606552645644) (lf 974871) (lf 974871)) (node (lf 1144050111280365750) (lf 765693304540315668) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 10671546503) (lf 1144026468625399884) (lf 10671546503) (lf 10671546503)) (node (lf 105565532897448) (lf 8855211866882985787432) (lf 105565532897448) (lf 105565532897448)) (node (lf 140752589668512) (lf 140751649882174) (lf 140752589668512) (lf 140752589668512)) (node (lf 3326221) (lf 140753864228980) (lf 3326221) (lf 3326221))) (node (node (lf 1026913085091496068) (lf 8264916043329066860560) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1630403) (lf 9371873825534146887724) (lf 1630403) (lf 1630403)) (node (lf 66528037642313) (lf 1062950676256882696) (lf 66528037642313) (lf 66528037642313)) (node (lf 3539285) (lf 8707908129171172032550) (lf 3539285) (lf 3539285)))) (node (node (node (lf 10134610055) (lf 107212987154456) (lf 130854232637500) (lf 10134610055)) (node (lf 130304007577771) (lf 918834384642424856) (lf 130304007577771) (lf 130304007577771)) (node (lf 6510207053) (lf 8855446071655795523656) (lf 6510207053) (lf 6510207053)) (node (lf 7584211053) (lf 134152767569932) (lf 7584211053) (lf 7584211053))) (node (node (lf 13892706443) (lf 1144021519279570988) (lf 13892706443) (lf 13892706443)) (node (lf 132503030833297) (lf 7084369466302363254814) (lf 132503030833297) (lf 132503030833297)) (node (lf 9076798002143725928598) (lf 1004399484933111844) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17248985325) (lf 140747420958740) (lf 17248985325) (lf 17248985325))) (node (node (lf 10671579283) (lf 1144037463741677664) (lf 10671579283) (lf 10671579283)) (node (lf 499757) (lf 7600959370658021179432) (lf 499757) (lf 499757)) (node (lf 1925315) (lf 7010402333927667777544) (lf 1925315) (lf 1925315)) (node (lf 3522847) (lf 828759099465662500) (lf 3522847) (lf 3522847))) (node (node (lf 127005875298439) (lf 8265006115321614434320) (lf 127005875298439) (lf 127005875298439)) (node (lf 7822338331541218279556) (lf 8855301946572114755638) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8855486620552901755048) (lf 1153049057083326472) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3178857) (lf 1062950678538584106) (lf 3178857) (lf 3178857)))) (node (node (node (lf 79791760605869320014209030) (lf 123158389325848) (lf 140753864425588) (lf 79791760605869320014209030)) (node (lf 12819243151) (lf 927851479636181016) (lf 12819243151) (lf 12819243151)) (node (lf 6510157841) (lf 1008918474770874444) (lf 6510157841) (lf 6510157841)) (node (lf 141303419347177) (lf 1071986461069115404) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 3288473609) (lf 900825483422728227) (lf 3288473609) (lf 3288473609)) (node (lf 3422855189) (lf 7600959365160463040542) (lf 3422855189) (lf 3422855189)) (node (lf 761883) (lf 116010826154026) (lf 761883) (lf 761883)) (node (lf 141304358887615) (lf 93469226270762) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 105014166282383) (lf 1008885487810838544) (lf 105014166282383) (lf 105014166282383)) (node (lf 12953575583) (lf 9371954888128416448552) (lf 12953575583) (lf 12953575583)) (node (lf 6778560549) (lf 7231862342004387381256) (lf 6778560549) (lf 6778560549)) (node (lf 3178801) (lf 140749837729828) (lf 3178801) (lf 3178801))) (node (node (lf 128104447402149) (lf 9371864802941729341456) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259986953) (lf 954863184614424630) (lf 57729259986953) (lf 57729259986953)) (node (lf 9224444023324234301610) (lf 93469226123276) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3408249) (lf 828760199782613040) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 90117) (lf 3539321) (lf 882806693846089776) (lf 90117)) (node (lf 128104447402121) (lf 9371873810140984098832) (lf 128104447402121) (lf 128104447402121)) (node (lf 99135754527523827993837576) (lf 1080963974181027894) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 13429734148749316948012) (lf 17181179916) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 92918464454789) (lf 139648916504600) (lf 140750239547452) (lf 92918464454789)) (node (lf 16040419495) (lf 1144024264971190296) (lf 16040419495) (lf 16040419495)) (node (lf 12396716473472743178256) (lf 954876378753957966) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 9445818464107210014896) (lf 140748226936846) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 792721505079378056) (lf 918841539252813888) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 7852236821) (lf 9371846796239801221150) (lf 7852236821) (lf 7852236821)) (node (lf 1827019) (lf 1044951123436044330) (lf 1827019) (lf 1827019)) (node (lf 9408965512754617893054) (lf 855780696961564720) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8191210140077751713934) (lf 6346391609265000529936) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140200551833759) (lf 8264961094718503436332) (lf 140200551833759) (lf 140200551833759)) (node (lf 16443613413) (lf 6494001586253917896712) (lf 16443613413) (lf 16443613413)) (node (lf 3391797) (lf 1071946878650122276) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1597587) (lf 878288798419763216) (lf 8707908134668730171440) (lf 1597587)) (node (lf 1400875) (lf 918821190502694936) (lf 1400875) (lf 1400875)) (node (lf 5167996939) (lf 7822347334334842257472) (lf 5167996939) (lf 5167996939)) (node (lf 130307497500845) (lf 101166478606348) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11476885643) (lf 954852741804097566) (lf 9003074061943710777406) (lf 11476885643)) (node (lf 62125695672361) (lf 1080987063388209176) (lf 62125695672361) (lf 62125695672361)) (node (lf 134704738771093) (lf 1144037459111116896) (lf 134704738771093) (lf 134704738771093)) (node (lf 16443547861) (lf 87970862825492) (lf 16443547861) (lf 16443547861))) (node (node (lf 5704458261) (lf 927851485340483656) (lf 5704458261) (lf 5704458261)) (node (lf 101717107859607) (lf 1008893186003435550) (lf 101717107859607) (lf 101717107859607)) (node (lf 778271) (lf 17181696184) (lf 778271) (lf 778271)) (node (lf 3350935) (lf 127554087092284) (lf 3350935) (lf 3350935))) (node (node (lf 1368227) (lf 7600815242275805528080) (lf 1368227) (lf 1368227)) (node (lf 141300197695665) (lf 8855337969871575646252) (lf 141300197695665) (lf 141300197695665)) (node (lf 15638257831) (lf 8707655911099364409352) (lf 15638257831) (lf 15638257831)) (node (lf 3195205) (lf 8560081975002093977638) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221666949) (lf 1008885487811190800) (lf 140749434224690) (lf 13221666949)) (node (lf 33538393350181) (lf 1144006672784883736) (lf 33538393350181) (lf 33538393350181)) (node (lf 129756131049668) (lf 8265060189303468556360) (lf 129756131049668) (lf 129756131049668)) (node (lf 17114734831) (lf 1098975073886666764) (lf 17114734831) (lf 17114734831))) (node (node (lf 87420906365067) (lf 819749701120606252) (lf 87420906365067) (lf 87420906365067)) (node (lf 12953460905) (lf 9371702681051725103134) (lf 12953460905) (lf 12953460905)) (node (lf 2023641) (lf 14160461836) (lf 2023641) (lf 2023641)) (node (lf 1693419988130267224) (lf 7010564470111323176980) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 10330573011789929414664) (lf 1144027565989544014) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12886417576) (lf 7527091329569755938856) (lf 12886417576) (lf 12886417576)) (node (lf 106994141370981130044981282) (lf 792708304429219848) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326223) (lf 8781397866791225835556) (lf 3326223) (lf 3326223))) (node (node (lf 10847144904496058220550) (lf 7379517363785671557136) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 97926681079912863791333380) (lf 8855446056262632734764) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108807751488355205487591464) (lf 882780298319200264) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3490139) (lf 7231916403891613597738) (lf 3490139) (lf 3490139)))) (node (node (node (lf 7305658333200028598407) (lf 105564055535640) (lf 1062953978012991550) (lf 7305658333200028598407)) (node (lf 1062946280693907620) (lf 100063611633688) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5302198289) (lf 1144024264971583560) (lf 5302198289) (lf 5302198289)) (node (lf 7584194665) (lf 129749620326412) (lf 7584194665) (lf 7584194665))) (node (node (lf 7600770206283894702214) (lf 927841589735833654) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8855301943827363070096) (lf 8855256897381701435422) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 5973385241) (lf 1044957720103157796) (lf 5973385241) (lf 5973385241)) (node (lf 17181868268) (lf 801730904363253796) (lf 17181868268) (lf 17181868268))) (node (node (lf 1310874) (lf 139648916504696) (lf 1310874) (lf 1310874)) (node (lf 8523358271) (lf 7600977385056530694184) (lf 8523358271) (lf 8523358271)) (node (lf 8929278100447367282850) (lf 792721504474628104) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326245) (lf 1153018272636338212) (lf 3326245) (lf 3326245))) (node (node (lf 57727112241189) (lf 7600959357463881646096) (lf 57727112241189) (lf 57727112241189)) (node (lf 5302198343) (lf 9371846809433940754486) (lf 5302198343) (lf 5302198343)) (node (lf 7315742763) (lf 792711602964119564) (lf 7315742763) (lf 7315742763)) (node (lf 3391851) (lf 1044928579018129450) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1138821) (lf 3359103) (lf 140749837828144) (lf 1138821)) (node (lf 101716168319113) (lf 9371900831738748370960) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107668906181) (lf 7600959383852160712768) (lf 128107668906181) (lf 128107668906181)) (node (lf 132507057873069) (lf 101166075904012) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 756683911430455428) (lf 774708756708950046) (lf 140750642249788) (lf 756683911430455428)) (node (lf 16040583335) (lf 1080976068271767576) (lf 16040583335) (lf 16040583335)) (node (lf 1745107) (lf 9371954909019137376334) (lf 1745107) (lf 1745107)) (node (lf 1153054011597586608) (lf 828759097989267470) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 792721505079378056) (lf 954870336271843392) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 1499191) (lf 8855355976573503766558) (lf 1499191) (lf 1499191)) (node (lf 2056403) (lf 140751649718314) (lf 2056403) (lf 2056403)) (node (lf 141304358904033) (lf 97867272781874) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 123705863954577) (lf 7526983229984559317008) (lf 123705863954577) (lf 123705863954577)) (node (lf 35738356260913) (lf 7379562415175108132908) (lf 35738356260913) (lf 35738356260913)) (node (lf 16443547813) (lf 8560036922513145774088) (lf 16443547813) (lf 16443547813)) (node (lf 3424567) (lf 9002866882067200196644) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483101701) (lf 819734301515366416) (lf 9003074054247129382960) (lf 2483101701)) (node (lf 1053936882281627786) (lf 1080950779503951896) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15772278987) (lf 9371873836529263165504) (lf 15772278987) (lf 15772278987)) (node (lf 69826572574827) (lf 1044928579017981964) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 9887652990688889487364) (lf 1080953531370700830) (lf 8781713156148537688168) (lf 9887652990688889487364)) (node (lf 35737416572945) (lf 1144046255204073496) (lf 35737416572945) (lf 35737416572945)) (node (lf 1098997070630109332) (lf 1004393985495842824) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 8121147447) (lf 828752501322055700) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237015) (lf 1144024269602144328) (lf 1237015) (lf 1237015)) (node (lf 7010591510958326464662) (lf 1144001175227400222) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826975) (lf 129757338239036) (lf 1826975) (lf 1826975)) (node (lf 3227913) (lf 1098982773421408318) (lf 3227913) (lf 3227913))) (node (node (lf 3020234789) (lf 9371702673355143708688) (lf 3020234789) (lf 3020234789)) (node (lf 1153027620231119024) (lf 8265060173910305767468) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15503777959) (lf 8560090965708674318344) (lf 15503777959) (lf 15503777959)) (node (lf 3457353) (lf 855785095410728998) (lf 3457353) (lf 3457353)))) (node (node (node (lf 2617319431) (lf 89619862323216) (lf 1153025970157371442) (lf 2617319431)) (node (lf 59927477755949) (lf 954857684640038936) (lf 59927477755949) (lf 59927477755949)) (node (lf 131405532717199) (lf 7822347338732888768584) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203773452495) (lf 140749434142732) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 9731956871) (lf 918828892922937388) (lf 9731956871) (lf 9731956871)) (node (lf 16174817457) (lf 7527046288075924013086) (lf 16174817457) (lf 16174817457)) (node (lf 1728663) (lf 116008006680590) (lf 1728663) (lf 1728663)) (node (lf 2056435) (lf 1044936278552674324) (lf 2056435) (lf 2056435))) (node (node (lf 1261056275853246472) (lf 116559172272212) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 4228276267) (lf 7379562412976084877352) (lf 4228276267) (lf 4228276267)) (node (lf 1876163) (lf 882780298318807048) (lf 1876163) (lf 1876163)) (node (lf 3473689) (lf 828755800930730020) (lf 3473689) (lf 3473689))) (node (node (lf 11342766215) (lf 8855256889685120040976) (lf 11342766215) (lf 11342766215)) (node (lf 125907840344261) (lf 9372026947921477763116) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108608430249) (lf 1098953083654209544) (lf 128108608430249) (lf 128108608430249)) (node (lf 3440993) (lf 1153018273038991402) (lf 3440993) (lf 3440993)))) (node (node (node (lf 22541666230281) (lf 112161125400600) (lf 1062957276547874884) (lf 22541666230281)) (node (lf 11879669927) (lf 927847081589604376) (lf 11879669927) (lf 11879669927)) (node (lf 6510190665) (lf 927853681478058060) (lf 6510190665) (lf 6510190665)) (node (lf 13577312605488510992432) (lf 1044939574134423564) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1140973581) (lf 1008913531129298998) (lf 1140973581) (lf 1140973581)) (node (lf 100067571941522) (lf 7527136360068471586846) (lf 100067571941522) (lf 100067571941522)) (node (lf 5973286937) (lf 1004399485067329574) (lf 5973286937) (lf 5973286937)) (node (lf 14093884496544902398014) (lf 1062939682751217700) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10551960965571011592206) (lf 774698303697911824) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4228309023) (lf 8265069178910537269288) (lf 4228309023) (lf 4228309023)) (node (lf 7047258181) (lf 1044923083607834632) (lf 7047258181) (lf 7047258181)) (node (lf 3309863) (lf 9002812838871671652388) (lf 3309863) (lf 3309863))) (node (node (lf 26940786647049) (lf 900799098364952592) (lf 26940786647049) (lf 26940786647049)) (node (lf 15503794375) (lf 918834387595395126) (lf 15503794375) (lf 15503794375)) (node (lf 16846266603) (lf 1062927584632881164) (lf 16846266603) (lf 16846266603)) (node (lf 3342701) (lf 140748897353770) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 1138823) (lf 3506559) (lf 1062946276330930224) (lf 1138823)) (node (lf 128105521225897) (lf 1080943083460100112) (lf 128105521225897) (lf 128105521225897)) (node (lf 972888033719779464) (lf 900825486644019264) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16175177957) (lf 1044925280483049484) (lf 16175177957) (lf 16175177957))) (node (node (lf 900812294115631238) (lf 864780749256523806) (lf 1071986461069115452) (lf 900812294115631238)) (node (lf 1071961176731369638) (lf 1008919572671741976) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1744981) (lf 8855446078252865290324) (lf 1744981) (lf 1744981)) (node (lf 16577880243) (lf 140749837549582) (lf 16577880243) (lf 16577880243))) (node (node (lf 10403094675) (lf 1080969474624847936) (lf 10403094675) (lf 10403094675)) (node (lf 11437512784544503480342) (lf 8855364983772758523934) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 2056347) (lf 1044957720908464176) (lf 2056347) (lf 2056347)) (node (lf 17248952513) (lf 12349341756) (lf 17248952513) (lf 17248952513))) (node (node (lf 15101075617) (lf 8855148803294062952464) (lf 15101075617) (lf 15101075617)) (node (lf 175926223028272) (lf 8265006130714777223212) (lf 175926223028272) (lf 175926223028272)) (node (lf 7986815079) (lf 828755799051681800) (lf 7986815079) (lf 7986815079)) (node (lf 3391803) (lf 8707908128071660404772) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630618117) (lf 878307490117713936) (lf 855785096216035378) (lf 4630618117)) (node (lf 26941055131661) (lf 819747494782369816) (lf 26941055131661) (lf 26941055131661)) (node (lf 7315497029) (lf 8855446067257749012544) (lf 7315497029) (lf 7315497029)) (node (lf 13503584177088541540430) (lf 140748897206284) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 9887797121270128132100) (lf 1144003926154002462) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11215908654132547092496) (lf 7084306415907579953182) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 778263) (lf 116007604027400) (lf 778263) (lf 778263)) (node (lf 17114783975) (lf 1153011674492731412) (lf 17114783975) (lf 17114783975))) (node (node (lf 3691241495) (lf 1008918479804039244) (lf 3691241495) (lf 3691241495)) (node (lf 9076653869361651826838) (lf 7600833269868454576168) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 140752589668568) (lf 17180549180) (lf 140752589668568) (lf 140752589668568)) (node (lf 3195149) (lf 140753058922600) (lf 3195149) (lf 3195149))) (node (node (lf 774711505958748292) (lf 7527046280379342618640) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 565315) (lf 7822347323339725979692) (lf 565315) (lf 565315)) (node (lf 66527500755017) (lf 855785093397463048) (lf 66527500755017) (lf 66527500755017)) (node (lf 3293521) (lf 855775192826740774) (lf 3293521) (lf 3293521)))) (node (node (node (lf 10134560903) (lf 1143993478645571600) (lf 107764488110140) (lf 10134560903)) (node (lf 59926403915789) (lf 1144008871808172056) (lf 59926403915789) (lf 59926403915789)) (node (lf 1071978770998018190) (lf 9371873840927309676616) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 9372026984762366017742) (lf 127555697704972) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 13892722831) (lf 94568939716652) (lf 13892722831) (lf 13892722831)) (node (lf 132503030833321) (lf 8855211861385427648542) (lf 132503030833321) (lf 132503030833321)) (node (lf 2023623) (lf 1004393987374891044) (lf 2023623) (lf 2023623)) (node (lf 17249034485) (lf 855765297222090772) (lf 17249034485) (lf 17249034485))) (node (node (lf 1302683) (lf 123156242038880) (lf 1302683) (lf 1302683)) (node (lf 11585104751532353863706) (lf 8855301938875533361192) (lf 11585104751532353863706) (lf 11585104751532353863706)) (node (lf 1892547) (lf 6493893499862860808200) (lf 1892547) (lf 1892547)) (node (lf 3408159) (lf 8707628904894762926116) (lf 3408159) (lf 3408159))) (node (node (lf 12282290311) (lf 7527136352371890192400) (lf 12282290311) (lf 12282290311)) (node (lf 125908377247941) (lf 7600923349557583544374) (lf 125908377247941) (lf 125908377247941)) (node (lf 132506789159081) (lf 1153029265873731592) (lf 132506789159081) (lf 132506789159081)) (node (lf 3195235) (lf 8707664936990316838954) (lf 3195235) (lf 3195235)))) (node (node (node (lf 79790579942186610048679940) (lf 123151745048600) (lf 140753059119208) (lf 79790579942186610048679940)) (node (lf 12819243175) (lf 105561169854488) (lf 12819243175) (lf 12819243175)) (node (lf 6510190609) (lf 954875279242330188) (lf 6510190609) (lf 6510190609)) (node (lf 141303419363561) (lf 1062957271447273484) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 26939175837705) (lf 107214598504502) (lf 26939175837705) (lf 26939175837705)) (node (lf 4094058533) (lf 8855301933377975222302) (lf 4094058533) (lf 4094058533)) (node (lf 15101272265) (lf 950356289807319082) (lf 15101272265) (lf 15101272265)) (node (lf 141304358985975) (lf 91270203015206) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 86441664369572064459407374) (lf 918813493921251344) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575607) (lf 9371900844932887904296) (lf 12953575607) (lf 12953575607)) (node (lf 7315693605) (lf 6567779555349635563528) (lf 7315693605) (lf 7315693605)) (node (lf 3244331) (lf 1044936279626416164) (lf 3244331) (lf 3244331))) (node (node (lf 97318121824421) (lf 8265060158517142978576) (lf 97318121824421) (lf 97318121824421)) (node (lf 15503777927) (lf 9371873831031705026614) (lf 15503777927) (lf 15503777927)) (node (lf 16040943819) (lf 101165002031116) (lf 16040943819) (lf 16040943819)) (node (lf 3482023) (lf 1153029268155433002) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204363) (lf 79169333690384) (lf 9002866888664269963312) (lf 1204363)) (node (lf 8560118009301034123428) (lf 774706000279355416) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1044953874296242312) (lf 8265060184905422045248) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16175177901) (lf 792724797103849484) (lf 16175177901) (lf 16175177901))) (node (node (lf 2885804043) (lf 918823944785068062) (lf 140753863868476) (lf 2885804043)) (node (lf 1071961176328683662) (lf 1008922871206674456) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 102762974726248130400632852) (lf 9372026969911710318676) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 66528306159701) (lf 1153049057485979662) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1677893651) (lf 107215269593152) (lf 1677893651) (lf 1677893651)) (node (lf 135802102669491) (lf 8855392005370522796062) (lf 135802102669491) (lf 135802102669491)) (node (lf 6241820749) (lf 14161477692) (lf 6241820749) (lf 6241820749)) (node (lf 3162371) (lf 130854233047150) (lf 3162371) (lf 3162371))) (node (node (lf 319523) (lf 6715371526736136437776) (lf 319523) (lf 319523)) (node (lf 141300197744825) (lf 7527172396562072010796) (lf 141300197744825) (lf 141300197744825)) (node (lf 6912794663) (lf 1153014972222357512) (lf 6912794663) (lf 6912794663)) (node (lf 3506497) (lf 1153055656032239652) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10000343173) (lf 918841536031588368) (lf 855781789896507442) (lf 10000343173)) (node (lf 59926403964965) (lf 927833887449874456) (lf 59926403964965) (lf 59926403964965)) (node (lf 130305886871749) (lf 9372026958916594040896) (lf 130305886871749) (lf 130305886871749)) (node (lf 140203907735783) (lf 855780690384781324) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 43432789794827) (lf 819747502097350696) (lf 43432789794827) (lf 43432789794827)) (node (lf 11879686313) (lf 7822176178857304195102) (lf 11879686313) (lf 11879686313)) (node (lf 103367511432038938879508502) (lf 116009885581324) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1693419988264583272) (lf 828759098391920660) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 12282224791) (lf 1008919577168183374) (lf 12282224791) (lf 12282224791)) (node (lf 105565532897448) (lf 774711502937882664) (lf 105565532897448) (lf 105565532897448)) (node (lf 843877) (lf 140751649931332) (lf 843877) (lf 843877)) (node (lf 3162383) (lf 6494001601647080685604) (lf 3162383) (lf 3162383))) (node (node (lf 1026915284114751620) (lf 8855211853688846254096) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663171) (lf 8265096202707324796972) (lf 1663171) (lf 1663171)) (node (lf 66528037642281) (lf 1071957875511640072) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359063) (lf 8781695105466144456742) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11208351879) (lf 94568939094040) (lf 134152767569980) (lf 11208351879)) (node (lf 130303739125925) (lf 927841584031383576) (lf 130303739125925) (lf 130303739125925)) (node (lf 7583948877) (lf 1008916275747618888) (lf 7583948877) (lf 7583948877)) (node (lf 62129856946225) (lf 17181376524) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10671480967) (lf 864791194952532022) (lf 10671480967) (lf 10671480967)) (node (lf 106114751733905) (lf 7379517371482252951582) (lf 106114751733905) (lf 106114751733905)) (node (lf 1777753) (lf 1004400584444756004) (lf 1777753) (lf 1777753)) (node (lf 140754267570412) (lf 1153025968144105492) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 10671579275) (lf 131952335061104) (lf 10671579275) (lf 10671579275)) (node (lf 4362575917) (lf 8265042157312772997160) (lf 4362575917) (lf 4362575917)) (node (lf 1925283) (lf 1152999579059339272) (lf 1925283) (lf 1925283)) (node (lf 3178789) (lf 792723698397610020) (lf 3178789) (lf 3178789))) (node (node (lf 8486322021408760414342) (lf 8855301925681393827856) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8412634141899923931268) (lf 9371810780636921724982) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1049465172316979368) (lf 1153051256106614792) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3211625) (lf 1098979475557613610) (lf 3211625) (lf 3211625)))) (node (node (node (lf 79791760605869320014209028) (lf 131952334995480) (lf 882809985133166652) (lf 79791760605869320014209028)) (node (lf 16040583345) (lf 954873077803057176) (lf 16040583345) (lf 16040583345)) (node (lf 7583899665) (lf 9371954907919625748556) (lf 7583899665) (lf 7583899665)) (node (lf 132507057856689) (lf 140753326931980) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 88520417992841) (lf 900825489529700416) (lf 88520417992841) (lf 88520417992841)) (node (lf 7852154917) (lf 7822320294045380313118) (lf 7852154917) (lf 7852154917)) (node (lf 1007699) (lf 116009885728810) (lf 1007699) (lf 1007699)) (node (lf 9445881521099734106334) (lf 1062942981286101034) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 8191075032088930599054) (lf 1080943082922508304) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 17114341567) (lf 9372026945722454507560) (lf 17114341567) (lf 17114341567)) (node (lf 15906709733) (lf 8560027915313891016712) (lf 15906709733) (lf 15906709733)) (node (lf 3211569) (lf 855774093315112996) (lf 3211569) (lf 3211569))) (node (node (lf 101716705222823) (lf 7822347307946563190800) (lf 101716705222823) (lf 101716705222823)) (node (lf 7047028805) (lf 9371900852629469298742) (lf 7047028805) (lf 7047028805)) (node (lf 1941613) (lf 96767761055756) (lf 1941613) (lf 1941613)) (node (lf 3424633) (lf 801737494722134064) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 90119) (lf 3187075) (lf 1044936280431722544) (lf 90119)) (node (lf 101716705222821) (lf 8265096187314162008080) (lf 101716705222821) (lf 101716705222821)) (node (lf 128106595147973) (lf 9372026953419035902006) (lf 128106595147973) (lf 128106595147973)) (node (lf 13429720636300764741676) (lf 765702099425329164) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 110510650499205) (lf 139651063988248) (lf 1044942872669356092) (lf 110510650499205)) (node (lf 12819193999) (lf 927853678659469336) (lf 12819193999) (lf 12819193999)) (node (lf 1728595) (lf 9371900865823608832078) (lf 1728595) (lf 1728595)) (node (lf 1085498367919587504) (lf 738668408241160206) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 87970662170760) (lf 927847087293972544) (lf 87970662170760) (lf 87970662170760)) (node (lf 7852040213) (lf 7600977379558972555294) (lf 7852040213) (lf 7852040213)) (node (lf 2056415) (lf 1062965521945559082) (lf 2056415) (lf 2056415)) (node (lf 17249067249) (lf 1062946279820984368) (lf 17249067249) (lf 17249067249))) (node (node (lf 10805829777) (lf 6715326490739862650896) (lf 10805829777) (lf 10805829777)) (node (lf 17114325151) (lf 8855256905078282829868) (lf 17114325151) (lf 17114325151)) (node (lf 15906676933) (lf 6567788562548890320904) (lf 15906676933) (lf 15906676933)) (node (lf 3506485) (lf 1098968476816998436) (lf 3506485) (lf 3506485)))) (node (node (node (lf 7158066364012550996100) (lf 774708755769425936) (lf 8781695110963702595632) (lf 7158066364012550996100)) (node (lf 10994736873683535806474) (lf 927828389891653656) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 13893214411) (lf 8265069192104676802624) (lf 13893214411) (lf 13893214411)) (node (lf 15906480301) (lf 93462515236876) (lf 15906480301) (lf 15906480301))) (node (node (lf 13624500363) (lf 954870333990141982) (lf 1153051259730493502) (lf 13624500363)) (node (lf 35737416605713) (lf 123153356161048) (lf 35737416605713) (lf 35737416605713)) (node (lf 134704470204565) (lf 1144046255204139120) (lf 134704470204565) (lf 134704470204565)) (node (lf 134706416615636) (lf 855771900063236116) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 14295408787) (lf 1008916280780783688) (lf 14295408787) (lf 14295408787)) (node (lf 135802102669479) (lf 9371954882630858309662) (lf 135802102669479) (lf 135802102669479)) (node (lf 1843423) (lf 116011227922492) (lf 1843423) (lf 1843423)) (node (lf 3547567) (lf 129753110380604) (lf 3547567) (lf 3547567))) (node (node (lf 1400995) (lf 8264898028930557345808) (lf 1400995) (lf 1400995)) (node (lf 141300197695649) (lf 900814491527741484) (lf 141300197695649) (lf 141300197695649)) (node (lf 16577847527) (lf 1153018270757289992) (lf 16577847527) (lf 16577847527)) (node (lf 3227973) (lf 1153018272770555942) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221798021) (lf 1008913528579162128) (lf 8560145031993947045938) (lf 13221798021)) (node (lf 26941055082509) (lf 819749693805658136) (lf 26941055082509) (lf 26941055082509)) (node (lf 15839371460) (lf 8855355999663247949896) (lf 15839371460) (lf 15839371460)) (node (lf 16175194319) (lf 140749299908620) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731956875) (lf 878301994438541356) (lf 9731956875) (lf 9731956875)) (node (lf 11879653521) (lf 6715389548831227346974) (lf 11879653521) (lf 11879653521)) (node (lf 1777815) (lf 14965768204) (lf 1777815) (lf 1777815)) (node (lf 2056315) (lf 9002812830075578630164) (lf 2056315) (lf 2056315))) (node (node (lf 1261056275853262868) (lf 1144027568137027662) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 4228358195) (lf 8264961092519480180776) (lf 4228358195) (lf 4228358195)) (node (lf 1892581) (lf 101164196659208) (lf 1892581) (lf 1892581)) (node (lf 3375385) (lf 1153012775078117412) (lf 3375385) (lf 3375385))) (node (node (lf 88859811120682653817520134) (lf 7527091316375616405520) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681115941660810297348) (lf 1008900882584829996) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108807751488355205353373736) (lf 1044909887320457224) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3318163) (lf 8560081977201117233194) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122313) (lf 107215269134360) (lf 1071961177267748926) (lf 1122313)) (node (lf 129754184655018) (lf 1144014369366392856) (lf 129754184655018) (lf 129754184655018)) (node (lf 7584096335) (lf 7822347340931912024140) (lf 7584096335) (lf 7584096335)) (node (lf 62129722695729) (lf 130849266171916) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1187857) (lf 927848737836482614) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 819742001653530654) (lf 1466419) (lf 1466419)) (node (lf 8120967257) (lf 1099000915631702052) (lf 8120967257) (lf 8120967257)) (node (lf 2089087) (lf 101166076919844) (lf 2089087) (lf 2089087))) (node (node (lf 1261716) (lf 139651063988344) (lf 1261716) (lf 1261716)) (node (lf 35738356211743) (lf 8265060171711282511912) (lf 35738356211743) (lf 35738356211743)) (node (lf 1876069) (lf 101165808287752) (lf 1876069) (lf 1876069)) (node (lf 3162407) (lf 828760198977306660) (lf 3162407) (lf 3162407))) (node (node (lf 26940786663433) (lf 7822320286348798918672) (lf 26940786663433) (lf 26940786663433)) (node (lf 6912811079) (lf 7822338321638029361206) (lf 6912811079) (lf 6912811079)) (node (lf 7449960491) (lf 101164599328780) (lf 7449960491) (lf 7449960491)) (node (lf 3178861) (lf 1062942977796046890) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 855780690384879664) (lf 1204357)) (node (lf 128105521160357) (lf 8855446040869469945872) (lf 128105521160357) (lf 128105521160357)) (node (lf 119310502109321) (lf 7822320312737077985344) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906726093) (lf 90163980304396) (lf 15906726093) (lf 15906726093))) (node (node (lf 900799099506311300) (lf 878296495940796446) (lf 1062977062656868412) (lf 900799099506311300)) (node (lf 16040386703) (lf 112158239719448) (lf 16040386703) (lf 16040386703)) (node (lf 1728707) (lf 1080977168320561230) (lf 1728707) (lf 1728707)) (node (lf 16577896691) (lf 1153018271159943182) (lf 16577896691) (lf 16577896691))) (node (node (lf 96767761850504) (lf 1008911880586788928) (lf 96767761850504) (lf 96767761850504)) (node (lf 34638307680295) (lf 918821193455861790) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728667) (lf 122607895969840) (lf 1728667) (lf 1728667)) (node (lf 141304358904001) (lf 855781796473192498) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 123708011454623) (lf 7600770206279531741200) (lf 123708011454623) (lf 123708011454623)) (node (lf 1441187619047702576) (lf 7527136367765052981292) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15369543845) (lf 8781397851398063046664) (lf 15369543845) (lf 15369543845)) (node (lf 3506487) (lf 1153025969217847332) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4630585349) (lf 878301992559493136) (lf 1153051258790969392) (lf 4630585349)) (node (lf 1417261) (lf 86869471903768) (lf 1417261) (lf 1417261)) (node (lf 13893197963) (lf 8265096213702441074752) (lf 13893197963) (lf 13893197963)) (node (lf 69826572574799) (lf 1062942977795899404) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 9887797105876965343236) (lf 1080971123556745246) (lf 1153051262549065832) (lf 9887797105876965343236)) (node (lf 62126769446953) (lf 139646433427480) (lf 62126769446953) (lf 62126769446953)) (node (lf 1098995421161226388) (lf 950352988990685192) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8523800631) (lf 738671706776043540) (lf 8523800631) (lf 8523800631))) (node (node (lf 2080579607) (lf 954875282128011340) (lf 2080579607) (lf 2080579607)) (node (lf 9076653869361651925158) (lf 6715389554328785485864) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843297) (lf 130856044576828) (lf 1843297) (lf 1843297)) (node (lf 3293449) (lf 140750240350270) (lf 3293449) (lf 3293449))) (node (node (lf 88255274378863047984037892) (lf 6715389541134645952528) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1153027620231119008) (lf 8855355984270085161004) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 9076870068535266164902) (lf 9002812823478508863496) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440975) (lf 882806693175001126) (lf 3440975) (lf 3440975)))) (node (node (node (lf 2617368583) (lf 79172890812432) (lf 1153051258925187122) (lf 2617368583)) (node (lf 59926672416781) (lf 1008900880973791256) (lf 59926672416781) (lf 59926672416781)) (node (lf 1071978770998051014) (lf 8265069196502723313736) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 17114718439) (lf 12348522508) (lf 17114718439) (lf 17114718439))) (node (node (lf 113809185431687) (lf 1008900885470511148) (lf 113809185431687) (lf 113809185431687)) (node (lf 16174686353) (lf 7600833264370896437278) (lf 16174686353) (lf 16174686353)) (node (lf 1827015) (lf 122605076447246) (lf 1827015) (lf 1827015)) (node (lf 2056427) (lf 1062950677062189076) (lf 2056427) (lf 2056427))) (node (node (lf 1269787) (lf 116561319755860) (lf 1269787) (lf 1269787)) (node (lf 3422904347) (lf 7527136365566029725736) (lf 3422904347) (lf 3422904347)) (node (lf 1876131) (lf 1062924286097981448) (lf 1876131) (lf 1876131)) (node (lf 3490073) (lf 765702100633337892) (lf 3490073) (lf 3490073))) (node (node (lf 15503532199) (lf 819734305072136208) (lf 15503532199) (lf 15503532199)) (node (lf 112713432342661) (lf 1144008871808794668) (lf 112713432342661) (lf 112713432342661)) (node (lf 132506789388489) (lf 140746615652360) (lf 132506789388489) (lf 132506789388489)) (node (lf 3490145) (lf 828760199379959850) (lf 3490145) (lf 3490145)))) (node (node (node (lf 40133852274697) (lf 112163272884248) (lf 1071964475802632260) (lf 40133852274697)) (node (lf 12819243179) (lf 954868679756480536) (lf 12819243179) (lf 12819243179)) (node (lf 7583932489) (lf 9371873843126332932172) (lf 7583932489) (lf 7583932489)) (node (lf 132507192107241) (lf 1062953972912341004) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 26939175854089) (lf 1080963977066709046) (lf 26939175854089) (lf 26939175854089)) (node (lf 133053122240674) (lf 7600923336363444011038) (lf 133053122240674) (lf 133053122240674)) (node (lf 8120901657) (lf 116009617293350) (lf 8120901657) (lf 8120901657)) (node (lf 14093884496544365527102) (lf 1098968479770247204) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10551960982613777399830) (lf 819734300642705424) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8523341879) (lf 8855364989270316662824) (lf 8523341879) (lf 8523341879)) (node (lf 7047258149) (lf 140748226887688) (lf 7047258149) (lf 7047258149)) (node (lf 3326247) (lf 1153019372147982372) (lf 3326247) (lf 3326247))) (node (node (lf 57727649128485) (lf 9371846788543219826704) (lf 57727649128485) (lf 57727649128485)) (node (lf 13490512007) (lf 7822347328837284118582) (lf 13490512007) (lf 13490512007)) (node (lf 15906726091) (lf 140747017928716) (lf 15906726091) (lf 15906726091)) (node (lf 3162479) (lf 8707718980185845383210) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 1204359) (lf 3539327) (lf 1098975073886765104) (lf 1204359)) (node (lf 128104984289417) (lf 9372026932528314974224) (lf 128104984289417) (lf 128104984289417)) (node (lf 1044945627757707400) (lf 9371846814931498893376) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132507057823949) (lf 1062939679260966924) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 900812294115631236) (lf 878307491057238046) (lf 1099008059235991612) (lf 900812294115631236)) (node (lf 1071953479747289230) (lf 1080977167783411736) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 64327135043605) (lf 1008922872817385556) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315699) (lf 1062927584633257998) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013707411) (lf 1080969471201927232) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091763) (lf 927828392710619166) (lf 105015777091763) (lf 105015777091763)) (node (lf 1126021966727823514) (lf 122607492366386) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 17248821441) (lf 104465953980478) (lf 17248821441) (lf 17248821441))) (node (node (lf 123708011454609) (lf 711647914015047696) (lf 123708011454609) (lf 123708011454609)) (node (lf 175926223011888) (lf 8855301941074556616748) (lf 175926223011888) (lf 175926223011888)) (node (lf 7047274567) (lf 765686707470549000) (lf 7047274567) (lf 7047274567)) (node (lf 3350935) (lf 8781695104366632828964) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483200005) (lf 900799095143686160) (lf 1062950679075455026) (lf 2483200005)) (node (lf 59926672416811) (lf 864783491727163416) (lf 59926672416811) (lf 59926672416811)) (node (lf 5167947789) (lf 1008911877701107776) (lf 5167947789) (lf 5167947789)) (node (lf 140203907735787) (lf 801737494051029004) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 9887797121270329483268) (lf 1144021518340046878) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11216124826914660876304) (lf 7379454321087469649950) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 974919) (lf 122604673794056) (lf 974919) (lf 974919)) (node (lf 17114783927) (lf 6494019607249497178132) (lf 17114783927) (lf 17114783927))) (node (node (lf 10671546515) (lf 1080976073842098252) (lf 10671546515) (lf 10671546515)) (node (lf 9076653868811560468630) (lf 7822194198753371848744) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709958062240) (lf 17180647484) (lf 123709958062240) (lf 123709958062240)) (node (lf 3244301) (lf 140753327358060) (lf 3244301) (lf 3244301))) (node (node (lf 1026915284316102818) (lf 7600833256674315042832) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 581699) (lf 8265069181109560524844) (lf 581699) (lf 581699)) (node (lf 66528037642341) (lf 882806691161735176) (lf 66528037642341) (lf 66528037642341)) (node (lf 3391829) (lf 1062940778772791334) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11208302727) (lf 1144021517400522768) (lf 127555697705020) (lf 11208302727)) (node (lf 59927477723149) (lf 864791188308672536) (lf 59927477723149) (lf 59927477723149)) (node (lf 8781650092016033906830) (lf 8855392028460266979400) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974385) (lf 129754720993292) (lf 1974385) (lf 1974385))) (node (node (lf 10671480971) (lf 107213927415852) (lf 10671480971) (lf 10671480971)) (node (lf 106114751766673) (lf 774706005379743774) (lf 106114751766673) (lf 106114751766673)) (node (lf 1630359) (lf 950352990869733412) (lf 1630359) (lf 1630359)) (node (lf 17249034477) (lf 1062930883168141332) (lf 17249034477) (lf 17249034477))) (node (node (lf 1269907) (lf 123158389522528) (lf 1269907) (lf 1269907)) (node (lf 532541) (lf 9371810772940340330536) (lf 532541) (lf 532541)) (node (lf 1892515) (lf 828740405888663560) (lf 1892515) (lf 1892515)) (node (lf 3440927) (lf 8781415881189735350308) (lf 3440927) (lf 3440927))) (node (node (lf 15503646887) (lf 7600923328666862616592) (lf 15503646887) (lf 15503646887)) (node (lf 117111747289221) (lf 7822284278442500816950) (lf 117111747289221) (lf 117111747289221)) (node (lf 1080992019110461640) (lf 8707908112678497615880) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3309923) (lf 1153019372550635562) (lf 3309923) (lf 3309923)))) (node (node (node (lf 79791760533807327459983364) (lf 123156241842200) (lf 1099008063799459948) (lf 79791760533807327459983364)) (node (lf 11879637135) (lf 1144019866924613656) (lf 11879637135) (lf 11879637135)) (node (lf 7583932433) (lf 9371900864724097204300) (lf 7583932433) (lf 7583932433)) (node (lf 132507192074417) (lf 140750642249740) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1140957193) (lf 1144014371850010678) (lf 1140957193) (lf 1140957193)) (node (lf 4094058517) (lf 9371810767442782191646) (lf 4094058517) (lf 4094058517)) (node (lf 123159866671304) (lf 1004399485335765034) (lf 123159866671304) (lf 123159866671304)) (node (lf 141304358985967) (lf 140748629737510) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 88521357615247) (lf 927820693310210064) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115691372703) (lf 8855446054063609479208) (lf 106115691372703) (lf 106115691372703)) (node (lf 7852564549) (lf 828752500516749320) (lf 7852564549) (lf 7852564549)) (node (lf 3309867) (lf 1062950678135930916) (lf 3309867) (lf 3309867))) (node (node (lf 101716168335525) (lf 8855355968876922372112) (lf 101716168335525) (lf 101716168335525)) (node (lf 8486430125394151096454) (lf 8265096208204882935862) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040943787) (lf 81367887151116) (lf 16040943787) (lf 16040943787)) (node (lf 3252619) (lf 8707908131370195288106) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335435) (lf 107212047581200) (lf 1153025970023153712) (lf 1335435)) (node (lf 8560081976655523119240) (lf 819741997224149016) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1663051) (lf 8855355995265201438784) (lf 1663051) (lf 1663051)) (node (lf 132507057627309) (lf 91263491948556) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10403045515) (lf 918841536971112478) (lf 1153029269497610302) (lf 10403045515)) (node (lf 1450033) (lf 1080980466318344216) (lf 1450033) (lf 1450033)) (node (lf 102762974708232082422267924) (lf 1144030862041350228) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 66528306045013) (lf 738678309751390228) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 46730922074131) (lf 1144019869408149568) (lf 46730922074131) (lf 46730922074131)) (node (lf 105015777091751) (lf 954849990474891294) (lf 105015777091751) (lf 105015777091751)) (node (lf 794719) (lf 122608298688574) (lf 794719) (lf 794719)) (node (lf 3195139) (lf 134152767930484) (lf 3195139) (lf 3195139))) (node (node (lf 352291) (lf 7084306408210998558736) (lf 352291) (lf 352291)) (node (lf 141300197744817) (lf 7600959372857044434988) (lf 141300197744817) (lf 141300197744817)) (node (lf 16040927463) (lf 828759097586614280) (lf 16040927463) (lf 16040927463)) (node (lf 3522881) (lf 765703200144965670) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11074084997) (lf 927820693310562320) (lf 1044932977064640562) (lf 11074084997)) (node (lf 33538124898317) (lf 1008898681950502936) (lf 33538124898317) (lf 33538124898317)) (node (lf 129756131049668) (lf 1144019866925072448) (lf 129756131049668) (lf 129756131049668)) (node (lf 132507192058063) (lf 882802288551657484) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 9961376916589078724614) (lf 878307491728326696) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 12953460909) (lf 8264898036627138740254) (lf 12953460909) (lf 12953460909)) (node (lf 1777875) (lf 122606955347980) (lf 1777875) (lf 1777875)) (node (lf 1693419988264583256) (lf 792714902304587796) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12282159239) (lf 1008919579315667022) (lf 12282159239) (lf 12282159239)) (node (lf 12886417590) (lf 9371720700947792756776) (lf 12886417590) (lf 12886417590)) (node (lf 876645) (lf 639585914816921608) (lf 876645) (lf 876645)) (node (lf 3211535) (lf 6567788577942053109796) (lf 3211535) (lf 3211535))) (node (node (lf 1368103) (lf 774698308798349328) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 8855392013067104190508) (lf 1613893) (lf 1613893)) (node (lf 62129453998121) (lf 1098979473275912200) (lf 62129453998121) (lf 62129453998121)) (node (lf 3424599) (lf 6567833617236861780010) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13355835527) (lf 107213926793240) (lf 17181376572) (lf 13355835527)) (node (lf 130304007577765) (lf 954863182198259736) (lf 130304007577765) (lf 130304007577765)) (node (lf 5302231057) (lf 9371954905720602493000) (lf 5302231057) (lf 5302231057)) (node (lf 7584211049) (lf 104457765879820) (lf 7584211049) (lf 7584211049))) (node (node (lf 113810124955783) (lf 878307492667850806) (lf 113810124955783) (lf 113810124955783)) (node (lf 132504104607913) (lf 7527091324072197799966) (lf 132504104607913) (lf 132504104607913)) (node (lf 6510288981) (lf 122607895871524) (lf 6510288981) (lf 6510288981)) (node (lf 17181917428) (lf 1153055654958497812) (lf 17181917428) (lf 17181917428))) (node (node (lf 10805797013) (lf 131954482544752) (lf 10805797013) (lf 10805797013)) (node (lf 1564735) (lf 8855337967672552390696) (lf 1564735) (lf 1564735)) (node (lf 1990851) (lf 828743704423596040) (lf 1990851) (lf 1990851)) (node (lf 3195173) (lf 7010555471708161441828) (lf 3195173) (lf 3195173))) (node (node (lf 1384489) (lf 864770301345923088) (lf 1384489) (lf 1384489)) (node (lf 8412670170696942895236) (lf 7822320307239519846454) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1080992019110232232) (lf 87970459795468) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3228009) (lf 140749837778986) (lf 3228009) (lf 3228009)))) (node (node (node (lf 92918464454791) (lf 131954482479128) (lf 1044939574134423612) (lf 92918464454791)) (node (lf 16040468623) (lf 1008916274136809496) (lf 16040468623) (lf 16040468623)) (node (lf 7584096273) (lf 1080976068808933452) (lf 7584096273) (lf 7584096273)) (node (lf 141303419347121) (lf 792721504877281294) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 97316511015049) (lf 900825483422752832) (lf 97316511015049) (lf 97316511015049)) (node (lf 7852154901) (lf 8265042151815214858270) (lf 7852154901) (lf 7852154901)) (node (lf 679963) (lf 122606955495466) (lf 679963) (lf 679963)) (node (lf 9445881521099733975230) (lf 140748898172970) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8191210140627843104918) (lf 79172890460176) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 140200686117023) (lf 7084369473998944649260) (lf 140200686117023) (lf 140200686117023)) (node (lf 16443580645) (lf 8781388844198808289288) (lf 16443580645) (lf 16443580645)) (node (lf 3244337) (lf 882795691481989156) (lf 3244337) (lf 3244337))) (node (node (lf 97318121824393) (lf 8265069165716397735952) (lf 97318121824393) (lf 97318121824393)) (node (lf 4899512329) (lf 8855446061760190873654) (lf 4899512329) (lf 4899512329)) (node (lf 62129722712141) (lf 10737909772) (lf 62129722712141) (lf 62129722712141)) (node (lf 3449251) (lf 1153019372953288752) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 1062950678941237296) (lf 77978150488493595035746308)) (node (lf 97318121808009) (lf 8855391997673941401616) (lf 97318121808009) (lf 97318121808009)) (node (lf 110514274869385) (lf 1144014369366933558) (lf 110514274869385) (lf 110514274869385)) (node (lf 13429734148748914294828) (lf 792723697592205324) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 110512261111941) (lf 756694358199435294) (lf 1062957271447273532) (lf 110512261111941)) (node (lf 16040583339) (lf 954875276826345496) (lf 16040583339) (lf 16040583339)) (node (lf 696403) (lf 8855446074954330406990) (lf 696403) (lf 696403)) (node (lf 1153054011731837104) (lf 8707601871202370748430) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 96766755192968) (lf 927848738507571264) (lf 96766755192968) (lf 96766755192968)) (node (lf 1387172460931465236) (lf 7822338308443889827870) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 1826971) (lf 1071972721200316458) (lf 1826971) (lf 1826971)) (node (lf 17249067233) (lf 140749300826160) (lf 17249067233) (lf 17249067233))) (node (node (lf 12953329823) (lf 7084261372214724771856) (lf 12953329823) (lf 12953329823)) (node (lf 1144019871287656606) (lf 819749698234925100) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 15906676901) (lf 828753600028393480) (lf 15906676901) (lf 15906676901)) (node (lf 3359031) (lf 140748494700580) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1089541) (lf 878296495001272336) (lf 1153049059767681072) (lf 1089541)) (node (lf 11611234443) (lf 954849988058529816) (lf 11611234443) (lf 11611234443)) (node (lf 15772262603) (lf 8855365002464456196160) (lf 15772262603) (lf 15772262603)) (node (lf 8855504637150434525356) (lf 855777391849848844) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 909820593553129611) (lf 1008895937332641822) (lf 1153055657777070142) (lf 909820593553129611)) (node (lf 62126769446957) (lf 1144037459110920216) (lf 62126769446957) (lf 62126769446957)) (node (lf 1098997070630109380) (lf 116009886015530) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2023543) (lf 140748226986004) (lf 2023543) (lf 2023543))) (node (node (lf 14295408773) (lf 1080973874818842696) (lf 14295408773) (lf 14295408773)) (node (lf 105015642841239) (lf 1080950780041494558) (lf 105015642841239) (lf 105015642841239)) (node (lf 1827023) (lf 116011630624828) (lf 1827023) (lf 1827023)) (node (lf 3178761) (lf 134151156957244) (lf 3178761) (lf 3178761))) (node (node (lf 1466531) (lf 8855193839290336739344) (lf 1466531) (lf 1466531)) (node (lf 141300197630113) (lf 9371846803936382615596) (lf 141300197630113) (lf 141300197630113)) (node (lf 16040911015) (lf 828760197098258440) (lf 16040911015) (lf 16040911015)) (node (lf 3293509) (lf 8560090982201348735014) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1105927) (lf 1080943082922860560) (lf 8707718984583891894322) (lf 1105927)) (node (lf 59926672416805) (lf 864785690750451736) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449731087) (lf 918844283200045128) (lf 7449731087) (lf 7449731087)) (node (lf 140203773485263) (lf 101167015542796) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 113809185431691) (lf 864785697394393132) (lf 113809185431691) (lf 113809185431691)) (node (lf 16174686377) (lf 7084324430306089467934) (lf 16174686377) (lf 16174686377)) (node (lf 1728711) (lf 17181696012) (lf 1728711) (lf 1728711)) (node (lf 1040507) (lf 1153019371074240532) (lf 1040507) (lf 1040507))) (node (node (lf 10330573011789929414664) (lf 1008922877850550356) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4228358187) (lf 819747499211669544) (lf 4228358187) (lf 4228358187)) (node (lf 1925349) (lf 74770817318920) (lf 1925349) (lf 1925349)) (node (lf 3408153) (lf 6494019616045590200356) (lf 3408153) (lf 3408153))) (node (node (lf 10847144912192639614982) (lf 7822239221555506102288) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 97926681115943859833552900) (lf 9371954890327439704108) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 132506789404873) (lf 1062924286098374664) (lf 132506789404873) (lf 132506789404873)) (node (lf 3375457) (lf 8707655929791062081578) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13745036271623) (lf 109962102112280) (lf 1098982775032021054) (lf 13745036271623)) (node (lf 129753983303844) (lf 900825483422728216) (lf 129753983303844) (lf 129753983303844)) (node (lf 6510206993) (lf 8265069198701746569292) (lf 6510206993) (lf 6510206993)) (node (lf 7584194609) (lf 134148203708428) (lf 7584194609) (lf 7584194609))) (node (node (lf 9346855575561) (lf 954863187500105782) (lf 9346855575561) (lf 9346855575561)) (node (lf 450611) (lf 9371765731446508404766) (lf 450611) (lf 450611)) (node (lf 6510288921) (lf 140752454975524) (lf 6510288921) (lf 6510288921)) (node (lf 69826975227967) (lf 90170691387428) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1310868) (lf 711647907975200784) (lf 1310868) (lf 1310868)) (node (lf 69823350956087) (lf 918826691014000680) (lf 69823350956087) (lf 69823350956087)) (node (lf 7315726437) (lf 87970057519112) (lf 7315726437) (lf 7315726437)) (node (lf 3211559) (lf 801730897652367396) (lf 3211559) (lf 3211559))) (node (node (lf 57727649128487) (lf 8265042144118633463824) (lf 57727649128487) (lf 57727649128487)) (node (lf 4899528711) (lf 8265060179407863906358) (lf 4899528711) (lf 4899528711)) (node (lf 109412288176133265261412394) (lf 78069352218636) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3244397) (lf 1071950177185005610) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1335429) (lf 3408255) (lf 882802288551755824) (lf 1335429)) (node (lf 128104447385737) (lf 1008885489422041104) (lf 128104447385737) (lf 128104447385737)) (node (lf 128106595131529) (lf 8265042170506912530496) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726061) (lf 855774093314916364) (lf 15906726061) (lf 15906726061))) (node (node (lf 7379454313395251101828) (lf 819744752982736926) (lf 1071984262045827132) (lf 7379454313395251101828)) (node (lf 16040583311) (lf 1144026463994478616) (lf 16040583311) (lf 16040583311)) (node (lf 1990867) (lf 9372026966613175435342) (lf 1990867) (lf 1990867)) (node (lf 16443662515) (lf 101164599705614) (lf 16443662515) (lf 16443662515))) (node (node (lf 3422724115) (lf 1008913531800387648) (lf 3422724115) (lf 3422724115)) (node (lf 11437512784544503578646) (lf 9371864810638310735902) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2056395) (lf 116010288382000) (lf 2056395) (lf 2056395)) (node (lf 141304358772929) (lf 1098976176351641650) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 12953329809) (lf 7822131135164449013776) (lf 12953329809) (lf 12953329809)) (node (lf 175926223028284) (lf 7600923344060025405484) (lf 175926223028284) (lf 175926223028284)) (node (lf 1892455) (lf 1153012773199069192) (lf 1892455) (lf 1892455)) (node (lf 3522871) (lf 8560172045895129923620) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1409392645) (lf 864780748316999696) (lf 1153052358302613552) (lf 1409392645)) (node (lf 26941055131685) (lf 1144001175226662936) (lf 26941055131685) (lf 26941055131685)) (node (lf 8634004080183119200394) (lf 8855392024062220468288) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13503521126143666995278) (lf 1071950177184858124) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 81000834017446539126980612) (lf 89620801847326) (lf 1153052362060709992) (lf 81000834017446539126980612)) (node (lf 62125695639569) (lf 6346436652957855711262) (lf 62125695639569) (lf 62125695639569)) (node (lf 974937) (lf 1004399483054063624) (lf 974937) (lf 974937)) (node (lf 17114783987) (lf 7010501419716539875348) (lf 17114783987) (lf 17114783987))) (node (node (lf 1677910023) (lf 954875284275494988) (lf 1677910023) (lf 1677910023)) (node (lf 9076653869361651925142) (lf 7084324435803647606824) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1585320401457348696) (lf 130856849883196) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3326217) (lf 140750643003460) (lf 3326217) (lf 3326217))) (node (node (lf 95119098552453) (lf 7084324422609508073488) (lf 95119098552453) (lf 95119098552453)) (node (lf 1153027620231053472) (lf 918828890037256236) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1908841) (lf 1153019370268934152) (lf 1908841) (lf 1908841)) (node (lf 3211601) (lf 1044936279760633894) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4765048839) (lf 107212048367632) (lf 1153055656971763762) (lf 4765048839)) (node (lf 33538124849165) (lf 1080958476085461016) (lf 33538124849165) (lf 33538124849165)) (node (lf 999912930287337614) (lf 8855365006862502707272) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040911055) (lf 104465953177612) (lf 16040911055) (lf 16040911055))) (node (node (lf 10671497359) (lf 1008913530458210348) (lf 10671497359) (lf 10671497359)) (node (lf 106114751766697) (lf 7822194193255813709854) (lf 106114751766697) (lf 106114751766697)) (node (lf 2023647) (lf 950352989795991572) (lf 2023647) (lf 2023647)) (node (lf 17114816755) (lf 1098979474081218580) (lf 17114816755) (lf 17114816755))) (node (node (lf 2080595987) (lf 1080987066810892384) (lf 2080595987) (lf 2080595987)) (node (lf 11585104751533025017882) (lf 7600923341861002149928) (lf 11585104751533025017882) (lf 11585104751533025017882)) (node (lf 1925351) (lf 140746615259144) (lf 1925351) (lf 1925351)) (node (lf 3522841) (lf 7010528450110397169700) (lf 3522841) (lf 3522841))) (node (node (lf 100616656707719) (lf 9371765723749927010320) (lf 100616656707719) (lf 100616656707719)) (node (lf 125908377215173) (lf 7379562420672666271798) (lf 125908377215173) (lf 125908377215173)) (node (lf 132506789388457) (lf 1153025967338799112) (lf 132506789388457) (lf 132506789388457)) (node (lf 3514795) (lf 801734196187250730) (lf 3514795) (lf 3514795)))) (node (node (node (lf 40134926016521) (lf 113262784528408) (lf 140750643200068) (lf 40134926016521)) (node (lf 11879669903) (lf 1008911876090232856) (lf 11879669903) (lf 11879669903)) (node (lf 5167980561) (lf 8265096220299510841420) (lf 5167980561) (lf 5167980561)) (node (lf 141303419363565) (lf 1071961172301299724) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1140973577) (lf 1080971125167358006) (lf 1140973577) (lf 1140973577)) (node (lf 1089971177395601554) (lf 7822284265248361283614) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 15101272277) (lf 122606687060006) (lf 15101272277) (lf 15101272277)) (node (lf 14093884494345342271550) (lf 140748495519780) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 10551960982613777399822) (lf 864770297587499024) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8523341855) (lf 927833890268758056) (lf 8523341855) (lf 8523341855)) (node (lf 7852630117) (lf 6125057697579801018376) (lf 7852630117) (lf 7852630117)) (node (lf 3162411) (lf 101166076100644) (lf 3162411) (lf 3162411))) (node (node (lf 57727112224777) (lf 7600977371862391160848) (lf 57727112224777) (lf 57727112224777)) (node (lf 15503843527) (lf 8265069186607118663734) (lf 15503843527) (lf 15503843527)) (node (lf 15906726059) (lf 765693303332175884) (lf 15906726059) (lf 15906726059)) (node (lf 3342703) (lf 1153025969620500522) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1335431) (lf 89619861889040) (lf 140749300006960) (lf 1335431)) (node (lf 128105521160329) (lf 1143993478646005776) (lf 128105521160329) (lf 128105521160329)) (node (lf 8560262138234951729288) (lf 7600977398250670227520) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132507057823917) (lf 1071946878649925644) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1006739467) (lf 900809546275553310) (lf 140753326932028) (lf 1006739467)) (node (lf 1071961176731369614) (lf 113257751363608) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 102762974726248130400632900) (lf 9371954912317672259668) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9224480056519836713138) (lf 140747018305550) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013723795) (lf 1080971125838446656) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957927) (lf 9371873817837565493278) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510321749) (lf 1099000916571226162) (lf 6510321749) (lf 6510321749)) (node (lf 141303419248833) (lf 127555698163816) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1008911880453079184) (lf 9371657637358869921808) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 106115691389105) (lf 864785694508711980) (lf 106115691389105) (lf 106115691389105)) (node (lf 7047274535) (lf 7231889363602151653384) (lf 7047274535) (lf 7047274535)) (node (lf 3375425) (lf 8781713118765142343716) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630683653) (lf 918823943845543952) (lf 1098979476094484530) (lf 4630683653)) (node (lf 33538124898341) (lf 900812289282998296) (lf 33538124898341) (lf 33538124898341)) (node (lf 7315496973) (lf 9371954901322555981888) (lf 7315496973) (lf 7315496973)) (node (lf 132507192090831) (lf 101166881308684) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1171471) (lf 774711505823563816) (lf 1171471) (lf 1171471)) (node (lf 11216124835161333661712) (lf 7527028273677414498334) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 581655) (lf 116009482878988) (lf 581655) (lf 581655)) (node (lf 16577781943) (lf 828755799856988180) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159251) (lf 112163273244748) (lf 12282159251) (lf 12282159251)) (node (lf 106115288719529) (lf 8264916056523206393896) (lf 106115288719529) (lf 106115288719529)) (node (lf 1153045214564909216) (lf 17181696060) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3293453) (lf 140753461575790) (lf 3293453) (lf 3293453))) (node (node (lf 8412490009117514285188) (lf 7822194185559232315408) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1614019) (lf 8855364991469339918380) (lf 1614019) (lf 1614019)) (node (lf 66527500738633) (lf 1044936277747367944) (lf 66527500738633) (lf 66527500738633)) (node (lf 3490133) (lf 140748628918310) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13355786375) (lf 89620801110040) (lf 129754720993340) (lf 13355786375)) (node (lf 97318390292645) (lf 900819985864507416) (lf 97318390292645) (lf 97318390292645)) (node (lf 5302231113) (lf 9371900862525073948744) (lf 5302231113) (lf 5302231113)) (node (lf 62129856946281) (lf 130854232637452) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 113810124955787) (lf 1144008874291871788) (lf 113810124955787) (lf 113810124955787)) (node (lf 132504104607917) (lf 9371720695450234617886) (lf 132504104607917) (lf 132504104607917)) (node (lf 2023575) (lf 950356289404665892) (lf 2023575) (lf 2023575)) (node (lf 16846332141) (lf 1098959680723976212) (lf 16846332141) (lf 16846332141))) (node (node (lf 1269899) (lf 1144037461594194016) (lf 1269899) (lf 1269899)) (node (lf 4362575917) (lf 7527172394363048755240) (lf 4362575917) (lf 4362575917)) (node (lf 1990891) (lf 639585917903945736) (lf 1990891) (lf 1990891)) (node (lf 3490079) (lf 1153014974101405732) (lf 3490079) (lf 3490079))) (node (node (lf 15503515783) (lf 7822284257551779889168) (lf 15503515783) (lf 15503515783)) (node (lf 8412670172896167502018) (lf 8265006136212335362102) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1080992019110461608) (lf 8781695088973470040072) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3342691) (lf 101166478753834) (lf 3342691) (lf 3342691)))) (node (node (node (lf 79791760605864921497911300) (lf 123151745310744) (lf 140753327554668) (lf 79791760605864921497911300)) (node (lf 16040468647) (lf 918844280247222296) (lf 16040468647) (lf 16040468647)) (node (lf 7584096329) (lf 8855446073854818779212) (lf 7584096329) (lf 7584096329)) (node (lf 141303419363505) (lf 1062977062656868364) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 3288473613) (lf 1144021519950659638) (lf 3288473613) (lf 3288473613)) (node (lf 7852236851) (lf 7527172388865490616350) (lf 7852236851) (lf 7852236851)) (node (lf 1007709) (lf 950357389318963242) (lf 1007709) (lf 1007709)) (node (lf 141304358953151) (lf 792727003643379754) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 88521357582479) (lf 954842291477086224) (lf 88521357582479) (lf 88521357582479)) (node (lf 140200686117047) (lf 1008898683561574440) (lf 140200686117047) (lf 140200686117047)) (node (lf 7852564517) (lf 738665109706276872) (lf 7852564517) (lf 7852564517)) (node (lf 3326251) (lf 1098979475154960420) (lf 3326251) (lf 3326251))) (node (node (lf 92919941079177) (lf 918813496874467344) (lf 92919941079177) (lf 92919941079177)) (node (lf 1646665) (lf 8855392018564662329398) (lf 1646665) (lf 1646665)) (node (lf 15772246187) (lf 90170691190796) (lf 15772246187) (lf 15772246187)) (node (lf 3375481) (lf 1153051258388316202) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1597579) (lf 734173610343907344) (lf 8707746005082144538672) (lf 1597579)) (node (lf 8560118009301034123400) (lf 864777994168942616) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 5302231115) (lf 918839885153534016) (lf 5302231115) (lf 5302231115)) (node (lf 15906676941) (lf 792726996127137804) (lf 15906676941) (lf 15906676941))) (node (node (lf 11476787339) (lf 927831144039825438) (lf 9003056047545201262654) (lf 11476787339)) (node (lf 35737416605737) (lf 116556286296088) (lf 35737416605737) (lf 35737416605737)) (node (lf 134704738771141) (lf 1080987063925211232) (lf 134704738771141) (lf 134704738771141)) (node (lf 8121131093) (lf 801728704534691860) (lf 8121131093) (lf 8121131093))) (node (node (lf 1677893637) (lf 1144021520621748288) (lf 1677893637) (lf 1677893637)) (node (lf 105015777091735) (lf 9371900839435329765406) (lf 105015777091735) (lf 105015777091735)) (node (lf 778319) (lf 127555697705043) (lf 778319) (lf 778319)) (node (lf 3252619) (lf 17181376672) (lf 3252619) (lf 3252619))) (node (node (lf 417827) (lf 7379454313390888255504) (lf 417827) (lf 417827)) (node (lf 141300197744801) (lf 7822320301741961707564) (lf 141300197744801) (lf 141300197744801)) (node (lf 16577798375) (lf 792708305234821128) (lf 16577798375) (lf 16577798375)) (node (lf 3547567) (lf 828759099599880230) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221568645) (lf 954852740864573456) (lf 1062947375842558002) (lf 13221568645)) (node (lf 59927477723179) (lf 1080956277062172696) (lf 59927477723179) (lf 59927477723179)) (node (lf 13758972100) (lf 7600977402648716738632) (lf 13758972100) (lf 13758972100)) (node (lf 16175194343) (lf 1044931877552914444) (lf 16175194343) (lf 16175194343))) (node (node (lf 9961593089371192508422) (lf 1008913530189774888) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 11879686289) (lf 8855193846986918133790) (lf 11879686289) (lf 11879686289)) (node (lf 1827033) (lf 116010288283660) (lf 1827033) (lf 1827033)) (node (lf 13872496543863466164312) (lf 828760197903564820) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 819742003734659206) (lf 113260637388878) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12416630952) (lf 7084369471799921393704) (lf 12416630952) (lf 12416630952)) (node (lf 876647) (lf 87970057125896) (lf 876647) (lf 876647)) (node (lf 3244303) (lf 828753601907441700) (lf 3244303) (lf 3244303))) (node (node (lf 10846928731713944436742) (lf 9371720687753653223440) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 46734412161093) (lf 954857687056285740) (lf 46734412161093) (lf 46734412161093)) (node (lf 66527500509225) (lf 140749837500424) (lf 66527500509225) (lf 66527500509225)) (node (lf 3490135) (lf 828759099868315690) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11208417415) (lf 100066497314840) (lf 882809992917844030) (lf 11208417415)) (node (lf 96768634470564) (lf 1008906378532012056) (lf 96768634470564) (lf 96768634470564)) (node (lf 6510207049) (lf 1080973869785677896) (lf 6510207049) (lf 6510207049)) (node (lf 62129856913457) (lf 107756703416332) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 13892706439) (lf 900827140072210486) (lf 13892706439) (lf 13892706439)) (node (lf 132503030800529) (lf 7822239229252087496734) (lf 132503030800529) (lf 132503030800529)) (node (lf 5973385289) (lf 116009483075620) (lf 5973385289) (lf 5973385289)) (node (lf 17181917420) (lf 765702107344224292) (lf 17181917420) (lf 17181917420))) (node (node (lf 10738679956) (lf 1144046257687216240) (lf 10738679956) (lf 10738679956)) (node (lf 4362592311) (lf 900812292504485928) (lf 4362592311) (lf 4362592311)) (node (lf 1990819) (lf 738678308946083848) (lf 1990819) (lf 1990819)) (node (lf 3227941) (lf 8560081973902582349860) (lf 3227941) (lf 3227941))) (node (node (lf 26940786663461) (lf 9371810759746200797200) (lf 26940786663461) (lf 26940786663461)) (node (lf 8412670172895966150788) (lf 8265042165009354391606) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1080992018976014504) (lf 738668406630367244) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3309929) (lf 855777391849996330) (lf 3309929) (lf 3309929)))) (node (node (node (lf 110510650499207) (lf 10939727896) (lf 1062953972912341052) (lf 110510650499207)) (node (lf 12819194023) (lf 1080973869248479256) (lf 12819194023) (lf 12819194023)) (node (lf 12396716463577138528272) (lf 9372026965513663807564) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 141303419314353) (lf 101165808336910) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 97317584773263) (lf 900827140743299136) (lf 97317584773263) (lf 97317584773263)) (node (lf 4093943829) (lf 8855337962174994251806) (lf 4093943829) (lf 4093943829)) (node (lf 1007643) (lf 950363986388828202) (lf 1007643) (lf 1007643)) (node (lf 9445881521099197104318) (lf 101166882226224) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 8191210140627843104910) (lf 1143993478645219344) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819292319) (lf 7379517379178834346028) (lf 12819292319) (lf 12819292319)) (node (lf 15638241477) (lf 9002749773083725561864) (lf 15638241477) (lf 15638241477)) (node (lf 3309873) (lf 1044925280483246116) (lf 3309873) (lf 3309873))) (node (node (lf 128104984289447) (lf 8855364976076177129488) (lf 128104984289447) (lf 128104984289447)) (node (lf 57729259970569) (lf 1008906380142968886) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129722466349) (lf 104464342564876) (lf 62129722466349) (lf 62129722466349)) (node (lf 3473785) (lf 101166881407024) (lf 3473785) (lf 3473785)))))))
set_option maxRecDepth 524288 in
private def p36860 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b72918d231216d49163e7881323ad490e06990f0a3eb1e5c3cd880d0f9e1d443e691f502d949068ea812d0fa205b43acc79f0eb148fe28986dca47b0c047b6523b8eaa48e6187878b8ffa1e2a91bc7cb246b1ff43a451bb871e1b1c0a88797101a46ea919c6c7242a48c686c91d6a36346c40b6522f8f2e1e6c40687cf0ea21f340b6922d89f214ba8e8c36723a2476a8d6d1ad101548ae3a291d9028948a6320844ca44f14a41be817d0a261bf2912c13106d64882911c52906fa42ea8f5d1eb0ea14886273851d02a247fc0b6521f8da21b3c2b1521d891e1b3c34b51c18eae47041c8521b891612aa90cc3c9094d485e212843ea42b04cc8e4521380ca0522908c13b23f5483e25581190289483624584a6a4171b2436e52098f9e1f32903c5290d9247ba902c1910a6d480e2f4866d2335480608a82eaa3ff437c0a251fd825a47228fdc185217502561f684d88127024c0048094a3f31b2429483850df945de2ce857b22ed47de1588643167147d6258852ea3e70b9c82151f18c9219342b151ef8c861bea3a3c517090e04b427385230e8d47b636486fc8c770b9c81d46358c6a18ec2b151e98a4247a28f5c80d0f8d46ee29091ba86eb14ac1ba813b02f947a629787c7101a46ee3a8880b23752b0609c8ac0a37f138c24391be8f1f1e7c3c751e7a17a47961c791e38f9a47063e7879a8f6b47043da51e18f8e477e406880aa3bb186436f51db8a421ab41b386eaa3b304640b051d78a421ab41b886eaa3ab139c29751d38dd64746405880d0f2e0e3a8e7c5250a6d47361f48418a397138c8e1c4870a2e470a8e4c52306c205440b6474789361ed440487530e8e05ac0778142a387048c8e151c785ce0c1a8e2c48709ba470e24d90f7a1ee42f28e0c809101d46fe24d8145237b1ed44048746a37705b425c86eaa373167437d51b78f9e1d5a8dac6bd23671f343e78800a3630e3c8d7c751235b20343cb51278a4a449a0d6c039035946ae27884a8a3530f2425451a789da05223b2c0770eca201439351a58d6a1bf2030c1a30b5601828d1c7050e01446e2ab855b22354686400919f8f9e1d328cec57f2202176a8cdc57b0c4d46660518514a32f19ec2bd85a303fe175a3f5c1a70fd546562f2918ea327016426c51918982130c886518f813608921e3c3b308720f1a8c6c1a70d1e0bba3d3c7c50f4d462e8af875aa31315243135187834e1524177518587d610628c1c59f0ac546061f68024a2ff0264059517d812e03a4055517b89e213628bcc57b0bad45de33685d880c301840ed50fb808643ea3eec7f50fb91cce4038732a2eb20343fb51738ee61c7c892471b8e36001a38ec71d000d45c63fa87e6a2df0ecc2ba8495078d42d60d090b48e9f10ec28a47258e4a1d3a8b6c50f088106e60d08581037145ae2c39169834206e28b3c05d09b10f7e1db83dea2cb1ccc403877aa2c7162c8b0c1a1036944ae0d0912a8fd7045489a47238e461faa8afc8050ec945760d080450b1a06e23b4c59d0bad1c7e38f87688faf150c39187d6a2b717ac2f685148d2b1a5437051598eca20143bc41d98ac600940ec8563004a1adc8abc13d066545563bc82b4a2a71d9c3b8c8070ee106ee0d081baa2a31dbc398514f876e01142c683daa29b1be438c514b876e01142c683dc8383066c0e05149834216040da476f900a1dba8a3c4c5066545162148440a28743e40b251418c0a44fe059913d8fd21cde3e28736a27713c425551398e6a44de3fa87a4a26b1a3c1785133834206ca898c1a1008a16340db512f8fce1d7e3fa875ea25b17dc052822aa257162c34782f1001a06ea894c6010ede20143f2512789de14d2892c19d009a070a891c80d0ea144862c286daa23f12ec3aa87fd0f79446634786a4a22f447c88c911708da115c4ff511fa23e445c4f4845b13c5447e88f8c4508ba313a88fc47508d230fa88ec1a722370554178511988f611bc2318c68a22f27bc4fa846113c144560258597038516f659d85bd1749444e0ab80a50a29444635486c10726443e3fd87fd0f31443629285310df6143c22645df8bbe2ad458085bb15fd442e29284f30a692b0606491048bbf177c56085b9157d177e2de85bf164d17762ef85450bb94426292848b09de1362883c1e703be35ea877c52521dd44160a9817aa207149c87651018816101426c5071a20219a43339070a20340143319006a1ff17c432950fd89b2145434885630da21ae220dc1590306056e0ad8024882b106c2608414a1f70edc252858907bd17ce0d0858d037517c62f985f10a2943e60aa8157004943de3e485c590121ed22e1c5c50a76170a87ac15b014d43ce2168454896712e425986eaa1e3149c1f490ef884a113a876c3e908a543ae1f48525089d43a62928532a1cf109421e50e58d2a0bc2871c52309da04b40b890e18292437e3a8880d0e89437629181510d8e05bc86dc6eb21b31d5c3e78812a1af1adc2b147af8f46201c3d74159826a05640c150d58362174410d50d38afa1752868c355071d433e306861f0ac5433630786210ac5432e1af90c985ce0c3a863c123028d43161738355060d430e27686bca1830d9485b50bf8cba196484650bd8a3a137428b852ea177054c0be50b988e211cc50950b7826605b285ac041037542ce0cc81ac9c233844018802b1a95384670880291af1) (ReplayFast.packedGroup 6 0x202c37552a58a52190c95251ef8a5247ba958d1b30d814abe363852106da1ab437551e9a3d212c42578b3aa21b190488652ad8a4a062c29c52ab8a52190437d84d301a6114a954c4e50d8e0dbc8f452a78d561b028d2c52b07064692952c3850dfd43b629580e121d912662438498a547129c8d183cf0c4d4a868fb8394a53f1a7c8df529d80de3692935c52324d51d4629183930f2e1e6440687fd0ea21fec0b6929b89721b0294cc5e924454a5e2dd85bf174549161f18b8e946311c423b8465171a2e2c8788b8e8e430da43548523025a13b45189244800f001c3e28720a483148c92052958af6158a949c12d028948a60358148a16f148c1b890b69b1b0fa491447b78f9e1eda0a5c7570126052c6d24d7d9bae35f40f18d8c829701ac0378a488283052c2588140a4331c4493a47f1a3be1fc259ac529166947de0a291b1a46a1e628d1c48b24312cf624591a896731f443ce8394966b1c1432186fe9667186436d4b2f83c23672557c3cf094d28c640687970fee1d141c986c103e205224ccc6190dc122de29191b08eaf2ccc59a8193116e1d5c59e86b51666149459a8b2f03120644557899914620d8409691c90ea220343cb839323ee0ac459c838123454a461b0812d235f0e3c8d791c88eaf2ccc59a81930ead436e1b78b3b8a42436a196c4ed06591d5e59d86a90a422ccc59a8b2f0d8e0d8c37588130f9e1d5c0c48aaf23fa28c28e9d22d0d792cde29091d296672ccc45b8b37167a492e1bb924a966f2cdc599851d166a2cec3548187155e28c409686c706de054486d52898e260b2c1d55283884a1452599cb3725124a0c45b86b50a521b2438186fd0e0a2ccc59c528f86860cca599c65108ca2cca941cb3b166e2cbc28e8b3d0d521b1c1b19282a51b1094930527d8fee1d1493e528b89ca42f434f91b4a51322dc944838116794a261ae8b3b166e2cbc943c51d0d521b1c941d27b0dd549163a8880b02da13fc3754b35966a22dc1ba8aaf248a1c54518812d2506492c59e928586de3cb2941cb35116e0dd455781510a462cec1ae837702da2cf43ab86a90d8e1f3c40986ea865b05148d086bc86570cac26b832ca4c704b48df5245966a22dc1ba8aaf02a22cdc28e8b3b248a28c4096924b167a1aa41b786c721b7436c0b6524b8d6a47b2922cb3506e622da8f6c5290e1247b259aca31167613b49258aaf025a2cbc8e48751101a1d140a29263248a13bc0918b34a48b492c5578a31025a2cbc8e487570f9e204c1b0852324c6149459d92572489492e9318525249622da931cb37165e498c5578a31025a0d8491092818232059a931cb2f0a3a22dc295813b21760d74931927b901620343cb90d0a4df1aa41b191d2a4d705b4934d1af0725498e45b8b3b06ba0e0c922cb3d0d52498a916c5c50ff144ee38982e107612cc634f86bc965b122c89d48b9861e0d3c3c4879390121e4a3c3c80d0f0d22de5988b3b165a1aac45b88b9248a064c0c3818f166e2abc4cc8a3109ca04cc9168b3d0a521c2436486dd0dbe1a642c190c324d20d7437e86ff24631924911522d966249140c98b37031e26649188713245948c659d8b2d0d562cc49228a3103262cdc0c38aaf031e2664272813306e249a486186990a3a1b743628151246149a628e87f7100220343e787510e9a05c40778148a48b2cc49228b370e2a0cfc78f52459662491459e87090d9248545578b31165a0dac1bd8f2ca48b2cec272851d165a499c557813306e249140b081191462051493d8744a48b2cb41b8814d216e1d5c3639244a4cb1af48bad1750f0d48ce8ef87f68f7720343dd84baa4471abc3598562a42b061c294922306fa135c37e4b31965a2cbc9348b3103122abc9358b2d165e49a45988189155e0d941a08a3116761aac83492150ea220343fb90c30d324992749c38720d12cc65968b37146204c459d84e50a3a2cbc3558e9316622abc1b2922f072648cc3828b3924de20343a89214a4df13949375233a4662cba93fc7cd0f961f3c3fe88010e9249f6861830302892cc6934818513323a4c5988b3d0e0a48b623e8b3896632cb45979269146206144cc8b31101a202c36391da966304c459d84e50d561fdc3a287c72186469c0a290bd0d3201b408c8b35243613c45984e93965a28c41a08b3b09ca147459786ab1d262abc1b2906924ca1a6486187f70ff620343fe87510f9648b485b52658dba1b241c34e93965a28c4098834124d22cec59786ab030a26641af906902f20e147498b3d24ca202c40687970e8a0e4c07691a6a4f720343a8880b216e49e627f91d6a4ef1a6435e52718ff614643fe9270a4eb1494939c4f30a6549a61a08f1f24d21c4459d8b3922162cc42ee85b91e2d49a69348b36a4e31f2c297526b8e0e48ce9198b3ca4d32cb45979267155e0d9459d85230266139491783930d5649a49358b3d0e0a2ce40b1814d21821d44406926f8fee19a4360526d85e63b92935d23316591e7e28b869f23891e763cf879ca4cb1474932526986763c7a933c15302c549961ae92638d8e1baa930c6190881497e0368148a4bb1aac864525b8a3a1aac363836d0dd6478429752598e2a14da92bc7070a6d495627485b90d81494e29281892495431e03690c686eb054c1ba5251891e1452927c5a30bb1493687c8162a49704ec1bf90baa493035401252478d96)) (q (ReplayFast.packedGroup 6 0x149490247e18336463a1e3c571078d1f560f291068f9f07a488a416f8a4605ba0dfc19b037d070e0cd81c2838f066c0e34225833a08921e1c3b307850f161d983c487830ecc1e0449d890e127224dc4870935125e24384968dd7148437541738a4605ca0b5c52302d505c629181708ddb148437646e98a421ba2378c5210de1112628f84488a031f3c28047bf8f9e1efa395c7f50e551f0640387c08e3b201c38e47a3900e1e8a3aec8070eb912ee3fe84ba8fa71ff43fd45e79012179a3dec8090f791e0e40487828f2320343c847958f2a1fba3e2c7950fc11ea63ca87a88f671f143d947418f8a1d02396c7c50e591c6e402871a8f8720143f6473b900a1cea2f3c7e30bcd150e3ea85428f831f4c2a145018f8614023dec7c10a0112ee3de84ba8f7f1efc25d52e18d52436e363815121b54b362cb81c583360712956c13302db148c0b6527380360bc292cc68f022e0c6417751a389e2468a377c5210ddd495e35590c2a183148c8604d238a52348a90ec711255948060d39200a357122c8d551958a52495a8b7c52524b144d601b916ea25b06748ca4ac18a562b02882c52b220944662c59118a21b069c89a50f38a4e43ca872c1a721c90f5e1db83d687bb0edc1ee4697891e1a5a0dbc1a1036d076e0d181da8a73149429c44ad891612b2254c48b095110be1dd842e87b30edc1ec43db876e0f6a227c527089d0fd61dc83f48457069411544518a4e1142226c5270899114e293845288ab149c22a47038a521c0a37dc5290df51bfe29486fe85e3069c17842ef834e0bba175c1a705d50bb60d382ec830314ac0c050bb8a5642ea0bdc52b02f505f6295817c82ff14ac0bf46fd8a521bf2380c5290e010dd60c383749ad71abc90e4749834a44b20acc52b02b106ce3a48b948297052c0d945338a4a1094966414b948e1d5c5cb814b0a6a26bc035921901261c446b687110a6a26bc90c8b8b0a4a0624563812d25a214cc35386a90982118c5cc910d171d14d629281910e2214e20a5c5250eae2e5429a874d135e0b8c157927302951d3629281910a7114d65cb8757172a16ec5238d6b135e0b8c03582af0a6a024c2ee8da08a6b13b429284f325be20043e7874d0a6a483e0c4920f02914b7e36086a90e0e2e6296dc0d321dd35ae52387570322442c5c580710bba2e5c5ca85bb1ad61e94260846d08c22e345c790ef242e033401f8090a44304ec1bf81838a56060a908c517237d483e0968ac6a3f714ac09d837f23f5475629591faa35341e47bc830120b928c6096880b824605123e6c3eb09b11d262328a3101a62e3a297c03b0122005409444ab884a1102253c12d244106ce1a181b2880748cc35e41b58a520e0c90841b3972606cc25f84c3098a06d4523875717162e5c25391d50956100c5cc44ab8d921bec320845f171d129e523875717162e5c2018b990e0a11dc5ca44038b7e139c28e86a90d824b443fb87fb025a20343fe8ac710161f2c29784f708f21bac4d7835d23f506d65cb8b93036a13c45c88517094e291a0dac4f117222e4c3ab8a47172e139c85e87cd0f9e20043d58b990e0a2e542dd92de8367291c5c9840303661d5c5cb88c723522e4455781b509562e542dd848b09ce4b6c3e687cb0f9e1ff44008749241d4b6e273851d0a5e14645c683c9234646e636c844489571c145cc86a909ce14742558119237214bc28c8b8d0c3249c61e48444a3731f343e587cf0ffa20043a486c1028a0504096806b03de2b1c4d781851dc946a65238b93080606cc5cb91a9172e1d5c5ca85bb0a2e139c28e92e10a5d46a63828b990d524a2c5c94fb18aa2175a0d9c757172e231c96d8b91155e06d40d98b950b7641cc7bc85d70b463ec40f081df1b7e402c17180fd14612abe24586a3155d348e35991b883674b6c5c884e7118e348c5cc86a90956049c09281b320ba4b8c7bc86cb05e60bc481c44ab8d52122c28e91a924e212aa971c51d0dba4774938c699171a49c435e4d239a46231c46486c925c61bec36486dd0dbe1a8c96b52e38d92231c46486dd0c6b1a8c3508634a5c31f343e7880125bf1a7c36152dd82464a7a96dc517094f129c5cc87ab8d524a2a253c6c902461a7c8df87ab025a2df48d28ac688071d5c5238b9717262e2c2df84a708062e4296cc12702bd129e5c58b97148e1d5c25390bca5af182491151d5972e1d5c5c585bf0bba41ca8b8c52707d213623f9c3051edd1eae09891be8f4b149429a474ba2e21e9225bc5810bb112d628e91d5094f1f343e587cf0ffa20043a4929a8807122c03884ed096e12e425a81490e961d343f987cf0f56200420186c3077a1a6425340c9a45a1afa061c0c30192009294dc4ed00e216fc94d52d5882a104c2be85a10bad4b4e28e852e8fff135420c44b7891613b42df92d10d8212dc3ff88010fe61f3c3d5874d080605041de811909514b4627680710b7e4b3e0a491a10d814b36322844ca41f1b0436184b90d32483a965c523025a05b28d6d1ad07254b2608c921a8ea312c43a852c78f2e0e42962c6cd0d96158a961c5130dc14b0691b8140a57f0ce482e52b98c264ae295ec4eb02914aee3a487fd0f320e3a94dd29b02914ae63048562a1db1914876526f8a4249ba903c705240d4ade22b8baa966b1b241c28b34a4df1b1c93745378a4a1c4429b52b58d821fdc959c80d0a42) (q (ReplayFast.packedGroup 6 0x4d8e3228688972f1ad49cf464b82964d8c0c38b972496192c526936d95a2470e5e387471789192e9258187271e492c0c3864b159e2f045df8747825a4b82325c64b24961d1c9b887ab26d91d1e925874723d604b49c891c28e8f2f34091869f02a21d1a9d1d0e1135d4dbe1b99288972f061c9b193a3172e29345688b83178e04b41b88bc5274e26ba5cbc187172e292c50d8a45275a294a5cbc18726de2b3c5c08bc1025a1ab45cb536f8a2e4ec49b8936f0fe64db29d8c12d1017202c85e53af8d321f4c92b53ada17a4eae85b87c6a75311cc23c8b9aa74f1d549d2c78b24b94e8e90587090d921b7c2c186a50abe15749c153a1866e0b741d5539f8c861c029cec35d07554e6e320844ca3d747ac85e5399a2464cc29cbc4d703054e5603685b924b54e4e0e98024a6cf0dac0a887c722464ab2325d3670c95202e3e5923510154e46354931ea71f292c5298a1b271b145c8f4c15106de1b1c8f4538b8d521af28e1cbcd135e4dc2325d1c30c954e262dd8756a70f172c2e88562a6cf192c34f9366a70b072c10c538386f64a6690586c90e121b7c2c191ed25321bfa905c70924154e062c186a4a6ff448c4d7537d8b064dee2f48562a36746cc92b537984fa11329bbc00b22854dd6035934b1002467c0a45373a2720f0a9b8c18715a94dbe0c38ac4a6db061c56b536b85860eaa9b4d137078526be0a889aea6cf063c4de536586e60eaa805c1eb20154d8e9b18a4b09ce2eea9b1c4e309ba29329b0c7a90ec5192e0c789b68c8f192c3238562a6bf16141ed535d82662e5a064c0c9092d4d6e3e986c0a6b31efc40053578d5a12ec40853558b120f5a401c75910054d4e4009351a4124b4a9a7c4d308314d361f4844ca69716ec36152d78c264b5a9a4c6190d154d1e2888440a68b16241ee5343817205ba9a0c0cd00494cfe02183dca67b0f742c28440a677060c99cc0d501b6009298ac42526294cde92286e0a5cf02dc97353358b1a0f7a999c14d02c94cc61b5815125594cbe1b5925c972b17a4313453389a611520d9c6c90e0a4ca20bec38302f9052e29981b3260e052a5c9c50f0dc12e2e8e9849a836706cc5ca49af86de4b2a0d9c533036626bc23e847b1726442c5c5530382a604ec1bf817ca5f74bec24d52e58276441296fc13b0d6a0e0c19752458a1e110a907c13124b907460e886b70b59463e01f808c97331ad41c18702972f05449814a478d52291a04ac05901292e469628514971b171434f849696fb0514563c4b90d79291e31686e88a67052c96f8711263a2e442998b8d0a3648645c583bf0366291c4d7806d172e13b40c48ac7025a463c9724533829606240a592df0e224c745c8848721d2130452381b3135e48645c5806d172e13b45638523025a2df45cc86a90a66483a5beca4702964b7c5cb9219171606cc4d7806d0e224c745c8848721d21304563924516fa130c3649326a65b46f40a05325884e158a991d0cf084e10f296fcb9525be06cc4d78475171949e627f86eaa16f448c8ef9279216d4b7e0a58189158e2e545238b9709da06cc4d79325171601b42dc925b16fa4cac5cc932317224c7496f91a1241d4cae38386c926531ad4993c3810df94c960a58189158e49d499291b917214c965cb92750e0e2e64991c6a9148e4c86096931f8d3e048c196531d89de43a298dc56325b710ac31b844ca48b13b409685230d564b6c299c7450f7614cc92253198d521ba28ebd1d72466495a92dd2db23424a9a917d2db2342495a0a5c1b3135e2e4c0a5847917152e3e046803b02c9052e0d98b93135e052c2398b8c91931b1c463c6a90dd5052e0a593191726231c464922f1722145c30c8a4709ce06cc4d78467171e109421e92d30f92171492d531983662e4c4d7847d17294b2634c92c8889717c4225842ea62f0fa4227522f8ba60f24278922f08294c4e214843ea5b704c40a4522f967a021c040922e836706cc96d8b8d2626442c29c8b8b0e2211b45ca4809827a202296dc1b3262614e438887a50982442c5c58b9508c24b6c5c75313832206ca8e2c0d308a146e68d183c9237106ce5c99313171a11ac5c5814b011206cc2e98459171e291c2738415077a47342788b91171a146496987c90b8a4712989cb9326262e2c22f8b8f251a06ca98ac64508a14c4e0a581b305be2e5c5c98a470112174c20a83bd07922e4428b84e70c321a1434586290e0a42f45cc87c70f921aa48ef85c50dd2125c36286990dc106ce0d98b92a623437c0b545018a02204a987c13500494c3605b8102a617131488253098b120f6a916d22d092d4c1e3888538a60b109422653038d8e0dac59d530182a6057a97fc56d2165150e162810a800f001c2a152fd81a6114a979c70725e54bee8de8142a5f3072414c5157839e455a97bc1c9043d4bd62fa822a8be701142f952f38d6a4bc636486fca5df1b2437d52ed8c6a1bea975c69f0935463e8c78b90a5d3010c1ed52e7884a113a972c14325c746f424c52a986ba4a8e0e4832aa4b70ef48e2522f887e04942148024a40b1d848fac737016947160918498a31f048c523511587d21042883c03b007e12a286ec13d101b015c26c4809826e0092403c48b2545201628e922e8ffb14748fa441b8a56106a3fdc15125511fd628b91c48fe7139492d47ef86de43723f6c3030fe506b62bc81ac8fc7) (ReplayFast.packedGroup 6 0x50bc9578b1ea4ff1c249c052118d4e47b49ea4e7da816482c9ea86bd1cfa0e948dfc6dd1d47144c0b24e7d82c250340aa82fd06060bac7854bf9a4fe4b4a3c4c309066e1e2454f8bf90262252c4a6925d163a0b9c998836b0eaa1e2c18786ad270632723c4d225285a0c2419b8e7d14c60b9c92e8789145a0daca038399074a4cc49c08755155a1e2c356830e9cfb048c751925d11e223cc9fe8e7d06ba4a62751d25d0262048c28b84dd1d460e641d291bf028a4e043a293ff28021e1c76982f7061d3a8e0b0941b02463a8c098812324220bdc74f5225a85a0c2419b922517fe2a9464a812309c649749f38b22a6c34d841e1531f86d604cc99781510f1a46dc0b95225a85a0c2419b922514be4974a178a28a44b50b41848337287e489458c925d830e4c0209ac13521754896912839b28864c7a912c12328164f2ca209443028a1d143c3940d030e2b84912925ca81b3a94980940ca88704ac0988ae1030e42eaa20c3991d4d4f2e091938106ba0df4570813127964972a1fd42d28160cdc0b4812d287e1a7c09191bf028a13e43a2931f22464b2c1ae938128194c7e1cd931f0d4e47b49e8543fa85e2fd2a1ec18f075d46d68da92d2a877189436f54398c4a110aa1bc5c100ee50d639687dea8671a6419654318c361b7aa17d32f28335064998542d8326501aa15c50f0dfd4c3e09c930ea853033c0bf4ec385e63b0a913c4e109d229ea387c70f244d509e0918ea6a44f473c26184c5244d4d669ac86c0a84b03840bf542380ca104aa10c3bf1e5d474e8e98496a65f04cc997541f8aae189aa0ec155085e1452a0dc15505d550668db878ca82f05540b054078612059a74ecea305e63a729f3c15106d64e9609991ff25591e1611582890da21c0a183c49b0f0a0c1a68ac75f0e691e0e2e984148613046419b8d1507420e641d28193030e4e04a068783280e4e943c1940d27ce1a7c18454118c3609a2a06d22527fe39f45ff53ff86da4ffa912d225281650345fd8a6515ce300494fc517025a4a7a912c6ab06da50449459224a81b1aa4a065413a8265064a0b8fc1049e387aa0cc22f048a090c7125417846e08e471c5413a8263d6c703823d1e8d504ea098e0504923d32a0ac2370476404aa09c23304623832a07c111027d4fde2a886a49f934054721823d1f9148f60208d318b1606ea68ad23d24ce345438a8d309a2b0b0c68a53e380164f7600d8128a703482c36491ed0dbe1a349c04d15a47a046419b83af0e1234543c1d3df0f0639f66038ae506de4f723c1c78306da39f29efcbff19460b9c3c493c49a2b48f41d78709066e4f7c19b811909ca503c9fb93e31a2a2fec57392638a2e498a68ac4e50d524fec68a53f789ca1aac5c593f72449503e272869f27aa48949fb8d1514ba4fee1b784a6a7ef4abc1b6881127f61e2c5138133279948965fd8b1f244a2a829efc11906124f7c34f8c96a7bf504c08c93d127ee1b1ca0788110f160db434f93dea8271a7c5fa4309a7a24fdc35e87f723be0c24363940e86133004184941186d62c92a07c6eb255e50361b78d14a81713949fb54098c36098268acae11a2a2b7aa03c6ab27a64f4435484a715cd501609691ff2595500e02183dea8034ff435693ff8f06328a9fed3dd17fd4f8691986c0a74b4f849d28adf094e29729d2d3e127f62a8451392af02664e9440853fb8262129c92e8b1f0f16204495753e189ca34528e3c4f725a539f63c482e70f061ab43638e7c8f1304cc0988a2c8f072cac9128aac86134fdc5928c9702660b9c92e87890f0617148e3830927ea2f1c0d493e127f3189413453f789c213b454d53f58a36126a9f9c5a10b3e13629f6d3ed089d471e1ac91c6a7e34fc49f784e509da13a453e53f189ba138c26f8a7ca7df2a7c2738c94a7db0a3c226523da47a4fae094815502c54fa62c586a4a7c34f8463d8b0923ae2a22327c64f08a1475e36391d6a7c34f845ff53dd95ca129c53153718afa4dc291ec337008248041cd8f1107360d7479393dca09f08dc1218fca9a2f345c827923d2085413e17b82fb1f0d345e7cd904f213533966728d169a2b1a7c5c54ce599ca0bdc68a53e7953613b45fa93df02624f2a9f2c6a90d56273a9f1d3d30d7a1fdc8ef8b8b15424abc52e4b8b8a2e2e2a9f0d3d10d7a1fdc3c391df27be2e2c27b851b0dd631ea9efca9b241e2fd2793c2f31ddd3c3e09881449a2f3c9c68b8f0ea7bb3c841cd8f28a7b71a7c28d8b8aa7b30efc24c53d788061baa9eac6a90d562fea9e9c6a90d5629929e8c6a90d563002776c4ed0fa648d436084b9028934c616183ae9a2f0bcc7764d1586023b8a672cf0b05f63b9a66dccdb1a62338417d8d1499b7339468b830119b5339617b82f319c94f3e27c84f71675413e179904e9cfb39f4375478f8f1e20523dbc13106591e163db8784a79b0db492e53cb8f1a467c0a253c989e6473a9e3d25724664aba9e2d2af0d5a0db473e53c3a55e0db491cc13105ce1ab473ed239102137763b8877a9aa337746a880f31cf94f061b28133100a0e3a8d9d1b325a54efe1e8812723554ef622993bb898243a29dcc7230c014ede30c916d23b94ed630c90e6a767172437886290d054ec60358140a75b186421e536b866e4daa9d3c00b01194e4693a8a48a5ef0b0c97b538f813e00929b8c57b0dc5192e0a581930c95)))) (q (q (ReplayFast.packedGroup 6 0x1ab49ae548d9a2a02aaa45c0190ac5522639b80aaa90f0dbc5aa548586c62b0aa41c04b28d152063ae877b056951fe04d8224a8fb10042e0547b8bca0892a3cc65f0b221702a3bc04d28d151be02681c2a8d316640e154658c22158aa2ac61b0e3151360268597038551060e1943d8b824e063e2876ca533268c22c89a09a43348468681ed19b94a5e0f681ef1b39485601983c3227202b28f6c02b216544be2b991e5225e18026eec0991bb9479601890b29bbb179415a8ddd044943d602690f4a2b30ad48b280aea1eb165c822c2b522b2070a81ec7a90e5d3afe04c8224925f24bc75f82ff1ec924be17a82f31d5524b6497892d00493f3e7e78c4508be31a27e8c4711fa13fee22d846118853f462328477187d3f3e22c846b189d18f631e83ef08991856212861507a610f206bc0d721e93e9e207857f007e0f7204ec113013a00927add1e525a53d2671c8f5b04a6404a71dc03f0afe103c1ed4d838bde161c12d862696b716ec2dc8b5a91a3096ca2748878d52509a357c70920321abc294888725320eec8f684c90d9214541db85590a96130c38486ff270212a4a268671057a189a45dcf731b6e07847d746af8d921c24443929923da152c37f862528d2221c94c91ed00461abc92582ef1c761c247ea9043068e412a443ce3b0e121b2437f81a7034206944438e090c8622ea443c1a50342097c468822d23da1acc38482cf05ae519444348d1834a068416a825e917722ec46888d31c7647b4359870928ca1d5c2dd8d829e7b0b84a1e4d8587ee175245dc1a71c761c24825924b11861c241b5888b05865102443ce3b1b06069c36487092496361479e88bb242a51544434f3d8342068c0d381ed03ce3cf26c2ce3b034a069c0d08f491b0a51bc7b34f49834e38ec3ab8fa71e920af47fd4fa7834e38ec384904a9e9306940d38347057a3ef26c2c00f0346069c00b808b1b09360e0d281a7207a41141a38fd09ae316142c486e29adf35c40f681e703e235ba6b8cd7103de078c6c14f3b9e923e9c80b4d719e7635c27d3cf63049e39127a4cf491f0e09147344f498486092470c4dab8c3e1b7a2dec757252e16f45e44d859b5607bc0f18d849b573e9c0f08daa9c9300ec0484e099c1239247e7824f1c41392611b82391c9138267a48f67047a3822a3ad4751eae38cc1278feaa8eb51d411e82371c3151d6a338f86a8e7380c1278eeea8bf51cca2f8e2504763832a2fc24128bd51ce7318f8104723f92a38d471047a093c7a954719c5a08dc70a546f9ed20d1c7a4546d8cda45e2a34c1a50bea51a411550198d921b7a7c4c0170032488a7aecf5d20323e241258f7aa033090c123907e9ebb3d7480c8251201951ae1a48fee927b25444928461127951a600f9222a8c30b9c5c14e3ba3da132426187090d921bfc29493811c76069494c83bb076e14542548271289b1c240ae83ae9c771c24364924b1c7614a48f684c309924e04a309299289a068415e825ea8c30eec1db8515095205741d683af067e0b3c17388c4a5631464958544d85ce230a71dd1ed0e121b2437f822d0dbe513471d94611fd61c2436486ff0dbe17a40d2822b003e4a6271dc345069251a4121824f1c7609c471354699c1e3d3c12482711eb9519e73482391fd551969b885d6a8c737e411b8df6a8c308b41a58e5d048208e483f944d1ef5517e1298f4ca8bb0c2419f545b85ce40e2a26c5e90b0e51340dd4e478466391a890c6a32242483279dc1e91e754ac627285bb25624b4aa2cc2072265515e1738bfea09b3ff47b68247209951561b5904aa8a700840119222a8a31c24788544f8b0e4582a26c00f0022488aa25c4ef239d51262cf86b8a88f511c239847d1515511e4bd847112e551160c39266a8871394969415b82b61b7aa20c187075d037606e80d7004950fe020804509514f3e09986ab09ca0dc49e793aba7564b4a31ac63502b61a1aa16c6df02b61b723dbc7d3246a1eda59ec4f123462cf434c811902fd0c460cd819f06214e562768144a49313b49ca47b789da495c964814482ff1aac3db4135826a4c0485d815302fe049c09c9248a84f1af491986e8a8370564a0d8183083614441f8844ea837135409c844f281b10b4012540788a6114426a8511030550062788b3ca7ff17b421753fd8a9e17529f3c12702cd4bb603e81818196040a061c1350185056e36492d725d9030e0618135030205fc09c815aa7af488c38053d5818a032c01253d382ae05549e5c08300fa00929c1d21f24631bf491886fea4ff139c96952258a920bb28f5c0d10211462e044810a9cfb1f143b147b9811210523c4d1eb25591c961f880cd089d126e8c581c286131e24912942d281639f4184869f0a2e048c24d85c50ff21ee43928b7c861339f43c4869f285a502c184833727061c2493f8ee314ca49741b78a1ca7074e0c73e8789244a0cdc9c093caa79b003417753839cfa1e249128309066e4e0c1bd93cba7a64a2a9c1c39b0732509a93fd3d30d3e1af43fb878723be4cbc957925d145d3b8e9e98a650d8e4f5a74fc5570d491e0e04487829cfb0c2493f8e7c9d3b3a7c74e82f905ea3b9a74fce9f1e160bfc771527f8732059a908c1330f1d39f619b8789285a0c2473e478fa55e1e3c9e64e7da4fe4974908940b270649dc73e53838fee448c8ef938314ba2fec4d78adea707) (q (ReplayFast.packedGroup 6 0x4860908bfd26ba4cc46508755275e482a090c5192a9a1f1c89187fb02421abc1ae954a82434cc460240078932048408e807b0976125c210842307ce0f9434e869b000d54f6aa395492a7a1abc1ae954b2a9a50bc5fe554d8a3249faaa5c7c722465262a9ec12d2a7a11ac9e890db19415526a178a60aa8f492ca9d812d2a7a11acaa2d2e11941550e3e59541a46a54fe9409292a46f48dc93f553da5c23182a9dcaa3155614643fd553986aa49baa9bc12d21b51f0634f87c0aa6b4f6c25c92dca2230da495984b122211d460a883610ea254a2a99d1f10e0554c61aa9290a4fb04b4354836924fa548e89191df2a4554be1ad82a5072954b61b488b709fe2cdaa95c357252154a60a8836124d549f63cb927d071d4b7628d92dcaa4f1adc1f79108aa4b04940938024a4fb13b493e52b38d520da41c9926b0f2e13fc959552386d2548646384ff2595547e1b1951da35a5382a8dc361025a526486f91a6aa33448c8ef816f09fe231aa0ac4ed0d8132ae2768caa819313a428d83bf0d3e0322978c70725e1411e7b094151f8d3fb60ab81629fa73f4c7f69047069241fa7e9d5191fca0d147e9551986960d1c81f55178772123426c55158a2a122c9f1541d80361244a0e5513a2f215eca47551184ee09cc381550f819654360e994f2a0df41bc83b84391cb5390e72184951be1542e21a8e36aa1341bc21a8e5aa02b144c0b14ebda01e405424a8ebca9e70fb4031526586c253ca916c57f07bd27f62708b308d8711d4238845b13f901ee243851b0f7901e603c800100f51aee35d84af0d8547e6322934ca3a7477ca7047c18a3613842dc83bf245a1b0a315c6ab24ca4cba2fec0d921e5179e447889100490d36274851b077e1a7c8e943118d52138435e869b06220c4c1a6830e8ad3473c26191f8869b1aa4290848709c2146c3df86c10d7a0ed42ca804f0ad21b1c29085bb03861d9c3e085fd0c5610842f3834d0f793a7e2a38e9eaa0f11ac510847108b228ac51280d32a0b191488155038d921bf491884c3224148fe91f8162aa030d5c153838ca7b713b409193daa9ff13043d254fd81a6194422954fb859a53c2a7cc2a506ae0e32a7bc52123be1eec27d88c682f71e9426084c5089e14440bd53d98a364f62a7ac5bb0b7228daa79c35f06c62b9aa78c08902194bb616292eca25f094c89750f583ce43d23c2c09f0f0953be38893b6a9db13b4914522f89da48baa75c4ed2695496e276925aa95717bca5554e984663afa7e7cfd11f9d3fee2328ffaa9cf15f43b454a58076022aa0ac22f28294fbea0593eea54f13b4953546d8b125292a2cc59d28d9035e21680d6a44f00f4a2c4d8d89da489a0bec13b02f906b62948d8c833306640d643c780660f1aa72d1232595538e27784a88e1f06343874aaf89e22aba560c185158153863638363118d537e8e0816ea81b114c22883f1281945ee245917aa9bb122ca6dc5150897028422554d98322442aa6bc057080e0fd2a14c18502a650a2467c18f02ce00440118129119e535638a944aa99f0dec35748cf876e0eec21f88ce9f770bc467248cf876e063c0b38011004604a40b1814d0232511489d85590a96233c31382d5296a0ea436c835d241a533c26d8fbb259604b43aa92350286019408648cf831e059c08c9445119e0b5413283a9050a0422467c0110ab2007c2a5822b0376535c16d83a928260d7442e94d5119d535e2a580110376156400f822b0aba008c1788f4d05920ea4a09835d10ba5356253888c9afb0edc1dc85530a9613c46be54d385920ea2a68c95926ba23aaa67c89d115a11c445454cda0ea415c1808f74a9970b5413454c9876e0eec21f54c789de4832a62c3bb0772530e069844e9e870edc1dc85530a9613cc6bec411082602242eb4d6f9ade35f40f481ef1e8553061db83bb088552fe10381b69f7721e443e847110d93e5628981609e83058c6d0c5130dbd362e44085b910d135be6eb8fbb03c23e523eacd6f1b421f547a081eb1b1552f615e9364a9770dbca5cc6eb296f12e40b654b585aa0ec2a59c5d30d0552c60d4945f04a251c2a57c373075d3d3645f80110046007c00c88cf293a0d640d58f4d1ede3d9c1a5833f06e63dea9a1c36f268552b61db83bb27593e8e36485291ebf0eec24681530a2936866b78da11ebe07847d154ab84b2189a785c2e71e1552a60dd82cf22d1529e063842d089d529625283dca9474784957524189ee13fc920538580fa4e1231cc63f0c72158a673c36b139d331e6638ce71a6d17e62fc8562a08b013482247cf83361f3aa50ccb519c20784677549f80aa022aa4ec1a504561564012549b8a3247a266cc67d0e312ce659c90bc997333646608cc5048632e266cd49b19b20924670549b848a093c6884ce7849e339aa4cc1512595525e2c0820f292b00f40db4ceb840633aaa49c72d0ec1523e2a786269bbb08cc6ee548b8452089ca47948b03b552462d18cdc9a1b169c0ed4cdd8cf245e2658cd0d19ba07ac658548f8aa6075c0125393844e4e4aa2ac6dd28aa1b82577caef077e2ba2967c361132d344e1b58af499d7168c669c05503b532be2f18224995704b49674ca9995233ac65781e119b132a665581df03ca32a2655ccab03d6334a678c5e10c01338e6898ce319a607b46784ce383ce077c6714d1399b2344c0f18ceaa6bb) (ReplayFast.packedGroup 6 0x54ce15e8b96865b04b4354832c99cf0dbc673550780a2022a9a0c4e109da2a72986c1c9026f0cac199813705e147fe0e98332a2af11b48ab432989da04b435e880302e50c9e194832709b1462e1b78b78897f12fc28a515788ea279a86fc5830b0a12b2151c2a32025429616583b090c30fb420c410ba85e042a1bbc1332662437c9ca415b8b0e06ea085c10b0242056c852837710c211cc4b648619406063c170886110be517419f8127249a032c8c5955286ef0484085815b214a14648f483772276555a063c0c72681429627281192a9a1f2c91a92929e7b455c012415b821604840ad8a5f2a660dbc21887132aa2293430d86e321f60dcc852909d087239c20adc10b02423cf492588eb11d2056ca9a8bf4a3671b2c9864f3d9e7a0b2c8ff871306ba0dbc1d58c010e1a284419b91b3024e2f1c30d94110dc64f6e2c59168a3ff04648ff530d85e2345a8ffc12d09da47fca4c4f3d831e0b8409684ed0232054479e93db0d8e231c4088813246a46dc0a3817300ca4c329edd13b18013cf61ae82a18e263cf2085c12102160a84a838a291152229c355955b02b64f6c58c555b82621e3c5925507a85e0a8255fcb2d157d509e7f58fcb04863d5a9d0c755246a53b23fdc3991e51056e389815b24150a8608581212a0e2b8451484ed0e26492c59286a90d8e46d44c882a106ba231c3fd88108543492c59286c70d521c4c27693a1157a01ac15082d70c361b8c34c94272aab18a434342a195a20d6415081ab1b9a405c9138f86aa0f042c090950714be492c55386a90e260544363836f118e204440987d3236e5544526861b0dc61a640b684b10d7955461ac8373210554ce1bb8aa6aa0f042c09094cf2a0e1d1c600550786ee1d1c89d8a110e2646cc5e3861b237f3a8c36f51b386b23ca482e833707422de4150901697f3149c1f4917a8e1b54d464b469d81be0092085c12102161aac34e8bf90e1a139428c93530d7a27f434c91be97f304c45fc846b08b2225c44c8af90f1e1c4ca998b0297f304c4355830b09ca2fe4596869923652fe6272851928ba1c4c5fc905c8d3b042c27285190d394e763559554a37f2cb451351b38a3246ca52dc6390d091c362358a2082171c34090810b236a11ac23989888ff71f4c8df86bc8e1b0484085870d2aa611ac28c924b0ff62a0a386d1b502421c34aa687cb246a1f1c891812d0216139428c814906ee296c25a806d135e0b2c4d583370e264e74a4c4a5b825a296c97089ec94b755343e592350f8e448c4d7812d29da2d8419b936e8e1b042c8da95508217042c3868a5aa6cf11cc4b34a5b88e6541c4b3470d82161c3452d913b85c2063c89d4a5b94b62cb4925869909ca14649b3955988e6265a52dca5b236b063c0b34a5ba49611cc4cb898f11231aa49ed470d911e2244239898505c2063c52d93bf1406493419f80cb2315042e38682e1031e042c89dc713295d3b8e404917082171c340c782e109ca296c59691ab0d320edc085885f0e2618d41d7835d1dc5042e0c782e109ca05840a6810a94b75174501c18f22751c3652d870d09e22cb434c8a032ab21aa48da5559a496555e239897e94071a64272812d2a9a1f2c3e9923502921af435d80650d5216bc8e6924b08e61164501470d94b61c3428c84730ff6492c4bf470daa9a1f2c91a87c72246296c4d7812d25ba492c386555589ca1af252dc51914b62cb48d583b72aaa217c38987fb14ca056e364815aaaab146427292d30f8e448c4d7949906ba1abc23989ce94b71464aaa896d10be218438987fb14ca54cc2338a5aa37f1a648df5555a8ba146427292d30f8e448caaa9498821704b4aa687c70f96448c91a816b016e484c085460b8c16158a8a3c4c3228d55561ae9288aaa711ac52b555188d611cc4e1539386de23225cbc37307512dce14c9393052d1c365058aa1025a52640a894ed06ba05ac5b980b701720b2c0e48c850c8a0a621bbc3770e1a2e5aa9ec2cb075d54ce32086c90df64b5e96b86de82430484a228c332a6654f2aa7c185260154ce0909445186629c448b89132a662f64355847313b6061456093db185e4efc9265533824251149818121030a54cc619554788b2309aaa2c4e525a61f2c3e9923516f954ce23989daa36b139428c91b48243048461984e515e629c4aa687c70f96448c3e992352a6a4a4c61781192a6654f62358c10aa6730cc5798a7109ca245c4898aaf09e2486c34c86a10d7a1a9c3548c3b0d9252641ae9532a8071614a01553b8d561af29b3c6a923694bde1f49171294e202255fd14f0959201e23589e88fe71aa41b786c70f571bac40887d313f90f961b98806824304845908519145613b445688ab07ca4b4c3e587d3246a1fcc571924b16521aa43d586bd0d822c6c34c85af277e13c490d8119272a0504095806525ee2afc0358993031e543c92652f7866e4bda3f9c4ed25a61f2c3e992570fe61a649058b28893304c42119394824312640908aa30a324d9aa86c41d089d4d9e55184e514c21a769b392d28243048424cc3e5093204b4925869d2a894ebe27681490d8201942d7821e900f063ca69469daa9a1f2c91a87c72246146409684ed249654d40a480650ff6257c4b08c9b02a24efc0b580b708e628540c7924d027a543224cd24b2a75108e08c816487cf1b84278880687cb54f4590846b15fd))) (q (ReplayFast.packedGroup 6 0x10c419b878f23121b8c370913307361b141518f5d149a2f1c3ab84ed0d520e64463478f866e4f9c8b591b5024a3c3412f81a50f1e3cc62ae8fba9e1b46d4092833727ce45ac32a83ad05e23d345cb924d00260dcc0e980cb05320a442f4822a972f15342ad8626828f0ea41ae82a90d32482c1c481690216059c08c81271fda3b347868b971d4a0dcca6895251e4e05440a34ea5a2d22abc7524b979e1a0aa434c920b1d9a059c0938fed02320ea41ae916b02c605345cb94d12a4a051c793caa72422297a0a3c1cb27a213b40a3821f0b5e558c3604147825a01940a394e50e893c36154869902ce2e5c9008ce49d9b21d43a389568f1f493406581088d9b1b3411544a990ea255c474812d0f1d0e662dd93e085530aa416dc19329a90b3e277921b2612538a154d4cf0952049c1c4816902160b6cab782a9066e462c1678ecd214e0e6479c4ecd874a0e6c79542cf8fd64f6c1678ecd07323c447938f289d9b3e3484182f320950b3e1d2839b1e423ba41798f0c855312a416d956f024e0e240b4810b05520b3c83c83a71e390b3e3f586a3059e52a481c905d05e63de2167c3a70db20e7478c85ff2ad60b3c8c58f1496b713b4096814685534d941b98b5b05b612a40928127071205a408583a90552099413481a51d9a1fac95193da855355ac2ff8f31214640ac154955e9e6348f4369832896b74d942548431071205a40858b5b0c42049c36a8f3104b645a41b9901aa06b0fb48bd501b8752057479ec1c922ae134426783329e6312a436c8431071205a408582db16b60dcc092812704be0694766c2271d9a462c8334ecd83920cac178855d0d263cf25add365024a19541d682f1024e056c36a86d9065233921d6c549283d0ca6245815d2ad6504c65c87490a290b6e16482db031e12a4093838902d2042c32a8431075a3b6c90093d1067e2d6c7668163299605341058103016e0ca498f8a5e9d9b3b341cd86e3247a437c2ff904d2aae425a766cedb23ae48f410690a32036199484f4b5b867e3b6c0c78b5b25da534488d924c96b7063c0ad8b5b1a2e1a8c313855b0ab217a42f78ecd24992d6e1cd86d9209242041798f8a875b0b6c2548127071205a40858431066e0eb48c4913305464d2c2ff8f5d073640b484b82431f310eb619b818f024a049c8b583ad02c6097c0d28373075e1b645ad855d223a33925add24d0196040c5b9807f28b22d6c79843ad866e063c32a9513075a063ca5743ad824e45ac1cd86d9075a40cc1b78bc6a067049c8b581632826055c466c5ef04550eb67c5901b2102427c121938885b712a4093838902d2042c21883ad2ae20f9476d9201119a0b6c16a839d22663dc482882f3206523362548431071205a408583ad07ca049c4669189226640d486f48cd919e063c09281272ab64804466905b201240dc83a824b28c12336093923d270a2332ab8c18f1e8146260c781632996144c9ed86e0a06b17fc82b900704863dd2466d24d034a504c46643ad919e063c09383ad0db20f9476d920120ce416c81b839d206a45ac7ca5035a01240d47f692ed2a4a446e0d081a504bd40d682d81631cb24bb40ab8249119a54927cac2f31eed0eb632a83b1296a0eb416d9513289e09b48398f791fba41742dd82370ead3b4688d918922393a9632a90348953533c2548ed1071205a408591b52ae2462c8df83a507363e540b086e102aa44347908ea505ea3c32ab8c3372adf3b6c9e895650d8e231c40887d30f161af499784ed14bd5596a178c0085470dbc5e38b790bfe0d6415151d79db63d7486fca4d178e475c5c14edb86de0dac6004ed1871205a408584a9236a3b440b383a50732462c8538edb0d42437c9bad11d02c9462e8c5836f154d462e09684ed2abe4dd48c5555f86de2842768c4a91da246d419b82cf27a2059c1d2957509da04b435e87f71002448c8cf814902ca0534965816b19ce03b40738e44a9bb07342b151578526537414850dfa1060bd48254ed188620e240b4810b0caa437c31385ef1da2513c0b383a1282655aa768d0df08620e240b4810b0caa189c2f785e902ce0e641d0956b2abe504a766c2db0196072c14a4803a4ae200c99844a9a99e0e240b4810b236a059c25491571da21a8c76691bf0caa0e9c134915d235640d62ee90709d9b0e240b4810b22c255ac2ff8ecc9da31a8436c905d1da2059488e956e895310c48da8167071205a40859571206a0b3c0b282690a2606bc0d886df073e2afc0b28155221a053425493d12aea5594ab98ce6aaeb50bc52f557389da04b435e87f71002448c8cf816b029203b40738e368953068419584a9039e46ac1db91429d9b3b3482b82ff1ee940d6ab8838902d2042cab585ff02ca144c0aa86e1221a3b3482b82f5206955c68da838902d2042c0b2851302aa55c436c9157965a455aab8c6dd221a3b4482e956f85ea40e2ab6ced120ba0bfc7bc556b949a1d1c5e35569855e3ffaab3cfff05ea3fe2ab2c14d2ace4f44ab255678342055c0a684a923560edc87c8809039e020419894f30d4e02dc19444a987b641c425481f909861314198556589da1af4ab1d4e50fed4d2e5268757178e1b1c276934b2466231aab0d23324a95576184955caabf07d4149555d85860ea2aadd4cb1fda06849768024aaaf0bcc7cc5553808204a2968c6a9025a4b42aa8c2d70761) (q (ReplayFast.packedGroup 6 0x43a2563c36102a20d5486888b7158e1e629f0d53915551ef600387bd14ea4cac9c2d42f14a91ef600387bd14d62e3605c93848f7b001c9f08a6d090e146c5c68a670d52148c0a8836f0d8e1fbc46380b7101e43ac20ec41d0f794f860038b8d14ce2abc277848b0d52218c432942f0fde4b8452a80b7025643ac8b886b126692e360038b8d14e24e262748b72971b48642378a668a0301ec549800727c214045c69389285e4cac4b6541f8e3e1cd29c4c0070a022e34a9c897ea4f71c1c29c4b8da9b2001c5c6927b08b629e293dc00708da2e3629a8a950a6a536422b8a7e8f83072410e4501800e2e34280897b24f625fc383931d12ee1f0493a8970a4f70d8493d94e08a032e3400387110c8225fc98e90e912ee1304243851b0d52148c0a887ef0a0202dca864b8d82a2001c5c681910f4a13043a6870729b24e24291941f0e9a1c1ca6c93891b1a16e42da87c11541507e53d8a83090e146c280841d29852e3629a94d914fe4e2454e83bf0a361d343838aab1b1a53845c6880ea7c301ec549800712de536429a8a6708da29c2934c15106c249a40b753a58d6a0e048c8539f8b761aea2fbc5f7085d2b1e3e98ac6a713064489353858d521fba18cc31909b14d96277921aa69713cc1f48412a66b10aca938562a3030ee48c052d78e2250c21fcc3f9097540ae962902a800f54c400391b32a6a50bc9958bd4a3671c1c98e4007825a001c97091b32a6a30c427792d708ea30ea98fc21306854b5e38890e8a4af1ccc3944007a9b2064429a8007224e495c60688911829495e27685b90b6a1f046184007922224546088c3b000e449c617523b8f320e4a908c6b507021c0a8ffc6b507024e7a254c4ed0d520da425451d78172356a8c8c70b273d001e1df851b090e054409684ed0a461aa400346418e16190429c919121d146ce97089dea06b202435a9034a31708bc7c351898af617528abc2ad0b761d4286fc133116d429e3588638a1471f3c0258764a13f1cb403b50798a22059283ac6a30c421b82833d12323be5482826c12d274a4ab417a923aa0731aac27687970f321e1c3e99235061e495c17e8144a0671b2438292d7240d2a4e5499575152601eca98942f17ad3eee0e482c505213e36364870528611406363850129c12a4e7c695311f7654e45538aa30d6a1b241c087030ca2116c5494fbb9f1a54c40d98aa72a723e3603d8a6f1f761b2435a8381240e1c0c09086511f193eee096807b1f7540ae36f86dd0d42433280dc1570a293eee9708c369f1b116c6124f778d4247c27aec36106de30da7a6c80920693cf682d82ff1eed24be4978f6f20620be47644f31a24605b2793c5530aba1ae4a8b4ed18a96154c2ea4ecd8a9a15542eb4ea586660cac35882f080f71e3c03d4cab8586051a5b9c5b90b692a6e022933490ef16ec2da487389da16d23f8c3d90086059a3ebc1930a711e3e0c9870d8e2a14e234dc3bf00e2374a335c0711bb117fe0498d6c86ef35c41eb40078d8e0dbc463880f10221714003414783261c541d8407b828e0e240b4810b281601ec1848377147a16ec2da94cf154d16d635486c706de4ad22d8c5470843153c2eb4311808245a203dc38902d2042c1bb81471536502ca678aa70d5221dc439852302a21b1c1b788c7101e204403d87d308421b0435e85bb0b6216d434d8a3d0fae1db41888a5f03820dcc0e48faa86230dbc36388c710221e2c3e98813101e04cc18844a98d7a1fdc89191df24f24b2a1bbd4cf028e0dda1d5c06b19550dde3a3870c865f1fc433542ef82aa0bba154c04102b5051e16d814685470abc802414785521a640a382a307420e9c36e85130d960ddc0b28329822a0bc2151c38902d2042c0a382a90d320ca490586e30dc20e941cf85130d96059408c8127024a0a8c178832b03923a9413494cd0bfe55aa194c14705521a6419483a524161b7428986cb02ca0464093812505460bc468b833722d50ca60a382a90d3210c4905832f02320a8c1b9832886ef417417b90388653482c08c82a302ba049c1d586d5065218841bb916904b63cf21bbc25f02320a8c0ae8125024e3b34245822706ee336c195851505020a0c1dd8b7286ef049409382f10aba1a4ca92880923fd0ca6093815b06510cbe15486990862051c905818f24362afc26084c3098a059428986dd073e0cbc3f682a2865f14441c4816902161954218832f06663b4412f8281089e1b0a0a3c14705521a64905838902d2042c1bb86e307463c642ff82bd2ad50dde0a382a90d32482c0b38119024e0494151837707460cdc36e916b23650dde0a382bd028e0aa434c81672416049cab5815b06ee0e7413683999ef23f7411b905c86ef0aa434c838902d2042c32a843102ce0494093815b1e620eb4178920b1d9a0cac0e9924c828f051c15486990731051e154869902ce0464905814705473c9c9e8812d21b60ddc600414785521a640b38127028e0cdc8b582a307360c5468b42a385521a6490582a31d9a0e240b4810b02ce04940938147066e45ac79884a91e1a3fb4a9288090c42074c3c783349e1b1adc35890cc8f1f074c093916b024a1954178831b0aa2175c0b18507206a024c3ea8475134912a60b390332ad50e6680a86e08547051c15182a90d32482c25493e729a24934976833e85474f9c0a382a90d32482c1c481690216) (ReplayFast.packedGroup 6 0x18d4a578a709e3352bc6194635a78218d278bc79306a118d627d8f191e2e18d278cd33f185e1a7c09192629e2f1b2447d891308be1c1495589048c6b532436485290c6a057c22f807d021a041416f80cd184d057e245958b02be3c6c28a46358d92304447f82df0e0a18d2778c45f184d3b2e27d8f190a5d1ace2c283de8a5f048460e4341868213ec35994d90a721c1c3d2912709b614bc5aa8b73169514be32a85dd0b763bc41a185b51862305409180711d9614bc6db46b38686195435995b09de316d453a46b386861acc27d95a902960d6478946b389f64cf427d83430d662d362388a688d67139427d86b326a62d32359c4e50caa13ec2dd8f170d66359694092d08d67177436493bf155e45a42eb8ee50d6616742d187031de20d740f088671aca046471d91aaa8db14b49839594a7c329d49e78a54a5a34a4c91a87cb0a8642f460c4341868213ec9f0930729b229c45a98c3b25a230429f0c34309f63c7c38c94f3267a4f8453a949b14d14f8678f871929e64d6e27d933d09ca56149a9d5432a994b9e538874718752dd6a6c8b74a56b08ec77c434189f649ec95a834126a656d4973535386823c4a95ad27b09f64ad40d992e6a67b01ec60d52e7824230741ac95a902954ad61a18f12a46f3bbc0ef8ef48db7348c8c490d30db52dd60b1851126792cce021946c8a87553403d44fb966613ec2a184e92a620d849f085b902a22dd2599c4fb0a8613a491b9531166605441b085b916e948de2a19237256a11dcaa452b58d924844328847708be2a5291bc54309d24a041b08866966749ec55146358c6a2cca8d3c7f72b022002433d405252613e491b44fb9e324c1c27d95392a622a9a27dcf1909f60d84a9c835502a20e3c94887fd11062214433851724c255fc55092ed1e3710a4a924f198e0a3c7c0d9833c9dff01ec5b24b7ba6a21e6a5bac35521a222dc9ad879894871aa451f86c109ee4d4a51fc6a9256916fe020913289f7150c5ba95b72a6213ec52186a9260e28fc296807b14721e9426084610fde4b9c51d44fb8a860fdc5ba93070bba16fc1a18f1687f304b427485230d52548c1b48b3b0fee1d1496584fb0d82469c1fc875496eb56dc2a183f71dfe1c642ee8f330b7216fc5bd8b752ae628fa77fc5432b6e54c41a184e9059a3bfc78d85bf1e3256e278dd53914853c6678f865509d216fc14f8f170ce619e478d8f1908be11ac2f086030fca1f0c2da8630ab7316d455355b78686150c78f870507ee17741a18f170b7216fca988a3eab6b1c1478f55b3aa9a552e1b0954aab631c6478f55af9ada3bbc0f08ef4a3c7478c85e5581a3be4824ac055ad834e068c19a55ab897227f2315c4e10d3e18aaad4c1630c4a4d1aad3c27d2421444615685bb22214cfe364870524c218645998511088a162499f815ea95f0b3438286430c321a1a2a1d531295e150a53bc07b14ed52be88587a50a72136c277870714f652bc54155a5867a3c7aad1c5d30e31567e0f29482a9e7564493053c181122b1e162810c90cf13943cb879b23be482496984f70a32231c5474751aa4a2cb22a1c8672a6205441b08751278205bc05b8ac70e32150c1a18f1e958f0b340844751958e53cc05b87510686150e04485428ea30d8478f8f1507021be4aa48f1b0cc219743a8555f8fa21e74a6654f386c205440b793c1a2461e5ca66478d89ca0d949e0955f05ee1e320e7c1cf29e555de05b90f0a9fb0fa4a7e550f80fe04f4a87554184d253ee02093daa9eb1a84abb4ac78e0a3c7ca7d834290cf29f4ad1959f2a8229fc4338869158e05441b08355299a54e434f88b70f2e1e643fe8a8314f612e489187d30a3214a4364848b0d8205bc53b94f5016e119453c8105084a4f4c28a5541ab3e472609691c92a821d52ad1d59f2b4629f6a988a7cab4754c4563815106c25334a9c86990ffa2a0c28c87050d922ccc53b55a18e0a1b24599559f89ca13b453e559d84f21c0aacdc61d05b209a2accc57f0bad565e296807a80b7016c0ed559580f63072ac9c4ed0d564d62ac8c51102c5563e9ea8102ab1b4574221558b8a2243e41ea843eab1304b4870816aa32701748c95587a6622f3aac2c12d2b074b846105581a38e231a99ed33d087d55fe16f815f27a60432abec0b702dd55ee8d88394aaf347040b65577a3e24842ab9c4e506d21aa409695232482555e3e39557167555be1e484f1230201fc209556b8e3e51a2ab1c3c928024c4c7a647b987921ee2a7fd4ff2609556e15880b929bd3d369df8f4d2a491e363558133061e1e3490491b72ab5557ea9d87f71002448c904955ba182555e27c92d2aa4f1874220552184261772a86d50d08d211ec53c550d92e211844ba54e594fe2a54231897aa9ab1944908535b89724d6aa68cf071ada07ac77754cd86c24342a61c2ab072552a635494a8a95f1aa434f94a98f7a1af299ac6c924213a367228da501ce3a323e6c6b70f9946ce1558b74a1d711746124a938b0a0f5a3ded1d30fed140634c917080f701ec549850121d61ef4003942f22e254e434f8aa126562972875d0eb0d921c1c36e86990f7a45c60a8836106aa2b1c25888b6a1d7001c3de90eb2a72117454c50eba366001c3de846f06c20544277848b06aa4344a179539116e1e5c5328883110a2a0c0959123155e45c40b786b1016e4cd487554618e0e))))) (q (q (q (ReplayFast.packedGroup 6 0x111434c83bd092e2f3a47ccbed02161f2c91a86c90a021ad429481690a5a065c07287d309ca122c5ee88f90232057428a83bb085223f48d18f4d0d322df443148fd89ca4a4c53348f98d921f2c91a87c7224610c4a008a6711fa23e46088151293204b40b5835d2526052402487030236047c3288c0b01761c6c393873100ee02b40ee85bb0bba0d0c7294bed82d214b408581970f9648d43e987c7224613949758a751aca04b46189293029204640329401182a4a6c23b815116aa30ec0b582df17d94bae3e391df27254a7e30c92610a224a0e5f9816497bb1864222865507922f72909c42508a12f3e0a887cb246a1f1c8918bcf14d9468621287252b152fb605b810697bb1f2c91a87c7224630445338151179f04b40b580b7059a484c0834b858c4a1b8252ecc15181614a4364928290cf1a7ca9d4501a85e140408584e529e22e1408c8bcf17da219c5ee87c90f96171491a954314ba2fee28b92ea90cf2e14433862517e7111422084a51725219e28094f1170a042c08c8bcf17da0cf44338a4506b641748dc88e388ee295a433c10b0a0253c45c28119179e2fb4272957308ee550c433923506ba1e642328bfb21b235f48dc8bf311c6540a5fdcb7f06b62fea5e7cbd911ba236c52a929f08ee2f3c1a091a1167d2e1608594f10a022e143129505a68e05925f6d53114c12e165f68b852a4654145ee5523a80211dca914bfb88ee0e541538b7e97db2f6452a8d6517aa500423b8bce97bb42f423b8a5d08ca2f74ab98bed29fa2feaaa1c12d27294a7e52a929f17a9548e52b952b16fd54163e8879d0f8e448c1b09501293229125c2cb8525222982a78c10b0a5a53ae0b48196a94f03d47265433a646059224bc517092d2e161ab8b84a6d70ac41528b848a8711f42338bf08a03150c930850f0c321404370528786d24a1a2a1d42f0c32042c46e88db24c229542228427025a4b845ed95a1240e162491142dd8c3a4d1a085c52d02d20e240c785430caa042c16e86a9279e50cc9b5897314b21c4c1b787ef05960dcc078901ca8db13c420854338e8e0b729f2c5d308214f06092812710123a929dbd21b095a130c26283d50666074c8a153538a4e4a0a16ec543299e4d4c9b5871308ce0b729b5d19f0a854d4ea67852d071205a42a186550216063c4fc919f8e264eda2a1c18f0a5a533c2a19353155625ec8cf91e908ce145c54a8a9d21b211e453f53538e8e14b41c481690a86042ca67818f142a31fc6b28c9b08f2318486c8467191d436621290d88a8711f40c794cf0a8625fc35484e526a61fbc2da80b70b7225c487892a988ca25d22a1d4cf031e4aa49e0847d025a4f9423b936b09e250cc3a3812d139e27e43db87cb0a854aa6a67818f25524f029adc0930bba1f52968d4010fd6468a954c47d025a1d1c95492d108ee16ec4f684f123424d6c2a187cb0fa63bb496494eaa3431394a0091a302321a6494991a1273d50cea0091a3023250ca954c337025a139423b89ed255211c49ad52a9a802468c08c87eb2552219a9e0c18f299e11f40968d6523b94dae4e193cf13d94d4e9a9851912e51a7606c869ca6b74b844fc5353a3d225fa99fc625267b4b0c0b253238a22110a968d2e113554aae2729292a3bb4b84505519f871205a40858a8aa1cf10949a64ee386e64daa5b4c619084a439c31e91dd1ae24b1216ec47308f231b45478c4905ba02dca8242dd825a05440b58755246a53b45b482dd0ba64d8a1e9c3d31dc543661e4843e9e2f10940d64ef1a85e2f42771c42724452d6e304845916b52f4e83c843e96b724144838562969b11dc7784ac7858a563a439cf17101d20062328c0a82e743640b947f988e214ba3f9c4712a8d05b635384b90d5605b45e8835d0e06194422c8bd28f731b2438291dc8f574b84615462b8d324e2a1a0c08923460f2435084150b964c8c9c3415f868213ec0af8ee310e618ac53a87ab29b21e9453384db16e51eae27d8873158e18ae27d84ed0c56536489387ab0b7216d4618869f02461aec3fc88010b8a467c24e83fd16b51eae60a87f3181918ae27d862b0f723d7461b8c2d0d8e1aa43d547b9825a13ec6b28b4c8c5713b427d862b186e16d42d785b90f72303a315d2ab011218ac08652ab825a13ec23b863490e713ec4398a6908e201ea439c4fb255653640038c09184216e443952ab89f64cf423895849dc7057c1a084fb1dc64aac538930705be4984537810d084a0224535845f14cd4aae276812d09f64aac9708c3aa5570b7c086810900ca02dc931c1512b113b8e0af834109f63b8c297933d05be4d6c534846b29e2299a78cc12d2b0a54d45a64ee389f651b25a6d2e1186118d69708c1482bf0d0431a927b09f6057c563ca6f08ee4f04533415fa782057a315c3c9237210541098f1e82bf13ec364862b0a522d3460785b902be30b4091869f0d7620048cf8b5b00ca2b1a0afc6c90a52243448792ed02bd2d366b284fb169a11dc6064d658a2e048c34f9544969b13ec23b846511fe23ec605815f084a1c92315c4fb169a14b4383807b28963064315932b17a12d3627d933d169a13ec99e8f191dc6139427d8d649e37072410c4ee389f63b8c23889009dc719546be93bf09e2122c27d847108ca305ca1783e917a2529c35a8ee29e3313ec99e8ecb88ee11c46044635868213ec93d8ecb1e32) (ReplayFast.packedGroup 6 0x14ce299870096d30fbc22a4a558c521bc24a6c3c9277e50042789313023204948c094230285252e0b4852d01ca065c0348c8517f61f1c85e894b129a2954233871316d2320a5fdcc8500d2448c70d8c57186255dc5fd4c57a246039429693f118ae29543e592351ca62ab464e812d218d32160348e1b08f2321486c847d08ce3232642c47d18bd30c66188c849ca705448ef91230d8e52ea70dc1690a5a03948cf8196990b32444d78a9698af318c4d78a8097f705440b7816b06de2fea618c0b902a24d0c0b58bfb825a2ab208fc133023d2fb630e844297bb19e42224bd587d610425e8d12323be1bb437784ff296d20161b487970f3620148ef92090967471c2594b5b84ca45ac12f4b55849a38325a6c023002204a259dc1152aa529b60e6821e94b748f415486e094ab42f464c847d141124464d4806d16bd2006263844e82e31d1491a91230f9605c23fcc74502911eae878827d21cd1c963928b4d18211c9623b88008d7748248db8171a4fe13e4965416d89ce04b41b886ad2756490427c8b3a823f1ab459d410b825a05c2034c10b00d2047c0b686c9242206cc27287ab0ca254c4297ca8b08ca2a12280c4e517f505b6085878d00d213943d5953114b1042e08f8069021613940b68501285e146496987c7224614bc29681b30ff114be5aa8d6514a905b60b4852d0216065c08f86c900d21c940b6852f14d206cca7e87f28a5f047c08580690d921c940b686b509e22abc272812d0a5e55343e387cb22461f4c91a92ab029204640328b2d23561a6435083b70d7616bc8e6949906ba1c0c22c890523e114be08f810b00d21b24392816d0d6a13c49df848b02d214b40cb8903120206cc297846525ee305a0b6d38509ca3bc428c92d30f9648d43e987c722464aac08c8151165a05b493b4725823e042c034852d0e4a06cc765852e8e4b1394778851925a61f1c891846b2b0d14065348d651831047e280811f00d2139439287ab8a32557c9694725aa622a3a280d287023d100e27291a685731aa42019392823f01a4085852d02d2065c08f87250a32140415c87f88a0347a453a42b989ca146496987c723be29b415c87cb246a1f4c0968f1925562abc27881190292486c03286990d421aec2d791cd08320fac5ad82cd14b5047e0b4852d0216065c03484e50a021c94488851925a605448f487c714ea448c8ef812d096a4b2c0b5811f08ee0d7405b852f059a072414c864508ae1eaa5e7d241025a139435490672aad2d569988bd494db4e4c48f4725ab0a29a2280c50127c255343e391230e4a0dbc8334725a6622f6a2eac3650725140661093cf17a101a6a78850106821ad42948069021613941c085d50232057436494af24221bf4328815106c250145aa8725217a29b25aac48b024a049c28a83bb08524a0c312874f0db21d2490684c52b5a54949ea81d31f760d0c75245d586821404085806929e21b2490886510c9219341c086b50dfa52bc2ea8725217a54c453645d582ca1444220843f0c4a1b641db921b0baa1314ad645d58baa433c2b186a30dc11756a0081650a921a8434b85d5276e12b43708343062e0f540ad82c527a60872550c429014d2a46312826694db2a442328a9c921708f47e54909825a54a2438c119077a50ca1a0c06910e20d04485890915422976aaf90bc9213297448490bd08ee2a7252ec3690d52139448492d3217a13e427b8a9d14f611943758a911026109498b91b72af9242e03481690a5a042c0cb8871068255cc4858a5d217a11dc64d4a5daa9601a2485d5732a9642f464d8c5708ca490c6424341821614b44388169032e242c52e8aab110a220c1a0847715050d0627883c92802468c1a0931325aa01fca924a5daa6201a2485d28700d124268e987c690e305a4296810b032e01a42808725217a4a7c93086190a12140c288842510e22a841b08423094d21c622284e525a613dc27c90bd299255cc354836910e22a4459d88c708be04ac4098a7b236e0f2c0b780b7059a041c2068fa7080e1a1485384d88e4b557c034432d86d20e3a034c32d0a5201a485e8501021614b40b4819714da2974484890b185e1b2423b8465181a308c90b84250e4a4d341e683cb21f249443234a5d8a521b9424586c916aa297423b8b4d2992244c90b84250e4a0f5487c851496ab1b2435a91b9264d297624588ff11f630442328c0b23422972536c1690a5a042c0cb94af065924562338c0a865b01a4085852d02d2065c1968915217a30bc23b8465181a490c611491582160cb448a847725cd2456196810b122243643d5846525cd0cb60858069217a0cb23d5ca6b025a1eaa488ca67025a18d2196c61924c2143c28886e102ca1a6408c8bf314da0cb461848fd93a223e623e8c1085734e4c48e411fa7262d5208dc54b0aba1a9205dc48f0d4901a65f6810b0a0205a4296819711f21b24a57806908ee29c2034c1510d6a03943e592350fa61f1c891830b08621394096929b293205ac1ae87032526052423b811b023e01a448a891116a6194416281c9184e02ec38d871d0e621de43b380ad057206fc70d48f997da05a4296810b032e23e447e8bcf0f9217142728a7114da1a7c24b83bd242e11945354bcf821623e40a881690a5a065c5f688fd0f8e448c096816b016e35946178c0d21e2119461148fd8f92171427286192b42)) (q (ReplayFast.packedGroup 6 0x3f041ce8feaaa8f01ec601528182a2300c03484e52a8e272c0af8a61025a4b84940554782a201a42728a61025a386c9708bd925033014357835d2502501299bc625266d110eac88442aa8b069c0d1832a9d9715ac765532d8b3217949965543a2be1dbc892853f0fc1102626684c109aa131c9f9821508121762a9ec2130bb11bbe35486ee9c2300b4708552980d201eaa93c3c90879548e1c280e10e06143c289845509aa060a960d2c125a546663a485ef233208aaa81c03129fb178c04c80b329e3454411254e7826654a2a5dc48f05e152de0a9817ca95f225403d8902a9270b9c571548b983a2bcc03d8c38a8ff261c03d89d2a8e337ec0738d62a27344e405953c582a6225444990f89e8f09047a349fd8d5227f21d5c5bb07554776036951aa11f0ac47834f658b3e44042ee4f3da17e423c33190929d5701ac27190e129311fb675587ed1e793cc61808f649e330bdc7ca4b7b9ede0bec8184a0b8412452231bc6372699282601d8211140b03f4a8349f18ae6094c8f249d78d92054c2958189232a1c1c25e84c3098a1beca6d9104931f06443d2497786f254f241fc379030e0ea21a0c9f1131e20fc5048977025a47741a0924b13ad27c641f834106ea275a4e3c2bd076120fe41f898f138e50bc504483f938e25dc09882e7107e4f14505483f86820df44eb4341941220fc4e3834113e2281427292d30f9648d43c6898f02a625dc2118f0e940f0384217483f907e281c79881b3141520fe41f8f31141520fe3648b7b06ba3c644f8883f14092dee5bd945f8fa21e748684b7b868227c450292d309ca28221a0c9f1140a14641a0439196f60e429a8c4af26a149e61b1838e93e3282493c8341868227c293cd25d2b2e263a92ec18924cd46be36391d093cb06248e749b786aa46ba402c797100a1ff48ef84af24f113f6a5192d2868313f450589e5136e0d04503925d13ae0a9ca8f8a08a8bb04ec76752e786fe4b9a92ec97724ba13f4505836d06de517292ec4fd1416282427686c728be231c3a28813236e26bc4c7837524ba271c08c8f0ea8bf477c72992af28bb263c1ba89c6868313f4a79945d13ae061c0c9898f140a0d04504545d89fa282c4f289b706ae0d8c3638dab14113cc6a9c8a089b571aa459b49fba12e3e1c11d8fea93cb18944fd89e5141253bc50284fd14160d044c7818728b9279627e8a0b141256a44f28a0503260624a2f897693cb281c31289e493f74d1c0b149e588ca110421289fa8dff044409444fd89fa533c4eb44fd94121bfc32889fb0c86281c27e898f108211945024841831215a227ec6ff0c86281c32889fb0a3e2104502870724ea4cac4f28977138e0f8c2dc813106ca4a9cac987f709fa3cc2420c6ff0c86281c41fc65128e11bfe3648841107e36ac4eb9211138e1bfc3838a05141251fc3c6898ea8ff1b2437f8707140a1c145038153070a4e5c070947188ca27ea37fc6c92422271c37f8a09070a50bc4c74dab8d921c246d5860d0dbd36ae36487091b56488c9775397a72e1c0aa2fc9d724fa263aa2ed53913ad4ab68e092ac859f441c1675173a2e61f822fcc48d091e142428585f8a8673c4c75083031e3950962bf83dca7e3178ca3f53e188660ff41e14f6b845a189a76bc659088e11fa191c4c50646017a762c5a300bd076e30e844480bf01840ed805f09b13b0633d91789d6316640ef90449d5b096ca4b4ea99d524f84760830105e63b12754cea91d5a3e1417e8f669d5b0bd41818f6a9d533aa475682f71d613b069f08ec105f63b5a9f0c30505fe0be482053d98026002c04553b7a8be51c412a823f1c094eae32d8cf0a70b19646785287805a4a1c03b5343813644b405f87410ee91dde3b68777265b070c0028224a64f13ac92f409d821a04240b18167010a01fc04e52fba77e50041e49313024a55bca9245ff81ca01b42ff52f786f250925bacb7502c6059c2888043087d2dd68938b7486fb0df435752eb830a4412973c13b01c24b560a9818289bf4cb426f4fa5862a0baa7b6c1e103d63e92753cea705f23c42763d2d51d8e3acc17a8f6c9d8f0bfc1798ec6a5ab3e1c76c82f920854a7e6e683ff21154a6e1f58416a163197c33290b0a50f524c0cc5283a2ba45a42c08416a4ef062c885503da07a0f0a928c01f003a004c0c78bfaa49b45ac1329132a487198432e9026a4831a3c1765217884a549a8fac1912895471e3648705234946e6024802901ce01da82dc56b0f9e1e8e1e187a30ecd40de108808a9e933d24142825e9e9301048b5828504c92d567a48b549f2b40dc7ca905a9ebf14ac7af51a7807a06e28d0c60123ea1fa28cfc1ed23c9431e02a81f701213d867ac8f7303ce3cfa7a4cf611e92090c1228e629e933d84720824f1e913d861288253048e38e25aacf6116aa381c12a8f4896ab092c5aa4f619ec238541248f80a14f1b2438386dc86271ab4189506782a63f2e0c281629f770b0431c86829f4f0e240af4f198d6a1c0a0bdc0d102f53bc60c991ce9d9f062485d4ecb87fe0f0a764c25b02b53aae7648ecf06023aaa70dd51b01f224220b7c15106c205ba642c52d02d203940cb94cf1295320ea2e833c8ad31c1c2b4417b831605ea225c5110895125e26e849689bf137c9ec4c578ce6539a618c1a329152df62768b7c97f74f9c9264b8b89c22e2a380c4e325f5) (q (ReplayFast.packedGroup 6 0x2b545628ad32b0e1c3456b85390e2a052c3778a1a8e1b1c1c2de8f328bff1c345c385390e0e17fa36dd44b0db51c36386815e8ddf04c435592550fee13a41b386ef08c253dc3148acd07c24bf22ffd35d179913ee35582b124aa443c2ea43f981920fe427d8a51143655dc29c87150e221c1c0a58a4f2b2e294a27dc3f914920fdc03684fb15aa2b1492d93072b0d13ee1fc8a4900da0fdc27d944b0bfe35b498390b717923c7c1848211211e052a85bc3f9149201b485b9249299e546c0a550b7a16e292227dca490e221c1c85b924887f329244de898312d613a429c87150e221c1c0a589bb24920fe427d85b92b6142de85b847b018542de09690b725d549265e68b89137e294c9248bca8db7320c78f44fb86ca0da45c440c9819213ea2dec6c90db513ee9959253179a16f40a5932b15ae56e43888bcb2b76292427d9588ab774cac2de8ad72b721c445e5814b0322294cac789beab73052c93a8a53174e56e40c891dd137d56e60a59275174e4c1c27d8bcb2b1311ec4df45bda6561c540c9837314a6292498395891dc60ebc2de87570bba0b2403880931bb156de91a8b7ca1bb4374883808aab6b038498a40c981921e3c0a540c981924a16a9c8a508193032494294feab6313fc51f5285ab62032438a8373250956c6064819329ff54c40a544df80da137a064c0c903122b5406481930f7b54e40a540c9a60e4c0c3de84ef0d8e2b3c56a8a1b14920fdc56995870d522924275869f0192221c56586290c5a53fc56647bda6062b543548a4922de14dc0a58ad30f7a4952ab0cbc900f62eb2377c6a92ac21bbaad6c19102bd56961c29428a19304c48644b8b8d3e1aac5c552eb8e8a4c9a068c0d125d54b1e72992c6ab2f0ac4959559597ee0e4aac7c2b1121129268858a49029614e48938b9f174a1c1c5d3958ba9c220443e989fc94932924ac4c4f322dd29265249589288a2b22ac4c12d174a4b84a678ba6a87f50fc698558795a62b542dc8ac8ab0b2b4c90c8ac8a7534ea44d9846b13614df6345937d0d1156060c783b0aaff36746c381df1ae9432e3c390caa4db3c249368f129f5f3ebc0f68f9ea57b01c495e48b9807604a226fc12309bd0dc61b886ad02621b1c17388b8826b061c1bc8134aafb1ab4a0cc13328320c3aabbca450266286aab9c5510bb555bea2791630dc5557e032951aa4c701ac931463b86be18eaa16ca5317824ade2718ae2a09b0c240c9944a9173054445c4ba18d9250b25cdcb9b08be4ada5cdcba108b22e6a45cd04d1171449602691252aaf02f43a0876a8f2b17a433886268e8716442e08fa70fb118be32c8599088e02fc31787950e85552e0ce809b00921c6aaa3c7c30c5d52fe1169132a88308b42f941c58096165c0f481c4a85708b401e9132a5e3078c2cb804d28813dde02381c283ff07fc9274df99eee37f46fc823f1c013b7e76f8eeb047e3b9a972c5250a521c6295ac27b25dd3bee77d825125693bee77d82371e49466e33d919aa5b308441a15281807a52fa93cc03f26bd3b2e01484351d9546c621a80f513c143b68768edf049e3be2876c23d04723b9a85ac205289d40e63938fa7a2be1f3a7bbcf771df608f47924f7784aa090477c4c05886a2782601cc0518053bde2c390b5157d3016602824904663be2602cdfd046237e2601cef71bf608f47804bfd87ee0232405c13110152fa61aa8be9161e4a4454748ed831623b25fbc13120712fa683389f917d2062463d847d08f2119c63f8c4921da31b25f4d30307120cf45e8c3551e251ede09887b68a8713142a14ae386c205448904a6186d22f424e5c4f1012523be389943091db033c97246fba61e136237bc6c70dd9150e0679104828346c40a04533a85614ca0c6c18d22dd0f4e31486ec86f702dc328921281871bec06184c30dee2b8c1bd818923290dee06184c90df61b2426786f715c6054c28a8a6106f6272c60188ed11de2ff46b28bf707a61a8c911842b0a850f4e5fe8a6101861bec601837b139635945fb84c90d92133c37b8ae302a6145426188ed11de483423983d317d11bde37b954a97e30d5482846f781861bec261946086f71bec06184c30dee2b8c1bd8bfd032246521bdcc0306f62f66034815e8def0dec06186fb09ae06148ea833d0dee3c7a37dcc050df62b8c9408f77016e2ff406184d317b2272c05c8bf121de551c5f44bd986f62f640c88fa718053dde06186a70fdd1bee37d955f17f91bee0a980c309ae3ddc93c8185139611cc2a186fb17d149e685d827922093dde296837b0e323ddc2a189cb030a56927bbc15301861bec5f48473139606148f546fb89a6132498293530b4a1b2c35c40c3818649e44e540c386f6300c53086fb17fa3ddc571815311da23bc0c2833d1aca3c7c5fb871925b20e14061527986f62f64601955724f21bec5fe8a61180635945fb848b1eee2b8c0a986c926a6150a93cc6fb17fa11cc5f451e3a3c60d5493c5121824650127bbd54b0df70dec5ec8a612abe2b8c37d8c0524fa300a37dca612abe2b8c978835d0df62fdc09184e302a2501237dc7070d921bec47688ef09de1b748908f76aabf557c4208c04aabf300c1bd953917b1555ea9c8c04aaa704b4959523ba46a48ea755c12d1d55552e9408bfc86f70decaa58c0486f70decaa586af1809552e530944515c604b49708c02aa93) (ReplayFast.packedGroup 6 0x24ac28f86ab06be39fc456895102a6062443e84ed026248ac3c390c89cff147c41d892b0a8623dc73f846910dd39fe73f88a91e86208a73fc9e50f2e477ca70923b1e862b8e7d18958909321247a18950926b0ac41c948e18022008c00f801911c123de2a1886f29921164232893491c3179c7d188f6917b3a6c4564543917a147c495886f0a8654e40d994c908b22fa245ec543125620ec45e887911c253244998ae312b206d403d88a895c71aa4a9b91fb11512386495851f107622f44708947aa722562470c83b117a150c8e386c190761b0427889470a3e21e449584ed15c622a2360c51f108a24ac437801f003254e44ac85290d6a4784a8b88a9032e038c1b080b91cfe0c7c7404543925620ec28f86c1117a23ac43c83b707764eb4499835f00f622a47d1854312b122f6a6c88bc8d8324ac41d851f10de1b0422c94c911c1475e42c8fa3110924b6278920c8d831aac27283b70022008c1dc801f003253244f287990f361f4c90486c1217a11642d7946d125927961af90d0927b21547d18822917b0edc00883b9003213cc91288bc918b0edc1dd88e128722312495c92b12aa24de4378459299224da495c83b24323d0c427886f08d22572493c9e50da63d7a259c3630965237e4958898907720ec46f886f127a2494232892692573e8c495493d90de117c49e4e9b9f46258249ec8df107624f26c5c1312b25237e46f89039ebe062480a48df91be20ec28f8903115a25744b094e1102646dc4d7887c920721bc48184611251240e437890308c22262481c51f11be21bc48184e90b7256b423185b510a9240e49594e1102646dc4d7886891bf147c46f88691f4654c444c48df9076237c0c8870723ea046c91f48df9f460064437801f01c6004400c808d1da21c1c46f881d10b221f405c8d8b1d35237e46f890308c22122481c06d23ad237e4588823115a01b42dc8dd89077240c46f8535295a21bc22b846310752486a9c88b491bf240c28f89290a5a237c44c807b295a248246fc92903124c0c46f835f24921c2c1c28f2ca49354e4495490390de240c49284592992248291dcfa310a948e609d92d4920721bc22f8902a40f3fac80b8235212d240e4818dd7a99224ca481c45710dd22f604584128a3f147c90388328ad313b4931451f9206243c28f8569112a56b448d451f90de246c481890f123e48e428f88bd002215642a9854b0032219490e89171e86175c32985bb0c5a23fc04880711bad48e635488951a3f54dc43249039236419c5ec88948a3f2194903883310de0edc28f89170f0623fc22b94c91205147e48d924911ba04c4355923b0caa13b4903883310de147c91c8ed111fe0f8c9ac833d1a3d49269038833123647ec44a815f112a01a40c8890ea47321bc32a9238a47719549038833123621bc2dc88ff24733d0c232890ea40f481c4378469122d481e48d886f00220064903891f24722e3444a93c50312058a91cc467121d2fb61db83bb17d948961db83b92471481e9039225121d48e627993e4a44b1c2c437927508c623fa903c46710dd47ae1ba93c311d5469e7948efd06923c42798d4b1276d32be7ca8f3116f52516233846513d125068a88cae91cb0d8c472490782624d5c95748e58d8e18b437648a1aa6222a2437c8e5120e25044378fa3114121be43788e52a62241a4a0c9452a722502472d1a711ca492c4a2886f12821aa41ba95371141469e4a0942f11420df48f58944969b2d347514efb841e469a76fcefb1dbd47ae1b6854310dd4786295813b2a2d1416285850509b118ce0e482e28c6318c429f86328c17185c30551d38d6a1c62317c5e10c5d435e3479241221a04dc01190d6a16f095c94050738bc653a26d5c0e91a7d292636388c723c2510a4d8c62d1e6d219e27092af2466219a2ffd22522d112ce273838f0f2e1e643cd91df246a482425981448a8748e4957437b859a47aa0c5c6c71b5503261bd80c90316150c3d245bd8a86473a2b4c18b0ad10fe62dc8a3e819303241bd83f90bfe062438a814b14921c1c38885bd14a2294c52784e9136116f60a584eb0b7a26f44df89bb13630d9c2dc86c7147d17fe06485ff06f50de626283791d9d1b6e098908e8bff062436d45bd8b7a04c4993924923a61d122deca5117922f3409882b106ce423a27dc36702624c9ca7b874487f30dec06483f9029606245c386db0e0e54e45c443f981921c540c986da86f70fe40c985ff07f203240a5819109f616f41bd942f13790dee0a5819109f616f41bd8a4f0e22052c87484c309de481c9ae942c86f7052c1b289b124fa0dec38895b9240e2dfe26190e886f714b4ab08bcb0e0e49d45d1806d08c6438c1bd8bb6936326c45e49219174926c6099932727321d122dec191135a030c522921916fe01b4a8d8b8689f7052c32a90b709f626b4522936b08f6554c5bf870d171113ee32a814b24761c1c27d92750b7a26c42dc833d20e513ee1b284fb056217545fb9390a4770d94099923b056217549598bf714a548ee4b5927d137d42de4de82b129ce2e1a847c06d09d648ec0a445ff87f2032456285ff1306423c0c9814b143601b4275813102921d143c38ad50d560d7c864508f95aa286c2ff83f90192064c56295851592260c0a582b10dde2b5c386c70724e91bbe1b395948bff06441fcc0c914920fdc1fc93070bfe)))) (q (q (ReplayFast.packedGroup 6 0xff4a128d00815f0a742b281a904c501e63d78cad19e600ac0f591330ec61f143b087b30e5a1cdc3ad915f0a5a15941168ca70a12121424584bd21d203e403c8d03025e0fdc1fe8d010afe0f5c2188441197619e48c480af0b1e168c00281c319d104be67c80f9005607ac899875d0ef61d843968565045a3ebc03b8cc9009633a410085a3051a33746838d050cb20ad203cc0f903d600ac2b6866908023ebc2e085c3090201dc03c84830b2216542c984ed083e04bc25d87ad08911ebe656802b19f21ebc81b81dd042607ec8998d0319d21d84025872d0802375c65d47af805619543d78d050ae6416c68181ef22661d8c3e28d0b0cee341c2c8947ca0b712f433f90e8a06f416c81b51338aca08b48a95037995a00ac2b2822d206e44cc8a9d0b30aee15b46848cff1a0544ce28484c70eb61d848af872d218e3324227804901de268c4d3846100ed431e13e82751a0e520c67450a98b3a3ec282dc2bf0ac940de65684c7097a07bc0f08d0319d217742d19599082515962b2830119f53f1e2bf84129f83123424881a300aa00942868509011603f40534fa7892222e2721c9b119a12b8e1ff8ae28acb34242b286d91a151ebe25e867d21d115962b287af19f533fe247848b1c8515962b28d088df314340b245658aca33e468583a31a0a15cc247848b0d4a15f42c486f91a0200e4681856519f21d5c859821103f61d6c6568fa719d11be667c81dd068515966798cf9091633ec12185651a0607b43ab830902960e2c67f8cf909220bcc1808cf71a120c548c6456599f6090c6858cf9091e122c7e08ce903be1d5c10b8309195a052c015838b19fe1be4683959f0ece1d7485983010aca1a9468446f98ce61be406487189f8333ec1218cf904021d5c0f58cad19d60c5c1798cf69f63123c246857b26f53ebe02480ed00ed3e561468d069ec3039c0798cc904f233ca3d7c251046e341225fc4bd097d11fe1e187af08fd3d4e39980ac8c5f03ac3174f43809a111c78cd4770ed61d0405f4e4187fa10d44d085d313c138561188e629c0b381470a8e1f047e38e270ac25504823f02702ce411f8e08f4809422f845e091412682331ea508be7028e15045e38b2702c235048e3812778cbe918413b4623c847d18893a6e24585149887310c23a847113cd310e4f0847d188539fe73f8e75086e42a2740c3fd236139fe21984351cf532be73f8e5496f732bc5bd8f949cff10cc7284caf9e3232ba721c57d0d4938462f2948322a608926ebc02901ea01da317c04d012e18ba655c6b123052fb67218e3c878b0ffc1e2480586d22012191c4d706452b8e016905a9487139452148e180722382167c4ef059d291e2b893e09363040481b4977848a467a4a8d4c925f5249600f8924927308d49f8493780ca384231bc42b0c6d073e01e90c6827b04f40e745f7a98a05ba225c5090895029605285f683b355140ec4933830a0422495d50d29c9249600e937691ef139c94941cf8102073a3a5c56b08720f1c332874b0c0d23862bc9361033122fe45f8d1513e122fe018843701d602ba44ecf7303d23cfa44cc1e52afd222644c88891ec122667d78f3e9113077c0f1900490fb11644ff486fa88e25e45518475151121268b09133108b151c005822a907715cc8f6482da16614eca37482382763a923ebc3f707e91bce2a48fb08cd71944a914533870a194407085332a461bcc9cb453589864bba14ac4f31de105be14a816f0a6a1e3c4aa4535852a24da1bcd4cf12c90c4e3638a46852b1f5c335837902de01ec2ea887912661ee41bc812d02de19ac38987d702d221bc2ac801f0032256436386a906de26bc3aa87590f162054378862905960c4c0718845052a02e42b48463045622fc492861b29650c4e15083730a690a5614a8297037a0dcc18988ea8faf19ac1bc816f10de1c4c03487d7025a4b844118bed1f1a116449c48238ab21574011801f04560bc48d347d78e263ca42ac801f0fae08ac42e8efd04620b2c78347d797da116443646c1825a4b844ac920b24961a6440188ea8cd719ac1bc816f10de1b04232807b1bad1b0643e812d25c2533c4b0466b82de150e16d811b03261c5491f4535a85e23aa1bcc54306f205bc437866b299214d444e8459115119ae41185d508ce22a22eac7130fad150e2a183788aa70834188454382de1c4c28fc18712ed0de60b7851f0326150c1bc916e8a8722b40b7851f03261c549e48ed10a864134655454383261c549e488990b722164008801911120244335451f90de147c45484651159147ea22816f91ee150c495883b0a3e21bc2ea855301ca20b40b486c1076e0ee4279816f10fa508ca8d416f817205bc3ac881529c20ac4484870d110920b62ea892b1076147c41684f310924c0c8ca8920909320b42a985d50a8624ac28f8189115a0ac4a8f932b116920b62a988f70a8624ac28f895111520ac4a8f8ae28aa7175447b8543125620ec28f886f0ab2154c424882d11c222a442281b5030a194c4ac8719136123867a19253104520b61db83b900f6375c2798f430826557c40e45d591ee150c495883b0a3e21bc47085d500f6375c7a1882d26ba3d0c38688548bab1754462d42f0185175605c816f22461e5c1b0807b056254042ea88c491c323dc2a1892b1076147c73f80c311d63d0c41682b12a3e238273fc8f70a86) (q (ReplayFast.packedGroup 6 0x389621b8cae9a63542c8014bab89ce4b0235cc68d0d71280e2a495728543389415044ad82b634c437142e18096165ca1b42a185420d748da81191c620b84256941301921c4c7ed9349213e280c2538bab00f62f12501c18f2276280c389816319062e7419f81551b4218243098157054238c417084ad28263f6c42d885d209d427e0c7913b14061c4c0b18c83173a0cfc0aa8da10c12184c0ab9445054238c417084ad28263f6c445888d209f4f2c84f821c895b12b42c581bb007a0b84827509fa18e5372256c5f30e261b8c15484ac921733d480b890b1c8912b684f84ad0612280a863c3b907764fb40b74fc59f8a38fc11e9010a147403c71e823d1f85427e389956ea0cb08cc1248fe2a0b70ffc6794cf599ea3fac1248e329fb70b847ed818f292e04327edce3122760b84389941320b61d5c0c78fdaa0b7280c1708217209f063c086500b9ef2402c6df50478e821dfa803d427200e462c80b5007a09e08c47b14fdb9fb633aca684fe987720eec226816e9f933f247f48e37049639527f4c2550492401a7e4cfff1c9a093482b4f418d9a1b7a718c713031e3d0471286091c5b08ac05181629c4b1c4c30d95709c2b069431c4a6594be29245324ba98d0e16743454b9d8d961a8436e4b9b97362ed45d4846b173918e6322816f0c7138167e48e051cce08cc7f44e05849208c47184d11aace3aea67ac233046239a2660c50f0c7a4b1265eccbd1a22330411e8cf4997b381467e8249197938161198231198908d670282351c4a08cc70a4e25846a3f941248e2c846b092c12682351c4940de2af86b1206e0092821c2e9066940de17486969fb748dc7834e07807a056a117c22f1c0d387e2f98e1e9ec30dbc5674f4784663aea75bceb71fb60bf47e64e1fa87e4832703cf611c0e094c7a34e079c0e08ec70f50058d9649cc3664fc783f245227e0c5810bad14d629a91ce9f2b01b455a4f1d8d9e1a343814f099f82058a772d44b02513a867508f091f621fac7724f099f2a3a867898f0924da0bd417b8ea129f63c727e0c51328753b967898ee505fe3a827d8cf131e3a0c047724fa78a2256327cacf952866443400693da9f2b0104194854922d13dce35687550f164322378d00503d63dca0b9c44d089e18a405b81730de13d8611790469c874154802838b20c122fe12988be9a17536c0c14d0982a20d843fe838e9a0f04ec1bf933a9a0b531c974936499e3195c6784d038ae200cc1e14d018b0e09749408d008e533d4c3944d0184ba452c8988209083133fe2b681ef216533ee02581e100ed33e611c823d19bd33de2a2948e99e707a46684ce998b20efc6494cd58c4a10f2668c02921450c7e18f84d8999f160410485d8999305bc9c1865289bb4fbca0584dd09c62a92368c6cf0da247c49eb4cbb8fda0ca45bd4cad9f8e1772470d08311c2410a653c1a3034a0a4a470c34b1fd52116831865720c91ece19b930c8f5f15fc2be920c811f003404747ad851a3eda3b1c7910f2d033e09d80cf03051d6e24894ba8bf30b9c81845c38d8e0d8c1c78b3726a21e6a2cac3d9108a0f5a2c9d165056912360d2848f091a17bc94a454183ce51320cdc04d0336457c38d854128dd163e24584c7097a1acc549803f0831159602680bc893700f4105808a890b1ea439c80b48907048c1a04481a2be567a224c0fb2a0d098e2458491007a04a2100d43d259906a610681b8806b33ec247849105e233dc01a8cd509160bdc9f48d0880f353ec0b240358916124403c80351172333a01accd104c6332401a82011a0606a42248ce903c6165c026849b2265112603c810119f208440498201098e12f47e0803f082106a62b281a904bd098e2b281a904c6334412f8cf900f234040d48565089201441008d03045a123c24684c7099208444d88093001e0fdc65d827d04ea16b467481e311c210e48668d0484c733e403c83051a12014401a848b007e4d141fb8e430402340c2b68cf303da44cc3b182630f8a33a4a3c8f94889303f412f443d807e1aca131c2011a0601e401f87630f8a15940d4848b19e6098c1ee83f70cd2107a131c58504c5107e2b681e30b2e1702100c201199e33fc1828d08840301e42458fa6815f0fdc04940798a12131c25e8cad0402107c66480ef090201e42bd857f1a0a10f4680841308660ff44f04079840232b403c81e119d2168c0d180af19e6159424182bd0891120e33d86750bf101e62408cad083e33240778049098e142422780af19e633e4100821300f200ac89989a3134a1d8422f909e8903159405782bf19e5107e65680af19e609d467481e10056107a224ccad03c233a40578cf300f2142c26495110e32342a100ccad1a0610046818201195a00ac0f791330ec61f142b680af19e601e467c850b0992112468385910b82195468583a30e3232ec7b087028893340c10080e5015e33cc03c8cf90a1a132c2248cd10742065c13d8182889302bc6798d03195a00ac0f7841fa2661d6c8af90c6840332b401581ef22661d8439680af19e6100403b80490096332413a8ce8815f32b40158565045a07ac899875d0ef603e40578d07025f198415a40af995a00ac0f591330ec61f143b0872d015e340c2b68669080217047d7859719920a3467440af995a03e401581eb22661d84396848b0b3a02bc7d881a3001e33a4025807707ee) (ReplayFast.packedGroup 6 0x34de0358f94864b0c9486d8f5d1a6e46ec8704eff9dfe2dda870cc7b00f6328a86dc32515e22c94a9c8b22864b0c940a891ff1a6e0d8486f8ee397ce01ec5ff4d37983601ec61a4325914e22a4819411fa5de533c19281511e524d24651836f0d8e047c98d43258316533c165901716122c945918f29031e0c947718ae106da1c3a192c991145234dc55e806b1b9a4174387809306da2b8486d95351f6e2c6419284f121b9436e0f381df03ca42449598f86963f283c561c07b13e5062e99291f126ee062c5618f29032254c458f4c7382a247da58fcb1f26f62aa490e8aac963f01ec5f486a918e64dec90e8a8a958729cc0968f29032227f461e89dd1ca6436c3a284af24ea497c60949fd80f6560a0c5cac313fa064458f92fb1652062c5934b1f963e265423a8b0c963f49bc7788475132d27f68e7944b2792136c1bb908b163e2bec4fe8b0b21c22c6a57dcb0d22de2c724fec36329c21b1c51f88110b721f4c4fe8afa95872bcc5618191130e49d423d8ae89587512c9e4837715854dde992937723e129ce534807b14e54dee4be807b12e54dde9959358a6d7048c27193f4a3e34dac9bb8f29269247c29bbcaf1164a49bc59151f1a3e230d29b5c6c926c34ca49acc33d20b94c969779324a6af08e47344b1f961e2c7c1df8b02a64b533c992535184ee3eda992cf29031e4c949a48ca326ba0dbc98d5349aa5231ec3a38a88a64b2c84584847513214c6e841837317fd4c364f9846918cd48ae1c080c295df425c549908a95872bbc8454a7594ea4c341b18ac3132e01ac915530d933a287a53ac361133a0dbc53a52fba5f60dbc1b08c3aa5fb0dbc1b08c20a5f72bcc1b18b28a5e327dc1df89eaa5df064c7945151a2a251ea975ca89145201ec5524aef95de2baa966c22d0dc21b3479852cb848a3b9a963ce4d1ede08e47eb51959e4a46547734fe79c9a3dbc12990569e8b07947a247fb9f06399411c8fe68e1f4b1c387839b0ff54b1e789905d073e41425a5c2af200126765a5899d00e227425a5c06d00d62d2a960c4252a4d1c3e3879082a5770e8c1d08f28a5673bec6e652ad87360e747ff529b9ffe09147b74bf990122fe294ac6a329e9342e2958d0a89730e3c8878799097248d49ca5293846637f293bd11904d149ce30790cd270e4a6a936c7110e0e2ca2931c4ef076e530490686d921d1496e99580c2a21f0e3c88790c2a4ab18748b652499fd2503285ac54527ed1bbe38986ee99e3159c67843c58ad60f1245fc097117d0c8e26583228f0b0a143c245358e0e14d267fc02b19fd340e21c8d02819f0dfc0674a4784ba42d24bbc02d148d24962b689768a07004c492444b8a06112a91dd54527811d0e0f487428e9709343a5512581364492755c56d25e136ae1b08eaa9aa33544a3880ed1b5548de1c4833d1e25489635b9224a463460420c522b86c228ba912c4d30d624c6a6adc0e91ab519ae35a866a97431c145d0521d8562467a22ac3b907761152368c6d1246147de1b09578a3e32a94a988b22a3df4b1496b51c1a3824b2a899c3672265437624590dca3c3024c6e651b3856246ca8edcd6b0f01475659b838f097212bc8fb51b1889e05ba8d6c16f27a9469e2899454a33f0da4963519584a637f28c6c44508820f2c992518b84de3faa8c4d4a32179188e3119464a2df0efc5805165aaf63c3a8a9c585082944ee67a9016a1971b2438150c5a5de183c91147818ca205bc8f844b185620ab44d2430785ce43141838781096212bc865510d86ca4ab2870c3bf15fd31d695d8f0e98e704b4a964c718c3a1a12637c5bb29da12e4a0a4c659c9a0e947344c418a1e1b720b9c1510d8e0dbc0b94c1986e6534a5f2c71529792c1e886909a8ec70d7c1aa82e70ec60e32543c4b1095e436a3b1c763069d23b614481068fc711f41a0470f874a3c82377c2d7075d115622a816e8c231844114826487c7405c1d28f00831b139c8ed91330262204491a80f9029105ee0bd818d183105ee0bd8b07030e05ec9338b0682f70f8c63a836f02f631bc5438bcf18e513ee870810a87c70f8c58387e3299e30621f1c18d06fa30620c6c355227505ee639817b160e2a1c387874718e905ee6398a870e1e31d427686a902f631c490e871124320d04620806d288a30644768be524b60d9c27d85af0db60f8c14e936318c905ee0c6817b068106363878c75150e11ec62084f3031a306447682b10dde2f920bdc17b24ee31942308c408e1f454c387924b160e31cca178be4a2a730643f189d7160d44ee3f18b07227631d48a995a50681454e89d8c750fc62c1c0a9853318ca454c2338c6ea2a71f8c583913b108231d23f1c7e318de2a1c8a98c728fc731cc8b28c7122de31d43f1870b23fe2f928b2cc73150e0e24ad691648fc71f8c1a0878d18de460e1c495ac8fc703945438c730fc64594638516fa4fa2a1a8b2d58f06811f8e09691fd0eaa1d6491a881529c231d438286c922a631bc90c8c4123de4c9c26187e30681454e1c480691c36057c1a048ed950e31cc8a9834124fa23b45835153a4a62c1c8a982b118e248646208c7323ba2a1a8a9cc732aa62a1a89dd26f18e544ce8d691daa18f04ec8ea509fa13e431c7bf82551c25431e12882531cc1427e73b8f93049e4232827c1e31b0d3f6e0d381a11d5138c66e68f8703de42421bdc18506f5))) (q (ReplayFast.packedGroup 6 0x425c01983bd082a10d405a87350e6244dc3b783c30a7a3afc7f58d83096f174c46844858066093421c84851a050c16734901701e600cc7c38f3b03d606649438761000a52220e0c1c1060a291c82e430583823734734803300ea0fdc84b85710872340c3d387a90fbe1ce43978305045a09047f5826b1f6e282c84881e90b2e46e42e08e970cae0a2484c430596a202cc74b8099231507066e68e6900ea0fdc7c38579023a03d421a9214833b09d474b40759cd201d480b819d0382422c8a78e3b1f0e3cec84880310d0224920e0c19d00ea405c7348305038212dc01e864f02b708b40ad480784164172327c03321b6193c39a8731226e1dbc40390910ad60fec1e148078cda3ab484c871b9fd60264a3d44b7860a39a4019819d00ea405c79d86811f0e066449281dd03be42447db857b0b46176a0e0c3051cd2067403a9017096e360c7f58cf5013200cc07b864f07821cc4848876f038251ec84c44b79cd200cc80b8f871e7612dc340c7610e6e193e07b90db016912de0cc892503ba077c8488fb70af6493a0e0c59d03810c167349097087215c403a9017049a00cc0ce811f0a5a03dc33381ff016a426439a91371a060fec848859d060a3bec7349017212e0934134864517350c165d682690383083c25b419d833a39a46e68075202e047c083810d030a0704327908b229e3e1c0f583051f0e195473490970d0e10dc89782890bc63faa327c3fd086a2bdc0348c468383034c7e7419d80ea37340e0819c8963520449241c1a02e39a407981c12116453c182c58526be3e1c974800d1db20c145838ec688134554238880683830ff4602419d9b9a01d408f8e69202e425c12680f3086e4ea44f0826907fa29da03ace6900ea06740e0867b023a424493c908b0782039403a8e69033a070486d867b2122047401983c107f615ac07583c31d2e1ea413784090e723fac7c38239016507060ce8075038239a2204c2070125070684b90db0382039416c80fd1d2e025c20490910d0209dc7db83c12116453c7c381e3117d0f061fd83c0881319d471d94972132422c7c380330ae2094c0ff41c1a1b6425c0e090910d0210244f083fb2116453c7c3809304a60b4c4d9440981d609f474b41ff816a44f49c241c1842a024a0cec0751cd2047c7e790db03823b4484b9155023a040407e8167033a00ec7c3935f211615e490a83fb212208542bd91770812114a0e0c0751cd2047c21b8ed121d6455203ace6900ea070484b82cd03fd0f0621a856b242907fe6e680f50cf6424420089e1086a422c8a78e31058e267a0e0cdcd01ea10dc0e082cd13c1070621b80f50caa00a420083fd2122422c33a914f21323e1c2f082530ae646820cec16704ba48f491f40759cd2070408e80752122373408f8fcf01ea10040ce8471086a12c44f4908b229e16149af92e902ca3d749f3851116ba03fc22882d11729067620080f500523114056865d0e6a42643af91371d96422c8a785851f0e2e541168cfe823b026404b8ffa80eb15eca558feb1b9a047c07a807508e211ac21a89e92116453c7c38f5d04722d741688ba280eb373407a857b03fe3edc02594ab1fd602640ce8029023e02b439a8731226e1cac8aa80752116453c549935f1f0e3d749f382392a8603fc74b40759b9a0ecc1fe83c10e360f0c03b8075023a15d47ae8ed92136097491e41c19b9a39a484b84370382424433184011889070608f8fcf212e0704116825304823e1c7f58ccf04de1d2432741c1886e047c8b780e5005202d439a875f226e25dc845914f0afe3e1c0ff8573038247928b7c0f5086e45564fa847713c143ae0808f28a1b710dc21a909724f2422a7fdd18b1d2d3d766e68f871c6207842bd81ff1f6d34de1448e9696a3025c07380aa963b03cc7344aef8b4612da53bd14f211527f61828ed88b3727f4510404f8b36013c0e144b1886e10d45774325864a46cc61982af16a10c9650684b113b1047e08f8f5d064927268af9154864b047c69b83248a3f43d47db4325823e0c947fd851f13920dfc84192e714ee2c741b18a10963b0dfc841851f25ce29dc1b18c7b08ba322a53bcc1b21d627624e4cffb023e0c9453b8b1d2106436c53b916f139246bc508516f9d2e45bc80b80e91cd129de794818714ed45be16382cb257d436e0bc8f289ff7047c59a83249f2b08b41714325823e0c947aec1891e51137e7fd8c4d08da319a192c32509be34dc08f4325864a047a69bc1851e512e3623689f2963b0d8c58e4325864a4b9c9ac4b1d86be300253bcbd714de4f0c61b45b782a614ca26fc4df18ee283422e8c8689bf1b0c9864325830e3ca20e0c1e11f6d062e0908c9e823f062c08f832526b23d740e084df0e9a16dca98937a8b6f54c493a815106c216dc4fe8a7708de2a3253bc07b17d228d65c68a8493fb29dc54045b78c8a43a42608453016e537c07b8e688b6725bc533806f1469137e93a874d14e604b44fe8c1f13ba11bc60941c1a4ea1d340e08f94859f34dc510806f143107063a690db0e9a0c2c93a91cf22de01b46e68093058e072480b8fb7054a07045868b2b06c61b1c26f91d5163a046416741c183ba417410b820b21223e1c2d985b703821d9c3ae91e51cd1473e51791bbaa7228b286dd0db132945be581926f1601436e93789969f2b261c575846f15d13d769ac93a50649) (q (ReplayFast.packedGroup 6 0x3edc0ef8e69006203dc2c980b4829f4264023843105023fac7348031029d07fea3b941f0159066e40381b6829f02648a880b2825f405c0238431212e04bc84886650ace39a412680f703fe42640a78fb703ce165c87a819a83ff159c67881ff0fd2000c29dc7370161053e84b9017051a3a5c1418feb240e053a258c0e921e904be09782b39df6013a123d091037f39a407b8031240a24920cdce9705123fac2f193b90eed04be84b90170cce3e1c1238573008e10c473480f7006202d40ff87350e7242643af872313e218040ef85e3025e3eda0a7c5e3225224e2097c2831fd5013e80b8047086237340cd80f91cd233d4027909103e210040398e97050233447db40738052025c39491b8809f37340239017025e053c0cd822d1cd200a467a80f9086234cc69a85af1f8e3edc02581e50566426433682891d2e041c04b80ad0e6a1cc438f872b0e76013c0df8dd700e602fc6c5846114250ace0f2804b1cd2567c3b5872d1bae0ff48459131041a41720cdc14f025e373480b8047086203e47348029016a1cd4398871f0e561dbc0cd82b3212207c42008dd70b221a02159c047025e053c80b8dcd1cd200a421880f9016a1cd438f87310ede066c1598feb1d7e14fc2588fb7009607940e144b18cda16742f4858703420a340fc9177081343c41458cc88567053c023812f202e37347348029086203e405a87350e3e1cc43b7819b0e76096c1448e97020e0a0c02480971f6e03240f289b90b22117c05f419b9cd2373480b90992b3e3edc38d9099202e373407c825b05023a5c0839213088e26d20a7c12f1b9a405c84b8e69049a00a4023843101e602d439c87230e621cd438f872b0e6e1dfc3b790731fd610c4126840921321cec079802905123a5c024809705063edc0f281bf033601cc15980bd0262053c1b288b688134eacacf8cf10ae215bc7db90912116426c0fc804527b504be6e69017008e10c47c3802b03d639a479d80f3016a1cd439887370ebe1c7c3b7877f23da14ec29e812f21321f7c14482831d2e51bc7db412f81e604ba1e1c02b291a33fa1e0c56d0b2e107c3ec87db22be1d740e1800121650c1620481c188e63b4208fc87d13e901d607682b4808f39a403a83f70382422c0238585060a00fc71d9091023e3b247f580990f4e405c07b86690d1644ec15a877d0ef21f743b782250a7a14fc2e0411f8382422c1828e3b212201d4023858507ee39a47c3811f045a3cec11c87951fd64264137865d1d2e09ac7558fb6823f070484583051c764244734803f076e047c1e0901701ee07b433484b0878315b47348031023a0f0439a875f2166078c82e8fb70346015487c89b102c50f06055847301650c160e0908b008e0c1402283c3202e3b2467a80471b9a0c140e0908b008a0f0c80b868b1cd203cc03a802907ee047c1e0877f0aee1cd43958dd722d6012c82e81f51f6d1a2e0ee916a8aef02d423882b4878707048458305008e09742f943059cd2373401481c12116011c03a83f71f0e0c1480b8f3b01e607ac1e18f87216615dc84d90fb1d8e1a3c9ba43c180520f022c8c02916a2495c7d743059cd237342c283f70b2203d418245919f0e373411682390f2a3fac84c85ef04de52ac8cd8e970caa4244718856d0b2246e4a1a85c0860b39a408e8f87005202ac39a87310ebe1cac3b78cff21220c1474b827519f63eda182c67b29563fac7c38e69237244b40f08304808f0704845807507ee39a484b80471c7610dc84886630f5a20ec80b868b01ee27d4044915c9077081c8ae402f8132178c76c8601005e44fa3d6d091212e198c7348f8704a620ec7db87ad04d21a2c5d647ad8f5a067241dc1e3083e39f44f847ad84a600c42b380eb117e07fc0f18305a6a24262023cdcd1cd201d40e0908b212e0c143d69017049a20ec74b80f30b1a011454d81a100520edc1fb8437016a1cd439591690be607741328dd7013e011ca9291428f5b01d40e0908b1cd20c14a2087ac90770704845858d008a39a4014807507ee2d4439a872b237207748b447ad8382422c7348075060a16340228dcd00520fdc07a8437016a1cd4395916903ba07cc6eb804b1f6d0c166e6802907ee3e1c1298305202e03cc0f5883b07871d841e0c7370e5a02ac0028076860b3e1c12985731b9a00a407a843703fe02d484c87350ebe42cc0ee8e310afe19d43b441c180ea07041fb8305078639a480b87ad0782425a344c03d1d910f0680b8e6901ee2344116913b292e360c848868907820a2404b8e9691a310d407b8033096e02d429e856b0e6242443b78ead0fbf3afc7f547ad87ee15c412684b687870c140e083c3212e1ea62c387a784ba4a021e1c305038201d41fb8e69086e0f0c1168241292e3fac848826f1d2e193e04b864e8787340c3d387e90ae20f0c9c28099012e426469b8fea860b39a403a83f71f0e15e418290171e7612de01980f7086a4dcc05a43059cd201d418290971f0e047425b822d04723fac2f7826f23363a5c848864f81d60f0225bce6900ea04747c3857907ee10d41e1c03322720f0a182cf8700660fdc21b8d0304a61ea439c80b50166026404b8feb1d2e03dc137901683830ef403a83f71cd237340e0901701e60c1424290970c9e44ec6c184b708291a0602587ad1d2d193e73480750382405c1fb8dcd060a0fdc6e680f3090a) (ReplayFast.packedGroup 6 0x48cc86148b781e203dc69e487d81ea378a416caf500f63082406ca73143d201e0c48ecf098a1e923f4c18926161e923f3c0eb1aa91f963f2806b00de2a023f2c9eb00e225f23efd37b12cd159e4888a40848f159c12345db87ee176a3eec11f14191f6e74482391d091e9e3d38d46878b00b41e247d988ba11cc61247c3987250bc57944579f9e316463b8457190d045e08b82ea8f5b4b1434b90cc89bf3f4426f47a79b2a08e46bb47a39c3a39846a38ae31cbd1dfe7f182391efd1dde01e91688edf054c1c3475d87720eec8d8474380264e9a39cc00d05d51ca666f8d0f048a330a301c60302cd1c8e6fa8e5f092a399a38dc0f51c711bee01a8cf919851a2e7bf8e6104723f8a344cf7b1fbe08e472e4681a1da37f233ac6212189181e23a8c7a8c0705940a981968a7b180c29e86068c631b24a1d460181fe3c922f0c0531019164e3178e8e8b23012c06045779b2a371c1208d468ae711ec621453b8b1a01148b482d30375147e7b781e11f5110264d08b5700da28e2198c331210a10046e1433187f60ff46e24311834e435a145c5bf0742059a0ffce951bce094c74241bf8b021da20cec52b0df5060e9879104825f4c3c0c1411d807a527a05ac809066102c69dd9304800702c400180b48167038c0599166818300a403b40b380b2038a027c76f2659011e1fb83da805f013c059802f01821ea412e8dcd1416424402381e926a1011e02780b3005e030412e8a0b21221ea46e68047086239a408e802904ee3edc02580f5080202b492b8076818302cc027802f1f0e03040ee82771f6e078ca2c909081833e1c01780b3009e011c21880c11b9a06747f58e69006208e414587350ebe42cc0cc856d2116424410a840f22ed03067c380b3009e00bc3388047086203047db804b033a3fac7348239051607fc39a90910e5615ec2ce8dd707ee54f482e402f809e011c2189097025e42442b38e690812147c0ee81bf1b9a1114331858d226242dc188822d005e3faa28fc04f0166425c09790911cd209dc7db859704ee3edc13e8e9704e23fac2f1824122e506fe097909101823edc0238e69005210c40df8e97012e039c05687350e3e1f3a0dfc04f04fa02ca097d0970166013c02386750b3a39a42048ccf025e013c05982711fd6090404c8047086200a40df4409808e39a484b84311f0e094c0ce95031fd506760278271016504be6e6840f088903060598277009d02ce02780470862426409780b30f5237340609091033a3edc0f48e69023a00a4a4187670e6603d4056419d81824244027812f01661ea46e6825d008e10c40f991311cd2422c94f811d0ad64854073819c8183013c09780b304ba282a059c04f1f0e02cc0608e9704de519a060cf87081242440608fb703c642640278047086251dc3b387331cd2047401880eb015903067c380b30182519a204c0b31f0e1024a3340398af200e40f0804b07fa1e8ca344409808e013c0978f87232e3edc84c843104de3a5c0268e69023a00c407580ad0e621cec15bc447017d0a5e02480ef017d07fe023843119fe0a5c3b040b39f0e42640278047086202cc0ff42978e6e0a2c73440b3809e3e1c84c8047086209bc74b826b1f6e0134734811d006202cc398873b088e03ac05f41ff9cd23fac08e85e529e20a2a097c04f025e07fc1169227212e0a5c7c341ff825e08b484c9097056e07fc7f582411cd1091e200874283ff37340278047086209ac7db8409212207a47348029048e3a5c073809703fd1026505804e856f3e1c09782b3a12e0a5e1298e68848f09bc027412fa132425c0278047086204bc8488cf10fca1f9c3b79137048e0a5c6e68207007a0acc7f5912d140a3a5a159c207216e095c2c5858d2136422c89a85bf1db10a5e84c8047086233c43f487370fca457c14b87cf1f6d0a5e0278047086209ac7f58e69013200a40594247a132011c2188cf10fca1dbc8af804f1f0e091c7f5912d1d2e09d47db81e326590a2e018917e848f011c2188cf10fce1d7c7c380c11f6e078c4f88e68825f425c09792b3009e39a402384310052091c1048257229104be84b804708623e1c7348031025e091ea7e8fea837f2504059412f808e013c84c812f212d066e4fe909a825f3e1c2b985e1086209bc1358e971f6e166432c9385088e551c3f240c184d6013e027812f037e00f42c380c1045a066a0e1c0010385030680b8247212219a40df80c1025e013c02384311cd203dc14b8feb013202c439b877f056a07740f38fb720ba0154686828b062e238214bc587007a096c14481b71d2e07dc28f4247856606fe79d8f87202e091c8488047086206fa123cf871e76405c023804f025e030414b8fb703be10c41238feb1cd200c407b80b50e6a1cc43af876f216614f4a7442978cda16742bd85e90346080c8bb828d0811091e0609017008e10c4734803101ee02d439a875f0e3e0a2474b82831f6e077c41640c1825e013c060814f845a381c79d40c1a02e42640238431029e03040978689009d053e7f585e51cd23afc07b80990a761dd2060d017008e10c47c382471f0e405c84c8661029e3a5c07880c11d623eda060cf87029e013c67580c1052e0c7482e40c1a132405c74b844701e21984023843104fe420c734809701621cc439b873b0f861dfc060863106d20ada0a7d017213219840238431029e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdc436c94fb299512d68708b2486e3046c16a91b5031e446c25a837089d34c4447b437182c60554094837100320edc0b7892d01a6392408144b5807604321b8d3d502110b5ea078f268237511425a88ef0e26186c37192550d961b1416b8f8d02360c2419b87170d460dc42748b25164628a445388a915c21aa461e875d258913a62b4886f09ce1a643628701116622d43a944dd918a265a1b8c4b502361c5c19b8f8d06e23b6c26e84e91946375c5ff44e9896a1c4c30d88ef0dc6046c19b871706121a8c1b884dd1f1a3b6c36282d727a25594a1789af11d223ac3ac92c5102a4eca26ed57515490dc625a811b066e23bc92a8f8d09ba139c27486ef1d120dc42398bea8ea74b142e48fba8ddf139c4e68371142d13a625a87130c36368403486ef02c20d7408c84a689bb12d408d83371f1a13745318aad09d2370a26ec4b502361c5c19b88ef24aa3e3403486ef06ba50bc532851914b1046e25a88ef0e26186c37192550d320b5c26e811b0ea628a45848abd114e26444548b1f19822c6258fc12326d646f49d84753896a137408d88ef0e26186c371925505ae3e343a9886f932a11cc58647538d3215a427386c51a7a1c06aaa88868ad34d9c51144dd8e26064ca258ebf1905046e25a88ef0e26186c37192550d321b2c16b8f8d04ca0694111811b10de2c7c26e86a30ad225545d4456982a21b1427687530a1e2de44ac8569258a02dc05c8c8b0c722da226ec12d09ba2dc45bb8c9518f201ac091851b0e012dc60a8812d192e36041b7912116e1325e63d92dd192d21be30d86e304ca0694365887910de33063518ba997524b12437c8790c3638c4371411b896a0cfc389861b0dc60b5c1328ebf0446069447792550d8a3e3408d86a300d221bc27385b502a23a243a9c36f135e1c3ca02875305ea0d4a437c86f1102330275fc3730ddd046e25a87130c361b8c16b8265034a23bc365811b1c631a942a2937126f9339e28c851702f521be54b846712f912d6a6784b506120cdc71882db10de339a755d3c315c9339e6738eab164a28a4758d3c319393aae7558e0727863ab623e80c29d5737d45944ce7932e259c462d3c3130921be43788c519ce327476d8ca328ae55f2673ce8908fa2aa40b680c2918b285c9ae89cc90df21bc462942f1939231623e88c490df39f4673886f285e2f3c4e74e318c4a37fc1d2943b237e1b8c25292449bff1894221816302ce129496144b58f1e12d471894cf0ff237fc5908475161137fea678e31096a1fe41c48dff21722c326ffc47d1357048458547f99322265c4c089951326262c35492b0896b1e3c25a8e31299e26ac6ad94cf096a26ac6ff8ca30ff22a926ffd4cf096a38c46ff89ab9c620e244d5847d08e631f2744c473190126ae23e8d3702421d1c63f44b58f1e533c1c48e311cfa16d473384b513561d1c4b445b5942e526c4fb44b589ca16ec2da897f13f204b496e85192a9a0d0425a87cb13da1f4c77684f125924e7a73ecac3141d399e09089f49c63189471883a51c8345b4a1d4e318c4a3c240b18167074638c264ecee315c12b0e56189908f1305441b5935d0f123272718d5412585385681d8f7b05f6420238bc717209933ae6758ca29c0f11cc5114dffa5d636048704b2ba7862caa6fac47d1bc711c44c542eba402505c1754d3388e634ca2ffc7390bfd375e7b993308ebb172486486830f161d726e2c5a31ad1370e35682e72831363ea35904a86a71e4c1a94d81935e04b49d04d699b0235a47b68f4495ef2bdc5564d8ba03a373c0798e709b0335a46c081df1b1d35a66d28f6d1ec5356e77f8abc9a7b55645874d3782422a2a17ccf7b05f240ea69ace150d0913f696987c71ca613f4572408f802a023a699c47d1615141628287029a274ab482e4d0d88ce309a67ac7132aa129567a4810293fb122c9a9452f8a5e11c467a475d902229521f1d2bb07c50f061b189fc80e7039c039436783c60f020c6c3670319137e3ae941a88af137c22b457381ca15ca5a8c02916a106f614e81bc823b07dc08e432389a20c8a681d4c123190c1e1aa830699ff03d472042e183d20b823d9c3730f6522662ae90368c770d5431d41bd837a226267dc0e102de4ce267cd413119a2d5267ac459152933c62739164900b0da4402430fa46a1e2c18782fd272933ae9ae8bfe987b0db41b78ae095eb2bd40348c3c99a3119c60b48058f2e201489191df09f213dca5c4ccf88ee2e9a664c35f071d31ce23c84731811311e1c192388f871f0c0614c4580f62a5a621d021086a3912275c2ab25390efe27583be980b356c6a74a31aa622c121dfc51b02460efc9718a3097b74e0420f45238a4604cc355911f26612e8ea98899497370b1c1a149f1a4ca27c25abce7101ee4072058c65101612c1e8c7843e811b015c877405389de441c029808c86a31b1c1a8405380a6015c88449078a42241a57bca2f00f62a3a56cc07b02f51fe6096953700d6394c25787f8905b20b461e4a938a8e4ff253bcf031bfe03cc6b44a73a90e2aca523d47f13b921ce3638872943f03d472749f193e2344c5ed4a0593be27f61b7898693e30dbc4fe44e993e228b21fcc4e907f127f61b68ad893e30dbc55649b1835e20224cfc36521bd0c8692980c2863f0c8418f494182462df249cc12d18e5244605b810a91a3494c5f048bfa9c2) (ReplayFast.packedGroup 6 0x292a26ecbc102d23d8225ad24b24162e0434c932f22ea4e72189c669062511564fd84551f3208fc7ab4455846e09447fb43e5923a24143168912877b11a42318c10875f2fcca8243ab8cba19647c98fb903c237521a9d243205e19a4857433f867e408c32c9024867f198c32e90288627198433390aa862303c407b8de4860b2bac0348c1e85db0bb46ef82551d0d0bb6128824f1bd50b5616a8251049e380216acdf704aa3baa15ec2311bde125471442a3849208f475a84951f85065612a902c82db37ec6fe82431bed046e87694630d010276138826f08a901e603c82a102da027403c82d5023656040c790670e1256a41f283ae82db01e408d81950e2a52d204ec07905aa046c1c488cf031e46d41d48119057a0f941ae911b20ce56a404e816d1d56058c0aa86a925160c149e18ade82db2f3c0b682a30a322faa04ec52d05ca02742388a2285cb34dc554409d813a11c4546409d82c6055404e82e505da0c169f381c102110bb69c48a7a85cb2e2c47142bd80f20b5408d818f075246d408c95810e120d7483395a9057a0b945948471161d0b960b882a32556146464042bd955611c454742a389ce05c493f812d02861f1c03291231222040a0e0c0d32359064e0e0830513ce2e345064147a482491c17641378c4a3902043cda705e635d203cc11b03262f940a381870326492c08d8079010e2a945918ca3141e4dbc15e8373193e54dc363836f135e1a9c25784690eb2322440a86ed0c5220fc4aa895300ca01ac5bb81c925f23c6c19980d91361021e08d819326de01e404383bd1329021e08d819306e655140a3936f00f2492c09b80870546252c8f4847d05af146463e42a3825a139c50991e91ca616d428b8745068211dc4a689ea810f051c0c9924b010d04de4be847d1551021e50b894b1d12285a03cc193249601e426e811b06e6551415e936f026e2c944548a2916421aa427686c708f62bf415192a30392435438082d7161254d458c862b10220c4c98c8b110c520fa497c82930bfa037c04342d78c4a4b4493b8b8485471b1c2768b21157a01ac2dd82af2ad20a8c6ce8a3f068a1bcc77d8ff906520cfa09bc193249601e41b982bd02364dbc09b92a305ca0b5c3a381c906e6046c9519545057a492c4ac84b50c4a184413481b106221c045c242d7954e4bac31286c7272605441b78265101e088c1a9413789ba13f409b8747194104de26e84fd0e8e13f45bc84b5075601ac16b82a30c4a1a9c6ce86f304d2047409b44fd954e2a8c51e836f169501e60a3806903260dcc15e811b26de0e2403c92a3039215cc27e89ab115a35943128b1b0c2209941348227036248ec188933e89fb11f427e4087845207241b9811b2546551415e90d506221c043708f0d04b61ecc78d808711311c0636592c50d6e1eca315d2350fa61af49d7869902562cb40928ea48ae7064c08d84fd028e01a49b7857280f313f40a380690236064c15e936f071211f44d5862504d245749918079266d15ce23e8a2a89fb051c034811b03260dcc15e936f249615cc4c98d6508ee0d044c48aaf277e13f495192d11be913f63fc916927f1137650889790e8e2642151c5bb0545064e0a3819309ba13f40a3862b030e2b92315c147030e137427e8ae1299e13f426e8a1d15ce13b408d870125121c4c30d835d0dc6100c31547019d5a261226ec1470326051ca6784fd09ba1c040c38b2a8e03061c51644dd828e061c26e8701299e13f49e18b2508f22c0c23e8b2911de143c92a91f9161e116458b44dd8e02051ca6784fd030e1372380c147299e13f42b98187145228bc1b68a490a2e381c513862508f249c45104573830e259a27ec14709fa15cca67819302d230049ef874714bd15ce27e8169028e533c2b9819327bd15ce0a3819326ba559227ec169028e01a42b989cd14c6139c6428beb0a32533c27e8c068ae7051c03494cf0ae6252c9ae8e888ae725f40b68a16893b51145904147823612740a38701023654cc3a987092b520eba1dec47d164d051e08d8cf5077a051c38095a91a6513860908c7e828f0ef408d84e1057a1c040a3899089c30ef408d8cf50e0256a46f18992877b046ca99811b093a13841de94cf19d513862b9811b19ea3ab49ae8573077a533c3c48dff1d110ef608d83bd093b0af40a343bda99e05a443088c510de32743128dff202a059c370844317ea046434c83bd09c24e4c3da849c918b15cc08d8cf51d5a2186a67811b19ea0e24462812110c24f3cad48c7e918b15cca67847d26ba21bead490e08ae721bc08d8cf507122314ad48572918b231450795a908e227da462d4cf02d256a473e88c5279e11c44fc48c588e22712437c7150ea521869ae8ca08ae7399c50941c1838215ca41fc12d274515ce2b98c5908de31da3aed3bf17f11d4e08d89c681db3a3460280ed01e637b238bc2dd02c91c0608d82bd107d1bbe5bd92010fd915a61dc83b70821147e040886089d3147c6d8433f9d760bfc7ac42d794220abc650411b8236063c0b1850705aa446c8da9067067e0c2419b84e9247e128ca6792ed05ae2fea274c33f066e046c0c782eb06124f9c0b1815505aa446c27486d92996082c0818ac701a605ba274d11b25da2fec0b780d30206082c67243afa5d63ac425a4371825a13a219fc11b031e0b541b883af06e60cfa1b8c11b236a)) (q (ReplayFast.packedGroup 6 0x5140b0814b249605840a58135031a26fc0c7813511ae23640a280c9179a35941e98bfb0542543c6678bca831b05840a581350192063485e954d0629063609a814506ea2b5c09680c909ce1f1c3e59123246a52641ae92290eae0cdc161818d0751058609a82b902c20a44a988ad6862b2ec41e9847d08f2119c5e58ba70c562ee20b0c2b902c254c40a2831528be051406490bd08fa11cc1e984670d920f9c5698bb7175a054c4fe43e7a38e222c5d0431582de19ac44642b982c2129c1f3835501920e3c3cd9209062a032427392d30a32051424582b9036a222c4468acb1742107215cc0c909ce4b4c28c86c913060ae44d9815326a626d2253c135137e419c56b83e7825a26da18ad1e707a50ae64128827019242f41e98465174226ea0b0c36106ba05140b090c7028a04d456b81b3028a04d456b86b501922b548658649062a04d456b86c915a622344458145019211dc94a83e715910586064816113060ae423e8ad2857304d456b81b3028905860a2813502c226fc8e38161028a032497389b508ca26ea0b0c161052304d40a280c925ce119c5dc4161828a471c0a280c902c24b9c2338bb682c311f40644145828a0a440a589e502c105161488161028a0324273852d0f3248d478781190c050586148814b02c254c4562416185722cd40a289ad1d5a03220a2c2b905220514a7f95a51589051606484e7101604c415c80c909ce0f4c25a84a702a606140b08119028a48d43e592d30a323e8c46584dc894f129c1e984b505720324273888b111a2b2c28c92d30f961f4c5d08ad5254e1edc2789586894f0f4c064829102960d94253811917b212d45d7954d0f8e448c99990c0896b0ae4148814b0192139c2dd8f0f023250040b2816702a612d403487b9174a11dc5e444b5a8020ae40648ac90f7212d22ddc0c90e8a48d489187cb25a613e43dc90c120ce1076064888b15a6254423b8ac885730a4409a8b89179a052c06482b9062b35941e942b9826a032415c89bf20ce1e3456b42b9826a032423c8ba7167a11cc5f44291826a0a44a678b89026a5114a178ad6852304d45e68291170e1c240a382e71e210a461c4818f030e192c14882b9031e26f40648c85019211cc5d742b9831e061c1c4864b15aa0a46064806913062b1423c8ac9167a0c520c6c069179904d609a85bb031a294408c93fb019106363de86110b7610741e98127026a0a4415c83010e8e063438984ad1ddd0636064818d12d618b623e8a4e8573032427282b902691846387836f02690cb6402832c8b770a440b34135826a286c09a818d130603242dd8479159116ee09a8ad5083a0f4c2788135031a260c445888d019211f4239846715a62b2c5668b3d07924c4c30a91150c6e2b14655875c8523063409a841d07a60324148898308f22b24239847d15962b4c23383c9276a2b3218ac47315950a460648069031a26f4372894b29362eba0c6c18d02960a4409a953915a90a4614894ff031b06348da4291831a0324528806902cd06360c68291019201a4528818d031e052c148836906290a460c6818f0296046409a8a1b0d8e0d541b191d4831b063414880c90c2218b43338a510192057c52183370eae0a842dd8a4e8c5b18440c680c90c5a199e52293cf14a118b6308818d14a230640af4611831a0a4418ac119094e03220c6c291031a046409a80c91436139c30892d30f8e1f2c8ef87d3246a18b43628a5b028a04c456286671f62339418a8ee91e420c047954667826a1a645be8ad48c5b04d44638ad48c2304d420e83d301921464565895129e62b2425ac47715a50a46148836302950a4620e83d3026a0dbc4468a1b06ba063425a93c3158a0b249288bfb03a60a4497a8298831b04d4445836f031912d609a8611096a0dbc4454611883a0f4c0928127031a070225ac41d07a6049c09281c0831b04d4064885b11162f3c4694135a0ce04d40c692850295063609a841d096a0f4a09ac18d06ea10741e98611026918ae30c92c0826b061c0a992f702de04d20c6c7bd029614ac1b186c7083a0f4c06489bd11a623540c68355170e2cdc23984790d4e2ebcab18ba48c234f0c46145fd8d522cc220ec0c9083a478c0a5441d89260e24325841d271a032220ec41d06ea17f456a41738d8e1ab40b9441d8c5618420b9c13302a210740b9462ba3120322308c0c90a2e47a49338ac48bfb1aa494580c9819218ac308814b06be17f45c1462b8c22052c1aa8a4d0bfa2e0c1c78bf7178917f630885fd029518463088187149a2b44a6791c28c232934308837524964db2308cb83149a4f0c17382eb28a22f1a2fecbc50bfa2b4430891c72a722f1a308cbc50bfa2b440a98bc30c22547c5e381b5137214cc2348bb48c232f0c0a982b1019e26e22fed531149916d61b78873119115ce27c84f7069d13f69df918122f513765608bfa896b217442d813487a70f4c0648bba87a712d456783d320ce0d021e9ca4b096a2b3c1e9814b06ea2e0426e93c31781137625a8acf07a60df40a543d3896a2b3c1e9835f17024b9c26e43d39496139c86887970f36477c904847308fa11e4969817b177a2e7c23384f717663c5c87383d3178113762338bb2896b2efc26e84b506c2052a26ec4fd096b12d426e44fd89ba052c5ec834102a243448b8847d0ffa1a645de95a119cd13765e084dd179e) (q (ReplayFast.packedGroup 6 0x54e406881a100d23bbc382888281a303440a582a106c20d8c45942a186aa0a840d281a103821b6401742a186aa3f6c08c823b053a0a84363919f23aa215a068c34b06aa052c13089630d8e0d8c8e8838f0f2e256c47891df08fa04ec472884b01a224fa1a5c35502960984a9c895f072e04ec23e885108ca03444a1414b84c20d2c1be8355071a22ac1bd814b01850e36a98887a86fb0df41a58261003e0d541cd83b70296223c35a838d07510ede5ec953108fa20621d4c477112e468c238889a871b0d5436481a503421a648b8885708ee225c1d4835d071a1bf21d4c4b908e20464a00889a87370d541bd8397803e0cf40d281a1034e41745bd838d8db207021bec55f0a9a1a94130834b034e0df44a483550a2e1a7c68488ab06f6030c1af82e7070a41221bec55f0a9a1a943648261003e0df427c84f70a2e339c5c280c9054e1d8c473837b11462f643f1437d86aa157c2a686a504c2139423e837d06f60e5c1c6814511cd0e5e1ae835f285220a21c6d1e704c10df61aa8d090d920084007801d034e005c451869f06fa179c173904086fb0d5468492110ca2119444f434b84c2256c1a588af08fa5694425434baa6221fa15cc35b28620322150c8b31212220a130c2b9054209841a588e906f6229ca98887486f71ad40d181a7070604ec19a434b803e0a841aa81a706160b9c19e903085730984853869905420ae41a5823b053a24221a5d17110fd0ae613087070572215c8538699054222bc1aa81a50342069c76388e102320d7425c42b98042003c0d681891dc90a8600f890d04c2007c48c82a1285e4cac46d42a1803e00840078893035a06243838ee484c3007c150826105720d2c44989190d5254dc431434b803e218c9e1925311b50a8611d826105420ae492e829d06965474457434b84760a74484834a86f30d548cf434b85720a8411d829d2a3a21fa15dc2bb01910ae6130801f05720d2c48e818911ea069c1aa8f0a869723d400f891d034e0e1c31d42b9803e0a84130823b24a622cc48e829d06aa05448e088828543098400f81a706ba0a8448e863b06c223d4a2e88b28543098400f836306da0dbc46d92531125098600f890d12ae0d8c00f890d04760a744ab83550d8e0e343cb91df118e254a11dc1a50342446c117d4130191080e130822f0191007e10181a5034208ec14e839d072e007a11dc079019206940d0822f200e06840d3839b0695080e03c80c9034a06840d3835904060a8415c8f6704763f4c47083a306971b645bd42b9854201e40648359069641441d19082854301e40648359034a069c7eb83a311c1080e03c80c9034a0684a0941ad83124c020c3c011034a4e3a0b7d44f046902763f586950651008e1278f50803f01e40648f791a2608dc7ee401982ba046a008c0190046007c008809d030e0a8410182b902de0eec432889517b204b4419847925c223fc48f81ad07cd061e101816f1f46061c432891f27860df2150c20305423e8c481895910f247ac48742a184060ae4150887911521b0448742a184060ae415092630a8652ba101c37904060dec45083b70542531c34c94e302320ae40088023003e0064a9883552a7212e445a835d06be4bcc2f3437b84060ae47d18903128d0de610182a1076e21e427794c724c6249c1d4420384060e2415c8379103a2f64a9c91d686f30e2415c816f07760ee41e98bd906f24e6c1bd892087a7080c15c95312a7224f21bcc2b907122f641bc953911be11dc45e420385720f4c34c84e529520edc15083d30d32107415c84791c36237c8d5811909e203942ae802305e200441dc801906aa052c23e84130ad2022c10b84b90406174c1ae832b0185107615c953922e2475a1e9c2a1076e24b41e9847910d10f4e15083b7125a0ae423c95391c36237a1bccd7d05410ae615083b70572255427794c70a86246c49388812a6222c215cc2a102de149c0118561003e220427382b912360d54a988145116223cc7d18f5f0276259436280d106c62cdc42786a708f213f449442b986f2220436383d311e60dd4458836f0d76204c15c86ec87a74f0c44042b98c523fa2150c16f0542107415c85f707a612d448f885512c20ac44848884896b107415c84b512361aa468f44b5883a17dc25a953912ba0d5490e44b5909e4e4c40991b723fa207220ec2b9083a0f4c4588895114a562c45a44a790221f4c2fe445588aa08bc1d38ede85730064011801f0022027603c949d299201e406485590a96027431387130596242a04ec0790022152c11a82b9013910765a68f5e830f054c0c3816e87cf245c23e883287a705bc3288fe8875321b4440807b10b10afe15f80c886fb4b9c46e4337851208d218ad2e7032d0ae616181b6830f061c97b409d8192070404e8b54846b08d4132c26501910a863228fe884cf3be49498f008383099c79880c8831b14a481a414b89ca05161af8cc905ce1e5c3cd8791241215cc96941358382040a064c14b028a25ac0c68145026a03245298a5117b2492ca178a44831b051409a8a532b4a286a0a5c0c9028a052c0c682a107a6216c7d18ba10c590a86064852d0542039430180c9028a04643cf8a508543052c0a2813506fa294a148c35f1269052e0c681450192286c5288069285e2914925814b06aa11f47948705149d063609a814514a505860cb8162828b) (ReplayFast.packedGroup 6 0xd3458d844315e64bb41a185df0bba0d5482a434d8d522dd4585910b069a2bfa1a8c15f16ea442ca2585bd06a21fc457f942116150d46a25925d16350b8e3c7818a845f063c03c80c924a20df467c418b845e31dc171838903150c9616182bc845f0b8c03c80c906b208bca2286af164232841b781512106327c2da8325201a0e8c828432584663972117c2e300f203241ac835d064a00bc384839f193e3284464880f0f260dfc117822306a2054424e422f80f208ba1bfc07906f90c96171807901920d641ce802e85c70b8c1aa8c3285c70b8c619929115450b8e17180c906fe32843648c331642419c551838f06ba1b1406186b5173204ec8d286db25aa324c2c786990db21bb43cc8395053a0c9414481c90406446419a458f929e0b8c064837f19422c841c7835d0d8a030c09d86db0d922e640a98b850dc231dc68590a90b1e12f42638d27082233a2376d2350fa6250464f438f98660b8c0648b2106fe328455181530d921bb40618b99070604ec64f8d251a160e3c0b28b850f32046434c87d32b6d1bb659086ed192630cc55184e3024631d2376c2e30192419c506837f194230cc5518c9f071e1e6491a86db018604c43db932709e2316236dc1530d92122c5cc83830276342c0b28625170a129422246d1832e3c52362c35f18650dfe6199539193d0b8e1718b21186654c455142e385c630cc4a781530276033c1bf92d51546283406a80db054a0d5ca9787990fa61b1408c84b91926138c95095ab193d1b161718153019e180a171c6c51642054c7e580c318660d5c551835f0d8a2c841168a0d054a1b6ca7c879723be4abc650838520a240341718213042207ec102907d1b823ecc7bd8bdb0f9d1b16619952b15451b0e54880c88d7729fc6308c1118be554c57f469d840a1a741d286ba8d83092c73b46bb845a059c80a8a5a8d4f199c17a8eb5047a37c234fc2f51bdd1a7611684ad0016191c48546818c6e327a122c681057a01e406482450d2b093c1248f588d0301e40648245049e0af41248681074a3b82122c07901920af479d82bd048a01e40648b55282617bc71683a51ffd091603c80c9048a1a0415e80790192504c5aa85ef1ede0e94716468180f2032415e8f3a8ceb168c7e0466b9bf6092c70046678cce38d41188e208ccf092411e8fbc8c7718ec12482311a81192e3258249047a3efa325ce370462388a324cdcd1b3608f46a74647919a3d0231dcd43047a364231bcc99194a4e3459342bd80f20324ab7944f109237e41d38234854738141518ebd0e4608cc75c84951fc10a8e15182bd17d918b62df8166809f457c027418d8bea0e32008c0110319137600884dc8c570044815462780221a7206ec01101b9188e00887ac816b004405a419d802206720c1c011030504be008812e8c37004494a4611802249ca305c011244917de00891ee8be7004431145e7802219d22ddc0111a0d15ce008933a8ad300443684563802232aa2b0c0110c15157e00892b88abb00445d040c78022031a2adc011261d156600887508a9b0044563454b80224f4a2a1c0111e9913f6008903289d3004478644b98022549225ac011101111860088b90888700445fd441d80224e1a20dc0110c8d0f9e00892c487cb004491143d38022487a1ddc01122850ee600890f8876f004487e43a98022106a1cdc011219d0e5e00890cc871b00442b14025802200921bec167055217cc221437b874651d21b8d0232022095471f434f80f23cec064403980723ea2128c25104aa382a1a5c1c104e22d5217ec3f70bb10b9e3928c0f184a118461942d581ee37720ecceb705aa0bf40ec42d59e8e37ca15ccf55049e38ba159c2b9056608dc9ab42b39f0e08f470c42a185423e1c70c82551f310a86159825105410ae61ce829d00f203247198f57049e5522150c24f1cf5099e16a9194823f01e408f42618502040a0ecce471ff1047e16188488043047c01081d908ba119c63b41d98fba047e361811f08ca11a44f9411f8d8627bc068c47d18cd0086643811f08e631a200fc61b01910076068801f1232034400f826103420074010889303b20dec19e86ee83b314b40d281a1034e08ec68b8cd9038100860d081a700d2339200ec0d1003e218c13081a1034e1a64133801d112601a45ec81511d3a20bc08c847908e60dc447d8901016e02e48788904803b004400f80d104c213942af855b034a0084007801d034615341bd891d0d521b1c9c588870fee18a48ef86eb06ba0764973829306860b1c1f242678d32007c068886304c213940d281a711b60cf4a9d82e71f9a1fdc3c3920f068e40c20a5c4e71eb503460a580d1003e06940d0800f0346005c1aa953105420d2c45982670192419ca0482d30686022c27488c084cf052c150834b2a6222cc1aa81a505720e54a97829d10a2061413342b984c2052c150834b2a6222cc2738355028a0ae4068801f034a06843cd920925a614645f4861906fe080c5cd9544869709840a584e706aa051415082b92a62068c0d395390d8e0d8c4578b3702761a9c1bf8334857323c4a9c88f485430d54068801f0e0a06cc9ac414b90fe03441508705003e069c0a591c710be0cf4a2d414b85420984272814b01a21b2438282b904c205140d9888e854354e4441414b90fe09848b8815106aa342427b8361299a1e5c3c8834f05f6)))) (q (q (ReplayFast.packedGroup 6 0x4c7493a874d01264974a7782cf131626241a0898106ee1a6a167c71121d213040cc92750e9a024c92e82cf0c8a113428786490e0112be38892750e9a497442a885706d204b425789a316b20a9484744af825a0da414f839324d61e5c3cc84ff23be48d437592bd095e48a44f14857931a0d6c42748558e2249d43a6809324ba53bc29682c110aa207455c8b6f00f62d8a42aca01131a1c844d1484f859e4782134cb5504d1202e405825e895312a451a87de907f19149de481d855601ac6d2454f834a153c2ab85ef1a05203ea09880b8cfa0702046c42501191f06020815b08891d2611a82a928251c8e0ed914b0e45190622085b51e61182e1fd84011b2e08dc6bc45b383222dd22b3c99d0b650c461888e3701d63a2a2b0c051030d023e881808f249115260d782688813265c0038a1687df0fbc407881d1aa5066632281990e224ef2110c7c1067a08821f7c0ef10150d9e167840900f6159a10ccb61156a2d7caa98a368333066404f8795107d05b610c816d04924b2a10cc16d1e02093c770419981c20fbc1b3884f04de0a04142874900f219044f881dd067a086410d90011ee238ec82f81991c9d0fbe0d2864506ce0fbc13782290ac215242fb45cf813e06940c384b520850fbe1f781d08ac315841c685cf0d0907462e481d086cf01e4427826f01c20a0414280d301be027c32281a510ae09a41ca860b06ce15841f785ad0cf243a41a1914686cf0e54305807906ce1354947436780f219141cf86410caa11342888165294a12e4a01934b14061f541a1885514e629d47218d751b6a361c1fd836683bf35846b181df1abd215e03c864101c227c4137828501a6191442b8859803e1a1242bc83300f20e7c33c9275072a4c7419d83d7012621567278db31d02417a427c26f0c8a027c41988498f2a096a41fc64504de20ce3888686894f161c253482986fe1112413c04b0eca567a412c3fd00e5207607c88b6831b16740c6414586aa051240cc289021120260268f18811b2c1c028808c81230fdc048447f87f600cc2b5843508fd0f4e1e9870286fb14ac1be419981ee10d44048198902b01a44ee480f81e203ac6a1480b81f221f23f9d48d21651bc637887f303de3d62404cd150005201635a83348fe707c437846ad8d0234344ed46818d02309423489d88d0311f423289d48c6f062c3f98c1c8c3b0e140b9c1530a5616d428a84cb0992187496a41338d5a04cc4078173102117d62fa822a8c0b44f430243b1858a06da19fc0790d3a0ec2189c313067d17e62a7842708c11386143812e894f160434244978b5a0e32170c56b07fe0b82053c227014d0dd67f98e7504723e42172d0f7092d0b26383863113ad033e1648a2b24ba062c0678aab059228ac0a995a50a6625ec2338a9485c70cf40a382d786aa17e2164c2c9018650bc55442c9819e2aac364924b05922aa4908932b0ca2062c54a846702be25ea164caa9019e2aac034932b0315033e164944514560b5c06780c285af511451582e3279e2aa2067caa92726033c2499341094d033e54e82e50dca0b5c067822f1455033e172815305ae033c4bd42e585c60b2216bc2e505ae28aa172c37505930b2453842d7a3d214642338a8b08f22a5486c8a7e845f08bc16b9531025a30ec9708c3885af08bc5388aab059354e4554422f845e05a41648aab1936359431b42c982d214b48f486810a2e1d1c54e422f87120b24117897b142a1d1c50942c98a5a0b9409682c923d24b8416b42c989c23292117c2c9045d1ff61ac802e87c30f9c1cb86e0824330740908c3882e712ec1f081728c5b0a6414d879b04b108b6116862c8c8f08b4323416f845a05ba064d07501911fe61168cf88c5718ac06447f198e2032209bc13701911c5e38b80c88fc72954064407980f2032216ec2dd0191188e31180c88fbb08b4a4a428b845a0a2a3e7c22d1c5918c631880c88f7b08b490147b9a34e0322308c611019117de2fb80c88be717cc06445e78bce03223dbd43b019112b611684ac8f6b08b467b47b3845a40123d6c22d1c3d1e7e66a80c88f3708b48cc4595845a16523cac22d11991e4e11688488ac315840644633845a18ca2dfc22d0b7d1e46116914883b7076c0644789845a3bda3c3c22d23351e161168b948ec708b43ca475d845a4a023acd33701911d5e7c680c88ea708b45054751845a458a366c22d0d991d2690b80c88e4b2d6c0644723ab360322387c22d14b51c0696b80c8855308b415443ad845a0eb237ec22d172d13a627480c88ddb08b4a8946db845a525a362c22d2939189661880c88c4308b4a27461d845a1e1230bc22d2479183ea0880c88b7b08b489845b5845a1d222c7c22d22550e5e1cb80c8893b183c064425d84ba03220d7c1af019106ee11681ba84b7096c064425784ae032212cc259019108a611480c8844f089c06443a3845a45820dbc22d036d0b6616c80c885a70b4c06442c1858203221cfc61d019108ae116822a84d309a4064439d8c4203220d8c1b101910e5630b80c884bf097c06442d185a203221c7cb8501910dfe31280c886fb04ec3e643519ae21a8ca6340c7818e49221a6d53113250c86171818b069a284c4ed8a1529c2204c8db88110f160d8c4bd91fd1326483c190434d831606440c582e3069a30e49338b272a622aa21a6c35124ce057c885926d1156) (q (ReplayFast.packedGroup 6 0x20aa171c84d10360b8c4298417105612241da84ed120d0b8e20b8843078a20c438382e31055105e42184172656214a20bc81b10860f14418927d24a620821e2c78f10850ece15d94fa806f0ecc01b83c52a961e82131c4170916098c2c680ba882f098ca20848b1536142c1c7434f844e08d2131c50d02ca0684285848f0916131c25e804104c6105c941858103761a9430886e0846300d41a78cc3046232fa1a7c23d0466343a122c2450db202a43068079069e08ac3f744af895e08f42fc43e3846e32da1a7c0a9048a1b5c0ab84290a064f8c74d82450db2331c03c42cf8fe23d3c12787b8848b02a403c8245058632e43fc825f0612055c21482cf0daa5452167c2c3069d091603c82cf1972091412f824306cf1e6c36a8f3a859f08b48d440a980f202a42f782cf045a0d9c6c187cf07421d321b3c2cb059f02a41b382cf00163b221b3c3670d2a01e2121c2430e510d9e1f180a90bde01e43e783a506ce3cea1f1c2bd00f23cec03c82bd074a05b2184cea302ca0a8e286879a81531f9412f80a900f2185c18483e30cce0a8c34f807907c61f94054825f0c2e0c2412486a687c70a8c3f2825f015201e430b81671fd60e947eb42a38fca097c05480790c2e059c15183e3046231921f1c2a30fca097c05480790c2e0c243538e388613163c03c42a380f21f9412f80a90c2e08f411983e30b1e3442054c0790fca1d243f2807904be1e2454d82a302f6059c0c78341015201e41df830909b907660ec8eb7103a08cc804481d83b239623fdc2131d811fc6344823d0f711fbea3a80788fcb08b403c82c3057a51d23efd0a3046609247f047dba14608c471444db9c56136c73047b98d12389c11b8e0e848732fc1218cb68e9b417472d824f1ef11a563a6869525351d3671b8e4d0486382a3a5c71321490ae63fd82b9047a08dc70b472186ce0af2380cd7b046e36622d6c1d70b591bae116825e895f12bc72644ff8cc6197427f469da0ae090472641138922044c3a7464982ce405430b86e0874f0fc406f844e845b0b0c1d38079045a192434dc5870d35192611683a700f219241d3811b00f11a6e34581b68c9317bc3e7422d8c920b0c1d3822d00f11a2e02081668c930e9c13380788c471b3428a406389821314031461b82ce058c01d83b889f71f6c27d45fd8b0e01040db44eb89d638ac12a8ff489d708fc11e8e7684a309447f340238d16008c11e84ea8bf33d2c711824f1fad13fe73c9093049e3e5a27dcde11bbe08dc6f344eb846e384a26ece231c6e08c472644db846238fa128c2511caa093c7ba44af9c4608dc70542ed82361e6c1334023804638aa167c5ef059d07fe17681fe895352fc1d1800d230d065680b81951c890efe0b7825e80af1b7402b86e287130f248d193ad155e1a84213838c828305041c943778a8e17e2078c20501e10dd6926825e85ab198416a42e1805a0b821b3c69d00f106160c284dc86a30b643f8418d834a0632167c22b00f1097ea09825e85570ee40b1428b834e1a3c1c64219877214520e8c39d0c4503c6145807880e301e43dc406f8d92186a02bc6cb0abd014e1b186c702460d548ea401781e21c4493a925d002e54e4580401781e249748dd80f100e201bc388927524ba53bc292806d0432014c1bb80170e021b7c36e82a50d320aac69d8dd320421e6c3d48374802f1c4493a94ef00de01c4036821900a603c43a6925d0a261b2c167801f002e0d5c6e64017803e1d0c5c78795002e015c485855f0ce20742167c5130a1e0ddc03686e30d320aac6e98b8f00ae0144227846308de2c12155cafb0d5222fa029d2750e9a53bc249848b173a0d44682801d05561adc2e480531b9a37646a782cf0dae3a8c6ed92e904aa374c169874b1b490b3e29287010dbe1e6c32442ab8abe0f9c36f42198e2249743728389067a27c474940f1aa6201c4388927524ba53bc10c80f108de2a3435487ef016e20fa10cd4ef0a5a166a078c0710e2249d43a6925d29de14b407883511a0a1a6410c84a915190866296807b08ba2a5a078d4ef0a5a03c456c8a9e81e353bc0388a8708de0da45468a85017254643fb85fc80e31c4493a874d24ba53bc29680711312278403d89ea80e31c4403892750e9a4974a7780f106820d44682869906c62e8c3548355221d03c6388874d00e253bc078927d077e27da078c71129de01c43a6925d131622444ca40718e9a4974a77852d0fbd01be388874d24ba53bc29680710fbe03c403894ef0a5a01bc51c807b148101be038871124ea4974a77852d043201bc2cd421985561c4493a874d0126373410c8da481e301c438892750e9a024c92e896714322884427821909d501c638892750e9a4974078807106aa213a10cc357058101c693a874d012649741c48989130201c41a18dbe81e303c425787110e9a53bc2968219059e268403d89a8859f1c443a6927506d21c84167810b025a27ac95e8745088e2982167c12d0eaa48d495e89ea84330da407884af0172042c8918797298603c4257871124ea1d3492e94ef0a5a02e41b4836721c611745b340f18e2249d43a6809324ba53bc2968539263a43a426d82cf06d204b427f869b06ce086407884fa84331b94aa9821908de2d9a34dc3690e2201ac40e8dcf04f220fa27fc093068213fc4d492f106ee1f946e944ff8e4254a44d042cf8e22) (ReplayFast.packedGroup 6 0x160c36c856907ca4ad2163c01d09ba1b6427c833d00de09a41c0801d0c2e010488c82c7100913e625d826889ef0a1414490ca89bb1b24994833c897707d4a7d44af896a0cd224cc2c11f29100e3db837f24890bde15f813485e738541798f8b05ee3da2179c30105e64122167c2cf0d110bee17d8d771afe0bdc6b942fb85f636b41808da885f70bcc17d8dca877b06840d2820286db39bc73586571cd90c3e1de8c2708f6302a0bfc9dd138205fc09586c902621c14a1792a5130d05fe4e0812b02fe04ca0ccc6e10dba157c38c412b82560d0425d84ae82570db40cc89d913ba13dc0a981330256274c18785191382510c3e59235093104ae1b6926106da277427b819913b204cc27689df0d52143c4cc86990d7a27744ef84dd08062744095940088c3122c21286150c7a118226ec45f2b6a2752095c36d13ba0464093812502561f2ca21851913a618645f9412b905e0d740a989dd246a4e540958572895f2774257930309ed0db64ee81330262137492e8986861f277427b819913b2274c28c930328861f1c8ef84bb068204ec4ef882f11920d7496a80db01aa12e4301417fa14e1a640bf8119035a200c4c3417fa14e1a640bf413193b6276409889c10d564a2c1a089d9026611dc4e88b3d061d04c609889df0d9214a44ec89db0d6a0db4099882f1aca0d0423b89d12802150c0ab84291d350db64ec89db061f11c44e9413193b2276c09986e50e3204c41878987140a2f3a187c9d9105e14ac0a99303027612ec1a0848b173a11dc4e88aaf09e21f341f3838d0dbe17b474d41318d52270409892af06da4f1c187881089ef04cc4c384dd8e8e277a25dc9df13ba1aa409984bb2642261a25dc9dd026606246b289d8895f27744e0886713bd102611582be878b1c1c80c434f8a1e1142165c7df0fb50b1e1a784b485830b1c16080b90c420b2a1e0c54704550b2e16382c1059602e21dac62724910b360a985ba85971d442df933c847f0f049678a0483334974a77852d033102e611f83c504da02e48c8870b16fd02e611f82cd24ba53bc29682cb017206660998a47002e10245f440b9847e0f140cc925d29de0b2c05c801717d211746488b17000e2a6205cc23f078a0664137925d29de14b416082cb076a49d433e880d03fe02e422e8aed000e30a205ccc1701722baa1dac3b508de118c60b43b598121174605423f858208fc1da4489832e046a243ce8301d6380a11fc23f090e122416582cd04e209bc25785ef058218643e783050fb2276440a8986860b0c1460d423f8582054c25d880f04de08fa25dc2c102a612ec11f44898582121c33e84bb09120b04243867d097619c416682cb058e12bc1ad8e691f0e426474b80eb0356111c4d144bb84de51d2257c451032e5642243c2c1038209bc16682cb090e12260a9823fa44208fa243c19704cd105e726905920ae164c7d443c585820ed64079474847f0b2c163833b047d0dbe6a2823d1b25094613781c0847f007411f867d06de09441604399895e4b1a128c35b20b908fe12882c1058e1e4c11f425184a20b021b7c3b524ba0b3416082cb058e0f1433e867b0c2618241b7875d27b208ac1cc436f86de10542de839904da09bc96a84c50ffd0f1616582c1059a0b1c12885bf0c050ed627e82cd05960b1c4f88387076a486436843b58126159c6d94373801606da1b7c5671b7d0cfe23c891485c72bd461b423f85c608fc12082551fad08fe711823f0d390b8e7ec8e55047a415a16dc27103810a5611e8efc849f3d645978f9e8487403c6cf901115c63e820b5c2430e5209241278cd682670a544b7813312fe05ac38280cf12fa1c1c4bc86c905b6259c3c6896d29aa4aa216dc13312fe05ac38280cf0e0e0ed44bc416b852a25bc099897f0d9205ac1ad9360852b04cca67897e82670f144b38295026601a44be413385c625bc0b581330e261d2c39082cb1e7504ce067829505c625bc1e2896702d625f4272847112e6105c1618133067e0b6c1b9897506de25c219fc33f1e75105e1e2896710ee25a21b9c3c52712259a1b7d1a30db24b0216dc29508ca033a099c36f1192139429083412aba121c28b837308ca25b40998974852b0b8c4b783c512ce25e438a82db052a25f44b88d8d0baa2dcc06743c585c651144b742e3aa7225f20b5c97d02d625fc03c953912dd05ae3ab80cf02d625e41718967076b054c29992a885c70b8c34c807912de45c44be42e38eae05ac4bc86c9071e511a164c7f5068105ae364852d05921c1c4b387b726f5042e17183c51036139c24483b5021620ac291884c8217042c418881b2a620f12085c10b2496214a085c2e31036105c41e810b016e05acaa68839262a43c44238477106905ae40d83c505c604b4273851d09120ed428587c682170f141718489076a042c26e812d09ce14743df87bb10261f1c37484f724fd042e1e2812d05c6139c28e8489076a042c3e3927f09f205ac3aa884d0d5212ea20bc3c5025a0b8c27383b50a3a122420b850b8f761376354884c882f0b8c20b845f1069105e1e2812d05c6139c40b87450f8e553485e8839129a0d02085c12d22461eec373810a878b0f1441e82e3082e11944234417882e2cd44104417882e213225ed1e30681105e20b88312a72214a20bd44510410f1641085b71042214c40d82e309ce12241da92e7120e))) (q (ReplayFast.packedGroup 6 0x2b40e041cf8932063e1169096817f0fdc59940ad834a3a54731862901d6111c0c78dc7015a423479e847f210e02fc82b408f811e268a05fc03f005a084404782c113fd02b60c78dc71d2a398c07584470062025c1358fb5009a02fc82b873d0e66073c84384350159073e207851d212d063e74a8e6301d6025c0e781e1031d073e74a8f43031f09ac7da403787fa10d481e91b8805b00b40c784b11d2a00dc0e0802d04d63ed413890931f02398c04b80e503c23d0a01bc1cf1b8e00dc731802d09623a5415f82c50b7a421c21a8824839f1d340164037805a00dc0c7c74d1b8d00de01b82bf005900de01b908d0ea600b201bc1dd09623a5401681e920ae3ed41358fe5057e16f43a885bf210e425476a8495006e043c254903e805b09a4809802d1f6a063c0f281e71b8e3bec846418f89623a542e0909328ee1dac3a0804d01ca398c04b82b6805b12c474a9013005a03947318097031e19ac340866716ba2bbc84681cf00520ffc843914f0b7a10c48ac4681831e19ac33384b10b82440c74a9093005a111c5b6466ba02617043309092831f1704016818f0a86197a0c7c1dd202600b40c78aef211a07c40e7c1cf1b8d063e11a827f20fe170425891030b82424c2588e95005a0424223818f184e24cc334c3611625199e0fa90568b8317043a58fb48b83170425882e1020d18062be828a8b8342342e08dc7202612c474a854122be1de40f380e51cc609a433482b50c9e421c2c686a720ad170680984b11d2a15043b5872d0ece1ccc0f380e51cc609a401480972372416c1fb9087229e10c405644b19e4a03ec6e38e630052180411a901301ca12c484383fd0ccd12c679280fb1b8e398c0148601046a404c07284b107ee19ac84985c10e4119ae30083368963180411a84b10c023c9411a8269229e10c473180fb1b8e404c07287210cc200a40f2944100ed199e14082891f6a424c2e0c1e5104d12c61449092883f2ccc0b342df8b3a1c6486986f50dc100b6335829d05be107c0164481a29e2a6c356917a883f199c11a42df85820b7c34282e19df609a216fc74b005b1c8c7da802d1b8e0b848438e3b0582423480981e70b2e0b7c32a80e504d216f482287b685c33ed40168dc705c21d34846802d1b8e404c20f8e9501f61a0411a441f83ce15ac2cb86550a821db43e283fb0b810b861708fb5005a3bec6e34077a2b20ad4002956b0ef900b601681e503d2404c258908c805b0b7c016807707ee0ff4843841f0802423220fc723229e0b8684b867f04d100b6016802b0e4d01de02582df0caa039403b872f0f8a120484682e1083e1c9e843915d1f01120624084b18cfe425a240c0e52026209c3c442df85be09a432a80e509621e4c6e38481211a1ee40fa878f1f6912063c98dc705be08d4731901303ba1c8c07285d303f2453c7da9087020e0ff414485912126120439347b98f260b7c11a85af0cce087a3c9ce630e460224107914f211a421c79280fb0c9e3a52258c2df1cc6404c32a87931b8e07dc1078fb5211a12c43dbce9501f63c923d0c1dd041a07d48468fb50eee16423c9ce6303620b7c2a4872301ca415c10681f5211a3ed43bb8cf28f230a3474a478fa11a0b84a2090868f13424c33990968eef0fdc1ff83db210d1c8e39180b88e9b0404792472383421ddc0ed82dd008a16348b48165228a1d34044807d09721c8a3a6c43101ca1ddc73182d900061cd439581db008a16348b481dd046a371c083874d050242347da84010b211ddea2084448ebb0794390474d841a415a3a5c28304691d26255934721fd1c861408fb48e2b0a0c7da47138c2e1b6479d46f19626554c64744c9803a0e3224bc4c9092d031e22b80c7032519ae1609012874b0e9433540b9817209a2375c22b001606ea0dec1eb037a3cfa2eac6f10ba91ba645d86e9209e35d2374c1ef11391b9e23a847303151b7610583428daf082c3bb46578cae42bc856865b204d199601887f28caf42c481686570cca40ba368c04103511af62f491db0ca51ab6261934e8d5706443458517a7d6059a0cac51703291a9e10587dc8c4716d431146a38d421a8c1c6469f84923532344c24b04aa350a32fd013211a197c84944db89b641947e2466b845a01e46018079045a19ac0b6816302ae2122335c66b1e4a3c141248e008cd71a2412a866a8d133c041268dfc8547442c8a540a981520a8c03c82a928822f4a151c689045a01e437582a302c60e9434a469d8daa1452151c5130a0e0a8a344c22d04d11a0640c86848cfb048c5334675807a056a338c2270971199e14081068c7b32bc21a8e2520d518866cb82411a9518562b389ce892f131c24784968c271f6460d46118d5a1a040c545f9908a41822eacdb7252e35d22b3c4e7028914f62b3853c84c309ac13045bb842212622c9c04b07fe00b481c80768b1f00b41ff857180961d940e24389851213820c1c4f107120f242e38bd48177122c05d40dd81ba060a2b3d13d0005157e33f82131f29151e9758a8d00d2288a02ec0a100ba2262291c3830a4510e61f28702806700cc2b884392281150e0fc86748a4704ec4024521845a4c7a28ec67f2a41145e28b8e7b049639a228bc24d0492425a285c29d04d113e6106879089530c5c0fa84a88767070411a861707650b1e1638343040a0aec364833d2652484436c834a89bb) (q (ReplayFast.packedGroup 6 0x3bc27d40f18c1a0e6c1fa86530d621a5c193862c806b00d437d823d07c502f636184550d86097c1bd82448127024c05e86ae815b024c35780ad017b1b0c38482b2815b024c38490070d85024e12f80930d860cf41cc409b82ae2a82049c6c301260b141a1839881271b2436183812b4e4cac91c8488811f023c17c8ed2811f023c75782f51ed1023e17f8ec280ef0eac6b7407587ca432a026c5970ebe1c7c0e192fe805b38741208f9c80030004849802d050e09ec11a402d809a0f1483f804d015a00b41128f25031208fa026c2251e4a02b40009093005a0134095864302622772026d0970002424c016804d0dea415c37082c70c050136056802d009a28449378a0e809b02b401681330002424c6948d2b005a065c0a985f1009a01d480983bd212e1c6414f80ad0002424c01686730c8a18fc846807701721b841f3858d210e491494c905703ea082c7da85931b8d01de34c86a3011e0b2203ac04d212e00b4a758001212600b413e8e9504e23f9413b8fb50932077405691250b2e42342af9056809b02b40009093005a03c40b48075202609ec13e827704e241fc74a8fb51fca013404d80bd0e7e1cf438f87710fc214fc0e3830b06be05fa03ac07703ba425c0c780750002424c08e908d18ae024c6e381e503d63ed42a18f808127425401680931c760fdc8438575096e398a08ec02d0239063e0009093005a19dc3399013211a04760f881e703da371c7da811d1f0103c6016819680ef00b403b8196811f1a8c2414077805a01dc0a9808f04d204747da803d046a404c1de8e6302d202b4000909301e2083c846810b05123a52085c097009a555c2a040f1aa0e4f64270408f8002424c016808f034200f4103950727b209ec09740778002424c078802d0c06398c6e38029015a000484980770e6a2d440558e9501320a247f240778002424c0168dc71cc601d484b80ad0e5601dc33b8277021501de39580410232371c731802d015a04cc84b8001212608d403b908d0ce606e40fc810b9f6a16441fb819280ef1cac38f8dc7015a0004849802d00ee26944d0851909ce4b4c3e592351e1e071438a40778b5e371c0568001212606c43bb87a123721e4410f4075815a0004849843100ea0fdc0858e6300061cd43af871f0e56067c0c78f8100ee371c03985911d2a0a347da4077805a04747da85971eee00b403b419f886202b473180030e621cec085802d032e398c0168169033e404c13481f103ce371c08e8fb4833f02b4000909304e209f413b8fe51d2a3ed404c85648217042c0009093212e423403a80ad005a067cad186f50dc24d1c0b282c720ad067e33989a7134a119425589a2821700048499097211a077462b86730ed215fc3ac40758002424c03a81dd088a4574078c2db04d101d60789013021610c405680012126398c00187350e621d7c0c78f8104ee095c7da8fe52a8601d20c7c03125fd042e0009093212e03c4809867705be4232078d0970002424c078908d0ce60b7a078c29d01e23a540008337212503c614e8431015a00048498e63046a000c39a871f0a821c52056c10b031e000484980751cc6039c6e3808f040e0d0c82b408f80020b6c849407584fa3a52000c02d015a000403a808f01e2042a047c075000202b4016808f01e307cc0e7408f81e2023c80940f180ea000407880ad0c5200b434286870db607e46e385bd1cc62f7467f9086811f198403a80f1015a00b433389a680eb00040568fb500ea404c330808f0216067c6e39057041a1e3a0cfcfb5011e07a4056410b8216404a047c0752026023c085c0f71cc5023e05680010b7a421c03a90130cc203c4314802d134e1a1425386db036e371c01383fd104d01d6000802d039e0004056808f00ea371c10490bf0f1d023e03a8dc701ea398a03ac001015a00b40cf4001815a00b47318075000203d46e3805100ef126c82b400180ea00040478fb4800302b403b8dc7007a01d40168001040e541a000ce6301e2404c33082b50efa1dec38f873328d2000400280aa80ef398c07880ad005209447da810b20261984413807707ee0ff4218914f210d042e056825702163f92128c075011f023c13a9012811f01d414e825080eb398c07880ad0c5200b474a8097088e03ac4048fb5011e371c02493431fca095c809866100ea411c14b408f834200f40fb808e84a30a0411a4225a12e0e9482b41e98416415a0cfc207039d042e0788e110132398a078c0f11d2a0774016810b031e12640568e6304ae3f94087d12d0eea1cdc04b844701d602ac00093428217415c056810b1b8e1b5c05680f11d2a404c73180e90216371c0878629005a1604846865f21ea3ed402a849a821f0774a15410b81e23a548098e6301d208d40ee80ad009207c40f2802920ae42347da85810b4609fc2a983a31daa07740788e951cc6025c05681a10c5201e4114838d02160c5c2ff410ba0fe00b4085903f033e043c38e873d017a05a411f8f1d1ad503c623f8dc701e2404c3ae823481e302b423f81dd03d2415c07885810582175a078c02d015a03c424c8dc704ea3ed402583ff1cc6154413782791fca41fc2f28099044a1dcc38f81c706160c3481f93cd035107a623f8dc7211a07a4128447f815a0774016803d2a0d0ffe2cc825184ea3ed2056c50b2026094405642b7888e0a5a056cf8104d2) (ReplayFast.packedGroup 6 0x419c4f6429182be2c0c0af818518c211cc62484672b6a0a5a0d9c15f0579061615281b3030a21040a34185800e061415a847d0ace04ca0d9c007030a06cc4c482b506be28845808bf70521061603c82b5030a001c164814703220cf417582d685930b2400382b50366159c51042b5830a06cc56d82b50593569415242b5856a051c0c2847d13850ad60c281b324ba2b6a0d9c185000e0ad40d989c30592051c8c18be0859301e40c282b50366270c5ec8be08367001c0d9878d05e906ce15a81690366051c1648132856b001c15894e7056a061452b42b5ab1e001a152c15f054a0b7c4f642a585b6057c15282b5028d0b7e003815f15060b6c0c28be306ca0ac41c98bf718c50b6e0af82a5028e0af692e8b02854b057c17b80070a5a057c83382a516050ad616f8006830b0ad40af82db160647ec4f682bd03090b6e15e8147056a057c16d82f788fa27b216dc007057a0ad40af82a5854a318a15ec2b502be001c15e82db056227b416fd18318c50b6e15e815f056a2a0c4848006857b057c15a925316050ad699586c9028e53542328296830b11f40a3415f80f20b6c0a381850b66001c15e930705be1aa40af94e110221f4c15a859b112e50542d785df02c60b140aa854b0a9a1a2c11042df857a0bd49338b00830b061416f42f583662a0216fc2df000e0bd4ac582db028e001c00b8c5485eb0b6c0a38007002e317a16fc2bd05b6051c00384ef0a6e0614a9c8c5e830b001c16f82b12a720d548cf82db028e061458042df800e54e44f542db800e54e416d82bd03662c041aa84b302a6476216dc0072a722a02164c5b30b350b0e0a3894525ce0a5a15ec007056a0af4580835505860cb40a342c3857a001c1aa82b51602005c0c88c5f243a27aa15ed539000d0ad600395391502054c363836306aa108c8ea41b3aa62001a0c2c00705621b1c89988d0800f01e400382bd028e06cc47d82b5181a061447e42bd80f2001c0a388fb056a30340d9852b02a606144e88079067e118463942b580f2304c0038147217a1f242e2850100f219f214fc125024e0b320d9c079036627445748007028e0a7c60a847d23d2304428c846718124a3414b429f80f206cc4e88007028e23ec27e88f8836701e45748007028e2f6460940b189ba1aac12f400780f202c4604925d15d2299c0038c12816301e40d9925d15d2299c0968c130c6a1c1c05841b380f216cc4e894ef061d05463838630828f316c03c814715fa303c1528079181e279c1aa8079028e2bf460782b518ba1b240a88361133e2f7c0d994d50316556c14b4147857a0ad462e8153028e1c14299829f052d051e03c8c0f06aa0ad462e86c9234a051c8f98bde857b0ad4ad28c5c856b01e4607953918b50ace734843521150a9603c8bd914f90a7e4a2818b08d2279a14bcc5100f20a5c6268a79054a2be4605829f13c601ec61f94ef2b1e313a152c29724ba313214fc297189a16cc61f8c5100f6497457c429792460a5c57c8c5114f20a7c0c28d6518950a7e49189e3053e312c152855d08fa313a152c07918a2302ca9c8c52853f29e46b28c50852f01e46058355052e314c6288bd900d2278c794847d0e0a313a14bc079181654e4628427b80f22f62116c679045909466cf83fd201d093601e8268848b0fcc2d64241873e09a20fcc1f903e108fe58e9016847b089c12f422da1160ff46e642258506087a0fcc30105fe3b720f8cf9b1f0e0c0c75941ed80f2184c2398cd083d7064417b41e983d6266c0f49067156107a603c81e903d6266c5a28bd9168d07ae03c81eb018607b43ab8b49168e54e459f41ed80f22cfc07282a5093201e459f833b06b63ffa0f5c1e908fa2d120f4c1e924ba2ac20f4c1e9168614b403d8b4683d32d1c03c925d15622cfca7780c30b66266c1588a332aa611ec5a4870d1681079e03c833883cb058c1bf9346839f04b499341c782a605920dcc1a1034a00d208fc01d0026002c9f183ba81530924126800080f301e405481c7039e191c08f80a302c60e8412281b8839f02a43f78325038f02a403c890b015201e4323800b095a3cea054c3a5045a01e40548fc883871a246d141b9845a01e416182bd054103c6370861702c902f604b8808815b10a480d40758f0201d201ac035017a02b436180f10b66203c38c41ad94e60d84a42419f93e20e1c1674035806a03c6a3a86c2806b097c0e08619017a02b438c8035017a067c361855f0932070436c861f003a4d940788bd302ce0eec1ee85310a3d03c605686c303821b6401a8ea9017a067c2af80230c3200342dd81ad1f4a0b3c97d823f0cba0ae413e8359031d00d605e819f0d86157c01180350382186424c81fb0b760a7436a86d9015a007421881c3038a06e4004800b008610fc20a84252b22071c92e8531067a038c078855106520bec20086bb0cba0ae413d82cf047e063c1ad830e838f1054308835b0f4e0cc43d180f513d2278c23289e683731b0c01a81c10daa1b6430c80bd015a04a40dc84a1038a1d3c0a9815d0f4a12220e2c52b0a4a12220e1c0bd033e1b0c2af8023006a12640fd85bb03821b5436c861f0c3202b400e801b001a04940aa8111022a4d4c66d82fb0e9e100420a892b03860ae432e8c1118c2014c62a41c384f609f435e82cf25aa169425789f08373531c38c419f87321b0a0c7c7a7023b))))) (q (q (q (ReplayFast.packedGroup 6 0x128c28b41eb83ce14dc2859068816702cc0b3803b224e145a059c16305460cc412f815724ba059c05981eb04c2043412f802b1aa229dc071828905ae442c29a935b035909863f1828503bd07ae130828103bf354401540b3866209a400480b30b06161415340b38476058c1518155001207ac198850d0a2649740ab802b04be14946a8828514ee037c144828104d217bc11d834101661c0c27981ad09ba077a1a0cf8909d214da198c1670d1653ec8b4868b0b1a0a9ea6385168547055c0b387f90d1617f40db83c104690a7e23a846916c5090e192822d8d921b820fdc4c5096a3b120bfc1e119d905ce82983fb20a9052e1168330828f105419880068267422421a8e648257449c151407984563a7c370402b826605fc095829f0e0a00ac03c85b7004104c62ad83e51a161c0a049c2bb064d01e6015815302561b2403c8093006a12f405dc38504de09c49cb409382561b2403c838f0056054c0b281b90a5201042c580bb015a0ddc1f2809307120e1486540938056054c03c816502561b241c7837f076501e6095817f053e1c1403c818b0056054c0a586c90a5235941a08e9b0b6a00d4387816480f3052c0bf812b053e1c1409883570056054c3648529054e01e468d8fff015a11fc31181dd070a024c0a38207041207cca208db120aa3ea42c7905280f3052c0bf812b053e1c1409882a706ae10c401586c9059201e4193838302e600d42a984f9288207d41214079805604ac364847f040a187401a402b829605fc095829f0e0a04c4276819707c60d348e4899103ca0d5c1538f131e0211fc03c81fb0426081423b81dd246e359c7798f231dce0c2c015857087c7052c0bf812b053e1c140988ac307c6264cad989f487c705fc14f812b0e0a052c09883e32a62262a1f1c17f029611c4561417f829604ac296884102fe207c0dc807b106d0a7e14f812b0d920d5482e82c9234a065c794429f8256052c24184fd026100469df8fed0022110a0bfc17f030904ae0a5842308be265c2cc83410256214414f83e30a0104ae099812b07c6185450845998266052c1f18d651421117e22f813287c704ac099953107c512f61bf826888bf54c40954423aa7204aa1f1c12b029654e492e899687030fa400343698452099218ac01d09f9060e279800682ff060c1c0817e83071c1c1c082c906aa41720b8d275000d052e2d6899524ba04cc0a585991329052e1f183550266052c0b88a130eae285c0a983e3141e108c259414b8266212c0b88a1307c613f450b8a0f097a283c1f1884b02e2284c27e8a1706c60d5c0c189f70a32052a0c1ca0f109605c45098183054a4ed4003845f140105c61f1859b06b605c409983e3139a166c1538a0f06d233c20b8c3e30b360a9c099865502e2283c1ab8939132a054c99a8c470d9209f42388d0f13ee4d4c18a459b941e04cc1f1859b0caa05c42d68995188e4cd41c1813b02a6283c973828d1402201422c89f70b770dfc04e81648b5b04cc2ccd53107c50da608c850082e304cc5078a1302e20c562328a0082e3285c1f1859902e20da42dd899482e316b450784e725ce0c544ca81712a7d16ee5078a1308ca038450045ad82660f8c507859b8ace27322ccca13141e11dc238800708ca27dc8788a008b270a2413e825e8b230b0415d833a8ad313cc2084565842e079a2afc2c10ab913ae19884eb07f610043108dd08abb0cdc342407980f216ea0e2c0790389154e03c86dc833f01e40cf42c780f20b1a0ccc0790331122603c8488825701e4095413180f204c2182c07906090c5603c831482ff01e40bf42e380f20b8a2a6c0792915088603c82208a8701e431b412180f204822a0c0790c210b9e03c82e68a7f01e43e1453780f227c20d6c079035914ce03c882c8a3b01e4406450b80f21dba280c0790c05138603c92fa89bb01e453a44b780f24bf2258c079229912b603c8ef0895301e48e944a780f218ca24dc07925c9126603c92d8892b01e4489448380f220ba23fc0790931065e03c819688cf01e4610446180f2305a22ac07915d50ffe03c8c1e87eb01e460e43f380f2306a1f1c07913b90eae03c8c28874b01e461143a180f2309a1c3c07918550dee03c8a6a86cb01e45a7434380f22bb219fc07918490cf603c8c2c867701e45a9433980f22aca196c07914d10ca603c8a6e864f01e41a1432580f21c62187c07915e10c3603c8af2860701e461c42f980f230d217bc079185d0bd603c8c3a85d701e461b42df80f22f5a16dc7110dbd0b5e32282c110660b5c33c866d0cf6007c87484c1089a1444620871302c90b5e38882c126c50b2603c833c858751041344295852a380a15ed44104bd0ad631d8d471b3e365416a8dc8854b1864a2080b884cf040413342638916098c8a5416180f214ac0b04297882a001a148c50f0dbd06d6140825e83670dfc2554185a14e0f1438385830ad105f69a6800682bf3a3c0bc8f12828f0d7c828400783660614067818505222bfc0af8841000e06140be80c30ace051a0bec15f030a0a4457f815302fa06240da82c2852306140d9800718be033c8fe87550f160a4499780c285230a44995815e852306140d98c5f000e051c0c281b306c2057c0348355285e48ac79041b3803a13f40afc15f052206cc0a3415f82be0a5a148c15f05220a5e003953115050a460af8b030522) (ReplayFast.packedGroup 6 0xb408e814d006e3a1404b80191efa24dc0a583fd086a09c40178f830db20adc7c2873f0aea4da201bc001005a00640a580370bde02b41358271028e1e1c218905300724162056c0190296051c290802e806f0124000814d005a052c01b81ef03c21dfc8cb80ac806f0124016811d029a13ec11c80191fc215e449b8036823b0534000814b04de01240b7802d0032051c07a802b058a00d437640bd806a1e12024c019028e39a40a585211c9900060168019029a24dc0a580010382063c1fe80bd04de04f402440bd8002070405e80f512ee44dc3d883fd08663b5c08e40bd84de07fa024c1ff009238340e0800104d609c470e80bd03c21d94a41419f858a17720c7ce5f04a63df203ac6f3064a16c403a402d805a1e9c0a6c01902961d4c0a340639ea61cf2016c3511a8e00040a5826b1b1209c4137814d1b9100660a580190002018c015847f005a351c2bb82531aee07cc0c7402d8296018c00c802d0296018c0158019000209ac0c7c27104de063a016c00108fe07040f9802d041200ac09e80f504fa39847328f3d048d063e09e8d471b9236240a6c62f1aad04f607780f51bcd018e0a582c100c5047613880bd9cca094c7c140638032052c031800b008601141a581c102ce3a8c07f8191005e19042da822b08a209b4162845700e70c9438185b10d59018e00c806300e602f41ef858929b2090c01740bda68e45b4078864080e7452c1ec9345006a45141a640638032052c031807301fe06441d7914f03824c2422b86e104e20d3a039cfed083e510496640638032052c0179441003a53641e484f1079e070412190fb02ca028c0aa822b24620b1421040198b0a05bc031848b017a05347b5811d0f4e01cc8ad813d26be00bc36c8019165904f61e88007152604f208ec14b023a05fe16285bc829b047405e80630b0a052c1ea83b1006904f62008022823b05bc0a5847f017a018c2458585027a510401a80730ec60eb47b582b922b6054c88e814d033e129c08e82790656084c0b0c65d004504763d3811d0055053605e814b029a00ac05e9441031d053636495a7059251041cc413d827a052c0b780bd00c616140a683d5037600d20a6c6c90a52122c2c2829d0ec60eb47b5921122b6030c177814d02a6510429f8e09221a524a09ec16f029611fc01580bd00c6122c2c2801d288200d40e280cf0f4e3dac8ad806d02a6001c0cf84e107a20b3c1dc8279027902f6031816f0b0a052ca5583c9000e02f4015847b02fe14940b0417f86120aa4003848b06122ccc3cd80cf0f6601b417d40bd80c6052c137848b01ca00bc36a826b04e20b142de879b198a0ad466694a11a5e02f467740638b0a018c8a583dd07ae002c0bf40ad9f3a08e470e4073998a33f411c8ce080c707640a587ab03b201cc0ab879502aa0f340a580ad04ee00d40d083b92302340413e8062815b0764039816f005e0f340a580ad0a5a06ac0d08251077106ae039815702ff1e5401a407382de00bc36a814b288210ec25f802f08620fdc01a81a504de126c3a784c7091e32cc66f8cc3199610641cd817f00e502b6119816f03b200bc36a83cd087610c41fb814b057a069413785ef015a0984a2084bf0462145465a8cc5199a33840d580728463131c2478cb319be08c420c839b16d605fe2d1817e857b0b0c0ec42618a0e14341e6843b015a098449d8218846705bc0ec802f079a052c11986d504c20af4161d44100690af60d2826f07720ad43a78d2d088e332a15acd2f088e3332130c60d00260944115803484a30fb436a83cd0b0a06dc0f98d010986018cace8324846700bc1e6843b029602b62d9847f09e6149430686d5037208c410c80ad0a3e1e5410480348463131c247841d083107660b7858502961d8c3da8f6b29561acca018a9b0bda0ae4004800b269a00bc36c81d90cba008c8bc82130fd907660a5829d03b2062c010854319ce059caa780ff0a5e13ec27384470cd20e420ecc52d09e651843d283210312263c071818e82df0b040a5c14b02de051c13484f91f9105be161814b86ee097ca20814b06ee097c1548bd282970e0c1bb825f0b0e08ec15e814b02de17ac1f380070b8e3daa0b7c25103b20ff46a382331b29052e1c187bd06ee0af40b7800704a2052c0ee82b507fa076672f82331fc1052e0b7838306ee097c2c381d90cf2052a0ecc7b50bb105be1bb825f02de0f0415e838304c20ddc12f8587046232f411d820d0f063dac1d685ed0a2a00bc36c8219008244740ec43c184c2032c0834383828e0af615e837786ee161c2f786ea86ef00bc36a872919721e6a0a5c0071e76453c0a54351996632d401786d50f350d3636686e08683027c11542a7939251a2151c14705820a8c15382bd020e157404f8794866332e428a42a785820a8c08388590cde0cda152c2a506a20e7c476823485470b04130c02b03d707ac07c871a83d7367c07b8d4682c3141c0b041818e060cd429b4103830200aa038c16700e21a2c0b1851329f645ac37040b38476040c09a8627004101c60b182a304d20e7412f85ef0c1e02cc11d80710206077c19283271e3d077e1f284f68207040c0ef407182c60a8c134839d04be17bc28685070476059c01d83b900a201c41f285e10a2e04244e5407182c608ec0b3803b07720a8c134860f0166141c286926700e20c940f584e90bc2)) (q (ReplayFast.packedGroup 6 0x53c02b85ef0456028c2da801b02de1b5433a816b0661015e00d825f0cea05ba00ccd6301ea37ea000c01b00f201cc2bd823b00321864304867900c6174c2e48007071a015c5ce868f0e264d540738001015208346888249018d039e36d8217125d031e72883fd1a89018e03980790032006c33c857b1e76039c48540198036018c1df80790036031c03c80730af617bc00c8f6a80c7006c03980f100c6085c34a406380f2006c078807300c6064479d825f0bde08ec2bd810703be0c92078c07900e6006c36d820d003200046c1864a818f32e40b5836680e701cc054c01b02d601e412f8cb906cd01ce03c8587015201cc0b740a980f2031c33a801b0152136a063c00707f601e433a94410036000416580a980f217bc00d8341020d01e600d8079000e031c13481ab28820fec05440c780f2001c00d826928821b6c0cd4079803609a404680c70db608d4083809f0d9a01e2063c0630322031c00d823504d2065419286c901e2055c2fa933505923f22063c01b04d2157408380892855023627887ac80c7006c11d806300e2058c34581550a9604d2039c0890fb9018e00d816c804716dc192401b8036018c0398023018e02340b740c78046001c00d802b08f6018c03994ef019e01b40dc8463053a32341d080c704da061492e86f0818f018c00d847f006a081410380ad86de0002039c023000e006c015847b08f20b040c540638046006c03182c10325018e0118007003600ac231846f08f60a74031818900e60b5c5428461160a477463540738046001c00d802b08de11ec1fa8c7d019e47745854063a60e14e41fa8c7d0e0e547c5f4401b80c609bc00d81050036000403982c10046001c0c880ad031611ac1ad83f4815b11b423b835b07e5006e00d80630bde04043e7406380c6006c0118007015a15ec2c280c70202046a063c001018e03fc1fe8f8f046e3fc207fc7010001031e3058000815b01cc00d876300c60b047b585ed0046471422b81910235018e162801b00e60b042c38f6b0bda1d8c01191c508ae064434d401b80e6008c003801b0382453c3a980ad09d5006e138806300e6008c160801b0d9a1b842c582c50745018e0ad802301fe018a00dc1a50016006c06381911fd9056e0d2807305820394011817f0dc24b3428786c90016006c1388595238a0f6c06384ef1f9e1ebc0ad832082ff01cc01193552612127c883816f86b20002039c02300e645140b7834d268e1114599816482df05bc0398023006a05fc1038035000e5104275417f806a16f4222416f804603fe160819e80e70b0403985130a1e008c2d9801902c603fc08082e706ae000207fc03504e24712039c2c1004601cc07f80010b66006401a826f02de0d6c173416fa6a6109440040ff8202058a039c60d00e60064204803480e71444051843f02fe00d2011c073004651040b74023804600d42a780ff262608aa07fc0230c820f341e480350f2a4f7428140738046006401a81a512a2047c0118019006a153c2044023804600ac0de80730ea6510420a4073804600ac0de807302c603fc0ec81c1038606ec05241c3804600ac0de807302c603fc16081c283b3008c01582c103b217b40e141d99ed61e1c8a941c38002536498b81c306b6150c232845b07e5070e1ad854308c211c419f40738a1a141c28982ed004600ac16081bd00e60eb4283815d061251d436c81c2838b432c19241c3a23a3aa2039c1570a26536416082a103820d2c1368409058a01ca0dec2c1010a040403f8fed02c605541dc86c503421bf40e0402381ca0a741608023004213cca3087a5031206660c7819918fa1174646419981ca0084296818f0a9a033c0cc845d1616554c256419998d201ec589418f88ea11a46358a85095a2c14aa9846080470394011818f037606f20c7c1bb031e0b0437e819904f203841678489030a1382011c1bb01ca063c16081bd033209f49a682b9085619743c3802283331bf43da83ad07d2440c22787850f7a194428785850b0615a40cc41bd81ca063c0e041bb84de09c4881418f87d2149c23f816f040e082424084c52399056e27f909e8153056c0c780a9201d06ae1b880a90d8239820cdc001031e0ff40e186890d3d063e0ad80a904aa407a0b7c47f040e082420a415b9c7a39cc1258e5e829b08a412f40b58d6200f400d82e90dae02d20a5c2d70e1632420a3c35d0a6e4a8c0d6413da1960c941a940699ab62adc0348b6682530bac19493c305bd04760f881f9033503ce6d78ffd01e6392a073c84906e6096a05ec1bd049d02b60808df880c7099c84f8001082a001c20083fb1a9609546e84049a8e63ca201bc35f06d60ce2016c0030e6a1c7c89b83c71b6a400c7d6959f20d9006600c882900321f045e94019803200b49a38165288200dc16c8049166653ec2e982a4809300b401cd16d0dc100de2d9802d22da4d1c0b28441084e00dca20801922ba01142c682d1020e08d43708b33094a04a41448285007212a434686ad28a6512201cc703064900de0168291088100b61bf804502b500660d0803d0032152c8b581a10032152c7d34019807a06840b280191d921114220915d0852022403e84b9229500660b18101046a0594154837e80030064016814d126e05bc0008049023a00dc7be8e850072051c2bd80bd057210d404b80e700c60ada01cc0010092) (q (ReplayFast.packedGroup 6 0x7408c809502a607e40c581f32442036c06a84b9064a04dc67380f9175508060e3809483ff02541c2809503fe311c3648b990d6a000409d8153051a0cd43ad85bb1a1507fe09080cf018607e42b3818a80db001c916816c80cf165c033806d040104860fc81ff05ee074409041ff83f2062c0678d65060507e692e809483e7079404a41978702113a072c0e517f9022e072808a81c7039407140af81ca02ba086c0e5032d00ae086802a820b04140154109821200aa042c08500550226044802a80ff01fc01541f1857e00aa041c0830055034e069802a8323064401541ef85a200aa03ec07d0055032e065802a819b033401540c5818a00aa07dc0fb005503f607e802a83cb419c01541e3852a3ca2043c0871b61078600081e483b306941c441d183360eba026c1e30099042e074810a839f00042fb4137800204da0e1c001097906f600084028377000441441b9901e202a0dbc0010c1d06ce0cd8440835700043cf41a183361b7a0cfc0010939066e000837e803f000400f419980020e720cac3f709e9064e1fb83d6830b0fdc1ee417f87ee1772003c419000d05be208800682db104c003416b87a2001a0adc3c9000d05461e68006829f102c0034085810a001a0a4c407000d04d620280068257174c00340898112001a08fc5cb000d046e2e38006820f0f2c00341018b9a001a07fc5d1000d03ce207800681e31034003407f80fe001a077c4f1000d039e1f6800681930fac00340b18d62173a04ac0c901e202541178320812b03c401580ef092a02543838185214e0f148fa80e7050e3a7c058409581e203bc0648303012a062a078c0ef01e203cc38386c9265214fa079c0ef01ca00040cb81e5024103c607780f301920004067812d060653b42c8833b05ea1aa427680e501fe1f1c07887f7272a073c0a481190246001c03282f728022cb4a71869900ae1afc2d7822081ff0bd49bf80ce81e703bc0648745224603cc17a89af019d03ce91a87cb01ca033c077800101e214b40a8854c81e300040c5954d07ea06cc2a040ef819254c406740c981e2062c0838b0b0a3203bc07f8b1b164e139400086c9019222ac18692d30fa21e7408086e1093a0f94868818b06ba03cc865410181e2062c0838b0b0a3203bc07f8b1b164e139496987cb0fa622ac34c953b0201041e078818b01de03fc58d8b2709ca1b24455830d00020e3c0a2810180de030a07fc0f1031603bc364800101fe0dfc1c786990fea21c417240ff81e2062c18680ff0186159c06740ff961603c40c580ef266a03ce3288459162503c6077800102a22c2c0798b1b0a3603c2079c0ef11561b9493680e700020f141ce864d0c5503c607780cf061a496c853869902460c1a077c30d165254e459340e78002179c80c40c79e523c4c105820d054502a60008150814700041bf822c812b09ec015408d811a35240758d58811b03bc07a8de880bb00041f0405780ae0b2454d80450b1a457410281a9229e098c008808d0002127427881a1230a106428f807907ce0e5c35184cd00ba0862046c057153601142c6915d040a06a48a784f104c60684008808d230a473428f83e70432029411a408d808a015c54d81a9229e13c400884cd0831018e07983451b15015e54d808d229e018c8ae858d034200042e586a1071a0e5c02b8368811b018c02b858d229e2a6c0d0801100022afc8ae85d30b9618ac1f3849b0dc2127403c808d07ca0c94095809502ba3a6a04ac001093a028421780df01421562046c04522ba453c2e9858d1536068400085cb0c56126c1f38abf09e2098c880809502220094050821880c7163454d81a10002018c3158057002229b48ae406380ae0044031915d0db2087c11a8081850201e2031d14f00221ab454d80450b1a2afc8a7805700220004031801f0daa126c00084f10342461420c81d107da045401281571d36028403cc3ef00e7041c015406383421b841f384f12309015e022858d22d2000415d401b8a0e0592008c0110036015c37086cb04d2126465d40578022006c134829d00ae00ac00e803f21f64c248df81650a020eec203851102a60f143888051089e066202bc011003609a4080816302ce43ec961402186360c62008d279080e00fc21e801b00221b6487d956d0db24c74000849d003a1a8c278848b003e0c9c164808909d20df4010819722f63bbc92c8ea68023004402b8089064d015e00e8001059213a4278801f004243748bd8211047a12d2008c6ef09e2486c02b91a9003a0004a6c807f0112122c00f86d509360c9400884b90202444c1ba4057803a000427484f10916007c01090dd0bc245ec09d84b500e64c7436a91130576097a00dc03f000216341318a9b229e101c00d825d04b6015c39286d70102018a039c1970885018e000801f00c6008629285270041018e015800104ba0c440d0806322f60eec22184b902ee02840cb82190daa4c72031c02b00020974188801f09e2068426b84e907720eec25c80a104320edc36a85a5263a113401040578002006c12d825d229e00fc0448374803720ec11a914f153600fc0d0800122ba020433883ba8003015c00d823504d205bc00080630dc21b343a1808d023d018e02b801b046a09a42da87fd0c9205bc36d824d077a000436986170b1614041dd81b705b614c428f8441074e445a02bc16f0036) (ReplayFast.packedGroup 6 0x38405f81a524ba079402585b7064a3cec07682270076156a05fc25904e243cc3ca4023a4ba02a4049800b003a035c2ad80410372008a054c00b0276045c05f409381260b0405440bf821e2382054c1e5007249740514093812600e4005813909aa13140a981e504be0104054825f00f2022c072820f0425024e0058153012602a60bb8162812700e492e81e501260b040514093834a002c26b84d509961314049803b013f08ac0ce409387de0792005c02f00764b5485d80931412112410581b725aa42ec017803b0892024c105800b1d9e08ec12f826900020c940cc815e8127027c0548092813f4b5401780510076079407290bb0892002c7678153025603fc10a820f023e0c9411d825f04d2066c1f3809f0bde123409840a9a5aa00bc01d90bb089207dc0fe81b48127024c09b802f25aa42ec01d8449040e002c2af866f1d920a4a049c0a9026e2cec195802f25aa42ec01d8449040e01440f280e500163b3c0a9852b117212440498161070202fa06dc46908fa2fba05fc095017e067c06d4093812a130c192813d01261b24685416182de00e454d4137a17600bc96a803b0892086c160809504de09f415d8161057103d650f8db2814b02949ff823481b7024c36a941c805f00bc96a80e11d9e07941aa803903d9018e0318094817335ac19240638dce11f41aa83f2805f07940f58ecf25aa0794160809301c2028a005c1e502a64b5405c800b001a00ec07a852b026e00bc06d80630a2a0bc42ab8a06826f43940318dcd11c209bc11f406380c609bc087c10f1b1d03d605c80430379036e3ad80da8173079496a817101ea09bc05c40f581ea04dc470417181ea05c40d08fef069204dc82541a184de2d5a0b8c0f5068a05c409b8e4b04de03dc7fe4171868a0d1c07a8fd5026f045467d40f5834e069447080f5021f0d1c1a28fd481eb069c0d28d8f11c1036e68c83451a71034604a86e708fa24c205fc2c920e102ee83483471fb902e673480f7202d02a60a98125024e00742b940a3812a1b9c23480d0808b060c27781848073066c049803903660a4402285c9014501160cd8093007215442a282c11a6a08d201cc19b0072024c0cd801d015206ec0d984270d4607cc02280b88153024c00e80a9020204ac1f381a1014719fc05140a98126066c160822f29de000438b81db03c20b7422082350146157c021842903b201e408680888147066c06d81ba8127066c00e8137088206ec9a38427172605942c480bf0126060c07883250146000407a81f103be01ca051c00103364d1c0b28441172606ec05f8093026e060c192814f2b2245b405180948127066c0008441172607440dd85890d4a1a349a3816500861bfc85a80bf0a1204dc24d84d9026a02ec0548749045e024c0cd8001037611045c9934702ca02fc28481d10b121a9434681370936010c37f84d9026a42d405d80a90e9208bc15d819b037611045c9934702ca02fc28481d10b121a9434681370936010c37f84d9026a42d405d80a90e9208bc92e8427051645b404a915d006a09b413581810bf102ee000819b268e05942208b93037602fc28481d10b121a9434681370936564402186ff09b204d48b68095064a043c051c10d01460b24838817122ba02ec01a4171812a0aec838410f826e0c940cd8441268e05945c982c70002066c9a3816508822e4c0dd80bf0a1207442c486a50d1a04dc24d80430dfe136485a84ab29ae04d4087915d03e2070a087c19b000207bc0878225045d057e11481de821705a482a8fff02be39340858fa88297043428b410f833600040f782348213348c6c241058e2205c207ec183070201b207cc2d70129029e24885090a1a029c01240f58db20eca064c18324ba087c00b90e9162e01ec0a540c1a9de118400b821f18d9025e0218516809f0324003404b8002096a015c6570d06025200cc233003203e4015402980523c1c02580f71c050136237847907e5012e0148049847600ac08480510c3500a607a82c1009235b40268e03020a00a41378efd03c602640f7825d01563bbc39a873107861cac799857b04ea3bd4ad7804f0096030479b859d05f9013607a82c1012a3cd43318f33009235b47948e0302ce564412a8437088207bc0018735226e25dc797804321f615fc79c916906023bba024c0f51e52380c0248f3504aa07c2024ce0301fa3a0c04b87a91dde0124018825901563bf439a810f1e6e09dc77a804d1e6616743fd8f1e81eb051423d847508fa14e423480f518ce0e04ac89379090d03d679492671c0656442438fed087e03d41378d6d1dfa01440a4834701c64fb47964249811200aa123c193030508e60958094846734fc6b180f70055006600c802a846319e4134422f862608b6342809484570004113422183220842057c0af07021124045844f0a12178210fc70b02e1085e0c88538842705bc00880068423060c3d242058fa648d463740a3988e054c36480a302ca2e643f5828925be148c25d8034840319e417041ff835e3c6a0fcc645012907ce2c48184820707c4081418b862a02520a2c2c101290486169809481b7457413440d5800207c2067c38108a5030e0698072812b04840fc818b019e139c04a8145018502560f9809502a6488406d80d50402007408c84b903fe033c09081f903160d542598b39193507ce10081ff019e)))) (q (q (ReplayFast.packedGroup 6 0x402c1139491040500ce24581dd233a0c9c65840238ac61a4c34681e716f500660ee85d7026a053c018814d195235a466e83bd04060e341f382270032136434686e0803312d40ee81e7017a000a004c00f015a006c0238e3b001200140ee80310aaa006200dc00503ba00c400d824102fd006e018800503ba02b400d82410bad006e079823b0062002400281dd015a00662d1811b1ad2029c03a400f801200140ee80ad0062003c01f805504d2029c6b4867900e9002601884bd001200140188019046200c400280091c76168c0ee809502fe053c3d281dd03220abc193824e803338ec6e2400d82360252004c00503ba02b400e81cf0bad001601b80bf052600341178ca70062053405684970046089c14c8005001200640d68021012a0d4c00d8071064a0644008832701e9008600f822e80330f9405d8439048a12e47514009806e02fc149800d045e02b46538299044e00c40a68497000a01c401180191d4610e400d819307be002400f809506a60c940c1819104260e04071401b86fe08ba00cc00d045e00c407040058062086c10e803f00a215841dc83bb0096045404982c9280612bc07d800508761adc019400d806205340568037017e0a4c6538299044e008c00c80cb010e003402184b9030e061437f8491022a053c09a8505095e136429b82c91a390036018814d015a00dc05f8ca70532008c00c80cb010e3a8c0b3870303220eec00d855100421724192800d00620bc47634021832200840a8811b00d2356c2388094804306440bf871700d211ac6ad401b815a02fc65380370532006406583bb02ce03ec0c88031029a008c0438ea30e061be400d80d304d20e3404780d701ca0a2c0108d850cf20472010c03104d2053c010801f03fe175a072c031003e0c9476340d7801a059c0c886f91d46006c39c813f0d2e136424f8195029d023e3eb8134810f0f942cf856328921ae429b869305e500660118037017e0a4c1138299194e02b4018814d01ae021c09a808f091600640ad816b009600941da8059014a03b4267859f0ac603941db815d243503b602c848b2212464c2838096811f04d40188269011e03860e19402811f02b4018826920f21134071800906fe0f7a043c03104d2008c01b80bf0526089c14c80ad010e064c070839f0b423612043c0ad006e02fc14c8293044e008c06b8031194e0534043801b1d46486c0b2851101ca038c22684d509a616841458181011d0396245805923264fcc1f285630d71021e02180868033110c028801881af13040a780e10942035c0b340e183260614982800901c5035e277810c804700dc05f82990046071a05fc0a7002200c40e140a78062097c1428078806f00c402a8037010309fc12f404f8b46013a02ac03f0102097a01bc037034600c412f8281014e0eec02a8078814f00c412f828104d202b411e81a3017e07340e584b9004a0ee405381852806024c088843b01ae0234002814901e200cc26c40d7811201ca05fc03104be0a04134823d034602fc0398055097206aa05fc041011900de1ae803702a6002c0b24037817e07540e6803703d102fe1ae81a3015a00c40a680bb035a072429b40bb87ca0f4a056c5850afe08ba055c0bb20b900be91c8153005e058a04fc5850b121b8204ec6a30dc102662c281c0812f04340b14093812e059a043c039008d012e00a8125077500ce22080330a2900be0bb802e80671a442f9402f82f200ba002c52b0095000e0008003000a351412e8db904ae364c2f18099006614ec6da40059b6200140498dbc800b02b400080031b72001412b8d451b2602642f180331b6a00c601c8056800b35d40188db1000a0bfc01c90fb1ab900c60018dbf0cfe1b646dc8031012a000c10481bf0cb236ea018cd751b620bfc6ae809d010d009e36487070211000e6ce800301ee3512002cdb71b6a0fec14b40038006364c00080051b72096c6ba80bf1b6100160188d9d000a009c04a40318006364c00082591b72001404a865901c236ea013c65b013e36ea002cd450002000c6c98655000a096c6dc853d0006364c000800504b636e421b8d44800b00140138086800b0b041348d751b3a19546a280011b0e55fc6df86790cde36dc6dd856d054e001433240278006364c16082690bde35146ba80311b3a000401387610e6e45f41408d54804f35146d88925060236dc6de85a30c01000e0008003013e009a001c02703de02ac6db80e50006009a055c0ab1b720b043318094815707bc0138db10bd209746a28d75013200c405587350ebe0c046de858301ca36dc97f86e90b4e035a072cc571b7d009e6dd80270582025432c865d1b7236dc12e80e4804f36ec1118d9d1a8a0b5404c81dd28f61dd439b80ab004e0dd2072cdb11aea08dc0f882231b3a080c33080950cf236fa070c271013d035e6ba8db10602021c264868f1b7902fe1808dbd015b1b646df409f9b3a351407b8073051e36cc6d88289068e364a001c0bf1b7a027c6dc856f04e235140568d93086e178c3028002817f351413e87e6813f36c4000825d01270c046ba404b8a4a0432020c0550115008e07080928017024c070809300161354265804b0046135c262804104e2501a020c1a504d2010404f404b80460694049800b09aa079407080bf0096035c076866f08a5035e01d84de8097002c26a80930046) (q (ReplayFast.packedGroup 6 0x451c19984d302de3a9400a8090808f50ac13440458032051402281e71f91011600c814501f6062c019803f006a08d41418287059202840f28536806b00e411a8283050e0934134823b1c76160436d818d0bb6089c03f802502b202d429b85652002418c82f84851c9d00ce0a2822f011e00d200cc1450032007c011822e8033000400c820b041e017c01f80890316051411d8031036205cc1aa8069014604a200cc03900be020c03e80890316051411d80fb04d2097c0228043050e02a41138033004a011c0ac8537003102a60a28f3a80bf0514030814500be029e00f823480bf0724041807d028a08ec00082270362009405a805e8147029c0a2823b032201ac05140a7807205140f284550022007c030820b0c79028e01c8169060a526c17140a19f563a448009061062243d203cc28900f102560bc800a80b7016c002400f8caa003a001c0030129009e32a8026813f195405c409b81920252031c65500c5026632a80d0812f1954051409382020252047c2010129023606380948117030404a4087820a0252040c55f012901de32a824280eb1954059406d85460252035c4fd0129005e00b809480d3073c04a4061836e025200fc01f0129017e31c809480b719543b440598caa12c202ac6551959014696d8094809f1c4404a404b8cee0252022c66f0129010e3368094807f18fc04a40378b92025201ac687012900ce1ca8094805319541924023841e0854134401b830605b200cce99214239c4327909c801f167c2eb400987e203342274005800a00641378023000f001400c826f001200c40038099008d001e0078525000a0064137827900120b0415d81f10062060c00d8807042243a42248029000e01b4245803501c600cc0e040358afe01647b285d68067122c0ab80a10d3900a626380e701c6055c050869d0381006e00280190702113400780df01b2002415d81f1011603f483c801d0971003e002800f0582025415d81f1006211ec23a847d003616142bf810716ca004403b401b800a0b0404a81f108f6002400d802901460f7c1c080ef042500a6002801904de008e018803480370014160801904f20aec011801b0051008e002801904f209bc0f88023021a02a40ba816480470014160801904f20aec00dcecd00e9006600d8019000a0b0404a81f1006211ec23a846908fa033c6338441268e070483c809704da002a00dc019000a0b0404a81f10062096423d847508d211f4067803518cd006600780050582025415d81f1053a11ec067801905360d743f4809508d211d4018803308d211d400d8035053d006e00d80351509006e1c987970f32448c10291fd16290066002826d100e0014136825904520694160809503e211ec067846908ea0aec00c834306ca11841bd810702b64d1c8b6806b025a0e940b2843909c604641c381431ca61d1200cc005058202540f8847b019e11a415d8019157254c451d4019800a09b412c8229034a0b0404a81f108f6033c2348475053a00645828a25020e4d1c8b6806b02ca10e408c8b1706c6050200cc47b06c20234079836d01d649a2007c00f000a09d4160809503e211ec067826b04e6068c00482bb0032074c00d80230146056c1dc809b025e052a011c0950bae11ec0c181d3008211a423a81a3000e13541d480230136008601084608047074c0d180250082060c00384d50752149401883b9004600ce01a8460804700c401081650382023408985f306c60d843678b16804328c4542401b800a09d4160809503e211ec067846908ea16142bf81071e7a0d5423040198082025423d80610032006c0c1857f000d006e00c809508f601142eb80068033025423e8469067e036c1af808c801f0014160809503e211ec135827300120aec2d481d50082013c0c181c503ce02aa004c019008600141608095057607c40bf813502a2002483c844d053d002600c800505760b040bf816b02a204d4021809503e211d40bd800f001100660219079036600140f882c1012a006423d816a8033010c00282bb03e20b0404a80191d46059c01f801b004614c404f8193058202540108006804735c412390e88037010c751801b013e064a00dc005057607c416080950032006c010c381053d006e021800503e241e47518167007e001c0868153097d0066021847b08ea05440b5817b00120e04007d0790899002623e846908ea1184633925d160a36ac542400580620014004800f007e01543ea400f801200140ee8031001e00640ea801b03ce175200dc031000a0024007801903aa00840eb81dd00360244078402183ba079c690401b801202b400281dd001e1544018801903aa006c2d481d70b56155426c825f0c4a04441dd401b80621244312825e803300c43ea822f03360042007c009000a0774018800f1112079c0188009000a003c3ea80ad029a1324247825f00320a6402880b0803300c4004800511121f54671822f015a0dfc1ef804701de052418f400f800a07740568031029a068c1c6800f0d62016c6698078801f00c40028009001e006404a80ad029a068c1c6848f045e077400d804500be0d4c1bf83e70db2004434b83170ba9006e04a80810279006604a81dd0a4a133c690813d063a079a007c021001300140ee80ad00620534007801b1c760f7c023848b001200640d1838d004600cc268832303f6) (ReplayFast.packedGroup 6 0x646988002803b000c01080590b0e0064a84800280331b4436b8296800b0a2400240178006006c0f2400d802e497400b852d001a017c93d8017000e064200bc003000e079400f8018802b008c00140138042000a006c0030036000c0f2800d002614b402e4013803e0ca2006c003003e003400381e500310036001800d00360642006c003001a0084108400d8006003400782f911220cf2007c01f000500360038003003a3fb40b384b9001a008403f400d9fda00740008167020612e2001c003001a001c0f28067000e003c0008070801f000c00680150059003600180070322003493d804a801b000c0038221005e079403280408007001c0f2800f007e003c006803b000e000c110804d004e1b1c02d400f801a54c402380370002000c007800700aa064400981ef0091000e1e281990e0e001c0c88221002e000c799400d801a54c40198043001a359401f4033801a00cc2b38044806700d40038033009a00540778001266a01bc0f8920d002200c403c825e806754e401f400d801a001c03a8043000200cc296803700d2014c7f6816302ce004c0aa84b9024e07bc03e806a80eb2974006407183e200aa02cc269006239fa013c36300b20132001c027000500e604f8002802300e4008406d80ee000a035c03900ea000a034c0390a8d019e01c830480cb4e24001406380722bda030c03925d5017e01c853280bb00e428e405b87f2000a02cc039096d015e02c800280ab44440014053a2ae000a028c2b10005013e1568002809b00e4587404b8072119a023c0391511011601c8adc808700e40bd40418072115201fc039161900ee01c8b08806f00e454640358072226a019c03910d500be01c83fe805b00e41f940298cc2000a011c45b000500862368002803f11c4001401b88ea000a00bc5b90005005623b8002802700e451c400f80722a3a006c0391445002e0148002800f000400180390016001c00680970b6e0432006c003001611ec0c194608017000c003847b0016062400983810072000c23d800b0306084c003800f002a43a400686d9004500560058007001e005415d83ee802b000c23d800b003600c40038189002600542c9817c802b000c01c847b0016006c2258004801f00e4001847b0306084c0c480130a4a003c00d805500b5003e001847b001e00f401d907902fa164c0cb400f800611ec0578449001e065c2be857b1725004e01c800308d211d423082b1031d003601c800308f6002c0c182130b5e11d42568007031211a4006801505620d8c00980b7032e033c5c986290bf60cbc37b401580720cb422a874707fd004e00182b10072547c9348b0c801b00e4010400b800600e423e84750c0e00e41f9953918f1001e001803908ea11f423d821107e60ac4003817b00c62a2427192b70246014c584916518f652dc5f340078072000c23e8475224e025c04c83f327ce110c009801515120374a988b088007007c016800b0d32472c01c800b0006005c003801d005e01340f680ef07020144350800d042500be01c801f000e11cc0bd401f8006005c17c802f003e0194001801700161a640168019245e4b9c16f402f8072005c003800303d9007e0018017003200b417c84ed00161a640c582eb27161fdc8ef801f11920d74017401f802e000c0c58128801b024c006838c801700e400f86e10d96000c00b8007028a0ef4005805d0066013404940338072000c00b8007006607e40f64033803e0514116400b828a007c01f822d0072000c00b8007009a0032001c355005a001c00b803305922f44086815302ca002c1ae80950232000c7268e8f00ca03a40a0403380660554003801702c605940868095244100ce00b801f000e00cc193803506aa3a8482e810d02a605940308003012a012c01d8041082d00d600b8033064e00740038ea1021a00d401e82cc806b00cc1938355000500ce0008007002e0484019803506aa0234086800303ee3bec0858822806b00e40198057003e0004090854903ba0c2c10581f503520d54016800700da3734848908b1f6e15ac033403380020484030402d807200cc003802d08e60cb2016c02d2a7200e4019802d151a14641aa85c2805b00cc003818b08e600b2019c01703162a9c5529539065100b601c84ac8007001ca538002802f001c00b8463010d005e01c925d01f214b4003801706862c14237809a802f03e401983ab002e00b2019c039006603e4296800700f6022c8ee8460806700e492e80f90a5a28946228a84805b062c6484007800205140308007028a08ec345802d02060aaa016c007028a01c4345823b00fa0aaa015c24900e10066187803907e601ec17c4007803205140398007003e0202003c145003201cc0038043066d001e01c8145003201cc0008007005a00ac14280a6805b08e41938191003a00640a2801f00d600b411a402b80720064000814500e6034c06280a501960794015801d003e01ac03082350b0208a41f385db071a1b8404e81dd041a06bc2479119028e347410c402b8316051401f801f045e00e40a28019007e0004003802b009e007c01b8265064e00b601c80730c7a079414284ad060a0d8c5f8402b803e1b8c01590b5006e168c24983271cb641dc837802c8033007c00c818b028a08ec07d8269046a0934019803f050e0a0c01a8045008e00c411384b5064e))) (q (ReplayFast.packedGroup 3 0x1fd455d40198476004c01580c30026022401e807f01f60eec0cb94fb22d62e4a004c009000e0352008c191009100260098003001a002411d80070442000400880cf00e6065c03f8085085a41e4012811500160d54159400b84d208ec36c81990072106c0054011800e034a002cc430005000612f80010022001403940098062001c00c907900123a8c37c823b0a4e086401e80c28033000c0038019004200aa00cc0070322007400c85870b1601b200cc00d0006001c0c8801d0042006400f802900460e2c013843520be015c83640279c9e015c72b4023801a000c00381910266015c1b0907b086a397200fc0030042) (q (ReplayFast.packedGroup 2 0x40018017002a2892001c00f000605a4030400380061c1c00382168007002414e800300210026296816900c60de40064005aa620032001c05100190006001801b01aa003400c823b002608840f2800900560004061808900fe021407d83bb019e065c08c842d0972009408a800b000a31040278699157a) (ReplayFast.packedGroup 0 0x1000e004c1104001800e0794001800f002a00040028b108007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36860 : (runProg 6 (evenMask 217) (s36860,get4 s36860 0) p36860).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h26 h28 h29 h40 h64 h70 h76 h78 h87 h90 h94 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u93 := (R u29 Z1466 29)
  have u104 := (R u40 Z2049 40)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s36860 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3863,(R Z7644 u28 28),(R u1 Z3 1)⟩,⟨Z1024,(R Z4886 u124 124),Z1024,Z1024⟩,⟨(R u40 Z1856 40),Z5701,(R u40 Z1856 40),(R u40 Z1856 40)⟩,⟨Z2757,(R (R Z6928 u16 16) u70 70),Z2757,Z2757⟩⟩,⟨⟨Z177,(R (R Z4112 u76 76) u124 124),(R Z7774 u94 94),Z177⟩,⟨(R u87 Z1186 87),(R (R Z5026 u76 76) u124 124),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u40 Z2074 40),(R Z5836 u124 124),(R u40 Z2074 40),(R u40 Z2074 40)⟩,⟨(R Z2887 u104 104),(R Z7060 u16 16),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z396,Z4558,Z396,Z396⟩,⟨(R u26 Z1325 26),(R Z5282 u124 124),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u45 Z2312 45),Z6422,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3262,(R (R Z7334 u16 16) u94 94),Z3262,Z3262⟩⟩,⟨⟨Z775,Z4768,Z775,Z775⟩,⟨(R u87 Z1616 87),Z5448,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u113 Z2552 113),(R Z6792 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3563,(R Z7457 u94 94),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3983,(R Z7672 u64 64),(R u65 Z31 65)⟩,⟨Z1041,(R Z4928 u76 76),Z1041,Z1041⟩,⟨(R u45 Z1898 45),Z5767,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u126 Z2778 126),(R Z6960 u70 70),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u65 Z233 65),Z4228,(R Z7811 u64 64),(R u65 Z233 65)⟩,⟨Z1213,(R Z5046 u76 76),Z1213,Z1213⟩,⟨Z2196,Z5865,Z2196,Z2196⟩,⟨(R u126 Z2978 126),(R (R Z7178 u16 16) u28 28),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z474,Z4592,Z474,Z474⟩,⟨Z1393,Z5303,Z1393,Z1393⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6552 u28 28),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3325,(R (R Z7362 u16 16) u94 94),Z3325,Z3325⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4791,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1668,Z5476,Z1668,Z1668⟩,⟨(R u113 Z2604 113),Z6824,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3632,(R Z7503 u94 94),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4028,(R Z7703 u94 94),(R u65 Z69 65)⟩,⟨Z1105,(R (R Z4949 u76 76) u124 124),Z1105,Z1105⟩,⟨(R (R (R Z1993 u70 70) u104 104) u110 110),Z5790,(R (R (R Z1993 u70 70) u104 104) u110 110),(R (R (R Z1993 u70 70) u104 104) u110 110)⟩,⟨Z2821,(R Z6978 u70 70),Z2821,Z2821⟩⟩,⟨⟨(R Z324 u23 23),Z4310,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R u87 Z1231 87),(R Z5205 u124 124),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u107 Z2228 107),(R Z6056 u70 70),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z7239 u94 94),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z4664 u124 124),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R (R Z1464 u76 76) u124 124),Z5354,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u49 Z2497 49),(R Z6718 u70 70),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3388,Z7406,Z3388,Z3388⟩⟩,⟨⟨(R Z958 u23 23),Z4839,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1753,Z5498,Z1753,Z1753⟩,⟨Z2651,(R Z6848 u94 94),Z2651,Z2651⟩,⟨Z3735,(R Z7569 u94 94),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4076 u76 76),(R Z7743 u28 28),(R u65 Z130 65)⟩,⟨(R Z1143 u94 94),(R Z4998 u76 76),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u40 Z2055 40),Z5813,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R u40 Z2850 40),(R (R Z7004 u70 70) u94 94),(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨(R u87 Z346 87),Z4484,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1247,Z5253,Z1247,Z1247⟩,⟨(R u43 Z2245 43),(R Z6316 u94 94),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),(R Z7295 u16 16),(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),Z4720,(R (R (R u78 Z720 78) u94 94) u110 110),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨(R u29 Z1575 29),Z5389,(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u113 Z2520 113),(R Z6765 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3495,Z7430,Z3495,Z3495⟩⟩,⟨⟨Z992,Z4868,Z992,Z992⟩,⟨Z1784,(R Z5677 u124 124),Z1784,Z1784⟩,⟨(R u49 Z2682 49),(R Z6888 u70 70),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3800,(R Z7598 u94 94),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3875,(R Z7650 u28 28),(R u65 Z19 65)⟩,⟨Z1028,(R Z4891 u124 124),Z1028,Z1028⟩,⟨Z1873,Z5753,Z1873,Z1873⟩,⟨(R u126 Z2762 126),(R Z6935 u70 70),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z186,Z4192,(R Z7779 u94 94),Z186⟩,⟨(R u87 Z1190 87),(R Z5031 u76 76),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z5844 u124 124),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R Z2891 u104 104),(R Z7098 u94 94),(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨(R (R Z403 u70 70) u104 104),Z4566,(R (R Z403 u70 70) u104 104),(R (R Z403 u70 70) u104 104)⟩,⟨(R (R u26 Z1331 26) u28 28),Z5287,(R (R u26 Z1331 26) u28 28),(R (R u26 Z1331 26) u28 28)⟩,⟨(R u109 Z2322 109),Z6442,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u126 Z3294 126),(R (R Z7343 u16 16) u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u78 Z807 78),Z4775,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1625,Z5453,Z1625,Z1625⟩,⟨(R u113 Z2556 113),(R Z6797 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3574,Z7464,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4002,Z7682,(R u1 Z36 1)⟩,⟨(R u87 Z1072 87),(R Z4932 u76 76),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u109 Z1925 109),(R Z5771 u124 124),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2787,(R Z6964 u70 70),Z2787,Z2787⟩⟩,⟨⟨Z263,Z4236,(R Z7829 u64 64),Z263⟩,⟨Z1217,(R (R Z5051 u76 76) u124 124),Z1217,Z1217⟩,⟨(R Z2203 u110 110),Z5972,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u43 Z3005 43),Z7191,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4612 u124 124),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1399,Z5309,Z1399,Z1399⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6586 u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3352,(R (R (R Z7369 u16 16) u64 64) u94 94),Z3352,Z3352⟩⟩,⟨⟨Z883,(R Z4796 u124 124),Z883,Z883⟩,⟨(R Z1672 u94 94),Z5481,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u113 Z2616 113),(R Z6830 u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3641,(R (R Z7522 u28 28) u94 94),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4036,Z7710,(R u1 Z89 1)⟩,⟨Z1109,(R Z4957 u76 76),Z1109,Z1109⟩,⟨Z2022,Z5795,Z2022,Z2022⟩,⟨(R u87 Z2828 87),(R (R Z6983 u70 70) u94 94),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z331,Z4332,Z331,Z331⟩,⟨(R u87 Z1235 87),Z5213,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u107 Z2233 107),Z6118,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 (R u109 Z3134 109) 126),(R (R Z7248 u28 28) u94 94),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4678,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u29 Z1471 29),Z5362,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u113 Z2508 113),(R Z6723 u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3434,Z7412,Z3434,Z3434⟩⟩,⟨⟨(R u87 Z967 87),Z4844,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1768,(R Z5503 u124 124),Z1768,Z1768⟩,⟨Z2661,(R Z6853 u94 94),Z2661,Z2661⟩,⟨Z3759,Z7576,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z150,(R Z4088 u76 76),(R (R Z7747 u28 28) u64 64),Z150⟩,⟨(R (R Z1147 u70 70) u94 94),(R Z5013 u76 76),(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨(R u40 Z2059 40),Z5819,(R u40 Z2059 40),(R u40 Z2059 40)⟩,⟨(R u40 Z2859 40),(R (R (R Z7008 u64 64) u70 70) u94 94),(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨Z356,Z4494,Z356,Z356⟩,⟨Z1296,Z5268,Z1296,Z1296⟩,⟨(R u43 Z2250 43),Z6350,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z3232 u64 64),(R Z7299 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z724,(R Z4735 u76 76),Z724,Z724⟩,⟨Z1582,Z5396,Z1582,Z1582⟩,⟨(R u49 Z2524 49),(R Z6771 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3501,Z7436,Z3501,Z3501⟩⟩,⟨⟨Z999,Z4872,Z999,Z999⟩,⟨(R u107 Z1815 107),Z5683,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2708 113),(R Z6893 u70 70),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3816,(R Z7603 u94 94),Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3883,(R Z7655 u94 94),(R u65 Z23 65)⟩,⟨Z1032,Z4897,Z1032,Z1032⟩,⟨(R Z1884 u104 104),Z5757,(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨Z2770,(R Z6939 u70 70),Z2770,Z2770⟩⟩,⟨⟨(R Z191 u76 76),Z4208,(R (R Z7790 u64 64) u94 94),(R Z191 u76 76)⟩,⟨(R u87 Z1195 87),(R Z5036 u76 76),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5851 u124 124),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2930 113),(R Z7129 u28 28),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4573,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1384 u28 28),Z5293,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 Z2326 109),(R Z6460 u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u126 Z3304 126),(R (R Z7352 u16 16) u64 64),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u78 Z818 78),Z4779,(R u78 Z818 78),(R u78 Z818 78)⟩,⟨(R (R Z1649 u16 16) u64 64),Z5467,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2576 49),Z6806,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3589,(R Z7473 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4011,(R (R Z7688 u28 28) u94 94),(R u1 Z41 1)⟩,⟨Z1097,(R Z4937 u76 76),Z1097,Z1097⟩,⟨Z1943,Z5778,Z1943,Z1943⟩,⟨(R Z2811 u23 23),(R Z6969 u70 70),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R Z271 u14 14),(R Z4244 u124 124),(R Z7850 u64 64),(R Z271 u14 14)⟩,⟨Z1221,Z5196,Z1221,Z1221⟩,⟨(R u43 Z2214 43),(R Z5992 u28 28),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3041 107),Z7200,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u43 Z522 43),Z4630,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1410,Z5318,Z1410,Z1410⟩,⟨Z2480,(R Z6596 u94 94),Z2480,Z2480⟩,⟨Z3372,(R Z7390 u16 16),Z3372,Z3372⟩⟩,⟨⟨Z922,Z4804,Z922,Z922⟩,⟨(R Z1677 u94 94),Z5487,(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨Z2633,(R (R Z6839 u28 28) u94 94),Z2633,Z2633⟩,⟨Z3691,(R (R Z7530 u28 28) u64 64),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4046,(R (R Z7733 u28 28) u94 94),(R u65 Z115 65)⟩,⟨Z1113,(R (R Z4963 u76 76) u124 124),Z1113,Z1113⟩,⟨(R Z2046 u104 104),(R Z5799 u124 124),(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨(R u87 Z2833 87),(R (R Z6994 u28 28) u70 70),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z335,Z4354,Z335,Z335⟩,⟨Z1239,Z5217,Z1239,Z1239⟩,⟨(R u107 Z2237 107),(R Z6242 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u109 Z3145 109),(R (R Z7256 u28 28) u64 64),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4696,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1490 29),Z5377,(R u29 Z1490 29),(R u29 Z1490 29)⟩,⟨(R u113 Z2512 113),(R Z6732 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3460,Z7418,Z3460,Z3460⟩⟩,⟨⟨Z971,Z4859,Z971,Z971⟩,⟨Z1772,Z5664,Z1772,Z1772⟩,⟨Z2670,Z6865,Z2670,Z2670⟩,⟨Z3764,Z7583,Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z161,(R Z4098 u76 76),(R Z7759 u28 28),Z161⟩,⟨(R u87 Z1178 87),(R Z5017 u76 76),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u40 Z2063 40),Z5824,(R u40 Z2063 40),(R u40 Z2063 40)⟩,⟨Z2870,(R (R Z7015 u64 64) u70 70),Z2870,Z2870⟩⟩,⟨⟨(R u40 Z363 40),(R Z4502 u124 124),(R u40 Z363 40),(R u40 Z363 40)⟩,⟨(R (R Z1305 u90 90) u93 93),Z5272,(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R u107 Z2270 107),Z6384,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3237,(R (R Z7310 u16 16) u28 28),Z3237,Z3237⟩⟩,⟨⟨(R Z749 u16 16),(R Z4742 u76 76),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1591,Z5403,Z1591,Z1591⟩,⟨(R u49 Z2528 49),Z6781,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3519,(R Z7445 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z1008,Z4877,Z1008,Z1008⟩,⟨(R u107 Z1828 107),Z5689,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2718 113),(R Z6905 u70 70),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3826,Z7613,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3974 u76 76),Z7663,(R u65 Z27 65)⟩,⟨Z1036,(R Z4921 u76 76),Z1036,Z1036⟩,⟨(R Z1888 u104 104),Z5762,(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨(R u126 Z2774 126),(R (R Z6945 u64 64) u70 70),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨(R u1 Z200 1),Z4220,(R (R Z7795 u64 64) u94 94),(R u1 Z200 1)⟩,⟨(R u87 Z1199 87),(R Z5041 u76 76),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2177,(R Z5857 u124 124),Z2177,Z2177⟩,⟨Z2946,(R Z7151 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z459,(R Z4578 u124 124),Z459,Z459⟩,⟨Z1389,Z5298,Z1389,Z1389⟩,⟨(R u45 Z2331 45),(R Z6530 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3315 u124 124),(R (R Z7358 u16 16) u28 28),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4784,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1657,Z5472,Z1657,Z1657⟩,⟨(R u49 Z2588 49),Z6813,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3616,(R Z7485 u64 64),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4019,(R (R Z7696 u28 28) u64 64),(R u1 Z45 1)⟩,⟨Z1101,(R Z4944 u76 76),Z1101,Z1101⟩,⟨Z1962,(R Z5783 u124 124),Z1962,Z1962⟩,⟨(R u87 Z2817 87),(R (R Z6973 u70 70) u94 94),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z309,Z4256,Z309,Z309⟩,⟨(R Z1226 u23 23),Z5201,(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨(R u43 Z2224 43),(R Z6044 u70 70),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z3047 u124 124),(R Z7218 u94 94),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u107 Z556 107),Z4648,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1460 u76 76) u90 90),Z5323,(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨(R (R Z2485 u104 104) u110 110),(R Z6626 u64 64),(R (R Z2485 u104 104) u110 110),(R (R Z2485 u104 104) u110 110)⟩,⟨Z3380,(R (R Z7397 u16 16) u64 64),Z3380,Z3380⟩⟩,⟨⟨(R Z933 u90 90),Z4808,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5493,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2645,(R Z6844 u28 28),Z2645,Z2645⟩,⟨Z3715,Z7557,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4056 u76 76),(R (R Z7738 u28 28) u94 94),(R u65 Z125 65)⟩,⟨Z1125,(R Z4994 u76 76),Z1125,Z1125⟩,⟨(R u40 Z2051 40),Z5807,(R u40 Z2051 40),(R u40 Z2051 40)⟩,⟨(R u40 Z2843 40),(R (R Z6999 u28 28) u70 70),(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨(R u87 Z342 87),Z4368,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1243,Z5248,Z1243,Z1243⟩,⟨(R u107 Z2241 107),Z6304,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 Z3195 126),(R (R Z7264 u64 64) u94 94),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u109 Z657 109),Z4708,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u29 (R u26 Z1524 26) 29),Z5383,(R u29 (R u26 Z1524 26) 29),(R u29 (R u26 Z1524 26) 29)⟩,⟨(R u113 Z2516 113),Z6740,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3467,(R Z7424 u28 28),Z3467,Z3467⟩⟩,⟨⟨Z982,Z4863,Z982,Z982⟩,⟨Z1779,Z5668,Z1779,Z1779⟩,⟨Z2677,(R Z6877 u64 64),Z2677,Z2677⟩,⟨Z3793,(R Z7593 u28 28),Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z166,(R Z4104 u76 76),(R (R Z7768 u28 28) u64 64),Z166⟩,⟨(R u87 Z1182 87),(R Z5022 u76 76),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u40 Z2067 40),(R Z5829 u124 124),(R u40 Z2067 40),(R u40 Z2067 40)⟩,⟨Z2877,(R Z7031 u70 70),Z2877,Z2877⟩⟩,⟨⟨(R u40 Z372 40),Z4553,(R u40 Z372 40),(R u40 Z372 40)⟩,⟨(R u26 Z1315 26),Z5278,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u45 Z2301 45),(R Z6410 u28 28),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3246,(R (R Z7323 u16 16) u94 94),Z3246,Z3246⟩⟩,⟨⟨Z758,(R Z4746 u76 76),Z758,Z758⟩,⟨(R u87 Z1606 87),Z5411,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u49 Z2532 49),Z6786,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3545,(R (R Z7452 u28 28) u64 64),Z3545,Z3545⟩⟩,⟨⟨Z1019,Z4882,Z1019,Z1019⟩,⟨Z1847,(R Z5695 u124 124),Z1847,Z1847⟩,⟨Z2731,(R (R Z6919 u16 16) u70 70),Z2731,Z2731⟩,⟨Z3859,(R Z7633 u28 28),Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3864,(R Z7645 u28 28),(R u1 Z4 1)⟩,⟨Z1025,Z4888,Z1025,Z1025⟩,⟨Z1861,(R Z5702 u124 124),Z1861,Z1861⟩,⟨(R Z2758 u62 62),(R (R (R Z6931 u16 16) u64 64) u70 70),(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨Z179,(R Z4118 u76 76),(R (R Z7775 u64 64) u94 94),Z179⟩,⟨(R u87 Z1187 87),(R Z5028 u76 76),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u40 Z2075 40),(R Z5840 u124 124),(R u40 Z2075 40),(R u40 Z2075 40)⟩,⟨Z2888,(R (R Z7067 u16 16) u64 64),Z2888,Z2888⟩⟩,⟨⟨(R Z400 u70 70),Z4560,(R Z400 u70 70),(R Z400 u70 70)⟩,⟨(R u26 Z1326 26),Z5284,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u109 Z2319 109),Z6430,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3263,(R Z7335 u16 16),Z3263,Z3263⟩⟩,⟨⟨Z776,Z4769,Z776,Z776⟩,⟨Z1617,Z5449,Z1617,Z1617⟩,⟨(R u113 Z2553 113),Z6794,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3564,(R Z7458 u94 94),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3984,Z7678,(R u65 Z32 65)⟩,⟨Z1042,(R Z4929 u76 76),Z1042,Z1042⟩,⟨(R u45 Z1899 45),Z5768,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2779,(R (R Z6961 u28 28) u70 70),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z237 65),Z4230,Z7813,(R u65 Z237 65)⟩,⟨Z1214,(R Z5047 u76 76),Z1214,Z1214⟩,⟨Z2197,(R Z5867 u124 124),Z2197,Z2197⟩,⟨(R u126 Z2989 126),(R (R Z7179 u16 16) u94 94),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u26 Z475 26),Z4594,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1394,(R Z5304 u124 124),Z1394,Z1394⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6568 u28 28) u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3328,(R (R Z7365 u16 16) u94 94),Z3328,Z3328⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4792,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1669,Z5477,Z1669,Z1669⟩,⟨(R u113 Z2605 113),Z6825,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3633,Z7507,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4031,(R (R Z7704 u64 64) u94 94),(R u65 Z70 65)⟩,⟨Z1106,(R Z4951 u76 76),Z1106,Z1106⟩,⟨(R (R Z1994 u70 70) u110 110),Z5791,(R (R Z1994 u70 70) u110 110),(R (R Z1994 u70 70) u110 110)⟩,⟨(R u87 Z2822 87),(R Z6980 u70 70),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z328,Z4322,Z328,Z328⟩,⟨(R u87 Z1232 87),Z5207,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u107 Z2229 107),(R (R Z6066 u70 70) u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R Z3078 u28 28) u64 64),Z7240,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R Z587 u16 16),Z4670,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R (R Z1465 u76 76) u90 90) u124 124),Z5355,(R (R (R Z1465 u76 76) u90 90) u124 124),(R (R (R Z1465 u76 76) u90 90) u124 124)⟩,⟨(R u49 Z2505 49),(R Z6719 u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3390,Z7408,Z3390,Z3390⟩⟩,⟨⟨(R Z959 u23 23),Z4840,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1754,Z5499,Z1754,Z1754⟩,⟨Z2653,(R Z6849 u94 94),Z2653,Z2653⟩,⟨Z3739,Z7571,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z139,(R Z4082 u76 76),(R Z7744 u28 28),Z139⟩,⟨(R Z1144 u70 70),(R (R Z4999 u76 76) u124 124),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨(R u40 Z2056 40),(R Z5815 u124 124),(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨(R u40 Z2852 40),(R (R Z7005 u70 70) u94 94),(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨Z348,Z4486,Z348,Z348⟩,⟨Z1253,Z5254,Z1253,Z1253⟩,⟨(R u43 Z2246 43),Z6332,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R Z7296 u16 16),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110),(R Z4726 u124 124),(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110),(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110)⟩,⟨(R u29 Z1576 29),Z5390,(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u113 Z2521 113),(R Z6767 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3496,(R Z7433 u64 64),Z3496,Z3496⟩⟩,⟨⟨Z993,Z4869,Z993,Z993⟩,⟨(R u43 Z1789 43),Z5679,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2688 49),(R Z6889 u70 70),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3803,(R Z7600 u94 94),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3880,(R (R Z7651 u28 28) u64 64),(R u65 Z20 65)⟩,⟨Z1029,Z4893,Z1029,Z1029⟩,⟨Z1877,Z5754,Z1877,Z1877⟩,⟨Z2764,(R (R Z6936 u28 28) u70 70),Z2764,Z2764⟩⟩,⟨⟨(R Z188 u76 76),Z4194,(R (R Z7781 u64 64) u94 94),(R Z188 u76 76)⟩,⟨(R u87 Z1192 87),(R Z5032 u76 76),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5846,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2892 u104 104),(R Z7108 u28 28),(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨(R Z404 u104 104),Z4568,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1360,Z5288,Z1360,Z1360⟩,⟨(R u109 Z2323 109),(R Z6446 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3298,(R (R Z7344 u16 16) u94 94),Z3298,Z3298⟩⟩,⟨⟨Z812,Z4776,Z812,Z812⟩,⟨Z1627,Z5464,Z1627,Z1627⟩,⟨(R u113 Z2557 113),Z6801,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3575,Z7466,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4003,Z7683,(R u1 Z38 1)⟩,⟨(R Z1093 u93 93),(R Z4933 u76 76),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u109 Z1930 109),Z5773,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2789,(R Z6966 u70 70),Z2789,Z2789⟩⟩,⟨⟨(R Z268 u14 14),Z4238,Z7843,(R Z268 u14 14)⟩,⟨Z1218,(R Z5053 u76 76),Z1218,Z1218⟩,⟨(R Z2204 u110 110),Z5976,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u43 Z3009 43),(R Z7192 u28 28),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z512,Z4620,Z512,Z512⟩,⟨Z1407,(R Z5311 u124 124),Z1407,Z1407⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6588 u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3353,(R Z7375 u16 16),Z3353,Z3353⟩⟩,⟨⟨(R u26 Z894 26),Z4798,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R Z1673 u94 94),Z5483,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2617 113),Z6834,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3656,(R Z7523 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4038 u124 124),(R Z7711 u64 64),(R u1 Z91 1)⟩,⟨Z1110,(R Z4960 u76 76),Z1110,Z1110⟩,⟨Z2038,Z5796,Z2038,Z2038⟩,⟨Z2830,(R (R Z6991 u64 64) u70 70),Z2830,Z2830⟩⟩,⟨⟨(R u87 Z332 87),Z4338,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1236 87),Z5214,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u107 Z2234 107),(R Z6134 u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z7252 u28 28),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4682 u124 124),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u29 Z1477 29),Z5373,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2509 113),(R Z6724 u70 70),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3436,(R Z7413 u28 28),Z3436,Z3436⟩⟩,⟨⟨(R u87 Z968 87),Z4845,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1769,Z5505,Z1769,Z1769⟩,⟨Z2664,(R Z6854 u94 94),Z2664,Z2664⟩,⟨Z3760,(R Z7577 u64 64),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z158,(R Z4090 u76 76),(R Z7750 u28 28),Z158⟩,⟨(R u87 Z1175 87),(R Z5014 u76 76),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u40 Z2060 40),(R Z5820 u124 124),(R u40 Z2060 40),(R u40 Z2060 40)⟩,⟨(R Z2862 u64 64),(R Z7011 u70 70),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u40 Z357 40),Z4496,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R (R Z1301 u90 90) u93 93),Z5269,(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R u43 Z2251 43),Z6356,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z3234 u64 64),(R Z7303 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4736 u76 76),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1584 29),Z5398,(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u49 Z2525 49),(R Z6774 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3505,Z7442,Z3505,Z3505⟩⟩,⟨⟨Z1001,(R Z4873 u124 124),Z1001,Z1001⟩,⟨(R u107 Z1818 107),(R Z5684 u124 124),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2712 113),(R Z6897 u70 70),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3817,(R (R Z7604 u64 64) u94 94),Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3885,(R Z7656 u94 94),(R u65 Z24 65)⟩,⟨Z1033,(R Z4898 u124 124),Z1033,Z1033⟩,⟨(R Z1885 u104 104),(R Z5758 u124 124),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R u126 Z2771 126),(R Z6941 u70 70),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R Z192 u76 76),Z4214,(R Z7791 u94 94),(R Z192 u76 76)⟩,⟨(R u87 Z1196 87),(R Z5037 u76 76),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2155,Z5853,Z2155,Z2155⟩,⟨(R u113 Z2934 113),(R (R Z7136 u28 28) u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4574,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1385 u28 28),Z5294,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2327 109),Z6476,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u126 Z3305 126),(R (R (R Z7353 u16 16) u28 28) u94 94),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u78 Z819 78),Z4780,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z5468,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2577 49),(R Z6808 u28 28),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3591,Z7479,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4012,(R Z7689 u28 28),(R u1 Z42 1)⟩,⟨Z1098,(R Z4940 u76 76),Z1098,Z1098⟩,⟨(R u40 Z1955 40),Z5779,(R u40 Z1955 40),(R u40 Z1955 40)⟩,⟨(R Z2812 u23 23),(R (R Z6970 u64 64) u70 70),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R Z272 u14 14),Z4250,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R Z1222 u23 23),Z5198,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u43 Z2221 43),(R Z5994 u94 94),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u107 Z3042 107),(R Z7201 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u43 Z531 43),Z4632,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1411,Z5320,Z1411,Z1411⟩,⟨(R (R Z2482 u104 104) u110 110),(R (R Z6597 u64 64) u94 94),(R (R Z2482 u104 104) u110 110),(R (R Z2482 u104 104) u110 110)⟩,⟨Z3373,(R (R Z7391 u16 16) u64 64),Z3373,Z3373⟩⟩,⟨⟨(R Z930 u90 90),Z4805,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5488,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2636,(R Z6840 u28 28),Z2636,Z2636⟩,⟨Z3694,(R Z7531 u94 94),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4047,(R (R Z7734 u28 28) u94 94),(R u65 Z116 65)⟩,⟨Z1114,(R Z4965 u76 76),Z1114,Z1114⟩,⟨(R Z2047 u104 104),Z5801,(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨Z2834,(R (R Z6996 u28 28) u70 70),Z2834,Z2834⟩⟩,⟨⟨(R u87 Z336 87),(R Z4358 u124 124),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1240,Z5218,Z1240,Z1240⟩,⟨(R u107 Z2238 107),Z6296,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 Z3185 126),(R Z7257 u94 94),(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4698 u124 124),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u29 Z1492 29),Z5378,(R u29 Z1492 29),(R u29 Z1492 29)⟩,⟨(R u113 Z2513 113),Z6736,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3462,Z7419,Z3462,Z3462⟩⟩,⟨⟨(R u87 Z979 87),Z4860,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1774,Z5665,Z1774,Z1774⟩,⟨Z2673,(R Z6868 u64 64),Z2673,Z2673⟩,⟨Z3767,Z7584,Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z162,(R Z4101 u76 76),(R (R Z7762 u28 28) u64 64),Z162⟩,⟨(R u87 Z1179 87),(R (R Z5018 u76 76) u124 124),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u40 Z2064 40),(R Z5825 u124 124),(R u40 Z2064 40),(R u40 Z2064 40)⟩,⟨Z2871,(R Z7018 u70 70),Z2871,Z2871⟩⟩,⟨⟨Z365,(R Z4504 u124 124),Z365,Z365⟩,⟨(R u26 Z1312 26),Z5273,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u107 Z2273 107),Z6402,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3238,(R (R Z7311 u16 16) u94 94),Z3238,Z3238⟩⟩,⟨⟨Z750,(R Z4743 u76 76),Z750,Z750⟩,⟨(R u87 Z1603 87),Z5407,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u49 Z2529 49),Z6782,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3521,(R Z7448 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z1016,Z4878,Z1016,Z1016⟩,⟨(R u107 Z1830 107),Z5692,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2719 113),(R (R Z6907 u28 28) u70 70),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3830,(R Z7617 u64 64),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3975 u76 76),Z7665,(R u65 Z28 65)⟩,⟨Z1037,(R Z4922 u76 76),Z1037,Z1037⟩,⟨(R Z1889 u104 104),Z5763,(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨(R u126 Z2775 126),(R Z6947 u70 70),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R u1 Z206 1),Z4222,(R (R Z7796 u64 64) u94 94),(R u1 Z206 1)⟩,⟨(R u87 Z1200 87),(R Z5042 u76 76),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2178,Z5859,Z2178,Z2178⟩,⟨Z2949,(R Z7166 u64 64),Z2949,Z2949⟩⟩,⟨⟨(R u26 Z462 26),(R Z4580 u124 124),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1390,Z5299,Z1390,Z1390⟩,⟨(R u45 Z2334 45),(R (R Z6534 u28 28) u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3317,(R (R Z7359 u16 16) u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4787,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1658,Z5473,Z1658,Z1658⟩,⟨(R u49 Z2591 49),(R Z6817 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3618,(R Z7488 u64 64),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4020,(R Z7697 u94 94),(R u65 Z63 65)⟩,⟨Z1102,(R Z4945 u76 76),Z1102,Z1102⟩,⟨Z1975,Z5785,Z1975,Z1975⟩,⟨Z2818,(R Z6974 u70 70),Z2818,Z2818⟩⟩,⟨⟨Z315,Z4266,Z315,Z315⟩,⟨(R u87 Z1228 87),Z5202,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R u43 Z2225 43),(R Z6050 u70 70),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z7228 u28 28),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u107 Z557 107),Z4654,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z5324 u124 124),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u49 Z2490 49),(R Z6650 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3382,Z7399,Z3382,Z3382⟩⟩,⟨⟨(R Z934 u90 90),Z4809,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5494,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2646,(R Z6845 u28 28),Z2646,Z2646⟩,⟨Z3716,Z7558,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4062 u76 76),(R (R Z7739 u28 28) u94 94),(R u65 Z126 65)⟩,⟨Z1128,(R Z4995 u76 76),Z1128,Z1128⟩,⟨(R u40 Z2052 40),(R Z5808 u124 124),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨Z2844,(R (R (R Z7000 u28 28) u64 64) u70 70),Z2844,Z2844⟩⟩,⟨⟨(R u87 Z343 87),Z4474,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1244,Z5249,Z1244,Z1244⟩,⟨Z2242,Z6308,Z2242,Z2242⟩,⟨(R u126 (R Z3205 u110 110) 126),(R Z7271 u64 64),(R u126 (R Z3205 u110 110) 126),(R u126 (R Z3205 u110 110) 126)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4710 u124 124),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u26 Z1530 26),Z5385,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u113 Z2517 113),(R Z6747 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3488,(R Z7425 u94 94),Z3488,Z3488⟩⟩,⟨⟨Z986,Z4864,Z986,Z986⟩,⟨Z1780,Z5671,Z1780,Z1780⟩,⟨(R Z2678 u124 124),(R Z6880 u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3794,(R Z7595 u28 28),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z167,(R Z4106 u76 76),(R Z7769 u94 94),Z167⟩,⟨(R u87 Z1183 87),(R Z5023 u76 76),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u40 Z2068 40),Z5831,(R u40 Z2068 40),(R u40 Z2068 40)⟩,⟨Z2879,(R (R Z7033 u64 64) u70 70),Z2879,Z2879⟩⟩,⟨⟨Z384,Z4554,Z384,Z384⟩,⟨(R u26 Z1316 26),Z5279,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u45 Z2307 45),(R Z6414 u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3258,(R Z7328 u16 16),Z3258,Z3258⟩⟩,⟨⟨Z772,(R Z4747 u76 76),Z772,Z772⟩,⟨(R u87 Z1607 87),Z5414,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u113 Z2549 113),Z6788,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3546,(R Z7453 u94 94),Z3546,Z3546⟩⟩,⟨⟨Z1020,Z4883,Z1020,Z1020⟩,⟨(R u40 Z1849 40),Z5697,(R u40 Z1849 40),(R u40 Z1849 40)⟩,⟨Z2734,(R (R Z6920 u16 16) u70 70),Z2734,Z2734⟩,⟨Z3860,(R Z7634 u94 94),Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3866,(R Z7647 u28 28),(R u1 Z8 1)⟩,⟨Z1026,Z4889,Z1026,Z1026⟩,⟨Z1866,Z5704,Z1866,Z1866⟩,⟨(R Z2759 u62 62),(R Z6933 u70 70),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z180,(R Z4120 u76 76),(R Z7777 u94 94),Z180⟩,⟨(R u87 Z1188 87),(R Z5029 u76 76),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2102,Z5842,Z2102,Z2102⟩,⟨(R Z2889 u104 104),(R Z7073 u94 94),(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z4562,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R u26 Z1327 26),Z5285,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u109 Z2320 109),Z6434,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u126 Z3292 126),(R Z7339 u16 16),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨(R u78 Z805 78),Z4772,(R u78 Z805 78),(R u78 Z805 78)⟩,⟨(R u87 Z1618 87),Z5450,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2554 113),Z6795,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3569,(R Z7459 u94 94),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3990,Z7679,(R u65 Z34 65)⟩,⟨(R Z1065 u23 23),(R Z4930 u76 76),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u109 Z1918 109),Z5769,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u126 Z2780 126),(R (R Z6962 u70 70) u94 94),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R u65 Z239 65),Z4232,(R Z7814 u64 64),(R u65 Z239 65)⟩,⟨Z1215,(R (R Z5048 u76 76) u124 124),Z1215,Z1215⟩,⟨Z2201,(R Z5870 u124 124),Z2201,Z2201⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z7180 u16 16),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R u78 Z492 78),Z4604,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1395,Z5306,Z1395,Z1395⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6570 u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3339,(R (R Z7366 u16 16) u94 94),Z3339,Z3339⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4794,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1670,(R Z5478 u124 124),Z1670,Z1670⟩,⟨(R u113 Z2612 113),(R Z6828 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3635,(R Z7511 u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4032,Z7707,(R u65 Z71 65)⟩,⟨Z1107,(R Z4954 u76 76),Z1107,Z1107⟩,⟨(R (R (R Z1995 u70 70) u104 104) u110 110),Z5792,(R (R (R Z1995 u70 70) u104 104) u110 110),(R (R (R Z1995 u70 70) u104 104) u110 110)⟩,⟨(R u87 Z2823 87),(R (R Z6981 u64 64) u70 70),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u87 Z329 87),Z4324,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1233 87),Z5210,(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u107 Z2230 107),(R (R Z6068 u70 70) u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3105,Z7246,Z3105,Z3105⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4672,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u29 Z1467 29),Z5358,(R u29 Z1467 29),(R u29 Z1467 29)⟩,⟨(R u113 Z2506 113),(R (R Z6721 u28 28) u70 70),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3432,(R Z7410 u64 64),Z3432,Z3432⟩⟩,⟨⟨Z960,Z4841,Z960,Z960⟩,⟨Z1755,(R Z5500 u124 124),Z1755,Z1755⟩,⟨Z2654,(R Z6851 u94 94),Z2654,Z2654⟩,⟨Z3756,Z7573,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z141,(R Z4084 u76 76),(R Z7745 u28 28),Z141⟩,⟨(R (R Z1145 u70 70) u94 94),(R Z5001 u76 76),(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨(R u40 Z2057 40),Z5817,(R u40 Z2057 40),(R u40 Z2057 40)⟩,⟨Z2853,(R (R Z7006 u70 70) u94 94),Z2853,Z2853⟩⟩,⟨⟨Z353,Z4488,Z353,Z353⟩,⟨Z1254,(R Z5255 u124 124),Z1254,Z1254⟩,⟨(R u43 Z2248 43),Z6344,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3211,(R (R Z7297 u16 16) u28 28),Z3211,Z3211⟩⟩,⟨⟨(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110),(R Z4728 u124 124),(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110),(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110)⟩,⟨Z1578,Z5392,Z1578,Z1578⟩,⟨Z2522,(R (R Z6769 u16 16) u28 28),Z2522,Z2522⟩,⟨Z3498,(R Z7434 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z995,Z4870,Z995,Z995⟩,⟨(R u43 Z1792 43),Z5681,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2694 49),(R (R Z6891 u28 28) u70 70),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3810,(R Z7601 u94 94),Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R Z7652 u94 94),(R u65 Z21 65)⟩,⟨Z1030,Z4894,Z1030,Z1030⟩,⟨Z1878,Z5755,Z1878,Z1878⟩,⟨(R u126 Z2768 126),(R (R Z6937 u70 70) u94 94),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R Z189 u76 76),Z4196,(R Z7787 u94 94),(R Z189 u76 76)⟩,⟨(R u87 Z1193 87),(R (R Z5033 u76 76) u124 124),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5847 u124 124),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2921 113),(R Z7117 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z405 u70 70) u104 104),Z4570,(R (R Z405 u70 70) u104 104),(R (R Z405 u70 70) u104 104)⟩,⟨Z1371,(R Z5289 u124 124),Z1371,Z1371⟩,⟨(R u109 Z2324 109),(R Z6456 u28 28),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3299,(R Z7345 u16 16),Z3299,Z3299⟩⟩,⟨⟨Z813,Z4777,Z813,Z813⟩,⟨(R (R Z1647 u28 28) u64 64),Z5465,(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u113 Z2558 113),Z6803,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3578,(R Z7467 u64 64),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4004,(R Z7684 u64 64),(R u1 Z39 1)⟩,⟨Z1095,(R (R Z4934 u76 76) u124 124),Z1095,Z1095⟩,⟨(R u109 Z1931 109),Z5774,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2795,(R Z6967 u70 70),Z2795,Z2795⟩⟩,⟨⟨(R Z269 u14 14),Z4240,(R Z7845 u64 64),(R Z269 u14 14)⟩,⟨Z1219,(R (R Z5055 u76 76) u124 124),Z1219,Z1219⟩,⟨(R Z2206 u110 110),Z5978,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u43 Z3018 43),(R Z7193 u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u43 Z519 43),Z4626,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1408,Z5315,Z1408,Z1408⟩,⟨Z2435,(R Z6590 u94 94),Z2435,Z2435⟩,⟨Z3357,(R (R Z7376 u16 16) u64 64),Z3357,Z3357⟩⟩,⟨⟨Z906,Z4801,Z906,Z906⟩,⟨(R Z1674 u94 94),Z5484,(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨Z2626,Z6837,Z2626,Z2626⟩,⟨Z3683,(R Z7524 u28 28),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4039 u124 124),(R Z7729 u64 64),(R u1 Z100 1)⟩,⟨Z1111,(R Z4961 u76 76),Z1111,Z1111⟩,⟨(R Z2043 u104 104),Z5797,(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨(R u87 Z2831 87),(R (R (R Z6992 u28 28) u70 70) u94 94),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z333,Z4350,Z333,Z333⟩,⟨(R u87 Z1237 87),Z5215,(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R u107 Z2235 107),(R Z6136 u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R Z7253 u28 28),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨Z618,(R Z4684 u124 124),Z618,Z618⟩,⟨(R u29 Z1483 29),Z5374,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2510 113),(R Z6727 u70 70),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3437,(R Z7414 u94 94),Z3437,Z3437⟩⟩,⟨⟨(R u87 Z969 87),(R Z4846 u124 124),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1770,(R Z5507 u124 124),Z1770,Z1770⟩,⟨Z2666,(R (R Z6855 u64 64) u94 94),Z2666,Z2666⟩,⟨Z3762,(R Z7578 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z159,(R Z4092 u76 76),(R Z7751 u28 28),Z159⟩,⟨(R u87 Z1176 87),(R Z5015 u76 76),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u40 Z2061 40),Z5822,(R u40 Z2061 40),(R u40 Z2061 40)⟩,⟨Z2867,(R Z7012 u70 70),Z2867,Z2867⟩⟩,⟨⟨Z359,Z4498,Z359,Z359⟩,⟨(R (R Z1302 u90 90) u93 93),Z5270,(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨(R u43 Z2252 43),(R Z6366 u94 94),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R Z3235 u64 64),(R Z7305 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4739 u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1585 29),Z5399,(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u49 Z2526 49),(R (R Z6778 u16 16) u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3506,(R Z7443 u64 64),Z3506,Z3506⟩⟩,⟨⟨Z1002,Z4875,Z1002,Z1002⟩,⟨(R u107 Z1819 107),Z5687,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2713 113),(R (R Z6900 u64 64) u70 70),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3818,Z7608,Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3886,(R Z7658 u94 94),(R u65 Z25 65)⟩,⟨Z1034,Z4900,Z1034,Z1034⟩,⟨(R Z1886 u104 104),Z5760,(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨Z2772,(R Z6942 u70 70),Z2772,Z2772⟩⟩,⟨⟨(R Z193 u76 76),Z4216,(R Z7792 u94 94),(R Z193 u76 76)⟩,⟨(R u87 Z1197 87),(R Z5038 u76 76),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2175,(R Z5854 u124 124),Z2175,Z2175⟩,⟨(R u113 Z2937 113),(R Z7141 u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4575,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1387,(R Z5295 u124 124),Z1387,Z1387⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z6500 u94 94),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨(R u126 Z3306 126),(R (R Z7354 u16 16) u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z823,(R Z4781 u124 124),Z823,Z823⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),Z5469,(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2578 49),(R Z6809 u94 94),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3613,Z7480,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4015,(R Z7693 u28 28),(R u1 Z43 1)⟩,⟨Z1099,(R Z4942 u76 76),Z1099,Z1099⟩,⟨(R u40 Z1956 40),(R Z5780 u124 124),(R u40 Z1956 40),(R u40 Z1956 40)⟩,⟨Z2815,(R Z6971 u70 70),Z2815,Z2815⟩⟩,⟨⟨(R Z273 u14 14),Z4252,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R Z1224 u23 23),Z5199,(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨(R u43 Z2222 43),(R Z5996 u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u107 Z3044 107),Z7215,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u107 Z551 107),Z4636,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1412,Z5321,Z1412,Z1412⟩,⟨(R (R Z2483 u104 104) u110 110),(R (R Z6599 u64 64) u94 94),(R (R Z2483 u104 104) u110 110),(R (R Z2483 u104 104) u110 110)⟩,⟨Z3375,(R (R Z7394 u16 16) u64 64),Z3375,Z3375⟩⟩,⟨⟨(R Z931 u90 90),Z4806,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5489,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2639,(R Z6841 u28 28),Z2639,Z2639⟩,⟨Z3708,(R Z7535 u94 94),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4048,(R (R Z7736 u28 28) u94 94),(R u65 Z117 65)⟩,⟨Z1115,(R Z4992 u76 76),Z1115,Z1115⟩,⟨Z2048,Z5803,Z2048,Z2048⟩,⟨Z2840,(R (R Z6997 u28 28) u70 70),Z2840,Z2840⟩⟩,⟨⟨(R u87 Z340 87),(R Z4360 u124 124),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1241,(R Z5219 u124 124),Z1241,Z1241⟩,⟨(R u107 Z2239 107),Z6298,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u126 Z3186 126),(R Z7261 u94 94),(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4700 u124 124),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u29 (R u26 Z1520 26) 29),Z5381,(R u29 (R u26 Z1520 26) 29),(R u29 (R u26 Z1520 26) 29)⟩,⟨(R u113 Z2514 113),(R Z6738 u28 28),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3463,Z7420,Z3463,Z3463⟩⟩,⟨⟨(R u87 Z980 87),Z4861,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1775,Z5666,Z1775,Z1775⟩,⟨(R Z2675 u124 124),Z6874,(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3773,(R Z7587 u64 64),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z163,(R Z4102 u76 76),(R Z7764 u28 28),Z163⟩,⟨(R u87 Z1180 87),(R Z5020 u76 76),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u40 Z2065 40),Z5827,(R u40 Z2065 40),(R u40 Z2065 40)⟩,⟨Z2873,(R (R Z7021 u64 64) u70 70),Z2873,Z2873⟩⟩,⟨⟨(R u40 Z366 40),Z4510,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u26 Z1313 26),Z5276,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R (R Z2294 u76 76) u124 124),Z6404,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3239,(R (R Z7319 u16 16) u64 64),Z3239,Z3239⟩⟩,⟨⟨Z752,(R Z4744 u76 76),Z752,Z752⟩,⟨Z1604,Z5408,Z1604,Z1604⟩,⟨(R u49 Z2530 49),(R Z6783 u28 28),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3524,(R Z7449 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z1017,Z4879,Z1017,Z1017⟩,⟨Z1833,Z5693,Z1833,Z1833⟩,⟨(R u113 Z2720 113),(R (R Z6908 u70 70) u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3854,Z7623,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3976 u76 76),(R Z7666 u64 64),(R u65 Z29 65)⟩,⟨Z1038,(R Z4925 u76 76),Z1038,Z1038⟩,⟨Z1890,Z5764,Z1890,Z1890⟩,⟨Z2776,(R (R Z6950 u70 70) u94 94),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z231 65),Z4224,(R Z7802 u64 64),(R u65 Z231 65)⟩,⟨Z1201,(R Z5043 u76 76),Z1201,Z1201⟩,⟨Z2179,(R Z5861 u124 124),Z2179,Z2179⟩,⟨Z2960,(R Z7173 u16 16),Z2960,Z2960⟩⟩,⟨⟨Z463,Z4586,Z463,Z463⟩,⟨Z1391,(R Z5300 u124 124),Z1391,Z1391⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6540 u28 28),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3319,(R (R Z7360 u16 16) u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4789,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1660,Z5474,Z1660,Z1660⟩,⟨(R u113 Z2602 113),(R Z6819 u28 28),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3619,(R Z7492 u94 94),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4023,(R Z7700 u94 94),(R u65 Z64 65)⟩,⟨Z1103,(R Z4947 u76 76),Z1103,Z1103⟩,⟨(R (R Z1990 u104 104) u110 110),(R Z5787 u124 124),(R (R Z1990 u104 104) u110 110),(R (R Z1990 u104 104) u110 110)⟩,⟨Z2819,(R Z6975 u70 70),Z2819,Z2819⟩⟩,⟨⟨(R Z321 u23 23),Z4276,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u87 Z1229 87),Z5203,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u107 Z2226 107),(R Z6052 u70 70),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z7229 u94 94),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u107 Z558 107),Z4656,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R (R Z1462 u76 76) u90 90) u124 124),Z5326,(R (R (R Z1462 u76 76) u90 90) u124 124),(R (R (R Z1462 u76 76) u90 90) u124 124)⟩,⟨(R u49 Z2491 49),(R Z6713 u70 70),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3384,Z7400,Z3384,Z3384⟩⟩,⟨⟨Z936,(R Z4810 u124 124),Z936,Z936⟩,⟨Z1731,Z5495,Z1731,Z1731⟩,⟨Z2647,(R Z6846 u28 28),Z2647,Z2647⟩,⟨Z3719,Z7567,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4064 u76 76),(R (R (R Z7740 u28 28) u64 64) u94 94),(R u65 Z127 65)⟩,⟨Z1134,(R Z4996 u76 76),Z1134,Z1134⟩,⟨(R u40 Z2053 40),Z5810,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u40 Z2846 40),(R (R Z7001 u70 70) u94 94),(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨Z344,Z4476,Z344,Z344⟩,⟨Z1245,Z5250,Z1245,Z1245⟩,⟨(R u43 Z2243 43),(R Z6312 u28 28),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u126 (R (R Z3207 u94 94) u110 110) 126),(R Z7292 u64 64),(R u126 (R (R Z3207 u94 94) u110 110) 126),(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u78 Z698 78),(R Z4712 u124 124),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1572,Z5386,Z1572,Z1572⟩,⟨(R u113 Z2518 113),(R Z6754 u28 28),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3489,Z7426,Z3489,Z3489⟩⟩,⟨⟨Z989,(R Z4865 u124 124),Z989,Z989⟩,⟨Z1781,Z5674,Z1781,Z1781⟩,⟨(R Z2679 u124 124),(R (R Z6885 u16 16) u70 70),(R Z2679 u124 124),(R Z2679 u124 124)⟩,⟨Z3795,(R (R Z7596 u28 28) u64 64),Z3795,Z3795⟩⟩⟩,⟨⟨⟨Z173,(R Z4108 u76 76),(R Z7771 u94 94),Z173⟩,⟨(R u87 Z1184 87),(R Z5024 u76 76),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u40 Z2069 40),(R Z5832 u124 124),(R u40 Z2069 40),(R u40 Z2069 40)⟩,⟨Z2881,(R Z7056 u16 16),Z2881,Z2881⟩⟩,⟨⟨Z385,Z4555,Z385,Z385⟩,⟨(R u26 Z1317 26),Z5280,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u45 Z2308 45),(R Z6416 u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3260,(R (R Z7331 u16 16) u64 64),Z3260,Z3260⟩⟩,⟨⟨Z773,(R (R Z4748 u76 76) u124 124),Z773,Z773⟩,⟨Z1608,Z5444,Z1608,Z1608⟩,⟨(R u113 Z2550 113),Z6790,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3547,(R Z7454 u94 94),Z3547,Z3547⟩⟩,⟨⟨Z1021,Z4884,Z1021,Z1021⟩,⟨(R u40 Z1850 40),Z5698,(R u40 Z1850 40),(R u40 Z1850 40)⟩,⟨Z2737,(R (R (R Z6923 u16 16) u70 70) u94 94),Z2737,Z2737⟩,⟨Z3861,(R Z7642 u64 64),Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3868,(R Z7648 u28 28),(R u1 Z18 1)⟩,⟨Z1027,Z4890,Z1027,Z1027⟩,⟨Z1867,(R Z5706 u124 124),Z1867,Z1867⟩,⟨(R Z2760 u62 62),(R Z6934 u70 70),(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨Z183,Z4190,(R Z7778 u94 94),Z183⟩,⟨(R u87 Z1189 87),(R Z5030 u76 76),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5843,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2890 u104 104),Z7078,(R Z2890 u104 104),(R Z2890 u104 104)⟩⟩,⟨⟨(R (R Z402 u70 70) u104 104),Z4564,(R (R Z402 u70 70) u104 104),(R (R Z402 u70 70) u104 104)⟩,⟨(R (R u26 Z1330 26) u28 28),Z5286,(R (R u26 Z1330 26) u28 28),(R (R u26 Z1330 26) u28 28)⟩,⟨(R u109 Z2321 109),Z6438,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u126 Z3293 126),(R (R Z7342 u16 16) u64 64),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u78 Z806 78),Z4774,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R Z1621 u93 93),(R Z5451 u124 124),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u113 Z2555 113),(R Z6796 u28 28),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3572,(R (R Z7460 u64 64) u94 94),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z35,Z3992,(R Z7681 u64 64),Z35⟩,⟨(R u87 Z1071 87),(R Z4931 u76 76),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u109 Z1924 109),Z5770,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2783,(R Z6963 u70 70),Z2783,Z2783⟩⟩,⟨⟨(R Z244 u70 70),Z4234,(R Z7817 u64 64),(R Z244 u70 70)⟩,⟨Z1216,(R Z5050 u76 76),Z1216,Z1216⟩,⟨(R Z2202 u110 110),Z5903,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z2999,(R (R Z7187 u16 16) u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z503 78),Z4608,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1398,(R Z5307 u124 124),Z1398,Z1398⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6574 u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3351,(R (R Z7368 u16 16) u94 94),Z3351,Z3351⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4795,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1671,Z5480,Z1671,Z1671⟩,⟨(R u113 Z2614 113),(R Z6829 u28 28),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3639,Z7517,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z88,Z4035,Z7708,Z88⟩,⟨Z1108,(R Z4956 u76 76),Z1108,Z1108⟩,⟨(R u40 Z2006 40),(R Z5793 u124 124),(R u40 Z2006 40),(R u40 Z2006 40)⟩,⟨Z2827,(R (R Z6982 u28 28) u70 70),Z2827,Z2827⟩⟩,⟨⟨Z330,Z4330,Z330,Z330⟩,⟨(R u87 Z1234 87),Z5212,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u107 Z2232 107),(R (R Z6100 u64 64) u70 70),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7247 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z589 u28 28),Z4676,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u29 Z1468 29),(R Z5360 u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2507 113),(R (R Z6722 u70 70) u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3433,Z7411,Z3433,Z3433⟩⟩,⟨⟨(R Z962 u23 23),Z4843,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1756,Z5502,Z1756,Z1756⟩,⟨Z2660,(R Z6852 u94 94),Z2660,Z2660⟩,⟨Z3758,Z7574,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z146,(R Z4086 u76 76),(R Z7746 u28 28),Z146⟩,⟨(R (R Z1146 u70 70) u94 94),(R Z5012 u76 76),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨(R u40 Z2058 40),Z5818,(R u40 Z2058 40),(R u40 Z2058 40)⟩,⟨(R u40 Z2856 40),(R (R Z7007 u70 70) u94 94),(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨Z354,Z4490,Z354,Z354⟩,⟨(R u29 (R u26 Z1255 26) 29),Z5257,(R u29 (R u26 Z1255 26) 29),(R u29 (R u26 Z1255 26) 29)⟩,⟨(R u43 Z2249 43),(R Z6348 u64 64),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3229,(R (R Z7298 u16 16) u94 94),Z3229,Z3229⟩⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110),(R Z4734 u76 76),(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110),(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110)⟩,⟨Z1579,(R Z5394 u124 124),Z1579,Z1579⟩,⟨(R u49 Z2523 49),(R (R Z6770 u16 16) u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3500,(R Z7435 u94 94),Z3500,Z3500⟩⟩,⟨⟨Z996,Z4871,Z996,Z996⟩,⟨(R u43 Z1793 43),Z5682,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2705,(R (R Z6892 u70 70) u94 94),Z2705,Z2705⟩,⟨Z3813,(R Z7602 u94 94),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3882,(R Z7653 u94 94),(R u65 Z22 65)⟩,⟨Z1031,(R Z4895 u124 124),Z1031,Z1031⟩,⟨Z1879,Z5756,Z1879,Z1879⟩,⟨(R u126 Z2769 126),(R Z6938 u70 70),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z190,Z4206,(R Z7788 u94 94),Z190⟩,⟨(R u87 Z1194 87),(R Z5035 u76 76),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5849,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2928 113),(R (R Z7128 u28 28) u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4572,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1383 u28 28),Z5291,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2325 109),(R Z6458 u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3300,(R Z7351 u16 16),Z3300,Z3300⟩⟩,⟨⟨(R u78 Z817 78),Z4778,(R u78 Z817 78),(R u78 Z817 78)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),Z5466,(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨Z2575,(R Z6805 u64 64),Z2575,Z2575⟩,⟨Z3579,Z7469,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4010,(R Z7686 u64 64),(R u1 Z40 1)⟩,⟨Z1096,(R Z4936 u76 76),Z1096,Z1096⟩,⟨Z1939,Z5775,Z1939,Z1939⟩,⟨(R Z2810 u23 23),(R Z6968 u70 70),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z270,(R Z4242 u124 124),(R Z7847 u64 64),Z270⟩,⟨Z1220,Z5193,Z1220,Z1220⟩,⟨(R u43 Z2213 43),Z5984,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3037 107),Z7194,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u43 Z521 43),Z4628,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1409,Z5317,Z1409,Z1409⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6592 u94 94),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3359,(R (R Z7382 u16 16) u64 64),Z3359,Z3359⟩⟩,⟨⟨Z921,Z4803,Z921,Z921⟩,⟨(R Z1675 u94 94),(R Z5485 u124 124),(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨Z2628,(R Z6838 u64 64),Z2628,Z2628⟩,⟨Z3690,(R Z7526 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4040 u124 124),(R Z7732 u64 64),(R u1 Z104 1)⟩,⟨Z1112,(R Z4962 u76 76),Z1112,Z1112⟩,⟨(R Z2044 u104 104),Z5798,(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨(R u87 Z2832 87),(R (R Z6993 u28 28) u70 70),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u87 Z334 87),Z4352,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1238,Z5216,Z1238,Z1238⟩,⟨(R u107 Z2236 107),Z6182,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u109 Z3143 109),(R Z7255 u28 28),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u45 Z631 45),Z4694,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u29 Z1489 29),Z5375,(R u29 Z1489 29),(R u29 Z1489 29)⟩,⟨(R u113 Z2511 113),(R (R Z6730 u64 64) u70 70),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3439,Z7415,Z3439,Z3439⟩⟩,⟨⟨Z970,Z4848,Z970,Z970⟩,⟨Z1771,Z5663,Z1771,Z1771⟩,⟨Z2667,(R Z6862 u64 64),Z2667,Z2667⟩,⟨Z3763,(R Z7579 u94 94),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z160,(R Z4096 u76 76),(R (R Z7753 u28 28) u64 64),Z160⟩,⟨(R u87 Z1177 87),(R Z5016 u76 76),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u40 Z2062 40),Z5823,(R u40 Z2062 40),(R u40 Z2062 40)⟩,⟨Z2868,(R Z7013 u70 70),Z2868,Z2868⟩⟩,⟨⟨(R u40 Z360 40),Z4500,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R Z1304 u90 90),Z5271,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u107 Z2269 107),(R Z6368 u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3236 u64 64),(R (R Z7306 u16 16) u64 64),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4741 u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1588 29),(R Z5400 u124 124),(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u49 Z2527 49),Z6779,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3517,(R (R Z7444 u28 28) u94 94),Z3517,Z3517⟩⟩,⟨⟨Z1005,Z4876,Z1005,Z1005⟩,⟨(R u107 Z1827 107),Z5688,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2714 113),(R Z6904 u70 70),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3825,(R Z7611 u64 64),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3895,(R (R Z7659 u64 64) u94 94),(R u65 Z26 65)⟩,⟨Z1035,(R Z4902 u124 124),Z1035,Z1035⟩,⟨Z1887,Z5761,Z1887,Z1887⟩,⟨Z2773,(R Z6943 u70 70),Z2773,Z2773⟩⟩,⟨⟨(R u1 Z195 1),Z4218,(R (R Z7793 u64 64) u94 94),(R u1 Z195 1)⟩,⟨(R u87 Z1198 87),(R (R Z5039 u76 76) u124 124),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2176,Z5856,Z2176,Z2176⟩,⟨Z2942,(R (R Z7144 u64 64) u94 94),Z2942,Z2942⟩⟩,⟨⟨(R u65 Z446 65),Z4576,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1388,Z5297,Z1388,Z1388⟩,⟨(R u45 Z2330 45),Z6528,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3310,(R (R Z7357 u16 16) u28 28),Z3310,Z3310⟩⟩,⟨⟨(R Z828 u76 76),Z4783,(R Z828 u76 76),(R Z828 u76 76)⟩,⟨Z1656,(R Z5470 u124 124),Z1656,Z1656⟩,⟨(R u49 Z2579 49),Z6811,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3614,Z7483,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4018,(R Z7695 u28 28),(R u1 Z44 1)⟩,⟨Z1100,(R Z4943 u76 76),Z1100,Z1100⟩,⟨(R u40 Z1959 40),Z5782,(R u40 Z1959 40),(R u40 Z1959 40)⟩,⟨Z2816,(R (R Z6972 u28 28) u70 70),Z2816,Z2816⟩⟩,⟨⟨Z300,Z4254,Z300,Z300⟩,⟨(R Z1225 u23 23),Z5200,(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨(R u43 Z2223 43),(R Z6042 u70 70),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3045 107),(R Z7217 u28 28),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4640 u124 124),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1444,Z5322,Z1444,Z1444⟩,⟨(R Z2484 u110 110),(R (R Z6600 u64 64) u94 94),(R Z2484 u110 110),(R Z2484 u110 110)⟩,⟨Z3378,(R (R Z7396 u16 16) u64 64),Z3378,Z3378⟩⟩,⟨⟨Z932,Z4807,Z932,Z932⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5490,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2642,(R Z6843 u28 28),Z2642,Z2642⟩,⟨Z3713,(R (R Z7538 u64 64) u94 94),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4054 u76 76),(R (R Z7737 u28 28) u94 94),(R u65 Z118 65)⟩,⟨Z1122,(R Z4993 u76 76),Z1122,Z1122⟩,⟨(R u40 Z2050 40),Z5806,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2841,(R (R Z6998 u28 28) u70 70),Z2841,Z2841⟩⟩,⟨⟨Z341,Z4366,Z341,Z341⟩,⟨Z1242,Z5221,Z1242,Z1242⟩,⟨(R u107 Z2240 107),Z6302,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u126 Z3189 126),(R Z7263 u94 94),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4706,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u29 Z1521 29),Z5382,(R u29 Z1521 29),(R u29 Z1521 29)⟩,⟨(R u113 Z2515 113),(R Z6739 u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3465,(R Z7422 u64 64),Z3465,Z3465⟩⟩,⟨⟨(R u87 Z981 87),Z4862,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1778,Z5667,Z1778,Z1778⟩,⟨(R Z2676 u124 124),Z6875,(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3774,(R (R Z7588 u28 28) u94 94),Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z164,(R Z4103 u76 76),(R (R Z7765 u28 28) u64 64),Z164⟩,⟨(R u87 Z1181 87),(R Z5021 u76 76),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u40 Z2066 40),Z5828,(R u40 Z2066 40),(R u40 Z2066 40)⟩,⟨Z2875,(R Z7027 u70 70),Z2875,Z2875⟩⟩,⟨⟨(R u40 Z369 40),Z4512,(R u40 Z369 40),(R u40 Z369 40)⟩,⟨(R u26 Z1314 26),Z5277,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u45 Z2300 45),Z6406,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3244,(R Z7320 u16 16),Z3244,Z3244⟩⟩,⟨⟨Z755,(R Z4745 u76 76),Z755,Z755⟩,⟨Z1605,(R Z5409 u124 124),Z1605,Z1605⟩,⟨(R u49 Z2531 49),(R Z6784 u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3525,(R Z7451 u28 28),Z3525,Z3525⟩⟩,⟨⟨Z1018,(R Z4880 u124 124),Z1018,Z1018⟩,⟨Z1837,Z5694,Z1837,Z1837⟩,⟨(R u113 Z2726 113),(R (R Z6917 u16 16) u70 70),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3858,(R Z7629 u64 64),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3982,Z7669,(R u65 Z30 65)⟩,⟨Z1040,(R Z4927 u76 76),Z1040,Z1040⟩,⟨(R u45 Z1892 45),(R Z5765 u124 124),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u126 Z2777 126),(R Z6959 u70 70),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u65 Z232 65),Z4226,Z7810,(R u65 Z232 65)⟩,⟨Z1212,(R (R Z5044 u76 76) u124 124),Z1212,Z1212⟩,⟨Z2195,(R Z5863 u124 124),Z2195,Z2195⟩,⟨(R u26 Z2962 26),(R Z7177 u16 16),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R u26 Z473 26),Z4588,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1392,Z5302,Z1392,Z1392⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6549 u28 28),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3322,(R (R (R Z7361 u16 16) u28 28) u64 64),Z3322,Z3322⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4790,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1661,Z5475,Z1661,Z1661⟩,⟨(R u113 Z2603 113),(R Z6820 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3620,(R Z7502 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4026,(R Z7701 u94 94),(R u65 Z65 65)⟩,⟨Z1104,(R Z4948 u76 76),Z1104,Z1104⟩,⟨(R (R (R Z1991 u70 70) u104 104) u110 110),Z5789,(R (R (R Z1991 u70 70) u104 104) u110 110),(R (R (R Z1991 u70 70) u104 104) u110 110)⟩,⟨(R u87 Z2820 87),(R Z6977 u70 70),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R Z323 u23 23),Z4296,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1230 87),Z5204,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R u107 Z2227 107),(R Z6054 u70 70),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z3076 u28 28),(R Z7238 u28 28),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R Z559 u76 76),(R Z4662 u124 124),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R (R (R Z1463 u76 76) u90 90) u124 124),Z5353,(R (R (R Z1463 u76 76) u90 90) u124 124),(R (R (R Z1463 u76 76) u90 90) u124 124)⟩,⟨(R u49 Z2495 49),(R (R Z6715 u16 16) u70 70),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3385,(R Z7401 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R Z957 u23 23),Z4812,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1742,(R Z5496 u124 124),Z1742,Z1742⟩,⟨Z2648,(R (R Z6847 u28 28) u64 64),Z2648,Z2648⟩,⟨Z3722,(R Z7568 u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4074 u76 76),(R Z7741 u28 28),(R u65 Z128 65)⟩,⟨(R (R Z1142 u70 70) u94 94),(R Z4997 u76 76),(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨(R u40 Z2054 40),(R Z5811 u124 124),(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨Z2847,(R (R Z7002 u70 70) u94 94),Z2847,Z2847⟩⟩,⟨⟨(R u87 Z345 87),Z4480,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1246,Z5252,Z1246,Z1246⟩,⟨(R u43 Z2244 43),(R Z6314 u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u126 (R (R Z3208 u94 94) u110 110) 126),(R Z7294 u16 16),(R u126 (R (R Z3208 u94 94) u110 110) 126),(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u110 110),Z4718,(R (R u78 (R Z719 u70 70) 78) u110 110),(R (R u78 (R Z719 u70 70) 78) u110 110)⟩,⟨(R u29 Z1573 29),(R Z5387 u124 124),(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u113 Z2519 113),(R Z6764 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3491,Z7429,Z3491,Z3491⟩⟩,⟨⟨Z990,Z4867,Z990,Z990⟩,⟨Z1782,Z5675,Z1782,Z1782⟩,⟨(R Z2680 u124 124),(R Z6886 u70 70),(R Z2680 u124 124),(R Z2680 u124 124)⟩,⟨Z3799,(R Z7597 u94 94),Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z174,(R (R Z4110 u76 76) u124 124),(R Z7772 u94 94),Z174⟩,⟨(R u87 Z1185 87),(R Z5025 u76 76),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u40 Z2072 40),Z5834,(R u40 Z2072 40),(R u40 Z2072 40)⟩,⟨Z2884,(R (R Z7058 u16 16) u28 28),Z2884,Z2884⟩⟩,⟨⟨Z387,Z4556,Z387,Z387⟩,⟨(R u26 Z1324 26),Z5281,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u45 Z2311 45),Z6418,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3261,(R (R Z7333 u16 16) u28 28),Z3261,Z3261⟩⟩,⟨⟨Z774,(R Z4750 u76 76),Z774,Z774⟩,⟨(R u87 Z1615 87),Z5445,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2551 113),Z6791,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3550,(R Z7456 u94 94),Z3550,Z3550⟩⟩,⟨⟨Z1022,Z4885,Z1022,Z1022⟩,⟨Z1853,(R Z5699 u124 124),Z1853,Z1853⟩,⟨Z2750,(R (R Z6924 u16 16) u70 70),Z2750,Z2750⟩,⟨Z3862,(R (R Z7643 u28 28) u94 94),Z3862,Z3862⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36860 ok36860)
