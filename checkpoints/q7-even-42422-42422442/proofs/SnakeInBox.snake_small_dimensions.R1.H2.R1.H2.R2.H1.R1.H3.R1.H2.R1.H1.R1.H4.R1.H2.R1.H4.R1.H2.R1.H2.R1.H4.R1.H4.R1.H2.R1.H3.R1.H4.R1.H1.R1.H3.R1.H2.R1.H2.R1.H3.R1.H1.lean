import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s33150 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178801) (lf 57349) (lf 57349)) (node (lf 127005875364007) (lf 7527055302971760164908) (lf 127005875364007) (lf 127005875364007)) (node (lf 12819226783) (lf 1152996279988322312) (lf 12819226783) (lf 12819226783)) (node (lf 1925315) (lf 9445831934216913190948) (lf 1925315) (lf 1925315))) (node (node (lf 92919001325703) (lf 3482023) (lf 92919001325703) (lf 92919001325703)) (node (lf 130303739125925) (lf 1144019866925105216) (lf 130303739125925) (lf 130303739125925)) (node (lf 15503777927) (lf 1153022668266995724) (lf 15503777927) (lf 15503777927)) (node (lf 132507057873101) (lf 9002893911361545863218) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 7600842271574514024582) (lf 7084234350616960499728) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11216124835161132302352) (lf 1062965521542905892) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 131405666967695) (lf 936826794798612494) (lf 131405666967695) (lf 131405666967695)) (node (lf 140753663525072) (lf 8707800059272789360708) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 119307280490633) (lf 113259898847256) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362543129) (lf 6051171642093026263048) (lf 4362543129) (lf 4362543129)) (node (lf 2023641) (lf 7010510435711887654948) (lf 2023641) (lf 2023641)) (lf 141304358985975))) (node (node (node (lf 1335435) (lf 3195197) (lf 1335435) (lf 1335435)) (node (lf 7046766629) (lf 7527136368864564609070) (lf 7046766629) (lf 7046766629)) (node (lf 4362575929) (lf 855765297221763084) (lf 4362575929) (lf 4362575929)) (node (lf 6778560549) (lf 7231979452087373643814) (lf 6778560549) (lf 6778560549))) (node (node (lf 7379454317793767399556) (lf 3506559) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 4228243471) (lf 139651802185806) (lf 4228243471) (lf 4228243471)) (node (lf 972891882211819716) (lf 114356189265932) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 69826438324303) (lf 8781496956978144444472) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 5435957257) (lf 9371702673355143708688) (lf 5435957257) (lf 5435957257)) (node (lf 3422855189) (lf 1062965521945559082) (lf 3422855189) (lf 3422855189)) (node (lf 62127843434513) (lf 9002749779680795328532) (lf 62127843434513) (lf 62127843434513)) (node (lf 8523800631) (lf 9445831958406169002064) (lf 8523800631) (lf 8523800631))) (node (node (lf 14765490324) (lf 100066161770526) (lf 14765490324) (lf 14765490324)) (node (lf 16845889725) (lf 9002749773083725561864) (lf 16845889725) (lf 16845889725)) (node (lf 14564368585) (lf 9445498667844487168036) (lf 14564368585) (lf 14564368585)) (lf 141304358904001))) (node (node (node (lf 11074084997) (lf 3408207) (lf 11074084997) (lf 11074084997)) (node (lf 90068884478223274941366282) (lf 7527136373262611120182) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 140750441922744) (lf 1062939679260966924) (lf 140750441922744) (lf 140750441922744)) (node (lf 15503777959) (lf 7674692304856976687146) (lf 15503777959) (lf 15503777959))) (node (node (lf 9887797121270329483268) (lf 11544059948) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 105015105872015) (lf 122606552645644) (lf 105015105872015) (lf 105015105872015)) (node (lf 1679437) (lf 9002677718788222386190) (lf 1679437) (lf 1679437)) (node (lf 140203773485263) (lf 7231979464182001549372) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10268876947) (lf 112159850332176) (lf 10268876947) (lf 10268876947)) (node (lf 34638441930803) (lf 116011094048828) (lf 34638441930803) (lf 34638441930803)) (node (lf 1080978823360118928) (lf 801722104512135188) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 17248755897)) (node (node (lf 319523) (lf 139648580960286) (lf 319523) (lf 319523)) (node (lf 8389107757) (lf 6936777487219280986120) (lf 8389107757) (lf 8389107757)) (node (lf 1728715) (lf 8781478931584518651940) (lf 1728715) (lf 1728715)) (lf 3178765))) (node (node (node (lf 13355835527) (lf 3195235) (lf 13355835527) (lf 13355835527)) (node (lf 24741897609229) (lf 112163071557696) (lf 24741897609229) (lf 24741897609229)) (node (lf 125908377247941) (lf 93465468026892) (lf 125908377247941) (lf 125908377247941)) (node (lf 16846282987) (lf 8707691962986127622194) (lf 16846282987) (lf 16846282987))) (node (node (lf 113809185431687) (lf 13691805772) (lf 113809185431687) (lf 113809185431687)) (node (lf 4362461201) (lf 950352989795991572) (lf 4362461201) (lf 4362461201)) (node (lf 990906280989769924) (lf 8781451897892126474254) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 8657969263) (lf 1062952873401057340) (lf 8657969263) (lf 8657969263))) (node (node (lf 12282175639) (lf 7379481339386699038744) (lf 12282175639) (lf 12282175639)) (node (lf 135802102669479) (lf 1153055659991761012) (lf 135802102669479) (lf 135802102669479)) (node (lf 134705007206549) (lf 8707718968091217477652) (lf 134705007206549) (lf 134705007206549)) (lf 70926889492541)) (node (node (lf 8412490009117514285188) (lf 7822284270745919422504) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 69823216607263) (lf 8781496930589865377800) (lf 69823216607263) (lf 69823216607263)) (node (lf 1826975) (lf 7674728330355460833316) (lf 1826975) (lf 1826975)) (lf 3195173)))) (node (node (node (node (lf 548875) (lf 3309873) (lf 548875) (lf 548875)) (node (lf 8486285992611741450374) (lf 7527172396562072010796) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 140200551833775) (lf 9445831918823750402056) (lf 140200551833775) (lf 140200551833775)) (node (lf 1597603) (lf 6936777503711955402790) (lf 1597603) (lf 1597603))) (node (node (lf 92918464454789) (lf 3187075) (lf 92918464454789) (lf 92918464454789)) (node (lf 129753983303844) (lf 131954818023496) (lf 129753983303844) (lf 129753983303844)) (node (lf 57729796874309) (lf 103361072824332) (lf 57729796874309) (lf 57729796874309)) (node (lf 132507057627309) (lf 9445669812326908952626) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1140973581) (lf 6198817656675055681552) (lf 1140973581) (lf 1140973581)) (node (lf 11289920813158002606098) (lf 1153044111160246308) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 131405532684431) (lf 9445795893325266255886) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846332147) (lf 1153029265337155652) (lf 16846332147) (lf 16846332147))) (node (node (lf 972861642219094152) (lf 139648178307096) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115288719529) (lf 6272559592575707807752) (lf 106115288719529) (lf 106115288719529)) (node (lf 1728663) (lf 8707610890496253411364) (lf 1728663) (lf 1728663)) (lf 9445881521099734106334))) (node (node (node (lf 7158066364012550996100) (lf 3178821) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046766601) (lf 864786794288775214) (lf 7046766601) (lf 7046766601)) (node (lf 532537) (lf 1071938082556772364) (lf 532537) (lf 532537)) (node (lf 16443547845) (lf 1062940778773151782) (lf 16443547845) (lf 16443547845))) (node (node (lf 2885804043) (lf 13087473688) (lf 2885804043) (lf 2885804043)) (node (lf 61026049810471) (lf 16107143280) (lf 61026049810471) (lf 61026049810471)) (node (lf 972891882211819656) (lf 129749620686860) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 69826438094895) (lf 8781505964177399201848) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 9731948680) (lf 7084333429808762830864) (lf 9731948680) (lf 9731948680)) (node (lf 4094107669) (lf 1153044111562899498) (lf 4094107669) (lf 4094107669)) (node (lf 62127843385361) (lf 8707610881700160389140) (lf 62127843385361) (lf 62127843385361)) (node (lf 2023607) (lf 1153052355081388136) (lf 2023607) (lf 2023607))) (node (node (lf 86441664369572064459407374) (lf 7822284265248361283614) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12819259563) (lf 7674593206973476683784) (lf 12819259563) (lf 12819259563)) (node (lf 14564270233) (lf 7231925407792333471780) (lf 14564270233) (lf 14564270233)) (lf 3195139))) (node (node (node (lf 13221798021) (lf 3424597) (lf 13221798021) (lf 13221798021)) (node (lf 129204361732267) (lf 9371810780636921724982) (lf 129204361732267) (lf 129204361732267)) (node (lf 1630403) (lf 765703198936973324) (lf 1630403) (lf 1630403)) (node (lf 108807456308923179341512744) (lf 9445579735936314867754) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 43433863553039) (lf 878307492130979886) (lf 43433863553039) (lf 43433863553039)) (node (lf 855780147877691534) (lf 122607894986764) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 59928820162573) (lf 7231862345302922264590) (lf 59928820162573) (lf 59928820162573)) (node (lf 140203773452463) (lf 9445588753031174275132) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14295441557) (lf 9664692240) (lf 14295441557) (lf 14295441557)) (node (lf 93694038668630720082395158) (lf 1098994320172548156) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 942163) (lf 6936804515414115024916) (lf 942163) (lf 942163)) (lf 135256306548920)) (node (node (lf 1368227) (lf 6715398561528040243240) (lf 1368227) (lf 1368227)) (node (lf 1548461) (lf 6936804508817045258248) (lf 1548461) (lf 1548461)) (node (lf 1810525) (lf 7231970443788607258660) (lf 1810525) (lf 1810525)) (lf 3326221))) (node (node (node (lf 1122313) (lf 3178857) (lf 1122313) (lf 1122313)) (node (lf 59926403964941) (lf 113262583201856) (lf 59926403964941) (lf 59926403964941)) (node (lf 7822338331541218279556) (lf 828760191729549324) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15772246187) (lf 7231970451485188653106) (lf 15772246187) (lf 15772246187))) (node (node (lf 96217938911371) (lf 14228414548) (lf 96217938911371) (lf 96217938911371)) (node (lf 3020234769) (lf 1004393987374891044) (lf 3020234769) (lf 3020234769)) (node (lf 1062970472298815684) (lf 9002839848374808018958) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 7584194641) (lf 8781713131959281877052) (lf 7584194641) (lf 7584194641))) (node (node (lf 12282224791) (lf 100065759117336) (lf 12282224791) (lf 12282224791)) (node (lf 9076653869361651925142) (lf 747672307484426248) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002018649834406036) (lf 936830093333495828) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 114852675792889672658419772)) (node (node (lf 30239724216359) (lf 9371810772940340330536) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953575599) (lf 7674701293364533772296) (lf 12953575599) (lf 12953575599)) (node (lf 876647) (lf 9002893903664964468772) (lf 876647) (lf 876647)) (lf 3162407)))) (node (node (node (node (lf 1204357) (lf 3506485) (lf 1204357) (lf 1204357)) (node (lf 2751782949) (lf 8855355984270085161004) (lf 2751782949) (lf 2751782949)) (node (lf 1581121) (lf 936826793187459084) (lf 1581121) (lf 1581121)) (node (lf 7852597349) (lf 828753597881057318) (lf 7852597349) (lf 7852597349))) (node (node (lf 110511187435657) (lf 3416479) (lf 110511187435657) (lf 110511187435657)) (node (lf 1433647) (lf 9371873843126332932172) (lf 1433647) (lf 1433647)) (node (lf 99135754527527676485877828) (lf 1153024867290284044) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 8855504637150434525356) (lf 9003074055346641010738) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 139279) (lf 7084306408210998558736) (lf 139279) (lf 139279)) (node (lf 1089971177395601554) (lf 122606687420454) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8781650092566125265038) (lf 6567779561946705330196) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9224480056519836713138) (lf 1062963868517335120) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 972878684850651272) (lf 92369580261406) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12416639145) (lf 6125057697579801018376) (lf 12416639145) (lf 12416639145)) (node (lf 2023623) (lf 6567806592340562624548) (lf 2023623) (lf 2023623)) (lf 9408965512754617893054))) (node (node (node (lf 4630585349) (lf 3342661) (lf 4630585349) (lf 4630585349)) (node (lf 101716168319113) (lf 113261375242286) (lf 101716168319113) (lf 101716168319113)) (node (lf 106115691421881) (lf 765702099425329164) (lf 106115691421881) (lf 106115691421881)) (node (lf 1892455) (lf 7231925411090868355114) (lf 1892455) (lf 1892455))) (node (node (lf 111062084075659) (lf 10603749406) (lf 111062084075659) (lf 111062084075659)) (node (lf 61026049777679) (lf 1004392885984198664) (lf 61026049777679) (lf 61026049777679)) (node (lf 7181279307) (lf 1153051255569743884) (lf 7181279307) (lf 7181279307)) (node (lf 132507192090831) (lf 8781587028970692018232) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 13959831688) (lf 100065222246416) (lf 13959831688) (lf 13959831688)) (node (lf 7852204053) (lf 1153037515030003762) (lf 7852204053) (lf 7852204053)) (node (lf 114912858284177) (lf 8707628896098669903892) (lf 114912858284177) (lf 114912858284177)) (lf 17114783927)) (node (node (lf 122058542669966) (lf 109961766567966) (lf 122058542669966) (lf 122058542669966)) (node (lf 137451705696434) (lf 6789167505832317108232) (lf 137451705696434) (lf 137451705696434)) (node (lf 1007643) (lf 9002812838871671652388) (lf 1007643) (lf 1007643)) (lf 3318163))) (node (node (node (lf 2617319431) (lf 3359063) (lf 2617319431) (lf 2617319431)) (node (lf 15772016811) (lf 131953610063926) (lf 15772016811) (lf 15772016811)) (node (lf 46734412128261) (lf 1062940778772611084) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925227) (lf 8707800044979138199594) (lf 1925227) (lf 1925227))) (node (node (lf 81605370723237347941498886) (lf 12215148598) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1071961176664227982) (lf 122609505796108) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 100344827939109294114897932) (lf 6936723447322287325198) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8855513644349823500462) (lf 8781532987974186729532) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1237015) (lf 6715371531134182948888) (lf 1237015) (lf 1237015)) (node (lf 105015777091763) (lf 1153037515835310142) (lf 105015777091763) (lf 105015777091763)) (node (lf 1728659) (lf 7010609506107596963860) (lf 1728659) (lf 1728659)) (lf 8523849851)) (node (node (lf 3020234789) (lf 95668786282536) (lf 3020234789) (lf 3020234789)) (node (lf 35738356211743) (lf 828737105206640648) (lf 35738356211743) (lf 35738356211743)) (node (lf 14832804045) (lf 8781496945983028166692) (lf 14832804045) (lf 14832804045)) (lf 3408153))) (node (node (node (lf 40134926082057) (lf 3342697) (lf 40134926082057) (lf 40134926082057)) (node (lf 4094009357) (lf 116561118134336) (lf 4094009357) (lf 4094009357)) (node (lf 1630279) (lf 97863514603532) (lf 1630279) (lf 1630279)) (node (lf 68727060930637) (lf 9002857882564526833714) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 113810124955783) (lf 16107044931) (lf 113810124955783) (lf 113810124955783)) (node (lf 7583670289) (lf 950360687451242532) (lf 7583670289) (lf 7583670289)) (node (lf 100948774286038799349235726) (lf 8707709957593427836942) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 141303419363565) (lf 9445831947411052724284) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1677893641) (lf 8855301930079440338968) (lf 1677893641) (lf 1677893641)) (node (lf 1515577) (lf 846751500762972168) (lf 1515577) (lf 1515577)) (node (lf 974937) (lf 1071938082557460500) (lf 974937) (lf 974937)) (lf 114852675792886373586534460)) (node (node (lf 88858040197222780681601030) (lf 9371846801737359360040) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 106115691372703) (lf 9002893888271801679880) (lf 106115691372703) (lf 106115691372703)) (node (lf 1990885) (lf 8781587017975575740452) (lf 1990885) (lf 1990885)) (lf 3326247)))) (node (node (node (node (lf 1204359) (lf 3424567) (lf 1204359) (lf 1204359)) (node (lf 7046766631) (lf 11543740460) (lf 7046766631) (lf 7046766631)) (node (lf 532543) (lf 765693303332175884) (lf 532543) (lf 532543)) (node (lf 7315693637) (lf 8707709970787567370278) (lf 7315693637) (lf 7315693637))) (node (node (lf 7379382255801213173892) (lf 3383707) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7449468971) (lf 139651667968076) (lf 7449468971) (lf 7449468971)) (node (lf 114912455614601) (lf 1153025966801928204) (lf 114912455614601) (lf 114912455614601)) (node (lf 1957999) (lf 7231970454783723536440) (lf 1957999) (lf 1957999))) (node (node (lf 139277) (lf 7822176171160722800656) (lf 139277) (lf 139277)) (node (lf 7852204083) (lf 950363986388828202) (lf 7852204083) (lf 7852204083)) (node (lf 62127843434573) (lf 7231862348601457147924) (lf 62127843434573) (lf 62127843434573)) (node (lf 8389566549) (lf 8781713142954398154832) (lf 8389566549) (lf 8389566549))) (node (node (lf 1540244) (lf 6715398556030482104350) (lf 1540244) (lf 1540244)) (node (lf 12416524441) (lf 7231862342004387381256) (lf 12416524441) (lf 12416524441)) (node (lf 1777753) (lf 7231889378995314442276) (lf 1777753) (lf 1777753)) (lf 70927023743041))) (node (node (node (lf 2483200005) (lf 3375437) (lf 2483200005) (lf 2483200005)) (node (lf 101166412497032) (lf 11677958190) (lf 101166412497032) (lf 101166412497032)) (node (lf 106115624304824) (lf 855774093314916364) (lf 106115624304824) (lf 106115624304824)) (node (lf 16577847527) (lf 6936804527508742930474) (lf 16577847527) (lf 16577847527))) (node (node (lf 9887797105876965343236) (lf 13087604776) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 131403384971431) (lf 950373879711924232) (lf 131403384971431) (lf 131403384971431)) (node (lf 15772278987) (lf 6051198666989325418510) (lf 15772278987) (lf 15772278987)) (node (lf 132507192058031) (lf 8781713129760258621496) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12013723795) (lf 9371810759746200797200) (lf 12013723795) (lf 12013723795)) (node (lf 7852040213) (lf 1004407182856798264) (lf 7852040213) (lf 7852040213)) (node (lf 132505178579089) (lf 6936777493816350752788) (lf 132505178579089) (lf 132505178579089)) (lf 17249001657)) (node (node (lf 4362330129) (lf 113260301500446) (lf 4362330129) (lf 4362330129)) (node (lf 1548349) (lf 8707628889501600137224) (lf 1548349) (lf 1548349)) (node (lf 1810635) (lf 7231952429390097743908) (lf 1810635) (lf 1810635)) (lf 3211529))) (node (node (node (lf 11208302727) (lf 3490139) (lf 11208302727) (lf 11208302727)) (node (lf 4094009387) (lf 7822320312737077985344) (lf 4094009387) (lf 4094009387)) (node (lf 117111747322053) (lf 846770192460890124) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040960235) (lf 9445795908718429044778) (lf 16040960235) (lf 16040960235))) (node (node (lf 96216999387275) (lf 12885450816) (lf 96216999387275) (lf 96216999387275)) (node (lf 7583686701) (lf 1004407180038225934) (lf 7583686701) (lf 7583686701)) (node (lf 130306155323589) (lf 6936741461720796839950) (lf 130306155323589) (lf 130306155323589)) (node (lf 1974385) (lf 8707800054874742849596) (lf 1974385) (lf 1974385))) (node (node (lf 3691175943) (lf 756688308603781144) (lf 3691175943) (lf 3691175943)) (node (lf 105015777091751) (lf 1099008065611399276) (lf 105015777091751) (lf 105015777091751)) (node (lf 102762089264516544363790356) (lf 8707709960891962720276) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 2056435)) (node (node (lf 125905692598437) (lf 100066832859176) (lf 125905692598437) (lf 125905692598437)) (node (lf 69823350956063) (lf 7231970428395444469768) (lf 69823350956063) (lf 69823350956063)) (node (lf 1040479) (lf 7674701308757696561188) (lf 1040479) (lf 1040479)) (lf 3359007))) (node (node (node (lf 79791760605869320014209028) (lf 3309933) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 59927477723173) (lf 12885917760) (lf 59927477723173) (lf 59927477723173)) (node (lf 15503794375) (lf 846777889042399244) (lf 15503794375) (lf 15503794375)) (node (lf 68726792233005) (lf 9445588747533616136242) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7600770206283894702214) (lf 17046986878) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 7583834129) (lf 1004407181514620964) (lf 7583834129) (lf 7583834129)) (node (lf 131405666967755) (lf 855762001505796110) (lf 131405666967755) (lf 131405666967755)) (node (lf 140753663541484) (lf 9003074061943710777406) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 84122774184073) (lf 109961363914776) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737953558569) (lf 74773770108936) (lf 35737953558569) (lf 35737953558569)) (node (lf 103367511432038938879508502) (lf 9445831925420820168724) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 115457138711704186634616894)) (node (node (lf 100617059377319) (lf 116559507521576) (lf 100617059377319) (lf 100617059377319)) (node (lf 140200686117023) (lf 8781587002582412951560) (lf 140200686117023) (lf 140200686117023)) (node (lf 1990887) (lf 1153011673151111204) (lf 1990887) (lf 1990887)) (lf 3309867))))) (node (node (node (node (node (lf 90117) (lf 3211569) (lf 90117) (lf 90117)) (node (lf 127005875298439) (lf 95669054717996) (lf 127005875298439) (lf 127005875298439)) (node (lf 17114325167) (lf 9003074032256896827400) (lf 17114325167) (lf 17114325167)) (node (lf 1925283) (lf 6936741474914936373286) (lf 1925283) (lf 1925283))) (node (node (lf 110511187370119) (lf 3424627) (lf 110511187370119) (lf 110511187370119)) (node (lf 130304812884139) (lf 112163608428616) (lf 130304812884139) (lf 130304812884139)) (node (lf 8486430125394151096454) (lf 855787287454646284) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132507057873069) (lf 936846586007912498) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1187857) (lf 7822104113566684741648) (lf 1187857) (lf 1187857)) (node (lf 11216124835160998084624) (lf 1062972118612672548) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 131405532717255) (lf 9002947934765865107470) (lf 131405532717255) (lf 131405532717255)) (node (lf 1990771) (lf 9002947964452679057476) (lf 1990771) (lf 1990771))) (node (node (lf 119309428007061) (lf 116558433779736) (lf 119309428007061) (lf 119309428007061)) (node (lf 3825541145) (lf 6936615357632695353352) (lf 3825541145) (lf 3825541145)) (node (lf 1777815) (lf 7231871364596804927524) (lf 1777815) (lf 1777815)) (lf 141304358985967))) (node (node (node (lf 1597579) (lf 3162431) (lf 1597579) (lf 1597579)) (node (lf 57727112224777) (lf 7600923345159537033262) (lf 57727112224777) (lf 57727112224777)) (node (lf 532541) (lf 882786895388639244) (lf 532541) (lf 532541)) (node (lf 16443613413) (lf 8781505954281794551846) (lf 16443613413) (lf 16443613413))) (node (node (lf 1138699) (lf 3539327) (lf 1138699) (lf 1138699)) (node (lf 7449600047) (lf 131955623329876) (lf 7449600047) (lf 7449600047)) (node (lf 7969930299079227113608) (lf 1062963868517138444) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 61030076637231) (lf 9002857885863061717048) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 5435957257) (lf 7527046280379342618640) (lf 5435957257) (lf 5435957257)) (node (lf 7852154917) (lf 1071972721200316458) (lf 7852154917) (lf 7852154917)) (node (lf 62127843418185) (lf 9445471637450629873684) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023667) (lf 1071986461069115496) (lf 2023667) (lf 2023667))) (node (node (lf 14765490324) (lf 9371765731446508404766) (lf 14765490324) (lf 14765490324)) (node (lf 12685041835) (lf 9445471630853560107016) (lf 12685041835) (lf 12685041835)) (node (lf 1777877) (lf 6789203550022498926628) (lf 1777877) (lf 1777877)) (lf 17248952513))) (node (node (node (lf 13221568645) (lf 3457359) (lf 13221568645) (lf 13221568645)) (node (lf 10994736873683535806474) (lf 7822284278442500816950) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 140750441906360) (lf 1071946878649925644) (lf 140750441906360) (lf 140750441906360)) (node (lf 1108016365720617126) (lf 846770195413827626) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1171471) (lf 13087637548) (lf 1171471) (lf 1171471)) (node (lf 131404458746023) (lf 116009885581324) (lf 131404458746023) (lf 131404458746023)) (node (lf 59928551710789) (lf 6125057700878335901710) (lf 59928551710789) (lf 59928551710789)) (node (lf 140203773485231) (lf 7674701321951836094524) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 117108257235091) (lf 113259361976336) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339772796967) (lf 122608163815484) (lf 31339772796967) (lf 31339772796967)) (node (lf 1080978823360086160) (lf 8707664924895688933396) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 140753999134936)) (node (node (lf 352291) (lf 1080950780309930014) (lf 352291) (lf 352291)) (node (lf 1423205656265465900) (lf 7674647250169005228040) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 2056403) (lf 9002839860469435924516) (lf 2056403) (lf 2056403)) (lf 3195149))) (node (node (node (lf 11208417415) (lf 3228003) (lf 11208417415) (lf 11208417415)) (node (lf 59926403964965) (lf 8855355995265201438784) (lf 59926403964965) (lf 59926403964965)) (node (lf 117111747289221) (lf 1062942977795899404) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040943819) (lf 8781478939281100046386) (lf 16040943819) (lf 16040943819))) (node (node (lf 96217938927759) (lf 1080976073842098252) (lf 96217938927759) (lf 96217938927759)) (node (lf 7583834159) (lf 1004410478975811604) (lf 7583834159) (lf 7583834159)) (node (lf 1062963875027697860) (lf 9002812826777043746830) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7584211025) (lf 1071960072790016060) (lf 7584211025) (lf 7584211025))) (node (node (lf 10671546515) (lf 95667712540696) (lf 10671546515) (lf 10671546515)) (node (lf 105015642841255) (lf 639585914816921608) (lf 105015642841255) (lf 105015642841255)) (node (lf 134704470204565) (lf 9002866873271107174420) (lf 134704470204565) (lf 134704470204565)) (lf 70926889361469)) (node (node (lf 1026913085091496068) (lf 105564391079976) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 11732696719620923899950) (lf 9002857859474782650376) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 843877) (lf 882795693897973796) (lf 843877) (lf 843877)) (lf 3227941)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326257) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322021408760414342) (lf 7822320301741961707564) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 140200551833759) (lf 738668406630367244) (lf 140200551833759) (lf 140200551833759)) (node (lf 8929278100447367282850) (lf 8707664934791293583398) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 110510650499205) (lf 3219847) (lf 110510650499205) (lf 110510650499205)) (node (lf 129754989961386) (lf 13422788680) (lf 129754989961386) (lf 129754989961386)) (node (lf 44535120437257) (lf 1062952873400696844) (lf 44535120437257) (lf 44535120437257)) (node (lf 130307497500845) (lf 1062947375842918450) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 44531361898509) (lf 86871082516496) (lf 44531361898509) (lf 44531361898509)) (node (lf 12282388627) (lf 950352991003951142) (lf 12282388627) (lf 12282388627)) (node (lf 8781650092566125297862) (lf 9445804900524521013262) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16443662515) (lf 9003074065242245660740) (lf 16443662515) (lf 16443662515))) (node (node (lf 972878684850667668) (lf 6420223629252828135454) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 106115288719513) (lf 6936642379230459625480) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827015) (lf 8781397866791225835556) (lf 1827015) (lf 1827015)) (lf 9445881521099733975230))) (node (node (node (lf 1089541) (lf 3195205) (lf 1089541) (lf 1089541)) (node (lf 101716168335525) (lf 9371810776238875213870) (lf 101716168335525) (lf 101716168335525)) (node (lf 8657575993) (lf 1098959680723648524) (lf 8657575993) (lf 8657575993)) (node (lf 16443547813) (lf 8781713119864653971494) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476787339) (lf 878307491057238046) (lf 11476787339) (lf 11476787339)) (node (lf 61026049810447) (lf 139654083887216) (lf 61026049810447) (lf 61026049810447)) (node (lf 972891882211803272) (lf 134148204068876) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 110621361578709332567834670) (lf 9002866893062316474424) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 114358941237384) (lf 7379481334988652527632) (lf 114358941237384) (lf 114358941237384)) (node (lf 7852236857) (lf 950360688390766642) (lf 7852236857) (lf 7852236857)) (node (lf 132505178595533) (lf 9002758786880050085908) (lf 132505178595533) (lf 132505178595533)) (node (lf 17114783987) (lf 1153055653616320616) (lf 17114783987) (lf 17114783987))) (node (node (lf 105014031999119) (lf 105563719991326) (lf 105014031999119) (lf 105014031999119)) (node (lf 16845889707) (lf 747672311913824264) (lf 16845889707) (lf 16845889707)) (node (lf 1777817) (lf 7674647265562168016932) (lf 1777817) (lf 1777817)) (lf 3219847))) (node (node (node (lf 882795696851320965) (lf 3473749) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 11611234443) (lf 109963377180726) (lf 11611234443) (lf 11611234443)) (node (lf 1663171) (lf 846767993437601804) (lf 1663171) (lf 1663171)) (node (lf 13282128667113555558440) (lf 9445588743135569625130) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 43433863667727) (lf 11678277678) (lf 43433863667727) (lf 43433863667727)) (node (lf 1071961176664260774) (lf 116011093688332) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 59928551661581) (lf 7674584203072756809742) (lf 59928551661581) (lf 59928551661581)) (node (lf 140203773255855) (lf 7674728343549600366652) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 117108257235077) (lf 139647641436176) (lf 117108257235077) (lf 117108257235077)) (node (lf 93696104730989123407855654) (lf 1153037515701092412) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1745107) (lf 8707691946493453205524) (lf 1745107) (lf 1745107)) (lf 140753998905528)) (node (node (lf 1400995) (lf 7084333443002902364200) (lf 1400995) (lf 1400995)) (node (lf 12953559213) (lf 7010591485112017682440) (lf 12953559213) (lf 12953559213)) (node (lf 6241820749) (lf 7674692301558441803812) (lf 6241820749) (lf 6241820749)) (lf 3162383))) (node (node (node (lf 22541666230281) (lf 3211625) (lf 22541666230281) (lf 22541666230281)) (node (lf 4094009381) (lf 8855365002464456196160) (lf 4094009381) (lf 4094009381)) (node (lf 8412634141899923931268) (lf 855781789896425484) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9224444023324234301610) (lf 7674692309255023198258) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 113810124955787) (lf 14228676692) (lf 113810124955787) (lf 113810124955787)) (node (lf 7583670313) (lf 950352990869733412) (lf 7583670313) (lf 7583670313)) (node (lf 1695823) (lf 7231970431693979353102) (lf 1695823) (lf 1695823)) (node (lf 8657969257) (lf 9003074060844199149628) (lf 8657969257) (lf 8657969257))) (node (node (lf 12282159239) (lf 7379562404179991855128) (lf 12282159239) (lf 12282159239)) (node (lf 9076626847213796245654) (lf 765686706262343688) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9002984002601856041108) (lf 9002947938064399990804) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 114852675792889672658288700)) (node (node (lf 56628540153895) (lf 7822320299542938452008) (lf 56628540153895) (lf 56628540153895)) (node (lf 12953575583) (lf 8707718961494147710984) (lf 12953575583) (lf 12953575583)) (node (lf 106994141370981130044981282) (lf 9445615761434799013924) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211559)))) (node (node (node (node (lf 1335429) (lf 3522869) (lf 1335429) (lf 1335429)) (node (lf 57727112241189) (lf 113261241024556) (lf 57727112241189) (lf 57727112241189)) (node (lf 4362592317) (lf 1152999578522468364) (lf 4362592317) (lf 4362592317)) (node (lf 7047258181) (lf 7231970444888118886438) (lf 7047258181) (lf 7047258181))) (node (node (lf 110512261177481) (lf 3441021) (lf 110512261177481) (lf 110512261177481)) (node (lf 3154468903) (lf 116561923440716) (lf 3154468903) (lf 3154468903)) (node (lf 99135164195684672269221896) (lf 104460584468492) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1080994218401956012) (lf 9445795913116475555890) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 5435957263) (lf 7379454313390888255504) (lf 5435957263) (lf 5435957263)) (node (lf 4094107699) (lf 950357389318963242) (lf 4094107699) (lf 4094107699)) (node (lf 8781650092016033906830) (lf 6789140490831622602772) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2007157) (lf 1071971067906293840) (lf 2007157) (lf 2007157))) (node (node (lf 2080595987) (lf 756691607138664478) (lf 2080595987) (lf 2080595987)) (node (lf 12416639129) (lf 6567779555349635563528) (lf 12416639129) (lf 12416639129)) (node (lf 1630359) (lf 6789167521225479897124) (lf 1630359) (lf 1630359)) (lf 2105473))) (node (node (node (lf 1409392645) (lf 3375433) (lf 1409392645) (lf 1409392645)) (node (lf 101166412513444) (lf 116559910174766) (lf 101166412513444) (lf 101166412513444)) (node (lf 141300197744829) (lf 801730896981164044) (lf 141300197744829) (lf 141300197744829)) (node (lf 7449944167) (lf 801734199140040746) (lf 7449944167) (lf 7449944167))) (node (node (lf 42334217674763) (lf 13087522846) (lf 42334217674763) (lf 42334217674763)) (node (lf 91277957943849737030778894) (lf 950352988990685192) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 13893214411) (lf 1099009158747635724) (lf 13893214411) (lf 13893214411)) (node (lf 132507192090799) (lf 9445669815625443835960) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 3422724115) (lf 7379562399781945344016) (lf 3422724115) (lf 3422724115)) (node (lf 4093943829) (lf 1153044112099770418) (lf 4093943829) (lf 4093943829)) (node (lf 132505178595473) (lf 9002776801278559600660) (lf 132505178595473) (lf 132505178595473)) (lf 16577781943)) (node (node (lf 999903581552427150) (lf 112160789856286) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 137451705696426) (lf 6936741458422261956616) (lf 137451705696426) (lf 137451705696426)) (node (lf 104576584825608356753915930) (lf 9445534696641506197540) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3350935))) (node (node (node (lf 2617368583) (lf 3424599) (lf 2617368583) (lf 2617368583)) (node (lf 8633859947400709554314) (lf 12214829110) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 97926681079912863791333380) (lf 1153012772662198284) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449976939) (lf 1062942977796407338) (lf 7449976939) (lf 7449976939))) (node (node (lf 81605370723245044590043146) (lf 13087719478) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 3154485289) (lf 129756532932620) (lf 3154485289) (lf 3154485289)) (node (lf 130306155323595) (lf 8707610878401625505806) (lf 130306155323595) (lf 130306155323595)) (node (lf 9372026984762365821102) (lf 9002893916859104002108) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 2080579607) (lf 7084306412609045069848) (lf 2080579607) (lf 2080579607)) (node (lf 101717107957927) (lf 1153044112905076798) (lf 101717107957927) (lf 101717107957927)) (node (lf 1744981) (lf 7231970434992514236436) (lf 1744981) (lf 1744981)) (lf 17114816755)) (node (node (lf 6778331173) (lf 8855220874082240544808) (lf 6778331173) (lf 6778331173)) (node (lf 69823350956087) (lf 8707691939896383438856) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810645) (lf 9002857874867945439268) (lf 1810645) (lf 1810645)) (lf 3424537))) (node (node (node (lf 79790579942186610048679940) (lf 3178861) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7315365933) (lf 8855392024062220468288) (lf 7315365933) (lf 7315365933)) (node (lf 5302198343) (lf 1062947375842476044) (lf 5302198343) (lf 5302198343)) (node (lf 68727060930605) (lf 9445579740334361378866) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 113811198697607) (lf 16107724912) (lf 113811198697607) (lf 113811198697607)) (node (lf 4362412049) (lf 1004403882979688484) (lf 4362412049) (lf 4362412049)) (node (lf 100949364644900102929465358) (lf 8781496933888400261134) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507192107217) (lf 7674728344649111994430) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 31337759285257) (lf 864774699660869656) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362543159) (lf 855758700151930888) (lf 4362543159) (lf 4362543159)) (node (lf 729111) (lf 8781713109969049321492) (lf 729111) (lf 729111)) (lf 2089087)) (node (node (lf 88859811120685952419553314) (lf 7822338313941447966760) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 140200686117047) (lf 9445615746041636225032) (lf 140200686117047) (lf 140200686117047)) (node (lf 1876163) (lf 9002947946860493013028) (lf 1876163) (lf 1876163)) (lf 3162411)))) (node (node (node (node (lf 1335431) (lf 3506487) (lf 1335431) (lf 1335431)) (node (lf 57727112241161) (lf 139649520484396) (lf 57727112241161) (lf 57727112241161)) (node (lf 8657575999) (lf 801722100888010764) (lf 8657575999) (lf 8657575999)) (node (lf 7315693605) (lf 8781496947082539794470) (lf 7315693605) (lf 7315693605))) (node (node (lf 7379454313395251101828) (lf 3408255) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 4228243495) (lf 116562057658446) (lf 4228243495) (lf 4228243495)) (node (lf 114912455598217) (lf 1062957271447273484) (lf 114912455598217) (lf 114912455598217)) (node (lf 69826572574799) (lf 7674692312553558081592) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 5435957261) (lf 92368640737296) (lf 5435957261) (lf 5435957261)) (node (lf 4094058533) (lf 950367284923760682) (lf 4094058533) (lf 4094058533)) (node (lf 44535523155985) (lf 7674584206371291693076) (lf 44535523155985) (lf 44535523155985)) (node (lf 16443662549) (lf 9003074071839315427408) (lf 16443662549) (lf 16443662549))) (node (node (lf 1802388) (lf 7084333437505344225310) (lf 1802388) (lf 1802388)) (node (lf 864792845495894168) (lf 7674584199774221926408) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 5973385289) (lf 7674611236765148987428) (lf 5973385289) (lf 5973385289)) (lf 70926889525313))) (node (node (node (lf 4630683653) (lf 3391821) (lf 4630683653) (lf 4630683653)) (node (lf 1400875) (lf 139649654702126) (lf 1400875) (lf 1400875)) (node (lf 1153027620231151800) (lf 882795691481792524) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040911047) (lf 7010591503803715354666) (lf 16040911047) (lf 16040911047))) (node (node (lf 81000834017446539126980612) (lf 918828887084204067) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105015105904783) (lf 1004417075240370184) (lf 105015105904783) (lf 105015105904783)) (node (lf 13893197963) (lf 6567707501054132387854) (lf 13893197963) (lf 13893197963)) (node (lf 140203907735759) (lf 9003074058645175894072) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 945853788350218387) (lf 7822320286348798918672) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 11363716799950966112276) (lf 122607895380024) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 132505178546321) (lf 7010564470111323176980) (lf 132505178546321) (lf 132505178546321)) (lf 17248985305)) (node (node (lf 4362280977) (lf 116558836432926) (lf 4362280977) (lf 4362280977)) (node (lf 4362575917) (lf 8781415865796572561416) (lf 4362575917) (lf 4362575917)) (node (lf 2056413) (lf 7674674287159932289060) (lf 2056413) (lf 2056413)) (lf 3227913))) (node (node (node (lf 13355786375) (lf 3318163) (lf 13355786375) (lf 13355786375)) (node (lf 3020251149) (lf 109964048269376) (lf 3020251149) (lf 3020251149)) (node (lf 125907840344261) (lf 855777391849848844) (lf 125907840344261) (lf 125907840344261)) (node (lf 16846266603) (lf 9445804915917683802154) (lf 16846266603) (lf 16846266603))) (node (node (lf 113809185431691) (lf 13087801408) (lf 113809185431691) (lf 113809185431691)) (node (lf 4362461225) (lf 1004410478573158414) (lf 4362461225) (lf 4362461225)) (node (lf 130306960662733) (lf 6936777490517815869454) (lf 130306960662733) (lf 130306960662733)) (node (lf 62129856946281) (lf 8781587031169715273788) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10268893331) (lf 9371702677753190219800) (lf 10268893331) (lf 10268893331)) (node (lf 105015777091735) (lf 1099008066416705644) (lf 105015777091735) (lf 105015777091735)) (node (lf 102762974726248130400632852) (lf 8781496937186935144468) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2056427)) (node (node (lf 125905424130181) (lf 9371765736944066543656) (lf 125905424130181) (lf 125905424130181)) (node (lf 34638307647519) (lf 7674692286165279014920) (lf 34638307647519) (lf 34638307647519)) (node (lf 778271) (lf 8707718976887310499876) (lf 778271) (lf 778271)) (lf 3277089))) (node (node (node (lf 84122371432583) (lf 3342701) (lf 84122371432583) (lf 84122371432583)) (node (lf 59926403915789) (lf 139650862661696) (lf 59926403915789) (lf 59926403915789)) (node (lf 13490512007) (lf 855785088431357964) (lf 13490512007) (lf 13490512007)) (node (lf 110016382146554406048989228) (lf 7674728338052042227762) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7600842263877932630150) (lf 17047249022) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11215908652483279650832) (lf 950373881590972452) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 114912858300559) (lf 7674728318260832927758) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507124990160) (lf 9445795919713545322558) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 101715094462613) (lf 9371846792941266337816) (lf 101715094462613) (lf 101715094462613)) (node (lf 35737953558553) (lf 1062924286097981448) (lf 35737953558553) (lf 35737953558553)) (node (lf 1777875) (lf 6567788577942053109796) (lf 1777875) (lf 1777875)) (lf 115457138711704186097745982)) (node (node (lf 127005338443943) (lf 131952670539816) (lf 127005338443943) (lf 127005338443943)) (node (lf 12819292335) (lf 9002947931467330224136) (lf 12819292335) (lf 12819292335)) (node (lf 1892547) (lf 9003074047650059616292) (lf 1892547) (lf 1892547)) (lf 3326251))))) (node (node (node (node (node (lf 90119) (lf 3244337) (lf 90119) (lf 90119)) (node (lf 6715398561535624495238) (lf 100067101294636) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 17114325151) (lf 9445795890026731372552) (lf 17114325151) (lf 17114325151)) (node (lf 1990851) (lf 8707628905994274553894) (lf 1990851) (lf 1990851))) (node (node (lf 110512261111943) (lf 3252619) (lf 110512261111943) (lf 110512261111943)) (node (lf 130304812884133) (lf 113263120072776) (lf 130304812884133) (lf 130304812884133)) (node (lf 1646665) (lf 882808885621522444) (lf 1646665) (lf 1646665)) (node (lf 132507057823949) (lf 8707800049377184710706) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 9346855575561) (lf 83572547584016) (lf 9346855575561) (lf 9346855575561)) (node (lf 1466419) (lf 1098994318561935396) (lf 1466419) (lf 1466419)) (node (lf 113813078204559) (lf 8781713106670514438158) (lf 113813078204559) (lf 113813078204559)) (node (lf 7852679219) (lf 9445669822222513602628) (lf 7852679219) (lf 7852679219))) (node (node (lf 119309428007049) (lf 131951596797976) (lf 119309428007049) (lf 119309428007049)) (node (lf 35737953443865) (lf 7674485120582419595272) (lf 35737953443865) (lf 35737953443865)) (node (lf 1728711) (lf 7674593222366639472676) (lf 1728711) (lf 1728711)) (lf 141304358985919))) (node (node (node (lf 1335443) (lf 3350935) (lf 1335443) (lf 1335443)) (node (lf 3825541129) (lf 105564793733166) (lf 3825541129) (lf 3825541129)) (node (lf 8657575997) (lf 81370839941132) (lf 8657575997) (lf 8657575997)) (node (lf 15906676933) (lf 8707745999584586399782) (lf 15906676933) (lf 15906676933))) (node (node (lf 1006739467) (lf 13087408144) (lf 1006739467) (lf 1006739467)) (node (lf 7449468943) (lf 14228095060) (lf 7449468943) (lf 7449468943)) (node (lf 936859236700815496) (lf 1098992666072973324) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 69826438291535) (lf 9445579743632896262200) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 663569) (lf 94567664025616) (lf 663569) (lf 663569)) (node (lf 7852154901) (lf 1098994318964588586) (lf 7852154901) (lf 7852154901)) (node (lf 44535388905489) (lf 6567788569145960087572) (lf 44535388905489) (lf 44535388905489)) (node (lf 2089207) (lf 1099008059235991656) (lf 2089207) (lf 2089207))) (node (node (lf 1302559) (lf 7379562407478526738462) (lf 1302559) (lf 1302559)) (node (lf 16845873331) (lf 6789149491433807593480) (lf 16845873331) (lf 16845873331)) (node (lf 14564368537) (lf 6936777502612443775012) (lf 14564368537) (lf 14564368537)) (lf 141304291786944))) (node (node (node (lf 11074183301) (lf 3375445) (lf 11074183301) (lf 11074183301)) (node (lf 11745468587) (lf 105565330604086) (lf 11745468587) (lf 11745468587)) (node (lf 565315) (lf 1098968476816801804) (lf 565315) (lf 565315)) (node (lf 62129453998121) (lf 8707709972986590625834) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 25840603766799) (lf 1080971124496269356) (lf 25840603766799) (lf 25840603766799)) (node (lf 131403384938639) (lf 122606955347980) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928820162629) (lf 6936714440123032567822) (lf 59928820162629) (lf 59928820162629)) (node (lf 131407411798191) (lf 8707718990081450033212) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 14295408787) (lf 116557896908816) (lf 14295408787) (lf 14295408787)) (node (lf 34638441930791) (lf 1062965523153518652) (lf 34638441930791) (lf 34638441930791)) (node (lf 1080978823225868432) (lf 9002812830075578630164) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 140753999134904)) (node (node (lf 417827) (lf 7527046293573482151976) (lf 417827) (lf 417827)) (node (lf 12953559213) (lf 8707664918298619166728) (lf 12953559213) (lf 12953559213)) (node (lf 2056395) (lf 9445561718239270469668) (lf 2056395) (lf 2056395)) (lf 3244301))) (node (node (node (lf 13356032135) (lf 3309923) (lf 13356032135) (lf 13356032135)) (node (lf 33538124898317) (lf 918839885421969472) (lf 33538124898317) (lf 33538124898317)) (node (lf 125907840311429) (lf 1098971775351734284) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040943787) (lf 9002839868166017318962) (lf 16040943787) (lf 16040943787))) (node (node (lf 113810124972175) (lf 112163273277516) (lf 113810124972175) (lf 113810124972175)) (node (lf 7583686673) (lf 122605479460884) (lf 7583686673) (lf 7583686673)) (node (lf 1062970472298815690) (lf 6936804512115580141582) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 7584194665) (lf 1098981670956892220) (lf 7584194665) (lf 7584194665))) (node (node (lf 12282159251) (lf 783709906368053272) (lf 12282159251) (lf 12282159251)) (node (lf 7010591510958326464662) (lf 666607512983797768) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002018649834406084) (lf 9445588731040941719572) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 68727329366077)) (node (node (lf 1026915284114751620) (lf 8855301938875533361192) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 11732696719620923834398) (lf 9445579717244617195528) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 876645) (lf 8707745998485074772004) (lf 876645) (lf 876645)) (lf 3309861)))) (node (node (node (node (lf 1106053) (lf 3195187) (lf 1106053) (lf 1106053)) (node (lf 8486322024707295297670) (lf 109962706092076) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 140200551768223) (lf 846754799297871884) (lf 140200551768223) (lf 140200551768223)) (node (lf 1876069) (lf 9002812839971183280166) (lf 1876069) (lf 1876069))) (node (node (lf 110512261111941) (lf 3375485) (lf 110512261111941) (lf 110512261111941)) (node (lf 1062952877763674276) (lf 139651399532616) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 57729259970569) (lf 1071960072789655564) (lf 57729259970569) (lf 57729259970569)) (node (lf 1080994218402152652) (lf 1071954575231877170) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1140973577) (lf 9371657637358869921808) (lf 1140973577) (lf 1140973577)) (node (lf 16308953267) (lf 1004407181648838694) (lf 16308953267) (lf 16308953267)) (node (lf 8191291231262545068174) (lf 6125057704176870785044) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577880243) (lf 9445795923012080205892) (lf 16577880243) (lf 16577880243))) (node (node (lf 7969822186296669536392) (lf 6715371534432717832222) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953526455) (lf 7674512142180183867400) (lf 12953526455) (lf 12953526455)) (node (lf 2023647) (lf 9002758795676143108132) (lf 2023647) (lf 2023647)) (lf 9445881521099197104318))) (node (node (node (lf 872488965) (lf 3227973) (lf 872488965) (lf 872488965)) (node (lf 92919941079177) (lf 109962840309806) (lf 92919941079177) (lf 92919941079177)) (node (lf 8657575993) (lf 1153002877057400844) (lf 8657575993) (lf 8657575993)) (node (lf 15369543845) (lf 9003074048749571244070) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624270987) (lf 10603487262) (lf 13624270987) (lf 13624270987)) (node (lf 34637770711055) (lf 17046683772) (lf 34637770711055) (lf 34637770711055)) (node (lf 1663051) (lf 140746079141900) (lf 1663051) (lf 1663051)) (node (lf 110620845065368920025317422) (lf 9445588750832151019576) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 13959831694) (lf 95667175669776) (lf 13959831694) (lf 13959831694)) (node (lf 3825508373) (lf 1062972119552196658) (lf 3825508373) (lf 3825508373)) (node (lf 114912858316945) (lf 6789167512429386874900) (lf 114912858316945) (lf 114912858316945)) (node (lf 16577880247) (lf 9445804952201567518828) (lf 16577880247) (lf 16577880247))) (node (node (lf 122056462221454) (lf 8855301933377975222302) (lf 122056462221454) (lf 122056462221454)) (node (lf 16845791403) (lf 8707610875103090622472) (lf 16845791403) (lf 16845791403)) (node (lf 1007709) (lf 8707664933691781955620) (lf 1007709) (lf 1007709)) (lf 3252619))) (node (node (node (lf 1105927) (lf 3490133) (lf 1105927) (lf 1105927)) (node (lf 15772000427) (lf 112162400469046) (lf 15772000427) (lf 15772000427)) (node (lf 1613893) (lf 855775192826560524) (lf 1613893) (lf 1613893)) (node (lf 13282160193960348811304) (lf 8707746001783609655338) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 81604190059559036492267526) (lf 13087653934) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1071952929991475342) (lf 122608163454988) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 100344827939109294114947140) (lf 8781388847497343172622) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9372026984762366017742) (lf 882808888037507132) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 14295408773) (lf 86871619387416) (lf 14295408773) (lf 14295408773)) (node (lf 93696104730989123407855638) (lf 1153044112770859068) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728707) (lf 9002839851673342902292) (lf 1728707) (lf 1728707)) (lf 140753864687800)) (node (node (lf 1466531) (lf 7379481348182792060968) (lf 1466531) (lf 1466531)) (node (lf 1564735) (lf 7231952413996934955016) (lf 1564735) (lf 1564735)) (node (lf 8389369941) (lf 846766896878944292) (lf 8389369941) (lf 8389369941)) (lf 3293455))) (node (node (node (lf 40133852274697) (lf 3228009) (lf 40133852274697) (lf 40133852274697)) (node (lf 3020201997) (lf 927847084676726848) (lf 3020201997) (lf 3020201997)) (node (lf 8412670170696942895236) (lf 882803388063301644) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1941613) (lf 8707709977384637136946) (lf 1941613) (lf 1941613))) (node (node (lf 113811198697611) (lf 16107044899) (lf 113811198697611) (lf 113811198697611)) (node (lf 4362444817) (lf 1004396186398179364) (lf 4362444817) (lf 4362444817)) (node (lf 61028331806735) (lf 7674692289463813898254) (lf 61028331806735) (lf 61028331806735)) (node (lf 7584161873) (lf 9445795918614033694780) (lf 7584161873) (lf 7584161873))) (node (node (lf 6715326495144419672198) (lf 7527136356769936703512) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653869361651826838) (lf 801715503818178568) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002017000365523092) (lf 9445669795834234535956) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 114852675792889672121417788)) (node (node (lf 30239724199943) (lf 109962437656616) (lf 30239724199943) (lf 30239724199943)) (node (lf 17114341567) (lf 8781505937789120135176) (lf 17114341567) (lf 17114341567)) (node (lf 1892581) (lf 936838889426518052) (lf 1892581) (lf 1892581)) (lf 3227943)))) (node (node (node (node (lf 1597573) (lf 3359031) (lf 1597573) (lf 1597573)) (node (lf 3825541159) (lf 116559775957036) (lf 3825541159) (lf 3825541159)) (node (lf 4362592313) (lf 738671705165299724) (lf 4362592313) (lf 4362592313)) (node (lf 7047258149) (lf 7674692302657953431590) (lf 7047258149) (lf 7047258149))) (node (node (lf 110512261243017) (lf 3506557) (lf 110512261243017) (lf 110512261243017)) (node (lf 4228243499) (lf 131955086458956) (lf 4228243499) (lf 4228243499)) (node (lf 99135754527527676485861384) (lf 1062953972912341004) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1067481769849749676) (lf 9445831941913494585394) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1140957193) (lf 7527028265980833103888) (lf 1140957193) (lf 1140957193)) (node (lf 3825623077) (lf 950360687853895722) (lf 3825623077) (lf 3825623077)) (node (lf 1712209) (lf 6936714443421567451156) (lf 1712209) (lf 1712209)) (node (lf 8389566579) (lf 1098992666073170000) (lf 8389566579) (lf 8389566579))) (node (node (lf 2080595979) (lf 9371702681051725103134) (lf 2080595979) (lf 2080595979)) (node (lf 12953526441) (lf 6789140484234552836104) (lf 12953526441) (lf 12953526441)) (node (lf 2023575) (lf 6936741473815424745508) (lf 2023575) (lf 2023575)) (lf 70927023841393))) (node (node (node (lf 2483134469) (lf 3408201) (lf 2483134469) (lf 2483134469)) (node (lf 92919873962120) (lf 954858786836348974) (lf 92919873962120) (lf 92919873962120)) (node (lf 141300197744825) (lf 828752495148040204) (lf 141300197744825) (lf 141300197744825)) (node (lf 7047274535) (lf 8707664936990316838954) (lf 7047274535) (lf 7047274535))) (node (node (lf 42334217707533) (lf 89620801880094) (lf 42334217707533) (lf 42334217707533)) (node (lf 105015105904807) (lf 1004400582565707784) (lf 105015105904807) (lf 105015105904807)) (node (lf 15772262603) (lf 1153052355081388044) (lf 15772262603) (lf 15772262603)) (node (lf 140203907735783) (lf 1062950674377801784) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10134659219) (lf 105562780467216) (lf 10134659219) (lf 10134659219)) (node (lf 7852236837) (lf 950362887816708152) (lf 7852236837) (lf 7852236837)) (node (lf 132505178579145) (lf 9445498659048394145812) (lf 132505178579145) (lf 132505178579145)) (lf 17249001717)) (node (node (lf 2080579601) (lf 8855355976573503766558) (lf 2080579601) (lf 2080579601)) (node (lf 137451571396778) (lf 7010528434717234380808) (lf 137451571396778) (lf 137451571396778)) (node (lf 1827037) (lf 6936804524210208047140) (lf 1827037) (lf 1827037)) (lf 3547567))) (node (node (node (lf 9597689991) (lf 3473751) (lf 9597689991) (lf 9597689991)) (node (lf 1417261) (lf 139650191573046) (lf 1417261) (lf 1417261)) (node (lf 97926681115941660810297348) (lf 801734195516096524) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315742763) (lf 1153014971685994538) (lf 7315742763) (lf 7315742763))) (node (node (lf 81605370723245044590043142) (lf 12885426211) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 4362461229) (lf 140752454680588) (lf 4362461229) (lf 4362461229)) (node (lf 130305886871749) (lf 8781397854696597929998) (lf 130305886871749) (lf 130305886871749)) (node (lf 9372026984762097385646) (lf 9445615774628938547260) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 3691192343) (lf 7822176175558769311768) (lf 3691192343) (lf 3691192343)) (node (lf 101717107957911) (lf 1153044114113036368) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327135043605) (lf 7674692292762348781588) (lf 64327135043605) (lf 64327135043605)) (lf 17114816747)) (node (node (lf 88255274378863047984037892) (lf 9371729708147047514152) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738356146207) (lf 8781478916191355863048) (lf 35738356146207) (lf 35738356146207)) (node (lf 1810637) (lf 9445579732637779984420) (lf 1810637) (lf 1810637)) (lf 3490073))) (node (node (node (lf 79791760605864921497911300) (lf 3195245) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7315234829) (lf 954868682440998976) (lf 7315234829) (lf 7315234829)) (node (lf 5302181895) (lf 1098976173398310924) (lf 5302181895) (lf 5302181895)) (node (lf 62129722466349) (lf 8707718984583891894322) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 113811198828687) (lf 1335420) (lf 113811198828687) (lf 113811198828687)) (node (lf 7583834153) (lf 950362886474530852) (lf 7583834153) (lf 7583834153)) (node (lf 100949364644900102929432590) (lf 9002857862773317533710) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 141303419363537) (lf 1062953972912685118) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 3825410057) (lf 9371810764144247308312) (lf 3825410057) (lf 3825410057)) (node (lf 3825655849) (lf 882780298318807048) (lf 3825655849) (lf 3825655849)) (node (lf 974919) (lf 9003074038853966594068) (lf 974919) (lf 974919)) (lf 70927023726655)) (node (node (lf 88859811084653856798556166) (lf 112161460944936) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 106115691307167) (lf 936823496263729160) (lf 106115691307167) (lf 106115691307167)) (node (lf 1876131) (lf 9445669804630327558180) (lf 1876131) (lf 1876131)) (lf 3195179)))) (node (node (node (node (lf 1597575) (lf 3522871) (lf 1597575) (lf 1597575)) (node (lf 3825541157) (lf 7084369475098456277038) (lf 3825541157) (lf 3825541157)) (node (lf 8657575999) (lf 828743699054886924) (lf 8657575999) (lf 8657575999)) (node (lf 7852564549) (lf 9002857875967457067046) (lf 7852564549) (lf 7852564549))) (node (node (lf 7379454317793297612932) (lf 3441023) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3154436111) (lf 131955220676686) (lf 3154436111) (lf 3154436111)) (node (lf 119310502109321) (lf 1098986069003108364) (lf 119310502109321) (lf 119310502109321)) (node (lf 69826572574767) (lf 846777891995222072) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5435957261) (lf 8855193839290336739344) (lf 5435957261) (lf 5435957261)) (node (lf 4094058517) (lf 950373881993625642) (lf 4094058517) (lf 4094058517)) (node (lf 62127843434569) (lf 738671709728833556) (lf 62127843434569) (lf 62127843434569)) (node (lf 16443547861) (lf 9445795929609149972560) (lf 16443547861) (lf 16443547861))) (node (node (lf 14765490324) (lf 95668115193886) (lf 14765490324) (lf 14765490324)) (node (lf 12819341491) (lf 738665112659066888) (lf 12819341491) (lf 12819341491)) (node (lf 5973385241) (lf 8707628904894762926116) (lf 5973385241) (lf 5973385241)) (lf 17249067249))) (node (node (node (lf 4630814725) (lf 3457357) (lf 4630814725) (lf 4630814725)) (node (lf 10994466657705893576714) (lf 1080959576402952238) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1153027620231151800) (lf 936838887815544844) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040911015) (lf 8707691958588081111082) (lf 16040911015) (lf 16040911015))) (node (node (lf 9887797121270329483274) (lf 918828892922937388) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 131404458746027) (lf 122604674154504) (lf 131404458746027) (lf 131404458746027)) (node (lf 15772246155) (lf 6936642382528994508814) (lf 15772246155) (lf 15772246155)) (node (lf 140203907735727) (lf 9445795916415010439224) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1220629) (lf 109960827043856) (lf 1220629) (lf 1220629)) (node (lf 11363716799950965997588) (lf 1098994319904112696) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 1080978823360118984) (lf 7231925398996240449556) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 17248985273)) (node (node (lf 158333969612816) (lf 131951999451166) (lf 158333969612816) (lf 158333969612816)) (node (lf 8389140541) (lf 9445498652451324379144) (lf 8389140541) (lf 8389140541)) (node (lf 1827019) (lf 828752498369429540) (lf 1827019) (lf 1827019)) (lf 3293449))) (node (node (node (lf 10134610055) (lf 3514795) (lf 10134610055) (lf 10134610055)) (node (lf 7315234859) (lf 8855337980866691924032) (lf 7315234859) (lf 7315234859)) (node (lf 112713432342661) (lf 882798990016725004) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906726091) (lf 9445831937515448074282) (lf 15906726091) (lf 15906726091))) (node (node (lf 87420906365063) (lf 13423370312) (lf 87420906365063) (lf 87420906365063)) (node (lf 3154452497) (lf 1062972117136277518) (lf 3154452497) (lf 3154452497)) (node (lf 130306960629957) (lf 801718805977251854) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584211053) (lf 9002947960054632546364) (lf 7584211053) (lf 7584211053))) (node (node (lf 10671562903) (lf 94568200896536) (lf 10671562903) (lf 10671562903)) (node (lf 135802505339063) (lf 1153052361456877678) (lf 135802505339063) (lf 135802505339063)) (node (lf 102762974726246480931749908) (lf 9002857866071852417044) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 70926889558125)) (node (node (lf 774711505958748292) (lf 7379562412976084877352) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 69823216672815) (lf 846751503716155400) (lf 69823216672815) (lf 69823216672815)) (node (lf 1827023) (lf 9002866882067200196644) (lf 1827023) (lf 1827023)) (lf 3293473))) (node (node (node (lf 92918464454791) (lf 3285391) (lf 92918464454791) (lf 92918464454791)) (node (lf 59927477723149) (lf 1080969472007602240) (lf 59927477723149) (lf 59927477723149)) (node (lf 15503843527) (lf 1062950674377408524) (lf 15503843527) (lf 15503843527)) (node (lf 110016824881924623630434348) (lf 882803390479368242) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 7600842271574581174410) (lf 131954482577520) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 11216124835161132335144) (lf 1004417077119418404) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 131405666967751) (lf 8707745986390446866446) (lf 131405666967751) (lf 131405666967751)) (node (lf 1153054011731837136) (lf 9445804926912800079934) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 101715094462601) (lf 112160387203096) (lf 101715094462601) (lf 101715094462601)) (node (lf 31339772715033) (lf 1098953083653816328) (lf 31339772715033) (lf 31339772715033)) (node (lf 1827033) (lf 6789149506826970382372) (lf 1827033) (lf 1827033)) (lf 115457138711701987074490430)) (node (node (lf 100616656707719) (lf 11275305000) (lf 100616656707719) (lf 100616656707719)) (node (lf 12819292319) (lf 9445669789237164769288) (lf 12819292319) (lf 12819292319)) (node (lf 1892515) (lf 9445795905419894161444) (lf 1892515) (lf 1892515)) (lf 3408175))))) (node (node (node (node (node (lf 548871) (lf 3260721) (lf 548871) (lf 548871)) (node (lf 8486322024707362447522) (lf 105564659515436) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 105015642808479) (lf 9445804897225986129928) (lf 105015642808479) (lf 105015642808479)) (node (lf 1990819) (lf 6789203551122010554406) (lf 1990819) (lf 1990819))) (node (node (lf 84122371432581) (lf 3449251) (lf 84122371432581) (lf 84122371432581)) (node (lf 103365704237220) (lf 116561655005256) (lf 103365704237220) (lf 103365704237220)) (node (lf 44535120453641) (lf 936852081955274764) (lf 44535120453641) (lf 44535120453641)) (node (lf 132507057823917) (lf 9002947954557074407474) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1140973581) (lf 8855121781696298680336) (lf 1140973581) (lf 1140973581)) (node (lf 7717969971) (lf 1153037514090479652) (lf 7717969971) (lf 7717969971)) (node (lf 131405532717199) (lf 9003074035555431710734) (lf 131405532717199) (lf 131405532717199)) (node (lf 111830139851395719213236274) (lf 1062957271447568452) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 828746454143238280) (lf 10201563160) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11511056563710617518104) (lf 9445372551661757775880) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 2023635) (lf 747687705076613156) (lf 2023635) (lf 2023635)) (lf 141304358887615))) (node (node (node (lf 1597587) (lf 3547567) (lf 1597587) (lf 1597587)) (node (lf 7046897705) (lf 8855301942174068244526) (lf 7046897705) (lf 7046897705)) (node (lf 8657575997) (lf 1062930883167813644) (lf 8657575997) (lf 8657575997)) (node (lf 15906676901) (lf 9002947947960004640806) (lf 15906676901) (lf 15906676901))) (node (node (lf 2885787659) (lf 10939990040) (lf 2885787659) (lf 2885787659)) (node (lf 25841409253391) (lf 139652204838996) (lf 25841409253391) (lf 25841409253391)) (node (lf 972888033719779464) (lf 1153035862406725644) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 61029808201775) (lf 8707718987882426777656) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 114908697059465) (lf 8855211853688846254096) (lf 114908697059465) (lf 114908697059465)) (node (lf 4094107685) (lf 1153037514493132842) (lf 4094107685) (lf 4094107685)) (node (lf 62127843418129) (lf 6936723450620822208532) (lf 62127843418129) (lf 62127843418129)) (node (lf 2023655) (lf 1153051255569743976) (lf 2023655) (lf 2023655))) (node (node (lf 4228112399) (lf 7527136360068471586846) (lf 4228112399) (lf 4228112399)) (node (lf 16845873323) (lf 6936723444023752441864) (lf 16845873323) (lf 16845873323)) (node (lf 1777865) (lf 7010564478907416199204) (lf 1777865) (lf 1777865)) (lf 3187075))) (node (node (node (lf 13221666949) (lf 3391829) (lf 13221666949) (lf 13221666949)) (node (lf 96218878664843) (lf 864791192335286326) (lf 96218878664843) (lf 96218878664843)) (node (lf 1614019) (lf 1153011673150554124) (lf 1614019) (lf 1614019)) (node (lf 13282160193960349040680) (lf 8781496949281563050026) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 43432789811215) (lf 107213927448620) (lf 43432789811215) (lf 43432789811215)) (node (lf 131404458745999) (lf 122607492284428) (lf 131404458745999) (lf 131404458745999)) (node (lf 44535388872717) (lf 7010501416418004992014) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203773452495) (lf 9002866895261339729980) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10268876933) (lf 131951059927056) (lf 10268876933) (lf 10268876933)) (node (lf 34638307680295) (lf 1062972120223285308) (lf 34638307680295) (lf 34638307680295)) (node (lf 696403) (lf 9445534687845413175316) (lf 696403) (lf 696403)) (lf 1153056760913395896)) (node (node (lf 1351843) (lf 94569274638376) (lf 1351843) (lf 1351843)) (node (lf 1581245) (lf 9002812823478508863496) (lf 1581245) (lf 1581245)) (node (lf 1126021967398977738) (lf 7010609514903689986084) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 3293453))) (node (node (node (lf 7305658333200028598407) (lf 3342691) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59927477723179) (lf 7822347334334842257472) (lf 59927477723179) (lf 59927477723179)) (node (lf 8412670172896167502018) (lf 1153014971685486604) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16846250155) (lf 9445561725935851864114) (lf 16846250155) (lf 16846250155))) (node (node (lf 113811198713999) (lf 13826023502) (lf 113811198713999) (lf 113811198713999)) (node (lf 4362444841) (lf 1153044110086504468) (lf 4362444841) (lf 4362444841)) (node (lf 1062970472097464516) (lf 8781478919489890746382) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8657969261) (lf 1153024867290644540) (lf 8657969261) (lf 8657969261))) (node (node (lf 10671546503) (lf 7084369463003828371480) (lf 10671546503) (lf 10671546503)) (node (lf 9076653869361651925158) (lf 738665108095467528) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8117540287063797563540) (lf 8707745989688981749780) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 114852675792889672658419804)) (node (node (lf 1368103) (lf 864783495753891880) (lf 1368103) (lf 1368103)) (node (lf 12953575607) (lf 7231979435594699227144) (lf 12953575607) (lf 12953575607)) (node (lf 942181) (lf 8781532974780047196196) (lf 942181) (lf 942181)) (lf 3326245)))) (node (node (node (node (lf 1138821) (lf 3424565) (lf 1138821) (lf 1138821)) (node (lf 1384489) (lf 112161729380396) (lf 1384489) (lf 1384489)) (node (lf 9371810785588483047582) (lf 855761998686830604) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7315726437) (lf 6936804525309719674918) (lf 7315726437) (lf 7315726437))) (node (node (lf 92919001391241) (lf 3391869) (lf 92919001391241) (lf 92919001391241)) (node (lf 129754989961380) (lf 113263388508236) (lf 129754989961380) (lf 129754989961380)) (node (lf 57729796874249) (lf 1098981670956531724) (lf 57729796874249) (lf 57729796874249)) (node (lf 1080994218402152620) (lf 8781713126461723738162) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 44531361898505) (lf 6420223621556246741008) (lf 44531361898505) (lf 44531361898505)) (node (lf 16308920467) (lf 1004410480183771174) (lf 16308920467) (lf 16308920467)) (node (lf 8781650092566125297806) (lf 6272631656766815633428) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846315699) (lf 9445804930211334963268) (lf 16846315699) (lf 16846315699))) (node (node (lf 972878684850667656) (lf 7084306415907579953182) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 101717107875993) (lf 8707529810309797806088) (lf 101717107875993) (lf 101717107875993)) (node (lf 1826967) (lf 9445480653445977653284) (lf 1826967) (lf 1826967)) (lf 9445881518900173848766))) (node (node (node (lf 2483101701) (lf 3293509) (lf 2483101701) (lf 2483101701)) (node (lf 101716168335497) (lf 112161863598126) (lf 101716168335497) (lf 101716168335497)) (node (lf 1056833) (lf 747687700647411724) (lf 1056833) (lf 1056833)) (node (lf 1099008066820014244) (lf 9445795906519405789222) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 13624500363) (lf 10940039198) (lf 13624500363) (lf 13624500363)) (node (lf 61027123585063) (lf 1004384089891045384) (lf 61027123585063) (lf 61027123585063)) (node (lf 5302231115) (lf 1099008059235991564) (lf 5302231115) (lf 5302231115)) (node (lf 140203907735787) (lf 9002893914660080746552) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 114358941237384) (lf 8855220860888101011472) (lf 114358941237384) (lf 114358941237384)) (node (lf 7852204069) (lf 1098994319501459506) (lf 7852204069) (lf 7852204069)) (node (lf 132505178595529) (lf 7231889370199221420052) (lf 132505178595529) (lf 132505178595529)) (node (lf 17114783975) (lf 9445831973799331790956) (lf 17114783975) (lf 17114783975))) (node (node (lf 122058542669974) (lf 864777998195752990) (lf 122058542669974) (lf 122058542669974)) (node (lf 104466222563498) (lf 9445480638052814864392) (lf 104466222563498) (lf 104466222563498)) (node (lf 1007691) (lf 8781451909986754379812) (lf 1007691) (lf 1007691)) (lf 3293443))) (node (node (node (lf 1006706695) (lf 3539285) (lf 1006706695) (lf 1006706695)) (node (lf 11745452171) (lf 116560447045686) (lf 11745452171) (lf 11745452171)) (node (lf 46734412161093) (lf 91266444738572) (lf 46734412161093) (lf 46734412161093)) (node (lf 13282160193960214593576) (lf 9445615764733333897258) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 81605370651179753903570950) (lf 1080971124630487086) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1071961176664260750) (lf 122608700391436) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 100344237589254090412032012) (lf 9445471634152094990350) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9372026984762366017710) (lf 8707746011679214305340) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 954846693886673028) (lf 6420223625954293252120) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 93696104730989123407757334) (lf 1071979319612260414) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990867) (lf 9445561709443177447444) (lf 1990867) (lf 1990867)) (lf 2056315)) (node (node (lf 1351717) (lf 7527055300772736909352) (lf 1351717) (lf 1351717)) (node (lf 35738356211759) (lf 7674674271766769500168) (lf 35738356211759) (lf 35738356211759)) (node (lf 8389369933) (lf 8707709969688055742500) (lf 8389369933) (lf 8389369933)) (lf 3375385))) (node (node (node (lf 40134926016521) (lf 3309929) (lf 40134926016521) (lf 40134926016521)) (node (lf 7315234853) (lf 9371873836529263165504) (lf 7315234853) (lf 7315234853)) (node (lf 8412670172895966150788) (lf 936846584397053964) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 68726792478797) (lf 8781496953679609561138) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 96217938911367) (lf 16107462768) (lf 96217938911367) (lf 96217938911367)) (node (lf 7583834157) (lf 950357388916310052) (lf 7583834157) (lf 7583834157)) (node (lf 100949364644900102929465414) (lf 846754802251038734) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8657969233) (lf 9445804925813288452156) (lf 8657969233) (lf 8657969233))) (node (node (lf 1253401) (lf 105563317338136) (lf 1253401) (lf 1253401)) (node (lf 9076653868811560468630) (lf 828737101985054728) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 729159) (lf 1062930883168501780) (lf 729159) (lf 729159)) (lf 114852565098911132447113276)) (node (node (lf 56628540203047) (lf 900812292772921384) (lf 56628540203047) (lf 56628540203047)) (node (lf 106115691372719) (lf 7674728314962298044424) (lf 106115691372719) (lf 106115691372719)) (node (lf 1925349) (lf 8707800041680603316260) (lf 1925349) (lf 1925349)) (lf 3309863)))) (node (node (node (node (lf 1138823) (lf 3408183) (lf 1138823) (lf 1138823)) (node (lf 2751782921) (lf 131952938975276) (lf 2751782921) (lf 2751782921)) (node (lf 4362592313) (lf 747678904554258444) (lf 4362592313) (lf 4362592313)) (node (lf 7852630117) (lf 846767996390572070) (lf 7852630117) (lf 7852630117))) (node (node (lf 6198790635083801870468) (lf 3359103) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3154468879) (lf 13691224140) (lf 3154468879) (lf 3154468879)) (node (lf 110514274869385) (lf 1098982770468175884) (lf 110514274869385) (lf 110514274869385)) (node (lf 1080994217999302828) (lf 7010609525898806263864) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1140957193) (lf 7600815242275805528080) (lf 1140957193) (lf 1140957193)) (node (lf 3825623061) (lf 950362886877184042) (lf 3825623061) (lf 3825623061)) (node (lf 44535523156041) (lf 7010501419716539875348) (lf 44535523156041) (lf 44535523156041)) (node (lf 8389566565) (lf 1153035862406922320) (lf 8389566565) (lf 8389566565))) (node (node (lf 14832607381) (lf 94568603549726) (lf 14832607381) (lf 14832607381)) (node (lf 12953526425) (lf 6936714436824497684488) (lf 12953526425) (lf 12953526425)) (node (lf 9076798002143725928598) (lf 7010528450110397169700) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 70927023841345))) (node (node (node (lf 4630618117) (lf 3457353) (lf 4630618117) (lf 4630618117)) (node (lf 101166412513416) (lf 131953073193006) (lf 101166412513416) (lf 101166412513416)) (node (lf 141300197728441) (lf 846766893925957644) (lf 141300197728441) (lf 141300197728441)) (node (lf 7449927719) (lf 9445534699940041080874) (lf 7449927719) (lf 7449927719))) (node (node (lf 9887652990688889487364) (lf 11275624488) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 96218744414351) (lf 950360685572194312) (lf 96218744414351) (lf 96218744414351)) (node (lf 13758980235) (lf 1153055653616320524) (lf 13758980235) (lf 13758980235)) (node (lf 132507192058063) (lf 1071957873766760504) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12013707411) (lf 8855301925681393827856) (lf 12013707411) (lf 12013707411)) (node (lf 7852236821) (lf 950363987328352312) (lf 7852236821) (lf 7852236821)) (node (lf 114912724066449) (lf 6789203541226405904404) (lf 114912724066449) (lf 114912724066449)) (lf 16577896633)) (node (node (lf 4362330137) (lf 918821193724297246) (lf 4362330137) (lf 4362330137)) (node (lf 137451705614506) (lf 7674611221371986198536) (lf 137451705614506) (lf 137451705614506)) (node (lf 1810643) (lf 7010591500505180471332) (lf 1810643) (lf 1810643)) (lf 3178761))) (node (node (node (lf 10134560903) (lf 3490135) (lf 10134560903) (lf 10134560903)) (node (lf 3020251173) (lf 7527172407557188288576) (lf 3020251173) (lf 3020251173)) (node (lf 97926681115943859833552900) (lf 828755793682972684) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449960491) (lf 9003074050948594499626) (lf 7449960491) (lf 7449960491))) (node (node (lf 87420906365067) (lf 12886237248) (lf 87420906365067) (lf 87420906365067)) (node (lf 3154485265) (lf 950352989393338382) (lf 3154485265) (lf 3154485265)) (node (lf 121510062301381) (lf 9002758783581515202574) (lf 121510062301381) (lf 121510062301381)) (node (lf 9372022478413690945710) (lf 936852083566051388) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 3691241495) (lf 92369177608216) (lf 3691241495) (lf 3691241495)) (node (lf 135802102669491) (lf 140752454680680) (lf 135802102669491) (lf 135802102669491)) (node (lf 102762974726248130400632900) (lf 846758100785922068) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2089211)) (node (node (lf 95119098552453) (lf 7084369471799921393704) (lf 95119098552453) (lf 95119098552453)) (node (lf 69823350956079) (lf 9445561702846107680776) (lf 69823350956079) (lf 69823350956079)) (node (lf 778319) (lf 7231979450987862016036) (lf 778319) (lf 778319)) (lf 3522841))) (node (node (node (lf 79791760605869320014209030) (lf 3244397) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 33538124849165) (lf 131954281152576) (lf 33538124849165) (lf 33538124849165)) (node (lf 13893181639) (lf 1153019369732063244) (lf 13893181639) (lf 13893181639)) (node (lf 68726792429645) (lf 9002866889763781591090) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 6420178585566483398790) (lf 1597564) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 7583637521) (lf 1004406082002976804) (lf 7583637521) (lf 7583637521)) (node (lf 100949364644899552838074382) (lf 9445579720543152078862) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 141303419347153) (lf 8781713133058793504830) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 84628054252196339615170568) (lf 7822320290746845429784) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 3825655833) (lf 936823494652559368) (lf 3825655833) (lf 3825655833)) (node (lf 974871) (lf 9445795896623801139220) (lf 974871) (lf 974871)) (lf 115457138711704186634747998)) (node (node (lf 88859811120682653817520134) (lf 113260972589096) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 140200686117039) (lf 8707800026287440527368) (lf 140200686117039) (lf 140200686117039)) (node (lf 1925351) (lf 1062939679261524004) (lf 1925351) (lf 1925351)) (lf 3244331)))) (node (node (node (node (lf 1204363) (lf 3178809) (lf 1204363) (lf 1204363)) (node (lf 2751766537) (lf 100067235512366) (lf 2751766537) (lf 2751766537)) (node (lf 4362575929) (lf 846758097832804364) (lf 4362575929) (lf 4362575929)) (node (lf 7852564517) (lf 9445579733737291612198) (lf 7852564517) (lf 7852564517))) (node (node (lf 7379454317793767399558) (lf 3473791) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 7449468967) (lf 13825441870) (lf 7449468967) (lf 7449468967)) (node (lf 119311039013001) (lf 1153029265336860684) (lf 119311039013001) (lf 119311039013001)) (node (lf 62129856700463) (lf 8707709980683172020280) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 139273) (lf 756683910557270032) (lf 139273) (lf 139273)) (node (lf 7852236851) (lf 116009886089258) (lf 7852236851) (lf 7852236851)) (node (lf 44535523123217) (lf 8707601874500905631764) (lf 44535523123217) (lf 44535523123217)) (node (lf 134706416615636) (lf 9445804936808404729936) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1802428) (lf 9371729702649489375262) (lf 1802428) (lf 1802428)) (node (lf 12819341483) (lf 8781388844198808289288) (lf 12819341483) (lf 12819341483)) (node (lf 5973286937) (lf 9002776810074652622884) (lf 5973286937) (lf 5973286937)) (lf 17249067201))) (node (node (node (lf 10000343173) (lf 3359055) (lf 10000343173) (lf 10000343173)) (node (lf 10994736874783114616866) (lf 9372026949020989390894) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 140750441922748) (lf 90166933094412) (lf 140750441922748) (lf 140750441922748)) (node (lf 16577781927) (lf 7231970447087142141994) (lf 16577781927) (lf 16577781927))) (node (node (lf 9887797121270128132100) (lf 918841537910636588) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 131403384971407) (lf 116009482878988) (lf 131403384971407) (lf 131403384971407)) (node (lf 8634004080183119200394) (lf 8707529813608332689422) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132507191861423) (lf 9445831945212029468728) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 5704458261) (lf 9371846788543219826704) (lf 5704458261) (lf 5704458261)) (node (lf 1499191) (lf 950363987596787772) (lf 1499191) (lf 1499191)) (node (lf 941365585509941392) (lf 7674647256766074994708) (lf 941365585509941392) (lf 941365585509941392)) (lf 16443449529)) (node (node (lf 303139) (lf 10604216350) (lf 303139) (lf 303139)) (node (lf 68723839311917) (lf 6789203534629336137736) (lf 68723839311917) (lf 68723839311917)) (node (lf 2056415) (lf 8707691955289546227748) (lf 2056415) (lf 2056415)) (lf 3326217))) (node (node (node (lf 11208351879) (lf 3162467) (lf 11208351879) (lf 11208351879)) (node (lf 33538124898341) (lf 900825486912454720) (lf 33538124898341) (lf 33538124898341)) (node (lf 117111478853765) (lf 936842186350477324) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906726059) (lf 6936804531906789441586) (lf 15906726059) (lf 15906726059))) (node (node (lf 96216999387271) (lf 13691543628) (lf 96216999387271) (lf 96216999387271)) (node (lf 7583686697) (lf 1071979316391034894) (lf 7583686697) (lf 7583686697)) (node (lf 8707854109071898132676) (lf 8707664921597154050062) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584211049) (lf 9445669817824467091516) (lf 7584211049) (lf 7584211049))) (node (node (lf 10268893319) (lf 7084333434206809341976) (lf 10268893319) (lf 10268893319)) (node (lf 101717107859607) (lf 1153055659186454644) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704738771093) (lf 9445579723841686962196) (lf 134704738771093) (lf 134704738771093)) (lf 70926889558077)) (node (node (lf 1026915284316102818) (lf 7527136365566029725736) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 69823216672799) (lf 8707709954294892953608) (lf 69823216672799) (lf 69823216672799)) (node (lf 2089183) (lf 9445588739837034741796) (lf 2089183) (lf 2089183)) (lf 3178789))) (node (node (node (lf 110510650499207) (lf 3342703) (lf 110510650499207) (lf 110510650499207)) (node (lf 103915460059301) (lf 9372026958916594040896) (lf 103915460059301) (lf 103915460059301)) (node (lf 13893165191) (lf 1098979471933243404) (lf 13893165191) (lf 13893165191)) (node (lf 110016824881924623227781164) (lf 8707746006181656166450) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 7600842271574581174406) (lf 6420151563962208682000) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 11216124825265393434640) (lf 122606553202724) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 114912858267791) (lf 9445615749340171108366) (lf 114912858267791) (lf 114912858267791)) (node (lf 140753663541456) (lf 9445831948510564352062) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 101715094446217) (lf 8855355973274968883224) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362543145) (lf 1152996279987568648) (lf 4362543145) (lf 4362543145)) (node (lf 1777863) (lf 6936723459416915230756) (lf 1777863) (lf 1777863)) (lf 115457101795695841518534718)) (node (node (lf 127005875314855) (lf 139649252048936) (lf 127005875314855) (lf 127005875314855)) (node (lf 17114325175) (lf 1062924286098735112) (lf 17114325175) (lf 17114325175)) (node (lf 1990891) (lf 9003083054849314373668) (lf 1990891) (lf 1990891)) (lf 3440943))))))
set_option maxRecDepth 524288 in
private def p33150 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8ac7b48ba8884b071c18b8319171a10945fd42a7809a2f0c0e382a7176e3d841158bcf17ea0c4c18b831917b62e345fd80450c5607941428b7717ee029c30786e50caa090c3f987a710e619ec43ec4c109963d4c5f742a78522071c1538be9103e2f3c1158ba9053e0a745fc8b850cca02ac129839f10432f6c18f8bfb05022f6c5fa8bf7072a1b942118bf717b61cf45fe87010ec229f23edc87d0fb5207e0e38313062e0c645ed8b8d17f609fc212c0450c5607921e1c44900c2142431d8482854f0a440e382a305360a845fc8ba9170a199411580ab179e094c189827f17b501360e38425171a01140268f3703ca17c4313862b1e662fd45fb8bfb0dca0a9c40f83c305223eac12983a901562fa41508b84903f097413985619ee62eda1e1c20f05fa200440187a70f561fcc4108387176e0e8c5ed876507850e1e32a823e854f10945c681c7008a01340f285f11e660cfc3158bfb054e2f6c1d1839d176e2fa47d18415179d0a9e1958413179e0d445f4404d884a2e3410781c704aa01345db8387179e08ac2af8ba91ec22fd419f8f9d0c6a3ccc3f987f50fee17e42ff87030e161d643d387ab0f5a2fec40087eb10c618440fa82a7000e2e142f586570caa2fe45fb828517b60ecc163856108460bf22b0c6d90dd61b3c3c38bfc870f10945c681c7070e3ccc3858bfb06563eca1c3c04d176e076412a8425171a04dc022820f15722aec19f8fab1f3a1fcc3d387c11002207c7d8828517b62ddc195841f014e2fec17e86d9070e05bc0a785630ac22fbc01b80bf09823ede3468fb58cb619742e34fb1809a2edc7d58f9d0fe61e9c4008fb11f670f245ed4fb197ee0954107841f05fa3ebe3728bf49f572edc7b0829506c62fa27d0c1970b8d157e7d08bb6809b10945c6828117ee09fc5ed81d904aa04dc022820f038e0ea41d68245049609345f484130abe1814385802917f601341958bcf04562ea45fa829b0c6a1b940fa8fa785fa23263f488891001157e5ed8be908262fdc0e38f3304062fec1958765179e08ac1c48ba9053628a2101c1c71e662fa409b804515722aec2af82030896171c2b0871e8407182c01482030c1600a4399816b06d9157e0e38f33026e011455c8abb04560e241aa8357071e2ea40a7829b0abe23242cb860b090200a2212c20f084a2edc500825504fe0a045ed8bf706522f3c1158ba917ea18d430786e507522fa414d841305fa20143d6886d0c8d28065008bcf07462f6c19b8bfb07223e9a7b5cb7704e23dca212c4251247096c5bb44259ed60cfc2128fa717f60cc45e78bf5047608ac7b08fab0c4e18b44918bf717de132c5bb4fad90020bfa7d5c1c703ca0044015804906222ddc5f785ff1ede1304265869517ed3e9e0e3862b0e1607940088310884b08ec10782551f4e2f3c1158ba91ec22fd431a842517ee195430786e5047e1fcc7d4c7a710d2191a212c255050a2f6c5bb83371f1e2fec3f987a710021cf45fe86eb084a0bf27cfc42517f93dae11d820f1ed63e9c7cf8bce9f4f0954107832917b60a145bb8bf7014e195412187f30f4e21a44398bf50c1e1b9433d84c109962fbc7c984850c993e961b882369ed73e8c5e7832906622f6c7b58bfa9f4708ec7d0c20f1f3f08ac5d48f6117ea18d40f987eb0f561fd47cecb771f1f029c12d823c9ed7083c0e3862b0e16079400a802b00922ddc5f7839d014e096c5f48295047a1fcc3fa87a70f5620043f58f9b175208ac5e78bf5082a0bf47b586d90dca13047c74f9b83e618c431b8f6b0c162fe4265865917ed3e6644587f49f2f071c0f24f959f1a1f027c9c447009218b42354f91888e0124316846c9f1f1a4c5fb4f8d91121fca7c5c65f0d212036445880c9f1316940c74f87802e094a274c58306d9138e27485b909c53e1625b84e49f0721e47c0c85b0f8d3dfe2e985689efb1f147bdc88510593de60e381dc9eef071c024862d03c13dd644287e2917b22f418b8321179e2e6c0f281df045622ec5fa4f7387462f6a500c329062e2f6c1d18bc2938b02ac45e81e50bde189c1298bf7057e1b9437d8a10917728045d48219138a0a4445d802b03b62ddc34b8f6f176e0afc5fc86df14221bec7b8c65f0d293dbe0538f6b1edb1e9c3f9823c9ed71f0405f4a01975222f45008f699ec20a7414f8b8517f202ac3328252924718343138bf70caa1b9411f87d98cf61fcc44488728d2f2ddc5c2812b0212248a349c6930bde1a5a153c1c300a60a9c0fa40ff91321f6207ec0fd002e03fa5f6cb9b17b60ccc5c64bbb80a218d40fa4bb5976a0a6414a8bec976b2eec1518bb49ecf15f42bd8f65815e171a7b1c0ad0b8d20de44088369ec32ea41498bb69ebf03740d64f5d843208445ce4f478bba3d1a7adc2b91eb3199436846678cce094a7abc3b51eab1d6c3ac860a895711e423d820c894b12ac2bf84a49ea7111c2b1862908dd3d460e3862d03c93d3e33186610b8d3d362d4818c9e9716a40c7464f9122211a326c64f0bc619327a4c40107fa287a7a3c4770a213d163ab878c8dab12cc26f46d38daa17dc3694f4387263d062d5818e8323094c33386690b8d061e0c88583030d3cfe0b181b29e7b0b141064f3b82aa04fc0bb4f398b22160404a84a69e6f180c2f78f35808a0792799c13706213cc60df81d496eb3cc401a802f16e93cc661d802d1731) (ReplayFast.packedGroup 6 0xb140ea8b850fbe02a47b6486787c608f4148800717360ae415a83a317f22fa45ed826b10ce1b7c5fa423d86a607340038b9b047a21dc106863d17ea2fe430a86df10f62edc1d183a917b62fa413582a310cd21ee0e68007173606fc12b82990cae08fc3fb88850fc6075401c8f33171921de1a987c3839a0064188461f815220b211ec353039a17e4385820d17f6017c5c2823d176e0e8c3e1423d800e2e6c30f81bf052e095c054823d0fee22143f185608013195c319800890cf21ec20987e103ca0bf21f1cba907c63d8414d83a917d10f8e0038b9b037e0f8c44487df10ce21da2b0c56103a921ce0038873173521ee0038b9b04d6001c5cd81bf10ef21b40ea88738c2a2fd2436c0071736158601a8b7687c72ea41f18560903f029408480b687c7208c3f987e9000e2e6c0df833f103e0d440f886310bc617a431b8be9000200140298bf9170a219c0ea82410fc22edc4458665057e200c1d18bdb08260bf41f186d90ee61b3a433c0071736218e1368b768ac32ea40e680071736218c188870b17f615840038b9b037e219c5db83a3066a2f6a433c7f30fd208fc11e85e9000a07d2431c7f3026e219c0038b9b10c6158613582570ac1218e0038b9b037e08fc4314867800e2e6c09b87f30fd22ea40df85e903ea00144168863976e0e8c5f6482d837e095c11e48218db21a3240fc007173606fc19f8353175208440f947d98b42165a032c06504151f5e32085968f8f011c7a947c38392001c5cd8bdb17da0c6c19a8bc317f60d4c3858f328e9b0f2414547458e8a16043a64009848200242f547b5900a1ece442886c8f6304645bb47ad91161f0a3d5c3f30d9d1ea615b805f04a617dc10647a78fd2222440082fa8d2f1ea400546558c4e1a3a2afc6df0c8d1376464830088df071c79a442589ba13542e3441f8f6a1f5a1d6c5c509c90e1e31381e3838e078a153c44708dd09fe02f820884071f0c0f2c88b1005077e315804d838e077a003c04d000d07763d9887a817f22243f4404d8382070c0e28ba9176e2f0c026822b179e02fc0ec827f17b60ca4195841f171a2fec385824b049a09141d483ad040502fe0e08ba9009a08ac5e781c51786070c5db81c714022e3402281e50c562fec1d1832b17b501360e18bb7038e02fc02686270502077a05fc1c51786070c7b58bb6809b01340ee80bf17f5001e0e38007054e09547b481de854f001c1838bef038e0a9c31381df03c60a141408011002a00ac0228bdb16ee2edc5c680a7066e0ca418e8bfb179e2f0c3858311067e3eac1a98f9d17521fcc3fa87a70f561fac7cd821917e90a9e003804d17f6077405f8bb7054e2fdc30b830717de2fd43728b77014e132c3ec8242860f071c024862d03c507760268bfb17ee071c7bb81df03ba2fbc2f6800d008a2fd45bb84e3171a1b942658a110d2e0c9419888bb0df62f0c5e783531e790a9e0268bfb17ee071c32886530caa2fe45db80bf1eee07745f7800f04a62ddc27182bf09961a5a05fcbf7038e09fc5ed8b7706560c7c19b8bcf17862e3402281e30be218b47998bf517de138c1a98351048a132c5d482a717d101365fb81c70c56077c0f18011005601240228b7717de138c5c684cb017e013432a8bb704fe2f6c194831d179e2f0c3858311075209141a98be917522fd4153c2190536273a05fcfaf17ed01365fb8619099611140e3867b10ee21e43d687b1105a1f1c22b813f017e029c5db827f17b60ca418e8bcf17861c2c188873d07261c044bf4007809a2f0c1538007179e0c4c18b8319103e10945ed8b8d17f62edc12a81d7050a3e745bb8bf70fe619543d3887310fa3ebc33d860f17e9001e0268bc310ce001c13f8820800f3dcc5fa822b175218d4153804d1786083c5db855f1f3a0c1c3fa87ab0fd607d4003886317ee183c1c3486384562ea45fa8635041e0a9c4338bb71f3a1fd43d587eb03ea001c00280010fee1eb443187f30f4e1f040268bc30abe0c1c0eb81d91ee60a145ed8b77063a0c7c5c68bfb117a2fbc7a984c1017d22f640087c10c2617ac328865717f222f47b7811901753dbe260868c917b1b643788f9f05f9219e7b98bf504562ea431a82a7009a2f0c1078867005601240ed804516ee2fbc5c684450c260c745ed88bd176e3e8c7c78f6f060e1fdc26084cb0f5a2fdc43185eb0ca21a5245ecbef0c2618d445e865f0d1e0e7c36c8be9068e07cc7d4cfa90fd122f65f78b7717ee138c26588bc90cf3dcc5fa822b175218d4153804d1786071c0f2860d0c4e18b43158bf717de2fec2228705070e219c5db49c58f5a1fb2433c1c703ca18b45f7862717ee2ddc27184cb138a1a5a1c3c3870caa1fec2f587b310cd3dce7b9892392462eda7b9c25517ea08ac5d48635054e01345e1820f038e3dcc5fc8fb103ca1834313862d0c562fdc5f78bfb04e6194c222870517b617ac1cf886117d21eac1a387eb03e53ec67b98255009a2f0c0ed804516ee2e3413a832517ee2fec32f868f0e7a1bfa7b9cf7304aa08ac5d482a7009a2f0c10781c70cca094c15f82bd170a2fa4029834703e21fa43f587a70f5621a43d48fb103ca00ac024804516ee2fbc5c680a5088a04cc0054fb197ea08ac5d48635041e18343138bf70dca191a7b9c255038e003c0f28f6996ee189c13a8bf6854f01345e181c705220a9c12a8425179e)) (q (ReplayFast.packedGroup 6 0x1f5a155c1c3055509fe0e4827e9eb717847af44ab839212aa7a2c63d1eb5199e0e586669787177c7a24467888e119a236c44708d91c462a787108277154409d41e1838e0782105c1c9041508360e4820c8413072410442078392081a102c1c9040915b62a5856c8acf152c2b3456b8a9615aa25fc44b097d11a6223846888d7111c235450d8bba1432241c4490905094e0e582528a1f1774287450b8bba142a288c5dd0a21144e2ee85128f23177c3c847898bbe1e223c6c5df0f192e6e0038b9a801300245e14311839a0c42799c1cd1e6506b62f081ac8f17177c3c5478f8bbe1e3a818c3fd1fd93ef63958fbc9e7f178479f502f80522fa40ad8188a05b0244098502b8b4e1d22814c13d033506ce2f081b2a04f11e42cb50258baa066a811c4770a6212a2810c03f013a407e00c814ea03b12cc272501b81c6406620081b18bc206c20d7c5df02d2102c0d750178ba605340cd50158b2a062a809c5dd08ee165a808c331067236d2807c7250e9540360c5818f02863f827b9c5e11ee5402e1fe816906d140264268894a00f07a470f4491908e1242802c0d701ba00a2801c53b012206242c984a8a003057404881889fff145c5074ffd8e520e4c3a54fb98bc211dc2988fb89ff720fc41945598a8e15623d7c7250e8d002e005885b0f5d2266048853b025d187e2ef861e909b2174426483f913220fa493c2f505e6249a7b5c1cb1ed53fe61ee8ff08ae715cc2b8834e8acb152c2b247d58a961f5222dc45b09c53fde39387428fd310142ef87e89feb17843f44ff38bc206ba7f8c1e9069d3fbe2978f469fdb17840b481b29fd712cc2e343678932165a1b2c3650b2a0d9a7f4c14902c216940c54fe78b760ec25c6c5e11719187e1ff861e9fcb140407e4abb8b6a2aea7f1c0911e953f86043807b00513f7e2a3844f0aad3f763a88f34902b226440a4f438ba63d0a361c6c31fb5214644c88510af13f6e395872f0c153dfe2a58f7e9fb3227c421c88110853f5e2c884a69f5f17847d74bf99eaa2fe27c3c5d907c23e1a7eac3e71fa70f1c21c4fd18a9e171a5fcc3fb07620ecc1868bf89f9f03a40144fcd82ba3f227e5c5330a213f262f083eb035d3f1e19a8db29f8b0d3440cc88710311f4e44387d29f871c9c391860a9f83051401447cf8af21f3c44c885087f3177c1fc81ae9f7f1d543a9860a9f7b153c3a987109f77177c3ab84050f213ee6072850c8ad3152c2b4456588b215927d9c5d50a5a12cc2704fb18a9615927d7c405035d02862ef840d0d7a1e3a04fc09f001a02827d5c6c30d92182a7d1c547027e156a7cfc39708853e7635786b50c153e6e2d5818a9f0f1a743bd43f18bc20fc455d48238b56208a7afc1671ebd3dce06b81ac9edf08047aa481d904e20723f9c3bd0fe53db62d3874a9ed7197c12948979132225a7b4c5d90e420f4c3bc4f618bc206bc1d8816302d20c427a9c13d03313d0e0a4819c9e6b176439083df0ef12fe6128860a97db1c841e98a1097d3051c0a08028911f11dc25448499122223a3b5c8490ed6221c4494bb7892a211e423889110692ea64438848971b0ff455dc169035d28462ec87510f2e1fcc3bc8a01911e224444d49cf908e22443e8486d8eae1c942ef879f07da1e2a431c15d0315208e0b0818a8feb152c38e8f4f0c151fce3cb87ed8ea21daa3f4c15d035d1f8e25e85c683ab168c3a3403d807a07523ebc5a10ba6159a3eac5d108b2159a3d8c0750fd222243db47758cca1b3a30fc7570e621e2a032c1c90c82019230dc7270fad0f9630185f700b2082201cc0071736218c01c41d390ba1f5201cc7b10c362fa420c861b17d20a440048bc3000e2e6c0df83e5170a074c5d482c5056e2fe45db8657047e1fd444588030071074e1a3821105f6201444281d30fc50f9630d8be9052200245e18007173606fc1f28ba9068e084402982fb119207c21f2c86d179e00245e1800717360f945fe83230e7a2fea1f2c61b17d20a440038b9b0fda200444487f31046187c5db82b917f21dd40d383e48fdb0a440038b9b007300e417d41d38bc606fc3f681d303e5248e12a868e90db00245e18007062a2e6a30dc61b000e00e45cd47e3837e1f8c3f681d5000207c230dc61b176e0a440038b9b037e248c4368b77014e046405b87c50f82221444487e30fe607542f282409247248c30dc0091786001c5cd831b073e2f6a0f2c1e50fc100260048bcf000e2e6c30d8bb70746273a30dc61b14222f6a30dca0117d20a541d280071736095c0048bcf043a06fc196832f171a2fec436861b03aa1f7c44487f31f392ae631186948c37001c5cd8ab91576186a508c009179e001c1938b9a940300245e7800717360e744e7c32717b5186e310861b17de2fdc02384251ea525fe31e86651f0e083245ec5ff0d1d22ee0b08f4290fb16ac39287488557195c15580a9048121ee07b805d0b2d21de0a788738ba6067a433c4450996115a42fc1cd0e160c42417c1cd0e1e0c42416c85b105d1c0e2dc819e8ac307342f8831088ab17c42ff869487c711ec014423d888a155422a4009800e2e6c004803984422fd2004c007173606fc1f18353047a0a444338bb704ae21cc5fa80390e0615843ef88890fe6217c416800901522fe41628b848ac3001c5cd81bf0ac100e60038b9b04ae0a440e681bf1e6621ec5c68bf90072) (ReplayFast.packedGroup 6 0x3ac014516b8e02140437c51698392071c11a5167808a01242b351658bf6180436851638bde1b428b0c20d0e5e18f43c8515f811204c28aec5d31f61456e35d91598a661bfa8abc5d31021455601f82349f9f44bc81e8ff3036205340b38fcea2a716ec1d9515183f6190a8a7c4770a0212a28a6c61b0419452e25d8028a29314448a3c59303651f562d087d4a28b197425f514384a6199432f86fc8347174c0a681a289df1aa423984af09de1dfa802d12f200a06c28a0cfdb0f1d44fe06c80df005144f6044807d005144ee7df86c38f161b0c3c65139878e10fa89bc649226b21643f35133841a08d2898c5830b26129a887c093221d44be0b18ff2a25b0c7c1a6512b8a7604c2894c1631f91449e122828aa24b18540f251238c9201d4890c7bd10dd13ce25784f2a23f09141d7511d8b8a1e32821c1672085446e1f583c5087d446607181b0a22f12fc2e34811878e0672268c5cb089e134219dc55b10220cea88acf211d120c8c6fa51139eea1f12888c6790ed9443e29d84a4a21b443412b826d04d63162886d10d186209c46ca510d84b6096461b510b84ae09b4632416d826a05b280fc00d203d442602291078c563e5a882c989138206d44a55103801e007c0a75101857a1be287fc047054d43ee2e5855aa1d716742cd89789f8f261487d89bc9de33bc48758fc71ce543ae18f83231ba93bc670090eb1de143f64b489a1036a24c240ec81d109d43ee0da8946a1f304dc0a750f7889e156287ad0090fd943ce3868f32a1e31c2c79950ef8762199c1d750ed801e094a875c31b1d2943a612283b2a1cf17540cf50e5849a182a451c81d1145204642688109f8b1c847e2889c9f333e6440147d7812a0e3c0b08f4a88bf117c0a687d6a1c71af43c750e1871a1ca486950df8b4e128286ec5390255436e007809887df0fbc21d50478b36411a86cc0ab00511ea605587a8a1af199415c82528cab197c32a50d58d7a2f0a869c7a31ed9434635d850aa19f113c76550cd8b2a06ca865cfbf0f1143260fc8232a18f188c32c860aa18b07e411b47af8f3e1eba85cc7310d8e42e2861c757076143062ea81a0a17f0b1436850bd9efa114a85dc251076542e61f98fbf0f1542de36386c10c1542d6312846aa16703ac0d650458906165a268c557208a1342858c62908cd42be0af809aa15b052481e50ab8eae1e42854c4770a15429e0b0818ea14b0afc7ac50a38122061a850c53909c9427e3918710a13b16042ca8188a13716ac1cc901521254266314846ca12f1d5c3c4509588e640ca849c5ab07321d2a848c0e10051423e1cc8744a11b11b431284e4a11703a40778028904f017c41346d58a561b52844c79d201d421e1cc808f030d42160ae8f731eb62fa2841c7250f1142061868710a0ff1c843bc507d8c5a0a9a83dc15d035941e62ca818ea0ef05740c750759eaa171a839c0eb01e22fa2817c15f205d40b629b902ca0e3164428944cf9f6211342674bb7889e172c5db8558a0df05541bb8176a0db40243b3506b81e206b2834c5951fe5419e023819aa073173409f9038a0cb1714273473383fe1ccc321506380860262830c0550131417e202905d8eae1e2a82dc553089e413c78650598b221d2a82bc4b90d62142a423c03f0131125624a88470aad141e7a78507097d415623b850ca0a712dc270505188e613c242ac64710aa21aa827c04308d14136311868e911712d42e3416b82d6222a7e0c13100fa02247e0504b812604c27e0c4b30baa3ecc272812d03361a1406d8fc108d9412604985a7204513be7ec84eea08f113c2ac84cd208b20f442544f589ea3f643bd44918b96113c2488558a087058c01447798ea21de2820c62908d540fe259850a83cb3cc40f28302a07b174c0cd503b82c604ea81cc7190ab540de31e820ca06b3d3c368400b801617aa7a8c0491ea140ce25784eea02316443a4500d808e11aa801c69d07ba1df2800c1f906c93fe626985c69f0f1d447c34fcb8e521d227c7c47709413d7601f80430acd3cf602d85969e7711847d84bbb8e72165a4bfc6230c4a1d0c493c59109412246022856a911705940144889899a13bc41f88388feb1c6c3fa48878b4a40320c8c1cb032122162d4900291071c847fc4881836a25ba43fc59d1e7521d619b901090e30b9c49346218bba3f2a01ec62100791ea60e587a890cf18644334865839625fa430c2171eb9217610d8bba8387070c7c741f1838207c2413c1c91e790c260e2830883eb07040fa41f3838207ca120c1c30481090e0e18242847f070c11f4453888a114a22bc44508ad13c62eb84f08ab7151c2ad45578a8e155a2aec5470ab91de62ec87788353176c0d4477b8bb21dea3bbc5d90eed1dfe2ec877e89ef175c27b44f58bae13d2277c5d709dd13ce2eb84f29027209c40945b390ba16ca42bc85d10ad1eee44287ba90ab222c42a469791161a5a415c88b10551f8644587e090b7222c43a483d910220f2383c8870e0d214e4438852901f221c407483b912220ea412c82510fd216641288709063209441847dd90b61f723e6c85b0f991ef642d87bc8f9722243e5470791061c1a2f5c8650bd5215643085ea8b6721642d9457990aa15e2429c8530af1215e42b857883ef07040fb45658b4217442b2477d8bb21df27fec5ab1ff93d7e2d4900090470e4c41147d78a96))) (q (q (ReplayFast.packedGroup 6 0x3a5a912c945037226ea03cc5270a32250a03bc077000201e28d2c77d1fb213ca8bdc38f031d452e0a48f7ea1ef10047f9505581ce14c482a50a18e621cac188440782d2101c7f950538b9643da81cc94d03722412801c0df00fa04a22f4c2190bd1141e2dc8506976f166c5db44918b3612427c3c395046d28761f08a1c9ed31c848014eaf82c606b22bbc3310aed3a063ca8f868e0f175485045498a921c1a440c1b9110121fe1bb887e91cb177c4724e6f8c523da23b8c7510ee1398e31e917a9c0f015c8d248678baa414a0dfc59d207100f60df803c90cb00dc433470f85722192386c70d0bfe17e4368870f0f212d6e288850f08fe452a3c6c72f0e563efc7ce878c8fb3152c3ec48fd8b8e141e0568506911312bc44448e58a9a11242d587250b2d233e74f8c7909963a623d7c3c70f5e231e3d184428f5f0f1c87387af088e460c00a85f303c6181438f86010d1a0a3c45f88c596b6231419583351b7d231674f8eeb065e373a3d7c3c7088e460c30285f30e3e1ebc30080270bf6007404788bb088610e418887a307d21b3c106819f0baa48944678eaf118a0c6474f8c79118e3a62462ce6f1cda1b7446288fc919f17ec22391830c0a17cc38f87af0c021b3c4728e810656381c7308e63053e1b7446748e5863e0c4c4724eaf888e3b4c64788c71dd53a062238e8118ea231c74848e5888e460c30285f30e3e3aec7578c7f118f231426588e4917f22fc46388e50cea23f25adcebb1bf60c9c7754b2d965a2c0c1918b5aa2bb111c22585d50a7213823b5c7190ed6156a471c5a322b9231691088e10ce223ca45fc8bf0ce219e446248bf91c619cc45f52218baa4882913c3ed0871460e2e991828f5f0e5c2d587aea44b18042f9868d0baa1a3c911c3cb033d4886223844b09cd3c4e78886dd1e25487e29b84e0a43b45c46a683151a41486e3678512a433030c034812890c346044308d87043e2eaa90bd1311e9509e60e7827704f2097a268c52509a148561ca8442a30716948c152138a664832908c517219d483e63e825d18ad4836225844921a1482e00a801d013a482629d8096a40f111c22490dea40b168c2e98566a407168c2b352018b561534224872902c2165a8fcc60b23f2236c3cd88f6a3ff06dc45951fd8e521e3a6d7cdaf23fa370418d8ea0a3fb0c541898dd09b5f36bc73183271cdd47e68fc860aa3f70fa421f51f991ee1e5443688faa3ef1e7484151f5a31a1a3432d8788a0db1734836855aa3e714bc7c751f18d321be28f7c1f907f60db27b4c56308d91dc63cb8f688ed3100c82e45ad8ed216b43b842038156199410151ed8f26110a4c7c9e9131e0f7c4eb51eb8d721acc30551e9801a003c08051e7839a072c1da47118e22182a42ec1c110b9479602c8096a3c7163c2be8188a3c317dc12951dfa26a191a8eec1b712ad476e0db899696532ca41308ad4a3b306dc4ae51a18b1a15f43a44acda3422b341358ac0a34309b41388af695ff22e445b8fe0957b096c8d04a0989962822558cab1157a087c57f4ab184422ac28ebc63d0415475602c8055059926964d4844f1349474e02c820a956308a455851d194522a043548a6ca39f18f410351cd80be081251fca3f0f2a28da8e5c6530cf528761ec83df14392d3e3cb8a3a962300fc04d4ae980b208224edc059040926564ca8ae904422c424cac21904222bfa4c6c98d132a0f6c4ed498d87c20f744c64adf890a14f256ccadf05462b6256fcadf05422d3a889d113016d47267c080b695f3106457c51ab856e46aa586c05123712b6614882a5053e2b648d58b0ca38f18f410451c5868a07ca3ccc7990f362ab20fbc05103ed470e2ee85e12383015408051bf8cae09028dec6df0c6619228ddc053056246e631b81f4a36f1b648c651b58c6a07d28d9c649236321643f851af80aa03e2464c99112ae06d448d40a981520a5c46482faa35b18f413f51ab8bba17840558b3b80be04021a5c34b1676088457951a98b561d2a2bbc329065a374a1a5c21d044e2bfa1a4c34b0aee0d228d3c5a70b5602728d2c17902d9468e05582b704a53df601b84531efa02e289bc633226d46860538f98a26f185489b919ea17f196431e86f30a0242fa8cfc0351e6146767c9846b2337010c11c519989363e4a7ccc65705320bfc464cf99048117a602985e884070afc12940bb85fe080c05d45e98c6a0a7417f88c903e9178e2f185e90cf5465e41887be9a6f465c69b83331b45465e18e831b1a2546561fa9118a3271aa43bd5191a3220cb418b8daca32336fc1908e60a31f146428e8a82a31b1964346518b80ae05e46ca51898d6e11f428544618ba212cc295868508c2137a268c59b09a1461e3118742a30b197c31382810d21460e0a48566a303088410c8229172145fe8bf8dcd04da32228bfc27104d630fa8bec6bb0a7e1c026cac03f013909de13b8d9518b2098c61b4d9584d2365213bcc8b1b9e0984722425f84be099413b8d9c84bf318c12f8c409d0b39ac637827d1d0945ee15c8206a2f3372c1368c869b2b09ec6ca5177909e204c19e5175988a09d46fd4d79864635e28b9cc4704ea37f2756cead062a377a725ce4b04b632628b8d17122e636c41988d10a2e70cbc1968d44a2e3399469b83391b4545be12d82571865364662a826d1b2145b6313804c904f18f441340f181e2) (ReplayFast.packedGroup 6 0x152c9d55267a026499c9d5c54f0e3d4ea61e3819ea74f1cc43c853a586160d4c01481d704693f663be8fd909ed388e1ee81e91c454e761ac939ca74700b430784cb27431234229436386c6209a9cfc28124f94e76160822b0409353602e80610b2e060c2d1901e9a9335246a683351a254e6e1cb91a8a7331c943ce9092a72f17349cac71927271dac2b88a108cd319a4129539182c21ca41c9922c9e771c742d18f3a92ff169c4bf50818e5a420232ec4d50cb9414e2cd90529f8314b47e0505b890a416a57fc08f15fd13be28b84ee892b166c24a4f61a6663d82274c4e90e9544ae392879f225541c6838878ea71f1bfc26c86f8a71b1c2c38f50598afe41621f7c38d07dd4e2e1d883b50576103a9c4c04308da18a43a4474d8d1209143a6538787020ddc5235385880642aa9c1c6bd23ed4e06315871ea6ff0e443a4524d872249329bec28b070e0a1a9bdc275186d4de6393874aa6ef1c649875375826e4a5a48cc91900da27aa9b9c1fb046d4dc61ce836ca6df188c38f536d8ece0cac3b6536b8ea21db2608c11718214da62a8854f06214d9e020910688b714dc22d53658f3a187a9b1c7510ef54d8612780b0a6bf0df4441535d8a5a04aa926c729249a1d229adc3e123254c1e3ad86b10bba12cc2959307207d4b663ab92d8a6b3160c1b753579b4237f41348c46a5531bdc9545355871e47ba9a9c62909cd4d46259852b09c93fae17682f3138d11862a585dd096614ac23045678bba3faa231c4630acd1b562ee84b30a56462436a86850d023f429a7cedf0eca3c729a6c82b10d54d2e2ee91891fa3182c7aa8fd087e71cc41f9878ea1a312cc29590d082770c2c09d5349a27e04a29a3c0d917d14d160a48186a6873ef47ce50798b0241e29a0c3e114491e363c6878aa67f1894153456d9ef20c1c0a6856ca58707e4961533d889e260a737c0471cdd410641287f08ad3159c8208568a67701147bc53398a62040299bc1290262030c28a84f0961b085c5865335a48a0b9c4fd5333839a072c1d75331808a49ba997c1b712f1188607386bf0c414cb6344828ea0eb1774259846188c2462483a532b8e620ffc855836f1e8a0eda994c4730a2e124a993c05f04153fc60ab83db1fe14c9631286231f614c8e80f8100a6430f1c873531f8b9a1daa98ec3f308814c6e3368275241d4c3e1e0930ea5a717349695319825a04c406c805500514c5e29c8130a62b0914143508da11a1382989c53909c54c4629c812ca48f12cc29684e490e321c4923924512394c3e33985aca61b017c07b50958a2e4252985c1b7130d4c2680f8846a60f16142e3530588b216841f1807f09454c0e34484e4a5b31af496c530189fa165a97fc6cb25b14bf62e7876d0b5e133297dc53b0e014be697c86bb0d7a28c297cca9d0d9628da97bc44f149d4bd617989faa5e73d740c652f187920682977c73107fe42aa976c62508cd4bae1e48198a5d30fec91e52e785ce246a888c5cf077e4442972ce791aca0c846ef52e3938a1f12970c669097d4b7e1aa8596a1ab100c86a43e388920f8a96ec62509414b6e3d687b8a5b31cc42048790a5af1cc420490e2a5ab1cc43c452d3827e1daa7b2cf6503214b461ec83d114a91ec642e80510f614b3e96782e305de280a967ca3705aa285a966d2cd146e0bd44e852cd85b60b8c4fd52cb8b760682964c9d105aa271a963c3d907aa28ea962c3d507a2287a961c3fb05a1492628c80cb24914b06421884aa57f06dc4b452bd8262140409452bba3b2281a95cc1b713094ade0db8988a56b3a8c1998dc29a6f34dc6da8e5f06423522683c1111a0d4ace106847d0c7a144a94cc5ed2531486e2fd84490c02112c90d52b194aa0f6c51d52af82c20db2956c05501ed44ae1fb90e295cf0244895495596122b9c1908b32920725540378902a0fb012483e52ab88d2011c0cc519b88d23e4c8cd52a98de61e22953c04503c54a960498236a547011493e52a1840a081c031861a88f711ec3ec529f838e072c143529d8eae0eca32ec6250cba1a3294dc65f0d194a662fb868ca52f01140a752958eca3c9a949c5810b060da2948c47b010a129a947c0c709e13ae602a80969d6b3ad436f8eb8a32346446a58d1f062a350a946c2e5143d4a2e48282e512c54a262be85c6a50f17c42ff868ca50b1aa406484f2a50711ec254528180aa0364920527f90be0ed293ec6271f2d1e861e387a124c5424606d9090a4f7039c096527984960eca93bc679078216b293ac1b5125949ce18384a4a4e317b40f1526f8c56078a936c6f7025949ae2e985c6a4d306d44a452678bba11dc3ec5265848a0b2a931c3ed087d498644688971fb9497e1e58198a4bb1a0c305517da2fa1be292dc3ed20b93d7e8428f5ea4b303940d652578402190a92ac62521fd494e07382d0a4a3016404d450f8a1e144c23b8544a49f177c3ab8f650765452e2d2914a87130e247ea524d8b02160c8f7524b8792067a924c69f09e5491e43882ed138d491617a82ef138d490e44b8f34a48305140a68028a47f100c3ab923d879243a288bc01f0aa2445a91dd1830b4a41048a5502f8b0640ba91cccb7064631da91bc27504b6393291ac15b027540562c0901480cf057c03352338b76066a918c4bb016148be613826f182948b60e681c906d548ae21484231d4948a621484190846)) (q (ReplayFast.packedGroup 6 0xc42a4cc70d0621525e020809c8eef1a6c3bb5095913e210c84a54958a6e04b2a49c72d061a0da2a48c5a31efd523e04a9440a91b103488c548b81ea4062a44c6711e594cde9948069266d521ea3a904f030d459e8b39106a90b15442e354838a66142a895c5cd2255518e0af818e9e9b1c9c391935e9e73165479c80950f8e3d329afc701218e1bfa8edc15526bd02860509463140e476c3c9947d878e110aa36c0a5282d019e23f80668143028450c53a180624e82050d1db0f2602843a2545f836a265a050c72523b61e4c05085ed0bf24aee38f84418b461d2a050c441014251f28bbc2211c2102864e380a105b6280a220c44112ba02848ed879310da281ca2f90890b4628548bb861f279d45de38981cf22ed44ae2cd855aa0d314dc27240a1814211068ed879307ef1c948d440a1a3b61e4c050945f140e0fdc22040a1814244ac4cb40a18f26103483480a0a25744ac95d51db8f2651b4392876923b6280a92dc5df239e4a842e1c5c32105476ea36872523b6271c3c9925b29030b6c503547f8f2650d2a3ec86d140d51ee2dd819ea8f30b0c8e75477807e053aa3ac04708d151b6a369463140d51ce0bf87c7094d51c61f5913888c31744230546d9432286c8ed879328da51be1e391faa8db0e34502839712ba05544e38a0326be205c32781bf142a174c9d4546b830605ec2cb54698a5e42a24e7c9cf02ed15b60ef856ca8cf06dc503545f94321e6c50b51db8f26517c8ed9434a8bf518ca2f54658d5250da8edc395140e0e64a31895d072a281c20291daa8c728643cb8a1aa8c304fca1b4fff9ffe2832908c48525da4842a2fc395140d5176027848d00ea448432651b3843646ca325c8590c9546ce31a848d006218649d9885d0cea46ca11ec03b0479516e02b817d012d516631a8fa8a8af010c85a54558bfe188c38f85d31f69514e2c88742a8a31d0c394872306214d369a6864ca89f121404c544d811e51029aac16126a948ee91d8468a897169ca24c72907221d2aa23c847033550dea1b9052a88b410c2cb54418b56510299bc473095e4cdaa21c08f025113d635484f491cb057447254418732063aa1fc7250e8550f62d5943b8e4a1e743a153c18ba605242d293c0a87301a42d58188a86f211441f9094a86b1c9482e511d8e4a417a838d11d20e150ce354877ea7c705749f1543184ea2f7aa17c71b0e3a3eaa3b5c5cd0b361daaa16c663097d50ae2f6871f0e8550a62d39012a84f17549114f9b82b63e6a817d02f031d50962ea90850335508e2d384a8a8431404369541f8baa492aa0ec1cd03920d92a0dc79513f94e8630993a0a8331d5c20283b2a82f045405b42418c6e195c15482409f533ea40fa4cfb980e3ca42468f0e970b2e142468cfa96eb00c45ba5147881a03d43c885c5228e144a7a5c0951e95505684582bb225d41ae0af906aa8270c5474852fd8b9e166c227855710962ea40cc883d11260ee497e4b1180b22c42a08c147033521c64388a07282227941788910a8230ba41758936a81f10347fa540d815a03eaa05c15f1e795026105817d0c35501e2cb94058932016c24154038b4611b2a00c59b20d94a5694a8f2aa56b4a8470f4d498f2a28e243acd4910ea4ad29ffc3351b45397e18f8e649b6b36d418c832f1b4936d66da83231cbd4ff61f38f32892b113c24a5177877a0e0409f9177037d49ce29d927310c14fee03d809102fa4112819c3a71ec91ab614f86ac8eef20fc44b90330aea1dda9fcc16106d14fde1c58fd4a7eb17b438f87489fe30dd47f853f387ea10fa9f8c3f508714d9e0fc90c926ce08da9f7c15d21ed4fb616386fea7d70ff47fa408382be020c7a550cda19a1e429f4c6850c154f9e7ae8568a7cb05a47f94e7185fa20144e291ba92ef0fa4129493b8f0e0b1c369491994ee29ec3ca8a789207240c48c807100d624ea481c90312ed36c634484e280c7019410580630b2d35160d6840e8a3f296c28f8a6884fb05fc0cc42779b6209dc13e8335063635126d8ce711b62374c1928da49b630c7419b8db09ce3344468a831f1a4109f613b8d390646357213bc33906660c847384267802e003c04b425f84ee097c13e82671861472e36e91ca8ff71fc43fd824183ea001412053058a6e117c3ea845910ce05149829240a7c7049c0d650af831642bc0c351578292455a6a7cd4f065a0c847334d4f9a9e0c546a353e1940e06ec49253dfa07225ba9eed3dd27be348c18e8db2a7bf0ccc18d8d46a7bb37546af83211ce54f6e5f2848d1da94f6623c84a6a7af169c2a253d58032007c07d53d38dbe1b9479653d1801e4f429d6c3e927594f46055937ca79f08e411993cd80b20832964d2c905b60b9c50153cb880a41745e18595040606ca8cbc613091a01dc8cb8452a7930e1c1458f7887f305741fc53c78dc61b7c78b53c5809e00b40828074a767184c42e845310561faa9bdd3b326f5471610a91c49ccb4f146d88e71064e39929e2d3c51ba60c5475153c586260c6c6e14b31a6d22cc29e1c147033147be394839123dd4f067fa819d0862218a9dfc01704111d1e2d58746a77b480c38f53bb8442467a9dcc053053a07d29dbc059045a02729dacdbd043235f2689cd13064a370a9d9c26f04d609b4645537ba76609cc9bd53b3988209c46e753b18e420d3a9d7d1eb0df14eb61e28438a757) (q (ReplayFast.packedGroup 6 0x87ca6487e710b2533458f47e595661f94a658b1e8fcb2acc017821f29921f943de94a915ae2b0c08b807500a22c2c58f8b2704aa073c5618289217e2c8c36f9136a9972c9c0e794cb0511533e00280b6961b0a7c58654cd843e1bb4247864ca997152c242848d1636136497654c9964e09547988615163d52fe2a58551296705fca3b521d891a4872593cb17162a52cc59293b3164209bc050873d164d52cea59826d158552ce58b8b150a9e154458f8221138e0e441888323162552ae2db819aa953013c08680749633161c2bd8748962f0c9c1978315162e2c94589839d16324ecc5908ac304f60f241e38417140d52262db819ea51315ec94440b98f5a02e2a09c4ed27ff46ec9e9c7ef0f9a03429ddc25919154c6e12a825d08de3062907d31b241e096c71e4d9da77609b413a825b1b394eee6188c4104ae318a618c25d04de30c2580c26d04ea2c029dbc32f28254ed62ce906ca767188c9d5526b8bda17bc3674fdf8a9649aa732c59b1fbd397e2ea908c95072a0c293893c8e571cbc395925c9abb357464f8f0509923c32282c5dd0b0a14142e34d5d9aba3c742638cb09abb13142658ca690eb02ac07b457790ea4ecc2bb8d15065e35726dace5f1b6a399272fce5f27fd4ece43a8577064e0cac690532b890a42d211fc657055208fa982c7290e4a103a970c3ab0b8d364e6c982e105f228da6c9c92d05c6251a4a7c94f04da096c6c9521f83a227ea90ec0312765465e0189196a4371e8c90a521384da4eea906c6eb27a546b690f93048cab0a0432a4b7580d22dd28bbc041276d45c690d82788a0f17042834ffb80823fea8aec0af25c119a605786689e77174479d5147a41a09e2866d21304f142e617082d7140d3f068ae8fc0a1031d5c99543f3a1720fca82dc4c120b5411e2e59046a0e31c9c8d44fbb8bda17e439392ba9def1d648404ea98baa174c1534e11858a46b2635cda704da31aa5d5c321064a3802231c5d108c52e967548ba5044e08945d54ba59d522e941148e109d53085410b821917a1361e6c38211042a4ed26c3cd87043a45da6c3cd7d044e361a715c5e10b8e16247f94e238cbe2ae2685cd23182a347c13a80a09a0b17fc2f7871e985702ac0d84c1d983a30ac18c8c1a99d337f46bb83211d25334e6748e2b054a334a674c29f053a3412673c7cb0f81335e07281b08f03103436580f520e2451c3c090cc99ab1aa41eb877c91cf3eec2ca8fae91732514277c5cd1d5109e627788e7004617ec00e827911f6335420183ff119a040410688b311a6032c43688db0eae177c225854d0b8e174c47588f70c0a17cc0db88a90e3e0dcc38c8cd719d207a41cc88b899ab09e447d886d11b61c9430085fb286a42ac3ce86d111e61d5c91e82ef118509e627788b30c0217ec2f9877319ce236c47b83c71c46335447986cd04f24c8421c88e10d1a0e3433888d307be3bda13cc6050c1217cc30085fb19aa23cc8fc87730d9a388c67388db09de22cc4738023003a0fa41f388cd0202032c685843504f133567118ce711b60f1c3b984ef1166239c30080230bf600743d1917107d20f9c46681010dae234c10680cb19aa07a490a88b8a2e3339ca6488daa2cb1e8c21f4e2399ce236c1e388e70d361aa447988cd0f4647ea13cc605004e17ec00e88d3062209e2673c4ef1166239c67388f707b2111c71188eb230645c2711c7510f2e173438c921d0fe622a44468e23112e464c4664ce79166111c46981b7037222a44529183244223ac4708ce711ee3aa61de94a89c471ca41fd920126aa0e4ca558b3889df13bc71194b31151388e27788a50376236c1f584ef004600740d880fb1c460fac43686010bf653243664e2387d62e344528e2311860bc447983c72979388e2fd801d275a52fc93244ef91ce18042fd801d09de236c7e683eb10da0fc48ca88a911f6234c46686d7041a1aa41ee8e2311720e541bb8ea889df239c8b294cb0ee618042fd8b8d2036234c46686d70e420f4c35484c10ee6104430085f311ee1e5c3a884ef11ba481c479868d0f4a5222a65d22111c1459647d901b22c953263d19138a98f0fa47e954c58e4a1e7484b54c38b4e129aa60c3c5224d52fe1ca820aa97b1e8c9f954bb8e4a1e743b454b98ba2480aa5bc7250ed1459639294b522ca3eeaa5ac7250f3a417a910c6010be64574910941f0d1d52ce011801d20f64fbc07d54b186220eda8b8c1b711513fb66fe8cb104c239626d8c5391b61102e2058fec9b870fc45284279841a09e2689cdc322e20c641918d12a43f111c22585d5243d339e2e788f684f33384673834319a9097e13c825ea94352846cb825b18714ffe73294b127fe36d2a58ce65065636d2a57c7a3212552b60dc88a4a9570dfc45c54a98e322fb2a53c0fb0359481e29d9206a18b0e44862521d8b3a0ef49694dc3a2e2487418b83211b85529609e8822a947022c09854a184da095c62d549f8cbe468aa4ec3c7075d29be537869f1455526e2f986010d194976343925c847b1844246823ca66f18ac9c64ffb846249ba7d9c6930cb21a3c2f686251f661b4262bc59b139e414a4e6d26f0e8525860888b82929f30d412b8c5689e311cc22784af26523fec27848339066253c03689cc906701ac03789608baf1e8c7cf45798bae11cc2a3844f10a215e44198843266d43be87782530bfe) (ReplayFast.packedGroup 6 0x55263a287230e3d3e7693087ec8f1b3e743c6531d871a1e7c98e474787261ca43a355478a721a24380554580d222ea9b0c4b701b24d829f4c68127d1550e29a80952845274e16a89d2aa83199431d86d6aa7f36c4183932caa7b144c13c445d88ba44c2a9dc39508714f2e9e59418aa7306ec4a25537858209fa9b6c28f050e4c9494d512da2ba4b8279ac7510e42055c1ef8f351136227442488190ece1db49b6912c89eb0f8406584f4a81b0e9c8ae85c68a0b01842c285c70a0a50328a4d149025601049e45149838e4522a9acd87174a53d60208386a7f701049be53b797ca37541118ee6a29344f409749d788021afc8a4495193ae0e041b9895093af275c1bb8952a2eb0394299812c9ba7374c135826d191d374e6e98271188906160c293fa9d7f3afc8b7826f276d3afe18a831922e9399e75f8e671b660cbc74a54d5a9ea30528b7cc3304ea36b275fd4d51b8a0c8c75f4d91a2de3642a98d531129d54ce8e689db025154c618a83191b3d54be657832518e554b62469122aa0353f4a80552b84322c5e14e84dd162d448e0288635224554a63088b22aa4f391c1528cd8a8bb00c4a2e51eb889647aaa92c5b90161548e35c86b702011ed63da83009c072c347015521aa4239241388c66aa43096c12c8c90aa3f2de4165551daa3a37141128ba2aa3b087c10e8bd6aa371f3440455198892112c2858278aa2f545c138827318f9545e63c82751d3d54565bc86feaa23112422582790a665442a89c23108855446a88850aa8a715fca29551184061afc334850caa171be438782329ccb172c7324fff9ffe284a8f5c4492a1609e2416c4dd1059313e627826b04e2311a627cc9104da37525bcc6bf04f247aa5b4cb690432085c5bc4b6996d208a462753bbaa22544c12d93baaa275444722827118c55446139827504ba3162a87c29d1c0554367bc80410251542e299850caa13010493e4da39b4609bc7305507a11606c2a82c041220e1d12a81c31918c9540669882751831319663282751cad53fe12e8caea9fb096c12e8c26a2cf49f49074fb1a2ce3ec2863c25704da319a6cfcc4504b6367a6a7cd4f218e348a581c275160553ee04a823895df0c6457754f9988e096c6d054f784ea36fa564cac904da2bcaa7ac25b1a1d53ce0208f78a9e3096c61654ef895e411a608c123021a3042a76cc9504de30e28b9d17304de09b465854eb86a60eba397c6c90e5e4e12a74c7251ed9539e30d8ae8a9cb055462b49c9a6621d12417c3af105e0eca4c6c7250f15262e4c6898b1391538e04381869b7b089410f8dbca9c3032427a54dfa02e4012a6ec15d0311536e3ab83b693a70bbc17389d2a9ab0c5418c8e00a7bf4f7ca6a94db036a26aaa6dd3df03765352a6cc5a728753d3e2c38f4f1f85535e1ca8744a9ab4f7c49a81b71215534e20290c28c330afc02a8501024e5342229c619006e114aa68c0ab01f553361cd8f6c817302e43dc54cb8c2a088c79854c982e201caa55ca89089e2a8a9d1ca990f2e2a5a3d8c02d0f614e469d58742a5c7289451b879b14711c460e583a90e2147262d18596a38b4cc40cc4e51994e04545fe4def9ca2328c1308deea27709e4368913b0d990a16313828508dd450615b81288eab1d4c3aa8fab228146fe5f18be50eba2f7a7cec7530eaa3e748a05137a7222342863cdc5062e36ca7d4c67114ed35462d1871d0e852d062c1874a964f004404d4b25850e44340504b2380a618d414e8fa8964318ac7df4b1f9fc2062258dd42f0e7a47f258cc63b09052c562ce833a9627209c70f4b0b8c4e08d24eac13f1aa1262e4ea83df131520b614f882c95d7126c8274ae182120a9417f4831853e20c233dc6190dba194c265867a95872bd41108b409567086458b4a5984324b8c58b4a0b853a1e9a504c29b238924ee28086f5127527ce379918c8abf18cc30882270abd27ae1ac82c12399241e31e82c3041915362a7854d218d21e61168ae8906308541a1882d8c6e07ca3f2c4e523921fe2272c299237d06363f28aeb031a01042e0854f0a9615442db8b1f09ca2c6c5618537164a20b4a5f823115c20e1c2aa8b2109ce132c4f98219064a2c2c5898353062120b63f28aeb163214de2a7854b270113962a587e515d63e440c6849b20fa52242e085b709ca0a147a8418da9121f945758ab3031a2c5429b816f163e27ac114828515862c8408b882d16360e64183482d8996465a2f1c8310f92030229bc7e515d652245598b1f04522b0c08b89eb04aa0a14590860f0dca14dc58d848d2746132c416887910de178c32445378fca2bac2e0854b0aa216dc83e8f91009213940a785350a6e2b84483813f128927ae58f87e515d62acc2c2857b1ea22c6c253848d14124ecc9518b2513d62b82504cb1b158617042db8b2109ce09d450449eb95661f94575818d162a3d4458d848d0452152c2aa823d13d6282c4148395045602fc52c8b0b05aa21720c6cac3163e2acc3f28aeb29120dc45918ae102e615ec2c4818d0a96161408b8b2720fa3e447a884a9050a14d429b8b210dca241a593cab3022e2c7c3f28aeb06e22c8c5708173044a2c6c8cb84cb16420cc49d98b249647152c2a885890af601140c7814e963b18ac3a44b178c6a4ee256bc043267d1f9e30a82130c6a19223f2cb17162a1f94a5f94aa8fcb2acc3f28b1d005e))))) (q (q (q (ReplayFast.packedGroup 6 0x103c4d081e91c3e51e49508581212d08feaeb95d9247e581c9ef92f52aca08fc764935525a108fe97a820f2bae0914724829112a613ac12a960919ee0b1c1608eef1c3e195c11f86370ff61fdc41289c50d5a2c343719604ac134bd4b048935073248aab04c113021a5812ab2c9bd12160be44d552f5aaca4bd453b82f713c555964a395651269581e8fd95d8a5a34b4453d83df14895766aec8d93268329dc49a82e514494b167649607258a187c963934114f54b169628a1d286a29eab03c99d13564b1c1e7861f1341581676f8be5012a1512aeccf9f1f8e110caec928b036a0e5449682df1235580e0888cf69f5b02fc7d655e599ee040c0948231045e313c77385e91c3d412e29d904aabc7184c8de437986f257e2af0d5e1013e2f94af2806b2bc5580650380b51921578604f89572bc22f92affca2f145a113c5195007948a28948e6900713c557f69ed8ee6ab673b54ad98c90abf7038c09655f987363a928c7d18f150a148c54755f790e65776955933d1da9339e5308a5b10e64aacaee40cf816e339c06755f58a462502af9ca25125a06ec4b1496b92d61b4c77795cbabe61a74ae555f395421a7c51d55eb953221cc95595eb1da9254e2a08edf12a6574e54a89470a362a724b5ca9d15561b4c77786a9146d254e2a08edf00f2574a495c90112d601bc4a9490f925601c4487533d92fa4cf44bc55dfa8960e44a2487451362168c85895deabe32984aee8a5aabdf0d64af38e1eabdb4aac76a438f93564f7c48582f3071e26429f6c53b27da04b2af5caa7089e2a32af4d5e72a66387aaf3c2191dcd579649e80711235578e03689ecabc324140378978abbf56544dd55ddab2a29c2aedc13f0b3a43eaaecc9bd133a0b944854b1385260a5c14c8b128fcb41f476a803709961f9477655d78d265544776554b8e4a4f5caa555d39282150454785211dbd4dae2e7936aaaa3574c5549551152d57560db89828fcb1a4c12a91850c4e39248c680a70fca3bba7cacf9509c93ea67d48a60a8b31b943079458aba7574c50b8671141d22f62f888bc934b26944d355d38ce619e454a55d1a64a565aae7c7511f09573610b8d8eab971a6c51854f784da53daae4d4f31ef201140c355c7963a11ba7c5c2551f152806500907eab8b0f7483f55c398820c8c63955c1ab8219cc33a8a64ab8329f433c8a62ab7f29742278a629f174dec88693251f1556f63908f6911463fc2ac5c5af208d2fee38c8e6492672fec488807112652fee036806b13b929ae5cd8bfb06460022511ca6b0d3a1a6c5114a6b94d61aa45134c319eaa30c2805c89d1032220a396c72d061a402a8d2c6a90a3603248d24fd98d523f62963d2c72b162702addca9505c628baab8c1d92ae12c4e7778b1319ed56e64fc82db14654be606280c725f156a6ad48948a08309e407291eb22e11aae32b80510c6e0aa40fa90410d5556de85a828ea997003ca655587ab0e24b417082db123556d637a812aab67132c77641fb83f6547aab4c6272319532e25b908c986343941d9495b80da01bc4ad46ad8c6e1ab25add51916b5275e07a89d6923309d461847998f322462a39c7572ad1388e01794ca88a7132c2294b418b2a2d02141c2831c454e7602f939ca427185490945078b7a141aa0ac6b50d5e1aec13c860aa74b45a49d25211898248429fac5f927e949ce1079272a5a7060ca395033879240ca738c29d1ce142560e594149f0b16749694b87896e3f4258fc109170d268e354909519a9267e81d899e8d6314e47c244b98d62093425c472b89fe165a37ec6bb0a66425c39586fc870b12bc1c2499f82ba3dcc58f47558892112ca9e46c38eaa1b0a4ccc9991346267a981c2790a665462828c53926050e1628b905086f30e141bc53499fc24d22ad8caa70f2e2a92ad7c2b90dad56b69ea8f3eab5720fc82855a985e627f297ac2f925e93ef67de8faaab4f1aec8fb488b8e4e3f0c7aa888aab4b1ca49bfc5a326fd568e8248a9ea3271aa484a9192ab43152c9928fb6ab3f2a543cd8a96ab3b294451b81e913f5566e5178a4d03d227d2accc50d04f122467a88890870b0dec1c289d8ab2f3ed434744f18b36145c278513f84f244faacac44f1da9564e29d9422ab231e5c4df558fa4ba4eba1b4c39f07460da2ac6c7270e464972ac5c3d707b226724ccc3d71331550e1e983d913413ce62c895431e7156261b9837f13b1561e17982e113a101de326912100ed56162c185950e85560e2d391f2ab030e443a2557f94aa1e5c529557d943655ee17389fe93470f541e789a2933310441e98a1d13314fe639493f8aaf3057c03d818eaaef04a405880892aeb410c0d653558e524d52874c40121d155ce87a855a83ff07fc11947998f322aa43cb8aaaaae317b49e7449188e6145c248556f9d921054752556d84a6003c0f0556b80aa5342a83cf3f06211e062068781225e09e4a835569880a0eda9dbc9c701424edaab3c37312d10de64b4837912ad55862fc95609f571b2c13c8faa9f7f3efc841556585f20bd448d55638b4e1d0aab0c5ff0da1557e31d863d0b2e1d041b6555d937e1e6c4de555b94a21e6c52955598d964e12335c6870e010d3e20281b083df07bc1a744b9897219aaaabc6791e6955563388f34aaa711e436b55518cea2862aa7c041050d5536392954ba30e47d2287c50f0a81) (ReplayFast.packedGroup 6 0x7ae093809a8347122426386131ef9033e12a869281934bb40d190b4818b03140648f5b171a406c06782051c3e07aca388a45144a07a44f141eba036447482081eb2592066494f908483d710445c68378819f031406480cf28e2412c673922b07322e3480d911d28e2412c67384191d9245d4af595f703d607b47a482d5140907b6390815503da28bc5188a2d10e608fc51941ed85aa283c50989a3141907ae7ad901b223a412cafb947119ce10647648429245657ac1078b8d02061b640cc924b027a3244af285d301ca4aac76a95ff071e00dc589872102aa39241268ee703d6387c483822f1dde4f6c3548a8483d7184c14f8eef0efa1b5c44e85f90c7250ac3e985992a5a05da064c0c5171a03220e1cfeb25ce2492064c0cf018a032420093f31fea070c1be93f308023fd41bc81c3a7e61b641078ee703d624d4530960114c224d4148825503860bf453488050a361ecc76f864d090a14fa0f5c4010af103260629471019e03140f58935148a28940f6900713c633dc83d81e90192578470f8a69239e3fba0f6ca25148a236c46b8a61126a52d453d83dd0e42469453481ed20f641cc84d41ed94c229144b78155148a0f7476487211dce083c46a88d90db229e42e7907f1626226c44e8e49109220641d487ed26d639cc38986110cde1c143a2885506e207ba0f5c0cf018a561ca5a81eb02ba3d0c1cc908f2136523c75287c71daa0dcc1c741ebabe60b84498894b129213bc0dec8731289033e0628b8d2bae095406281a5037a040c7ad911d2496406c648896b0b72174c27580e51f724aac67b92b31daa029470f95ff071e00dc0f680ce837b575c4a981c31b2606f20e1c40101ea091479f882e837b51c49a040c5838606f40f590d5060203141fd8ec9266655bc1c887a107b223ec4ff957d2bce091491e828b0d0e3dbc70f47a187f655bc4c882e72bce265c70f824529d5031618080c503d61e843f247db8702559a3d0c7dd21aa4b4476487a121aa06dc4c4896912fa1f6c2e9924b130e47642e795568fb71e843ed47dda1aa4b4476487dd06f11f6e9f687da8fbb3d0c3ee89f513f22b9c95595948fbb3d0c17395e71c3e0b0415a889925563b543ee92eb028e4df23f2d0d5138221cc4d089bb09de26fa3d0c08f0732195e83c9092860307ac06283010cae278ca24858323dd195e39483fb0f4225bc46d88d70cae579c70f820106a62fe41d88d510e9e29c47c28a7886031e8414881030db20df410783011dce20143d9864d090a339a1beca4512de278c1be95f88f433d0c57387fb2bd915e620c8ec8847f166c2bc41eba58a08fc0f593050f42512ca2495812126168c85888248fbb2834507844f14291e863d0922b2bde0e4c8ee47db836e57723d0c9e32bde195e7528f6d0cae1bf61c1896e8caf3d0ca4395f08bd74cec0cc41eb847e4b1406286d9081e1d5c8f39305298a1ad435d85eb0cae4e640f58ea51eda1d2c9e785a31f26559c76a837b071d07ae0f591d905aa58220f5d2c516962d34b048b131c92092c89685d303d64baa32bd5891d4a0e6ca6294791c3e566c96486bb0d323d0c57392eb2b7257a44f6813d286e27da2f5c40f298a1aec98290cd16962d345128a4514d2032c67b9007104e387c1498e490752080c1258e7302020d0c02e806100fa3a942cb82350e7e07649a1423f936626744d5823f2bbe0b6c4c8423f9356267445788b3258a031436c8b4d081e195c4d0875705aa2c4c4cb8e490496093437e84bf1fbe26ec9cc894d06f63a9409f8d5f03d74c8caf241bd8386031408186d9082210fc3d091fb07ce06f42eb921b2bd227f44ec89f513fe255c2e787511f0a3cd44fc86790ba6492c4e341bd879a22c445689b3133a06f44e089bf13422c4c3ed87dd0b9e41fc724880711360ea44248e7326d61fb438286790cee19bc2f583030c6207ac10782071c3d031611f93df1ffa08fc9ef80c50732423c8498f391e86466c76a922b0ff50e3e52692f714950316062823f071e4f7c86a87e51262252c49a8f432b5213bc91247e5a1aa4b4476487e50372278a3f2d5e71c3e0b04b01438f847e4f7c06290d51366242c4d589c105e626444df85cf0fca2fb44d0838f07f655ba3f2c713211d08fe8fd80c5847e4f7c96280c51ffa103a062c23f1286031467b87e501f9250e485899d05c226aa11fc23f07ce0e3421d423f96962d34221921b072e578446485a72bce4ad2062c23f019603144a187e58d76531211fc6d9125a4be4a6241c3969a575c12a823f020632443f28291048a449c98a8e490c4e029c0e187f91f0202dc0158033005a00dc6af8be51daa403492a849d1d5256823f2c23f0fca57649668391289648ac67347e5847e5764b0392c5081e58143ab95d92aca4b3408195d7033e4bacb0485d3162639243f29082aacb56ec53047e599221f94ab2828f1dbe4a64852c5012149582651281b724560e644b15605abb258149665607937a267417189aaac0b33dc0cf812d025216e42e9809300fa413c29e92b31daa387c14e95fea59b4b344f18a7705be2892aecd5d71922040c92f843f033e0fb41f385d312d64854a998e1f2b3655943f28edf1baa0a3c298821125da27e4acad59513d9559626384c91daa495477648259daa4cf40db87fb94c21fde538844f14b51ab60db89628caf26444ce8b4b169a)) (q (ReplayFast.packedGroup 6 0x3162948d5b114e12c8639290830e8a41643218b20a3fb16ac1cd519f8c66088a89ac6350c2a191c89a919ea3c30814103801723c1477e9bc820c9c472a2c3cb8a8c8447185411191df1c452e0e5d982ab170547e6aba93dea3931ca41ac874a969f28945a78a38a38b0aa45d350e18a9647223c7c5c30bbe47f43c78581254142de3fb844f2b6141ce23e853e8d870af436150078d8242dc8fc88f29fdf567c53041d58e3607527f2c24b208539ce091907296d32da410882191b992da66bf82211c2d201e0e38806935b55744d6447b8bf218e4a15410f821e11ec06294b710da4b3490a8b691ef9390672082931c2922c61cc93de821f11ec08780c51162401c66c879925ce49ac8904cd9a42a1e625b4c6e70dd63b8223dd0e708f51df67dd87448b2349bca6c447b8b2211ec06288b10e021df429d8b6900820664998874502fe4e8a5b4c10f018a22c4803847b0b221df409486bb0e4a1af42ef80ab033244740cf9331020216dc6a687448efb45f48e294d88b23486c08780c51162401c23d87010d6a1aec35e86d90b22040c29d8f930efa2da443c82312a0a21cc21782550ff63fba5b4c10f018a22c4803847b0d7a1aec380859102521df633281270ef9164608780c5116211ec0e386bb27321c9435e932322fa53647b6862b1ff6505438d907d226206b49ef447b821e0314803866511621b6423d8701243639cc66c848521c214bc2d38e631fca1b5c15f830716d218ac3a18591094e5304a794b69860e078c026804104aa25847f7891b16d23d241bc8bde9fcb169ca758049252139ce332843f0a664c548904cd9a4361c0480386d90a7e45ac221838d072e398c04f89611ce6246a23dc0c5200e22c4087870127a64bec5fc847b060e14bc8dc85a70cca3f9494886d7057a54f420d893519b2278a948c5a727b20104a754fe58cca0afc30c93d90dad11eea368bf90b4e14bc33281c708f63f9431680491d523f0c7cb87430f8e4bc27f2d46d0cca071c7f286d7057a54f420d893512c208c4a828f6d03b23f0a7f2c5a727b208c49bc447b8cca0afca688fe50dae059c94885e10c7211ec83e553d9d823b142658c829fdf54f47664e739e9239cc7f78ba70bd22f727f2c2bf1fc94f4e062810f0e024f4c2998bf90d3206640cf813d0ba610bcaabca5b14e250dc534553d99d617a470953d38e0214fc8b5842f126a04449e9552d990a04246755527a7324f7a867c93514e2296c29290ceaa1f3fec3a154458bc25112a75d26f1fed521e050842f126a0b5c512546d91f623dc3cb88daa86310bc49a53f3a08606ca9f6c1b127bd4f6e31c86d6a7a7046460653a3813a4d3600c8876a68302ac0d581008efb09e42ef81c7040602ac3be8199033e44740ec82370b6e04047ed8d4ca647417c07e5315857a4be266cd3150212336298acc890432312a66cccef0432334214bc29719b20a4c66852f98bda1b5a14bc2972a1d048e0918117190d4b9e15e843e920f241c5ed811317054796119863d279d46e6332863d2b5d46c602091e4a17b46c442e506982d60daa5fcd3a314c1030640180bd8f5a000e05e8003018128fe8348e6e8ebb1ca41cd410f818a2fe43ae92e700821be4803810f25f242f489084430bda18b4315819911c60e341cb933b203e469c04e820b0e86164439284a1024e268c1228a3d947e28f285ec04123721e647fd90bd0e4a05fc9538d510e864c3680f91a6a5f34b9c02086f925f2110c7fd8397060e025c471901f03314be602091b90f3242f4392817f254e354497bd01f012d4b9e11886f9088608c48dcd2bb0f311d760628bf923721be408791210c5627ec3ae8aa8a37348548dc52bba1061c943a992baa59700b403a52c5991a0a7c62551b9818a1be48dc52bb8e961d142d19380a56b10248fe52b38afe1604865c643219547be3cc91dd8eae420a4a1c0ab128546e63cc919ba8f6420a4d1c9a31c360a746795121a54e066285ec7992596420a839cb71023a001a803c28b277602827f7d43116e13fae08b8be09f73045c6454ee58e8a420c39287532575392604d809f0b56502a3aec75d1c9208a4772475d9c921d747d3c2291dc13df62178a769edf27145184f498452085c70b4f3f8afe1d0a4f7c06d13dd3ce608f824197662f845d3829305fa201440089c51f1a0902777cb0d053e3e9a739cb83045233ba724cbdf0eba2f8a112ce4917ba089474e4e498452089c5e44961823e25826afd52705320a5c6794ce79c860a647714bf9916203125a6c2b5087d2c8e5918b9704523732591c221043e2f72589c1251db12936117844294630a7c8dc49a3853e0a94668496b889254f24a9c48508d5178e24685e292870adc98649078246043467648b1a6f60a3c05048ad885e0792087c6e70dc23ba2068c10d05fd013e027810f01a1031687380c4913304242f4482584322c8a403c62b16f11f9612a8f7883d701540f547dd82fe365205cc02d014a02e49e247d3a69a4e823d0c2c322751df631e86650a02209c30f86d68cdf185431a87e710d221ac05f87e103ea000479845e38062184ca54912123790d861b085968af351b496d94a888a709547a8438f8c4e197c1408694834702940d1437d806e047426390bd0181068e08581a286f300dc13a84cb0bc6114a180c045033107be12a927c83db0294559805327a5) (q (ReplayFast.packedGroup 6 0x1a542608e1b1b4a424c7a8846f12c24374482813f1a4e355c5c5921d1aa5015e08781a10de6303436c8b691dde08cc11a83991e922d3c14b81cb1fa2095434386892b1a33447c7812d20e6015a7c7cbf9169e043c0d086f30cb21b5c3058f3925222b5c86d844f1c46169c7c750db853a384a839c5b5033d015e087863b03961bcc606958d20e6174c87092f100ae092c920507388f6169c98481989fa3043c0d086f3025a3d24a434f9fa522388c85b9211190a384c766952d03d93d260d08b25057a043c3798eef025a08cc1cc93ec8d572da4355917e9e73168c38d8742981b112422595989347268c6064eef96d23692738c22317bb003c9cf41a1a3360682120c65f03963f6c84b4223a1aa3daa0d0c10f0482088c0d086548447088c6a48b690342506a4d1c113190d1aae5ee8dd284471e640d0c6ff0482043c11182810c4e197c34a84db0502189c23781a085530464af34223821e090411186850d12028437f85390a6a14ac26984db159a170c1548235046609e432f81cb1f860e643378f6b25c20b448d78fd121ee164c321466f802e436a154c10f04461a2437f852b04f214d429c8b690d0a090432f81cb1b4a246c7e1939b013e0aa2111c2410dfe088c11a82331ce219bc09389a3072a09145a7466f9ce2095411182330dfe1b641ca83990cde10bc08c89348cdf4b143378b4f090a4f7c217853f01ea1aaa738c223046608d45b486ff0db2043c120865f01421a5431286231ce214ec093917f1ba62f741ca8bf91c46238c85b826d1b9139c608782410cbe1a543118223046a5604a6b908f0cbe1a5431186250be617c40e58e7101563dac15d8199033e3ccc7f34e718332238c01f910323f12f7662595291819088e5b486ff0db2369479c8bdd0bae14cc29d82230886497c6adc03f269a1f72111cb6912ae090412a8da5044604a4055843f0576274488d91e9020205c400c88771ab52f760878f390d0e090412a8b691b4a104437f86d90cbe072c48d8bdd08860e5c905809f2b1a169c73887430c161c6caeb466f96d2312c61b8c89258a19ba5eecb691e92088c08b8eef1895088e5cb8ba704462f7279ccb691b4a043c120865f0d2a189431195d9072e10fc0cc88e3220625da738c643093241ca58bcb171819380e01182671f864e6a57ac4fb22b92b2e08e810919d91aae6468c4b0d5639c4606496b825a066402a8d948d57312c1088c368b872bd41368aca8247170c08e812317b50aa6154843e8b87048c5b842a98cbe25dc055896084832c94120896b2a26391a120c96b0822043c592862705523ce43b985df0b86420c2dd959704aa386c7f58e030482045c3554f39855225ac70d8f8728350aa60878b2512d61b6420882a902063ce412a8e02855325ac7c38e1b12363e7c15489d09e733e1c8b6496b821e2c943138f3912d61e648ea8725164208c47724b21808256824b5cb251e7201040878627038e47d4392896b26064acc5908231139925ae84185c50e4a170c020859104624e6459094e920c225aa8facb251e72043c96595e900aa51b402081c7238a08c48fa958d1eda424c83051f584624c528e2c0410c4e071c0f091a72b1a273279cc10f164a3ce431387990e4a448687391f49e73471412a8f390206448279cd1c504aa386c36c842f1e7224d2965c297059a2d3a8e2c10f2bca2c92890cfeb085e380a7f5c6e10dd63b8a701ce1b1c06566a70dd2cb1c353d267f58c8c8557323462c82ab1819391e5928c8f021d386e7a48ba69c070c0c1208805138a380c70d8e471dc60a4c42e4c8f8c4e448260fcc1f190a15546474e03957a380a154c2a9022e4712355cc8d189631643558b70abdf45b408755ed8d0657ae7ed947b0f1157a609386feab37566c62555e7823e2dc2af2c62708de06626adcd27053e356aaf0ca5b0a2e29a2865cfdb219535261ca8232947b28f46a48a3aabbf004c012814e9e7f3cfc32155dd8f2e25227cfc2cb07d63e7c46455d98c461d12aebc19925ef00fc97b55bb9296251c3ca8948a3ab01548ea829725c556e63cd89488eeb18f415c8774ab630f9c38755af87ce0832ad4c61f104d398e7318774a77f18f49df90d6ab43469c4e6467f9ffa41c4106467d8e02186437c45e58cfa179433f44dd853e1374586559f92ee10faacdd2c509ba2dc45868c8cab2b12142a2558980ae3cf2abec04124dd4b2e10c821717b93f8691a8fe0a1db01449654f79809a3de42f790ecaadf168c2d38f90875b16ec1d650658b764192510ca2103d229022c8c5df00821644724541ba83627eaa75d4eb11dd554eab789fa911f169ca11888f2aa5506ea0d89feaab7556c522556f93c61e6c4fe55678baa491a731c61f1cc555963a585a7013d55767f3819e9f57261c3ca89888c0b18142258fab12d554f6902871e90f7511443d54eb91ae1e6c47a4a83865e3b72294c5291505536602f94d09c47388c52d47d3891a1f4a8e2cbb3238a2f82590c1c71641243e2f093de91ff161c9c848339066243c47f54c19dc60aac6774b8397062f82a15d42b1d9a123c5ec542b8912122c5ee4cd1981a334467791351989088e89a863504462dc29ecc17f235136964fe89e30f2e27fa68acd391b4a0c5c68a4d39862a0cb469c53d3826a05ec0a753a3840e08142f6800d03c14c563a2910903310aa66468c4b0552) (ReplayFast.packedGroup 6 0x1e820d0d5bf14e50306117812880af030402b81a105921aec35e868b052e2c94ab5810f03420b2414b8b690182015c37985090dde0eac9e592632a4d0eae0d0810f05920a5c5b48b250de614240e5868b0182015c8a386b50d7a1b6432c82550d0e1a2492e83ab1fb624b47ba8f3919a22b5c7c388ad21b50a5e34580c10592015c08781a10de6451c32c81c70c4e50547ed854f0b22043c0d082c900ae03040e386f3228e189c14b868b046219647ed89a2852f043c0d082c90de6142414b80568d170b2408781a10de6048c70d868b046a1bbe060891a8d17043c0d082c90de6015c35e81c70cb2451c3138fdb01821aec991868a8d9321dc0cc468b80ae0684164810f0de6048c14bc0c10d7a1a2c4968e71052d1a2e140829712590306364805703420b2435d86bd0d16015406086ef1649030636480c129ea043a456c1a31895030602b81a105921aec35e868b018208d4592807d0ddf02ac88e81008183380c081810f0d92024c044927d0342043c164828104aa10bc02b86f3041e1aec36c86ef1c82578406046ef83420b2421780570d7a2892364c2c9021e0684355c6f302611a2e164810f0342134e379812c875733b476b85e91c290b2670182c90756554a206c9472b7224d2164c0570e4a068408782c909a61034377868b128e048c4d18231164a02ac7a4468b9c06134c37780570e4a1a2c11a823300d2024c04783710722417caad89ad085e439c0cc887302ae298c52e8a7312e204f462b468b89a6380c08781a100ae0b2420686590c4e1a3c34681d70d161b444b5877c8d171c94a7586c7200e12cc8248f391cbd1036365840c89a70b2402b810f03421964280840d0da24a6426d819e881b1b2416382bf1a922c92164c2c90a1210343778946881b04b4164c057021e068432c88ad05921a3c8268627161657646ab8b250732150c33786cb1ed50b26456810f00ae380caa584d309b61c9410781a104aa1a2c16492e3052e3dd4140840d1f1e150c2d388ff18b21aac3758947021233427c7d4eb0d8e401a206c54f0ea631643c542c9915a015c701872503421b0c164840d21264f7a456c057021e068432c88ad0d261a3c29685ed296e1b42456d41f0252024c12a81031c06083c02b810f03421964346853d0c1a189c36592e31eea3e3c6bf8c4b006a1bac4564f8f9eea3e1e375829d19a13dd670b829d19dd1b0e365827903961b0a7a4d05f25593bbe5448a950a2e2a72765c041026131662ef92e08183316406083029d871f740cc4e738c4e1a32701c86d00ad355e39295629a9319640e38627227535160e581b11fca35124d1c2330e9646a402085a720c1015e02b921513452c5e96889aa95973b5c5ed848d1d95015e02b8acb28351bbe3778b1687570eac0874b178dd63b5a565c10f1596189c58b4acb80ae2da4a0d49d5813e3ae42d380430941268e02b87988757323c5b4405780ae486c1d5496b846204c2355cc4b0536320a284cacb13450eae08786ab0d12015c0d086f313aa35242eb81311aae4f44098843f058e470c02a8507021e446c1d581010a1204c47ef896b15ae437a6a4c10f03421aac4ea868700ae1bcc9e88b171236048c6a48d57a7f62c926a4c055057e03dea3880f6962f2da470d89f58082078a4eac10f0d561a1c0d086f3181a275414081e3001e004402091491c36258448d49d5821e1aac12a80570822068437986d916d20a1c66889d513ea4b9c18189d1100a0a747ba8d7f2426385a4eacb6919a204244d146ab821e2754a8486aa93eb312c58b8c888d57015c6a4810f03421bcc050910d040604b40d0810f16d2028488682030396275402b86d90cb2246c35586851c06567a355cb6901421a544fa8623016a1aaa4eac0571f0e27525c5ce4304b632224eac10f034219644ea86270d2a1bcc7398e1b262e246a4eac10f0342386c05086f3046a443409182030256246a02bc10f0342015c4ea8b8b0d0e1a24a368b4f17f2355c02a8ec3038e0a048e2958d04623db43a5919d1c46168c85b8e13052638fa761c057021e06844ea8b8b1aae01543448bf90a0e51b434382550de61b6432c8b691b4a0a1c94f80ab2b1a3b0c0448093227a0f0ca2b8e230aa23bbc85b85a31e725114a91860a9ddf32147098dc9226a3b32761c05517f22d3ca36810f29a246243058f3915ae50c41709583219d355e3798e1b1b4a08d4739813128612e2e02b810f0342080c5c581a113aa043c3798131290d3166625829318b1275602b810f03420b1c15f86bf04f227543438d5700aa3b0c0e391c516f256341188f390e8a4cdc1d74ec380ae068415f8b249aaf043c4ea868917f21a1c0d086bf04f2015c16386f30d32386c6d2823503ae08dc8b4839916f2563479c82a7252212946ab841b12de04fcaab49d58342015c15f810f13aa2e2ea848b2493ab068435f827900ae0b1c08786f30cb2386c5c581c70c4e2de47e18f391b4a4a44849846f1ce604c449a8905083627526abcec31906131c7604d2797b23b342478eca9717386c11a8da480af043c0d086f30cb2303402b81c70c4e2e2c1408689052e2fe47e18b4f16f23ce483e8d270b4e3db4a8784a49a4f388c7cf90b719d52e2e0878057034219645c58b4f052e094c007927c9717043c02b95090342043c02b81c70cb21bcc60686271f862de479c92910522)))) (q (q (ReplayFast.packedGroup 6 0x1c1442a40c9821e015c060835f019208bc02f822306c2168c2d385810cfe08b4221820f164a527c3448ad70552211c4a1905f05923a646e4832d1aa50aa60608057021e2c94a4f82550db2072408181270dfe10bcad4859128da1102064c35f0446015c90a82a904560e4406482aa85931e845fc42ab80ae030441386ff00be083431f86410bf617b436c81c9021e2c94a6294d9293e46ac295852f04aa2fe4155900d03310aae7118b2501560aac85b854b0b4621ec920804a8193043c02b80c104460d7c154822b0722209c37f805f041a17dc2f692150db214e429d869504aa53145fc80c91c460b241554361a892477a154c361242a0aa4a1843aba8562b2a1b0c10f00ae03041af823907e6576490a86d90446083c02f81c902060d8437f93030a7214ec8ce842f0dde0eac1f786950b4617dca24820c87e70a04a4f43efabb20eac34a85f70a5a1fdc5fc43ababb23b94220436180ae03041b0810e86bf088c02b810f06be08bc221879907de47721afc22300ae030402f810f06be0e541c8820d0bda18fc890879886bf0d7c22182a908190d7e1af877d021e015c06081c906c23fac479852c86c342fc098435f88861e62111c0c100ae0adc1b0805701820adc284805701820b04111835f055248a449a422380ae088c060435f80ae030415b835f06c308b4592435f80ae030416082c51786088c08182b7041e0d7c7f582390f321bfc29c853b17f23e4c91486ef10e61fda1afc05701820adc2844223858210fa060c3f300ae088c1d5836115d218fc320863d00b2276c0608ffd1642027c2d38b250c3e47243a58da5169e2b64561835e87e7015c11183ab06c20304574863f00b2276c1c6867f2ac90d861118057045a2c94087805701820eac111836107e61d5421d8059045e19fcaec81c90cbe29cc7e190630cde1d2c7b585a3212e1a249488b4f1c462fe42278ceb054a3b4221dc22f08760164117877d2b5d0fce08783610de6015c11183ab045a08bc8f29059164a187c8dc87030a190d8608780570756088c1f7836123dd0fbe117822d0cb218f48f2861f0d9d0d861118a4d00ad0a5e2f687aa8447088c08780c107560a5c4b0891b125a357c47f8b228447015c1d58297239e030408782230de63ff448383ef06c2102c9ef43ef871a089448d422387560a5c02b863d041200748e7810f0cb2072436886cf0d16088c1f94361821e1bcc60680570c7a19641d580c1111e521c71180570392043c344958d24ba2fe479c90b725da349a1afc35f06c10eae0608057021e0eac4b5805912e21d544d68a5d238a0fbc6d28af7134601647fe85ab041617b49bc8ff7275622b24d1c05701820eac4b5805913452bde5a1822115ed29ceaec8fc31ed9297602b80c1075625ac4d683ef0f3126b64b8805917861c9415a8b211649268e04b803f033125c602c82b923ae3ff48d88b2487df015c4b5805907560fbc105863f164225c24b5c3ab0182043c4b0891b191e2c8a1d5c10f00ae0724060829707561d541178a4d2bb208b4592865f056a3f0c84993ec875708b41d547a1a16e388a14bc961242a0a5a345c0c112c2103214bc0c1286106ce0d993de84470e34aec40c192d60a5c0608057021e088c37f85390d161e844d18b250c3e47824d1c62727461a5432d92d4844725ac14b87550182015c0e4810f0d164b5c3d082230f1a0ad459281e1001a010410590dd0f5717dc34a42238bda189c1058b25002e088a3d0c96b052e015c08786870eaa0724af6868b8f4225ac14b80c100ae043c34587ab0dfe14ec6d2916d13451eae34587a112d60a5c06080571b4a1bfc29d87ab13472c8c02c8ec28f57043c02b80c1052e1d544b581c92b1a04a402c8b208d1725ac14b80c1021e1eac37f85392bde2c9432f868a8f571e844b582970eaa030402b81c9021e1a246d28bf92b1a3db471191a9044a1d2c8bb94570b4642dc3d54971969a2c924b5c29723ba1e843cc48ad80b216aca0447a18f42110c06088ad00ad23fe32f82810c4e55b2456c38d2a651e8602b8b4d0f411eae76682211b911e860608e468857323c59242978182015c087863d052e1bcc0958ae9057253d4592429780ae0304269810f0cb22c94313842b0f421eac14b87988f5718f43688ae926b91e8626995691649134e31e82b91cc510ae02b80c1021e196421f863d28f20b0c3d542c990e642da155ced11b923b348cf8bd881830aac060805685570aac05084d30592015c087842b045a443437f865f0a721a2eaec86948857043c16484d30556028436c820f020604ac86e853b04723e4c3138f711abe2e2c377868b08561ed4309864d0c8e12343198be08ddf1bbc64242ab89a60b248f586d9041e040c02b81c9021e095434386830d120aac116809328ae110c21785912bd611063448bf92b1a11043fb4591990a37242c88ecc85570b2408784d30d12095436c820f020608e414082ab08561a2e7508c79157a38e2155c6d9041e040c592812b0a763e4c181880510021ecc3dd8f8d05562e0c34586ef0c2612348de93c519e51bbe7688abd1c7d1a2ea608e4289a70b24269810e8b2300d489242c980ae03041648cd9021e5764772452dabb23efa164ccd900ae043c06082c88a1308ac59243ab85722c92164c63d0cb257648c682970da214b425990590a190a5e31e81c90d96) (ReplayFast.packedGroup 6 0x220c5178a37147a1642441c88307960f148f6907f1136227432788191dca0b944c289fb152a455c4d68aa317f62a22772c7211fe13b3648595bb128e16444a04e81878a4eb47318aab12960b9451d4d4987963522738c3eb087135261f58d489a4f0f2c1e288c6935b523c693809520fa44c2086c9ad021a045c6094e63878a0f2c9134e5f87960f149f84e47969a4f3a721d5490e953906042928298633d5401483b1061e30c271fc08128c5385638c912a9abf075438e958e9a930f1421c4bafa51a29424f7c3c52759272e3a28ba52afa361a23ac5a708e9220e44183dd07be2672441d2b113812076943936e9037272c3a24817872e20464f789868fbb015c77347c38ec2300a10fc0470eed0846108821f2b99081e10392a10bda1c9c9c84211974608445d7443f9c0e165a1f7d54f26f90f1670a838d10220e341f7924b0ba617242dc925f078a439c1ca886d072e10fc1e687c312ae26444e889fd13b227e44ff81530bb6151c2ce81bf0ea21c84422889710a23a046a4877f08e227ec4fb869929051f0e3e1881d12991f0e80f9103027a0dc42ed87c302a61f7451c8a53152e2ab4552872123b6151c2ce88171036193c0e9885720a6156443f84711516113403494c28fbb54cc3ee8a3b143e28cc71f8845109e225c20f907f10fe28f4034807124e628b23eec1532a6604f41b887dd149e29542ce81bf108a213c44b841f1d0205dc528806900e249cc52547dd827a0dc444187511b421c848ed80570ebe1e5440b88190c9e22743bf8d490d32232454d8aa30a6651a43ee8130919316742ad4883954e06fc427841f10fe01a4038813102524ce454647c392d2261c4be89831312258c0ab88830e321d446d0881710323eac327889d130a43ec2ae8d490b3243ac22691f3130110fe1cb83c51fce10fc09b8f330f4621dc2f880451abd0fbe1ca83712446174c72083ed07ce0e5c3e188c9103a49a487e910524ea054c1f788829c83488c2e98395078a0dc47f3830510da0e341cb87c31192390440ec99d138226fc4d089bb23b620740df4e4182a649a487e91050e420f7c1a683ef902e193c0da83ee9c7f06fc51947c392ae241416e8962840b081c10285f90f8527be93489be923f27bc48f4e39a5e24df4022828690230fa41e2824522a6527491e87591e66204270ace1528e1386e6588765196d38561f583c50f463854a3d8f609c2b509c1ca83c50be206649538d5e9c07055c1ef8fc51fb9228e8ed83dd114641fa6d0c15720163f72185c08b00fe05ac014830b06dd164633885909b3f0c446da4d5f850e0a3c126868c8c0b09e407386049aa719643664b2780322c9a302c5f30c09272e998957d030d1b3e5a6820885ef0bdc17289ca8d4b17ec30086cf2a31002e352800a90a747c4a1b46a18a7a04c223ac727204d0566ad6949880171a84005815908ea214a6a4c72107ba50ca473d0ef105d1dde7c995b68857239c21594188cff14643bb44958b961252109c6d90cfd041610991348173041405c41ed821207b269cc25526692e0e2c38b82923309d448c4d27873253ea4bac51712e933ae8c78eee8a53040c2944ce7864e34e22f1c2290bc5336602e934089731d6c25c467b84ea19ea668c2b9277d323e3918f3898b308b48d84b8787264fe20eac72303a9222e2c3888a8e231994388402180422e1a5dac7272abd2c6e2048b1a9717086c8914b838af64e425b4c58d1e9d246698d891896c74ecca2a4b4d8e4e4fd2282c58b0a092d0e10795348f63086c3d84b25a216367a591c0f504f2422a590c75b2175015e3c9805695af14ec56b9318963f06dc4d94b158a6649ea500c3dd14012bde86394f895d318f437f4ad998ce09ec6d04ad78a76528a569c1b9128d2b2e2d5886295870b6417589ca94df168c3a14a5d8baa159c81a4a4d8376261a524c98703762522520d14b14e127c62ce8fa292eb113c2e5897493d742c43a249b5a062541a4b8c5cf12e126b658f8b7e93472fcc5bf84cb18091dbe3b79009037d25d6239888892e3113c2cd871921ea155a120c5cd048123fe47f81ac8bef17dc88b43e58e320f943b6496b8ce619e44da496180b20272483c247246123fe0cd816328ed21ee8b3894e908f211c00e9446908f511c337800d00360154aba47f7807e43e23b6c5cf20a6411c5d485af11261db23d5c37714811e864ba878f86ee29223aad0431fe51c162e6871916291bbe08f811102322d8a345c2b5056e06c233fca2314dd190605582b7167518fe5808ad28b23173c79a452d8232047c5b74509935e0f7c52345078a965742220c11916dd10ee473840528e610ae10181b087df06fc4a243e5827a4bf21b0c40329b50d7e3ab840511ce38ac28381b0855705848bd42a98b9e2fb2120c5cf152508962e695728227044c08e8b6283eb1d441f09192821f256c4f840c9891a3c0a062c057018903063d381f480af015c060810f01923844112836104fe47341f285ed0bf60aaca7a82410dfe049c59294d91ffa14bc04f42419c221e643478241050d089602b80c1019238441af822516463694a629552844b015c06080c91c220d848e682250f1e0d6495d4225821e015c06083f301920d841af8e11169e3694112939d05522ed21b0c0570182032408782b708550d7e02b80c101920aae22189eb087d0aa61148ce68447)) (q (ReplayFast.packedGroup 6 0x3de07b87d9115103de45280f70376236a22fc3eb22a503de07f80150be603dc1e38f970ed10d3607f80a1002a17cc7cb8d9c84bf3e5c12f40f781fe09e43008449004617cc00e86950d1e434422f87a301ee0d323ecc5f30fb203fc00a8f97088e460c1cb85ab1c8603fc30085f30f461a3c1e387688fb31f6445994ad11b51f66223918304f2177490088e511f6234c47588db09de23da3b4d37b0141175e9dd828b8516028222fc2790a561afca8c443b884e015a215c8d30e4223ea1a6c27922e214ac606428d851a097c050433b8ba61fd47bf42dfa25e2c8c0d840a18676265c16f91d9140e02844368a1a81430b7c4ae834d140a0ddc19d899723b2281c05083c72642286450785cf1e6a55443d191fb2436280c6d089c6869b0b7c19d845f132d0cee5c682df12ba28141a69017142a0cec50d8a1909de339c503433b943210ec16f895d069a405c50a813f0b3a28141bb85cd0e320cec20283b9085510ee3ec8925069a405c50a8a0505be257405083052036286450181bf108a225cae2843b14350d3616f895d140a0ddc0aa87d9124a3d6c46088c3014240141e685d71ee600a43b48a1b14321c8483f889b113a193c40c81bf069a2854182814520751da67d785d791861f6449288c1200a175c20282df12ba286c67384011cbd175e3ec892522ea284c46088c3200a06ac09693110a76283c5068405079a028450d8a190ea2464c2008a0285bf1f6449288c111860b7ca128f5f210a41ec0ae90ad141e283406180e5142a284ca1c84f085bf0b7c6a48a050bae265c1e390ad140e286450a83d106e613bc38c8a1b0e4a285ca5d8769080655443498ef90e7a3a9a50bc5d7143242b450a8d49140a0f1c50384ef1436280c50b89c727324b3a50bc5d7078e520216fc2df1a9228143ec8925118242b450a9321140e28642778a1b142e280c967939905b6271a50bd02502821754a0888378d4a04a216fc7d9124a2304461809100f6023c85689c7106e17548128be9299614e450b82df26c2280a41bc7d9124a024450690ad142a166c04780691a9228142eb8a0f089e0f1c5038a1909de1c6450d8e650eae212c41b932917f62efa6a4c5d70fb2249446088c302c222ec4118729072642b40348091010e01ec09e8141142a28345f4859b1a92283c2279053109620dc9948a1321220da49184d499182230c3ec892502c242b445d8091104601ec5f485ab07261ca49c485d7096e219c09383690161175e0cc8149142a05040a3813d0fb2249446088c30b56175c0b088bb0e5201a4048819f141a16d42db85d50b36165c5078471089e414c4258837092614547ff90910259175e4cb8199029228540a387d9124a28146a4817f0122067c0478a0d0b9217544e38a19141e48ec1ba844f1d320ef42eb8a069a93265c5028199029228540a0819f21ce28642e487190bae281c1e883bd09de398c50d8d492186217c76345d79432439c05085d710da554479a8a1a9cc702841b983bd1d4a0e6499d93b69a93352450d886d08061e7472fd2cf140d352650c80a109de3cd450387a32aa1349e85e86488fb3349c4ae87d91a92281473183e907da280c50d8a190e423f344cb9157142a0f1c05085cd1fba3cd444e88191fe2271c90d8e5e9cc73f344cb9157142a0f1c0508a190b9a21b41cb8a1b087a3cd43d18e5fa1ce55426a4cd2712ba4fdc3ecca070fb2349c4ae93ef2172280a693c10327c20f1c6938a1b07da06d421589969a4f517c673c3c701420fc41f591292752286441785d30baa1d446158a151106239ca5e955097f7569c5094bbfa48a285a3ecc1b9132d117e4ae946707ce0e347e943e388be0f8c3ec46e18dc21eba24ec497093a165a594c1cb21c927be9e38f290dda3c7a490cf270dba3ca23d7cf130dc61ba479146e18dbe1bb478c469d8dc21b9c79145b196522c221e2c5a507891646055819087df3d4498943cb9ea23ec21b2c3a319a20d92087c10f12410f160a592f2835308241b640ff9a4e0f2c1e28e710b22497c09e83c508861e7c3c994c724964c847ea83ef0ba603fc4df8a971552261c5568a3914a62a947b4889b113a227c32788191086414c8ed92491516568c4fe40ffa496174c2e483ef078a3f5499094c708720f34221879f0f261ebc07f869d1136193c0d481bf149e26ecaaa8aa2835306fc54940ff8b22492c2e983c51faa4c8454c8aab13822954553867102a606fc4418845109e16c407f841f0352486443f47af92fa25344c489852aaa25a21f7c5912496174c2dc9321078a531c94f84430f3e497c9e185ab0f5e0504abc83ef17d227bc9e880db135a14f25d7c71b1ded2dde0088027026e41a2352c0e7227d0fbe94f86a5026200a4047824b07dd27be8b889ef00511a763a8907f0ef6294434e8a1e89ff04a409884ff0201041e0838b768a5314a449e95f5128d2a2669b8ce706520c4c6884a3d977e0c6c5ca45298a522a242928a9493df092c05845918b220f147ea48c787ba4692441c719027e4ed22c8c59113de24c41e583c5118e2eba2c8c3c5275a16441e583c5118e2aa44a482e5147116466a483cb078a231c1e293ad1cc6507c51e8ecd0b2206d44414a3d8b2205bc73191048b230f2c1e28591118e397c7e6928b130916461e583c5118e0f149d68e811cc6507c76685911107267417289bc8b23) (q (ReplayFast.packedGroup 6 0xfa44d648aba9da09d445549ad872e3f4a1a1c3971fa60e5c22180ff014210cc0a481470b56368452890e70d26545c9bd85d71a1e441c23783a91c7e26b42f685450a52083474283190686389a6d0c5ab0e52439c34995c726f535e64de8d5f8fd21e926a5c013142535263a883bd272d351628d91a50aea5382699cb2f0e9134b614d91b29a4709cc6544c1f983e09c41398c9b195e1554613426784ce2fea68ad1d70df1307e60f82751ab23b3c2aa8eea8d93007c3644d1180ae3bb2687cf7901ed15a6190826f0ad1342668b8d11068e3432673c70f0df10db6394816b06d9005600a94de8677005419d4b29802a2ca2618c015186131ce00a8d5e933f00544cf40f1802a03c2185c01506152b5e00a8ad698bb00548654a73802a29ca624c0151a89303600a944497f70054aba4be9802a4fca5f3c01526912efe00a958c97570054abb488b802a222a5b4c01526852cf600a93e8965f00547e14b2b802a2da2388c0150e211e3600a878c9637005458d4b05802a3d32581c01524b92c0600a913c95ff00549af4afd802a40ba57dc01521212bbe00a942e95db0054a124ad9802a410a56ac01521292b1600a93a4958300549d746d5802a1b52544c0152695118600a8460950700549404a1b802a49020b5c01502d5286600a9004942f00547e74a15802a4212443c015110d284e00a8be88feb00543fa4a0f802a3f6a506c0151ea9281e00a8f568c1700543054029802a00a22e8c0150a7217442a59074940b3fb49ab826315b1280e29d85330a722a2c54f823f152d110e1cb83c703320f1c221814127864c8407f80a10f4616ac349957926f6175cae482792885271e07f85ea93871e1c935412f825e474c14b86fa936f2ac40314997802a05fc7f04769851e1da24b5c96b1506372a4b5c327065637ca4a8c95106ea0dfc1c18966804300542ea802092bb00542c7858900ba3d8c014492594b629a428e8a76865f188c9c64315862a2bc459e832316550c5618a8aef16090c5618a832f165d246612d8ac091f74a4c7e548f78b561d22474d12f171a0c44a3948d1929e2c943038331065e3ccc46888e891e723cc63f832318d123ce18a832f18e91d56584826d15a91a3e00a87548b634c94283868f0cbe16c2475cd91129e0c5418b94d491d33ccc1888d2d1a660044197927d1a1d239614b83a1084923862ea829691bb44bc1ce903a886f10dc1cd48db802a17fc009936f2482231a46bc43108661df41f393ce91a72b141368aec91a3096c60a47d992d61f62466c25d11960c5c48c48cb84ea31523d8c48d0f61230e461920e9167483c46083171165231e2ff953c915f22bc4638e61064a3aea463c8af06620c5c74848c391820c64657825b1cad2306639825b1c6922fe08c848d05361ec245bc31718e522cea7e8d30915f35d46a183191a9522462d188909157376c13694ec8ad345bc1368c72892f168c9028569092e4382454c26d245d229e2da819a914b3e845818ac090db2bec57e85c690af2c0455f47d9938619d44db477f84da1dfc13795c28eff09bc65746919d7e368ca7b8c7f064630d2304cdab1be60c646dd4607aa62364203cd5d300f2181c29089408c0f01e4547460196c62ae22f9c2751891135691b8c5c890f419c271444b802a3d6c7b9924085130a2405043d3a83e0282009c0130423006c0e581cd0eae479c1db84030792232c16a80a08037112c46b40138896121c46b88f900360f4c81288f50ea2112c46b879711be004c27782a911d21c4ca4840138896235c47a83bd0c0e071c00981c90bea0734468860107221ca438f93ab0e7a1cfc45b85d324064b9410889950ad20d6c24e43d387b20f4c4578b8d11a1006e2f980270896235c47c88f50f2e121c30181cb038e004c0e485f5003609546ce8af70d2a1cf426a88b710c205fc04e85652bbd13560e581c71b3a17cc0cb844b11ae07241c88399046a234445395df297e0f4c0db88e3294222bc26a83a10bc2171a302cbab1af2348a300d137114e3e14a4888e88bf72a2468a44878be6009c22588d705ce121a154c3bd055117ce0e581c7253e44340504487838e072411988b688970f1c07f80a10396071c88644498e42231a223c5ed22c510ae91f80a0869b00541cc808f0b56421c71f9347025109e600a81cb21b103de8b685d6804f0f24050401da5d6028200ac01d002a236a011c7252155005600a83c901420bbc1a64015802a03dc21592212935005607b8015244210ac47988e10ce223da00ac015003a097c46d4015804606641478015004e17cc953839910ed097e21184291d3d008e00e80f7244210ac13c80150896180401386090892008c12f82530c0a1a9428988bf0f4a1e6415e8eed1a12446477d8413034e22aa12fc0a1002a17cc12f434d885623ca00ec42b01ee488430085f301fe1a4413c80150896009c3048023003a0d3412990550d4a531c1e38129072a3b0a215c42b11b603dc91086010be603fca888695069910ae07b920711ba03dc86688fb10da1044224827901ee188446683d70bb2112413c80f70c4223349818699219a410429985dd088e009c01185fb003a22a44599201230648843ec88d30856083420788eb11c2055c3bf8547089e166c4508e211de6215c0f4848715fe2f9a436c44904f203dc31090cd208247fa3ecc75111ed) (ReplayFast.packedGroup 6 0x1754ab3868115131a1454443e395b20f8a677c1b104060394a6d870d11d1339e1de8da099cb0804305425584aa343a668c25519cd239612a88e491a3095446840a1a5d20282470c25511c104be12a812e88ab095422a40f784aa03da448c2551121180612a86008b6309542d8459184aa16421b2c25506c9241e48380a08adb09542b64b29965202821f7c25507dd0f2e12a83ca843f087c0504c3198620282639d5710141312663980a09883447c0504bbf9c7202825dad05101412d2e93c80a081ff03fc05041c384aa070a3bbc77701410a5e12a829691cf0954473450784aa141a43dc25510f52d2612a8cd0967f0954ad845eb84aa17aa59acc49014122f612a88bc897312e40504b03977e0282562c2552b2d2ae687480a0955709547b5466b8cd60282554c25529e52a8ea9f80a0953b0954a854a95aa8e028253bc2552a19297612a8f64946f0954a82487184aa21c2500c255217127ee12a8d0a937b2c0c050498584aa3eca4bbc2552675251e12a949e91e336c405048ef84aa2ae20efc25503bd23b612a897690ab09549b3482f958a02823d4d26501411e7e12a92c88cd30954334474da65a0282398c255220d1c5e12a904c8e2b449c050470f8e9a0282353c255259d1a8e12a92a28d2b492c050469384aa468a101c25504051a2612a90d68d0f09548b6468384aa450a333c2552211140e12a87a888df095423744fd84aa1c3a25dc2551eed10f612a866687f3095479b41d783ae02821fac2551f2d0a0614080a084930924050424d849a0282123c2470141013612a804c83c309540f043c98d0602821c6c68901410e2e12a869484a70954129428f851e02820ecc1d901410e2634380a0850f0a1c050419184aa0642122c2450141092e12580a0835f3e2c9b680a082730e2c4c281af14a204e407f8dc3137a0e3498e8aab07ce531c9908389146e1a4caa889fb07c20e0c753438b82720f1c09c81af14a20f9c1c58343087906be554813901fe028425d81af137a0f048738a952aa20f221f6c0571d4906be1f684bb035e251c09c80ff014223bc1fa82df033254ec8738045152a1a4caa8921f016a31021f6ca3709762aa409c80ff01420f0402b84fd07da26f41fc93c11b462a8a1f6c4bb027203fc0508aa90782015c1ed91571546173438c850307da3e74555450386863b2227ec1af1f8e12ec19f813901fe0fac7e481b12252059c473882f001e09e225dc3c7027106be09c83c7027203fc0508aa9078204e407f81af264255420d7c1af137a04e41e4932115290f2602b8aa9027203fc26086931a221e7c555926126d506be09c8aa901fe46548738a37152a1a4caa883c91a2206bc3cf8aaa879304e455480ff078202820d7c05714024daa09ccad301423884555923f14ee388455581391f5e26f40d785ab257106be7108aab155229dc1de81af14a20dcc09c8ad301420f247d789bd146e23b44788b3f09fa140c25d8a9d01963394679873d0d4e1a8c6778cf50e321c5c38a8aa310aa452c107839a897713f47108aab0bbe2aa453b83bd1efa06bc52883730e4a04e456980a107921cc42c2875711de11fc8a68b49166a2a8c7ef8f7f0976286a281c4fd1c422aac2ef8aa914ee0ef47be81af14a20dcc392813915a602841e487310eae398c3c3863b253a3a5c7ac873d0a063b1c7ef8e6089fb2cfc7108aab0bbe2aa453b83bd1efa06bc52883730e4a04e456980a107921cc42c28faf137a28dc3ab9097192233dc31d80cb14ba2a7454a954d09fa3bb42648ede967f388455585df155229dc1de8f7d035e29441b9872502722b4c05083c90e621614030914d167e03145a4ca77035e29441b98e2115562aa41de8e6315a602841e48a370e7a3a5c7078787053e3a8259fce211556177c5548a77077a3df40d78a5106e61c9409c8ad301420f24398858500c245343ab88ef166a2a8c7ef8f7f015a286a59aca77035e38845558aa9077a04e456980a107923ebc4de81b9128e1c640db8e1d130a5134ace4731a1c2165c5518b4b166a1c6439e8b48827329dc55483bd15a602841e480c515a602841e48e2115561d5c53b81af14a20dcc55483bd11de04e420289bd1c4e2614856815b02be2a8c975871902f6284c751824b24fd04e656980a10792388455587570b2616242c18725035e29447318a7706e62aa41de85df11de430c93c90ab1d2e04e439e83111d8e17c42fc870d0e3229745518fdf0676452c47184f914360e6c8068085284506be5548a77077a38845558ad301421d5c1ff83c9247e0ec451b81af137a0f54398816106aa26141c08e968e632b4c05083c91c422aac1ff8aa914ee0ef491f8a370c3e06bc4de83d5167e1d5c1d8830d253a4bbc39885df176a2ca47ac8a5d152a39c47ef850321c139c659f8aa30e323b1c314873b1d82404ca5541af9c4206bc5554e639c422aac56980a114ee0f3c91f8a369c431dcc3d28a771c422aa41de80c49c43009c569ca7715a626f473184011fea44647104ad394ee4ae453b8ad314ee23bc731834d1a71398e12a92cf14ed398638c8aa29cbf4eac9d993529c4338844c24e27836e29da710c1bb128d368e4de8da314ee2aac9f58a5109de2aa26d1caab1b463f344c24da381fe02842ce813f15521c641e082249b43173438c83d90ea24e4a1a1c343135b0f1c0cc43438686)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc8473b4b8b9a76345c1918d62967308a46de4b1d9dfe377c19c8d6494072e345014a11942237cc6d583251a3528465088e87064235aa529cdf51ada0c847444a1f8672351a508c323067234fa501d12f062103be83d80ef01d22e2a4ccc7930dfd249695a87988fb3283c9c2479f938257ec4a5477b932203644f1451d924a036409c86ad0a3a26c2356c9b901b229a2353c9b301b229822abc90b01b224d2230d22514e10f5606c899886d7363468683251af50d36a9c8a7083fb570406c87d88277199c0cd412f8f3a456a06cc12f01b205841c9872906d216ac01381fd07fe22ec09d894f082e52820fec0d9025e009c1c981610e520da42d581fd069a0dac58e804c86d70e4c4a7434d83fa0364097836b07260ee41bf89ff13fa11846d08fe913f107f620883d50f4a009c09780d902c20e4c394834d06d2208c1c985ab1f9607f40b08013032e05243338a131e96367437b936f29961152230c0d9294a04ba1eac12f1ffa03621b5c72908221e4c30f802721260b9c6d2434da6e20daa09dc041163a0fd2097c0d9025e1044013813b0f2655fcaad90d527321e7a09dc12f01b2294c01383b9027629540dc8931215a293c6d0813d210e0b9c4ec413b825e009c06c813b069a06e4498434d80260d34501413b825e009c16a8a1e81b303643c986ad0c3e4adc3cb930a81b3036409d426184c2493209dd5d5004e1ab41ea8291034a06dc81c898702761184310413b8b9a1c641dc83d91b421fb4508813d112a15c4812884d0aae4cf409d81f907224a921eac12f257e0f54353432d862e0cb473a93371bb50f569b292b7034a4b1c1dc81b71306258c4c381b90e3217343a889050fda284444688950ae2225c426935b0aae0b6c4c0895719e6412499e40d98d4e1ab406c83d907aa06dc230c98925b2258a06cc6ad0d4e069400981b7004e261c9b289890ea240e406c889b109244444be8d0f1671036635386ad130e4d944c481a520721d4401380130ef61a6406c896326b60b6c4c089570bba118429995a50c021bea06cd017004e004c06c92c302770b9c4ab40d981be03643528a1b02d604ea687d02526c24c4406f8a1a8d5b04bc95f46a78c42009a130c39110a9070e7da8625071504be09780268287050c014412f834a1044130812f27be0bbc0e19399027104be1308411025e06940dc93df129613bc856922484c304bc00982610d5a1a9c0db89890ee21e5c3a884ef1136260c424911105ce25f44ab902526c231ee8018a1a96730b544b14b378b461fd47bf46ad8c4252ec353c26105aa1ab2130c01304c2280c1a693990d4d280e3cf94bb1a710986208812f06e60f4419f81a5140613bc38c957b00260d341cc9087081e2ce459b8c7b032e3aac81986671c7609846db4a03802642b417382d513f20d34519412f825e18861778138825f055c09794bb155908fe3ce898c825f04bc0abc2d5147104be0dc8949036e1c840ab841100260bbc710812f0d7e261c54f823f26c24c4481280df142508fe54b8ae71a1e2a2a097c41105de38840db872102ae0cfc3108013130e42b41a68aa5140604bc06f80d91426409454b8ae7047e2a2a097d311025e0b32310c013130e2a7c1a6862100ca039c166c2cd073e0b42687d0ad047e2a92677c5330d7e1bfa24ec62927124eac24e4bb585821bba2e5d0ad26dd15662e687ec82e316742e584f1089e0e140b892c10ab12e2e509819a95db05342a58a1b17f6018460648ff91fe04a246bc40105bd118e0a6846290f7101488c8cee8f5f1afc92947078c4e248a370d2db21d9198e33282528cc31b8437287ae89c32cbc87040dd8a72037409644df8c86182a06ec5d501b912ee33286d681bb137c06e830711e1037626f80dd0022138429c84bb09c5138631381e10719037626f80d701ba14e40e38029009223c434384e289bf1c1c07280e301ae14e438086fb0f3a138436b863b0e4e137c2e0866108a6138a330c1c711e2075cab78c0c89bf14e45da845309bd138606b80dd0cc619842704707871a14e476581ee89c31784a4281c70052012427046838c2612345c54639877229845388a7914f625c452d44bd98ee30b41928cb6896b035ca92444b802600542e984331eb645d42f0819b0896160c25a83a11fbd12d60098a1b22ba12f42e9802708da0f2c6ce446da64a0e2a219cf5b0026178481284331436035c25b80b1074e3f7a219d02500262bb429c91750bc2440c988813101c600fc50c814f15b2154421984e30e0e12d437d87010f0e1b5c2f68639093a11b2219d02500262bb429c8131007e053c2a88a19079a43e4034931101c6030c88185d522ea0e34340868503de2aac219809311ae2e34a39887b0d06388c948859b0a8e1bfc36b85f90e3e2c9438c8aad153e261c52985d908e61f3e39081550f9e21fa43dd08d095a0e3455581ef0d0a004c2f08793111621ec39e8741164a30342388da30e322ab454f8a531a1e28e26d1caa71536293c5198d0f8e423f62685ca790e3229c2533ca6d0e32299a54acd9b04b630f243dc1ef279e391c2fc873b11a110ce1c690250a7204c401f801315da440c98880e31556286454a8433171a0e6c4a8887a952b40940098aed0a7204c47ad8d950d0a17542f083c7171a222ca6646838a722a543418af70d460fba67bc2e7004d33ce29980130966) (ReplayFast.packedGroup 6 0x1adc059428d83f207eca8f89bd03b20a3234bca0d0fc6182a323c5bb076917ce3a883bd2729179e009907b22062fea0fdc5f90bda07ea22cce41068311645ae87d4865b175c351910c851f23c47c8874c83e724cc4954187a37e061c3e18c08830f1d7c3b28c0482e704640928ca48277015413c41339e8e2c9c5ad411383ae0a3a01ccc11022600e205cc4b3151102ce23e873280e7199c3158731008202cc9d5813b0dce4e0438480b900e62e3c557864680e7199c0ef845301661b9c99b9381017205cc2ff807306e21cc4020800f02661c5c459839f04a63584800834114a208dc3448d70826702e437393810bfe4cdc059807306e2077c10787310082114c33386d9046e061c2608455026622cc6b38d6f022e1a4ca2e8cbe830f077c36c80b90166083c2298667030e359c3e98d6e830f077c36c80b90dce4e04384813b0c564eac10784530cce061c3e98ae30c8d061e05c86e727021c2409d862b2756199c572864682e7083c6a18d3d1a5a115436c84c10fa6350205cc6e7270217fc99b80b300e60dc40ef87310082003c33383170d2e05cc05c87170266230408b839f04a60cb4800841506e20f1c0c3890112ce446409480e7068a190470540b98cce077c22980b30dce4cdc9c08073062e1a5c0b9820f0db202e422a81331d1639fc08b8dc28173077c398804100e60dc411b86d908a602cc373933727020c5c34b87090bfe04ec107800f0c5613042f9825b0bce1a2434981f30172236c37b92891c851a5e34b86e788a6199c9024697827618ac9d580b30e62010499b9381178a2ad4384864791b6171a05cc31702e61b6426085f304b6045c2f389470c8e39f47418cdd091602e2323c7d300ee123c73d45f398e21f4c63645e79c661f4c71844579a5e096c61143099712096c5b2413b8b7204ea149c1131822001a0f9ce8b178a39fc74785e319bd04ce45b8c26816702cc0998731001e114c333862b03e6231c12941f38cce1cc400783a30cda01cc1b8868903be35c4020862b038e4dcc0fc82510c161f6438d8371078e07cc3c9818707720a4c4b4837312dd0a4e1bb8381270e1e3cae78a4283e719b40f8c6f9027102ce039862b119a199c3858453016504ce39881df00823e94039c1df041e1cc4020800f08a6199c3158e611c72398c46380b30e1604cc1cf825300e60a44902873d296e07c413a82930dca183c31a94590c8e01444348b7316da02fc1a381f2852732b461281c1192507c671c866708a639840ef822b1cc604cc1cf873d0e62003c31588c704a652dc902807304ea305c6298c4d0383106c948813f12dd04ce71c873d052501ce398800f0c56199c2298e63118e094c0ef8e390456391c1078041240a1cf4a5b8073175a31447128d291c5238bc08b848d0dd64a4409f807680e7077c71c83910e7a398c398800f0c56199c22988c704a652dc902839f07463984723804100e62fac5c78bc5180a0d1c20d9291027e259a059d205270101ce0e08731001e18ac3338453118e094c148839f0746077c723820f005601442f98d6f19523a2c7838ef5022e0d1c099844503e21fac3f7880d10561a5c3de8309016601cc2f3813f08ad17ce0288731001e18ac3338453118e094c1488e4703be083c015885d0fde1ef426a8c9b1ace045ca6444d590ba1fc442c87ef0f7a18d40288613091a192417880748527398c0ef8e390456391c1078731008200ac229829304ea096c71d811717710a4e63382930dce1352149cc6316f6326c6288ca90526123430986350dd6349a26ac25d0be613546308b6b236628043414c6798ce09746584e718b024d62731c1df072a38e61e38731001e391c9078e6103be010422986670c56231c12982370d26483c3458e389cc31cc40208667030e0e640ef48db88a61cc4007800d0c56236a089cc110225391e2298731001e003431588db027534b606788bd29724dba46dc5d511b60e2a62dc25d0be6135462d8c611a5a2daa71dc25b246e394c72c8e0517721bac3414e3982524f7a713c2311551388639488f689f313e4a164e0f840604b2619c8f3186537ce13688f29bbf0e9c7d04ddd90be43c47cd4b2b96561be26b9c799296e4b8a6b8cd730dba1b946b88e8d062e3ada6b9ceb51bba0c5c6b786df1ae5377674586df1d1d376e3928aef2709370e24680769b67237442f41ff872207fa6d8c39911ed31163a291fd0e851bf61bf86fc986730cc18c8c449b57024c9ef4da79bce12345cf461b82f6060c30d4da382d20ff41b74d8d841e361c430817f073535ee1e18c0c81fb242407e86ee9adb0c8c5b64d659b2a462c79e437d8912184c1be4911846a21846d2490992222422679c5b50b2d0b7616e82db12692e2e6798b8a9ac7444c7984a03873a280a102c35304092cc602f914c960f2c1c598491181b224425afc57b27661d0a583cb0706462d7a5b0c52314b52af63718abc95fb051c509940b15f92d764338a1a8edf0ee438c85cd0edd2d5e5ae86df16ad2cce2ee930096132ccc584832316c1136e26d8ff886a30d4c1a882ca9a8f06047214d3f807e48246ca4a0f941e425a69dca0d076d34e60bf93de957b046455e4d17825a4f7a637cca5064631ba687c73d0e7e553250fc3590735143e094850e8c0b181450f4d0d8b0e461a50fcdb3143e3a52679ccf31bba0c946d34cf38672)) (q (ReplayFast.packedGroup 6 0x96c55f40f9804e1a8c0cb80cf08aa007c2a88141028a04dc8a2936f02e203e4303831511a214420b8c02708aa4dbc351819707d6033c18588d306c236445928fa106460e8454a94a10dee1bcc29d8af7059e2fe4948841d1c4625bc061817114cd0c2e01380cf074e1444a0692890c121bdc436826d15a103e600f91450aa2065c80d83eb0a2a03e41d38511281a4a242c592dd061503e628a812d004e051400f9145026e050409a855107d60ee446983611f420e84a5080f908321ca41b782c5133229ec4b3896e81f3145480d8103073652ec82580f901b2550c3cf430b81f203644d889b30a2e1ab207cd5e114c102d614183a3004e197c1c586270b6a0fac2dc85b71bbe02d437b8a11024a0e7c5c584191a2618941278013126a1ce4096813124f6265c4a38a612bc2443c185839a816b0a0c1d1862707d6009c0cb839f1716106468985d30b6e16d431288f3049e19b486a86ff0c0a2fe49488733059a03e4073852f126a29e471180b50e321342399d29100261a2c15b8733025214ec4cb822f059225bc6d2813f03a23462399c93527be1ccc37740f980260b34488812700aa14fc07c82df011a26b2479c3a305060fac15f86f10de61afc288862711a2065c096860514220494a1848d1a2ba0e9c94486091a1a5032304c58d230d144632f838b004d0c561f58027032e115406791a10de21bdc46883a311e60c546f99033281a18244eb811d24f625744a185110afe40424aecb4304662422468c0270c0e23445c68fcb1c42168c9ef87f70261256e2d5839926f11206009871b0e3a1384240860a9027204c18d83231c39204e70483351c190c7e4098b9717420c7c5c9481390262f1c19a8bc090270c6c1918be28f1727a44f389e113ba1d4438c94008c531ce483c40819426057c040944089cf08b48e944b7a6f2182a255cf4327bd116e0a3882286cb1d5c2028faf12ba06c211fd33100261c9425587910f161cf439d823f248e177c43d84b70c521c7422d844709ce4d842e08afd203e2c642cb816d06ca367225bd331002612ac3c885df2756171c25b8afd0512080ca4a8d65025112ae2e285bb147e4192208ca71037e25ba1a6c34d296a18821a6c411069a0bbc569434d92f610444ad83b90956260c553834d17da10cc12044ab88221f6c1dc84ef131204fc0df81bb109e2ea440b8813083e224c80d843322ea0cf443f8a991542073c0e8806924ee19e445989ff1c4608d4255959292f70ee452a8a4f2afe573c4b4495b878e1c644c1834d078e29c480d82d5146524fe8988e711fae0dba087c10f12b624fc035897a9273074449c495b821e256c5aec07112092d6e2c0857f24ad2cfe0dd893c8a1314245404b358aee367a3eec0570fb91f660e582510fb11f7677687dd1daa387c8d98be4964f2dbc1328bb0962306e44c84a9d9ffa29124d6c40727de0e6a4b3ca712b9e29e249ccdf91b1e086c5d1475d8e861d743a249339d260c946bb492d9c6e34d41928e5c921b54bc61348d7810624e2437c083121915b62e9856c9057427462248178106252a134cd9b04d230f23dec48d10d621bc41587bd274202d487645fb8bf634da408cffb0e951a76906869d1241156638c85588107020c4a28949078e24d42ab84ef08c72e344984083804e25243a8808300260f1c49a8557171a24c43b8889b1092168c888894105aa118c46b892c81075774041893487e3199437c4083878e020c07f879300ae0f04a3783f11021020e3c98ffd0f261dccadd8817072e03fc04194af211e486c391807326de246654e828881071e4c1cb907112362464041820b139524663c9891b12620e5c07f891920f2405458888ad03a20dd46be81e928de24b248cc7932735205e1cb85ab0292460c9a290152136010c86990ae8f07152c2a89296886b04543d882d90d050fae1e383eb1232197c07f84550716189c311878308710fae1ca80ff12ce246432f838b0c46374c06781991266005c05589ad086a0fac62780570ebe205c22181291a7e04b2499c919126626b607f9165019d259e48c865f12ce03fa48cc3c701fe0cb44d648d391a6095c48c46038c060e2a479cc3311e630d22bbc577026e36d2590c26b18751e0e3c18576960b30ac3314ae585aa0b6449b4783a7fa36d2259cff30b261754259903f0f0638aa571ca130b5638fa55ad12f01e206c221ec669185610f47154aaf9fe630ac56c4a898a2a01e47a385289487197c4914a37ab12025a0f0c627008a0782500c65f12cf189c1c549338cbe1f52495c455062115863f2804d00221582483c26b1b2d24065ee8aaa88bf1a8c0cc40f781ee0a1a1f8d12907e203fc9d483eb08be30ac47348ef81562aaa476c1fb141902e680e9307017123a629d86fe91b71c9c79f436da83a0db20fec3c703f923360098d32890f175424348c78bde231a460c40511d122de00f8b768e670e4c39945fda7920a1a0fdc5fd03f51a0e01886829167145ca7746018c02009a0f6c29d03d922b67138a3689730f2425c40ed81da241a445cb3f01fd203615d8cd88513367414447178e2e009a3f1c8ef004d1f5647680fe850f443414347d386ae43ca186c3fb266628341d88b21061a182a0e6c1cd0e16182a3e1ca1502ba3fcc4cf839d03311e3e0bf8d5a8ecb03fc59a4733845e22b2373c58d11151ade39a8b048167) (q (ReplayFast.packedGroup 6 0x42b401382ed12890bc62d580d900261f0c85689ba82f702448518fe3205a05ec89887c710f9062e009818b215a16ac3e18a7907721e4c4d58a7105e229ec2ac888d112e3f7452281610fb10bc601380130b56062c3e1879d02720bc431482eb0ef50bc63c98a790f5e04e49878895109a19cc0c590ad14e2173439e8d050d961c5c39882f1027a38542ae8a5b089a024490b42f1904637748c8418b83161e7409c893505e2009a3d7c7130e3229020c5ca7914f61ebc4d583b90f26062c0b08a451fba226c4248559215a29c20c5ca7b0f5e26ac53c85ab07721e4c3ec8a451fba226c424855914e2452c0a4873d03151f6653d8751077209741c987291176208c7f4813d14e24c7c3b585590ae2296c446948f112e55f43bc83cd170e0da43dec32f05111ebe53c83b90f263fd485683cd14e21c642e687af14f61fb4446889720fe2e3452247af82ba1e4c53c87af291e1e74a0792cc8f5f05747d790ad14e2296c2cd8719077218e453d85d5205208923d5cfaf0f491e7e9bb80268d43062439e8027073a0e7c71384d08bcb2f441108b94864b1a842f2425d872638820fbd50104ba07dca97425daa020974632832511951d5610186fa8ceb12348cb867500ed18a604786291b611cce39987551d220c846ba475586720c8c6a147339bf6347c1928dac8817102c81b414b9d5a39e20a1c14b02851b2e0a394e28d433e0c00145558aaa2512329c96f01b2253230ed2bd0d41186e6f2825d1b31185e3e9909c8b83049408f8a6a8b633ef43ec402d805a505a14ac8af04ea0a5460e45618f5625b2222ca39086b0b8c09c4223808a29bc3a18183029d07168b9822318ce32c40e28273196a3244101839f00e6304c64c8453196e15841508c9f074632b463b83191902389c1158b7f2366314a111c27504e2096c7768e5900e63cbc1118045074624ca111c27504e23bb42298f0d00e63cbc12d8e590fca0e8c7938e9306323af4713822b180a10d471741c5a2e6319c65886dd0ca609cc648807308a632dc64f8617088a158410783a3195a31dc31981c5044515864bb83a30979135651089de862f483c461825d2a06232a14ac29518ea0c5c63f429586620c946344033915e083c1158561006613546018f251c5a3c2c14a8ef88ac335bc6b38d61171e22fc69444d580660c9473f8e8b1c1639d45e282958536135201dc45300e607dc2d894fd04ba54bc64d8caf073a00ec1988c95241e0a547138b7b0ac2314410b84d5195115861a9822b0ac116c603981f708a6318c6328c19064a0cc462a920f073a389c2d8856106a6316a2d8c22b18b507de12d827503ed162e136825706723062268cb251b220c8c19294d484f70e8c13d8495873e50d213dc7a50f321812134c0cf031a188c38b8ac50cbe234a131c7a50f32281211ecdef04c609ec13441f79cae07dc698846f0be201142298e4d0c3a25dc11e920f063238d47998e2111c643e211ec4531c9a389c24a8bb883ef114c726861d06620c9471e8e351c4e2ee424a85611ca60cfc1a9823d1c0a20a431a821b017e07da24ac037041e08ac7298e05091a18d426a87bd05b2192222ec01301ea3fcc16f854308ba1502131cc3d1946098c62f440d81560a221a8c0730bad080639e83510f32080415d82bf17850d4639e86f9057e0a2439e86f90c561ae435981cd100e1c2437c82bf059d080639e879906a21c24100801315de4e0414442018e7a0802168cd4d20890b360b282cd28f64e0a166c165033e439c2dd8d0f0bae1cf44c682bd21050a0e42b88a483f73dec432418d8b82397a0b2c3c700c501961d3820309b61bfa031c73d0e6e1cfc009828302ca0e640bf8141028e22ec0bd9331106e018c0c690e3122213446d2806505122ac49d98596831b1e64aa9840d1786363416286ee80c705940bf8013028e050441b8399266222ec0a482830e7a1cdc39f80632aa610345da8d8c80c7018c880828880c7009c9d9936f297617e41cf891111a6018a0b2c1970e7a07eca5f8ffb02ca0a24013862311a62b147da818d0c0105961cf816484031a747be416587460a0c0fd803f040252fc39e87370e7e004c16f81650722381c16685df178656242cb86cb1b562c62166c1fb007e004c16f828304020e8c0b28391297e1cf439b873f27be1e6401f801305be381c0348713027a400c82587af1cde388c166929105a20afc58c812d2622165c28a86f317f20b2424a8853159e2c3c0f68ada85a357a416842cd8e361c745418b790599059601f873700260e6c1b7816528b6462c0a78ad716361e62100cffb0e7a004c117896100b20e6c04b8a1f04020d4c28882b911d22492288c2890c4634ea0fdc283032e1cf414880270cce52dc6b9891109a2234c14481711f6a188c1c5818d83f6063437f83a109b5134634582b7080f04a4377836191ae03644374351a1060b1c4c642838506009a18ac40701de0e6a141c1970e7a1cfc009866715ee45cc3aa83a7049e0e7c14193b3062a136c37f82bf0d721a240d893110fea22c41a8817f25ed0d4649c810d12110c5631188bd0b621c7a185c16b06dd0b3e16383b683f70f1c14286f1004e2bdc46986f30c464ecc35986bd031a100416382c3025a34e4488418d8026063435c81cd1a75063600982cb031a0edc50681fb0402186c1cd418d86a243c20b8c18d04ae) (ReplayFast.packedGroup 6 0x3c07780150ef64f7c041802712ee0234397803b01f24b6437b8d8d264e04b207cc02705d604e201dc08d0eae00ec00a80ef004e25dc041801305120e8c12785b10d2218bc21b94bb008e4bfc0b59080811b005400780ef004e25dc3bd81d127be020c3d28b15011a0a241d3828322ba14e43aa9310811b020c077800f27be1e9458a803b002a004c37b8131025a2a0c01f87f700aa1a948d380f9026a1a143408b2f119a10dc77b83fb19ca0dba01dc015001e03bc01389770ef607440cb93df0106004c39e8d8706961cec01d87a5162a023430086f7262204c44a382c115061fdc5a68510811b009c42b82890c824c44a06403b8e6a005400780ef004e25dc3bd81d1032e4f7c04180130f3a1d5caac84031bb64e141348283047e440ca16401580761cf4007877b204a1a9c013807303a20b9c1a58a790c0219e400a403ba92203bc007877b004e074401d808d05ce29c438c8d21027e194a046c2e714f1005607780151bee089c10c8dbf1b120d4c21b403b81de003c9ef9025004e1dec0418793060e1a1c5548a77246600ec1d1839f056e0afc14a8437274e24fc67b863880771a1c01d4083801e1dec67b800f0ef628941698026809709b412b8c1880670da42c4858f206500568c8873d0e65003e013800f07420e7c1ce804b0242020c077873d0e821ce400a81590066065c2688e2703ee1bdc2e0403380661bdc0cd828502e636441918125152900ce08180130512389c0fb9103008a1e0c37785051819003e89781b1004e04840778013001e053c3478aaf2466066c1db85d5140617c422a83f50819003e7f981670b2644bc0d880270096040c0418b8d0e7a056400a800f01f600cc82b8253011a1bc4285903f0b8a1154a58408d8512389c2e04033802a020c0778b8d03623fcc0b3804b0206056400780fb0b12009c090873d0bc21bdc37a84fb0a5600cc6ef8045051100ce1cd803307460b2a019c08d1c4e114c115803305e208f409f82f4847b0b5c176895e811b2e2c399811908320b5c178922f027e257a025c027024203bc00a808302b22e343ce8817011a0e6c219820f0e7a004c825823d07460e7c55582530cc606c421e8aaf0bde140c0cb808908ce012c019827505ea0bc409f82d50e322df4655867519390b564b282d512e50bc6549867905e10bd613a8c2118522d946118c17184a0a8c8d9403380662432178ca3505aa29d211ec015010603bc5c6839b20960484046917508661d0439c85e1002608f4178819705ea053c50c8ad90aa20e842fb82d085eb022402281310dee0a22178c121011a020c0778b8d0736005400988dd160204c437b82cb80760a2211ec01311fe16e45d5408d8026003c06b8a19073e0232090c0150f3a112c40b85d3010603bc5c68741002a056439e949100261ce457680270796152c2f0903311c6112c1cd812105121bdc0b18a95074a046463741218ba6009c1e5854b0242058c14441218a2a174c01383cb00261d6c1d281210cde0a2422c846c8317407c88194a68243062c08d81211ada2d9a0acc08302b226b20edd031074609443498da282b3020c1c880830e7a1ce400a879d004e10042f0801321ee522c80c8a1705be16242c9815903b61bc411e83a70746140c84f8643167a02d4a06423d88024464165822b045e528420c85c111ad076e37d82bf0512011401d41598b261cf439c86f70dea0564165822b0511056600983a707460944281909f0c86182c0ed862f08ca2bac11a41578b0a153c26f4083971a05640418a7b0f2603bc11e808312de055c2e985a3148a29e40aa802707960bc451283dd2b8a228c44e89e310324ec40f3823285e3004c2008a1682af0ee44b3408382b20054077808313122ab4013834d089606ec40b408385e2055c0dd808308960d340134157804e055c0dd808282af406c0ab42f1930e25a42778983089624141768026847b03bc5c687db12de0ddc522418b823604845be4163884a070a0acc79d002902360d6801315b2179c25a819a802b1e941a787ab0356059c0b485830f4a1c940778013011a0054a4680e514321d5c3c882f122c2111cab081270e3e1d241cd823510f6075a046c55703161eac0d5816302d2160c3d280ef004e1c943c88013040651cc42f87490736023455a850104790236a39801302b21e0411e845d011a150a11ec8c1117a121c1af8197007608f20c5c7ab0356058c0b485930b061e9439280ef0026145417a85570f22062c03c80270baa080c1b288c1117a121a0c5c515002612cc55a85290316453a2abc7570f490bd628a80e50eae0bc60098a19291a005439287912ac2111c38f874922be0e6a0c5c08d13a903be077818a82f719e44d940ef81b21e4c17880ef0c521e946bc817b01b20be4485908705ea1dea0bdc0d9027a1a8438c879f112a224c426880f1c2a26c40bd82f90aad05ee1dc817b06e20e6419e877b03a2009a350c0d9137d18a606c82f101de1e4c3ce86290d4204f44df87af8e320ee44d8859b044a2702350c0d9104626fc4e084ef134118a63ce80d901de009c57382ed10dd03be2d580130bc23fd40ae907b0f86357c35081970282051c07780f10c52004c01381ef11de05c41d085c70a0a02b48a285970d0a1b9a350c5ab02ba3fd43508aca8c533fd418bc027073a0e7c144866712ee0e6418b42f185e2)))) (q (q (ReplayFast.packedGroup 6 0x49bc8568443001e353c85190251b4a426416481d1058236e2090c2f50076004c17880270b5655e414a86cb24de1f0c221800f02424de41058343082e361c4c74343801e37140e8877a8243009c17886cb002616ac01d829524de110c0078da526f207441608af315e2048428842f5804e00ec14a82f10d9649bc221800f029636940e88db7085a0dd454e414b801e052a178c00f052a206c1e382f10b56003c14a82f510c6353c19ec36105d70bac01342f58b56003c17a818f9682063a17ac02702920bd40a483c705e216ac0079379052a0e7c5c391d31396390c6d295d922e50bd601d829503be16ac00782890c46390a178c2f10b564222178c027052a0f1c43842cb873e0a2201dc3c700750a0e1b5828306720c8470642839a560c8c69241159e1a1b94784403b801e1d1c14a8027007625dc0ff8e27105500ee00785ab00760504a288027001e04548b98115059600ec01382951b4a074417885bd0b7e0a0a178c027052a0b2c6d281d105ea0454007803b028e05040cb80130e8a05fc144839f20662abc41b82f085eb045442b8026822b16ac00782f5022a0c562c38b5e85eb003c2c68742822b452c165811525220a546d2803b028e05040cb802705ea181c5928719062a0b4c5a74315832e004c18a80d514f10bd60138013073e40cc1278aaf17ce0bc208ac2cb0076051c0a08197004e003c3a38013160e399c584817f05ea2e8c623811515ee0e7c8198aaf106e0d8217ac00f004e09b491c42e9a2e6009a165c5ab001e50fa01dc0270b56004c00782cb0076267c81282e9287655340fe873285d30b2c013800f0c0a00ec2d58013133e1d1c2178b1717160e7c268403b801e181414a85ab10e250ec6d282e900750b2e1ce8ff5001e50d4013829505960d841788b1d05d210644f142f186c20bae1748da4859716ac0078295004e0e74a1a8ff505960e8c8a58747204a0b3c6d281d105d60bb4008945085db36940e8888508d20b2430d42eba52211541888011267e22141648dd71bd2107438c850885ab2a041ef89ae859f003c57b42cb801e1e6481280cf03fa37f479783391aed0b061bf837514890a560079093073240541cc800f0cae004c1cc8ae30292003c9ec8723001e256c1cc82c127020a52160c7290e46003c3a293cf26de093c1444295873207fe0078744839f51fc3cc40d581b256444e04007800e003c0e789c70ed1034e069800501a9001e1ca800f08720fa4003415180821cc2003c29503fe001c0a88041001e10e407f83f50bde1b243ea4295800e054402080ff001e025487383f50f46003c2218439039e15144e186610685001e00781cf0ed203fc0078007072a17aa057c27304e22dea003c007001e10e411b83e901fe003c12a4007801e439c0ff800f087209a409480ff039e545c44582950cc21bec5448007068602ba14ac1ff001e10e413480ff056a19a444587a30a1d09a607f83e70a05095e3c386d283ff003c0e785d683a73b8436f8ee882a305440e7c3eb001e439a0a8c00f0ed103be70786fa801f0f1c00740af823e05d448240158e365242007c02701de003c9ef801500261e4c0a882570a9640f42e98033235a02bc14a828911a63ed42d18f3b0a0e14e47e093110f3a04c402a8a830202008443381ff11ca2c5ca5040af8f2603bc007801502a200cc12b903d028a4f7c80b854b059500ce12b903d028a174c9ef90170a9608fc00986a70cf2073c01992770e26168c47183cb216a0a241d180af165a377a0e7c013039d00ce9ef9017207a051444a81d3111a20fc09e85d30a96004c4b789ab14b6054c2cf82c10252168c0348b01079641bc0bb8a4506e207fc3948baf21923f2c019871d11a61a5a12bc23f02e6095c81286a724ee2254426841084af4f7c1dc84111752224c98785ad027219b412b92770d4d095e8259103002614e47e09311090e0eb437d808d21f2080c167415181de003c11f93df002a0ee43c980d9047a04f40cb815104d2440c0b989bb0b9a095c5d4889326ee16b409c866d209614e49a887af0df61af4046426984d20a56229807311c509a616a879301de003c00a80d9047a05440cb93df00260a541448b2504d2158c29c85d12622219c09880551506040216ac79301de003c00a80d9047a05340a2854b02a24f7c165c013015e377c2ef87a50a724c4409d8130852b152c3c980ef001e005406c823d27be004c16583a3015e0a546ef832304da2b1a165c0150e26003c077879301b208f40cb815100263cec373937f11c6168c2a593df0512234c28384d902c61e74988813107422a0c1ea94a0852b152c009839f015e2be46ef40af8cd202bc63d415181b208f40cb93df002605443898173028a05342d188e307960a5485a8289073e106445541cf8b420f2c14a415181b208f411f813d0d4e173c93b8895109a095c4dd814d028a224c40781d3111a20fc9ef8013077225341c0833d039e0a544d8859f058204a4034906f02ee26840a883910e520da44a742c18026030c57d83850d590a56049904b0b4204a48118837046a033c2068b3a84af23244a6423d847e409411e903d0d4e49dc4dd8895109a576c329423f8d4229e211ec713292205ce68580d902b326ec38c89be824b01040f74121815e377a07cc5dd0e55023609891c10259020e0949405025900ee17388d6802b) (ReplayFast.packedGroup 6 0x21c9d983a70cbe1f8c26d80731a36109468c8717002a003c68e8065034632e206ac8a70746021c03983c7001e45cc06a89fb0322070601d9291027e06ce4b789890f2e261a0c8c3a7001e021c0399173078e004c38e871b1fbe1e645608668802b021c0398015114e0e8c16583c703220e7c455841b074e3054009800f0f3200ec4b786f9027e4a447ef85d3166e1ae43344191982a2afc32f87e3073e0e9c212803b2972070461c40158746021c039801501ab15a4454401583a2229c0438073078e003c32f86230fc64ecc38b83a3073e0e9c21285d50ace136c52e82cb277a369400a92910dfe09848dc829501aa306c60b83471841035601d8321027e31ac20d896e810f0f1c04340b58026003c0ea85a3096d021e1d1839f001e50d401382510e8a021c05a80d50f321ca41c886f90e862d2473840b5810e003c12882e8810f003c3a28251073e009ca1a803b074e0e8c00980b50f3209ec52180cf1612065c79d91031556021c583839b0ace136c4bf91150a3a1a2c8aa8aae810f003c3a28251004e1ca41c881db010d02d632f800f0e8a09441cf8027286a00ec1d181910c4a238c05a82532206181406a8b4f07220b4c6d240b5873e064431288e30d0a0944007943500760e9c1d180b503661d0c30485950b0e1ca42e3940d01aa33bcac186bf0c0a1bfc7f9930915ea101a0d9c39f001e00ec1d3857b0afa160c944940d19de1afc37f8af50365064632f802707460e9c84f8013001e0e2c59785d50e862d7c7b3857d0322136ca8a4251801e0944ac2839f1fe509461d183a7213e009c1288013001e197c31386870e0e2404a2982ec84a30e7c013800f286a003c456800f080e080c37c8799038903561cf800f286a0a540e7802707460e9c84f803b00261d14a29839b01aa09445a782830cc62c143328b2f0c161d0c5378f67220617544708b8b0e662fe41e7867905a90a0e1cf802700260e8c1d3909f039e003ca29803b0e8a0e6c06a82510506197c37c4283801e004c597860b04a61d0c46d8f6711c23342128c25105d903561cf800f286a0a540e7803b074e0e8c18b828301aa1be437f949117161a14948841b016a25bc17a813f0e8618242c385c7281a12b429782f11c450a0e18b85ef0bda0e7c0079435052a009c01d83a7074619a45a78253002e02ac1068283220629bc2c68fde85072e2c1418347055a0abc67043178c1a0e7c013820309fa073c36c800f286a0a5401d83a301aa52445c582832522106c1a3896f027e35044128cba85eb093c1cf800f286a5244948803b07462e2c20d896f027e073c01383a70b4e4a2471184ad05e21a2435f942d1a121a143bf42f1801e1be437f866d0d0a14548238bf885db2de459791510c1503561cf800f01aa0b3eac28ff281ab003c1cf9435004e035401d800f0e8a0e6c167823527be024c711823f00d2065c09e8295002625bc2cf906f0fa22c5c32788ab0822197c2d18a6f264a2cba167c503045e101a165c00f18ee311c1908c2c8583053ca59804729850a56abf8a4484c7149440b420b950225cc52f8a6d14ea291c2ec806d0b3e11cc2a387ce840f0eec1e08a6d14ca214c52f41fd87760f0453a418d87e2175a0c4c6231485061610195b482bf0ae48e341218b464c3207ecb611ef9021e007877b02e60744700404d8dfa369201dc00f1ffa00ec14a804d001e0e74a1a8087078e03f41b082eb004e217c008926f07460b3a07ec3c7004e217c008926f074643c438590ad26de4094007826305da2812043c03b009a021c8788db2810f003c7fe404d80760134013829502420e5c043803b0e6e0e4c2d5800f02be05940bf819701fa081c0c2858516be06340b8863f25a60c5c8b9843d03fa45f448840fd8bc2177455880fc830b04841cb815f032e05fc01d8165052a021c39b83930b56003c103903310c22bdc488955320be425c35d80fc82bf04841cb808700760a54105815f02fb4094300415f82be04841cb8295010e21c20afc121072e0a541c985ab001e05f40c494dd02be3454430877a82fb00ec090800f0e021be439b85ab02fa0612105c00f0bc2177c19e895484030d9c7244185801e229c0cd903d0b6e11ec5999406810f00ec0908737072e16ac009800f0416267c04394b70582009c81290ad1a0a1f8c1658cef0df21ae4453819b040216dc0c242cb801e07f43cc8ce88403003c1009172858300ec026c295009908061008128810f00ec14a8087009b18ac0268026810f021c2d580130416267c01d812107260e5c0078027204a42b48f1860124660b0416594348583341420783b704a602ac09440878026048403d8087132e082c91a82950726276c0be8091007655f42d5899f0e6e0e5c0078027204a42b491d8d05114e48cc0cd87e30b6e165c1609435212e0e7c1e195248583003c20783b704f20b040e88da513164b92160c40f001e0b049728deb188e37f46c783d509961352160cb4f0592375c6c182ad1991082e01d8121032e004c2d587c302fe059414a933107260e5c013820b081e003ca9981291b1a24444c58b5316a21644725420b804e05fc01d82952662003c2ef94350eae0e7c098828902e2136c30041218242003c1fb4121801e3ff401d801305e242b468280270b5655e414a86cb24de1f0c221820b14260484207839f26c21f8c144420b8d96)) (q (ReplayFast.packedGroup 6 0x1d141118c1f03f902b600785d6813f003c21d922a813b0f0453c4097801e36d2042c00f033901ce5248a788097003c21d403b923e2562019c00f21cd009e00787688043003c1804015801e0662008d2910389003e1e38027002a00440078d7305b23df200ac3c700960084019802703de010403984530d46004400a800f00762244a2981b30382530c711808505920c24246806d0916205c29c8d68810b008401384530d46005422b404b804200cc01380730c4e004c007878d073a2da4a624033804e0084039808504de00ec02580450066003c37c84532b0a238c0d6814f22d60b1c9ea404b804201cc0254033810a178401d800f004200cc37c87011c4e01cc29985390252038c06b80970097012c1374097804211bc1fc81970f0617b413387570dad02160108015078e01cc0428453012d0216632825b29fd012e0108073002a0e740fb4033804201cc0ff4021878e009c01080ad0022005481e81c100965352010c3c7004e00540108171013900860198027074200440568021002a528420e8b16806700cc32d874f002202b401d81b30f32009c010866d010a003c39493df047e04c43b78539252235441c5409d804e00544698011015a00ec0198027032e1e640428fb50b8e058c04f87e311c6440c25f809d0a6604c204fc033010a136c098809d80764f7c010c0330cda04f40568021002217840cb809d086200ec20083a10f32041c7da85c7013e160c2d185a72522440c71180b90ace10cc0c540b9895a00443cc8bf9097e411c8ba8262813f008421883fd020e100404f80b90359041e00783148173004405685e1010a2cc4488409f804210c400880ad0f3200ec0d983a10bc2009c0428013001e16242c981ab2b0a058c30086d5094e4c4426d8e23102e01b40c88bf5020e2e1204ec3c7001e3fcc2c18595006600848c385e1032e16247da8ff527ca009c0568011002a06cc3cc8295071656142198165102e2d3ca5081bb07ba29ea046c03f024102160be80ad078e065c0428021297e05fc09e806900220054009800f004e06cc3cc808d012601f41c8828911a6388c14a8fb50b3e41bc3e8864f013a10cc34285391f8208fc70386ff1c2a2c642709290813b0044010817d02fe02b41e381b3011a0e4414a8155010a024c7118015004e234c1448197297e04f4034837117f218040e18c5711c64a42046c3c7002202b43cc802702fa065c0428021297e00541288729171a0a24469808d0c02070c592809791c605ca046c197007e05fc009800f0a724c4405c8055234e02741a091030e86059404640858042021407f817d297e00540cb88d305120fac7da803f02fe0e5404f809725ee516c2408564810b05f401094bf007e05fc056801504c24f7c0cb85e1108e0a247da8085004e19b4008801303661e6440b85a7037629ec53c87510ede4a442368535068105f611e80150512009c469817c847b08f400a8289204a0faa11ec027002a08f42c594d5015a0044a4881c0847b00545928026815b177c0108011002a003c01d872528fe10c40138757210608f4019819702e2171c88e94b727be2614ad392a9011a02b409642678b8e23f427c812c847b005414485df02fa009c008947f073a005426841d597de132c5fb419b9672179205acbd3179a132c5b7404d8a4e04e2010c02700760054144894f11a6008447580b503a9008600a88d302e20a240cb8fb5009a0084491404d802a0a2400795d880430054144817111a6065c7da894f078e0134009800f071608f40cd877d171a4324506802127be159c26d808c847b004c007861f21aa4794507404d8022003c026861f12a10756592858b066253520cdc01103660ddc14a41918376147a0c4c48d1ca903667ca802d814e00b2019c01505110046013826700220a140c840118022009c00a800f29e234d2008c027002201cc1334011806609ec09e8027002a003c57b818903aa00440cd8b8d0baa24aa019c27b027a00ec01383c7002a003c57b86870336175411e80d9006509ee0c8802684df003c1674189802a003c0c440b596c6188c05a4267802a003c57b802684c3004c9ef8eb904cd02d605a938c84a300ec1cd41fb8e02138c6ae8a6283b7000c19287c50e3207ea0eac1ef0321068e11889f48323003c0e24189925a096c25e4015802a009a032c0a500c9052e39484e881ab483449040878542069c20c899a80cb00d46b1406381fe345a00ac08701aa0624311865f0cda00541e3839f00ca0e8c09e80730026003c01d81d500c629cc05a81a3203e06446ca814b2a3a10643c541d5810e03540c4865f0fc600541e38197073e23bc21e931127bd068e04380d5031200ec32f87e30c4600540398013001e29cc11c8233016a1a4c98893088323188c0098b2f00764ecc3f18073001e369402682eb05a60b9c49a8b4f0a724c44031813101be29cc564803f234e359206ac065078e003c043807322e600ec1cf88ab002a10743cc80d5032e1be4380820303624f7c53c85330a7226ac5fc940d034e19e456e40d58c7e09bc42b4015802a01960078494802b021c039800f114e0e8c00a80d50cbe1f8c9d983a709b60644529826d010e01cc1d393b30cbe1f8c212800f1bd61c5c0328df90346333a0c8c01504da021c06a83c70c46197c3f185d5074e4ecc4538425277a1c6c0e088a701aa) (q (ReplayFast.packedGroup 6 0xa9414c82a315ca33c472282691d8900c6007804f00ee3b643718699005e00c4029404f80ee1a6437d4031801e01dc76c86e300820154013802f123a08b411581f917be3a7c0188ee08083003c03b8ed900aa3864371809b00822f7c26e8185001e013c03b8ed91c321b8c04d829f0d3200bc05682bb00a5013e0078e19013601dc76c805519e203740528c8a8083003c70c809b009e0a7c03b8ed90dc600040138699005e01041188ee10df63a7c49780d11d8a03bc0608cf081df003c15d85d681a30a7c20a81968137003c03b8b12809f003c03b8ed9009e0474645404f801e01dc76c86e300aa1a6401786fb1239000600780771db2322c08d800f0002013c70c4001801e322c03b8ed900aa1b8c14f82ff100a200c4e287ad14620004a67404f801e013c07f80771db2009c34c802f0dc6175c15b805305463b149ce825f0df624da029c6fb125d013e0078c8b00ee3b6402a80270d3200bc67880a509da042c0298e1901362f7c37182a501a2546c027409b838e010411680ee80ef003c03b8bdf00aa00bc08f891b001e015403b809b02262f7c08f81088227003c5ef811f005e097c49a4109804e1a641158ee103a6386414f8b0d0d0602fc7678801009218b41fa82fe8137003c04d4077801e01dc04dc0071a2101de00785d7001e0154013809b1916044c70c86370266050c67893b9021202943f587ad00ed050e0078041046249bc775802f03d63ae424f849b02fe3b3c6ac856b02321552089c00f004e322c02080550d3200bc5a28b47045a016462c92510b52121424d8ee103a63b3c30991bd10b2202c5708cf104f2056c0894133801e026c64581430fd61eb40998cf10212029403b4133801e026c6458143017e200414f8e9f00aa1a640998ec5082a074c17e4133801e00bc0994143801e0a7c31b8e9f00aa00bc50491bb1d8a33c4099c2bb04be0464494409b801e009c7708633013608c41168e9f1c3204cc775855f10d202fc50488311d8a0ea4736413382a2009a060c00f004e2acc3f888590abe1cc4775409b9552009a03bc00f004e02dc0018037098246647674055801e015474f82271dc101560078027033a2f7c0d1800f004e01546788c8b021206745ef80770d3200bc2f68ee103a617a470c8c590726139a03bc20f155101560078077004e003c017820f00823ae402a809b0b522d145a385d704f2056c08980c11c31044e15b94e681df04cc48b405380a60ac49ff40dd80a60ac4a0940cd801e3d4a060c2191dc100be007802f01b901de7d38bde8063294424780770c9a0dec3da402f801e009c0188e19005e175c05dc63d05723d1443c92bc8063003c2eb800f1dc2003c0188cf115661fbc3e6829d00a600bc0818c8b014a07b406684eb034e3b1415e86d30f0e3442018c00f005e040c05d812717be175c01880ef214a24ec10185011e8a18c47708ec51c3208a420c805105360302077c00f01bb074c01781388177003c76c802f1dc21bb409c4031801e3442017c031017604ac05d802f0226384437d40bb801e02ec767803117be044c29d8ee1091a08a44f640bb801e02ea018c00f02261da402087e5001e00bc08980590ed201040189271041100c6007802f039203bc089853b00b21da4a4b93e3008203740188ecf024e33c468880070bae0ad41238ec5005210640d3815b134a221c2d281431ff615aa077c6fb001e00bc02c8113238e0ae42eb402f801e00bc76780bb82260c1c3b44031801e46643b4402f801e38640078ee1005e2f7c0188cf1024e322c2eb80ef06fa3b62018c6130db22092002c29f01760bfc0028f6f100900be10b800f022600bc0e1848500623b3c00780dd1f261da2018c00f0db2040c3418ee0805f003c018802f0381070e007805102261b6408180750f7e216477086830fce070676783071b9d044e00781130ed1061620c8ec48227003c36c81030226070c5ef8ee1030a08ac0f78e18830b003c0e18bdf0226175c06e823703ee33c4095853b1a223e4c0c281c083ef080c28186fb171a14cc32041c3801e044c2eb86d9020608b41188e191dc206aca958cf10406049c37d41ab801e097a089c00f0bae322c36c80ff02262f7c11682311c323b8444c8cf10cfa097c0d54113801e0764089820f01ba1b6408181f7060620143d98ee1038619320fbc00f0226037436c810303ee3a7c1158ee11c321a0c767904b1f2507de00781d9041e1b641c08ee1038601da0f7c00f1dc21a0c2298ece8387003c242848d08d63b3a0e0cecf0bc63ba20d5c00f0db2040c1078303100a1ecc08980dd20961ddc76781ab0dea049c7708ee917be1234af141ab801e322c76c84c714ae122477040dd801e1da400781c707de23c4024862d03c6175486086b101ba024c03e8a1b051d037600784c102060fbc64580dd00061f143dd956711e2012431681e3041e175c29c8ed917be43743208ee11c32123c876419d801e3e9a05ec0bd0f71065e10a83451059064600783bd0e323b72069c1a701a505c6007817122f1062e477812c82fb00cc1c54173801e188c33382870cbe439c1c5417184d609c461e416594364dba0abc58702ad048612c8906820f274c5618a2705a6279205cc00f00ae10ec04e4067942605fc033401f8f321d5c05681cf0f321c943c482bd0cc6007c537800f0ed21e64392805708a6) (ReplayFast.packedGroup 6 0x48ca041c79d003a1c9409787432892177ca6286b50d7652d43ab905d020e065c0418641101a02ac8e08101046a018429b85968107177c392801d025e4e643ce9449298a1ad435d94b505660d340948083087e0052083c01321e20cec083412f800e1e741ef812f0c3e0e6a097d43d0f3a04bc8fb86f90ea6172a097c00707d20f7c9b280130d7a473c0978d8d004e1c943ce93d9029204f435d86b50bbe19b40b986f30a9a0e34098946b0f8e12941e186ef128a244c48b88b3122904be3ce83e90d6a1abc00e872507be009c8c381cd068e015c009941526ca09f40e7812e87d300743ce8725004227321efc01d21110f2609886f30159041e1d48106825f001c4f1809f877a27f200ed4b5000e00743ce809f29761cfc02585ab0b464f7c09780152206407c0808129011a08c4a59813705cd0276003895107360f7a020ca971516261c5529461153d00762d385a30f3a1c943ab90972b4e1a64020800700660074530813d2aad0106003809d008106361e4818c87472c0c0c68b2e8583001c4a841cf8a9e17e44db886081ff001c8e840fda25e10f455d8c2b074502ee2fa8602803f00cc00f4067826a0b0200fc04b000e29e400380670f261e6400f954d0e4a177c0e7805701fa187c202909707360acc1e08027015a07640d18b83257a02ea07ec0070f321e4c00f900e81770af48968f590ba611ea00fc0071fde007c2d185a700ae109c53c80fd1a161fec18b87611e062074780401f800e1e642d3853d0f261c9484b86c101fe001c3cc85a70a7a1c943c990970d8e1b043ab81cf29d6007c1f5860b0176427c1d480ac8177001c9eb87990b4e14f43c98725212e1b1c00f83eb0a0213ac2d194eb271a0b4c1f480070b46169c3c989eb00ae02ec2138a790ff61d8464d8f0719fa07b471243e9800e1e4c3cc94b70c3e0fa21f5c0070f261e64a5b861f0e8a18ac1f4d3cf000e1e4c3cc8725212e187c0e7955328f2361a00fc0070f261e6439290970c3e1d5c2d581cf07361cfc00f80ad004e076438840ff800e1e643c9868d0c4603fcaec43498b76067a159c00727bd019e00387930f321c9403391a883d3001c53c4067800e0e4caad83992aa61e4c6b981e90e4a425c34c80ff0e7e073c201925b0eae1c4c1e68371215a3414538847b0da20d240338197020f4cdc3de4067800e0e4caad83992aa61e4c6b981e9039e0f34a75823b0566041c061824b00ce00721a4c00700ae1ff43ff864f103215cc1a4831d0ab61d8c53c43d3939e232207fc0070f261c943a185ab14de355c02b842714e2001c02b84270e4a1e4c1b8911d212e187c9ef80b92ab60f4c00e8fef027a25bc52d861d02aa01a462b4007800e44e4a3e932107d603fc01343ab876e067a007c00f07550636007818c87cf003c40943df801e0fb21eac00f0fb90f3e0078b34878f003c2bb431f801e0c7a1dcc00f09550ec600783b084fb003c13e4187801e061a186c00f06190cb6007832c851b003c14643b7801e191a1dac00f2ab90ece007845e81ef003c07b43af801e44321d6c00f2bf90e9e0078c1e874b003c55c43a3801e239a1d0c00f154509560078254873f003c3a6439d801e25aa1cbc00f0e050e56007929c843f003c10f4385801e30c21c0c00f18810dfe0078bbe86df003c5a54057801e015a1b5c00f0b850da6007878e8247003c0914367801e54821b2c00f2a2d0d860078dd2835f003c0d7435f801e17f21a7c00f29a50d3600794888697003c4674277801e09da1a3c00f27b90d16007938a8687003c38a4341801e4d3a19ec00f26650cc600791e68643003c2fd4317801e4aaa145c00f05150c56007924e8613003c9154301801e48a217fc00f15990bf600788c485eb003c6d742f1801e45fa175c00f22a50ba6007887285cf003c77842d9801e3d8216ac00f10ed0b4e0078a06859f003c62542cb801e35fa15ac00f19110ac60078e16855f003c6e642ad801e3b72152c00f19050a8e0078ed28533003c642428f801e3a62143c00f1da90a160078bd88507003c734427b801e384a137c00f19d909a60078ed084cf003c76d4265801e2f82131c00f1dc509860078c8c84bf003c6ea4259801e3742128c00f186d08fe0078dc8847b003c6e3421b801e2e5a10cc00f1cd5085e0078cbc842b003c6aa419f801e067a0ffc00f1dad07e60078e9c83ef003c75141ef801e321a0f5c00f16e1074e0078dca8393003c5ed41c3801e2e9a0e0c00f1d3506f60078cda833b003c67a4199801e33120cbc00f0769061600783ae82b7003c5d94151801e31e20a1c00f179104ce0078e96823b003c6484113801e3b7a085c00f1dcd03fe00780ff07d20e5412a410984e209d400040ef801e09d464440dd801e17ec0b98db481a3572c09c40c5801e0eca060c00f050d029600780c48137003c62740778cbe0e2a02acc051e4e086c7174053993e0994727404f801e06640cf85b728d50106007879d018900c62028be8805f003c3bb95b28003003c6888007001e00047748d1100821064762802f058638641638cf104be1e1c3d2873d0db23bac7708611104900be0078d11008200c4017825f0e7a3bac0079587073201cc38c81bc808300c401789348063003c020800f0062000477480ad0c323ee45ef4041822233c2018c00f1625000604d800f00820004017804f0062))))) (q (q (q (ReplayFast.packedGroup 6 0x2c5a17bc00705ed0fde003878a87eb001c48842dd800e0b721f8c00708c10fbe003890e87db001c3d04213800e084a164c00705910fae0038da487d3001c7d443d9800e4b321ebc00725e90f560038b4e8797001c96843c9800e1fea1e1c00717f10eee0038a228773001c94841b3800e06ca1dbc00726090d1600383448763001c50e43ad800e22021d3c00713c50e8600388d88737001c46a4361800e0e6a1a8c007148d0d1e00389a68683001c530433d800e24d219dc00714d10cde0038a70865f001c5364321800e29f218fc00714c90c5e00389e6861f001c4b6430d800e25ca176c00712dd0b7e00387a485b7001c51442cd800e2892163c00713550b1600389a88517001c4d74289800e103a13fc0071455091e0038a7e843f001c53d4209800e2912102c20f04fe21820f9c3411e4106162298026821f001c1dc40738b4e500a020c007003a05bc03981b7137e28e4556804105b627f2020d1750066412c54f86a90081027600381b32522539414a406f80ae0eb201dc0070022007409e809d030a408404f803b040a0e340c380728077001c481810f106607cc03783d71b4a352401d4205800e51d40b282050412015c16480730ebe2fc2104c3ad134630241c48335254e2e8a102c00717f22a4c6048719152d01be0b2806f16b9027e00383a1013a061410f90210022007409e874504121be43368389254e027c50f8205076908260c686ab004e1c04953853325f106162d38120813b004400e8d05030a0e349b792550bf2027410495830dae23a2104d331203e4dbc2fc8209071a4954336813d2042027e0038165122221841d6809f0f1502760c28623013906169988026813b001c97b93311a0a004480f8013027a1c7c9c68b2f0bf21d641d88209079a067c2e485d521fe02746d193de813b001c1cd809d12a228f4003801d1eda0614481810f03e617cc03940b18052092c058409181220592111c3bf0001082e45994370db61242103c5b5033d07f62528164812b02540b241dfa15205920ebd26d004d07461d686f7001d00c6202833d1af600c20e7c0ad1ce603020e6d48d0eae10141a78cd70e1a0b620bec0070db21e940524165800e296c0e88a8d03be292c0b2817d12f105960038a5b05d22a1c0eb8a2d05c604e40b28845037e2a2a0b2c007039e24f40e88a8d03be292c3908a5b03ae28b40e689b102ca225c66a91751509073e00381ce83bf001c52d81d1039a2e344d841d7800e296c0e881cd13624fbc200897922322cfa0e8c00714b61d5c0e8842b270618820e8c01d145a001c21a8a5a839f06ec52d41cda65e2a340b28a8b02fa292c1c983d9033e00547f485c9027a17cc543417d951613bc8568a8682cb001c711412f8996041e24682b481330a1426581ea8107004c1e78165064101c60e682d28023001c00e8083020e01c4183897703be15b434383a7002101c6083808300e2026407b80270cbe188c0be40998136015c1b08335066e09c460a4071820e01c40b9802680e3009c0038083002601c43428681165e311477b830d16f20262038c1070136020c097801d039e1d0c53785ab011a4bb403841cf800e026c3a2812f003a16043e98121229605fc6d2831705920c7c0e882291bc504be00985a7004e05cc3a1812128a63fdc391914b167a49543a2817f2985041e0838083025e0d0c1c480131606020c0e78b79013226f20e7c0070106004c1a18b031dee3112038c0071b4a06cc71182c900e2012c6858bf0830b001c6d281b31c460b2403883831799058e1af8021018104be010926e8243001c3ae4099800e3fdc5ad8c448107007400980830d7202641c88399025e1bcc09089bd191e058c11880c1002a0afc123803f17f6018a0b1c18502c608d20c2c0070242004c14081d7079200549ef85e7058e0b7a090c6b3039e048431386a302f90486003809b046a015c16182c509fa0f041dd80c5030a04843ac89b50a11073e092809b0173001c05c412f804e026411887010026020c35986bf025e073c0ec8b2f0e86169c0fe870f0a7d07f614582bf0251073e003812f28a6026411582310e02020c1cc83910d7e0a4400e845311c60f54a6183c1077607f44b9820b027e24d429c8206825f020c35c86b30c56201c0e6870906860d4415e83b08133020c04c812f04660ae4144412f81061ae400987450132073c6249337025d073e3a286bf003a215448c8351115a46e411b40998026020c35c86b30e8a1bccaec8aff039a1c2404c817302fb40941c54099813208cc0b1c2b90181020e04180130df241643a295d90efa058c2e985a3191e31241e582ed0cbe03020b1c6f901061d14aec832f1a0a05f4097c19f048a0eda04cc281032d020e37c812f01061cfc009857f22a202644de819f0b76427c122830f0182088c00a40998066001c04c412f800e004c391872716062cf404cc0b906ce280404d40838df2004c3a1918701060264200824511da0e9204cc6f902e60052041c08301321be43a18173230e2e0c019845507164dbc463865f0ba60f2c4698162813302640eb810681331be43a182e926de17e48c3938d17061bfc04c822b020f09140604099802602649cf82d281330e641c88235033e16d4ac480151c0e165ca0284990a660262041c6f90e861c24174936e803b1c943ce801d0e861d2c0419383059a) (ReplayFast.packedGroup 6 0xec03c808d00320b7c392803300ce1d2200cc07900460054006803f003225dc16a8027026e037200cc01900761e74006801500f2023402d8163004600fc00982e92042053c29d8135026e017401383c716061bc41c4926705ea09144ff89f70d52274202ed331060e249c3a4401980761e74006801500f202341a6805b02c6008c01f819f05aa16d42e98019026a04dc8108d3f076a11d409682bb2a6e01746c38b43049a4cc418386fb0e92560c9ed407980b600ec0b18015001a00fc009807b028209e4014807903ae25dc1254079806600ec011801505be1c9447b8067a6620186013862306e5016e1eb803b0f3a018400680150046016c0c0817902c600fc009819f0b6a16dc57e82010b2e3924125824f08ee550481581730df501860068015007e058c011803b00b6050409d8179035a1cd4394872306220f3c4bb82450295016e00a82e925ed00ee0b18023002a003401f80131392009c32f95d9165e00ec02d83ef069a043a02dc9c9004e5764009865f165e46a201dc023002a272401395d90026058c32f8b2f23520ba401180151392009caec81630cbe00ec0f0809f00661a32027c37b12f900ee1a48397009e17847ef801f0f260054006803f02c6179c09d8ad50282017401d404f803e1e4c00a800d007e013c0cf85d302c604ec0a080b90075013e00a8793004627240b1804f003e04b429d80b90f26008c00a800d0026009c32f838900b605246a3405b803e1bcc3c9803f1a7e258402d8b4318ba0faa027c0b900ae008c00a800d007e00c40b182b3084e07e40a48179030207a41f887190ec2067c12285b50b6e539c6c39331070e341a011c00d04fa005401f801302c60d841a68729011a0da45c6804f00fe008c13c80ab026a04dca1491c10c820aec185404f840e28da011c27d069a0054096849905d2019c679819e801b004c00a8129004617840cf80330b6e00340b180ab009e0d840a0814703063fd45098b2301e20ea46a6805d069e1c8c393873909762ca403087c3006101860818061003e150403c8e5080c30e2437c404f971a008e006804f0bba04a400a802302c602ac15d83a9033e05342db85d306c2407c1ae835b10ea13fc2cb81310a664af43a0873f003e04e406a865505cd008e0278129002600540b180ab0046039c0798a130565008e09481630156013c2ee8015027a05341b0834d033e0ed41aa83530e5250a42e99375203e009c43a84ff0cda04c429992bd0b2e007c011874110c202941fb83bd01c5013e0068129002a03f40a0814702c609e4030814d057600540cf83b50b6a1f4c027414d825200540a0814702c609e4030819f0b6a013c30b814b876e0ed207ec2b3026204a400a819f0ba617540b1901f220604041228977004e033c37b801081c70cf40f4400d801a04a40b182bb033e0ea42e985d500ba038c14080fd250e4dbc04b40fd8252058c00682bb00ba038c1408015033e174c2db85b5075202ac009809707be2c0c9b785f92a6e0fd410280fd06121bdc39d813115fa0ac207ec205074d038e0948163001a0aec02e8015004e008418381e30bda0f64a9b86d9174a0e9c0139331085206ac296842302a20a3c0fb834b03b5017612a88ef004d00360948013002a058c055800d004e0c3c50d8a1306c900360b1805d002a038c006814d0066197c32a80cf25324a1c346936f2bb20b7c39287490b06025c79982450351038e0b181290156004c00a830f005204dc1da405d81c604a4009801502c602ac02e8a1b142603f4160933126ea23ea02ec00d00be01741b68f41058103f609481630156038c009801514260b049f282b3004e04a409885330dee19040a540e38252004c00a852d006204c418782e908060f8c1a18a1501c6286407e8021013e1bdc013440382c60c04201865503360e9a201c01500260c3c09480ab14260ba40138365a6ea0ed21a1c53307c602ac08080110dee0d941a143e3815a030437b89c8861f04a402e8f410032003416a8014825304a4187425f8846097a1e8d141056e0c3e377803083c3026c0f081c485630f44018417b82f60ac2186c30f0ce20c321e8c3a70376255a1bdcb1f068107e658883a683830a3c0e0848903f10cf698589be82f70cf40db817b137d0cf64c3867912f90ac61a0867903d109a61328269091a098a13dc1c304f61234158400f894a003c0b243058a760592099c26708423ac2087c08d146d00c6018810f02de0aca087c90502660c1419e8031129224c44a584ef021e25121b9c02725360302099c33d0062242c182893107a225241b9801d02660e641eb4133877a04cc2018d92862b007400f4305860a0cf4018894912160acc1de8823072604f40a489451b42252c18a840906010c5619e830500620acc45d8823029225241de890b027a25146d0894b003a04e41c985ab062a016401986cf12821f5c33881650a521db218ac3930e520ffc9574305867a25243cd84150423007409c4031867a005420b834f026e04f4202802308c61fa4482837b060a0cfc4a4936921420ef40188705128900c61a78137042210142f085d3029a168c18a83e30061105e231894912960ba445c441592921e5c4a5441188ee0592111c6730445103e15f80c0810f1bec10180ac800f001c04341a1800e068214ac007052907ee00381fa881b001c2b04407800e)) (q (ReplayFast.packedGroup 6 0x39cc2fc8da305a21a7419b84a500ae0c82031c1c7002a011450c804b00fe4e74019801f05be018c0cf85d3142a4dd407286d30692427c46d8b8d07562ca40ec836080ff00540e3819f0ba628549ba8349032e00cc00f82df00963d6c0cf85d320fa0394369802f230a00345c6807f1f76083411b869d024e07ea03fc2df0e89018e06781c48097067c2e9801500fe0d241988eaf05be005400f83971eb600cc0258041816200fc094402f872e00cc017925901ca45d466b85930a260b7c020926b00c501fe02285e680c7007c019800d02520c24118837280830af436281ce805f406c00f8033005e0034098809300820b7c675809e8083004c00a802f026200fc50c812d00c62e34060802703160f3406b800d160204dc56c8f5b012628540cf85d30b9216dc00f80330bc2010418482e726de1adc39f85f905a1010636c8027209e04f400f86f100fe1cf41178041077a020c1f3809d053e026204ec261020a098a04cca330be628ea041c23f055e09441be81d280ff4f3c2fc808280c70054009801f02620034118830905be28540cf85d300c5012e0679172805f005402581650a7600340498073003e0b7c0098a15033e174c9ba803320fa1b4c08183ab0caa03440174073801a3d6c019802706e64a645858b8d0419012e00a8033090a14f40098a15033e174c0258063800a01060208986809701740cf85d3002a00cc2429475003e012c013405d833e174c00a803f024e179a025c42303a10016006804b06920cc450a819f0ba6440c2db901b171a00cc09e804520fa4dd456c85e714320d3c1d59259079a4e7c02e83bd0009017600f833700ae04c4049801880af007c0818019090a14ec16f9421005e084c1dd8246805f3c3c65a83791e5900660b28e15108a225c10f907f04110016061907d0032015c098805d0a2a14ec0b2800515261c648758e150ed6089442285af2b562a42002c16500ba000456c820f003217840178099000a04bc598822b051e0a0c39d83190545015e83e8019012608c40938165038210a41f6840d12e20cda025c349066228540cf85d32206406c1e0803b007e01ec2f38137075623bc12983f9004d00d60f481b9137d008e2d48164803f0c5400cc793003e0a547fe8019171a0aca00fc01900e60f54052801f073206cc0aa837100e60f54025821f07ba1c8402b81e90ebe1d8c01182e9077216740df813f108a0f4c40a80692762079c1fa402387320dc411882e90366015c02581e9043e17643af8763003200c41dc85470b3a06fc09f884507a600cc428806d20fa11c4037401f803e012c02b81e907820cfc03f80730f2631cc3a2877d279e008c2d185d3191e1d2c4de8b2a8047012c02b81e907821d8400c803100fe1e4c7218d050b5601c40d9828106ee046463e401980e60f5402b801f009607a410f87610ec60f0401181650032145429c853307860cec23986a911120f242e98694803304c400f8057009607a401983c3004605941e0876100fe1e4c03480190b32168c2d583b9036606fc09f884f1166107c19d906f22ea12e410482c702a6315c1c1806307d6030cac087010cd602cc0448035273e01c200cc01f00ae012c0f483c100fe1e4c3808b0300d200cc1e1802302ca1e4c3a5837104fa06cc00c83b9027e0274a24800c8033015c00f804b03d20f043c9874310220304125874b04fa00cc011807f0ba64f9c0a28b0100320faa011c01f00ae012c0f483c100fe01cc3c992fb11d214ec0c6888f14e6024c01140a585ba0faa03fc8f500361e5c47c4073803e1e4c0084035803e1e4c01a839920e23ff400893ce806b0acc01382c70366054c00f80570f2600d4a259449072256040b285a3047257649c683b900d2022403980dd027e0e7c1e182c918ae0c9c1898da8806b040c3c9801f0022083c16386d900ae0a540528035011201f405c4035851201fc01a40b9804e0304009812701561bfca91840f04060a241c48384814b040c060820f0db208d4008828900fe00d441391590c8100d66638cf9181e1854135803503c9027e2118112811b066c1138dbd043a2e72043cbff09163c1a03fc3db076209fa03dc015007e0b5203cc29701760e2c32f82d280ef10a40e0406fa9860592033c5df00dd017616f80a480b7129c0b2403b80b6000403b805d0076059413a8107053100ee033813100ce14ec09c805b000202b40948203007501760c2805b80b60ecc060405b80b6017400786251485017602d865500b6029402e836b05fe0b7c037c75709b50176067805b80ce016c037853b00ba059402b809b1f260742037c12b04061bfa02dc0670dee003c019805a80cf00c408f812303d601dc136825b0002086c0ad8a010caa017626c86f70a6a01bc0b2403b8dba1b94131400580761bdc00086f5004e01740028031023e00c408c81ea800b1b6408185390a763e4c0b2827b04d2019c0f58285013200dc002406780a20a7c7d68a3080bb00ec37b802700021bd4077805d02ca01dc24680670a7209d47c9829880ef09d40f54067823e00c202ec00101de183c36c84850a7600c40c2805d0c6a1924434886b017e216c03382d710b9019e14281eb0cf6099202ec1c3022e0b3a01dc1310075016e09580870c4a01da01dc123006100662d1854b0f8e1c6c57f86ff0c762ba425089951ac900360118015001a) (q (ReplayFast.packedGroup 6 0x60e06b8182840300cc54b41fb804a48b401441f98f0e03ea0fbc1b5058d07c62ef80fa83d71b646a941398db2095a087c10f027101ee36c807a82b71b640ad41e78db22b7a00ec01d0271070e0e1813882631b64098404d8db20132030c6d900c1079636c8372839f1b640e741e3874604e2008c0110271078636c8e7283bb1b6422240b3816604e20edc28d0271033e36c80ce83af1b644e141d18db21dd20e2c6d909a5070636c83e8836f1b6485241af8db20eea0c4c6d9035d05c636c8fb682d31b6432a41678db24a620abc6d90cb9052e36c9286826b1b647a2411f8db21b4a088c6f702710436379813882071b6436840fd8db21b3207dc6d905bd02de94a810a815f04640888c12814b12345bf407f9c9e06245de405780fe012c24680568107042c3768112808705c4041848905e10106ac48102807302943d480a505d201240208039009203040e580f701f6010c153819b02ae0e340cd801f016e0b7c2ef8785084900e602480c101ee0aec01c40a5809203dc057804301820adc01cc039014902be07b80af01f718940cd40f7823e04d407b80fd09b21894024837281ef04d407b814b02ce136409886f70092043406080ab01f6017c0e6410d803e04320b3c245009203020aac94d03720bb20a6d3d3069a2eea0a5c13501e603dc0248005029606dc060414b826a03dc02481cc8287135c2e98108821f01240878389004d04d608f862509b2254c80b810e823f012401340c5838a1bb43718262816f4e3c4f78138816b0c440cb40498c5a0124057cea9033d023608f811916f901ee3a2887d05bd01c607e813880cf083c006402b888200ac5d8806700e22f4c1408239001901c603881390dca2f42038c0b700ce2dbc04680031f0220243e481dd028600ac5d8807105022f4c36c83250ec22f5c5e8860f23962f5437a80af00f6083c1de8302811b00ac5d8806700e20a045e98b6f0982132405a8bcf0c5a01244a9815480e305340158bb1172a1b64033814307522f2c20980710fc2200c046830280e32dbc9098bd080cf2dbc1388142805708ec0a58071047600ac06081c7156e02b432c8627000a02dc31e860b05a628340628ef705860d8c14480af00ce27ca05bc237001901c611d802b0182071c315800d046e18f4056865900e100ae09a8bcf17aa08ec5b78abd014e083c27287f91f0202dc015835e826b2f5411d8b6f018202b4053862709ca1fe47c080b7000600ac01b84c1179a254c5e88155038103d601b881e80f738441f9819a808b06c40eb81d11fe6059c0b481351fea09e407a834900f6011416c85f903b308340e641d183a2075e06080451fe604d47fa82d483a33fcc0b381351fea00140d880ab04f201ec07d804507a2073611a800c838b07fc36f82668013002418d8b9a838703f40b941c18dbe04e2026c139009a148454740dd81ba016a0dbc641025106ce2008380835b1a740f841ab8a4a0d020d4c0930061068604888ba82ff04dc0bf82d482a3054409c419b8cc21bec09c40ff882203cc07f418d837600120c1c1830271062e0aa8138830b1afc09c40df81be04a20c1c0fd030310440824179872216ac04790a682e7035c208810682cb41ac6a5416388221432081c103289d056e08195948263040c2a040fb820603ea018c131006104b6096803081e703cc018408b811600c20aac3050061024e04980308123024401841518a6600c2093c12700610226044803081cf039c018407d80fa00c206fc0df00610386070803081b7036c0184005800a00c20a6ca3d0285014e029828682972c9c01d41458f2e3522097c79719cd04ae70d811c805b096c0164025804a22da091c2f905ed043e242846682131214234410789520592082c4a102c903fe251816481fb14bc0b240f789360592079c53102c9022e045816481df12640b2409381260592072c49f02c9037623c816481af169c0b2400b8e42002a06ac0f706fd03461df803a81770e540cb83ff1e6500764dd82c7077a007c4b8801d138102e6122819680e701cc5fe408f811e00c2058c51b250902be14980a5825600c204fc0ad04f204a204ecded066a3c5204dc35725bd020e04182711641020e14c826d047d01fe057803a80f326ec4c181b7066d01ce78b848d1e09018e793805d980a123478640578212348c15a404b8212326c139829880830924060402f987e302c5598c2e8033007c00c4005805e0074002402f839a001680d80048033026c50081c4800b00540cf85d30b6e3d6c019804b22ea0034009904b142a00148818d05003201149ba862b27022cbc2fc86d70906303439d80410df10066025800d000a067c2e991751eb6009c060936f0bf22e3425d820d279e08d439e805d0dfd001600a8019005e00140f440418c4e0eac03c82808033012c006904b02ca00540099175005e04f40cf85d3003e00cc013866d00821bdc0988b8d007e0cdc50c83cd003203fc1978975063d0106009801f002a0e5c7ad809b00ae3abc0204057803e004c00680151eb6035c5c682e7026e3ccc58085f92265012e017819f0ba6007c00a803305be012c07286d300ae0034013807324aa024c0938ceb13de068478240578096039436980d705be00bc00a813d033e174c2db80330bc2071c022907d142a286456c9375079a01fc9ce80631a0a4e047fd87370e7e) (ReplayFast.packedGroup 6 0x2a3a036c103001501ae07e800a80af191400540438f2a002a020c79b001500ae34f800a803b0b8c005401b85ca002a00cc0fb0015005e0198a2e802300cc00580cf0445002e00e8041002e0cdc019800b003a0044034834100861c4caed884f083e21fc5c68208802f00cc00b85dd0036004402185d3010a1f1c00c8182802f0074005801703ee007419d8b8d0066006c00e8341003e005c104802b059a1124108821e8057010c1d281b321e248ca00dc033003a0d040f486790022010c1e080010c4604941c5865f075d004600e81e9020e0ba4019801d0422087c0f4801b0682010c0058017066e06fc422883f00221cf439d802b00da01ac0e183a7067608e45a680b10c564cdc50680b9059900ae02180110e7a00740f4800b066e06fc427841f10fe00ac1048383074e08e49c0872d00810046019801d03d2002c19b81bf108a20fc108821f0682007c00b8011059a02c419d81c3035601b42278bfd01ee2fca021c00b003a0ba419b81e9002e06fc38c884f083e010c104887f00d20232021cb8d0083007400581f7002d007600e800a80730054012c15d2166059200cc013002e152c8c185d30b46238c7ae80410e3a1cd40f1400b8032002c1088988801700cc00c800b12d225f44c385cf05da005c3b8889b1076015c0128bed13021c4c257851b09de260c08c85d30b46133a012c033003225f400f89870ea20bb400589690ee2226c4249111004a00e42e7805717da1c4c47184ef1305009600c82ed002e0b844b1400b80164f941fe800a8033002c1088013003207a410f8751002a00cc1a08ff5079a41ec00f8017028e05040788b230676351416640198066002c00985ab04223fd41e690ad20f6007c00b8067003200945528a9313f209043a883991c7e218c509813d01d603a404c8d45153500960058067003200941cc839313fa13bc4ec40258016019c00c80130b563fd41e6907b20ee218c09e8147028205140788b23040228e44fe8a9f28ca025200cc033002616ac108907b018642b40ae8a99154e27fc1cc8e3f2882218c5098069012a03ac2788aa08017010c005801700321c4c8a581b902b1006601980430016005c1088071003226fc4d989c10b9e1fcc44a884d004a4d541798990804b00cc10889c1137e1d444d9800b003e005c963899d1a8a26e485680251cca26ea00cc0430032002a038c2110016005c0dc8033137e26cc4e082a91341002e019801f002e0e841a0839b058e176c10881e9043e173c3a880710796082483f87211136227444f88a10c9e212442190ad066e151c03f8f350e32156403b86771cca131422884c3030616cc19d81950326031c94784f30ade156c005831d0a9101fe019801f0422087c0f4907f1136212485683370c9e0d042e7844d00ef1c642ac855d06520c747014071806605841c9872900e2174c0a48f89078a229c24b4071858e00cc19b8211043e07a43a8801b0682007c038889b00ee0b349ad807f0676009422d810880ef0e4c0b0807707f619e41e0949300024dbc12e407f8066226c41a8211043e07a43a88341003e005c1f0935b0ef20cec2b88575030606ac2279545092501c601981e90e32084410f875100360d0400f80170c9e21247329277004a01dc19d82cd07c23512012c5ab00e2009203bc24507f601dc17580d480ef0fec12280a10eb2076a02bc3bd130d00e60c280388087055400b400980120722012c161082217740c181730e520e4c7e590e1093900760dd8016803306e400bc01f001a005c02b85ab073238fc03f40178066003400b8005004a007406883bf003205ec04480930002044405183b3008500761748033000a013c0128017077a01dc04f818b042201e44b892b70039027e0068391000a08441a48015006204b4044817f068901de0198025002e0ef4184809f01960ba40878076813f009407b811108520d2a01dc031011e038a00bc017000a015c0714017802e01fc00280e2802f00540068013000a005c04080e2804b00ec05980c1002a003404f8005004a09140cf85d3203e084414483b5026e3ccc0a785f901120762059c03b016602b404f8005004a008400a824505aa04dc1da8211051102ce0198021013e0e3c025c349002a065c09b82d48077012c01d83c103d1012e02580198066007c00c8366809700cc04f80050166062c0888027009e4664025810d833e113c2e98078816700cc04f8005001a022404981e9078205ec00081250086028e019932a813f027c02bc033215a003400a808f028e0cb40188019031604440848056813f004c006801500fe005c040407f801a023c01880f7031604a400a8141028e083c00f80131426027c13c80a30222043403f8f9919f5009600a80b30e5200341c890c5219200fc01240b381660b32083c3c1007502ce0198341042202ca012c015011e08c4116802505a902ce08380b30029041e0c580cb83520032059c01302a200c409e8107019617740a88729000a00fc0068391016601f41a48397025a3f7c06d816b005207ec09b8879012e009c389866d003e038c03c859b20da1d4410f410782f20032065c33b02a200140fa80d7095e007c00282c7043e07a41f080cb0d524d8c44f884309ee11c40838203812600320fac01f0a2e11cc163821f03d21d4427a4151803e00140a8818b058e087c0f481f50675)))) (q (q (ReplayFast.packedGroup 6 0xc01480c10012001c0164009800600a40048083006e01fc6fa83351e4100de656811b1e2d002600481191959002600180c102a2044408c8cb500120594609402d9e56042c19a8df8800700a400180b70c4e04d40a281a3195a39547948c01014e0362001c02900ae000c3138135030a05140d18651022232d472d8c07014e00b43e08f8d0485000e024807f03e6000c02e82310019000e09580491e1a00dc028820f046208ac0c38e2f022e00bc370800280a304ac05681ad02d2016402a8e2f030e014408b8075005e02f202cc27d01ca048202bc0290cda03c405b404ba8a6016a014c01f0e7a00a4311814502fe188c0a4936f2756174c0ab4029804e007c00a8ffb0c561cf439f812d009600a40fe807f0132021a025c04b0159014e019806e809706b402585010251012e33281a901ba01ac361806c807b071c06d80150102012a017c027009204540178cb101e232b2017c00d004e01246ae802f0a2a003c1188308805f132c7938613035a009c10780491aba02b44d1806301e60494717863521da192c3df402980e607f2007c00f024e003400a820f0126022409e819f0286174c0148069066e02845db844f208e416c0038cff00a612c40548e4e8053059c0f4400f801e3c740788f16801f2d5400280cb072e00341a4808f0112013c0518fdf036e3c12004c0c3000e03f40574007819e01fc07e8111000e1854110800900ca0914014802f194e32d407b8c9f007a1f7c3f080bf10062acc0078c53193204940b5863d07fe03cc9e680a4805f00a40048007019e04d4030805700b203dc017405980fe033c09a8007001200a403086150442019419a8ca480af033c30a822100ca044419a8cb2805f033c09a806100520914003861504420024032865f005e015c01e87df0fc202fc4018ab3001e0164626402f819e04d40308029000e1854110800900ca05ac3c3802f00af0cd464e402f8c2a0884032803d0fc2200c0078335192d00a606780070c2a08840048065022203f403f826103de047407b8299007a1f7c05f87cb15660b3c092816b09d61e1c15282a101a5003e20982a105f5002600780cf0012001c006808900fa049c09a81cb049600a40178061033a0ce410b8137064606f2017c06106660c6c19a8cc1026e338a007c129001a033c09a823507a2017c11c80ab02a208341ac882f0769002632f802f0376001c09a807f00ae003c0308009066a032202bc65f035d00be003813500fe0034044802f0276001c09a807f00ae01841568339042a04dc191821880af04d4199831b066a018474381371ad500be1378061066a340a003c1b30406197c0d981af0222033c09a807f000e37c461e8de1005e361402b81c31995015e03f8135000e06cc02b80fd1bea04446f8802f1b0a197c0d78de1019e30f401b81d3057e108c086829b1bb201660bd80d4805f04d4030805902be08bc1ce8dba800f197c0d981af0222033c09a8127001a001c6f38259199a310c03080f51bfe1f144e28ab31b1608bc1958dc0800f06cc09380570cbe06bc09a80cf000e00bc11f8d831992108c14e87a7156500be02b8007033206cc093802f079a10640d381b10166113c17482c4805f066407e8135005e108c12f823d04a20b2c15e813909d607b2017c1990366049c0678135038230bc505802e8383066407e8135019e03d43e289c51566363c0058d80833304d406781b3001a08cc044812701fa333c0cc8c0b1986108c01b810d05220a6c663878707221d94144410d85f6201440189c50f5a533c8da40078366003403e808f024e197c0d780fd026a05ac15c840b000e043402740079bd633243c380071bad06ce08880cf026a06cc0e080f71b4e04a485f81cc838306cc09a865f00fe2e6c24681af1bc106ce32f81b3037706bc0fe41b3819e04d407b80f3036606ec092918103822e045cc8b671722070e01b8a59103d070607e8b750382333c6058cc303861ec466441c385220a6c09c8cc6838352a43db87b9017e1eb440f802e837704446f38b9f199a310c01b82290af106ce09a81b2836f113c03c41b3801a08d40028640835f189406a414b8c4a052c0a281de80df04c407b841100dd002e0fc800a835707c4005415b83d6002a041c083001504e609c800a80f701ec00540338066056c00541a9801600cc0f340c5818a002a098c00b006604c2084c03302110136019804d00150186005803300c1013e019804e832b002c01981e4832700cc186800a831700cc0e7800a82fb05f400541898416002a0c2c00b0066078208ac1150015060e0ee800a8247048c005417f96ae002a067c033019e002a0bdc1d7001505e633f800a82e3084c005416b83a2002a0b4c1c50015059e01981c1001505960db800a82c356f4005415d835e002a0acc00b006606220abc00b006605c20aac03320f90546005803302cd053e924800a8297055c00541498066052c0054145801600cc8db413582d2002a096c0330f8d049609a800a823f047c00541118dbe002a087c2f90015040e177800a81fb1bac00540fb8d36002a078c6e5001503ae339800a81d319c400540d58066208400540d1806625f2063c033153102e60198a92816700cc1a340b1806626ca050c0330681027e01988de81331ba4005408d8a32002a042c523001501fe376800a80ef149c00540718066) (ReplayFast.packedGroup 5 0x443b9802b010a006c002801f0032003c00b88bb005a0e64001831705b60a2c0b08350805b16ac0c7402b8ee600ac08f8171005a001400f8019002e068414484071df9005e00b82ec805b1dcc00f8019005900ae015801b01e500ae00887730032007c20880d7002e05cc082814b005601dc04882ec8057003c78e8123012a064a00bc0170056005c00d8004805b004403b87730262057408f8f1e80571004012c0450029005e00f8025002e05bc071801101d21dcc00c802b0a2a04c419d800f00221d442e780e901ae12bc0bc8839111a13343b3844d0e26012a015c0110ee6006419d808d01f63c7478f815102b5009600880170ee602140128019035207a45fe817500063aca012c011010a1dcc1638019036a003a00bc2c7002e07dc010c0f30195005e0da80110ee60064017801102de038c04287730032003c00681290006576406a81950cbe008401e4011840200440b7804f01420634008c0d10022027c0508041000600541de8141028e06e4058907b1fea0094591804d00e204c400b802b022604e40994011a15a02e40508011000a02c400a813d000604bc06387250bbe00542d580130692067c2db8afd049602ec2ff818a80531d243a287250031000e0018739005a1d0401488e30092174c0ac402d80061d04001802d002200dc02381ab069a00cc09880530822165c00a803f27a5011e0238003005a004401b8741002a00141de81ab0f260d34881901f003200341c8816d0b2e0154094842b00a1015609e851501de08c40138079009e19b43b6405181f2040201bc02d006e00140148047019601440c8807880a302140274037821e00b60018019006e059c016842b0037006c1664037814200dc1748336806f03a401b80030e8200640d587930052154c38c80510a2a023419d841102e606040a580910126022c0aa8b5906c2053404d827680a3001416387190b9e03a41b880510fa2210402382ed110627c409f81530b3a05dc2d7884b00d220f408384cd0856113416680ff029e0cea028c64f037e011c17640378142005401b80478732003201bc003035600643a08739033e16dc2e980e9006e06a4023813d010a001480f800d072205b407c812900d208c40608079000e2eda023c0010782011c0108026808f10ac9e9859701f22ccc23f847d25de083466982cc806f067c2e98037010a03a40028029008e014478d8f0119463c4438c848d03aa09f403c405180a20e1c118803080a300a402880070181014604e81fe808f00fc0184037808e0422004c0cf01d60022001c01f00ae000c016c0cf00130f0400040038006015c014800900023cbc19a8dfc8013)) (q (ReplayFast.packedGroup 4 0x1e0a28627000d008608180088037036c07080151426038a007c39702c5001e00880010012021401380c1000e033c0ca860d00ce37b465080650306039c68040038002000c0d2803b0019000e0dc800880030024000801b0082000c062808300160c02000c00f002203a400d80010042035400180d700520ba4682400f8012004400a813d01d2006c000802101aa1454020800f0eda0ba403c8d05000601ea010c00900221454074801b000201040078623000601ec01480d70b460f9403c401b877a0022007c009077a006c0be4009802a003c004801b058e07a4001842b059a1c943ab85df002600941ff802b21e2065c12580208057004400781e901d2000c01582090e4a238c19b8719005a3aec1ba8377074e36c4176402d8eae052479980bb026a025a015c049025a025c17e81491e650096007800900360b1c0f4800308560b3439287570bbe004c1b78021833e004409e80e9003e174c19b87190042166406b906d010a562a010c0110ba60cdc2db813d01d2007c57e82ed075a06fc44188450b5e20fc0a7833b00420214823400f801e087a004c00903d1006e2028024803300540098a13011e037a00bc011019a0622007c1e9002e42b419b8011001e010c00b877300323ff43a885cf01d24fbc38c8767111a082492182c6801f) (q (ReplayFast.packedGroup 3 0x2001c01b00060044005800f215a0074003801f00420012003c017000d001607680190019000e0028007215a00cc001801f002e0072000c0050001001e00480050002001c0098009015a00340a480cb024e0d2400a80230556050405a4007801a04a400380928027004c0558015001a00240028081000300040714009821e002200fc001153d00760008aa4803700044c34011803a0022005c0011471001e04a80068007000c0058039001f000401a400b8006001e00480011499000e0008005000622d400d800f006200440018005003e001c01780270336019c00480011326002c1188300800f001c00484230189) (ReplayFast.packedGroup 0 0x1816f0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33150 : (runProg 6 (evenMask 217) (s33150,get4 s33150 0) p33150).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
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
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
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
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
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
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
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
  intro h16 h24 h26 h48 h70 h78 h88 h90 h93 h112 h116 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s33150 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3545,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z980,Z5423,Z980,Z980⟩,⟨(R u93 Z1612 93),(R Z6877 u116 116),(R u93 Z1612 93),(R u93 Z1612 93)⟩,⟨(R u113 Z2516 113),Z7488,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z175,Z3830,Z175,Z175⟩,⟨Z1128,(R Z5788 u126 126),Z1128,Z1128⟩,⟨(R u107 Z1830 107),(R Z7000 u70 70),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2763,Z7716,Z2763,Z2763⟩⟩,⟨⟨Z352,Z4741,Z352,Z352⟩,⟨(R u24 Z1226 24),Z6334,(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨Z2032,(R Z7158 u116 116),Z2032,Z2032⟩,⟨(R (R Z2892 u88 88) u116 116),Z7819,(R (R Z2892 u88 88) u116 116),(R (R Z2892 u88 88) u116 116)⟩⟩,⟨⟨Z606,(R (R Z5037 u48 48) u112 112),Z606,Z606⟩,⟨(R u26 Z1425 26),Z6733,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u107 Z2229 107),Z7403,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3238⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3599,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z1002 24),Z5543,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u16 Z1637 16),(R Z6909 u70 70),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u49 Z2532 49),Z7539,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z193,Z3885,Z193,Z193⟩,⟨(R u24 Z1156 24),(R (R Z5846 u48 48) u112 112),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R Z1884 u116 116),(R (R Z7022 u70 70) u116 116),(R Z1884 u116 116),(R Z1884 u116 116)⟩,⟨Z2801,Z7738,Z2801,Z2801⟩⟩,⟨⟨(R u16 Z371 16),Z4798,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u26 Z1315 26),Z6434,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2059,Z7200,Z2059,Z2059⟩,⟨(R u43 Z3018 43),Z7842,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u78 (R (R Z722 u70 70) u77 77) 78),(R (R Z5253 u48 48) u112 112),(R u78 (R (R Z722 u70 70) u77 77) 78),(R u78 (R (R Z722 u70 70) u77 77) 78)⟩,⟨(R u93 Z1496 93),Z6791,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u107 Z2270 107),Z7422,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3299⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3682,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1065,Z5664,Z1065,Z1065⟩,⟨(R (R Z1676 u80 80) u88 88),(R Z6942 u70 70),(R (R Z1676 u80 80) u88 88),(R (R Z1676 u80 80) u88 88)⟩,⟨(R u113 Z2617 113),Z7599,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z273 u14 14),(R (R Z4350 u48 48) u112 112),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1191,(R Z6044 u70 70),Z1191,Z1191⟩,⟨Z1943,Z7051,Z1943,Z1943⟩,⟨Z2827,Z7769,Z2827,Z2827⟩⟩,⟨⟨(R u78 Z486 78),(R (R Z4878 u48 48) u112 112),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1361,(R Z6582 u116 116),Z1361,Z1361⟩,⟨(R Z2099 u112 112),(R Z7243 u116 116),(R Z2099 u112 112),(R Z2099 u112 112)⟩,(R u124 Z3097 124)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5306 u48 48) u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u26 Z1537 26),Z6830,(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u109 Z2322 109),Z7450,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3767,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1101,(R (R Z5763 u48 48) u112 112),Z1101,Z1101⟩,⟨Z1774,(R (R Z6966 u70 70) u116 116),Z1774,Z1774⟩,⟨(R u113 Z2718 113),Z7693,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z333,(R (R Z4632 u48 48) u112 112),Z333,Z333⟩,⟨(R u24 Z1209 24),Z6182,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R Z1991 u70 70),Z7125,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u24 Z2849 24),(R Z7787 u116 116),(R u24 Z2849 24),(R u24 Z2849 24)⟩⟩,⟨⟨(R u107 Z548 107),Z4970,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1395,Z6712,Z1395,Z1395⟩,⟨Z2200,Z7268,Z2200,Z2200⟩,Z3173⟩,⟨⟨Z932,Z5376,Z932,Z932⟩,⟨Z1592,Z6853,Z1592,Z1592⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7468,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3550,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z985,Z5473,Z985,Z985⟩,⟨Z1616,Z6883,Z1616,Z1616⟩,⟨(R u113 Z2520 113),Z7513,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z179,Z3866,Z179,Z179⟩,⟨(R (R Z1144 u70 70) u88 88),(R (R Z5807 u48 48) u112 112),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z1849,(R (R Z7004 u70 70) u116 116),Z1849,Z1849⟩,⟨Z2776,Z7722,Z2776,Z2776⟩⟩,⟨⟨(R u24 Z356 24),Z4768,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R Z1280 u29 29),Z6348,(R Z1280 u29 29),(R Z1280 u29 29)⟩,⟨Z2041,Z7169,Z2041,Z2041⟩,⟨(R u113 Z2924 113),(R Z7826 u116 116),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z5050 u48 48) u112 112),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1444,Z6751,Z1444,Z1444⟩,⟨(R u107 Z2234 107),Z7407,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3258⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3632,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z1008 24),(R Z5549 u126 126),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u24 (R u16 Z1642 16) 24),(R Z6914 u70 70),(R u24 (R u16 Z1642 16) 24),(R u24 (R u16 Z1642 16) 24)⟩,⟨(R u113 Z2556 113),(R Z7557 u116 116),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4104 u48 48) u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1161,(R (R (R Z5864 u48 48) u112 112) u126 126),Z1161,Z1161⟩,⟨(R Z1888 u116 116),(R (R Z7027 u70 70) u116 116),(R Z1888 u116 116),(R Z1888 u116 116)⟩,⟨Z2807,Z7745,Z2807,Z2807⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),Z4816,(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨(R u26 Z1319 26),Z6448,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2068,Z7211,Z2068,Z2068⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z7847 u116 116),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨Z750,Z5271,Z750,Z750⟩,⟨(R u93 Z1503 93),Z6800,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u107 Z2277 107),Z7437,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3710,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1072,Z5671,Z1072,Z1072⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6946 u70 70),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2651,Z7604,Z2651,Z2651⟩⟩,⟨⟨Z310,Z4384,Z310,Z310⟩,⟨(R Z1195 u88 88),(R Z6064 u70 70),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1959,Z7075,Z1959,Z1959⟩,⟨Z2831,Z7775,Z2831,Z2831⟩⟩,⟨⟨(R u78 Z498 78),(R (R (R Z4896 u48 48) u112 112) u126 126),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1381,Z6594,Z1381,Z1381⟩,⟨(R u45 (R u43 Z2114 43) 45),Z7248,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u124 (R Z3102 u116 116) 124)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5328,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 (R u78 Z1553 78) 93),Z6839,(R u93 (R u78 Z1553 78) 93),(R u93 (R u78 Z1553 78) 93)⟩,⟨Z2329,Z7454,Z2329,Z2329⟩,Z3380⟩⟩,⟨⟨⟨Z141,Z3793,Z141,Z141⟩,⟨Z1105,(R (R Z5769 u48 48) u112 112),Z1105,Z1105⟩,⟨Z1779,(R Z6982 u70 70),Z1779,Z1779⟩,⟨(R u113 Z2726 113),Z7698,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z340,(R (R Z4674 u48 48) u112 112),Z340,Z340⟩,⟨(R u24 Z1213 24),Z6296,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R Z1995 u70 70),Z7135,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u24 Z2856 24),Z7791,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4997 u48 48) u112 112),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1409,(R Z6717 u70 70),Z1409,Z1409⟩,⟨Z2204,(R Z7278 u116 116),Z2204,Z2204⟩,Z3180⟩,⟨⟨Z941,Z5381,Z941,Z941⟩,⟨(R u93 Z1600 93),Z6857,(R u93 Z1600 93),(R u93 Z1600 93)⟩,⟨(R u49 Z2495 49),Z7472,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3569,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z990 24),Z5484,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1625,(R Z6895 u70 70),Z1625,Z1625⟩,⟨(R u49 Z2524 49),(R Z7526 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z185,Z3875,Z185,Z185⟩,⟨Z1148,Z5822,Z1148,Z1148⟩,⟨Z1858,(R Z7008 u70 70),Z1858,Z1858⟩,⟨Z2783,Z7728,Z2783,Z2783⟩⟩,⟨⟨(R u24 (R u16 Z361 16) 24),Z4789,(R u24 (R u16 Z361 16) 24),(R u24 (R u16 Z361 16) 24)⟩,⟨(R Z1304 u90 90),(R Z6384 u116 116),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2047,Z7191,Z2047,Z2047⟩,⟨Z2942,(R Z7833 u116 116),Z2942,Z2942⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z5203 u48 48) u112 112),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u124 Z1448 124),Z6779,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u107 Z2238 107),Z7412,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3263⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3641,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1029,(R (R Z5567 u48 48) u112 112),Z1029,Z1029⟩,⟨Z1652,(R Z6933 u70 70),Z1652,Z1652⟩,⟨Z2575,Z7581,Z2575,Z2575⟩⟩,⟨⟨(R (R Z244 u70 70) u77 77),(R (R Z4235 u48 48) u112 112),(R (R Z244 u70 70) u77 77),(R (R Z244 u70 70) u77 77)⟩,⟨Z1167,Z5972,Z1167,Z1167⟩,⟨(R u45 Z1898 45),(R Z7033 u70 70),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2816,Z7756,Z2816,Z2816⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),(R (R Z4844 u48 48) u112 112),(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨(R u26 Z1323 26),Z6530,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2082,Z7223,Z2082,Z2082⟩,(R u107 Z3044 107)⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R (R Z5280 u48 48) u112 112),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u93 (R Z1515 u77 77) 93),Z6808,(R u93 (R Z1515 u77 77) 93),(R u93 (R Z1515 u77 77) 93)⟩,⟨(R u45 Z2311 45),Z7442,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3716,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1083 93),(R (R Z5698 u48 48) u112 112),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1749,(R Z6955 u70 70),Z1749,Z1749⟩,⟨Z2681,Z7619,Z2681,Z2681⟩⟩,⟨⟨Z323,(R (R Z4494 u48 48) u112 112),Z323,Z323⟩,⟨(R Z1199 u88 88),(R Z6080 u70 70),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1969,Z7086,Z1969,Z1969⟩,⟨Z2836,Z7779,Z2836,Z2836⟩⟩,⟨⟨Z512,Z4940,Z512,Z512⟩,⟨Z1387,Z6626,Z1387,Z1387⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7257,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u26 Z894 26),(R (R Z5335 u48 48) u112 112),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1578,(R Z6843 u116 116),Z1578,Z1578⟩,⟨(R u109 Z2360 109),Z7458,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3433⟩⟩,⟨⟨⟨Z161,Z3800,Z161,Z161⟩,⟨(R u24 Z1109 24),(R (R Z5774 u48 48) u112 112),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z1784,(R (R Z6987 u70 70) u116 116),Z1784,Z1784⟩,⟨Z2748,Z7703,Z2748,Z2748⟩⟩,⟨⟨Z344,(R (R Z4695 u48 48) u112 112),Z344,Z344⟩,⟨(R u24 Z1217 24),Z6310,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2018,Z7141,Z2018,Z2018⟩,⟨Z2868,Z7796,Z2868,Z2868⟩⟩,⟨⟨(R u16 Z576 16),Z5017,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1413,(R Z6722 u70 70),Z1413,Z1413⟩,⟨(R u43 Z2213 43),(R Z7284 u116 116),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3184⟩,⟨⟨Z957,Z5389,Z957,Z957⟩,⟨Z1604,Z6867,Z1604,Z1604⟩,⟨(R u113 Z2508 113),Z7476,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3575,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z996 24),(R (R (R Z5501 u48 48) u112 112) u126 126),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u24 (R u16 Z1633 16) 24),(R Z6904 u70 70),(R u24 (R u16 Z1633 16) 24),(R u24 (R u16 Z1633 16) 24)⟩,⟨(R u49 Z2528 49),Z7535,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z189,Z3881,Z189,Z189⟩,⟨(R u24 Z1152 24),(R (R Z5831 u48 48) u112 112),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z1870,(R Z7015 u70 70),Z1870,Z1870⟩,⟨Z2787,Z7734,Z2787,Z2787⟩⟩,⟨⟨(R u24 (R u16 Z367 16) 24),Z4793,(R u24 (R u16 Z367 16) 24),(R u24 (R u16 Z367 16) 24)⟩,⟨(R u26 Z1311 26),Z6418,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2052,Z7195,Z2052,Z2052⟩,⟨(R u26 Z2965 26),Z7837,(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨(R (R u78 (R (R Z718 u70 70) u77 77) 78) u80 80),Z5223,(R (R u78 (R (R Z718 u70 70) u77 77) 78) u80 80),(R (R u78 (R (R Z718 u70 70) u77 77) 78) u80 80)⟩,⟨(R u124 Z1459 124),Z6786,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨Z2242,Z7416,Z2242,Z2242⟩,Z3273⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3671,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1041 u88 88) u116 116),(R (R (R Z5579 u48 48) u112 112) u126 126),(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨(R (R Z1672 u80 80) u88 88),(R Z6938 u70 70),(R (R Z1672 u80 80) u88 88),(R (R Z1672 u80 80) u88 88)⟩,⟨(R u113 Z2612 113),Z7588,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4296 u48 48) u112 112),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1187,Z6006,Z1187,Z1187⟩,⟨(R u109 Z1930 109),Z7038,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2820,Z7763,Z2820,Z2820⟩⟩,⟨⟨(R u65 Z446 65),Z4867,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1327 26),Z6540,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2091,Z7239,Z2091,Z2091⟩,(R u124 Z3085 124)⟩,⟨⟨(R u16 Z785 16),(R (R Z5293 u48 48) u112 112),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1519,Z6814,Z1519,Z1519⟩,⟨(R u109 Z2315 109),Z7446,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3739,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1097 24),Z5755,(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨Z1768,(R Z6962 u70 70),Z1768,Z1768⟩,⟨(R u113 Z2708 113),Z7629,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z329,(R (R Z4571 u48 48) u112 112),Z329,Z329⟩,⟨(R u24 Z1205 24),Z6140,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z1981,Z7098,Z1981,Z1981⟩,⟨Z2840,Z7783,Z2840,Z2840⟩⟩,⟨⟨(R u43 Z532 43),(R Z4950 u126 126),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1391,Z6694,Z1391,Z1391⟩,⟨Z2177,Z7261,Z2177,Z2177⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z922,(R (R Z5358 u48 48) u112 112),Z922,Z922⟩,⟨Z1582,Z6849,Z1582,Z1582⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7462,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3460⟩⟩,⟨⟨⟨Z167,Z3816,Z167,Z167⟩,⟨Z1113,(R (R (R Z5781 u48 48) u112 112) u126 126),Z1113,Z1113⟩,⟨(R u107 Z1818 107),(R Z6992 u70 70),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2754,Z7711,Z2754,Z2754⟩⟩,⟨⟨Z348,(R (R Z4706 u48 48) u112 112),Z348,Z348⟩,⟨(R u24 Z1221 24),Z6320,(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2025,(R Z7147 u116 116),Z2025,Z2025⟩,⟨(R (R Z2888 u88 88) u116 116),Z7813,(R (R Z2888 u88 88) u116 116),(R (R Z2888 u88 88) u116 116)⟩⟩,⟨⟨Z593,(R (R Z5024 u48 48) u112 112),Z593,Z593⟩,⟨Z1418,(R (R Z6726 u70 70) u116 116),Z1418,Z1418⟩,⟨(R u43 Z2225 43),Z7292,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3234⟩,⟨⟨Z967,(R (R Z5403 u48 48) u112 112),Z967,Z967⟩,⟨Z1608,Z6871,Z1608,Z1608⟩,⟨(R u113 Z2512 113),(R Z7482 u116 116),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3546,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z982,(R (R Z5426 u48 48) u112 112),Z982,Z982⟩,⟨(R u93 Z1613 93),Z6879,(R u93 Z1613 93),(R u93 Z1613 93)⟩,⟨(R u113 Z2517 113),Z7492,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z176,Z3837,Z176,Z176⟩,⟨Z1130,(R (R Z5791 u48 48) u112 112),Z1130,Z1130⟩,⟨Z1833,(R Z7001 u70 70),Z1833,Z1833⟩,⟨Z2764,(R Z7718 u116 116),Z2764,Z2764⟩⟩,⟨⟨Z353,Z4745,Z353,Z353⟩,⟨(R u24 Z1227 24),Z6336,(R u24 Z1227 24),(R u24 Z1227 24)⟩,⟨Z2034,Z7161,Z2034,Z2034⟩,⟨Z2893,Z7821,Z2893,Z2893⟩⟩,⟨⟨Z607,(R (R Z5042 u48 48) u112 112),Z607,Z607⟩,⟨(R u26 Z1427 26),Z6739,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u107 Z2230 107),Z7404,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3239⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3606,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1005,Z5544,Z1005,Z1005⟩,⟨(R u24 (R u16 Z1639 16) 24),(R Z6910 u70 70),(R u24 (R u16 Z1639 16) 24),(R u24 (R u16 Z1639 16) 24)⟩,⟨(R u113 Z2553 113),Z7543,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z194,Z3886,Z194,Z194⟩,⟨(R u24 Z1157 24),(R (R Z5853 u48 48) u112 112),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨Z1885,(R Z7023 u70 70),Z1885,Z1885⟩,⟨Z2803,Z7739,Z2803,Z2803⟩⟩,⟨⟨(R u24 Z372 24),Z4805,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u26 Z1316 26),Z6438,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2061,Z7201,Z2061,Z2061⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7843 u116 116),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),Z5257,(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨(R u93 Z1497 93),Z6792,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u124 (R u107 Z2271 107) 124),Z7434,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,(R u124 Z3308 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3684,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1067 u29 29),Z5666,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R (R Z1677 u80 80) u88 88),(R Z6943 u70 70),(R (R Z1677 u80 80) u88 88),(R (R Z1677 u80 80) u88 88)⟩,⟨(R Z2626 u116 116),(R Z7600 u116 116),(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨Z300,(R (R Z4352 u48 48) u112 112),Z300,Z300⟩,⟨Z1192,(R Z6050 u70 70),Z1192,Z1192⟩,⟨Z1949,Z7068,Z1949,Z1949⟩,⟨Z2828,Z7770,Z2828,Z2828⟩⟩,⟨⟨Z489,(R (R Z4884 u48 48) u112 112),Z489,Z489⟩,⟨Z1362,(R Z6584 u116 116),Z1362,Z1362⟩,⟨(R Z2100 u112 112),Z7244,(R Z2100 u112 112),(R Z2100 u112 112)⟩,(R u124 (R Z3099 u116 116) 124)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5308 u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1543 u14 14) u29 29),Z6833,(R (R Z1543 u14 14) u29 29),(R (R Z1543 u14 14) u29 29)⟩,⟨(R u109 Z2323 109),Z7451,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3769,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1102,Z5764,Z1102,Z1102⟩,⟨Z1775,(R Z6967 u70 70),Z1775,Z1775⟩,⟨(R u113 Z2719 113),Z7694,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z334,Z4636,Z334,Z334⟩,⟨(R u24 Z1210 24),Z6208,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R Z1992 u70 70),Z7126,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u24 Z2850 24),(R Z7788 u116 116),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4974 u48 48) u112 112),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1397,(R Z6713 u70 70),Z1397,Z1397⟩,⟨Z2201,Z7270,Z2201,Z2201⟩,Z3174⟩,⟨⟨(R Z933 u90 90),(R (R Z5377 u48 48) u112 112),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R Z1594 u29 29),Z6854,(R Z1594 u29 29),(R Z1594 u29 29)⟩,⟨(R u49 Z2490 49),(R Z7469 u116 116),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3551,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z986,Z5475,Z986,Z986⟩,⟨Z1617,(R Z6886 u70 70),Z1617,Z1617⟩,⟨(R u113 Z2521 113),Z7518,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z180,Z3868,Z180,Z180⟩,⟨(R (R Z1145 u70 70) u88 88),(R (R (R Z5809 u48 48) u112 112) u126 126),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z1850,(R Z7005 u70 70),Z1850,Z1850⟩,⟨Z2779,(R Z7723 u116 116),Z2779,Z2779⟩⟩,⟨⟨Z357,(R (R Z4779 u48 48) u112 112),Z357,Z357⟩,⟨(R u93 Z1292 93),Z6350,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2043,Z7171,Z2043,Z2043⟩,⟨(R u113 Z2928 113),Z7828,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z614 u80 80),Z5194,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1445,Z6755,Z1445,Z1445⟩,⟨(R u107 Z2235 107),Z7408,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3260⟩⟩,⟨⟨⟨Z35,Z3633,Z35,Z35⟩,⟨Z1017,Z5550,Z1017,Z1017⟩,⟨(R u24 Z1643 24),(R Z6915 u70 70),(R u24 Z1643 24),(R u24 Z1643 24)⟩,⟨(R u113 Z2557 113),Z7561,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4216,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1164,(R (R Z5865 u48 48) u112 112),Z1164,Z1164⟩,⟨(R Z1889 u116 116),(R (R Z7029 u70 70) u116 116),(R Z1889 u116 116),(R Z1889 u116 116)⟩,⟨Z2809,Z7746,Z2809,Z2809⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z4817,(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R u26 Z1320 26),Z6494,(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2078,Z7213,Z2078,Z2078⟩,⟨(R u107 Z3037 107),(R Z7848 u116 116),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z767,(R (R Z5272 u48 48) u112 112),Z767,Z767⟩,⟨(R u93 Z1507 93),(R Z6801 u116 116),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u124 (R u107 Z2278 107) 124),Z7438,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,Z3320⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3712,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R u93 Z1076 93),(R (R Z5675 u48 48) u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6950 u70 70),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2652 u60 60),Z7611,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z320,(R (R Z4402 u48 48) u112 112),Z320,Z320⟩,⟨(R Z1196 u88 88),(R Z6066 u70 70),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1962,Z7076,Z1962,Z1962⟩,⟨Z2833,Z7776,Z2833,Z2833⟩⟩,⟨⟨Z500,(R (R Z4897 u48 48) u112 112),Z500,Z500⟩,⟨Z1382,Z6598,Z1382,Z1382⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7253,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u124 (R Z3103 u116 116) 124)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5330,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u78 Z1559 78),Z6840,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u45 Z2334 45),Z7455,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3382⟩⟩,⟨⟨⟨Z158,Z3794,Z158,Z158⟩,⟨(R u24 Z1106 24),Z5770,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1780,(R Z6984 u70 70),Z1780,Z1780⟩,⟨Z2731,Z7699,Z2731,Z2731⟩⟩,⟨⟨Z341,(R (R Z4676 u48 48) u112 112),Z341,Z341⟩,⟨(R u24 Z1214 24),Z6298,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z1996,Z7138,Z1996,Z1996⟩,⟨(R u24 Z2858 24),Z7792,(R u24 Z2858 24),(R u24 Z2858 24)⟩⟩,⟨⟨(R u107 Z558 107),Z5012,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1410,(R Z6718 u70 70),Z1410,Z1410⟩,⟨Z2205,Z7281,Z2205,Z2205⟩,Z3181⟩,⟨⟨Z945,Z5384,Z945,Z945⟩,⟨(R u93 Z1601 93),Z6859,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u49 Z2505 49),Z7473,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3570,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z993,(R (R Z5489 u48 48) u112 112),Z993,Z993⟩,⟨(R u24 Z1627 24),(R Z6900 u70 70),(R u24 Z1627 24),(R u24 Z1627 24)⟩,⟨(R u49 Z2525 49),Z7532,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z186,Z3876,Z186,Z186⟩,⟨(R u24 Z1149 24),(R (R Z5823 u48 48) u112 112),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1859,(R (R Z7011 u70 70) u116 116),Z1859,Z1859⟩,⟨(R Z2784 u126 126),Z7729,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u24 Z363 24),Z4790,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u26 Z1308 26),Z6406,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2048,Z7192,Z2048,Z2048⟩,⟨Z2946,(R Z7834 u116 116),Z2946,Z2946⟩⟩,⟨⟨(R u45 Z631 45),(R Z5206 u126 126),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u124 Z1449 124),Z6782,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u107 Z2239 107),Z7413,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3264⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3652,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1037 u88 88) u116 116),(R (R Z5572 u48 48) u112 112),(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨Z1655,(R Z6935 u70 70),Z1655,Z1655⟩,⟨(R u49 Z2576 49),(R Z7583 u116 116),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z257,(R (R Z4236 u48 48) u112 112),Z257,Z257⟩,⟨Z1174,Z5978,Z1174,Z1174⟩,⟨(R u109 Z1918 109),(R Z7034 u70 70),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2817,Z7758,Z2817,Z2817⟩⟩,⟨⟨(R u1 Z414 1),Z4859,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1324 26),Z6532,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2085,Z7225,Z2085,Z2085⟩,(R u107 Z3045 107)⟩,⟨⟨(R Z776 u77 77),(R (R Z5287 u48 48) u112 112),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u93 (R Z1516 u77 77) 93),Z6809,(R u93 (R Z1516 u77 77) 93),(R u93 (R Z1516 u77 77) 93)⟩,⟨(R u45 Z2312 45),Z7443,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3719,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1091,(R (R (R Z5700 u48 48) u112 112) u126 126),Z1091,Z1091⟩,⟨Z1754,(R Z6958 u70 70),Z1754,Z1754⟩,⟨(R u49 Z2682 49),(R Z7623 u116 116),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z324,(R (R Z4496 u48 48) u112 112),Z324,Z324⟩,⟨(R u24 Z1202 24),(R Z6086 u70 70),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z1972,Z7091,Z1972,Z1972⟩,⟨Z2837,Z7780,Z2837,Z2837⟩⟩,⟨⟨(R u43 Z519 43),Z4942,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1388,Z6628,Z1388,Z1388⟩,⟨Z2155,Z7258,Z2155,Z2155⟩,(R u109 Z3143 109)⟩,⟨⟨(R u26 Z898 26),Z5336,(R u26 Z898 26),(R u26 Z898 26)⟩,⟨Z1579,Z6844,Z1579,Z1579⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7459,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3434⟩⟩,⟨⟨⟨Z162,Z3810,Z162,Z162⟩,⟨(R u24 Z1110 24),Z5775,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u43 Z1789 43),(R Z6988 u70 70),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2749,Z7704,Z2749,Z2749⟩⟩,⟨⟨Z345,(R (R Z4696 u48 48) u112 112),Z345,Z345⟩,⟨(R u24 Z1218 24),Z6312,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2020,Z7142,Z2020,Z2020⟩,⟨Z2869,Z7797,Z2869,Z2869⟩⟩,⟨⟨Z579,(R Z5019 u126 126),Z579,Z579⟩,⟨(R u26 Z1414 26),(R Z6723 u70 70),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u43 Z2214 43),Z7287,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3211⟩,⟨⟨Z958,Z5391,Z958,Z958⟩,⟨Z1605,Z6868,Z1605,Z1605⟩,⟨(R u113 Z2509 113),Z7477,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3578,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z999,(R (R Z5502 u48 48) u112 112),Z999,Z999⟩,⟨(R u24 Z1634 24),(R Z6906 u70 70),(R u24 Z1634 24),(R u24 Z1634 24)⟩,⟨(R u49 Z2529 49),Z7536,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z190,Z3882,Z190,Z190⟩,⟨(R u24 Z1153 24),(R (R Z5838 u48 48) u112 112),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z1876,(R Z7018 u70 70),Z1876,Z1876⟩,⟨Z2795,Z7735,Z2795,Z2795⟩⟩,⟨⟨(R u16 Z368 16),(R (R Z4794 u48 48) u112 112),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u26 Z1312 26),Z6422,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2053,Z7196,Z2053,Z2053⟩,⟨(R u124 Z2975 124),Z7838,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R (R u78 (R (R Z719 u70 70) u77 77) 78) u80 80),Z5225,(R (R u78 (R (R Z719 u70 70) u77 77) 78) u80 80),(R (R u78 (R (R Z719 u70 70) u77 77) 78) u80 80)⟩,⟨(R Z1460 u90 90),Z6787,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u43 Z2244 43),Z7417,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3279⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3672,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1042,(R (R Z5580 u48 48) u112 112),Z1042,Z1042⟩,⟨(R Z1673 u88 88),(R Z6939 u70 70),(R Z1673 u88 88),(R Z1673 u88 88)⟩,⟨(R u113 Z2613 113),Z7589,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z270,Z4337,Z270,Z270⟩,⟨Z1188,Z6008,Z1188,Z1188⟩,⟨(R u109 Z1931 109),Z7042,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2821,Z7764,Z2821,Z2821⟩⟩,⟨⟨(R Z455 u77 77),Z4870,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u26 Z1330 26),(R Z6552 u116 116),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2094,Z7240,Z2094,Z2094⟩,(R u124 Z3090 124)⟩,⟨⟨(R u16 Z794 16),(R (R Z5298 u48 48) u112 112),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u26 Z1530 26),Z6815,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u109 Z2316 109),Z7447,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3756,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1098 24),(R (R Z5756 u48 48) u112 112),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1769,(R Z6963 u70 70),Z1769,Z1769⟩,⟨(R u113 Z2712 113),Z7631,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z330,(R (R Z4572 u48 48) u112 112),Z330,Z330⟩,⟨(R u24 Z1206 24),Z6144,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1983,Z7119,Z1983,Z1983⟩,⟨Z2841,Z7784,Z2841,Z2841⟩⟩,⟨⟨(R u107 Z542 107),Z4951,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1392,Z6696,Z1392,Z1392⟩,⟨Z2178,Z7262,Z2178,Z2178⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z925,Z5362,Z925,Z925⟩,⟨Z1589,Z6850,Z1589,Z1589⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7464,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3472⟩⟩,⟨⟨⟨Z172,Z3817,Z172,Z172⟩,⟨Z1114,(R (R Z5782 u48 48) u112 112),Z1114,Z1114⟩,⟨(R u107 Z1819 107),(R Z6993 u70 70),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2757,Z7712,Z2757,Z2757⟩⟩,⟨⟨Z349,(R (R Z4708 u48 48) u112 112),Z349,Z349⟩,⟨(R u24 Z1222 24),Z6326,(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨Z2026,Z7152,Z2026,Z2026⟩,⟨(R (R Z2889 u88 88) u116 116),Z7814,(R (R Z2889 u88 88) u116 116),(R (R Z2889 u88 88) u116 116)⟩⟩,⟨⟨Z594,Z5028,Z594,Z594⟩,⟨Z1419,(R Z6727 u70 70),Z1419,Z1419⟩,⟨(R u107 Z2226 107),Z7400,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3235⟩,⟨⟨Z969,(R (R Z5408 u48 48) u112 112),Z969,Z969⟩,⟨(R u93 Z1609 93),Z6872,(R u93 Z1609 93),(R u93 Z1609 93)⟩,⟨(R u113 Z2513 113),Z7484,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3547,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z983,(R (R Z5449 u48 48) u112 112),Z983,Z983⟩,⟨(R u93 Z1614 93),Z6880,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u113 Z2518 113),Z7497,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z177,Z3854,Z177,Z177⟩,⟨Z1139,(R (R Z5797 u48 48) u112 112),Z1139,Z1139⟩,⟨Z1837,(R Z7002 u70 70),Z1837,Z1837⟩,⟨Z2772,Z7719,Z2772,Z2772⟩⟩,⟨⟨Z354,(R (R Z4746 u48 48) u112 112),Z354,Z354⟩,⟨Z1254,Z6342,Z1254,Z1254⟩,⟨Z2035,Z7167,Z2035,Z2035⟩,⟨(R u49 Z2902 49),Z7822,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z611,(R (R Z5047 u48 48) u112 112),Z611,Z611⟩,⟨Z1430,Z6742,Z1430,Z1430⟩,⟨(R u107 Z2232 107),Z7405,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3241⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3613,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z1006 24),(R (R Z5546 u48 48) u112 112),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u24 Z1640 24),(R (R Z6912 u70 70) u116 116),(R u24 Z1640 24),(R u24 Z1640 24)⟩,⟨(R u113 Z2554 113),Z7548,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4032 u48 48) u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1158 24),(R (R (R Z5855 u48 48) u112 112) u126 126),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z1886 u116 116),(R Z7025 u70 70),(R Z1886 u116 116),(R Z1886 u116 116)⟩,⟨Z2804,Z7740,Z2804,Z2804⟩⟩,⟨⟨(R u24 (R u16 Z373 16) 24),(R (R Z4808 u48 48) u112 112),(R u24 (R u16 Z373 16) 24),(R u24 (R u16 Z373 16) 24)⟩,⟨(R u26 Z1317 26),Z6442,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2062,Z7204,Z2062,Z2062⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z7844 u116 116),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨Z724,Z5268,Z724,Z724⟩,⟨(R u93 Z1499 93),Z6796,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u107 Z2272 107),Z7435,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R (R Z3314 u112 112) u126 126)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3707,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1070 93),(R (R Z5667 u48 48) u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6944 u70 70),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2647,Z7601,Z2647,Z2647⟩⟩,⟨⟨Z308,Z4356,Z308,Z308⟩,⟨Z1193,(R Z6052 u70 70),Z1193,Z1193⟩,⟨Z1955,Z7073,Z1955,Z1955⟩,⟨Z2829,Z7772,Z2829,Z2829⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4889 u48 48) u112 112),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1365,Z6586,Z1365,Z1365⟩,⟨(R Z2101 u112 112),Z7246,(R Z2101 u112 112),(R Z2101 u112 112)⟩,(R u124 (R Z3100 u116 116) 124)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5319,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1547 93),Z6835,(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u109 Z2325 109),Z7452,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3773,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1103,(R Z5766 u126 126),Z1103,Z1103⟩,⟨Z1776,(R Z6969 u70 70),Z1776,Z1776⟩,⟨(R u113 Z2720 113),Z7695,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z335,(R Z4644 u126 126),Z335,Z335⟩,⟨(R u24 Z1211 24),(R Z6216 u116 116),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨(R Z1993 u70 70),Z7128,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u24 Z2853 24),(R Z7789 u116 116),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4977 u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1407,(R Z6714 u70 70),Z1407,Z1407⟩,⟨Z2202,Z7271,Z2202,Z2202⟩,Z3176⟩,⟨⟨(R Z934 u90 90),Z5378,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R Z1596 u29 29),Z6855,(R Z1596 u29 29),(R Z1596 u29 29)⟩,⟨(R u49 Z2491 49),Z7470,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3555,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z988,(R (R Z5476 u48 48) u112 112),Z988,Z988⟩,⟨Z1618,(R Z6892 u70 70),Z1618,Z1618⟩,⟨Z2522,Z7520,Z2522,Z2522⟩⟩,⟨⟨Z183,Z3873,Z183,Z183⟩,⟨(R Z1146 u70 70),(R (R Z5810 u48 48) u112 112),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1853,(R Z7006 u70 70),Z1853,Z1853⟩,⟨(R Z2781 u126 126),(R Z7724 u116 116),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u24 Z359 24),Z4783,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u93 Z1293 93),Z6372,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2044,Z7188,Z2044,Z2044⟩,⟨(R u113 Z2934 113),Z7829,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z615,Z5196,Z615,Z615⟩,⟨(R u124 Z1446 124),Z6758,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u107 Z2236 107),Z7409,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3261⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3635,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1018,(R (R Z5554 u48 48) u112 112),Z1018,Z1018⟩,⟨(R u16 Z1644 16),(R Z6916 u70 70),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u113 Z2558 113),Z7562,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4233 u48 48) u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1165,(R (R (R Z5868 u48 48) u112 112) u126 126),Z1165,Z1165⟩,⟨Z1890,(R (R Z7030 u70 70) u116 116),Z1890,Z1890⟩,⟨Z2810,Z7747,Z2810,Z2810⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),(R (R Z4821 u48 48) u112 112),(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨(R u26 Z1321 26),Z6520,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2079,Z7217,Z2079,Z2079⟩,⟨(R u107 Z3041 107),Z7850,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z5273,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u93 Z1510 93),Z6802,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u45 Z2300 45),Z7440,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3322⟩⟩,⟨⟨⟨Z88,Z3713,Z88,Z88⟩,⟨(R u93 Z1077 93),(R (R Z5682 u48 48) u112 112),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1731,(R Z6951 u70 70),Z1731,Z1731⟩,⟨(R Z2653 u60 60),Z7614,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z321,(R (R Z4404 u48 48) u112 112),Z321,Z321⟩,⟨(R Z1197 u88 88),(R Z6068 u70 70),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1964,Z7079,Z1964,Z1964⟩,⟨Z2834,(R Z7777 u116 116),Z2834,Z2834⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4932 u48 48) u112 112),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1383,Z6600,Z1383,Z1383⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7255,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u124 (R Z3104 u116 116) 124)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5331,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1572,Z6841,Z1572,Z1572⟩,⟨(R u45 Z2335 45),(R Z7456 u116 116),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3388⟩⟩,⟨⟨⟨Z159,Z3795,Z159,Z159⟩,⟨(R u24 Z1107 24),(R Z5772 u126 126),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1781,(R Z6985 u70 70),Z1781,Z1781⟩,⟨Z2734,Z7701,Z2734,Z2734⟩⟩,⟨⟨Z342,(R (R Z4693 u48 48) u112 112),Z342,Z342⟩,⟨(R u24 Z1215 24),Z6300,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2006,Z7139,Z2006,Z2006⟩,⟨(R u24 Z2859 24),Z7793,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z559,Z5013,Z559,Z559⟩,⟨Z1411,(R Z6720 u70 70),Z1411,Z1411⟩,⟨Z2206,Z7282,Z2206,Z2206⟩,Z3182⟩,⟨⟨Z953,(R (R Z5385 u48 48) u112 112),Z953,Z953⟩,⟨(R u93 Z1602 93),Z6860,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u113 Z2506 113),(R Z7474 u116 116),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3572,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z994 24),(R (R Z5494 u48 48) u112 112),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u24 Z1630 24),(R Z6902 u70 70),(R u24 Z1630 24),(R u24 Z1630 24)⟩,⟨(R u49 Z2526 49),Z7533,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z187,Z3878,Z187,Z187⟩,⟨(R u24 Z1150 24),(R (R Z5828 u48 48) u112 112),(R u24 Z1150 24),(R u24 Z1150 24)⟩,⟨Z1863,(R Z7012 u70 70),Z1863,Z1863⟩,⟨(R Z2785 u126 126),Z7732,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u16 Z364 16),Z4791,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u26 Z1309 26),Z6410,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2049,Z7193,Z2049,Z2049⟩,⟨(R u26 Z2953 26),(R Z7835 u116 116),(R u26 Z2953 26),(R u26 Z2953 26)⟩⟩,⟨⟨(R u45 Z633 45),Z5207,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u124 Z1457 124),Z6783,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u107 Z2240 107),Z7414,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3266⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3653,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1038 u88 88) u116 116),(R Z5575 u126 126),(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨Z1658,(R Z6936 u70 70),Z1658,Z1658⟩,⟨(R u49 Z2579 49),Z7584,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z263,(R Z4246 u126 126),Z263,Z263⟩,⟨Z1185,Z5988,Z1185,Z1185⟩,⟨(R u109 Z1924 109),(R Z7035 u70 70),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2818,(R Z7759 u116 116),Z2818,Z2818⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4863 u48 48) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1325 26),Z6534,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2087,Z7226,Z2087,Z2087⟩,(R u124 Z3079 124)⟩,⟨⟨(R u16 Z782 16),Z5288,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u93 (R Z1517 u77 77) 93),Z6810,(R u93 (R Z1517 u77 77) 93),(R u93 (R Z1517 u77 77) 93)⟩,⟨(R u109 Z2313 109),Z7444,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3721,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1095,(R (R Z5701 u48 48) u112 112),Z1095,Z1095⟩,⟨Z1755,(R Z6960 u70 70),Z1755,Z1755⟩,⟨(R u49 Z2688 49),(R Z7626 u116 116),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z325,(R (R Z4569 u48 48) u112 112),Z325,Z325⟩,⟨(R u24 Z1203 24),(R Z6100 u70 70),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1975,Z7092,Z1975,Z1975⟩,⟨Z2838,Z7781,Z2838,Z2838⟩⟩,⟨⟨(R u43 Z522 43),Z4946,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1389,Z6672,Z1389,Z1389⟩,⟨Z2175,Z7259,Z2175,Z2175⟩,(R u109 Z3145 109)⟩,⟨⟨Z906,Z5339,Z906,Z906⟩,⟨Z1580,Z6845,Z1580,Z1580⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7460,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3437⟩⟩,⟨⟨⟨Z164,Z3811,Z164,Z164⟩,⟨(R u24 Z1111 24),(R Z5777 u126 126),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u43 Z1802 43),(R Z6990 u70 70),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2750,Z7708,Z2750,Z2750⟩⟩,⟨⟨Z346,(R (R (R Z4702 u48 48) u112 112) u126 126),Z346,Z346⟩,⟨(R u24 Z1219 24),Z6314,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2021,Z7143,Z2021,Z2021⟩,⟨Z2874,(R Z7808 u116 116),Z2874,Z2874⟩⟩,⟨⟨(R u16 Z582 16),Z5020,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u26 Z1415 26),(R Z6724 u70 70),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u43 Z2222 43),Z7288,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3220⟩,⟨⟨Z959,(R (R Z5392 u48 48) u112 112),Z959,Z959⟩,⟨Z1606,(R Z6869 u116 116),Z1606,Z1606⟩,⟨(R u113 Z2510 113),Z7478,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3579,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z1000 24),Z5522,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u16 Z1635 16),(R Z6907 u70 70),(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨(R u49 Z2530 49),Z7537,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z191,Z3883,Z191,Z191⟩,⟨(R u24 Z1154 24),(R (R Z5843 u48 48) u112 112),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1878,(R Z7020 u70 70),Z1878,Z1878⟩,⟨Z2796,(R Z7736 u116 116),Z2796,Z2796⟩⟩,⟨⟨(R u24 Z369 24),Z4795,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u26 Z1313 26),Z6426,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2055,(R Z7197 u116 116),Z2055,Z2055⟩,⟨(R u124 Z2986 124),Z7839,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R Z5230 u48 48) u112 112),(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R u93 Z1493 93),(R Z6788 u116 116),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u43 Z2246 43),Z7419,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u124 Z3295 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3675,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1063 u29 29),(R Z5582 u126 126),(R Z1063 u29 29),(R Z1063 u29 29)⟩,⟨(R Z1674 u80 80),(R Z6940 u70 70),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u113 Z2614 113),Z7593,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z271 u14 14),Z4338,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1189,(R Z6012 u116 116),Z1189,Z1189⟩,⟨(R u109 Z1936 109),Z7044,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2822,Z7765,Z2822,Z2822⟩⟩,⟨⟨Z459,(R (R Z4871 u48 48) u112 112),Z459,Z459⟩,⟨(R u26 Z1333 26),Z6562,(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨(R Z2096 u112 112),Z7241,(R Z2096 u112 112),(R Z2096 u112 112)⟩,(R u124 Z3091 124)⟩,⟨⟨(R (R u16 (R Z801 u14 14) 16) u48 48),(R (R Z5303 u48 48) u112 112),(R (R u16 (R Z801 u14 14) 16) u48 48),(R (R u16 (R Z801 u14 14) 16) u48 48)⟩,⟨(R u26 Z1532 26),Z6817,(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨(R u109 Z2319 109),(R Z7448 u116 116),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3763,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1099 24),Z5757,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1770,(R Z6964 u70 70),Z1770,Z1770⟩,⟨(R u113 Z2713 113),Z7632,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z331,(R (R Z4604 u48 48) u112 112),Z331,Z331⟩,⟨(R u24 Z1207 24),Z6156,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z1986,(R Z7123 u116 116),Z1986,Z1986⟩,⟨(R u24 Z2844 24),Z7785,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4961 u48 48) u112 112),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1393,Z6708,Z1393,Z1393⟩,⟨Z2180,Z7263,Z2180,Z2180⟩,Z3169⟩,⟨⟨(R Z930 u90 90),Z5373,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1590,(R Z6851 u116 116),Z1590,Z1590⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7466,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3473⟩⟩,⟨⟨⟨Z173,Z3823,Z173,Z173⟩,⟨Z1115,(R Z5784 u126 126),Z1115,Z1115⟩,⟨(R u107 Z1827 107),(R Z6997 u70 70),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2758,(R Z7713 u116 116),Z2758,Z2758⟩⟩,⟨⟨Z350,(R Z4716 u126 126),Z350,Z350⟩,⟨(R u24 Z1223 24),Z6328,(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨Z2028,Z7154,Z2028,Z2028⟩,⟨(R Z2890 u88 88),Z7816,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z599,(R (R Z5031 u48 48) u112 112),Z599,Z599⟩,⟨Z1421,(R Z6729 u70 70),Z1421,Z1421⟩,⟨(R u107 Z2227 107),Z7401,(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3236⟩,⟨⟨Z970,(R (R (R Z5410 u48 48) u112 112) u126 126),Z970,Z970⟩,⟨(R u93 Z1610 93),Z6873,(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u113 Z2514 113),Z7485,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3548,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z984,(R (R Z5468 u48 48) u112 112),Z984,Z984⟩,⟨Z1615,Z6882,Z1615,Z1615⟩,⟨(R u113 Z2519 113),Z7512,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z178,Z3861,Z178,Z178⟩,⟨(R (R Z1142 u70 70) u88 88),(R (R Z5802 u48 48) u112 112),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z1844,(R Z7003 u70 70),Z1844,Z1844⟩,⟨Z2773,Z7721,Z2773,Z2773⟩⟩,⟨⟨(R u16 Z355 16),Z4747,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u26 Z1258 26),Z6346,(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2038,Z7168,Z2038,Z2038⟩,⟨Z2916,(R Z7823 u116 116),Z2916,Z2916⟩⟩,⟨⟨(R Z612 u80 80),(R (R (R Z5049 u48 48) u112 112) u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1438 u60 60),Z6747,(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R u107 Z2233 107),(R Z7406 u116 116),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3246⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z1007 24),Z5547,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u16 Z1641 16),(R Z6913 u70 70),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u113 Z2555 113),Z7555,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4102 u48 48) u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1160,(R (R Z5856 u48 48) u112 112),Z1160,Z1160⟩,⟨(R Z1887 u116 116),(R Z7026 u70 70),(R Z1887 u116 116),(R Z1887 u116 116)⟩,⟨Z2806,Z7744,Z2806,Z2806⟩⟩,⟨⟨Z386,Z4809,Z386,Z386⟩,⟨(R u26 Z1318 26),Z6446,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2065,Z7206,Z2065,Z2065⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7845 u116 116),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u16 Z732 16),Z5269,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u93 Z1501 93),Z6797,(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z7436,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3708,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1071,(R Z5670 u126 126),Z1071,Z1071⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6945 u70 70),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2650 u60 60),Z7602,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z309,(R Z4364 u126 126),Z309,Z309⟩,⟨Z1194,(R Z6060 u70 70),Z1194,Z1194⟩,⟨Z1956,Z7074,Z1956,Z1956⟩,⟨Z2830,Z7774,Z2830,Z2830⟩⟩,⟨⟨(R u78 Z496 78),(R (R Z4894 u48 48) u112 112),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1371,Z6588,Z1371,Z1371⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7247,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u124 Z3101 124)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5322 u48 48) u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 (R u78 Z1548 78) 93),Z6837,(R u93 (R u78 Z1548 78) 93),(R u93 (R u78 Z1548 78) 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z7453,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,Z3378⟩⟩,⟨⟨⟨Z139,Z3774,Z139,Z139⟩,⟨Z1104,Z5768,Z1104,Z1104⟩,⟨Z1778,(R Z6970 u70 70),Z1778,Z1778⟩,⟨(R u113 Z2725 113),Z7696,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z336,(R (R Z4656 u48 48) u112 112),Z336,Z336⟩,⟨(R u24 Z1212 24),Z6232,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R Z1994 u70 70),Z7134,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u24 Z2855 24),(R Z7790 u116 116),(R u24 Z2855 24),(R u24 Z2855 24)⟩⟩,⟨⟨(R u107 Z556 107),Z4992,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1408,(R Z6716 u70 70),Z1408,Z1408⟩,⟨Z2203,Z7274,Z2203,Z2203⟩,Z3179⟩,⟨⟨Z936,(R Z5380 u126 126),Z936,Z936⟩,⟨(R u93 Z1599 93),Z6856,(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u49 Z2492 49),Z7471,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3566,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z989,(R (R Z5483 u48 48) u112 112),Z989,Z989⟩,⟨Z1623,(R Z6893 u70 70),Z1623,Z1623⟩,⟨(R u49 Z2523 49),Z7522,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z184,Z3874,Z184,Z184⟩,⟨(R (R Z1147 u70 70) u88 88),(R (R Z5818 u48 48) u112 112),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z1856,(R Z7007 u70 70),Z1856,Z1856⟩,⟨(R Z2782 u126 126),Z7727,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z360,Z4785,Z360,Z360⟩,⟨(R u93 Z1299 93),Z6376,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2046,Z7189,Z2046,Z2046⟩,⟨(R u113 Z2937 113),Z7831,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z616 u80 80),Z5198,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1447,Z6760,Z1447,Z1447⟩,⟨(R u107 Z2237 107),Z7410,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3262⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3639,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1023,(R (R Z5561 u48 48) u112 112),Z1023,Z1023⟩,⟨(R u24 (R u16 Z1645 16) 24),(R Z6932 u70 70),(R u24 (R u16 Z1645 16) 24),(R u24 (R u16 Z1645 16) 24)⟩,⟨(R Z2574 u116 116),Z7563,(R Z2574 u116 116),(R Z2574 u116 116)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4234 u48 48) u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1166,Z5964,Z1166,Z1166⟩,⟨(R u45 Z1892 45),(R Z7032 u70 70),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2815,Z7752,Z2815,Z2815⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4822,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u26 Z1322 26),Z6526,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2081,Z7220,Z2081,Z2081⟩,⟨(R u107 Z3042 107),Z7851,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R Z5275 u126 126),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u93 (R Z1513 u77 77) 93),Z6805,(R u93 (R Z1513 u77 77) 93),(R u93 (R Z1513 u77 77) 93)⟩,⟨(R u45 Z2309 45),Z7441,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3715,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1082 93),(R (R Z5693 u48 48) u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1742,(R (R Z6954 u70 70) u116 116),Z1742,Z1742⟩,⟨(R Z2654 u60 60),Z7617,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z322,Z4408,Z322,Z322⟩,⟨(R Z1198 u88 88),(R Z6076 u70 70),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1965,Z7081,Z1965,Z1965⟩,⟨Z2835,Z7778,Z2835,Z2835⟩⟩,⟨⟨(R Z509 u90 90),Z4938,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1385,Z6620,Z1385,Z1385⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7256,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3105⟩,⟨⟨Z883,Z5332,Z883,Z883⟩,⟨Z1577,Z6842,Z1577,Z1577⟩,⟨(R u45 Z2337 45),Z7457,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3432⟩⟩,⟨⟨⟨Z160,Z3799,Z160,Z160⟩,⟨(R u24 Z1108 24),Z5773,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1782,(R Z6986 u70 70),Z1782,Z1782⟩,⟨Z2742,Z7702,Z2742,Z2742⟩⟩,⟨⟨Z343,(R (R Z4694 u48 48) u112 112),Z343,Z343⟩,⟨(R u24 Z1216 24),Z6306,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2017,(R Z7140 u116 116),Z2017,Z2017⟩,⟨(R u24 Z2860 24),Z7795,(R u24 Z2860 24),(R u24 Z2860 24)⟩⟩,⟨⟨Z565,(R (R Z5016 u48 48) u112 112),Z565,Z565⟩,⟨Z1412,(R Z6721 u70 70),Z1412,Z1412⟩,⟨(R u43 Z2212 43),(R Z7283 u116 116),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3183⟩,⟨⟨Z954,(R Z5388 u126 126),Z954,Z954⟩,⟨Z1603,Z6863,Z1603,Z1603⟩,⟨(R u113 Z2507 113),Z7475,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3574,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z995 24),(R (R Z5499 u48 48) u112 112),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u16 Z1631 16),(R Z6903 u70 70),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u49 Z2527 49),(R Z7534 u116 116),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z188,Z3880,Z188,Z188⟩,⟨(R u24 Z1151 24),(R (R (R Z5830 u48 48) u112 112) u126 126),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1867,(R Z7014 u70 70),Z1867,Z1867⟩,⟨(R Z2786 u126 126),Z7733,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u24 Z365 24),Z4792,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u26 Z1310 26),Z6414,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2050,Z7194,Z2050,Z2050⟩,⟨(R u26 Z2964 26),(R Z7836 u116 116),(R u26 Z2964 26),(R u26 Z2964 26)⟩⟩,⟨⟨(R u78 Z716 78),(R (R Z5217 u48 48) u112 112),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u124 Z1458 124),Z6784,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u107 Z2241 107),Z7415,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3268⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3656,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1040 u88 88) u116 116),(R (R Z5577 u48 48) u112 112),(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨Z1664,(R Z6937 u70 70),Z1664,Z1664⟩,⟨(R u49 Z2588 49),Z7587,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4294 u48 48) u112 112),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1186,Z5990,Z1186,Z1186⟩,⟨(R u109 Z1925 109),(R Z7036 u70 70),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2819,(R Z7760 u116 116),Z2819,Z2819⟩⟩,⟨⟨(R u65 Z440 65),Z4864,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1326 26),Z6538,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2088,Z7238,Z2088,Z2088⟩,(R u124 Z3082 124)⟩,⟨⟨(R u16 Z783 16),(R Z5290 u126 126),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 (R Z1518 u77 77) 93),Z6812,(R u93 (R Z1518 u77 77) 93),(R u93 (R Z1518 u77 77) 93)⟩,⟨(R u109 Z2314 109),Z7445,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3722,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1096 24),Z5753,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1756,(R Z6961 u70 70),Z1756,Z1756⟩,⟨(R u49 Z2694 49),Z7628,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z328,(R (R Z4570 u48 48) u112 112),Z328,Z328⟩,⟨(R u24 Z1204 24),Z6118,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z1980,Z7093,Z1980,Z1980⟩,⟨Z2839,(R Z7782 u116 116),Z2839,Z2839⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4947 u48 48) u112 112),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1390,(R Z6688 u116 116),Z1390,Z1390⟩,⟨Z2176,(R Z7260 u116 116),Z2176,Z2176⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z921,Z5353,Z921,Z921⟩,⟨Z1581,Z6847,Z1581,Z1581⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7461,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3439⟩⟩,⟨⟨⟨Z166,Z3813,Z166,Z166⟩,⟨Z1112,(R (R Z5779 u48 48) u112 112),Z1112,Z1112⟩,⟨(R u107 Z1815 107),(R Z6991 u70 70),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2751,Z7710,Z2751,Z2751⟩⟩,⟨⟨Z347,(R (R (R Z4704 u48 48) u112 112) u126 126),Z347,Z347⟩,⟨(R u24 Z1220 24),Z6316,(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨Z2022,Z7144,Z2022,Z2022⟩,⟨Z2880,Z7812,Z2880,Z2880⟩⟩,⟨⟨Z589,Z5023,Z589,Z589⟩,⟨(R u26 Z1416 26),(R Z6725 u70 70),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u43 Z2224 43),Z7289,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3232⟩,⟨⟨Z960,(R (R Z5398 u48 48) u112 112),Z960,Z960⟩,⟨Z1607,Z6870,Z1607,Z1607⟩,⟨(R u113 Z2511 113),(R Z7479 u116 116),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3581,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1001 24),(R (R Z5527 u48 48) u112 112),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u24 Z1636 24),(R Z6908 u70 70),(R u24 Z1636 24),(R u24 Z1636 24)⟩,⟨(R u49 Z2531 49),Z7538,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z192,Z3884,Z192,Z192⟩,⟨(R u24 Z1155 24),(R (R (R Z5845 u48 48) u112 112) u126 126),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1881,(R Z7021 u70 70),Z1881,Z1881⟩,⟨Z2797,Z7737,Z2797,Z2797⟩⟩,⟨⟨(R u24 (R u16 Z370 16) 24),(R Z4797 u126 126),(R u24 (R u16 Z370 16) 24),(R u24 (R u16 Z370 16) 24)⟩,⟨(R u26 Z1314 26),(R Z6430 u116 116),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2056,Z7198,Z2056,Z2056⟩,⟨(R (R Z2997 u90 90) u126 126),Z7841,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R (R u78 (R (R Z721 u70 70) u77 77) 78) u80 80),Z5234,(R (R u78 (R (R Z721 u70 70) u77 77) 78) u80 80),(R (R u78 (R (R Z721 u70 70) u77 77) 78) u80 80)⟩,⟨(R u93 Z1494 93),Z6790,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u43 Z2251 43),Z7421,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u124 Z3297 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3680,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1064 u29 29),Z5583,(R Z1064 u29 29),(R Z1064 u29 29)⟩,⟨(R (R Z1675 u80 80) u88 88),(R (R Z6941 u70 70) u116 116),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨(R u113 Z2616 113),Z7598,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z272 u14 14),Z4340,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1190,(R Z6042 u70 70),Z1190,Z1190⟩,⟨Z1939,Z7049,Z1939,Z1939⟩,⟨Z2823,Z7768,Z2823,Z2823⟩⟩,⟨⟨(R u26 Z475 26),Z4875,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1360,Z6570,Z1360,Z1360⟩,⟨(R Z2097 u112 112),Z7242,(R Z2097 u112 112),(R Z2097 u112 112)⟩,(R u124 Z3094 124)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5305 u48 48) u112 112) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1534,Z6829,Z1534,Z1534⟩,⟨(R u109 Z2320 109),Z7449,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3765,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1100,(R Z5759 u126 126),Z1100,Z1100⟩,⟨Z1772,(R Z6965 u70 70),Z1772,Z1772⟩,⟨(R u113 Z2714 113),Z7688,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z332,(R (R Z4630 u48 48) u112 112),Z332,Z332⟩,⟨(R u24 Z1208 24),Z6160,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z1990,Z7124,Z1990,Z1990⟩,⟨(R u24 Z2847 24),Z7786,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u107 Z547 107),Z4969,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1394,Z6710,Z1394,Z1394⟩,⟨Z2197,Z7264,Z2197,Z2197⟩,Z3171⟩,⟨⟨(R Z931 u90 90),Z5374,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1591,Z6852,Z1591,Z1591⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7467,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3488⟩⟩,⟨⟨⟨Z174,Z3825,Z174,Z174⟩,⟨Z1126,Z5785,Z1126,Z1126⟩,⟨(R u107 Z1828 107),(R Z6999 u70 70),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2760,Z7714,Z2760,Z2760⟩⟩,⟨⟨Z351,Z4737,Z351,Z351⟩,⟨(R u24 Z1224 24),(R Z6332 u116 116),(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨Z2029,Z7157,Z2029,Z2029⟩,⟨(R (R Z2891 u88 88) u116 116),Z7817,(R (R Z2891 u88 88) u116 116),(R (R Z2891 u88 88) u116 116)⟩⟩,⟨⟨Z605,Z5032,Z605,Z605⟩,⟨(R u26 Z1424 26),(R Z6730 u70 70),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u107 Z2228 107),Z7402,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3237⟩,⟨⟨Z971,(R (R Z5411 u48 48) u112 112),Z971,Z971⟩,⟨(R u93 Z1611 93),(R Z6874 u116 116),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u113 Z2515 113),Z7486,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3539⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33150 ok33150)
