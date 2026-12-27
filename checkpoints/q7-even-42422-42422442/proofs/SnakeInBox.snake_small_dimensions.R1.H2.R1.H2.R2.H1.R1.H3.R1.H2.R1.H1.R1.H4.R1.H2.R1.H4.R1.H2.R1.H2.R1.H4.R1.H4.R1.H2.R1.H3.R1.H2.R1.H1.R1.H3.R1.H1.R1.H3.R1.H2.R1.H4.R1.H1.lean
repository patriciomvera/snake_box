import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s23353 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 102265520603180) (lf 90119) (lf 90119)) (node (lf 1053944578863022218) (lf 837769590141796398) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 13893197963) (lf 7010528441314304147476) (lf 13893197963) (lf 13893197963)) (node (lf 131957436268750) (lf 1062952873400696888) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 5033517067) (lf 954846689523777560) (lf 5033517067) (lf 5033517067)) (node (lf 63225878470707) (lf 74772361183240) (lf 63225878470707) (lf 63225878470707)) (node (lf 134704470204565) (lf 855781796473192498) (lf 134704470204565) (lf 134704470204565)) (lf 66528306077753)) (node (node (lf 6715326495144419672198) (lf 954865381221548060) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 33539064487979) (lf 1004417077924724784) (lf 33539064487979) (lf 33539064487979)) (node (lf 1663131) (lf 7231970443788607258660) (lf 1663131) (lf 1663131)) (lf 3440925)) (node (node (lf 92370051022980) (lf 92364077383720) (lf 92370051022980) (lf 92370051022980)) (node (lf 35738356260921) (lf 1071931485487300616) (lf 35738356260921) (lf 35738356260921)) (node (lf 15638257863) (lf 8707800044979138199594) (lf 15638257863) (lf 15638257863)) (lf 3391835))) (node (node (node (lf 1089541) (lf 107214597963822) (lf 1089541) (lf 1089541)) (node (lf 7315267629) (lf 1008916274136809518) (lf 7315267629) (lf 7315267629)) (node (lf 131405666967695) (lf 846758097833099284) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129722695729) (lf 8707718990081450033212) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5301854223) (lf 954849988058529820) (lf 5301854223) (lf 5301854223)) (node (lf 7852154917) (lf 1062965520469164052) (lf 7852154917) (lf 7852154917)) (node (lf 2023635) (lf 1062957274937262148) (lf 2023635) (lf 2023635)) (lf 16846315707)) (node (node (lf 972865490711134356) (lf 123151745384476) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 138001528610987) (lf 855787288863948860) (lf 138001528610987) (lf 138001528610987)) (node (lf 1585320401323098192) (lf 6494019617145101828134) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3195179)) (node (node (lf 1384489) (lf 9150593959243499175976) (lf 1384489) (lf 1384489)) (node (lf 1630403) (lf 846764700405825550) (lf 1630403) (lf 1630403)) (node (lf 136904835915977) (lf 1062946276330897456) (lf 136904835915977) (lf 136904835915977)) (lf 3195245))) (node (node (node (lf 4764803079) (lf 711652306021744664) (lf 4764803079) (lf 4764803079)) (node (lf 61026049810471) (lf 9150593969139103825978) (lf 61026049810471) (lf 61026049810471)) (node (lf 6510223439) (lf 747687708834709540) (lf 6510223439) (lf 6510223439)) (node (lf 132507057660081) (lf 8781695128555888640080) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1225023082331226120) (lf 100059182366748) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 34638441930791) (lf 950362886474530852) (lf 34638441930791) (lf 34638441930791)) (node (lf 5973286937) (lf 6936741473815424745508) (lf 5973286937) (lf 5973286937)) (lf 1720442135784570942)) (node (node (lf 1302559) (lf 86864505962526) (lf 1302559) (lf 1302559)) (node (lf 4362575901) (lf 7674512142180183867400) (lf 4362575901) (lf 4362575901)) (node (lf 1892515) (lf 8781496947082539794470) (lf 1892515) (lf 1892515)) (lf 3506491)) (node (node (lf 57727112224777) (lf 1008906378532012076) (lf 57727112224777) (lf 57727112224777)) (node (lf 98531217785703672605851654) (lf 7231970431693979353102) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449976939) (lf 8781587024572645507120) (lf 7449976939) (lf 7449976939)) (lf 107212584615960))) (node (node (node (lf 4899151881) (lf 756688305382555672) (lf 4899151881) (lf 4899151881)) (node (lf 3288703017) (lf 1080973869248512072) (lf 3288703017) (lf 3288703017)) (node (lf 1080987069898670280) (lf 792727003643379754) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 16443662549)) (node (node (lf 954846693886673028) (lf 116553870065692) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35737953558553) (lf 950357389318963242) (lf 35737953558553) (lf 35737953558553)) (node (lf 679963) (lf 801730897383931940) (lf 679963) (lf 679963)) (lf 3547567)) (node (node (lf 123708011454617) (lf 1116979577059917854) (lf 123708011454617) (lf 123708011454617)) (node (lf 4228341815) (lf 6494019600652427411464) (lf 4228341815) (lf 4228341815)) (node (lf 15638241477) (lf 846770192461004842) (lf 15638241477) (lf 15638241477)) (lf 3342667)) (node (node (lf 1044931881915957412) (lf 109956263641132) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 128106595147913) (lf 1062937482922655764) (lf 128106595147913) (lf 128106595147913)) (node (lf 13429734148749317144652) (lf 8560136024794692288562) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 10939367452)))) (node (node (node (node (lf 1204357) (lf 109962102112300) (lf 1204357) (lf 1204357)) (node (lf 59926672416811) (lf 1008906378532012078) (lf 59926672416811) (lf 59926672416811)) (node (lf 59928820162629) (lf 792714902036152340) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129856946281) (lf 1044939574134423608) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11476885643) (lf 864774696439644184) (lf 11476885643) (lf 11476885643)) (node (lf 1089973376620322978) (lf 1004417075240370184) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9003002017000365523092) (lf 104464342564920) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 136905641238745)) (node (node (lf 10330573011789929414664) (lf 900825483422728220) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 94905178124558541550665754) (lf 1099000916437008432) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510321741) (lf 8781496945983028166692) (lf 6510321741) (lf 6510321741)) (lf 3408159)) (node (node (lf 1368103) (lf 819747496258879528) (lf 1368103) (lf 1368103)) (node (lf 11806208975238779568176) (lf 8560136001704948105224) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16040911015) (lf 801737494453698608) (lf 16040911015) (lf 16040911015)) (lf 3375457))) (node (node (node (lf 565253) (lf 123156241842222) (lf 565253) (lf 565253)) (node (lf 7315365933) (lf 131948912148526) (lf 7315365933) (lf 7315365933)) (node (lf 8781650092566125297806) (lf 1071938082557067284) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584161873) (lf 8707746011679214305340) (lf 7584161873) (lf 7584161873))) (node (node (lf 113259295359110) (lf 92361929850908) (lf 113259295359110) (lf 113259295359110)) (node (lf 7852236857) (lf 116009886548010) (lf 7852236857) (lf 7852236857)) (node (lf 2023623) (lf 1062977066146562152) (lf 2023623) (lf 2023623)) (lf 16846266557)) (node (node (lf 1269787) (lf 1008922871206674460) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029098) (lf 1062972120223285308) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1013431976714764448) (lf 6936768496512700645414) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3424565)) (node (node (lf 57727112241189) (lf 105557411610668) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926681079912863791333380) (lf 8707601871202370748430) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 132506789388489) (lf 7231970450385677025328) (lf 132506789388489) (lf 132506789388489)) (lf 3252619))) (node (node (node (lf 10134560903) (lf 819738698689249304) (lf 10134560903) (lf 10134560903)) (node (lf 34637770711055) (lf 8265042170506912530496) (lf 34637770711055) (lf 34637770711055)) (node (lf 5436448841) (lf 90170691354660) (lf 5436448841) (lf 5436448841)) (lf 1085498367919390896)) (node (node (lf 12013707411) (lf 5100634140) (lf 12013707411) (lf 12013707411)) (node (lf 105015642841255) (lf 1044957720103157796) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711885013) (lf 8707628904894762926116) (lf 16711885013) (lf 16711885013)) (lf 925793)) (node (node (lf 1288063580368977934) (lf 900806791724892190) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 12886450362) (lf 846764700003172360) (lf 12886450362) (lf 12886450362)) (node (lf 1990819) (lf 7010555475006696325162) (lf 1990819) (lf 1990819)) (lf 3547567)) (node (node (lf 57728185999369) (lf 102259682132012) (lf 57728185999369) (lf 57728185999369)) (node (lf 15503843527) (lf 8781496933888400261134) (lf 15503843527) (lf 15503843527)) (node (lf 16040960235) (lf 9003056039848619868208) (lf 16040960235) (lf 16040960235)) (lf 10939105308))) (node (node (node (lf 110512261111943) (lf 837753097467297816) (lf 110512261111943) (lf 110512261111943)) (node (lf 62126769446953) (lf 8855446071655795523656) (lf 62126769446953) (lf 62126769446953)) (node (lf 131956429430984) (lf 882798996190953514) (lf 131956429430984) (lf 131956429430984)) (lf 1117027414004498644)) (node (node (lf 116558434312324) (lf 837769590141796380) (lf 116558434312324) (lf 116558434312324)) (node (lf 4362543129) (lf 950367284923760682) (lf 4362543129) (lf 4362543129)) (node (lf 1827037) (lf 8707664933691781955620) (lf 1827037) (lf 1827037)) (lf 3375377)) (node (node (lf 123158188531870) (lf 7600923336363444011038) (lf 123158188531870) (lf 123158188531870)) (node (lf 34638307647519) (lf 7674611221371986198536) (lf 34638307647519) (lf 34638307647519)) (node (lf 15906676901) (lf 1062942977796014122) (lf 15906676901) (lf 15906676901)) (lf 3539279)) (node (node (lf 1400875) (lf 113254932774956) (lf 1400875) (lf 1400875)) (node (lf 128106595131529) (lf 6567779561946705330196) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175177957) (lf 7231979458684443410482) (lf 16175177957) (lf 16175177957)) (lf 131952334995484)))) (node (node (node (node (lf 1204359) (lf 116559171977260) (lf 1204359) (lf 1204359)) (node (lf 4094009387) (lf 1080966172666970158) (lf 4094009387) (lf 4094009387)) (node (lf 61028331806735) (lf 8707655917696434176020) (lf 61028331806735) (lf 61028331806735)) (node (lf 7584211049) (lf 1098992666072973368) (lf 7584211049) (lf 7584211049))) (node (node (lf 630795) (lf 9150539907251877609496) (lf 630795) (lf 630795)) (node (lf 4094107699) (lf 122605076414478) (lf 4094107699) (lf 4094107699)) (node (lf 974871) (lf 134151156957240) (lf 974871) (lf 974871)) (lf 1121531563521933528)) (node (node (lf 10330573028832560971784) (lf 1080969471201902620) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 105016045559979) (lf 1098994319501459506) (lf 105016045559979) (lf 105016045559979)) (node (lf 6241755165) (lf 9002893903664964468772) (lf 6241755165) (lf 6241755165)) (lf 3522847)) (node (node (lf 88859811120682653817520134) (lf 8265042157312772997160) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 106115557105825) (lf 7674728314962298044424) (lf 106115557105825) (lf 106115557105825)) (node (lf 1908841) (lf 8560090987698906873904) (lf 1908841) (lf 1908841)) (lf 3539297))) (node (node (node (lf 10000343173) (lf 1080966176089964602) (lf 10000343173) (lf 10000343173)) (node (lf 61026184060971) (lf 1008922871206674478) (lf 61026184060971) (lf 61026184060971)) (node (lf 44535523156041) (lf 9002857866071852417044) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507192107241) (lf 8707908141265799938108) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 122889) (lf 864783491727163420) (lf 122889) (lf 122889)) (node (lf 4093943829) (lf 122608298491966) (lf 4093943829) (lf 4093943829)) (node (lf 1777753) (lf 6494001601647080685604) (lf 1777753) (lf 1777753)) (lf 15906611389)) (node (node (lf 10671579283) (lf 1117015860944044060) (lf 10671579283) (lf 10671579283)) (node (lf 1548349) (lf 1071979319612260414) (lf 1548349) (lf 1548349)) (node (lf 106994141370981130044981282) (lf 846767993437749286) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408183)) (node (node (lf 31338833174537) (lf 123151745138732) (lf 31338833174537) (lf 31338833174537)) (node (lf 117111478853765) (lf 6936741461720796839950) (lf 117111478853765) (lf 117111478853765)) (node (lf 136905372803273) (lf 8781496952580097933360) (lf 136905372803273) (lf 136905372803273)) (lf 3219847))) (node (node (node (lf 11208351879) (lf 83567984214040) (lf 11208351879) (lf 11208351879)) (node (lf 91277957880799342247591950) (lf 8265069192104676802624) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 62128917192777) (lf 1044925284241702948) (lf 62128917192777) (lf 62128917192777)) (lf 16443662515)) (node (node (lf 5704425491) (lf 131948911886364) (lf 5704425491) (lf 5704425491)) (node (lf 1107989974220161190) (lf 1098994318561935396) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101272217) (lf 792723698129174564) (lf 15101272217) (lf 15101272217)) (lf 8120967233)) (node (node (lf 8191075032088930599054) (lf 1008893184392396830) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 35738356244511) (lf 6493992579054663139336) (lf 35738356244511) (lf 35738356244511)) (node (lf 7852597349) (lf 8707655929791062081578) (lf 7852597349) (lf 7852597349)) (lf 3342661)) (node (node (lf 97318121824393) (lf 1080966172666970156) (lf 97318121824393) (lf 97318121824393)) (node (lf 40136939708425) (lf 747685509006147604) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846282987) (lf 855781789896474674) (lf 16846282987) (lf 16846282987)) (lf 100066497314844))) (node (node (node (lf 756688309476966532) (lf 927825091356885016) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 16107577512) (lf 1117024657037197388) (lf 16107577512) (lf 16107577512)) (node (lf 1990867) (lf 96767761121328) (lf 1990867) (lf 1990867)) (lf 16712130803)) (node (node (lf 3691241495) (lf 954863182198259740) (lf 3691241495) (lf 3691241495)) (node (lf 8120639513) (lf 1099000916034355242) (lf 8120639513) (lf 8120639513)) (node (lf 1810587) (lf 855774093315080228) (lf 1810587) (lf 1810587)) (lf 3375385)) (node (node (lf 352291) (lf 8265069173412979130398) (lf 352291) (lf 352291)) (node (lf 106115691405495) (lf 801715504221143048) (lf 106115691405495) (lf 106115691405495)) (node (lf 9003074085041038983332) (lf 7674692304856976687146) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3473749)) (node (node (lf 90068884532267570048622626) (lf 136347495530540) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8560226109437932765320) (lf 8707601874500905631764) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7584211047) (lf 8707908135768241799218) (lf 7584211047) (lf 7584211047)) (lf 86864371671070)))) (node (node (node (node (lf 1335435) (lf 123151745310764) (lf 1335435) (lf 1335435)) (node (lf 3288703013) (lf 1116998268757737518) (lf 3288703013) (lf 3288703013)) (node (lf 12322920481182758518798) (lf 6936777493816350752788) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 7584210993) (lf 1099008059235991608) (lf 7584210993) (lf 7584210993))) (node (node (lf 630829) (lf 819741997224149020) (lf 630829) (lf 630829)) (node (lf 4094058533) (lf 1004392886789505044) (lf 4094058533) (lf 4094058533)) (node (lf 1777863) (lf 1071960076145508412) (lf 1777863) (lf 1777863)) (lf 1007675)) (node (node (lf 88520954912905) (lf 1080973869248479260) (lf 88520954912905) (lf 88520954912905)) (node (lf 103916399583387) (lf 127558314950712) (lf 103916399583387) (lf 103916399583387)) (node (lf 1843423) (lf 9003056033251550101540) (lf 1843423) (lf 1843423)) (lf 3211559)) (node (node (lf 819747502366670982) (lf 8855364989270316662824) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 106115489988768) (lf 9002947931467330224136) (lf 106115489988768) (lf 106115489988768)) (node (lf 108807751456828358694338600) (lf 846773490995888176) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3211625))) (node (node (node (lf 13221666949) (lf 1116999922857476160) (lf 13221666949) (lf 13221666949)) (node (lf 61027123601455) (lf 1117015860944044078) (lf 61027123601455) (lf 61027123601455)) (node (lf 53331750412361) (lf 8781695095570539806740) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507192074417) (lf 9003074060844199149628) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5435940873) (lf 1008898681950502940) (lf 5435940873) (lf 5435940873)) (node (lf 11363716799950966112276) (lf 1004399484933111844) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 5973385241) (lf 8707610890496253411364) (lf 5973385241) (lf 5973385241)) (lf 137454792966332)) (node (node (lf 12550627467) (lf 6862945487022662680606) (lf 12550627467) (lf 12550627467)) (node (lf 4094124077) (lf 1099009165928333422) (lf 4094124077) (lf 4094124077)) (node (lf 1876131) (lf 7231970444888118886438) (lf 1876131) (lf 1876131)) (lf 3211577)) (node (node (lf 26940786647049) (lf 864791188308672556) (lf 26940786647049) (lf 26940786647049)) (node (lf 8412670170696942895236) (lf 6936777490517815869454) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9150666052579048063144) (lf 9002866888664269963312) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3441023))) (node (node (node (lf 1122313) (lf 1116976278524887064) (lf 1122313) (lf 1122313)) (node (lf 35737416622121) (lf 9150593972437638709312) (lf 35737416622121) (lf 35737416622121)) (node (lf 123709085573321) (lf 91270202982438) (lf 123709085573321) (lf 123709085573321)) (lf 2007157)) (node (node (lf 5704491029) (lf 105557411610652) (lf 5704491029) (lf 5704491029)) (node (lf 4362543159) (lf 1004399485067329574) (lf 4362543159) (lf 4362543159)) (node (lf 761939) (lf 8560081973902582349860) (lf 761939) (lf 761939)) (lf 3195139)) (node (node (lf 8191210140077751713934) (lf 837756396002197534) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592311) (lf 8707601867903835865096) (lf 4362592311) (lf 4362592311)) (node (lf 7852564549) (lf 6936777505910978658346) (lf 7852564549) (lf 7852564549)) (lf 3424585)) (node (node (lf 128104984289445) (lf 954868679756480556) (lf 128104984289445) (lf 128104984289445)) (node (lf 99135754527523827993837576) (lf 87970862792724) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15772246187) (lf 1062947375842525234) (lf 15772246187) (lf 15772246187)) (lf 105564055535644))) (node (node (node (lf 900812294652502150) (lf 1116976278525018136) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 3959873587) (lf 1004392885984198664) (lf 3959873587) (lf 3959873587)) (node (lf 102762974726248130400632900) (lf 1062946279820984368) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16577781943)) (node (node (lf 10671546515) (lf 864793387331960860) (lf 10671546515) (lf 10671546515)) (node (lf 94300641436780481776779288) (lf 122607358115888) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 1728715) (lf 1062939679261130788) (lf 1728715) (lf 1728715)) (lf 3490073)) (node (node (lf 1400995) (lf 92364077367336) (lf 1400995) (lf 1400995)) (node (lf 864796144299327646) (lf 846751500763332616) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 7449927719) (lf 9002857878166480322602) (lf 7449927719) (lf 7449927719)) (lf 3424599)) (node (node (lf 102266058326154) (lf 1117009263874179116) (lf 102266058326154) (lf 102266058326154)) (node (lf 1663051) (lf 6494019607249497178132) (lf 1663051) (lf 1663051)) (node (lf 110620845065368920025317422) (lf 9003074055346641010738) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 837761900606865448))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 107214866432044) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055131685) (lf 900819985864507438) (lf 26941055131685) (lf 26941055131685)) (node (lf 1053955576127045770) (lf 8707628896098669903892) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 131957436235982) (lf 1071960072789655608) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 10403045515) (lf 1008889885857529880) (lf 10403045515) (lf 10403045515)) (node (lf 102816619585683) (lf 122604673761288) (lf 102816619585683) (lf 102816619585683)) (node (lf 9003002018649834406084) (lf 1062947379332612146) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 8121032761)) (node (node (lf 1253401) (lf 1008908577555300380) (lf 1253401) (lf 1253401)) (node (lf 34638576115755) (lf 1044957720908464176) (lf 34638576115755) (lf 34638576115755)) (node (lf 2056347) (lf 7674692301558441803812) (lf 2056347) (lf 2056347)) (lf 3490077)) (node (node (lf 125355601207458) (lf 1008898681950552104) (lf 125355601207458) (lf 125355601207458)) (node (lf 35738356228145) (lf 7010609499510527197192) (lf 35738356228145) (lf 35738356228145)) (node (lf 15638257831) (lf 8707908131370195288106) (lf 15638257831) (lf 15638257831)) (lf 3440987))) (node (node (node (lf 73733) (lf 102265520603182) (lf 73733) (lf 73733)) (node (lf 4094009381) (lf 1117002666804314158) (lf 4094009381) (lf 4094009381)) (node (lf 131405532684431) (lf 855765297222058004) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584194641) (lf 8781505966376422457404) (lf 7584194641) (lf 7584194641))) (node (node (lf 5301985295) (lf 1008893184392282140) (lf 5301985295) (lf 5301985295)) (node (lf 7852154901) (lf 1062972117538930708) (lf 7852154901) (lf 7852154901)) (node (lf 1728663) (lf 1098986071956291652) (lf 1728663) (lf 1728663)) (lf 16846250171)) (node (node (lf 972861642219094152) (lf 131948912148508) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 102816351084699) (lf 1004407183125233724) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709890896033) (lf 765703199876530214) (lf 123709890896033) (lf 123709890896033)) (lf 3359023)) (node (node (lf 26940786663461) (lf 9150666016837537234984) (lf 26940786663461) (lf 26940786663461)) (node (lf 1663171) (lf 6493992582353198022670) (lf 1663171) (lf 1663171)) (node (lf 136904835915945) (lf 1071953475719856176) (lf 136904835915945) (lf 136904835915945)) (lf 3244397))) (node (node (node (lf 2617368583) (lf 756688302966538264) (lf 2617368583) (lf 2617368583)) (node (lf 34637770743823) (lf 9150666026733141884986) (lf 34637770743823) (lf 34637770743823)) (node (lf 7583965263) (lf 765702107344224292) (lf 7583965263) (lf 7583965263)) (node (lf 132506789224625) (lf 8781713142954398154832) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3422724115) (lf 102258474057756) (lf 3422724115) (lf 3422724115)) (node (lf 34638307680295) (lf 1004406082002976804) (lf 34638307680295) (lf 34638307680295)) (node (lf 8120901657) (lf 7010528450110397169700) (lf 8120901657) (lf 8120901657)) (lf 991345)) (node (node (lf 1288046537603203086) (lf 819741997224263710) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 35738221912093) (lf 738678308946083848) (lf 35738221912093) (lf 35738221912093)) (node (lf 1990891) (lf 6567833617236861780010) (lf 1990891) (lf 1990891)) (lf 3350935)) (node (node (lf 31339370061833) (lf 1080963973643681836) (lf 31339370061833) (lf 31339370061833)) (node (lf 13893181639) (lf 7674692289463813898254) (lf 13893181639) (lf 13893181639)) (node (lf 7315742763) (lf 9002947953457562779696) (lf 7315742763) (lf 7315742763)) (lf 89620398587928))) (node (node (node (lf 4899282953) (lf 7822176175558769311768) (lf 4899282953) (lf 4899282953)) (node (lf 4362477613) (lf 1117002666804346952) (lf 4362477613) (lf 4362477613)) (node (lf 123159329751240) (lf 801734202898137130) (lf 123159329751240) (lf 123159329751240)) (lf 16712114405)) (node (node (lf 116558434312338) (lf 123151745138716) (lf 116558434312338) (lf 116558434312338)) (node (lf 31339772715033) (lf 116009885696042) (lf 31339772715033) (lf 31339772715033)) (node (lf 614427) (lf 6936777502612443775012) (lf 614427) (lf 614427)) (lf 3178761)) (node (node (lf 105563922088088) (lf 6863008537417445982238) (lf 105563922088088) (lf 105563922088088)) (node (lf 34638576082975) (lf 6567806576947399835656) (lf 34638576082975) (lf 34638576082975)) (node (lf 15638241445) (lf 855777391849963562) (lf 15638241445) (lf 15638241445)) (lf 3359055)) (node (node (lf 1044928033423917192) (lf 954873077803057196) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 119311039013061) (lf 1098966279941685268) (lf 119311039013061) (lf 119311039013061)) (node (lf 110016382146554406048989228) (lf 8707709977384637136946) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 13086851100)))) (node (node (node (node (lf 1335429) (lf 109964249595948) (lf 1335429) (lf 1335429)) (node (lf 33538124898341) (lf 1116992771199516718) (lf 33538124898341) (lf 33538124898341)) (node (lf 5436448837) (lf 6936768486617095995412) (lf 5436448837) (lf 5436448837)) (node (lf 7584211053) (lf 1062953972912341048) (lf 7584211053) (lf 7584211053))) (node (node (lf 13624500363) (lf 7822284261949826400280) (lf 13624500363) (lf 13624500363)) (node (lf 1089971177395601554) (lf 1044957718224109576) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 729159) (lf 107762877497400) (lf 729159) (lf 729159)) (lf 1121531563521933528)) (node (node (lf 10330573028832560988180) (lf 105558217064476) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 94905178124558541550600218) (lf 116010422566962) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510321693) (lf 9002857874867945439268) (lf 6510321693) (lf 6510321693)) (lf 3440927)) (node (node (lf 30239724216359) (lf 8265006128515753967656) (lf 30239724216359) (lf 30239724216359)) (node (lf 106115691421873) (lf 8707709954294892953608) (lf 106115691421873) (lf 106115691421873)) (node (lf 16577781927) (lf 6936777509209513541680) (lf 16577781927) (lf 16577781927)) (lf 3408225))) (node (node (node (lf 2483200005) (lf 1008906383028650038) (lf 2483200005) (lf 2483200005)) (node (lf 26941189349415) (lf 136347495530542) (lf 26941189349415) (lf 26941189349415)) (node (lf 8781650092566125265038) (lf 1098959680723943444) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584161841) (lf 8560226102284798001212) (lf 7584161841) (lf 7584161841))) (node (node (lf 113260302033034) (lf 92362064068636) (lf 113260302033034) (lf 113260302033034)) (node (lf 3825508373) (lf 122607493185586) (lf 3825508373) (lf 3825508373)) (node (lf 1630359) (lf 1099005863165591656) (lf 1630359) (lf 1630359)) (lf 16443613405)) (node (node (lf 2080612379) (lf 1080980466318344220) (lf 2080612379) (lf 2080612379)) (node (lf 9224227824150620029082) (lf 1071979319478042684) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1013431976714698912) (lf 8560081975002093977638) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3506485)) (node (node (lf 31339370061863) (lf 5100650540) (lf 31339370061863) (lf 31339370061863)) (node (lf 97926681115941660810297348) (lf 6936723447322287325198) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 132506789388457) (lf 7674692308155511570480) (lf 132506789388457) (lf 132506789388457)) (lf 3449251))) (node (node (node (lf 11208302727) (lf 837753097467166744) (lf 11208302727) (lf 11208302727)) (node (lf 61027123585063) (lf 8855337980866691924032) (lf 61027123585063) (lf 61027123585063)) (node (lf 62128917192781) (lf 846766900637040676) (lf 62128917192781) (lf 62128917192781)) (lf 1085498367650955440)) (node (node (lf 12013723795) (lf 113254932512796) (lf 12013723795) (lf 12013723795)) (node (lf 100617327796375) (lf 1062965521542905892) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564368537) (lf 8781415881189735350308) (lf 14564368537) (lf 14564368537)) (lf 925761)) (node (node (lf 105014166282383) (lf 86866519228446) (lf 105014166282383) (lf 105014166282383)) (node (lf 1564735) (lf 936836692550746120) (lf 1564735) (lf 1564735)) (node (lf 8929278100447367282850) (lf 7231916403891613597738) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178821)) (node (node (lf 97318121824421) (lf 927843783054671916) (lf 97318121824421) (lf 97318121824421)) (node (lf 13893165191) (lf 7231979438893234110478) (lf 13893165191) (lf 13893165191)) (node (lf 16846266603) (lf 8781713125362212110384) (lf 16846266603) (lf 16846266603)) (lf 13086588956))) (node (node (node (lf 92919001325701) (lf 864774695634173976) (lf 92919001325701) (lf 92919001325701)) (node (lf 91882494649641645491191848) (lf 1008919572671742028) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 696403) (lf 1044928582776586282) (lf 696403) (lf 696403)) (lf 2023543)) (node (node (lf 1237015) (lf 864791188308672540) (lf 1237015) (lf 1237015)) (node (lf 8120705081) (lf 1044951123436044330) (lf 8120705081) (lf 8120705081)) (node (lf 1810643) (lf 8781451909986754379812) (lf 1810643) (lf 1810643)) (lf 3457297)) (node (node (lf 123158188531864) (lf 7600959365160463040542) (lf 123158188531864) (lf 123158188531864)) (node (lf 4228309039) (lf 792708304966385672) (lf 4228309039) (lf 4228309039)) (node (lf 16443547845) (lf 1098971775351849002) (lf 16443547845) (lf 16443547845)) (lf 3375445)) (node (node (lf 32438747504683) (lf 116553870311468) (lf 32438747504683) (lf 32438747504683)) (node (lf 128107132035209) (lf 738671706507608084) (lf 128107132035209) (lf 128107132035209)) (node (lf 131957302051044) (lf 8560145031993947045938) (lf 131957302051044) (lf 131957302051044)) (lf 131954482479132)))) (node (node (node (node (lf 1335431) (lf 116561319460908) (lf 1335431) (lf 1335431)) (node (lf 59927477723179) (lf 1116994970222805038) (lf 59927477723179) (lf 59927477723179)) (node (lf 61028197556239) (lf 8781442893991406600212) (lf 61028197556239) (lf 61028197556239)) (node (lf 62129856913489) (lf 1062977062656868408) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 237573) (lf 756691601501437980) (lf 237573) (lf 237573)) (node (lf 3825623077) (lf 1004407180038225934) (lf 3825623077) (lf 3825623077)) (node (lf 12618104419557378146326) (lf 936852087324147772) (lf 12618104419557378146326) (lf 12618104419557378146326)) (lf 136905708339416)) (node (node (lf 88520954929301) (lf 1116998268757737500) (lf 88520954929301) (lf 88520954929301)) (node (lf 103916399648939) (lf 116011093688376) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101305045) (lf 8707800041680603316260) (lf 15101305045) (lf 15101305045)) (lf 3178789)) (node (node (lf 100616656707719) (lf 9150485872852442087464) (lf 100616656707719) (lf 100616656707719)) (node (lf 106115624304816) (lf 8560226073697495678984) (lf 106115624304816) (lf 106115624304816)) (node (lf 66527500509225) (lf 8707664940288851722288) (lf 66527500509225) (lf 66527500509225)) (lf 3162467))) (node (node (node (lf 11074084997) (lf 105564055633984) (lf 11074084997) (lf 11074084997)) (node (lf 26941189316623) (lf 1080980466318344238) (lf 26941189316623) (lf 26941189316623)) (node (lf 53331750412365) (lf 8707718968091217477652) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507192107217) (lf 8781695117560772362300) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 401423) (lf 900812289282998300) (lf 401423) (lf 401423)) (node (lf 7852236837) (lf 1004393987374891044) (lf 7852236837) (lf 7852236837)) (node (lf 6510288981) (lf 747687701855387684) (lf 6510288981) (lf 6510288981)) (lf 137455329968348)) (node (node (lf 10671579275) (lf 1117024657037197340) (lf 10671579275) (lf 10671579275)) (node (lf 4362575931) (lf 1099000917376532542) (lf 4362575931) (lf 4362575931)) (node (lf 1892581) (lf 1044926379994841126) (lf 1892581) (lf 1892581)) (lf 3424567)) (node (node (lf 57728185999399) (lf 131948911902764) (lf 57728185999399) (lf 57728185999399)) (node (lf 1026937276696404162) (lf 792711603501269006) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 136905372803241) (lf 9002857881465015205936) (lf 136905372803241) (lf 136905372803241)) (lf 3416479))) (node (node (node (lf 13355835527) (lf 954846689523630104) (lf 13355835527) (lf 13355835527)) (node (lf 1450033) (lf 8855365002464456196160) (lf 1450033) (lf 1450033)) (node (lf 6510223433) (lf 1062939682751217700) (lf 6510223433) (lf 6510223433)) (lf 16577880243)) (node (node (lf 1946361877) (lf 136347495268380) (lf 1946361877) (lf 1946361877)) (node (lf 1107989974220161174) (lf 1099000915631702052) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16711885001) (lf 6936768495413189017636) (lf 16711885001) (lf 16711885001)) (lf 7584096321)) (node (node (lf 8191210140627843104918) (lf 1080950779504066590) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4362592315) (lf 6567779555349635563528) (lf 4362592315) (lf 4362592315)) (node (lf 7047258181) (lf 8781442906086034505770) (lf 7047258181) (lf 7047258181)) (lf 3227975)) (node (node (lf 128104984289447) (lf 1116994970222805036) (lf 128104984289447) (lf 128104984289447)) (node (lf 57729259970569) (lf 765699907515662356) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943819) (lf 882803388063350834) (lf 16040943819) (lf 16040943819)) (lf 107214597963804))) (node (node (node (lf 900803497552822404) (lf 954846689523761176) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 16107700401) (lf 8855446074954330406990) (lf 16107700401) (lf 16107700401)) (node (lf 1728659) (lf 846773497706807344) (lf 1728659) (lf 1728659)) (lf 16712130791)) (node (node (lf 10671562903) (lf 1008906378532012060) (lf 10671562903) (lf 10671562903)) (node (lf 35737953443865) (lf 950357389721616432) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827019) (lf 882795691481956388) (lf 1827019) (lf 1827019)) (lf 3408153)) (node (node (lf 417827) (lf 8855364983772758523934) (lf 417827) (lf 417827)) (node (lf 106115691405471) (lf 6936777487219280986120) (lf 106115691405471) (lf 106115691405471)) (node (lf 1892455) (lf 8560136020396645777450) (lf 1892455) (lf 1892455)) (lf 3490133)) (node (node (lf 90068884478223274941366282) (lf 1008919572671741996) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8560262138234951729288) (lf 8781388850795878055956) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7584211023) (lf 8781695112063214223410) (lf 7584211023) (lf 7584211023)) (lf 89620801224734)))) (node (node (node (node (lf 1597579) (lf 136347495268387) (lf 1597579) (lf 1597579)) (node (lf 59926672416805) (lf 109956263641134) (lf 59926672416805) (lf 59926672416805)) (node (lf 12322920480632667160590) (lf 7010564470111323176980) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 62129856716849) (lf 1099009158747635768) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5167751197) (lf 837756396002066460) (lf 5167751197) (lf 5167751197)) (node (lf 4094058517) (lf 950352989795991572) (lf 4094058517) (lf 4094058517)) (node (lf 2023641) (lf 1098981673909780540) (lf 2023641) (lf 2023641)) (lf 2056435)) (node (node (lf 119307817394325) (lf 1117002666804314140) (lf 119307817394325) (lf 119307817394325)) (node (lf 138001394393259) (lf 129756532932664) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827023) (lf 8781713118765142343716) (lf 1827023) (lf 1827023)) (lf 3227943)) (node (node (lf 1035927981128999074) (lf 8855392010868080934952) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 565315) (lf 666610813934665742) (lf 565315) (lf 565315)) (node (lf 136905372803303) (lf 855780690384846896) (lf 136905372803303) (lf 136905372803303)) (lf 3309929))) (node (node (node (lf 13221798021) (lf 123158389325900) (lf 13221798021) (lf 13221798021)) (node (lf 61026184060943) (lf 1117024657037197358) (lf 61026184060943) (lf 61026184060943)) (node (lf 62127843434569) (lf 9003056024455457079316) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507191877809) (lf 9003056047545201262654) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 401417) (lf 1080956277062172700) (lf 401417) (lf 401417)) (node (lf 1499191) (lf 950357388916310052) (lf 1499191) (lf 1499191)) (node (lf 6510288969) (lf 6494019616045590200356) (lf 6510288969) (lf 6510288969)) (lf 1126034063100707004)) (node (node (lf 837756402512576650) (lf 8264898036627138740254) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4094124061) (lf 6936615357632695353352) (lf 4094124061) (lf 4094124061)) (node (lf 1925351) (lf 7674692302657953431590) (lf 1925351) (lf 1925351)) (lf 3359035)) (node (node (lf 57727649128485) (lf 900819985864507436) (lf 57727649128485) (lf 57727649128485)) (node (lf 1026937276495052932) (lf 9002812826777043746830) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8855486620552901755048) (lf 8707746005082144538672) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3473791))) (node (node (node (lf 1677795335) (lf 711652306961285144) (lf 1677795335) (lf 1677795335)) (node (lf 3288719401) (lf 9150666030031676768320) (lf 3288719401) (lf 3288719401)) (node (lf 132505178595529) (lf 846768000148668454) (lf 132505178595529) (lf 132505178595529)) (lf 8121131123)) (node (node (lf 117108257235091) (lf 109955994992668) (lf 117108257235091) (lf 117108257235091)) (node (lf 3825655849) (lf 122606687027238) (lf 3825655849) (lf 3825655849)) (node (lf 761931) (lf 8707655926492527198244) (lf 761931) (lf 761931)) (lf 3252619)) (node (node (lf 106113677910169) (lf 864777994169073694) (lf 106113677910169) (lf 106113677910169)) (node (lf 4362592303) (lf 6936723444023752441864) (lf 4362592303) (lf 4362592303)) (node (lf 6778560549) (lf 7010564482205951082538) (lf 6778560549) (lf 6778560549)) (lf 3457353)) (node (node (lf 128104447385737) (lf 1008911876090232876) (lf 128104447385737) (lf 128104447385737)) (node (lf 99135754527527676485877768) (lf 846764700808478740) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9224444023324234301610) (lf 1071954575231483954) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 107215269134364))) (node (node (node (lf 900812294652502148) (lf 819738698689396760) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 3691405331) (lf 950352988990685192) (lf 3691405331) (lf 3691405331)) (node (lf 102762089264516544363790356) (lf 1098975076840013872) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 2039929)) (node (node (lf 10671546503) (lf 900822184887795740) (lf 10671546503) (lf 10671546503)) (node (lf 1531963) (lf 950362887279837232) (lf 1531963) (lf 1531963)) (node (lf 2056403) (lf 1071946878650089508) (lf 2056403) (lf 2056403)) (lf 3522841)) (node (node (lf 1466531) (lf 819747494782418984) (lf 1466531) (lf 1466531)) (node (lf 105565935583390) (lf 855758700152291336) (lf 105565935583390) (lf 105565935583390)) (node (lf 6912794663) (lf 8707718980185845383210) (lf 6912794663) (lf 6912794663)) (lf 3473751)) (node (node (lf 128655344099490) (lf 1080987063388209196) (lf 128655344099490) (lf 128655344099490)) (node (lf 5302231115) (lf 6567806583544469602324) (lf 5302231115) (lf 5302231115)) (node (lf 132507192090831) (lf 855787287454646328) (lf 132507192090831) (lf 132507192090831)) (lf 1080971124227833896))))) (node (node (node (node (node (lf 1106053) (lf 105564055535660) (lf 1106053) (lf 1106053)) (node (lf 33538393350187) (lf 100060658843694) (lf 33538393350187) (lf 33538393350187)) (node (lf 44535388921925) (lf 9002776801278559600660) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407344877774) (lf 1098981670956531768) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 11476787339) (lf 1080947480969199640) (lf 11476787339) (lf 11476787339)) (node (lf 133603213631667) (lf 950362884595482632) (lf 133603213631667) (lf 133603213631667)) (node (lf 8117540287063797563540) (lf 1098976176351641650) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 113643491687329514818043960)) (node (node (lf 31337759285257) (lf 1080966172666970140) (lf 31337759285257) (lf 31337759285257)) (node (lf 94902964506261946789871642) (lf 1071979318672736304) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 9224371956932425629850) (lf 8560136017098110894116) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3522845)) (node (node (lf 1026913085091496068) (lf 1116985074618056744) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 4362592313) (lf 7231970428395444469768) (lf 4362592313) (lf 4362592313)) (node (lf 16577847527) (lf 9003056036550084984874) (lf 16577847527) (lf 16577847527)) (lf 3539291))) (node (node (node (lf 1409359877) (lf 105564055535662) (lf 1409359877) (lf 1409359877)) (node (lf 59927477723173) (lf 113254932774958) (lf 59927477723173) (lf 59927477723173)) (node (lf 8781650092566125297862) (lf 882786895388934164) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584194609) (lf 9002866895261339729980) (lf 7584194609) (lf 7584194609))) (node (node (lf 43433863667727) (lf 1080950779503951900) (lf 43433863667727) (lf 43433863667727)) (node (lf 4094107685) (lf 116009483894820) (lf 4094107685) (lf 4094107685)) (node (lf 2023647) (lf 1062963872007028816) (lf 2023647) (lf 2023647)) (lf 16846332141)) (node (node (lf 972865490711134344) (lf 136347495530524) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 138001260109995) (lf 1044957721713770556) (lf 138001260109995) (lf 138001260109995)) (node (lf 123709622460577) (lf 6936741474914936373286) (lf 123709622460577) (lf 123709622460577)) (lf 3178801)) (node (node (lf 31338833174565) (lf 100059182383148) (lf 31338833174565) (lf 31338833174565)) (node (lf 1613893) (lf 6567779558648170446862) (lf 1613893) (lf 1613893)) (node (lf 128108608430249) (lf 1098975073886732336) (lf 128108608430249) (lf 128108608430249)) (lf 3342703))) (node (node (node (lf 4765048839) (lf 83565836730392) (lf 4765048839) (lf 4765048839)) (node (lf 61027123585067) (lf 900825483691229248) (lf 61027123585067) (lf 61027123585067)) (node (lf 53331750395977) (lf 792723705108496420) (lf 53331750395977) (lf 53331750395977)) (node (lf 1085498367919587536) (lf 8781713156148537688168) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 82814444134824463330082835) (lf 105557411594268) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 93696104730989123407855638) (lf 1004407181514620964) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101272277) (lf 7674611236765148987428) (lf 15101272277) (lf 15101272277)) (lf 991329)) (node (node (lf 1288063580369010710) (lf 837756396002181150) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 4094009373) (lf 765699906710355976) (lf 4094009373) (lf 4094009373)) (node (lf 1925283) (lf 792726996664057898) (lf 1925283) (lf 1925283)) (lf 3375425)) (node (node (lf 57728186064937) (lf 1116992771199516716) (lf 57728186064937) (lf 57728186064937)) (node (lf 15503794375) (lf 8560136005003482988558) (lf 15503794375) (lf 15503794375)) (node (lf 7449960491) (lf 8707908134668730171440) (lf 7449960491) (lf 7449960491)) (lf 837759151089598488))) (node (node (node (lf 40134926082057) (lf 83565971079192) (lf 40134926082057) (lf 40134926082057)) (node (lf 7583703085) (lf 8265069196502723313736) (lf 7583703085) (lf 7583703085)) (node (lf 131955422773448) (lf 93469226237994) (lf 131955422773448) (lf 131955422773448)) (lf 16712114389)) (node (node (lf 954846693886673028) (lf 131948911902748) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 66524279136281) (lf 950362886877184042) (lf 66524279136281) (lf 66524279136281)) (node (lf 1007643) (lf 7010564478907416199204) (lf 1007643) (lf 1007643)) (lf 3293449)) (node (node (lf 123156108132504) (lf 7084387480700872769566) (lf 123156108132504) (lf 123156108132504)) (node (lf 4228341807) (lf 765686707202113544) (lf 4228341807) (lf 4228341807)) (node (lf 16443613413) (lf 882798990016839722) (lf 16443613413) (lf 16443613413)) (lf 3440975)) (node (node (lf 1044931881915957384) (lf 1008916274136809516) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 128107132035269) (lf 6272631656766815633428) (lf 128107132035269) (lf 128107132035269)) (node (lf 13429720636300764741676) (lf 8781496953679609561138) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 123156241842204)))) (node (node (node (node (lf 1597573) (lf 10939367468) (lf 1597573) (lf 1597573)) (node (lf 3020251173) (lf 864793387331960878) (lf 3020251173) (lf 3020251173)) (node (lf 7315529805) (lf 7010555462912068419604) (lf 7315529805) (lf 7315529805)) (node (lf 62129856946257) (lf 1098982770468175928) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 909820593553129611) (lf 954846689524023320) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 1089973376418857106) (lf 1004392886386851854) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 729111) (lf 127554087092280) (lf 729111) (lf 729111)) (lf 136905708437736)) (node (node (lf 84628054252196339615170568) (lf 954868679756480540) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 94905178115550791936065562) (lf 1062965522482430002) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6241820749) (lf 8707718976887310499876) (lf 6241820749) (lf 6241820749)) (lf 3473695)) (node (node (lf 88859811120685952419553314) (lf 9150449844055423057960) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 106115691421857) (lf 8781496930589865377800) (lf 106115691421857) (lf 106115691421857)) (node (lf 15503777959) (lf 7010564485504485965872) (lf 15503777959) (lf 15503777959)) (lf 3440993))) (node (node (node (lf 4630683653) (lf 900822190994817082) (lf 4630683653) (lf 4630683653)) (node (lf 34637904994347) (lf 954876376337989678) (lf 34637904994347) (lf 34637904994347)) (node (lf 8781650092016033906830) (lf 7010609506107596963860) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129454063665) (lf 8707800054874742849596) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 113260302033030) (lf 819747494782369820) (lf 113260302033030) (lf 113260302033030)) (node (lf 7852204069) (lf 10738098232) (lf 7852204069) (lf 7852204069)) (node (lf 2023575) (lf 1071986464424575084) (lf 2023575) (lf 2023575)) (lf 16443613373)) (node (node (lf 3959660571) (lf 1117009263874179100) (lf 3959660571) (lf 3959660571)) (node (lf 9224227824150619963546) (lf 1004417078864248894) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1013431976446263456) (lf 801731996895559718) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3522869)) (node (node (lf 26940786663433) (lf 113254932529196) (lf 26940786663433) (lf 26940786663433)) (node (lf 97926681115943859833552900) (lf 6494019603950962294798) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 136904835899561) (lf 8560136023695180660784) (lf 136904835899561) (lf 136904835899561)) (lf 3506553))) (node (node (node (lf 13355786375) (lf 864774695634042904) (lf 13355786375) (lf 13355786375)) (node (lf 61026049777679) (lf 1080969471202000960) (lf 61026049777679) (lf 61026049777679)) (node (lf 6510223437) (lf 855774099891798052) (lf 6510223437) (lf 6510223437)) (lf 1085497268139327664)) (node (node (lf 12013756563) (lf 116553870049308) (lf 12013756563) (lf 12013756563)) (node (lf 135801968418983) (lf 1062972118612672548) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101272265) (lf 9002776810074652622884) (lf 15101272265) (lf 15101272265)) (lf 794689)) (node (node (lf 105014032031895) (lf 927828389891768350) (lf 105014032031895) (lf 105014032031895)) (node (lf 35738356244535) (lf 1044923083607834632) (lf 35738356244535) (lf 35738356244535)) (node (lf 1876069) (lf 7674638261661448142890) (lf 1876069) (lf 1876069)) (lf 3195205)) (node (node (lf 92919941079177) (lf 954865381221548076) (lf 92919941079177) (lf 92919941079177)) (node (lf 8486430125394151096454) (lf 9002866869972572291086) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906726091) (lf 9003074054247129382960) (lf 15906726091) (lf 15906726091)) (lf 10939121692))) (node (node (node (lf 110511187370117) (lf 900803493190008856) (lf 110511187370117) (lf 110511187370117)) (node (lf 132504104607913) (lf 1080977167783411788) (lf 132504104607913) (lf 132504104607913)) (node (lf 1745107) (lf 1062942981286101034) (lf 1745107) (lf 1745107)) (lf 991351)) (node (node (lf 2080579607) (lf 900819985864507420) (lf 2080579607) (lf 2080579607)) (node (lf 3825541145) (lf 1062965521945559082) (lf 3825541145) (lf 3825541145)) (node (lf 1810635) (lf 9002812838871671652388) (lf 1810635) (lf 1810635)) (lf 3522833)) (node (node (lf 303139) (lf 8265042151815214858270) (lf 303139) (lf 303139)) (node (lf 4228309023) (lf 6936768480020026228744) (lf 4228309023) (lf 4228309023)) (node (lf 16443547813) (lf 7010609518202224869418) (lf 16443547813) (lf 16443547813)) (lf 3391829)) (node (node (lf 58827026571307) (lf 123151745384492) (lf 58827026571307) (lf 58827026571307)) (node (lf 128107668906121) (lf 6936714443421567451156) (lf 128107668906121) (lf 128107668906121)) (node (lf 1957999) (lf 8707718984583891894322) (lf 1957999) (lf 1957999)) (lf 136350381572124)))) (node (node (node (node (lf 1597575) (lf 123151745122339) (lf 1597575) (lf 1597575)) (node (lf 7315234859) (lf 927847081589604398) (lf 7315234859) (lf 7315234859)) (node (lf 12322785372643846045710) (lf 9002803822876323872788) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 62129856913457) (lf 1071984262045827128) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 368669) (lf 86864371630108) (lf 368669) (lf 368669)) (node (lf 3825623061) (lf 1044957718626762766) (lf 3825623061) (lf 3825623061)) (node (lf 1777875) (lf 1044938478381236284) (lf 1777875) (lf 1777875)) (lf 136905574121688)) (node (node (lf 84122774184073) (lf 109956263641116) (lf 84122774184073) (lf 84122774184073)) (node (lf 103916399648923) (lf 122608163455032) (lf 103916399648923) (lf 103916399648923)) (node (lf 1843421) (lf 9002947946860493013028) (lf 1843421) (lf 1843421)) (lf 3195173)) (node (node (lf 127005875314855) (lf 1080956277062467624) (lf 127005875314855) (lf 127005875314855)) (node (lf 106115624304800) (lf 8707800026287440527368) (lf 106115624304800) (lf 106115624304800)) (node (lf 108807751488355205487820840) (lf 8781451916583824146480) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3309923))) (node (node (node (lf 13221568645) (lf 107215269232704) (lf 13221568645) (lf 13221568645)) (node (lf 61026184060967) (lf 1117009263874179118) (lf 61026184060967) (lf 61026184060967)) (node (lf 62127843434573) (lf 9002866873271107174420) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192107185) (lf 9003056046445689634876) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 663567) (lf 92364077334556) (lf 663567) (lf 663567)) (node (lf 7852236821) (lf 950352990869733412) (lf 7852236821) (lf 7852236821)) (node (lf 5973385289) (lf 6936723459416915230756) (lf 5973385289) (lf 5973385289)) (lf 137455329968316)) (node (node (lf 12550660251) (lf 756691601904173086) (lf 12550660251) (lf 12550660251)) (node (lf 35738222026797) (lf 1062972121565462608) (lf 35738222026797) (lf 35738222026797)) (node (lf 1925349) (lf 1062940778772758566) (lf 1925349) (lf 1925349)) (lf 3506487)) (node (node (lf 57727112241161) (lf 136347495284780) (lf 57727112241161) (lf 57727112241161)) (node (lf 954873085387358340) (lf 6936768483318561112078) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 132506789159081) (lf 8560145030894435418160) (lf 132506789159081) (lf 132506789159081)) (lf 3359103))) (node (node (node (lf 11208417415) (lf 1008889885857382424) (lf 11208417415) (lf 11208417415)) (node (lf 3288719405) (lf 8855392024062220468288) (lf 3288719405) (lf 3288719405)) (node (lf 7583965257) (lf 1098968479770247204) (lf 7583965257) (lf 7583965257)) (lf 16846315699)) (node (node (lf 46731190542357) (lf 100059182383132) (lf 46731190542357) (lf 46731190542357)) (node (lf 1107986125593821334) (lf 950352991003951142) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14564270233) (lf 7010555471708161441828) (lf 14564270233) (lf 14564270233)) (lf 3162371)) (node (node (lf 8191210140627843104910) (lf 1116979577059901470) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 35738356211759) (lf 6936714436824497684488) (lf 35738356211759) (lf 35738356211759)) (node (lf 7047258149) (lf 9002803834970951778346) (lf 7047258149) (lf 7047258149)) (lf 3375433)) (node (node (lf 128104447402121) (lf 900825483422728236) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729796874249) (lf 792721505279934484) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943787) (lf 936846584397103154) (lf 16040943787) (lf 16040943787)) (lf 102265520603164))) (node (node (node (lf 900812293645844612) (lf 1008889885857513496) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 131954281685160) (lf 9150666047623862812768) (lf 131954281685160) (lf 131954281685160)) (node (lf 1744981) (lf 882802294725836848) (lf 1744981) (lf 1744981)) (lf 16712130743)) (node (node (lf 10268893319) (lf 1080963973643681820) (lf 10268893319) (lf 10268893319)) (node (lf 66524816023593) (lf 1004400585250062384) (lf 66524816023593) (lf 66524816023593)) (node (lf 2056415) (lf 936838887815708708) (lf 2056415) (lf 2056415)) (lf 3424537)) (node (node (lf 1351843) (lf 9150512888952648220702) (lf 1351843) (lf 1351843)) (node (lf 106115691372703) (lf 7010564463514253410312) (lf 106115691372703) (lf 106115691372703)) (node (lf 7449944167) (lf 8707709972986590625834) (lf 7449944167) (lf 7449944167)) (lf 3539285)) (node (node (lf 90068884532267569981440010) (lf 1008922871206674476) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8560262142083443769480) (lf 9002749779680795328532) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7584210991) (lf 9003056040948131495986) (lf 7584210991) (lf 7584210991)) (lf 86865915248670)))) (node (node (node (node (lf 1335443) (lf 136347495456812) (lf 1335443) (lf 1335443)) (node (lf 4094042157) (lf 927851479636181038) (lf 4094042157) (lf 4094042157)) (node (lf 131405666967755) (lf 8707664924895688933396) (lf 131405666967755) (lf 131405666967755)) (node (lf 7584194665) (lf 7674701321951836094524) (lf 7584194665) (lf 7584194665))) (node (node (lf 1171471) (lf 86866519113756) (lf 1171471) (lf 1171471)) (node (lf 7852236851) (lf 950356288330924052) (lf 7852236851) (lf 7852236851)) (node (lf 1777815) (lf 1062953976402378814) (lf 1777815) (lf 1777815)) (lf 2056427)) (node (node (lf 119307817394313) (lf 113254932774940) (lf 119307817394313) (lf 119307817394313)) (node (lf 105015911276715) (lf 129757338239032) (lf 105015911276715) (lf 105015911276715)) (node (lf 1826975) (lf 9003074047650059616292) (lf 1826975) (lf 1826975)) (lf 3326247)) (node (node (lf 1035920284480454790) (lf 9150539916047970631720) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 581699) (lf 6936642382528994508814) (lf 581699) (lf 581699)) (node (lf 132506789404873) (lf 936845484885475376) (lf 132506789404873) (lf 132506789404873)) (lf 3342697))) (node (node (node (lf 882795696851320965) (lf 1080987068958376032) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 34637770743847) (lf 1080963973643862070) (lf 34637770743847) (lf 34637770743847)) (node (lf 5436465225) (lf 8781713109969049321492) (lf 5436465225) (lf 5436465225)) (node (lf 132507057856721) (lf 9003074061943710777406) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 663561) (lf 1116985074618007580) (lf 663561) (lf 663561)) (node (lf 34638441930803) (lf 116009483042852) (lf 34638441930803) (lf 34638441930803)) (node (lf 6510288921) (lf 6567806592340562624548) (lf 6510288921) (lf 6510288921)) (lf 134156258083004)) (node (node (lf 4093878293) (lf 8855193846986918133790) (lf 4093878293) (lf 4093878293)) (node (lf 33539064438813) (lf 7674485120582419595272) (lf 33539064438813) (lf 33539064438813)) (node (lf 1990887) (lf 8560136018197622521894) (lf 1990887) (lf 1990887)) (lf 3391803)) (node (node (lf 31338833158153) (lf 100060658843692) (lf 31338833158153) (lf 31338833158153)) (node (lf 1630279) (lf 846754799298215950) (lf 1630279) (lf 1630279)) (node (lf 9150634525732254580904) (lf 8560226095687728234544) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3506559))) (node (node (node (lf 1677795333) (lf 711652307095502872) (lf 1677795333) (lf 1677795333)) (node (lf 4362477615) (lf 927851479636213832) (lf 4362477615) (lf 4362477615)) (node (lf 132506252353743) (lf 1044926383753330726) (lf 132506252353743) (lf 132506252353743)) (lf 8121131093)) (node (node (lf 117108257235077) (lf 5100650524) (lf 117108257235077) (lf 117108257235077)) (node (lf 3825655833) (lf 1004407181648838694) (lf 3825655833) (lf 3825655833)) (node (lf 761883) (lf 8781442902787499622436) (lf 761883) (lf 761883)) (lf 3293443)) (node (node (lf 123705863954585) (lf 86866519244830) (lf 123705863954585) (lf 123705863954585)) (node (lf 4362592287) (lf 7674593206973476683784) (lf 4362592287) (lf 4362592287)) (node (lf 15906709733) (lf 8707664936990316838954) (lf 15906709733) (lf 15906709733)) (lf 3539273)) (node (node (lf 128104984289417) (lf 1080969471201902636) (lf 128104984289417) (lf 128104984289417)) (node (lf 99135754527527676485861384) (lf 855771900063236116) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1941613) (lf 1098976173398360114) (lf 1941613) (lf 1941613)) (lf 109962102112284))) (node (node (node (lf 352267) (lf 83567984361496) (lf 352267) (lf 352267)) (node (lf 7717969971) (lf 950356287525617672) (lf 7717969971) (lf 7717969971)) (node (lf 102762974726248130400632852) (lf 97867272749106) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8121131113)) (node (node (lf 12282224791) (lf 102259682131996) (lf 12282224791) (lf 12282224791)) (node (lf 34638710399027) (lf 1004406082808283184) (lf 34638710399027) (lf 34638710399027)) (node (lf 1728667) (lf 1098968476816965668) (lf 1728667) (lf 1728667)) (lf 3375389)) (node (node (lf 3020234789) (lf 837761893560336424) (lf 3020234789) (lf 3020234789)) (node (lf 105565935550622) (lf 936823494652919816) (lf 105565935550622) (lf 105565935550622)) (node (lf 16040927463) (lf 9002866885365735079978) (lf 16040927463) (lf 16040927463)) (lf 3539287)) (node (node (lf 128654337392778) (lf 1117015860944044076) (lf 128654337392778) (lf 128654337392778)) (node (lf 99740291179273090748661770) (lf 765693304271880212) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132507192058063) (lf 936852081955274808) (lf 132507192058063) (lf 132507192058063)) (lf 100066497314860))))) (node (node (node (node (node (lf 1138821) (lf 107215269134380) (lf 1138821) (lf 1138821)) (node (lf 3288703019) (lf 954863182198259758) (lf 3288703019) (lf 3288703019)) (node (lf 5167996997) (lf 6567833605142233874452) (lf 5167996997) (lf 5167996997)) (node (lf 1974385) (lf 936853181466918968) (lf 1974385) (lf 1974385))) (node (node (lf 13624270987) (lf 1116976278525034520) (lf 13624270987) (lf 13624270987)) (node (lf 837769598262853778) (lf 950373879711924232) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9003002018649834406036) (lf 103364830920760) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 136905775554793)) (node (node (lf 10330428896601853558792) (lf 1116994970222805020) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 94905178124558541550665770) (lf 1098994319367241776) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510321749) (lf 8707709969688055742500) (lf 6510321749) (lf 6510321749)) (lf 3359007)) (node (node (lf 125355399856260) (lf 6863008542915004121128) (lf 125355399856260) (lf 125355399856260)) (node (lf 4362543153) (lf 7674692286165279014920) (lf 4362543153) (lf 4362543153)) (node (lf 16040911047) (lf 9003074050948594499626) (lf 16040911047) (lf 16040911047)) (lf 3318163))) (node (node (node (lf 4630585349) (lf 13086851118) (lf 4630585349) (lf 4630585349)) (node (lf 7315234853) (lf 123151745384494) (lf 7315234853) (lf 7315234853)) (node (lf 8191291231262545068174) (lf 1062930883168108564) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129722499121) (lf 7674728343549600366652) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 86871016292486) (lf 1116979577059786780) (lf 86871016292486) (lf 86871016292486)) (node (lf 4094107669) (lf 122606553661476) (lf 4094107669) (lf 4094107669)) (node (lf 1826967) (lf 1071971071261786192) (lf 1826967) (lf 1826967)) (lf 16846332093)) (node (node (lf 972865490711117960) (lf 1117005965339246620) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 7010609527555859234970) (lf 1062965523153518652) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1013431976714764496) (lf 792724797640802342) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3244337)) (node (node (lf 22542605918217) (lf 102258474074156) (lf 22542605918217) (lf 22542605918217)) (node (lf 46734412161093) (lf 6936714440123032567822) (lf 46734412161093) (lf 46734412161093)) (node (lf 136905372803301) (lf 7010609521500759752752) (lf 136905372803301) (lf 136905372803301)) (lf 3482023))) (node (node (node (lf 9597689991) (lf 83565970948120) (lf 9597689991) (lf 9597689991)) (node (lf 61026049810447) (lf 7600959383852160712768) (lf 61026049810447) (lf 61026049810447)) (node (lf 62127843418185) (lf 801730904363253796) (lf 62127843418185) (lf 62127843418185)) (node (lf 1085498367919587504) (lf 9003074085033454960744) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10403094675) (lf 109955994976284) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407757334) (lf 1044951123033391140) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564368585) (lf 8560054952304818077732) (lf 14564368585) (lf 14564368585)) (lf 991297)) (node (node (lf 1288063580369010702) (lf 864777994169057310) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 12953559227) (lf 87970057486344) (lf 12953559227) (lf 12953559227)) (node (lf 1990851) (lf 6936768498711723900970) (lf 1990851) (lf 1990851)) (lf 3440961)) (node (node (lf 57727649128457) (lf 900822184887795756) (lf 57727649128457) (lf 57727649128457)) (node (lf 13490512007) (lf 8707709957593427836942) (lf 13490512007) (lf 13490512007)) (node (lf 7181262891) (lf 8781695110963702595632) (lf 7181262891) (lf 7181262891)) (lf 107213658325020))) (node (node (node (lf 79791760605869319544422404) (lf 819738698689380376) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 4362477609) (lf 8855365006862502707272) (lf 4362477609) (lf 4362477609)) (node (lf 131956429430990) (lf 846770199171924010) (lf 131956429430990) (lf 131956429430990)) (lf 16443547861)) (node (node (lf 116558232961156) (lf 136347495284764) (lf 116558232961156) (lf 116558232961156)) (node (lf 4362543145) (lf 1004407181917274154) (lf 4362543145) (lf 4362543145)) (node (lf 12765696388744587329562) (lf 7674647265562168016932) (lf 12765696388744587329562) (lf 12765696388744587329562)) (lf 3326217)) (node (node (lf 1008911880453079192) (lf 8264979101420431556638) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 4228341791) (lf 6936741458422261956616) (lf 4228341791) (lf 4228341791)) (node (lf 15906676933) (lf 1044928579018096682) (lf 15906676933) (lf 15906676933)) (lf 3457359)) (node (node (lf 1044931881915941000) (lf 1080973869248479276) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 114912455598217) (lf 6493992585651732906004) (lf 114912455598217) (lf 114912455598217)) (node (lf 16175177963) (lf 9002857882564526833714) (lf 16175177963) (lf 16175177963)) (lf 123158389325852)))) (node (node (node (node (lf 1138823) (lf 13086851116) (lf 1138823) (lf 1138823)) (node (lf 59926403964965) (lf 1008908577555300398) (lf 59926403964965) (lf 59926403964965)) (node (lf 7315497029) (lf 8560081965106489327636) (lf 7315497029) (lf 7315497029)) (node (lf 62129856946225) (lf 1062957271447273528) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 237579) (lf 1116976278525280280) (lf 237579) (lf 237579)) (node (lf 8929061901273685835922) (lf 1004399483456716814) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 581655) (lf 129753110380600) (lf 581655) (lf 581655)) (lf 136905708437720)) (node (node (lf 10330573028832560988168) (lf 1008911876090232860) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 105016045559987) (lf 1062972119552196658) (lf 105016045559987) (lf 105016045559987)) (node (lf 6241820701) (lf 9002866882067200196644) (lf 6241820701) (lf 6241820701)) (lf 3490079)) (node (node (lf 88859811084653856798556166) (lf 900812289551695912) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 106115691323553) (lf 7674701293364533772296) (lf 106115691323553) (lf 106115691323553)) (node (lf 9076870068535266164902) (lf 7674647272159237783600) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3514795))) (node (node (node (lf 4630814725) (lf 1008908582051905594) (lf 4630814725) (lf 4630814725)) (node (lf 26941189349391) (lf 1117005965339246638) (lf 26941189349391) (lf 26941189349391)) (node (lf 1712209) (lf 8707709960891962720276) (lf 1712209) (lf 1712209)) (node (lf 7583965233) (lf 8781587031169715273788) (lf 7583965233) (lf 7583965233))) (node (node (lf 927828394254614662) (lf 837761893560287260) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 7852204053) (lf 14966587448) (lf 7852204053) (lf 7852204053)) (node (lf 9076798002143725928598) (lf 1099008062188847212) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 16443482301)) (node (node (lf 3959676955) (lf 1080987063388209180) (lf 3959676955) (lf 3959676955)) (node (lf 9224218816401005428890) (lf 1062972120357503038) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 876647) (lf 6936777503711955402790) (lf 876647) (lf 876647)) (lf 3359031)) (node (node (lf 57727649128487) (lf 116553870065708) (lf 57727649128487) (lf 57727649128487)) (node (lf 125908377215173) (lf 765690005736996878) (lf 125908377215173) (lf 125908377215173)) (node (lf 128108474212521) (lf 8707709976285125509168) (lf 128108474212521) (lf 128108474212521)) (lf 3187075))) (node (node (node (lf 10134610055) (lf 900803493189877784) (lf 10134610055) (lf 10134610055)) (node (lf 61027123585039) (lf 1116998268757835840) (lf 61027123585039) (lf 61027123585039)) (node (lf 7583965261) (lf 936838893184614436) (lf 7583965261) (lf 7583965261)) (lf 16577896691)) (node (node (lf 1220629) (lf 123151745122332) (lf 1220629) (lf 1220629)) (node (lf 855784546461073558) (lf 1071979317867429924) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16711950553) (lf 6567833613938326896676) (lf 16711950553) (lf 16711950553)) (lf 8121098305)) (node (node (lf 105014031999119) (lf 954849988058644510) (lf 105014031999119) (lf 105014031999119)) (node (lf 35738356244527) (lf 1062937482117349384) (lf 35738356244527) (lf 35738356244527)) (node (lf 7315726437) (lf 8560081977201117233194) (lf 7315726437) (lf 7315726437)) (lf 3227973)) (node (node (lf 128104447402149) (lf 1008908577555300396) (lf 128104447402149) (lf 128104447402149)) (node (lf 1646665) (lf 738678309751390228) (lf 1646665) (lf 1646665)) (node (lf 15906726059) (lf 846774590507515954) (lf 15906726059) (lf 15906726059)) (lf 13086605340))) (node (node (node (lf 110512261243017) (lf 83567984345112) (lf 110512261243017) (lf 110512261243017)) (node (lf 12886352040) (lf 1080987063388209228) (lf 12886352040) (lf 12886352040)) (node (lf 1728707) (lf 1098971778305130538) (lf 1728707) (lf 1728707)) (lf 974903)) (node (node (lf 3691192343) (lf 100060658843676) (lf 3691192343) (lf 3691192343)) (node (lf 8120639529) (lf 1098994318964588586) (lf 8120639529) (lf 8120639529)) (node (lf 2056413) (lf 846766893926121508) (lf 2056413) (lf 2056413)) (lf 3358995)) (node (node (lf 319523) (lf 8855337962174994251806) (lf 319523) (lf 319523)) (node (lf 4228243487) (lf 7674638242969750470664) (lf 4228243487) (lf 4228243487)) (node (lf 15369543845) (lf 7231970447087142141994) (lf 15369543845) (lf 15369543845)) (lf 3424597)) (node (node (lf 90067113590792198824411146) (lf 131948912148524) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8560262142083443769540) (lf 7010501419716539875348) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7584211051) (lf 9002866889763781591090) (lf 7584211051) (lf 7584211051)) (lf 136352529055772)))) (node (node (node (node (lf 1204363) (lf 123156241842220) (lf 1204363) (lf 1204363)) (node (lf 33538393350181) (lf 1008911876090232878) (lf 33538393350181) (lf 33538393350181)) (node (lf 12322920481182758551566) (lf 801722101290909716) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7584211025) (lf 1071986461069115448) (lf 7584211025) (lf 7584211025))) (node (node (lf 630813) (lf 86864505847836) (lf 630813) (lf 630813)) (node (lf 7852204083) (lf 1071979316391034894) (lf 7852204083) (lf 7852204083)) (node (lf 1827033) (lf 1062952876890751036) (lf 1827033) (lf 1827033)) (lf 2056315)) (node (node (lf 88520954929289) (lf 1008916274136809500) (lf 88520954929289) (lf 88520954929289)) (node (lf 138001394393267) (lf 127557509644344) (lf 138001394393267) (lf 138001394393267)) (node (lf 1810645) (lf 8707908128071660404772) (lf 1810645) (lf 1810645)) (lf 3162407)) (node (node (lf 127005875298439) (lf 1116985074618302504) (lf 127005875298439) (lf 127005875298439)) (node (lf 106115624206496) (lf 8781587002582412951560) (lf 106115624206496) (lf 106115624206496)) (node (lf 108807456308923179341512744) (lf 9002812845468741419056) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3178857))) (node (node (node (lf 11074183301) (lf 1080971125838446656) (lf 11074183301) (lf 11074183301)) (node (lf 34637904994319) (lf 1080987063388209198) (lf 34637904994319) (lf 34637904994319)) (node (lf 5436465229) (lf 8707908119275567382548) (lf 5436465229) (lf 5436465229)) (node (lf 132507192074449) (lf 8781713131959281877052) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3288457225) (lf 954855485616750620) (lf 3288457225) (lf 3288457225)) (node (lf 7852040213) (lf 950356289404665892) (lf 7852040213) (lf 7852040213)) (node (lf 8120901717) (lf 8560036937906308562980) (lf 8120901717) (lf 8120901717)) (lf 137455329837244)) (node (node (lf 12550627475) (lf 6715371534432717832222) (lf 12550627475) (lf 12550627475)) (node (lf 35738222026781) (lf 1099005866588143720) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990885) (lf 7010609516003201613862) (lf 1990885) (lf 1990885)) (lf 3522871)) (node (node (lf 31339370061861) (lf 837769590141796396) (lf 31339370061861) (lf 31339370061861)) (node (lf 1026930679425286276) (lf 7010555459613533536270) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136904835670185) (lf 8707718983484380266544) (lf 136904835670185) (lf 136904835670185)) (lf 3383707))) (node (node (node (lf 13356032135) (lf 1080947480969052184) (lf 13356032135) (lf 13356032135)) (node (lf 62125695688749) (lf 8855446067257749012544) (lf 62125695688749) (lf 62125695688749)) (node (lf 7584096337) (lf 765703206855852070) (lf 7584096337) (lf 7584096337)) (lf 9224480056519836713138)) (node (node (lf 5704458261) (lf 102258474074140) (lf 5704458261) (lf 5704458261)) (node (lf 1107989974220062870) (lf 950356289538883622) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16711884953) (lf 7674638258362913259556) (lf 16711884953) (lf 16711884953)) (lf 3187075)) (node (node (lf 8191210140627843072142) (lf 819741997224280094) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 35738356211743) (lf 7674584199774221926408) (lf 35738356211743) (lf 35738356211743)) (node (lf 7315693637) (lf 801734195918815274) (lf 7315693637) (lf 7315693637)) (lf 3408201)) (node (node (lf 97318121808009) (lf 105558217064492) (lf 97318121808009) (lf 97318121808009)) (node (lf 99135164195684672269221896) (lf 801728704534691860) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16846250155) (lf 1044932977064607794) (lf 16846250155) (lf 16846250155)) (lf 107214866432028))) (node (node (node (lf 7379454317793297612932) (lf 1080947480969183256) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1466419) (lf 1004380791356112904) (lf 1466419) (lf 1466419)) (node (lf 64327135043605) (lf 1044931881311469616) (lf 64327135043605) (lf 64327135043605)) (lf 16577880247)) (node (node (lf 12282175639) (lf 1116992771199516700) (lf 12282175639) (lf 12282175639)) (node (lf 66524279021593) (lf 116010288349232) (lf 66524279021593) (lf 66524279021593)) (node (lf 1826971) (lf 1044925280483213348) (lf 1826971) (lf 1826971)) (lf 3473689)) (node (node (lf 1368227) (lf 864783491727196200) (lf 1368227) (lf 1368227)) (node (lf 105015911309471) (lf 7674647250169005228040) (lf 105015911309471) (lf 105015911309471)) (node (lf 7047274535) (lf 8781496949281563050026) (lf 7047274535) (lf 7047274535)) (lf 3359063)) (node (node (lf 129205167022219) (lf 1080980466318344236) (lf 129205167022219) (lf 129205167022219)) (node (lf 8560262142083443753096) (lf 6936723450620822208532) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449731119) (lf 8781713126461723738162) (lf 7449731119) (lf 7449731119)) (lf 107212987269150)))) (node (node (node (node (lf 7158066364012550996100) (lf 100066497314862) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59927477755949) (lf 954873077803057198) (lf 59927477755949) (lf 59927477755949)) (node (lf 114912858300559) (lf 9002812830075578630164) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129722695761) (lf 8560145037491505184828) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3154370575) (lf 927828389891653660) (lf 3154370575) (lf 3154370575)) (node (lf 3422855189) (lf 950362885400789012) (lf 3422855189) (lf 3422855189)) (node (lf 1728711) (lf 1044942876427747396) (lf 1728711) (lf 1728711)) (lf 2056379)) (node (node (lf 720660063086346376) (lf 116553870311452) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 105015911211163) (lf 134154579509304) (lf 105015911211163) (lf 105015911211163)) (node (lf 1843297) (lf 9003083054849314373668) (lf 1843297) (lf 1843297)) (lf 3162411)) (node (node (lf 1035927981061849222) (lf 8855446054063609479208) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1614019) (lf 7010429358823966933006) (lf 1614019) (lf 1614019)) (node (lf 132506789404841) (lf 1044931877552980016) (lf 132506789404841) (lf 132506789404841)) (lf 3178861))) (node (node (node (lf 2617319431) (lf 1117015865977405536) (lf 2617319431) (lf 2617319431)) (node (lf 25841409253391) (lf 8855446063959214129210) (lf 25841409253391) (lf 25841409253391)) (node (lf 62128917192783) (lf 9003074038853966594068) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057856689) (lf 8707908152260916215888) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 663601) (lf 3087368220) (lf 663601) (lf 663601)) (node (lf 31339772796967) (lf 122606552809508) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120901705) (lf 765702100364902436) (lf 8120901705) (lf 8120901705)) (lf 909375)) (node (node (lf 10478164998020038606868) (lf 9150341752166807830558) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362575917) (lf 6936642379230459625480) (lf 4362575917) (lf 4362575917)) (node (lf 1892547) (lf 8707709970787567370278) (lf 1892547) (lf 1892547)) (lf 3440955)) (node (node (lf 57728185999397) (lf 954863182198259756) (lf 57728185999397) (lf 57728185999397)) (node (lf 5302198343) (lf 7010609502809062080526) (lf 5302198343) (lf 5302198343)) (node (lf 1925227) (lf 8707800048277673082928) (lf 1925227) (lf 1925227)) (lf 89620398571544))) (node (node (node (lf 2751668233) (lf 7600770210677578252312) (lf 2751668233) (lf 2751668233)) (node (lf 7583703087) (lf 1008916274136842312) (lf 7583703087) (lf 7583703087)) (node (lf 132506252353737) (lf 1062940782262845478) (lf 132506252353737) (lf 132506252353737)) (lf 16712114419)) (node (node (lf 83572884127876) (lf 113254932529180) (lf 83572884127876) (lf 83572884127876)) (node (lf 8120639543) (lf 950356289807319082) (lf 8120639543) (lf 8120639543)) (node (lf 680011) (lf 9002803831672416895012) (lf 680011) (lf 680011)) (lf 3326211)) (node (node (lf 123708011454623) (lf 1008893184392413214) (lf 123708011454623) (lf 123708011454623)) (node (lf 34638576148527) (lf 8707610875103090622472) (lf 34638576148527) (lf 34638576148527)) (node (lf 16443580645) (lf 9002812842170206535722) (lf 16443580645) (lf 16443580645)) (lf 3244363)) (node (node (lf 792726454291169416) (lf 1116998268757737516) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 128107132035271) (lf 882793497827508244) (lf 128107132035271) (lf 128107132035271)) (node (lf 62129722466349) (lf 7010609522600271380530) (lf 62129722466349) (lf 62129722466349)) (lf 109964249595932))) (node (node (node (lf 614411) (lf 927825091356901400) (lf 614411) (lf 614411)) (node (lf 32439284424723) (lf 1004399483054063624) (lf 32439284424723) (lf 32439284424723)) (node (lf 134704738771093) (lf 846774597218435122) (lf 134704738771093) (lf 134704738771093)) (lf 8121131065)) (node (node (lf 12282159239) (lf 927843783054671900) (lf 12282159239) (lf 12282159239)) (node (lf 34638710399019) (lf 1004407182319927344) (lf 34638710399019) (lf 34638710399019)) (node (lf 2056395) (lf 7010609514903689986084) (lf 2056395) (lf 2056395)) (lf 3391773)) (node (node (lf 88255274378863047984037892) (lf 864783491727212584) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1581121) (lf 1062924286098341896) (lf 1581121) (lf 1581121)) (node (lf 16577798375) (lf 8707746001783609655338) (lf 16577798375) (lf 16577798375)) (lf 3359067)) (node (node (lf 1053944578863022218) (lf 1117024657037197356) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15772278987) (lf 6936741465019331723284) (lf 15772278987) (lf 15772278987)) (node (lf 131957436268774) (lf 1044938474622779448) (lf 131957436268774) (lf 131957436268774)) (lf 107214597963820))))))
set_option maxRecDepth 524288 in
private def p23353 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1be2015c02b0e362dda0bfc55d0b7105b62ae85ea805739fc5be817316ae00ac7258b6880a7160c370402b8e2e0e145c7805316de08b417d805316de05cc5ab820316fa06dc0b682ab055a2d045cc802b059605fc38987af0e3e3a8c74d42cb82e60b2c5ab4385861e1c5a029cb7d02e62d5c02982a51cfe0c3c5c3438181121412017c17b005d0be62b286b680a739fc2408b7d02e62d5c02982a516962e1a0f7c4d70245014e0298b8f16fa05ec0b98b5705560ab41528b4117322e1c7418b69070a25dc0d281bf16ba2e4c73e8b3d048626a2029ce7f05f62e3c5be817b02e62d5c0b681a11d4a2da40298b5d0f3e07bc3d7871305560ab45a08b99005605fc165c55b0d2a2e42029c1a103a605cc5ab8b930aaa3a945b48e7f171e2df40b68a8715120e0415d828305960b341c289a905560ab4121824516822e6459e8b970056014c0bf87150f621ce434182f90206038a1c0cb8f16fa05ec1c0819f0b122e5c12289a905b226921c0cb8f16fa2a240288055167a090c4d489a507020d5c5c38941062a0562752ce7f16fa05cc5ab8e4b8626392a744c5890baa3a240cf4b4b87222d2a740c5cf03f539fe5be817316ae0aac1568b41173211fe0bd847e9cfb160c0e9818c9cf30324143c17b050d39b62a18e6b82f60a32734c513090d397e33a84d30b6e1a42725c2a5170d1c5e5c3817316ae0a945be452f810a07f2240c17316ae08341118e7e851f0e6c23b83aa83e305ec29d8543033e0044147402f801e005c0cf853d051d00ae0b98b57004200bc0158b911682120406480e683df1c7c38b81f103de14bc000818e972b131c257471b82e62d5c1498b7c8d2b00e4734468d8d1a126c34a46fb827204dc00f46e180a2067a36dc5c90bd51b5636a80028db301440fe853b033d1af636c8002829f053c05346b582ea392a2f1c6e10df5170e35a84ef0d790eee2be85b883eb0e7c1dd41878b8605c403e840f030d0636028819c830705d40c141878bc607ca0b9c173031a0bec0ba8b7d03ea2ddc36b8b99055e061a36bc1751cf9061e5a080370192061c29b828c8b0f05d473c447f81921792211c5430bfd0eb63d7871682e72df40b98b7702e22da40ba8e5f168200dc06481870a6e15b41468b9906260aa45c3418d831a0eb21f8c1750ada060a1c1c6db0e3506360c68b7716fa07d60ba8295052e2d045cc80370ada061a029c47f090212bc1f883a100a6108c2c383cc831b06345b7817503ea2d0401b80c91c9a061c29b85630ad215b4724828d17262e545cc862107063a0436b8e6d03fa39ac0428b8f046e2cf2740c209043e39fe7408b688daf068413587250dae1c7c7518b69062639fc5c34ea38b8607c21c1c1f5168205d401b81870a6e15b45cc80c9051a06345b78e7f170e0c3c5c7838316f93a862e585cd0a0939b65b48b6f1cda08b41648b8e9cff0aa45be4e7b8a96007c0cb854b003e19e407fc0ff05ad07d60fa8b691cbf05d473f472182ea15b4328818700120a2a0facb7d054e0abc5c38b99031a2dbc0ba856d030e00242f2830f040e2e3c1168b7d07060d1c4d4418d82ea2df472f8b41052a39ec15382af075a2ddc5b48b87173206840e581d90ca205c42b68b5d1726061c2bb80090bca0a2c17d830f05762e3c3cf818d03ea1c643d887209d17072c0ba8e9f030a14cc29a8e8a9d3f0014003819d0a7607f21d6ce87172205d40c183ad03013a762e781fc83eb01f40fa85c31d371ab45ca479f847a1e7c5b44e9982ea001c0c3479f849609243cf4e9782ea061a74ac39f007615bc1db43b9873e00ec2b783b89d270e7c01d856f07753a460ba856303053a3e3d7871e9d1b173c2f54e5f806e2df40ba8a87030e15bc2b68b99052e2ddc06480e701be132c28b8e5e9d170674744c00f03f91e8e24e82d68e9f145c24345e58ca20a321d6c03716820084003839b02ea14d42a685690ada2e545cc840f08ee0eb43a786db0f4607f45b485c3042a1792743c175007615bc0c24e858bb2022c0ff4e8381921944189828c9cf739ec5a08e7f9cfe2df2740c313170d39fe1538295055e2e1c5bb8b99062639f62b68651051a00240c34e7b806e061c29b856d16fa2e641548297170e2ddc18980c905191e7e59e8b97010a17540fe45e38bc61c7c3d7879e9cf30a1c14480090a6e061a73bc7b70e0d02b612980c0815702ac00780ac9ceb194433444439cea110c530843714cd110e227844314b939d622a8449087a29b2739c67d0cfe3852738c03f0aee063a100c0850b9e0802737c86501ae26ba3adc7a70eb539b65ae8b6f04562da2735c17b063a0a342a181fa8d47175c0fe43f78d461a842a5434386860564099801e87e30fdc24c83f09cd30e7c240856b0775217e04f885e8ba7174c2e8850489ab1354091485f90ba028c42f4e678f1639963d9876c9cc71bfc3d9878a9cc310042164e5f82ea061c073856d090539760ba817703c51aee34f86ba8c07175410046018c0614ec3004e5b8e0e1edc3784e5989ae0492093c12d06760c2208fc127093a047a194c319011207fa193c3290a060c9a1a1c0f90262056219ac34312060cd44674343866e0d0c4e74e518256394272bc13502a5395616c834d04f20b12086c0ef01ae0432729c4a9093601bc1f94e5186ae393e07881449c9b151429a8e4b806e061a724c0c90515) (q (ReplayFast.packedGroup 6 0x19d434586651e0a27d425c879e8e8f0d4c3b18efe87130e243a3810e935b17a44d6468584b2275c77183371152044403c834904ce1a141378b6c93af04444ec42599dc622a417381111dc6276419b835313ae3b8c08886cd13b20cdc76688a91362096413789db869236624ecc0971391275e1bd83491bf51c163a487049373143c06a81071ca23a0a4d6c5e70a951d8e28a8eca8e671d8c77147078cea1a4a37fc69906c23b0a243c3a707b911ee235847a822304440a084870a321c1c39986fe928319744d246ff890e04440a085150e0e1bfc24384c50e0e0444771835d06821b1c43c89f90e8b034c28786e08e0f22a477184870222250413482e706ba04ac77787450f6e1c1c0a3809f0d9626ca4a0c35d09a2145428c852708ba099c173812b1de21edc3838147013e02844d647638d8e1d3e04b89f08e67058c4a046ff8a32058c29446f9877e0f6a243c11102561a7c45486f90e661bfc3b1887505e603b44dc87070f6e1bc437e874f096212e44fa846d0cca27b42888486937304ac4dc474f9d8a042c4fa80cf0e2713243a746ff82221ccc37c876309ae04ac1a08f050e2619943cf89f5091a143c09f86ff0f661c244dcc35d02891c4e26b8f0506821c4c75e89c08e271c4c4d4c51113d91e7e32c866513ea143c3cf486b89ae1a3a3b1c6cd0e67044437c88a913b61b244ee87630e660dbc4d4476385da0b6c435876313711cce4ed86c913ba04ac39989b90ec621ac07684bd028a396c77247638cea135c3478693151216c43b147338256393c33780f10e161eac3998f0713511be637c89d71df51b7600187870db9275e36686f893ab15742a5480781da042a402c05f021d1eb604b89bc890f145c35b84870662033c09f477386da393a37cc6f913b51d8e4ea844513ad1be636289de82233bcc08886ce8ddb1e3c3b946cf812e252a0aec7490dd90446454811105ce05722c9c7b70ec5057628a86cf0a32133c293894102ba0444454859304ce1be404b86cb13dd1be64548ecb00f21be4342863b16f61afc5c045938a321b3c4a0815d0a2a133c2938111026a1a7c454814b04ce09bc5d986f90b263b2c22c83110c0235146d18247012e26aa367c11111520b9c76681110a2a09bc45482670df23b2c04b89ef0d9e27c237cc8a900f22dac342c05f00c621b22c9c5150a322bdc28286b70d7215942e685eb0a2a3b2c03c80b116d5120e0bc8e9c82231464454848313be25040ae886b05da146424189df1282057443588a900be14542678805100e04d434f85930d0a1aca083c111091a041a342c68f0d1a128433986710aba14142e6854a8b27196433289d901a611ac28784b916de0442241c8a91d9a21ac34f80d305ee130c28a86c3090627743d68ecb0f1e275437c80650221120e33688070a2a1b0c4ee8ecb13aa164c34286590cba1acc4ec85e908da1314243848300720eda783c36b1dc13b3628a851902ba3b324a3c6cd128d3bfe4d8866f01de062c77f82c70e5e1d12782c0cf01b21d3c4fa4f038d7e368a3a3c6f50e8d1d3e236874e9e0311ac25b80d90cba143c23e4eff84b20d541c44efd8d9a3bee36389fc9df31274256868e9def19cc2cd868a9513142c33289d908d612cc5448e679cce1482544c6590cca2a244ec43af875e120a77ac0d313493bce7798ee29dcf170c773868e8e9f19943a7426984d209644d94ef38d9a3ba2778c7451ddf0d041c44eed89723b12775c6cb13f53ba604b89ec9dcf17a42f38eae9dcb034c0854ee3812e275a770c18b058d3b7e728810a9dbb147407e813502b13b6e096833b1db3034c09f42d1895612a416942cf859e12b41684ed781ee132c0904ed589de13c41954b4b8a3a2d2a769c5191d993b4621080aa96ef13c42748b769d9f1cc439ec7b30e791cbe3db872e9d9b134429447778f6e1ddc2494ecb8a32117c26685269d930a6462447bb8f761d9e3d387669d8f01840874ec581aa042a38ac5190e293b0e13c81269d8311c42824ebf8b0616ea75ec6750d1d3aee2d38eb70a953aae1a38eaa9d73123c0844b578e0e1c243db87b30ed61e045ab847a9d6f179c34e86b29caf147472b44bb8976114c2904e5786e6395a734c46d1cd11c463a487109d6b321c64d82ad18953ace3d587329d631e3437ac7ab0de93abe33986710a953ab61fd80a1077e1052755c69f0d6d3aa624986f10f6e1dda5c7cb8f0e0d3a9e03d81449d4b091c6d84ea388da121a74dc46d09053a0e0968337027d39fe09f8e518e2e1bca370c12b01da1b840a2407b9cb6042a03cc079000a01ea725c5150d6d2e6606c879e972f03543cfc46b0f3d2e4e26b812097230b741624b8f8f6e1e225bec51d06ea2dde07e81528e73135c39c49a5897211ac4d24b6f92ee11f239bc7490e6d2da633a8b5d89a616c43494b57880e139a3dac7b70f692d2e1bb80fd1cad2d0628c8940967b0f743b6c76d0f661d5a544c0d908f92a1e13c830892f3036409f476f8f561dba454c8a9012e25e24d2c47d021625de3b687b30de5250626787148f3f11f43b787ab0e0204fa39cc0f702411c7e347871b8cbe198c2a5470f8f1e1c3a38bc7b30dfd1c5628a85288e2704ac72886e1827e1c1c3db86fc8b731324347455b897a1482240c58d0b1612ba1c2c5d50bfd0a362a18545019a0a32165c5450a76012c0ce422d8f1e) (ReplayFast.packedGroup 6 0xef44618eab0cb2232406b850d03250ef625c846b01da1a64786812f06ce1c24385870f0dde1ef41de83bf0d82232c2f6845d084a0fe43af850d11913db632084889e131d8c46385151d1210bc22e88c911960e9c05083bf1e113da616e89a48f57121c46888cf1eb63da446788cd0a0e211479f867516ba231c229806109761e2c3c68e650e8e1bd406b87aa9ed73d4c2e14f69908a3cfc46688cf118203bc46480d705ba11340858eb11e851ebe3c587af0f193d9e06b8f6585ba042a43cc6c510f13d8e36289f8900b0bdc4024f619e8611347afc6c513e13d7636289b49eb71b144694f598d8a27fa7abc2dd04f2042c1628f558e5e1bc27a9c63f0d193d46226845313c13d3e01a81f49e9b09b41c94f4b80c603027a3c36f1e8d3d0e28385209e7b271c22989ce89bb39dc3c484ba890f1e9c7a18845119a121c36188d2890f145425c815f112a03b42678e89085e121c46086750d1e1a4c32c859101ae13744638061167a232226ec4b90b6e2324454850d1e79121e28a8e89085e12e4337836d09ba230c78686990e161c3c3a387bd0d8218442f988cb08b2231c4648061090d137625c8eab0cb21372056c375068e39f405683929e930da47a3c09f02913d161b181469e871b244674f1385da22a226ec0ed01ae0b7408589a50de2137473b87728b5f16942d7854a882f028478984169e8316dc3494f0d825e3c3279fcf3f10e612f44fa4f3f897212cc43a4f3d80be064a79dc567076d3ce6095877287a311ac07887730e120f443854f3781ea01d2795c5170cca3caa79ac0f702493cce1e184249e6304ac09f4f2f89ae3c9c796c4ad02413cae26b8b809e5302840a34f2789ae3c962d986929e471a046474f21971e148236fc2850a55000e36f80029e3f16b42a54f1d9cca3c0278dc0f302d13c6625681249ccf399c23e4f179cce11ea78ac67105113c4e2718142879b133422f83cc9e231a7c35c4f0f81de0b947764b3d874e143459e847a9e1b0d9c12c4f0b81da02840848b6f8dea2dba771c45b1dc50f762d9868c8327064c23e43db87ba0f6c23b8eb88a4f13342934f0987ae1d1c5b74f07891e043a4efc9df020d3c160398eff8022037a77dc7670e193bce3db83f29de325dc0834eef89261d6c1ed40ad813a02b20acc13502b13b9600b80de8edb0f743b6847896df1c2c3b28b6e9dc70f0c2134edd9dee1a1435b4e9f81de0b740874e89899e1222740c4c50e290f4673286ef07a211ea738c5910d212ece2b583b68f5f39943a386f50f5711f40848659091e1eaa3bdc5150a51144628880d51dda0e9c3d746dd8dba1dea5ccc561076d064e4bb810881ff064c07f4b978a26131424449df8cfe11f24eec03b0ade3a5a462c50b0ab51ede25486928f6700e41db47b18a2e3a6a3d7c97708f51eae5d983da8f530f0c1f747a79dc623123d2c2e313bd1e8601880350805013602684ae8f3b143c5cc47958a1e2e5a1a1c51d06851e4e3378f06830f08540c3410d897204323c7c2b513b91e1e0bb8e808db305e436c478582f23a023c1c1791d111e060da8e708e9305e474f41fb82ee07ea0c7c16f031d07ce0b881f287530e6c1d443ab87360eaa23ec46b08f911e623584788e5b1d2439647038f1e1c0a1e0c7a907811af63d886bc8e9b1ec43a647618f621e82375c7a70dd51bbe3d586ee8e531eac394475f8f661d7a3a1c7b70ec103163db80c48e771edc39d47238f6e1c8a36fc7430dbd1dfe3a187a48efb1d0c3ce47518e861d42372c7870dc914c63d785308dab1ebc36a45318f2614c23bdc7950a61139e3c284e68ef31e0c27347618efe139a3afc78109cd124e3bd84928ea71df424946ef8ef2124a1fec75f07f91b7e3b083fc87831d4c1e040c58dde0312001c6df00053b162bb819182de0642761c31d1d773a142a181f91d3b005c7354e7581e6054a1d7c517075d398626b870680a705dc029452f82f214ba0c6c177031908060bc82008d4715b473a45e582f6179232bc1790d45180e28d8e608a5b05e430143b3873e0eca295c4710cad0ca60bc8328830b05d40c2418182ea06020cfc177033d07e60bc81f88a53146429545278a3214a2244c5190a4d06760bb819c833705dc0cd419982ee0662242c46d0911100e236848487470e8c20143b5873e0ed21dbc39f076d109e28d8426879b146429643a187420f32742c17903f507fe0bc81fe83fb05e40fe44298a3610a2212c51b084910ae28d842a885b146c216428b82f60a2a144c17b051139260bd8e489d0703dc72c41578a3a055a0a8c51d02a1054e28e815282ab14740aa4e7d86ee3b7272dc1771cf939460bc8e84976716443464b818d1e1a3477b86711d75056628e8158878b0f142574b6f82862a26271841481cb004407249df81de12f40878eb10ab51a2e26985b10d150ebe2368667075d277615782b719dd276e39e870893af0f8425749b986ee03f4169479f85c603bc4d247598cb21a3219bc0f7024509a673f810684b303b40a241119dc622a417388a91dc609640888759066e09a413a89da8eb31b2c4e84733819e0482342c69d0d36152a12cc73304b2135c2648ee3099e22a408884d30d9a1a123a3c7ab0eb11a164f289cf13ea21d403282f313710cd6758810684b31ccc771811111521a142d8876304b20b9c3668875139e0cd409687471382))) (q (ReplayFast.packedGroup 6 0x21cc4fb80ad02be253c09580ed0ec6278c260806101a604243788e7704b20dbc4d740ad93ee21cc79f89f501d2253c0758f630a1619d45ae89e30976114c030878b0f221c5c0ae8edb015a2732075c9bf01de142c06286f50f1a148422689ea81d305040b240e3868e024a062c0d31ec9000e1de80450f4e000c0af83bd0a1e010406a84b901021d8c07180c501d225544a480610cba11f43ba85e305e2041a074c7630a2a0e740a180ed0972035432c8eab01d2271c03081090de239dc04b855881d303b4786870b0cfe1bd477640e38ec612e40af80e901c6145407681430cb23aac075867f1dda1bc473b8f0d1e7226da075c4b901fd03a60af86cf0a2a3a2425c80d50a1e04ac07681430cb21a342d9863d1152170c02f83311cfe0422071c94312aa252407782e50a22252a062c4b901aa133c12886750cb22d7434985910b6622a40a1894b1292017c2248b3c8103025c4f74003877a000c0224065827e1c0c3a0405d971e3d0a001cf3f077a1e9c14083db0006017432c806506620d1c3ca812d139d0176001805d13fa035402d865d05e230aa032c00300ba27f406a816506ea3d3445482f700be041c78e86f280bb035479f850f0cea2d744f2805d0cb2198c23e805b0eea1c1476d89cf068e0dc47a689ed076622a41d382ed1849017634685910b6622a403289ed074e11ec3b887750eb6178c75c83d880073cfc0758003068e1b1428789d31db61c5c203405b81d20024071400380060dd407580d51e9a139c454805f066a3d82001c00301da03ac1e8400381d605941ba83fd09ce0cc41a386c501aa143c235881b103a274c09686991db61e5437e87010e2e0a5c39d87430dea1dbc3c580c5061a042423d85210102171c02e805b080a110400144e79e9a22a417b874e87a31b144aa40ff81aa143c235895513a627c4095869916ae3c32075c0d50a1e19d45ae85f101d603b41e884e706ea0b4c17688a904da16cc7a680ff0d1a0d1c2f286d7001201cc0f344e79292139c32c847d1cca1a5a1e8c67501aa143c36c837505a60b5c13b83d10cb211f43ba872d0bc60ae408383311e9a017c45443d186ea19d45ae80d50a1e1a342d98f090bde22a419883d100be271c09682688db319d45ae80d50a1e2524273865908fa1dd42f18705020e3b6c032894511520d1c1b88f4c89cf1a342c885b311520194273894a8be319d406a850f0be205941ba80fd05a60bb4454826d0b663d3434683470cb21b5c0c9805903cd1a5e3c58521088a252a2f9c68d0b663c4a2f8c67516ba03542878eed134a1bcc37a86590e2e1e34346868f0a4212740b2837505ae3c242f78331027e04b479e45ef8b8618fc1c9455992963c344e443db81aa143c2ac89c101de17bc1ed89fc8bdf03bc16e80d50a1e269432c868d0b62279428889ec8ab31e9c2ac85ef07fa0b742bd45ef81de15ee36289c487fb3bb437a83fc8ab30354287857b01de0f442ac865908fa39943c58521089a26f22bdc0d50a1e0f442ac865908fa064c732805900be1e2c454852104da16cc217844d1cba192c32681e50b121724407871a8ab31a342d985b1115226ec02f87a5089a2782273c44516790a061de8f3f00821e9c4fd8f5913f60a044e1850f02ca1eac273852085033d6407780d50a1e0f444f382810d1a16dc454805f0f4a139e22689ee880f1e2c7b043fd8f1a3d821e8c0610976114c3d74041877a01041e0c09713d5023e003807280831e9c047815f077a010436180450d9e0e760a186590e9e09462678ebc828703b409584b901aa143c0c9847d0ed639dc058814280830104022407f874e21ba022c09710dd010628a850f02be035425c804112860f044a2812d008a0cec3ca40458a1e03541e089450fea1fc425c82dd0089010628a87ad01da04ac25c80d50a1e11ac337836d0ee61b84384870b0e1e1c441988e650dea1bbc3de847d08f604241ce865907a2010435b869709ce1b0403f840704a10f6e1728940878303bc75582818cb23da213fc717027d023e04786c913e9023e04786c90d8627f2128c5f30be217bc1e083fc8217021436c408f877a143c79f86070f4e023c33a816506ea03f43d582d70312042c43a80d507b611f43b587750e461c14128410b88ae1482049c3710725023e28781650d9221d44e080d501de3da406a89c11032205430386590d1a164472f89cf008a0b8c45485b713ca11540308b3d13d901161b086990cde03bc06a850f08d6042c37886f30e5e1ed43bb8e65058a0b1c360847b04fe0a04022857b0bde024c04785590db9397e1a38e5f1edf15742e142519db6273c34f8347026a39f41c9832d013a094c0f489b10bea09421edc0d501fa19d41ba82d70a1e181c32c868d0d1e164478484d3139e27947b7812d08aa0184198813f0e021d1c37a83da8f57143c3c587171cca1eac7b8865901b211f27b8c0fd0cea0dd416b850f0d1a1a3c78484d310d23dbc096833112f11eae3c686f50e8e1e2c732871701fa19d41ba82d70a1e035423e86590d1a1a3c2c884d31e123dbc198813f025a3cf44e387ab07b53dbe2c185c3072615740e985ba9e130dd41a38e7d1cb60e4a72fc69f068e04d41b9832d1d1a170a3d5c05f00c222a472f89c6890f17540fe43bd8f4e121c3d5815f112a211446888cd01da12e428a8763118e018478488d30cda) (q (ReplayFast.packedGroup 6 0x10ac21483cb0801395e0ad8e56972b11b45ca4e41898a144c74d4e3f9c7e36f43078e409f7b27c4615829317e93eee0eb81849f7319042944f698a061ae27b2cf691ec93ede13685b303c93ed61368398863f0c7c2824fb39f6235a410d8d449f63080c1078da09e530d9c79448398d9a20e23f3c6c90fcd3ebe33a80f7095d398e0798b92918b23147318eda80bb01740a24fad873e14823f3c7e70a9520ee40e85048fcf20ec3f34f1f89a63d0241dc09710751ea622d87a88d9f144c2014307812a1b3a182c30709ca0c124f9c5a31e3d1e5625c87948ba315f42e8854a814b146c28c851d12a227cc05289b09f5702142434fa98ace07d241cc6c510713e9e36489d09f4b28ec51c86c3146d28ee36286c9147526ce36489b29f47160c0e58563030a00140ce4b2f84462b3a3c0c1f91d0a001c597416f82de1e027d0c53b03f92cbe29a818495630dfc5584b1d965e2b1257ecaf904422c72561cafd157208745614afd8432088c57e4b298d9a268212cc12f04b12c662b181db159b00cc0c24a83959a089c1118b2894f329e455f8a8303822c627cfc53b0bd52b36561822915992cbe1138b2e84eb077432182749f3b18fc13a4adb92421b144924a95921e1b1448941878aae061a4b2c51d12b20dbc1b28964952324bc50cc6c51265285e50b86c514312a362c4819a94ef06845488a8d037e06f454a8aff14ed2a2e028819892b30d6c4ac4a15814228524acc51d06a60d744ac4a7994f207240de8ac894f32a2c0df8a78956700c403a4a7f9f062acc56d8af9034a06f453f4ab39f06068455c8abf0356070c5598aff14f12b6e0d081a3036e06e456d8aff150529fe0d08f8315b22bfc53f4b3180960672582c04b03312bfe0258add8b06067254bc6c5117124de1b7836b126d2a3e4c186c5130908e654b8add04722a3a56ecadd15fd2a5e54b8b31046e2c12558cab10a323e6e28e8168803f007c0cb82d49f331b3445c4a0d8a3a28341b3895a951f093c1258a8f015e2b6256ec23b046a2a4c0578adc9f2f16240ce4f95807e06427c7c043049a3e3a7c9c36106ce24da7c8c97d06ce24d27c7c579031d3e3628d86310c013e2e28d8f898baa1624302452d810a14b27c3c7891e8712cc7a1477d8efa1c727c2c589031902be28d851d010a01440574f8396062c6457c81bb157d3e0626b86929eff0a9c1558d0a96073dfc58181bf15713dfe0db81c515913df602b8051084d3dee2e7852e982f0f9c74a4b8f971e305c1588ce0971f0a6c14c8bea815b0b740564a6d8ca20a2a219c43314c210e45364a6785560a546674a5d94ba0aac14a8ce894bb33e414f8dd88897112c52e4435886a10ec52f4a5d887e114452e44338866111453345218992145c3328e9a8107031c041801e8917122c2478521171e05127bcccd3044e36ba1dbc0350ac20fa41db4f778b9e15a42f54f758a2e07d27b9c5670ad6170a7b8c22319bd266e4cd8d05043236b24cdc223043a33624cac8bb133e266c4ca844d01b2399a7b7cf6f041a088c6ac4f6f997a08446714f69842208346814f659ae2088c6624f638a2e19a2767cf63042a3b3a7b1cd07041a35d27b0c211044633227acc007002e038279ec1a9035e334a4ecc9d911853ce679c8229042235ea79cce21042a35b22f0c61d0a9e1782733c4b31ccd1eb63d688c09e3b1a0c6b0405d89660172789c33b0f393c2e3fe827910013c2631a85ea9e030a4c6b04ef5868a1f52777c1610e293bb604a809911f93b7e04c88ee9d9f089c6604eb9812a241a753c2211af539fe6dc83031b2d397e6c48d9b0606351268ecccd1a3a082466f4e5d9a3a088466f43299ca2175419485049c9f095c6a44df599120a4c6264dd783ae0602612c5d51d092d5e5ab820d042a33a25abcd5d044e32f23d2c4bd0f4928065008b571b26080c6744b578412083c6674b3d802e039a500cd5d1a86086c65e49f193e2280467682af17d1280615682ab183d27c66ee8c17056e33824f6c9ed1bea19fc6eb49ed8d0619f46ee49e5841a081c66749db9a86086465e49c58ad2060a4d2c5170bd2199c359496389b614824abc64d0842191a4a0c03709091bbe01b803b0805137e38687670e1602841df86ef09be105240ec13502c9206e7518e9b019200e406f44ef89de13c419648198902067a200c401003d205634286b88feb0dcc09a832a8fe3150c334415393b60c2207cc13101f2054a3dec37302a903ae78080d9067609e407547af8432089c60847ab8dca1e6a3d2c0d30a163b7c76d47918842119a3c6c69f065504de09b828a8ee71954145407b81aa12e4095807a8e870efc77744938eb6124a39bc50f01de3bd2395c5430bd51c8e387873480f703c403d8e4e8ddb0efc1ed40eb81d60ae236cc2190d2f08346aa45f186be07ac6ad45ef8d8a283a2e3c5c7043208341118d468b8f171c66982111975171e103821d1981085e101821b042e35d2105c20b041e36ba2accdb304223552072c00501c9144601b84e78ada3a5a23dc47b06de0d944b1447b92ae0d9c500440781da3a9a202c69b0d710ff639b875287b7018478543bd8b0215fc257439d8a0e11f219ac685061b157c7b74281874e11ea0aec32b0cae0c9a0a1c00703f903fe22e852881d71bb439540ad81de010613c83610cde1bfc76782c480071e9c1de80410006) (ReplayFast.packedGroup 6 0x2544714e358d0638d2826c1bd036232d27f4c57d0b921f9a7a5cd3b034a340a3c7cf4b0f1e3fa2825c2b319c1412614e8ddc9b9f373c14b82ad19c5373e67782a11b9d411e0ec8e909c6b19fc71a5045819239241b88e6a891711241d3848a92f3143c4bc504389ae3d02820c14b015540fe012855107a611dc1d58f459e8a16623dec3131cd51d4e0af87bc8e870efc26187430ea61a0c2f18ec6a07b19d4169503b8e723a0c01880e6a0730dc41a3903782ca0e52041c08302ad40d60af8b40a06700442f24cad80ae06722bfc6b70d1a1a3c2bf86848f431e845d94b958a261e845ca4ca78aba1a3252cc5830319294e52986c314b105fe31f817e994b329430b862319593296653860b19493d86007800700e9379e63981a318b50ad615a8de71ec20acc14c8c1e856b40cc15a8d0b0546338a15ac29b056a33b2819cbe917da0a745fa4f619bce30641508c309bcf0adc158829f1bcd3b3e007800700e1340676782291ec107ce6d48d01034634e2000c18f000207ca763c4c11d8d40c65ec8e7918f93bc60b08ed285033bc41404f3782423cdc08f502f89a6133c234502d87fe10b253ac011002e02a2529ca530d961b3453a4a598d8e1b1452b4a5394a62962815d02913461b244d050298d8a1b0c4cf501d83ce0784025819e98e331c480e408389ae049409080470062020a813c56303092cde239846d01cd2c5e58b867f166d3de6328828898ef02ec5a444c79ef231da01ec4c7007940967ae89b08baf175c0ff4ddda04a33b46f382a51bb940968128d0b05263812812c291053233f2811c0350ad619940fa4a898ce619c42a5871b15114086007819c80ef012c0e68076a03f334467b81af196540766228c49038a314280dcbeb054633f27bcc21904463de263bcc77044208a47bc4c7799b608746834c7198e206ec0db8c8c98e331dc0df8c70858f19bc16347678bae3a12370c0d30dc1139606380de89c7114c3b3441b889a3c847a441498292051c247849109c6139420d87bb0d811af618881f881230e6c38c874d0d7a02441d44e6d8012001c1898e6d03fd4066011854f081e405e1e983a89e97308461582b317d53ca628b86651d553c4e0968f12935726ac04b88be92cb17640fe495981aa101a3d1c1d1072d0156167853d0cee01523b6c0d50dc11b7e2d88e60882f164c73b841684cf099c7a5439d89660e72164c6770dbd0a0625a828083e325644b2402f85920c7401781f103fd137e21e84de891712d43b641938972064a220c7a30d2510561b3812f01421104794848b0829405626486651d791ede24c87b6a0273c344e94a2f8142027c51750118b120e127c3c4411f0e11042d4500f81ae399a597c6730d252cae5978b2aa01b158c35a500b861e0b5a141c28305a5296e23984710515294e3648a5a948f291c5298a4a948f1144523410f80be0b8c0874a898b4e1a322d4c5931cee02840a48147091e2a222cec5a90b3a152a804c26304ce22a27a2c74d0f31105e0508417091e10624b1c12f1e891d9e03080c0882b1c3473b87670f12258c20a4ec19ef60cb21fbc54b07ee3b027a2c09f1e89401e35c86b70bd219a24c4c2f705ca2622529c45114a5291e21f8a4687930f242574f1989363c62802c0d508f9400e005801d01bd40067518485098e3a52529c43914a53ffe00485371cd5262e362898a9ffb032401b80e68eff089c63c471d8efe1c725d9c40317663a8a7fdc03703013fe6078835702913fde0bd8179064d3fd601b8fc69fe70efc21883d69dc303c41b48ee09fe308541108d4487630144053403d87621e84377803c878b19e41e24efb81420fec77d4fef8f42048a2b3c567076521fe04f80a110fd3fb622e8b96899b0a5c1844459899a116277dc1491df610da7f5c5d90745389e2078e26886f10dc20a4ead88923ab2734c4c51cd1116622c84889fd338141588cfc971f2e3c6778dcf053e30827f3c19f07921624216405383be014c0f34fe5808e029a7f1c2d7059e19dc7354fe1806e1de27efc0c91cd53f7629c85450bd52e562628e6917661b3a02ac19d00aa0b4a1e3c3c717291cae29b872a9fb739442824fd98b9e07fa7ebcd99053636227eac49b093a0b525ccc3e517313f4e24d849d05a501a61e3806907e53f4602380709f9f323c5f08105169d3f366d08e130c2a385a7e5ca5d184e2fc41498c1c9f93125c28247798ad23a5a3b7c76f0ef13f1e2b68184900b0d9c1b78a0e8e171c2c37a880486c70d8c12c4fc589361e8a6bdc04b00e90f0e214842d078611a23f8c5350fe10c2e19c81eb06150c060028007014d0bfe66d820b1aa10bf617e8d7b1bda0c0471042fd85fe35d417e8d5c85ff0c0c17f8de29f8707fc29a8e969c8f05fc2ae8f9e9a3b3474723821b0406361a723cdcd041e35526c2cdc91c8e08246c24d7f9f8608841038d7e9f8736ec10a8d4a9f8314d429d85bc9e5b126c7964fbf938a060c2b686b29d4f081c7534a0d9b5236cc23b8c0a8ebf11ac286875e8503143414049d99dda2762062c0ef01892016261880492cb25945064433889610ca21ac43f0869399e2838e669eff0abc7bf420b8406082a7a4c0f11e913cc62858f30821b0b740864dd78066375a78bc08503f13bbe25985071e2d395e0798e568d9f13143674e8989a23bba200c5151d110ebe26383ae8797)))) (q (q (ReplayFast.packedGroup 6 0x271c26083bf09b127464e880ad11a127a64f7845d13d12d360788efa96873a843594a63819e035c38989f4912317247844021842a00820c7c5770366010c11f818e8ea3132c74d428f9e5a3e02010cc65044e310c2ee828f004231bc0c08037055e2f4a147c1a10ea231a42ab8227188617748328021208e375c0e58c6f18d62d143408f44805b00b41474751844e277462146e7807e15dc0da81908dab00cc0c040c383a63afa010c3f10a22139c0d08021007600cc8318aa5208e072c3738c6d17c232848008ca91f9e317c0b8807d073615dc01f80670dc60eb436a8f9501860aec3908c828dcf08545e98c6918d6319462b83d32032041401f87510dce019a0b6c63f02d915362bb818e851b1534146820d111a089c63686ad112231ba2a6c54d1282298c6eb8aa5969e08545a24a638a9a25042b4856f0306076453189410ad215bc2a68b4504221ab45a44a63968e2d34341888e8adf00cc7dd428d8a9a25044468b4318862a94553821518a615bc628863f0aba07742f58f9d0d623a841a3838b051a3bb46268303188d15be2c88215189e314a2a6c9410a9a22345318215041a314c2b78c51189f1ab46318c548adf016462486ad18aa19fc2b7906b1df2322c05e8c4e99172d0431f902f08d204941f2852100b515be62480590ade2f3a63dc3150519298e2a68c43044e31b444686ad14c5318e33e888e94c731bc2a68c4311230ab4632488f8d1a41aa446c88d1886088c633488d84220834625454d8a9a32ac7f0888d0422153402c8bdb20de15be08f90728a9b22342b78a631d2625042a6888f0d5a411c346488f842a19ec749802300b23284447904707e23f3c65490010342072c2a98c5f0aee00fc3d5c5990f56019a447c21517c23a4c6509069195d22365318e93128222342a6c5110d6a15342b48c7a911b31944478a631d2631a42b7867b00b225045e9811f020a2244356888d18dd22467498c6918da318c2ab904707e206840e58f44911f32ac7f0906f18ce01645e9811f193d15be5318059128215bc447889118ce322c637851117a6047c8378c9f827a04148304c8b911e31944a0856f111e391c635868120d522467498c691c8e31ac2b480590d6a1ab45e9811f18ca31bc23b81050d022242447c9410ade391c2b48a631d260164108906d20ea328c64f86b517be047c64581050d02223a836c9411c8e1ab4835906d192941d62b78a631fc241d45f18bd90cfe41aa723c63f03b2391a447c099111d41d602c9069023e3244839c1051e47026404a8850911b11dc04c888c98c7016408f8c6d17a631bc6328c69020a103c23b888c8adf25045318c63208e41cc2a6856f1e4631ee8238023006e31ec0c081a103963d1410a8ca91942400462f85770b321e643a6809907513d166368c6b18d2315c80c83d30aee3d12791c0591e4541ce82380590d6a3a5c01d8f239e4608545e98c6f055e3192791c11f1e4632bc7e78ca117c211dc4484c638a221a8c6318215191e2f8414a8c8298c72f4c632829518c5298e4a08a630cca41ac839904720ea0854635868318c941d66548683191d41ce356904720e241b6341906ea0d7025404c892494c741ac531500199520f4c6504a638132145c80086b50ade0ebc74d852114c6132c030888ea0d741ac63dcc7b20d941c66358211192941be6328211190d41b635a85630ad23c8a63dc21518de1ad42b18c7aa0d7145c8004f23995e3c8c6544cab995631b41088c96995708a410a8c6698c3318464886831955318633f867d191925064a08c7518c200cc10380bb168931ee632868118d531d610c8207188531863bc90629283418c630821118e61ac41068c45042231cc35685690d6a2f543bc8c7b128200ec63a906988ee025404c891ea0cf0c5c32a8e6aa0c7418c832c221042a3182831cc6d040e31e2830c09910a13bce2698ef29e83134c33a8f40928300ec4a0505f877e10f420c505d8a2e1c4c33285210d6600e479d505b8a1e40125ccc15f0e2912267208e690072144c2628b990911416628b8504a02f134428a84890cca148438980dd17332e643464a3d813e0dbc0a348f5947a23d2790c963089a3c8251ec0971479138e27182530731296e1b285f70d321b024a3c4d307e92516210860092730d941b789388e0305ec0bb82ce8b8b154c80b40018af217141208000831f063c3be8594899b296c28243d19ca2173c1c081fe860f0c1c44a40c5928e0dfc069850b097a040c1e886c50696255482c8945025a3b6c19d86fd0e021cec37a80c5128640544a7805b00061a643ce84cd17b141661bf810306e23ca44a1805b00060b745ec43d187a2416482d90151e52250c0568944a0b70dfc069850b0206147c02d800317b20b741768943115209b44a98457118a40e44a2505986fe040c82c8003072d41661c986c512aa19942648ebd128602b41a38944a0af0a4c6fc505588e239aa829c1dd023d2ace07b82d7024a048407ac04b1565013607a804c883b10746225051842a32ea20ec20d18c10e8e2e9841d074539c628a84888eef19d47934109877e130423580d50a1e064c08486590de21bdc3bb875b0cd639c437c44e18d8e1e9a26cc0ef018a034c1a086f10de61ddc38b84e109b204fa769c5151da5082e82882170416351a828ccd31a0e0824660504f8992145c2bf49b19362) (q (ReplayFast.packedGroup 6 0x9b479383dd0b6619cc288901c80f701ec3d38efd018a3cfc086887513ea1b2c4fd88cf022203541ee865920b6016c3ba82e906823c4c5ec872d0e6e273c0b382b9138209dc33a89b8821b01ec36687a681d305ac5ec40c58d9a3bf4290839f102e32bc775407b86fe031403d800308da145c074869f068e3ca435c89ff10f2179c1169025021a062c1b489fd05ba130a116c51d06e604d4282832d011607f20c5c37f00f6000c0748f29018a21e416e8f5d097a04341b48258821b0ccc4aa40e986fe01ec00180c501d2049c0868878824f145c23685210cca1c4c34685b9073e158401c9003094a19cc33884e50a961a145a140e9818a0aec621407b818a0aec03d8347188601ec1a38331018a03a43e087bf10f20d8c4228869195e04b437f870310e503a603d8347018a043416e8347066203a41c58c8906d60d844d340e985761b244e88397069603a2086c6c5169e02b44e940e981d2033c38989ca81d303a44018801195e016c5ec40e98cde03bc13c80ad0d320b1445f87cb0f921cc47598caf0e7a1ee402d83050d8208c4604407b818a0aec1ca812701d204341b186c905ba313c1a58f2906e627dc4a9807b11a104360748127072a03144fd89ab10ea298c16e80ef0cde0d2c2fa810d058a09e44e78f2906e627d44a88959119d043643a834b0e6a3acc11687b90d821a644e78f2906e63cfc403895081d3049c1ca8399018a09b47b588a90e1619940748875135627d407782e300be04343c940e98cb222a415d80e910ca19bc0c582db0e46216c1b98f7910d22e3c13c80e5033234b2074c8a901d226bc73785070f3d03a6454805f1152062c17182bb01d104367aa810c824f0e541cc80c5057627fc43c826d11520b8c0938f5d00be062c0744127857627f4203895106e6310a074cb47160a3162062c0c50ffe1ff42bd81270d9223d465789bf06fe000c43384bd01d2250c63184e3068e230402d89b709ba3c4a271c399072a3ed47b5837311521c2c7bc82ed04d331f47648c86818b049c0748269018a2252134c37f06ea03f413480031a4e03e41cb81571fc6396c02883fd033a09b44ff903d0bca1a321fec53d0cf239ac16942698a2e40542718879169e313480a850b07fa3d7a093c0e913822544093851704d2138c4e783651355138e1ba869f1cfa0d1c09a8ec10d7113660188f0484d321d4093901513fa0bc44ff88cf06ea322426c839301c6366c19889cf025a02ec467887501a626a413444d9919e21d4069837518460e441368dfb11520cec02f89cf16f639f40188fd0824f233c43a80d306ea0dfc001805b1a4e273c4d5836517b903a609389c1119e0dfc0749015000621d44fa8d27139e0d9c19d874481d321d40a089fd01d20d1c4e782f106ce130a074c9fd13fe101c0748398880f09b426c88a8824f049c3d64259880e2d3a093c12704b21b1427188790be60cc41a38f5b13a6142c1b386e08be7049c362825909c627e428b88791eba0dbc2f989d301c61a7c1b8826d0d723d7c454864105da113470345f390f23c3438487171eb6142c76d44e386fe40545b4800310e6278c69389cd025e3c34384870d0e2e1bac2f989af013e138a2f9c331119a142c76c425993fe405436489f6824f0dfc23a80031a4e049c4ff8fa706c6096419885070d920d9c3b643638d9221da12cc3950696349c7d3812f01da096402e87091cca0d8c32c8ebd09a61b244f3844513dd0d8e28384b3200a064e36488d0824f0dfc23a80031a4e141c259812710f2064c1cc8f5d0be61964626850709660d8c3848e65200a2d3a2f9c5c30c7e3d7c6308f2113a5064e1bf84750006141c1988f5b00b6327c095813f17b21e5437e867f1cee404a093c37f08ea000c69381930662016c0938c9f0be60e7426ec65909b917ce3b587751cee1c147988f0d118513762f98bd8824f11d402d84b310d2211434c812f06ce25e406c8f130dfa2f6414b873b024d064e5b4837f08ea000c693850707323ed47b588a90cb2064c432886910da13744b141938a0e03b402f80d70325349e1a38371072932be28b84c90cca2e02062c0c510b503ae32e82df01d5328e06b82dd206132861d388c8993f11d44e54c8b861e0d222e2c0270b891db63b688d0990734cc0dd8d2698df41345ad4c6b9a522ed411f8d4698cb0f3476585130005256609584b912b1318e06780d70e2626fa087c4bd01de043a62fc5210cca145c7b98edc8e473b843918f48969f3d6c4674b2188b63cca2bdc57b1381270e37f812d06761c0e3a0870312f121e643c8874918b1b0c4f7448b8a1a122a385c9c507e2170a26cc875135603b43858f4687fb113446243338d8a2542183c15f060d04263d386cb0666042443388c11386034c34f8763137626f4030905d050226fa084c7a70d960424040c08111a104263d386cb02122114464869f0ec641745a788c68213133c200869f0ec610bc82e809710de27a44f589e101de018408443338f4e0d24627851508023b2c22e87ad066601160228844866719bc1ac84d901de230c46388cb0666395426083bf16420ff2627c87713a327444e14c4d8d8a274a621c8751382233c05689ce898721d446784c3080d27fe62189fd0d9227fa621c6c30d8a27ea203c0d3060e04ac2034b4f9396233403082809397035c06988cc89b303bc33780411396) (ReplayFast.packedGroup 6 0x5467d68368827f031409883eb027e0dd4093827f07b62f6c19e84e282633ed407984d7024a398c1cc80311ed619940738011026201d40a88a7508b60d021f5c13f06ea033c73180cf0e26034c1edc3c110f504fe1b9813e818b0dcc062830791ae04fe04a89a6818b04fc1b983750f9a1f3c46a8caf04f223840628ca3108d031645f837511aa0e2c07984d7024a398c0628031030222ac16d817d05e70984668413f86e60dd409f8e6305e6049c18383c19386220209fc13f04ff049c02d413f81e6135c092803106960dd4067812d0a160e2c198869904fe1e2c09f84bb0dfa1cec1848279140601bc2d8818118e225ea13fc12d0a1609fa1b4c4c918bd0d8e36480ad14210c1e1ae8127060d0d76077851f05ba1e94163430780b60b740698bd885e721ec25e8821103e32bc46a8a0700b6034c7898bd90cb20bb41ee897a858f17bc509415d8d8a0572140c6c51415064e36288e682bb3a244714149910602b4471412b96aa06b465a411194ba309a084c15d03fa150c1454081834a367a03fc6751e49019607782791721017e33b828505a501766fa8c80808b017402f80450d8e1e9c744806518ca231c022805d00be1b1c3d38e8900ca319404b89e0808b017c363805d0a2a01fc0818193008a181c0324045808a0174084804500ba11744f48097010101fe022805f00ba1454088807f0d8e064a088c05f00ba3bc4270410993d2025c46540658102025c032407f80be017443886c308ba21da022c3bf00be12fc03f8045087a01841eb87550b2626ac05185f70831020602f86c311a10116040804480ff017c02e807f0a26042436387a71de204ac02e807f1d02017c36387a7060e0e9436780cf172e10bc25f86ec821301741d2807f0d9e033c5cb8e81010210bc1df805f097e017436387a702be21bc1ed894a80ff020403f8ca11199020602e805f0102058427040819da6017203fc08100fe21ca040c3c100c2017c040842f02121b1c00141098ef60172040c05f00f7035428784bf00f61be4341867d020e25dc802407b8eae1d7473285e313bd0196462805f80ca0d8c02e84cf01023b345cc80450212017c332848880bf1e9c02e807b029222a408882f31192231c466805f193e0a020a4c05d099e16cc34986750f5904ae04b8844821301742678b990f4e0b8415d808116823b34200812b0cca016c084814b13962e6c0598c090c7630a405889cb01de1e9c1708359020e1bc439782c7049a26aa095c05d00f61a341ee8643115201e4804805f16d5020604087a70d9627bc04087a70d96025c4684081a06a0172032c36300ca02041b489528103019402e84cf00f625244a587f70fe6100428a8b81195e117432c894f129a14341d384b507f60efc23c876b0ee2164c3ad843701623fca032c05d099e0194040818b00f6203c40689e10a2a2e0465786630e361a1432c89eb0bce12d435c8331119204ac3ce408180ca0da44f7406580ca040c02e8b41024e0d72032c05d029201ec03286cb01010d760b1837f000501ee2678ecb08be16c45ae85130d1a12a403d41498292025c46341498292025c1ae43698d9601921aec05d119621141ae81610f4e1b2c468845d08010d765a0805c82933ab43b487110292019603287a6829302841ae81490bee26aa1b1c74f11a50cce050843d077e03b45b78ec6858b1bbc273419380ba2e5c001852881e33fe407884de80f70fbc4a3856b1e9d019602e837f16823a24093800280bb0b140c98363066601ec1b4886b0cea142c02e86cd0d921e9c4fb88f51e521c4c7d380cf067604b403286fe80bb11d4162819306c60ccc03d836910d619d436686c90f4e23d44e18fa71cae01721b1c19306660d8c20383eb073e1484409440786c6064c1b4833307ba0444454868d0b6201ec4358675002605ec005881110121ff403a8f2900c60b6c7858b7087d732bc1e0436386c60b140c9836906660f74088868d0b6201ec435867509ae3d0c3c4873b07d6202c40489bb1dce1bfc1a389c687d70b140c98f430f121cec06c8eef06d20ccc1ee811100f621ac33a84d7074e203c4de880d0dfe3b9c1a389c886d30ccc332865903260b1403d86cd0d921e9c1b489f709660364789839d1cce3e9c3b5844d1cae39dc4a5812b147a26ca1b4c193066619941e082c50326196406c8e6706c710bc19982c500f60d047a84193832601ec19984d7058a1f2c3e486cd195e1e9c466836307ba3b9c435868d1d7a22a41a386710b4e16c446082891186231c1d9827905b623241d38dd286c70b140c987cb06661f2465788cd0a0e12cc36687a700f6135c0c586630e361a142f3836306d20d1c72b86b9112a232445f84e909d6106c7d788c086d30d8c0c9833300f6135c0c587cb0f921c6c2f386630d0a230c1b485fb07fe176c78b902c86d30b140c987cb06661f2465788cd0a0e12cc36687a700f6135c4658415112a03cc0ad8b93024a00c407380c714ea05421b1c193066601ec3e587c90cb232bc46684a91f022d747938591118e22a4031848b1191064e0c982c48683135c5ae85b109521a341f7902307e90cce1628f5f012e2d3a02ec8f511a227dc4a9836d01e204ac4f7844d00b90c161f5846885c70b540ea8afe858b3ba446742598ca23922116cc5d037e31020c5c6730b361a4a086c4ad1ca601bc34a84d4818b))) (q (ReplayFast.packedGroup 6 0xafc6c646f3810a02a2376c5331f3d14ae32f852a8dcb01140a7c02118da0834629404f809e053a371cd81041a344a370cc35180a0c0c60f46a1800a3bfa06cc19505ad034e06c80d311151a560038ee48d03035c48645fb85e2035c32e8c2a8abf157c75e45f9855633922f9c00900e917be46a827911ad157e2af86928bc700dc81345b1847e091c6a045518b8e011224fc20b008912265b681b51b5911ce239905488e3135c75e446f8942128c16943f586da24d21f9c2bf11e906460bc847108de173c4ea40e18d062c5a033c1e1010222a201ac46d093e12547d48567006a0fd2012c5b1156a009458c85b1156a11c423684a1092a019c577856d0d2619a2033c0251552038454d82af15c500960128adf017629ea012c5b1156a019c1f885ef14f616c455a80670a222a6c01281a10396076456a8ae315d600fc2bb83f315d20f4c24486e3075a064415d82bf0e422b821f9c5b113ba2ad2033c5ef0b622ad42368aef0be60fcc0d081cb03b22b545718aeb0aa21a047498aeb0aee29ec01f8ae9004e0f4c2cc87970f360eb4372819105ba019a1f9c5b1156a00dc5778a7b093e128424a8e87030a2ba4571856315d61a441f986810392178a2f9cae30bde29ec54d80250b622ad423684a3092a041409185f30342072c0ec8ad515d600fc2bb85510d0240fc57483b9079e1eaa2f9c5ef14f604142d88ab508da3a1c574847710c606c40e48ad51f462baa2f7c5b1156a075c7fd8a9b15c616c455a81d708da128424a856f16323a1c299856d15d62ba4577869108ee1a044ce81b316622b52275c4eb092a3db22d8c5b115c5178e1e989928bb7074457f45b1854a0ab45728aef0d5a01141138aec81c311b42398031023203822d3ca9f020a2a122cdca9d020a29f22bdc4951f9115ae2bc8f8f0e3a17e22b0c561045208546a345619aa208446d745299fe2081c6b4450f9fe23682286c2190442081c66444f1855a415a274c5330a6a17fa272c45308ae298200ac0150036029a1edc14b071e41041ed816908ba09ca227c44f08ae297a1edc14b071e0f6a214c78f08523dfc5f682ad18610cd619a8dcf1bb90f6e1ed8168866b412419a44298f1e3dfc15282a917e90c7e190831e808f09c427284d104de10a45908047010a3c5c03c8e57014d13967d5848709a23b8c7b0431583a20c52271cd09044e38da270c4e119a2081c65f44e1843208346a2441d98ea107226fc7cf012e209a1d5c3d30755137631d879080cb021403244c5898a2e52062ce6d018901de019807681ff145407f44d581163faa268c08b12c9132612e82550f4d130e0c6853b0a5d12fe3808e7a897b00dc06f44bb8f76417a258c1d51661124e33985831f010b2635082c8891f131c0224489820a019a18ac04b1f2d033618a80cd0bc911e663d85d2886f33dc33e8cfc8837363410c8ce4836f088467c4081836e020480f81ab036633620dbc41b190606dc0df8d2a883732cc65881c5196d02060d181a901010b0e1618ce0883305f4022441597ce2fc4203c22100890fee00381fe82673c5c0994155a052268a099c155026607e2163c29f058d0fae07e8fe287d3025402243db8a2a14a473884d102c50f661ec87e3012a203a1ecc09701321f2a1e0c4d307e50da62d9875886c704d43a9435d8132011215cc2b90d8e20e441f434b8d9e14447204281850227c414b82a120350d06680804484ff09fc66a820719850cf6252868e866b3774183904b1b9d0c1e6ee82a91b9d0b1e1558c7c857320d404b87da850327c47de8295053e33f213fc219041a35220c9c4f11ed104c634f813082bb00846474151839e3fea0a4c22719a104fe19a86b882633b5435c412d9b3e19fc6e4410f843233f2075c6831b4900b62a883d3005903161898fc280f70e4c1cc806582963f92020c37306ea010403d815f02b6019406286c911e9031606286c9110903161b186c911c901ee03d804101d603143628a3681d703ac03d8041021e28ec51c410f8a4219942dc868d024e0edc78c40eb80820dcc1ba80c511ea284451989c311c9031636489b100f7010403d80ad9452025c472407b96821b0c515809711cd01061b98041060d016646d88dd074e2382020c0411d1201040af8e81079a0dd45a08b990a2a03fc2588529085e0164423809710f9016602c88e711aa236c46e88e10cda237c0778061074e11ac1df84931fe5016602c8a07146a19b450f8a2d01de0b940308aad0e85016609680591446280c50e8a1b1e1e1a641fd875f0de501660308097145601ec512404186e60dd4020815b00b2019609f8a0e80b301040ad837306ea0c1c02c810f03260d741404059871a056c1ba805910f61f0c4238151078101661ba805911aa025c5024059897a0e3407780ad0f9a19bc0a888e100ca3d9a020c373018a0b1c09880f3018a0dcc1ba81491472238c50480eb1462132c28b82df0dfe09e419d80410e7e123424787290e8e057432c867d1d463a6c73c83a5024a27b402c83e907b228820aec2df0e660ae20a4c14902ba239a0a4c6c5012a26d2098c0c506ea0d2c09f8131021d04fe0a48a0882630a04362813101a6239a098c0ef097a19bc7ab410f8d8a221a062c9b1018a04fc1b988d6818b043c0628130821f04fc4238375018a04fc7da88d50cde019408788aa80cb0d2c378872f00c9) (q (ReplayFast.packedGroup 6 0x306c47b8e4d0d6a3fec29b855686db1f4c3e8838d052e0a4c14a8d0f186a393435a8ffb0a6e158c2ab8e3b0d0623da132c8c106ce22640af88f304c2099445688f507ba1b1447b436b86d61bfc0a883671132057c47986c50d9223dc47a868d07ba3a420a8c1511b350dae1b082791b1908e6076834711d208e416f82dd05b6241c42588af1d12056c481889b06d60f74364890486d70db41a388c307220e34356866512023e1c47f86c9120a235c2d98255013e255c5db4239868e230c1c8838d0472366c6e8836b0d5a1cca1b5c38d0faa1f5c70682a30542308c6788e4d1ff61ad429b85630aae382433e890684730d1c07688e906d6235a076c391071a0d1c07686ad047211ac20388d706de226c0af80fd120640f4362890688d70d1c11c88c301da1ab41c8838d08d61444273800711ae07e4237889b06de3a9c360cc0d052a3632237c15b01fa212c81e82f1120d11ae1a3823911860e3423780ed0d5a1a9c3578391083211ac36082930d7e2bd46ca832914011b061c8834719b62ae435f8cdd06524142235c25511ad106623586c084730e3407686ad0d4e1abc1c8834704720fc402284190bf611ac1f886c199aa0884686446b88d60a4c6c6446b84360a4c6f6441987e20d9c20c870905e510661f88665207a03dc07e805b1142224c420841901ae0bb45f542f3917a229c0be815b10b20bb417942ef85de0bc4449815b10850ebe78186bf19f6086c70b4239859e1b041d78709080e0114362868304723a9c6db8d491b6a083c0e78cd4847308e4235851911c511ae7288e8503f21fc4044846a87030e040fc470986ca17e40af87038d8a238a203cd9b080e382a360c2cf06fe199481e8675093a03dc07e86930006016c0e785f90bde17ee6cd8e0b043633c22fcc36506ce225a2f7c5ef0bf2306a2f7c293052a2fba1d7c8d311ce07ac1b282391ab6358c14982951986044e2888c0081db0e441c683470bde03b408988d3120e239c14ec36504aa366a089c38d0bde03b41a38907022608de1b288e682270e341c8811302a336e414b8d8c82270e342f780ed11a60d1c0898def05260a546878c351fc2393471e82091d0a35f2089c38d0bde03b44698347120e0b3c14b82ad055e306c672811313ba1ad47f08e4d1ff624b46f48563075e37b40e68deb1236082474283d316c503b6022834702a203b4178884b1d121b1448140ed82a20d1c36286c312062414744815f0ec6212c44d88fb01da3b1c3788e771e8e235a0a8c38d059e0e441a385fb046e309414e86c11c3639cc15182a11852054467d46c18d7e383415182a10cfa308c67881511c110a766e886bf1bb508de1a3838d1e2e0e4417886c10cfe365c5dd8def0d8a08dc14e46c185e20e341a38293052e0a5436286830d82343c1b2829d86ce0a7442346c1859e1e040e78e851c9a30ea2fdc5fb0d82081c33f8e7e8dc3073c74846c18d8219fc6af46c185260a5c14a8ccd0dc21ad47f086830ac636122fdce5f040e35ac6ab870305460a845fe8151197d17be77c903c8bdb0e9c2228eee89b73af478a868e896f11c438b449183f2005c3de85431d09123614482870a86005c0ff447d89e237641508e1888eb179400b81f8847339440fc8f171d0a309404487f1047211ae236850488270fe41558bf9041e30421fccfb11a890e7606685048617300c5fc821b17c90c2613b847506fe0cc400181450d321b1442a815f05a32104097836706121d043878963108d05161c8834701ae0bc42fd8c090d5a1b5c613821b17d5044e1c8838d08ea0d1c02d811b02b6044c23f8ebd008a12341b382d0822711d402d8113071a40f40ad814505a30a740a3c6c5114d0516022869908ea016c7448119019e11ac1a3812f06ce051439b81470a0e1dbc1ce4147808a11d402d83671d1204bc0a3896311c5051e34c87090e7a0c2c471414587f2136c1b3812f0d320e441c684750662044c08c848d08fa1dac73b873b0f6a051c0a283090616027424886c10bda104c2f788df05a210b2246c0c91fbe039c2a18007006e07fc13f447d819e04bc1c683310e6e0e7423e848d096e05144988709207a1cf454388f28e6f04bc1c8838d06621cdc1848d8d16ea1d0438780b7028d1cde14b82a11b361cd66788fe10e670884705429d9d12056c451422d853a08b462c429d853a32340d28c50853b06a40d98c48853704d4196426984d20a6c63f8733054a0aa46238ff519090a6e149829705220a5464d8c4b1fea2f6a134cc8718fa09a414d829d17b23fd4648473398fa31fc1538bd6884714f42114731864e1dcc196472f8e5e321c62582ab17b51cbe3978c4905622f62397c2a5054e2f3a159ceb50e5e0acc1548c488e5f32441528c548e5b260c1b7893a8e5337ec67f8729055a0aac712847f18591ca66fd8cff0526377a0abc0f901fa055c1f583fd03191c8e49c8f908e3b1c744bd836112f91c761b2836b130d0fd649b83f512f5020e0ad80f3010639d238bc2891ef2194c435471182463c6c08f470d8a1a336c1068d50827307f42688e8502721412382c215044e32fa381cd6b0cfa359a37fc6ff0e06365c1498cde8e070ab414b8cce8dff369466882a11b111bf66c78d9d052e370a37ac4a10ba63aba2abc9f30d190f5e72087b31cd10ea626087470dea3c1c1eb40298aae00a41d446f98582) (ReplayFast.packedGroup 6 0x3b4001815b008a044424885f9112e07ac12a8d488223043c0768045068e0e441c68367092209fa001c23906fe0a740888003202a234a0a9c6c912650446168829d02a6239c093805b022223820a9c10f07220e341a3836502a61a540fc827e82a7043c1b2833101da09dc1688153053a05ec11c838d068e0bc4132825108d61fbc45381f91e2e03f4007800706850bc6087836501da0e441c683470d5a11d4235840685a30a74076810f071a0d1c4228859024e016c1288475108e07ac1b2846b1ac50a760768277021e1a64198829d05a20a740af86c510a90a7636282f1021e0e441c682f302be233c14e88e285e70cc408780ed04ee054c178834708e6225445185190a2a17e41c8838d068e33c42fd8d9b04061aa41e88d6282a71a64097836702a63c32087c34707d2230c076810f10960bcc48382f10d8a240c361815f120a226c3b188fb066623fc7f6890100b60512179c3e9068e212c46181271202016c088c0d70221043e1a383e90472043c74489030d921b144828777120d04461c8838d02222fbc35f8bf3082a043c356868d07ba16b436d411187220d1c08886b10d5a1aa4140847309b6125c1e882f304060ca2179cbfd055a3012088c391068e104c185811109220a02088c391071a0d1c35786a705e611d41498110821f043c1d7c34713b10ca660482ad18290bbe177832918120a7c6c4432985560a4c60342ef99a2299c5f341119402044435f841a8223044410d8b0f1bee2c34194411195ea2bcc1948d94821f0e441a3810f008a0444356847f05de0bcc14983ae85e70e4417943af8432089c6c942f384320bca177c347071a0e4402281110d5e1a9c356810f08fe106417783af0a19106620c85fa875f0e341c882ef0d7e30941108d1a85df2ae466a8ab7199e1afc1818cdd065232ea088c045021e0e441a3811105de129c37f8cdf1fbe19fc32a84b7075e1aca25bc3470a2e016c25b906a894f0bbc087804502220e441c68347094e1ac428b850d1cba0a5c2f781ff0a8617547ef8ceb0d7e33922f7c0071679129e177810f008a04441c88347075e1acc34d8fdf1cba0a5c1fdc22119d10bbe087804502220e441c682ad02fa129c10c82ef07220d1c37f8b071fbe03242a185ef0d62145c68e83fb01cd17be2f786b285df0e441a3869b05de3f7c10d86fe8bdf0e441a386a907a21b62253c51d094e12945998b091f26080c35f82d715e23e2c59c43af821e01140888391071a0d1c2f783af092e14742528ac515a61a3c1b3867f0d7e24fc5678f8d160517be568847308fb0a5c55d43af8d5201141c8838d068e0f4413f810f0d520d1c1e8804502220e4435f847d0dfe337466f8fdf08f219fc1d7447d840e333466582970cfe172465e8fdf075f14dc2f58631111d04461c883af157e2af438b86b10d5204421d7c391068e086457c86ff15ee3f7c32a82f30d620442179c2271b410bbe1a3869b0d523f7c23e411187220d1c1e884e0821f011408786ad0d4e1abc1c8838d068e04442f784068223043c35686a70d5e0e441a3873502220bbc3d784148223138472882f3075e0444194839d84422bda179c47307390bbe1c8836706ca1c3c04a823905de1ccc1798843202a035c45b47358722043c356836706ca147457e870f012a224a387c2ed0e1e0254399c15b01322272387c095108d17be2f7827f163a11cc387441383d2080c209470f819a3f6a384c0f72079043e1c88045021e1c2438782ad055e1052387c70f0e2f06dc668470f856e08646044709821e01141a3828108e60e4435886a90e1213841e88abf04322be2384c2ad055e2f9c54c83d10d83081c5f2446f856e30241018bfc821f01141c8846f021e3692237c391008a0a042378e5d15a60e4466f834708e61ac435483d10b0f081c666446f8556086460a446b83d611bc1558cc284a30d1c0768ebb04a10dae29a853705bb3a740ff425184720d1c07684db09a60dfc25b9015000609441c882dd1cd614dc1b5837f00060db4235838d01ae11bc472848d8d92238a237c1eb06ca30021b5c3dd07660dac4298855109e210c428817d0bda0e9c68882af19e50dae1b582ed09c10dae45988b7117222d406b85ec85bb08e433a838d1df20b5c1a380ed096e4054128801105ba11ac1b5836d86da2152235c92b0d9224a21b5c0ed047219d41c68ef905ae004416e834706fe12dc80a800304a20e441b5892f11c607ac1b28e4e86d7035c07682390cea0e3477c82d700220b741a384db09a61b2448c85ed12450b76346858307ba067211cc0ed07220e341a38f791cf2161c2468239096e136c38984cf09a60b7442488f111e623b406b85ed11dd0b761b582dd05b6210c42a83dd06db1b2442b4239868e03b424685871cf23de41c8838d04720dac16f890711a60d8413f436b84ca0d8427088c284cb383461182b719e108e61a380ed091a161c1c8838d11d2230447b827f09c20d9c178889902b62122076c0ed047209941b2836111a9099613286ad07220e34203804506d6106428886c086d70e341c882650d5a101c20c8511044237b414a8c3284cb08e40768391071a0dac1328361071a09e46e88def008a0ab41578ce518363f841108dec84cb0e341c880ed04720dac460826506da38346e882a305421cd4611436d871a1f4c3e8836d1bde0ab4157867f19ca))))) (q (q (q (ReplayFast.packedGroup 6 0x133c349422b8d0638020e3c1c716b606ae0d58b78838f06b40e1c1c31a6100065b38b8d16b608ac13587270e4a0e0c7478000816f02dc5a441c5838a2e240e18dfe838b071c0e28b78842f085c118822f179106e612d88e4825704ac0dc81a316b51eb60a583b08e2f0e6438b89108f57113451b425d80f6097211dc23504762eaa2bcc5750af234f2204c4091b511e9612e879f8c4a186471b425d91ca0974488479d8b8611ac334479b8f0a1a7c09c42c98e360b22258c57d09611e4e2c485d50842181217ac92505ea242a3c8c3e51d2915be22688b489cb18f418244478c860c121b2c44d09c90d7e2b4856e86b702644914355908601844594063916a018c48a434f9232018442b434d86aa0d3c46b834d11a90d5647c88d906be23aa1a9c36506b60d4c46b434f869e0d544744435886a29942238a6a8f1f1e3c04f8a148f1f25a4051895a8f1701bc2314789813e028446f436591b20d9447c477f80422f823baccef041a35823b9cc97044e312a3b8ccef044e38020dbc219036d047e36a8181006e047a3b7ca7f0e6d1db6684820d1aed1dae0018b4087fb3f8c1fe819c8cef19dc14289b88ed3366410c8cee81b319e406c475f99320904633412582d20492284cb6d09b302c45da44c589b213121e5c5091e410e8e27c83a2864b0f641e5410f864a043a2afc6750abd0eae2a983aa8053103c014452b8ce214aa048c02301211d76332904e80f7021403d475b8aba3fa21d1c4ed07451d6639585c28ad734bc5dc824d1bc91046208824d0ad51d5e4ee834a8e2728bc4b080a312e91c3e17481068bef17dc38743c98a3619e41e445598cca1c4c28b8eb70d3e156435947558a420e7c65747539c1a33c41508dd0826f0c9c09b832c8e9f2ef41268e028e8f1a7c82e4745a0d601123a1c37d19111d06188831305a51cfe31e8643091d1cf639b82d68e7716cc0864465a05a119239cc5b7021a410a39bc4af090232b2141c0f70cea0a0a39acbb51d4a351a38bc717190d1cce12880448e2f0e1c63941878456061a21ece85093d0e2669e861d1a7d0306030843d01810b8607782e106b20e22387c0a320bd1c360d18d02872f056c1ba839704da055a382c7050d6e026446646d986e61a7c1a38135065a39f407e86750db10f0e1e184668e0b025c35b44bb94b617dc05184ba8db70dd41c942e381ee135c74186750e723e04347847f05c51b6626182d68d833abc5ae46b7923e02544f54283850640ea340c681044e08a468246819a2e088c71841579696055a069c0d30d02213234cc71b0b851116222884e8d1708545bf4661981236941518d888cab1b1c59445fb8d9a1b1c51c45f98e0a35a41068cf889e3262c4c643fb87f608647b88db287f7342c10e8cde843717e41fd821b09e117e614982971cb916b63608be687f70fec667456193ca276a17fc4e105fe1bfa2acc5e90a423abc01c868b1e750bfe14982970b0d087e3bc84e70b85085e6bb823b1761084e34f832e8417082c10b8213040a087c664421399b6084c65d42178416085c11282fe8a530c2c022450f8d3e1d9a213c4251f561344213450d8286061226dc3471e2112de3c287670d71129e324857d0c99124628b869b0cc21ada242c6c510b10dbe1b7880506ca257a23ac559043a081c6bc441388ea104c60444759fae104e23a82a7082511d66058291180d104e14a8d8a861715841038221043a35d2088c30b082604445f34473855e3152235c46d20b10dae20e8044841308241b5441b89ae062c38d8a8910d510660fc8e85001e005c29d8543033a39ac167441580220014073440780661de21fcc4d71d7a03dc39c847f20790dbe402896686d70fe46684367899608e21a1cfe305ae032479643299d5e1a3a101c0210612080c63c4309804231b2101c20318a50bce1a3878500060d1c17882d185a2088410c8c5285a31dfc622427f80060e5a128c50d04a109de0198b1904ab139c34642398a2e277413f40038006011211bc5170909044e1108d4281db03b45fe8d6b0546355a076c0ed180a0a546af40ed855e0a5c5fd400380060d1c11c80ed0dae0b42076c0ed02260d1c1c6800304ee27741c882370d623f8424282f1012a0bcc1b28255120e351433f8d54846f03b41a3800307220b441628333053a05141578c0303d308845fc41459aaa08846c340ed80060e441a381e9046e0254103821501da1b5c0a2829d055e37320a2c3470006025407686d7046e033c089838d04ee2774358848505e607ac1b789071202226c0a2815b10950bce076834711ce235c47085f902b60c2211bc113046e0b4604a80ec846f0d1c1c6800304ee0e4436b8333012a081c6048c150cfe08dc75c4151840e0854608411380060e441c6834705e20b440a8811285a30bc41c8838d0dae0ccc16882f306510b461688d7d055e3002199c6b50a6e3f7a194c207042a30347f08db685e7081c6cd82af1b71044e1688d5b052e0a540898d7c85e33a140fc85351d310b4620387851ac50b161b58e6d1d2d0a76294850e8473025411c427f858a3a6a0a8c207042a05443568db684ef09dc37082cf0dae099213bc6750d1a1a4c36b849d2079099633a8ef905ad0946386822720a108267d982088007011404a8002841332fc1048cf882230c2c1048bf0821f1a6c74e85d68007043c1c8838d068e) (q (ReplayFast.packedGroup 6 0x6fc5c441c190521b3441241b39bfe07045bc41a9836606a467744df8caa13c226cc18d060214cc0c243e380c6091612283db07c5116e03283bb1c591166719824b1c3d10b6719824d178910865b487b7085a118a207c38f0ee510365e38227174d066e67f82271c4106660cc819b001e3e8217ac2f5044e38dc1268bc688130f6c3b943e584ba34fa1f1c75f18b509161f182451a8208f46bb43e39ada388c1208d36879f34f465a81bf1a61091612582451a490f0621683c108c50eee2058e2885eb34241268ba684bb089c65a42479c5a03ee1138d0280cb1034713406380c6350469282471755018e03185b104822f22031cd77049a2ec2014ce2f049a2f0a00ac065002a00a428a86b90b8603ec2b687a500c636bc34d825d1b5a0bd422c860085eb187417a892284bb17441f287e281f7005401485150d721a7c21e40638052145435c869f00ca00543b180fb0c9a117421e8e951b5236bc294840f0a5a018a07dc01500ca00a428a86b90d3636bc3d28637061a17446d5839f08121f8a031c91d11ba028c5da402980c600a40328daf002a03ec6d6861d0b861994382825d1f0216142de425d90ae016c06b8c0a81f7018c34e801480c700a40328daf0f4a00542e1825d0e4e17542478fc71d0e00340198da90d322db420780fb00c5097601485c30cbe199433180651b5e1e9400a85b3091e14a42ea85fd0776152c1dc825d0fc50f1e366892087773c7c034c3d91d5d00a60328daf002a00a403486f3152218743118dad1b5615f41dd8945070a0f1a034c01500ca00a424f8daf152201a41c243c7839e31aa12dc1a716d901a62be861d1b5900a60148065002a1b4429485d500d218147c4857d1a5236b40d98d9880d3123c0328daf078e36ac2068ada8053123c30380651b5e005429485d504b619341e386050ae636b42a781a108c60f3c2cb87990e9a00a46d48c1707c62db403484d8878f01946d7845b1d2a36a42078ada84b70054032863703b608ce6d580bd16d9019603285150d721a7c3b3852880cb137c1e385c3002a096c3f5842100ca22ec39387030b12068c7e380330389019612d84df078e170c21086650cc624bc3d280150d9a1e4429483930e2e24ac3f585d5070a3abc47285891f02079442b805b00ca035c5ce823317ed108626f83c704b62a421d3cf991161096e294801509be170c12d86650e0a1e9432685d50bfa1a64302839f0fc6116c2108591074e1f7a2fec5fd0c9a03ec23145af91c61b3446c425b8de616bc12d86d08b5f1ebc26f85c3002a1ecc2b685af1e991ece29487af0b86123c3d9853d1ec61ed23dcc37302c91ed635c84db0ecd045e08e8117095d1ece00a85d509be1934302845b08423a542c880b3177a2f1c5e28683081e24923d7ca950f5b1b3436389308f4b05d40bc849e8f232444364890e89bf005426f869d8afa16f61c2852889bf0c3400a857d0d3a16f426f87030e4f1c2c24f470382f2175434c44df8f8e096c26f45bd8b7a1d8c368825b0de71c0c47346d1952e22f234ec0150c6e123c0ed8172887b127c2ea843c8bf715f41c245af893e175421e8371037106ee3f3834e834706ec0d181af1a0906ee65a81bb1a7913262fd8a168777158c1dd43c78c4a18ac7184261a0121324130897e812717545469021012607fa07dc4d3031501a62ea86f31da2181407d80690a3a16141e38e928b2302cc5e0423b801e07f20dcc1e10b12407205bc0b7174100560dc80151b5e36c430589230476123c2e186651d2609721a7c8370d9a20f211dc1b9002a36bc6d8860b091e08ec4998591125e145474486b910ae1a6c34e834f11760bdc6cc434f8fd605d46cc86831b5a16bc0ed834f16d916460dc80151b5e36c43058a1887cb103c2068da90f2236aa0dcc48f0372191c2d98e90846309340e3c789112d06e60dc8015091e192432387911b52071c6d78d990732103c45a892505ee21440b086c5124106e60e3848f0c9200546d78d99046206e422f82f59d2a09762078da88373071c00a8d990462191c3248daf091e06e420783e51b5108c617a88b483733a540dc8da8838f123c3238563002a36bc0ba859f0b6a3a546d4840f124a1f8c36289210a2a20520dcc40f124a242c3688920802b1e7c00a8647038e06e445d41c7802a08c432385290f3e09743cf80150c8e123c11881cd038e2392118c0150c8e1e7c11880150a5216440f283930732163c392c0850f59164600a86470f49122e04283b0802b123c58c801480930124038811707310e1e5268a55149617b452b423b92221b1c49941c7847635041198bc8802b00542478e87038d013e042804e838f00542c78a590176071c5c58b8d170a2d6c2078235130100563cf848f002a16cc2db8e95070e0e64245816112460d3c5c5840f1709122e2348173817602fc0b943878f3e02ec5c58b79170a0e1c2078a4c802b123c0e7879f002a239405d8b8d046a2d6a00ac48f039e158c0ba86490b6a167c74a848b07260e640c98015083f145402cc3d910290056231851b0b1e107c0a580150d0a11ac05d8b8d16b62e1411a80588b1f02ec0598b3a8917123c2da858f070e167c2b1859102ea242c48487db122619fc34286b90a2e1c1405d848a8b1f02ec5bc438381762e32135c71b1d5e1a4c24c858e809b01d403c84d7009908c60e288ba845f) (ReplayFast.packedGroup 6 0x7ec0c784210cd102e60eb804309860114745864303de103405c80fa83df010c0eb85db008a3a2c3e041d780860d040e581d7033a00140c041d7868214cc0c141af9cc2124c0cf419b9eea1ae20c7c51709b505ce2c785088087010c0d740b782e608ca056c0b718e501960f784ad1f01010e0218d3f07ca34f42a7838900ca0684022825d03ae08545ad8d311a4a1a0c0588bab1f5635042bc85950f321d3480c89dd1a71010e1f28065033602b402280430c023eac243800f000e063c0eb823f0495063e30080650d0218741c2857d045641aa021c06507ca066c056840f008a010c7d58f17085a063c70087c707760c741b88242831f075c78b8fab008a06843e382490aee153c126818f007e18e434185950f2e0eb476282bb05820afc2aa8dde849b3eac78b838f063a0dc447a87910c7509266ff8459063a0dc41f98de08087066c056840f008a010c5e387c7049a092471b8e21184a0c741b88e0104870fcc6f1404380ca0f940cd80ad081e01140d0824303ae092c2bb854f008630943e382f5007e0f3c0588bbd177e1a0c16085950efa3b121e7c38f0bf50bd65bc8b3b04922e0c18e837107e62dca021c54f0aee0114021803f0f8e1d3c34185950f2e0eb42b58ec484972f140588b8884870bd4022418f96922e341ed824a815b0f940c784090336063c032834103ae02b412283cf04860f6c26e848d047a02f46b8448d817a3872121c4dd0f49063e032834103ae0f940228243031e08fe30e87d2831f01941a081d70fa60f94032840f008a090c1a081d70342063c305854f007e08fc2a6440f833609ca204c5bd09ba18020c7cb890c3a063a0cdc3e500ca10242078e3103363eac24680450132025446e419b978e066c0eb87ce8337181c0d0819b1c01103e0328409008a181c1f281a1081e3eac29785bf0b5e15dc2a7863b0d0616543cc87610b0918ee31c83db190d16be71986bf1c3e0f6c64a458581321782216cfab008a1f0c271440f881201941f2840f03ae10b431d844788221612216c06507ca102420781d704da181c0d08043088e10b42bb854f0e9e1a0c2ca8797075a3e542b5c2bb057e15ac2aac7210b85111e2fd85c302d605a428880f303de1322021cb8916762de45c6854f00861a0c126854c881f011430382f583421a043e4819b808a103402185550aee1a0c2a68595081e0bd43cb819b184a0eb418e8ec5057e111a204c065008a09b41a081d7081235d45c585af1c6e18ec3e645af848202542d744098f96019402283e5048615dc1a081d70c0e06842a7860b0b2a1e5c1d687d71f2a10241608f3907b632aa3ebc21516cd1f2e032834103ae1f2c3e9cbc70f9f02c45c547cb80ca0d040eb804507ca090c30381a10a9e063c01f860b0a9a018c31d84108c171a0c204c2151ac1063e5c48b671676063c5bc43e580ca10240ec83e5008910262048044891b182c1dd440980ca07641a0840903ba2e2c3e58fab0f9e09b41ad8095091a1dcc1ed83ba86b702541ad47cf83ba2e2c13986430f9b02f471647cb83b202c4206460b87b6325a204c409008917ee0588ba0882302f40588bc2879f0f3c1ed8b488813019420881d90682102430585fb09c510260ec8341082217ec20447c9844e33ba204c1d909c61afc0cd840903b20bd43e3c09511c918e670186bf1bf5092e1258b82882307640d086070c8618e402280fb09c61704208840d0f871afc204819a8f83089c5aa418f8a9e063a3dfc9572081142e2e186590cca267c28589948f3f0f6420d44898f3e1efc6d7406580ca06be1f48014809b1a1c34489d7009906b624481af035a2e223dfc60b1b61070e69481c316b506ae3df81ad03551efe5b681b11b31096e095825b19a51eee3f387fa8f6b15b42e147b39f8e170a3d5c5b1012e2a42032c06504e11e9605e8c928b6329c43628a6e88b7312c62d81a5190d103e125824909c63eac206406588b61c2c1a0804507ca181c032819b0d7e138c31c8fab0d0210342aa8043049216c2032c065008a1c2c207445b8e16116a3c8c2bf18fd116e032804508b618ec3c8445b868201943d5845b1ee61e942438c25000e3dd426d47ab80ca01141f283410f4a3eac206840f0336092451586c5144d1e9603280450f23138c3afc75f0d7e066a3afc40f00890f1e52686cd14dd019638583a707d201941e3890a8e4f0fa43d747179a4a35840d88b668e0700cc7e3469d87d216ba231c4630c891a661f4892e874f0fa41d3462387c613222bec6730afa3c7c7c0807303c5174624984558d26134c03c44479bc6089c67140658352174422383b700ca1152300c6010c45169e2d38b128cab2664050893c8c4738c43058e328c03184430e8e368bfb1eac51444559e9637f2227c455089d17462e88c6f1a6117462e881a7209a33ba2e8cb55034a2de22dec5bd1c5a187471545bd8c4618a471845b18cf606a42a643cf96ce08f45c141a9879e06a46ff81a51a0916464c7806110c116165c380b516750eee71b8d3f04963882014c0291a75063e341818e847f08fc1c78caa848738c410a8d7280cb01941dd423f848608fa2aac54f0aaa341a121c243175608f45d842438492090c692452d89e2338c14a8bec89e30a4c1558c18847f2efc69b823f1ad906fe5ae841b00f106a60d483ce836706cc6828b55039233ba0d9c1b3037a))) (q (ReplayFast.packedGroup 6 0x9ac346404f809e09b4393404f808a06a404a80991169012600a8001009202a40c28f768093013c1db80150aba012400085cf0152015c05b807b07b20e4c1cc817909ca070409585b70b463abc38d868f10d612642158165088600a4020412b8b6202cc10b40b7809e0edc00a855d009200042e78057015213940e080b707b205e4757807b073204ac26985a10e3d04ae2dd80790b02056c2158443025619545e140b7a05616c4095840b03e502ce05f80b31785012600a863d07b218fc02b804f0002173c0bc80490b3e16d403d81fd001e001c00b8325074200542e7863f03fa001c0078045158605e42ae854b03220e6403981170c9e194c19a4093872601b61b88e84809300541ec8057009e00042e781790126106c00a863f008a173c0d58ac3076e18f40bc80b707c20fb42ce806d09220124257864f07f609240f9812b20d6102c35b867f08ee068c08c8c20816f3d840fe40938b9e3b3c0fe405780ae00542ae8e8d0001015e393804f000200542e781790aba0f6475785b3002a173c0bc81be809f02a40ef8155016e02a404980570002013c03141ab9582086457d404f802a15742e7817902e611a4233902f0b420f7c28d8191035612bc027839282db151c0dd41558152024c0ef83a6816f02a400a863d00c5015e02b80a90126077c81540a9802a00042e7816c80af005431f81df00ad018e0318dab01762e1a031c0bd017e2db202bc0150c7e024c12480448087173c0fe808502e500ee0aa81c28003010c00a840700ae000400a80430ad205d412180b70d1a1edc74b865f000a001c006803b00c63bcc2e68469084a02a422340b7848600042db804303b2015c05b41ab8ce21eec7574057802a010c02b80011f6e271202bc001008606ac02b803304a9015e02b80430356079412041ab8002015c02181d30356076c2db80b68357010c58c81aa842f36a42058daa816f11a405b41ab80ae06ac1d341d380ae005402181858c7a04fe58c80b68003074c0008185027e05543d541c39b6218446d6400180022c6402141558c3218ac719400182aa06840c281c307061864529837f0176085c00041c383a6061409fc13f1f4905560c281d3035640a40aa898504be04fa0d5c1ab0385061602181850066087a0d6c68320d506160d6818503a607920d6c18503a6005402181db0c7a02da0c2c245002a010c0e98569008a061411a8033151e06b411f8d24848b010c0e9804516320914124c0950da109161228044846b04fc1038234848b06ac38b823f840e34a20e9c1d3047e090e0218241938a005211fc26d0c4508d669282351aed010e02185508383070430b862f1b6107066d586191c5d018e2ab89f304d5010e02181c1008a1db4031823f048209143e342418c22185c7b284690b6e071210bc0990b61018e022876d002a018c7d281d7008a085c7b286170bf908fe1228fa4847718a430b8e3284670f0c10b84ed09fe0be2115c65f0eb1085e2f585cd0785070610b8245002a010c1368045042e08ac1ec81c084570914264421780860f6413680630992018c0228043002a07060e085e70bd23abc79381ef82d62232021c0430aa1075e2b28ca68087010c13841c59a0a08346b9419b99fe08346b64043808a0054320804307c6260c7b2844d1301010e2a8819b08b60e3c0e286bf0085074e1f18fa4838b37ec69b81a519fd068e6f38c4a8337015c2a8413f9a52351c1208db0825736ac3868d3a8217068c6948f3d1b59024e12d812b1a51015e02b82450d39015e031869c8087350468481a51c0500be63b8c72802b00bc247852900ae005402190110912024c09f802f002a015c021852920221224085850b091e1ecc002803315ba02b209fc1cd02e60e6439283928217015c01780430a52404424487aa8173085c39a40ad838a36b46cc81c916d9024e04b83c680af010c056802f027e02e41c981cd00ae0e643df817280af04fc02180570b1202b401781cf0126042a056c02f015a1934021805702161e4c05c813f039a05ca09fc02f091d042e017852881f73abc7c040b98086015c7c2802f0b122cc40b940ad80ae18dc05c85b30b5600bc02181cf093e10f42ea81d50b1205dc7c482b9027e152c2768f7d033e19dc017804302d2122c05640b980ae00bc0218f85096205ca02bc02f0c8e010c017848f039e1ecc0028adc805f010c0eb802f2022010c0eb8e8b00ae0114271804303ae0114745875e80af09cc017c0b90086075c745826d008a00bc3c18fab184a39f407d402f8086075c74580571a0e380471b82931bc600bc35f8e2080af010c0eb80b900ae074c022826d1d161c9c73081ee81f705a43b940578172075c021810b09a2011430381d103a60684745822b033e0014007805703fa195c27186810f9214d42df854f0aea1a0c2ca87990ec203ec322819b078108ae0eb804301720114136860703a6068474585730b16138c34087c90b82153c34185950f321d8407d8f2703df05ac3b940fb8172011402181d303ae3a2c340826d0f5e025c2f040b984e202e402180fb062a3e143e940fb8172010c0eb80fb0986176c3218411171502e6138804303ae02e42c49021090d02e605c80fa831f14cc29a823b033903ee02181d704de19140cc84d10986170c07d819d001e07e40fe818f08421fc207dc5c30c8a1344299853b0a7a) (q (ReplayFast.packedGroup 6 0x62c0e182d7082a067211fc69f068e0dc428e81351cfa19dc196852f1ef6134429a879c847708446a440dd8996037207ac0f505a9037606e8fee846b1114428423381ee0d0c167421b91fa17b447d4149971e0524153829117d107560ea8e67019e0ac4153812316320c1467a412d812e289a051c1c70f12028c44f40eb825a19f407542199b321a0c6d641df89660f2c4924147828e228a060c15301820cec0ef40c38d1a099475e830d0185010e33a84d701ee11c438482d70cbe3f7c021421789963a1c3778fc70ea1080669382e283e70d942278a69089229ba0f0c03503c107be2d18b2e83c305841cc41df947e1b0c52041d5889a115c49141d3917a1b0c45d41d191761b2445c41cd8a6e0a2a0a9c1cd02a624c20e6c6c50d8624ba02ac28500a9004623f85e50022048a0e2cc47052a31220e1c4d706e219d407b807f05ae010e0218122802300442f941c1855a2f3a0dfd0430e760f720ddc26d128106e63048dc0835f056c1ba8e5701f20fac2658f350f46055a060c33b0d9203020d6cf4d04da09fa061c4d3018506a628f8347034700040cdc345008905b61a280008213042439840cb8a3e0002059c4cb0165018e03180ca82930a94278412b89e60e8a08ec69b0a55045e129821a8217129437a4103855a11ba078c2190b0d03063628a4281430fa44794053883a3f64168403b982236ec23b8dcc806b00ec3b5803480770fa41ae803500a6100421784cf1216214436590171d9a248c35b889d0ec6117448a891d096a028401d86e904ce22d403f8f2711de19ac0784053820600d42008b411216058c36589230ec6117448e834905d2245403084c106621d1c46486b704c6035c170810711de014c37b40358e8a0d741f48071068e1454001877b11fa149c48a86c31246117448e803511b902ce08c87a0815b293c04b8912810f222404b884c80e301c43d3807b813202544854071808a1b1c83540538dd639f404e80c080a319d407b82d480973aa474f403b882e1afc2d440358cda12ea017c1491b4100561f487e0801b1a2c5b240018002003401781d104de0004006802f03a200d4598858d160a00541af83151ef600ec3208049008a0dd40cd86bf0ed9012605583b1010e1092017c0490e4e012c000801507b2179c0bb8049005e00d47bd841b03de0112025c00d04e601260178035002a00347bd80011cb600ec320826d1516011402b81c51eca0f5402481c503661dd434189a1089a265a024cb691cc206cc4c8844d0b2100ee0178035002a00347bd8001008a068c0dc876c805f0004006801503962712006c001006a0034017803b0986154201dc18d0a662b32017c001001a00d40288add005e003405683a6805f003401a800109862a2c2a886db09b1003601a8015005e003401a872707320e4c0a58301043d003600a8001006a00340e6802f9ef61542006c00d0b66000401a8051035e00bc00685b3000200d40288399035e0e4c0a58164801b000402481d5002a003401d8035039a012c1a7868d0cca075c02881af02ee15442e78eaf0165012e03d8550809300d40388053000206540f380150096075c0bb80490aa101c6000803500a2073c0d7804b005f05ac017404b80a20e4c1cc8725029615440e781af02c901262e78201009205b416440439662162c0258add035e115201ac0010256012c00a804303a20c541af8b3105962c1456e83d90b1a162c0d48641008a09bc08581bb0f0e1d246938d7b00e204741f78035022e2c940d68b14837701143b6826f037322341c786bf033506a6000812b008607441384043800204ac0df80430e4e2cc42998acd059615440dd8392808706fc39380010256075402181a90c9600542f383930732073402585510f0a01b426883731fce1e2c0b241a9802a010c2f3812b000207340ea81bf03721c9c1c9806d0aa1010e0df8a5302560e641c981a9037e3e9405c8043078611a4728806f0f7106fe000812b009600540df8b3105962b7429f810a837f0004095804b02ee00540ea81cd035e0f640e185e7037e013c0e041c38256000400a83d903ae07340bb85510086173c2348eaf1e3d003602581d5035e1a340e681770b9216240dc871b1e82003403941c189061542095c015025605cc32084468257000400a844707b204ac11941bf83ae1b02085c17703ae042c75785d081671a4c26980b2837701b40cc41a9802a00040d1c5890b9217fa0c2c3e90f5905565aa8b3f053e2dca013c027075504ae0bb85c90b1213a4211854a82171c6c34640fb87d21f92065c43314d229bc2188a72816f032c14340b38d321b34069838681531c6c1944049837627ca00dc83b07a1000600d8015000217240244063889610d202bcb67041a2d52024c6ed0bfd010e05980428037005400d84070091006e00a80010c6a01142e38631021601240f080150bd205e402286310b92092400d84828093000400a86350c66018a021cbb5016a36aa014c5cf0f350006000801507b201242e7817900ae01140218fa50132000400a8f7b0086012411985b1047600a202bc1d700ad010e00a80010086023e2b48e990905013e007808e8087012402781e10092013c00a85e90002173c0bc80a9008607f400dc01b01f63b3a021c043002902a60278049008a042c124404f802a17a402480010b9e05e41ec804f00af) (ReplayFast.packedGroup 6 0x5ec055838f066a03042a4853916823a0433440ab815601140bc81751fba082a055c0ab01830004022817902ea03041488299042232fa060c04502f205d40bd8f6e815701140bc81750a2a0d042e3838f1f71004e022817902ea002c0bd8013064e030405580cb105e1d8c744882d0f8a01cc80187d500c20d140aa40cb82f205ec022817501b23dba055c0450a3e02ac0bc817b064e011477a80ca818305e40bd8327008a030477a817902f60c9c41885450a8217fc41180db0bea35da06dc17902f60c9c418854502ee15042ff88230bea388c11e8d40818301140bc817502f60ce406080d919c6083c7ee82fc81b30304022833902f205ec193817506061ca2060c045067205e40ba817b1ab23c0466040b3938a14a2057c3d90b86075c28a84cf0afd02ae19c8000814b0dcc14d408d81ae1c3a033c0ef1ecd01261cf8f730eb9010e129804900a9008634c85df07d2248200fc01f0042019c1b3826f032a01bc2d281e2803f007c23684cb01ee00841e284f709ea146428e83c90cf214cc0218e97001e0dc41a380d9065a0b5c0578589014a2cac046872d14ee093c09681c6811b13dc27a84f302ba2c8a00fc0210166003c23684cb01ee0f1427b84f30a32147403383c90a76010c28b8e8501560dbc046801f0806048c76b83e7071e2cb405a8a92803f19e42a0853f0a7a03dc06d8fdf003d02ce010846d099603dc1e283c90a3a0dec05581f115262ac43c740218166008413780668167008403386790a7a010c07b84cb01820e3c0598f3501ea3cda060c00f1d1206bc28b8021042e132c23680f7079219e402182d7156612042c18d7b0156000c27984f509ee029453c80010e5a0572059c38f208a3cda010c0670cf214f407b819501b20b54010838f208a3b5a010c367032a019c139859f03c6030401084cb0a2e02cc38a40c18cf203dc0ca82d519160362010c06704e614fc2a08f2b0041029645480a514ed01d61a28339067e23e2033c0670cf203dc265851708da01d42408589032a160c27a82171f06030434886b3006a137c1a38003046a22a2060c0350cca1ab4323902a80eb019c01a80f70cf214f416b82d5061e3f7c76b838d1f36019c33c80f705ae14f416a830f1fbe01d2033c6790a7a14ec07b84cb08da0d9c06082d705aa03741de80670b8e0c7416e40dd95860112060c679090206543b78ac3115101d623684cb078a010c28b8bb280bf017c6de8dc50c1a371a02fc05f0c3e184c6e5405f837236fa02ace3f0c36189c72240498c2a18b4721404381ee145c06e402183461eba007c51f0182003c0108003040206a2010c00f018203dc28f800100420fa4382815309ae3984238865903a90086007851f202a068c0a9400f818203dc022851f072e00840018001001e17a403a804306e21a7c071805f1fee06b40e186410c6a0f644d6867905a60b5c2c68197009210ac02a84d109061d24191818f037611ac35f8b2a8377000c33485ef0851063e022851f02ba0fa438286690bde07d40a38789179a2f2c23b8b9e82bb11ac1118ac480ab3fdc34f832d09de1bec06e9006808701d4007851f0042000c00080c1072e03dc02287850aa209b41c786350e02010c1ec805508da124426589ad0cf20b5c39b8b2b0d7e084457340758042000c060839706ce01d47a683710eee01561f4851f00a901d601080030e1501560a386c50e0a0fa448381df11cd003e0108003018201142e1800f0e1614447a6826d06e20c2c36b8c250c8e2c640e78fd5066d003e010800301820114263826d071e003c0e18042801f00840228003098e0e3c13680c11a02134454185c30326147c000839701ee06ec34f805508d60fa43f88669028e07f4297830d1ee6063c00780070bde3f1409180750f5205720ddc021008a000c263838f04da340428f800101820e5c07b81f91e2e3094742800f0a760fa40ce814705ae12a4301815d8f12047e111822917510086022851f1a4e0084000839904da0a343c287810187088c1148c52804303046938045018608d401040c3808a047c17881ba8183030c022851f0182000c120815d043640541f4870500b60db406b877f17c20bc41138bce82bb09040608003018601140ae802180420dd4099814e8043072412280210406314c64e826d048509160e482d104da10620e4c38b05a1057600182f1048a05741c5894082bb0bc40108c9d02ba06b436a8e910e462a940e48ca8848b0dd45be8b770a0606b47df4241818603040018045046b1e1414641c183822f6210dc51f03530fa40a940c18182147c0008241018606a438582f104da14a20d4c51f00020304061834103f23a1400b86950a8639ac0a440c181861e1406085510a3e000412080c30f0a0304022826d0c823d9410d81a3008a06a4242421b8482030c022901516d20fa438282350672035c10d4241818601141f486c90489030628f800101861c2c10f8009048209b40ec81cb018208ac3838e6b1fa9090628f86db02ca0e6211fc21d04222fe423b8d4a8353147c0008f650ade0844111906b05ee32fa061c24b047e1a7c1a38371049604d41968e7d01fa06a428f8675202a038c16b87050482030c261836d0cb23d040f9900e8497147c81c424586722412121c17d0e4509061b883471e9a349c0b286d9047d070e07b8371068e3d3433a8f2909ae)))) (q (q (ReplayFast.packedGroup 6 0x33ac14b8d1e830b04640b540678ab63ac403341459baa33d41508e10828300d40e0807f02821a644b7843912e5050601a8145028210ec4b6414588a210fc4b54141806a25c403f8a508143359c10a8e1280ff1b340a2807f05f6077c0a0837f006a028433a837b030a03dc38482d703a61b2c34c41d38cea11c47308f2720662b720c2c07f05f605041bf837b006a0d441f4885502ce0ba464441458d8e0fa401a893080ff074c0c2814503c21b3433a80f703d61d0426b84711cc20fa401a86cb016a0114356807f0dc222e417385f883d7402c16a41e183be00d436680a0830b1b341f480351205051601a81850d9a05120c2c6cd03c2002c01a86cb030a07c434c41e18d9a05041f4837f006a059c42a892900b60ba406b8bd883bf0b641ab82bb02820dfc01a81690e85074e01a8184836b153c2bb81b50b2d05161f4890280bf04d43568213065a0ddc5364055828a08546e6404380be010c310805483a3369c1038d6c83732c4c1028af682ff00d47b986671c8104f601a86650a423dcc1eb40b586b60112049ce97051600cc19b40818126020402281d30446087407a81330b8e131c2e780b502fe09242f481eb0372026c5a840b5812602040228e890491024e07a80130266011426385c70b9e075c0ef81fd0102074c111821d012607843cf81d10bde04f45f3409381ea04cc02284c703ae004c0ef808103a60114111821d0e0a016c5f3813d01ae210a040c04501ea04cc2e384c70b9e024c09980b5010203d402281330332171a05ac04503a6088c099821d01ea131c0fa863d19ae01140e98223043a03d409985c7098e173c0fe8085016a2e8a0fac045026603d4263855d1d1a171a0f5c7630bd5026e1aa809b0b21074e07a80450266171c263800103562b0c28a802883733a2402280790ec605fa082c10502af08740ab4105843a0844082417f812a074a082cd45020a2fe20bec2111a9d055e1088b6082a701140b9821d042241ac791809913123512099c0f50e1500ee0fa821d007503ee23a823f141a081c5ff84771add00ee114803a814b1a7c05240f5868e000c0768157008a27143c0906281db03d40018347006a0e2c07680fb0266003c1b7805c826703ec076838b01ea000c1a3804500ba04cc0be8c4718920af423d4133868e000c1c580ed01f61c7402e40fb81da000c1a381330ca203ec73c81b881f704cc32885430a7a03b41c58003008a0d1c01a800f01f608cc1fc81fb0dca05fc6308095126103ee099865101da0e2c00183470372016c28b80fa826703b40018347008a39ac7ef801703721ab40fc814e81db0d1c0c181811ffe03b207dce7900b61a84064881b093a0ff207cc7850ece1aca07ac003068e03d41c5813301ea000c1a3838b01f203b407d86ad02a605ee0bd8cbd199a0a5c65f415381ea000c1a3838b01f2011407680fb0d5a054c100820d19da19fc1d781eb04e21ab4022863f01321a345154201841a33820a9c0f500060d1c1c580f901da03ec35681530ea60c0c4ec415381ea000c1a3838b01f203b407d86ad05260a5c62a40fb81ea000c1a3838b01f201140a780ed808a0d1c1f882f1138a3fec076821501e103d61a3804502ae3a1c4e2818303023fec1f88781046e14dc00487051cd6054c01d80fb01ea0a8c103814482af0d1c0018157008a1e14168415780060daa07cc0f902ae0a1a0faca0d044230bc71484771c7102a61ec80a883e30f642ac408387b2020a085c3d9021507a61ec89ac83bf0f643ae41d587b20fda0e4c3d90d09071e1ec871a837b0f642a541b184d20acc12c872e834f08a467c8cb903622d620d2c225034e2dfc0d28b5e834f06f40d38d34838b15a43da415d808a08441118cc7158e00a206fc2470452057201cc0df00b600e43d841c1948e2924528843b14ad06e60dc81c1055611ca0e0cc91056e31220ddc1bb058e07120ddcbd717b20a4c5e741b983822f8a0dbc1b711620b6c47541b785ce0b6445641af835a2af458f82a1161506b60d6847d15a106b614982ad1621068e270801d01960abc1568e490346081c5f341a39c920a2c5fe8c0500120ab43bc8be4832f16e4435805a831f125c19e417b82f635ac1498d5e82f70ab41508d568207094427086ad003a040c15785ac82ef088c665415d8446344a0aac0c30ee5044e10a811282a708540a28d7f08ee07a20a4c21502260a540f4411182220a72096c29d01f60a5407a40f181e204b46ec82a31c3104b607882af052a37e2088c0fb052e37341038d8681f7364c1038d5c81eb054460140f1987e307414b8c2681bb044468e82af0411036e37f8117036d03666738d15052e33d2060c35d0181032e17f856081830fa449180350d922482055c0351c950076078869719bd002e00586cd0039002e00580aa803b002c00e80ab8fb2025c419401d81f600741f486c70fda133c73883e9006a05e40ba86cb0fd2014e3208340803b03ec01a801280330524296401382f205d42a8400b8156004c0018347008a00d4417805307b200d402285490a8a05e400e800b003214e40bd838b097e20ac13c85f1105102ae00780ab07d21f42055c0130156000c1a3804500a705d400c805281570d1c022838b015603043fc826d0d9220c2060c3610716000c0ba817b00b902ae0ba817702f605f416d8cf1058632ca009c01302ea) (q (ReplayFast.packedGroup 6 0xce01a8057008a05841c980130a46117c22e863d009615441b8803309f613f4012832f03721c840704033806a015c1c9837102c219ec02280130a46117c22e863d0096154474a834b0e0a4104319852502be013c019807700e6039407d86590e42084c09480d50172040679180990f2a237206ac21d04223c8c6908bf9175a354c06a8230809f146401a839306e2013c0028009020220640f28152809f00d43bc8550809700d428c84d509061e14027831f08da3d64025821d1e46166c57b404b8b4e3c8a009c0350a52004c323864d0baa148c26d8e84802700d424785630a52010426a80130a32041c291804b0ac607f4742850d0112167c0ea41078c92129c2ea860480af041c02b411f8d021a0c04dc229044633e203cc6810d061dc202bc26d008a058401a85190a2a1d8c099811d0682015c022815d044608443418cbe80af01e40d9809b00ad047628a80350a3212dc26d84eb0051041e13680350c7e145409986b909b61d9c1a040fd9c6a37fc33e8e0481df13443b38380819f047c20640cd8302060c00481cc818b1aac01440b3834a069a046c50f0d710186059855080b31a7c266878c809714ec2a1805880931b2c00a80b4803f012429040158ec61b1c1f48035002a144c5cb845d011a03143f68927092205fc02c804b003e2164034806107d22e5c22e8927085e03bc08380cf0d9e0e941d48765019903be1f486f10b2603362fb88e680970efc1f4892511ee0d64337804b1d9a2d34453404b87d204e447b8859098a130403080ef1502012a062c13d0029023609e891a802b1b1c1f48035002a246c3ee84cf0189005636383e906ba249435b840108ba247400a885100c2023437885930bee237200ac0350a2a0fa43638925002a02a4331865f00b214ec3cf40cb8016133c01a80c58a2a02a432f866303160162054c4cf006a02ac2e18ef70d3607a202cc1e900b1024e2948fe10b8d01fe42f887f10b9010622e84d1084e1264738403d87d222c2010c0210a221ab403f803d09a204b201ec07f0a0213cc27c803d0cbe1abc35684e70012001c1f880350ada05d439087bd00823d040e78195037a11e41ff812b015101fe049803d0cbe1abc35386ad0042059c273800907e2144403f8721019a1ef402086750af6073c349407f825a01fc18c8505161e0a5455140938d5a00f401084e7000e0fc428886d7025a063c060407f961a0a54550403d8042059c27380070a221ab401e812d01fa024c0cb86bd04fd00f635786a70d5a139c00383f1006a1b5c39080cd061e1a8c1a382391f8a15ec0e7812b14a500860b384e700120fc401a85110ada05d42ee8021029201fc3288721019a419c0e78195037a032c35786a308da08e401e80c4819715b42ee81670a2200840a4865102ea01fc1f88721032a06f40e784e70012419c16680cd0066277401a86af1de61a4c24a80c5892e15ec23c83ff0c8e02a62308043808602d2010c11d09ce001c06285dd07e214440c78021039e121c0e980b48043032c13f811d09ce001c1f885dd031e008401981e50d1206140fc8319016a095c56c8ad70151047627380070d7a059c07e85dd012609fc0cb40fd89ce001c06280cb1fa607f411c87f08197139c00386bc8127139c00380c507e2144404981cf02f500860c4807f0042024e2738007018a059c35e82eb05be0b3c13f811c80ff17740b3851102921b5c390830f1f8a010411c86a280831444328856d09ce002436b830f0e423f1404983f10066079434385b30b6e07ac25184ab01fa0d1c11c814100fd00860c485dd02ce139c00383f1006a15b406280cb0d5e01040fe81f909a21af42a18319068e15ec16782390cd2063c05a802104ae1be4369811c8083139c00380c502ce06242ee8185008207fc1a38311059e065e056813987d20b6447b40418d5e139c00380cb001217643f88367047215ec18c81390276010413f418589ce001c2ee83f1031e02d42ef83e911b9059e35684e7000e0a740658afd032e059c0c24197873a2c6a0c7c5b3090e191a0c2c6af09a21412054c0350ada05d452986a70d5e07bc28285d9015105ee24381d30c8e02d2095c64d0256191a0b3c6ad09ce001c14e831903f104e609a80350692059c18c9062826b04d41a4412581ee19d426b873c823b0fa4475406987d20bac17488588073047401c8069060e0a046238035030900e6034803901b202f45a9411d80d2311c0018306807301a45a9803901622e9208bc1d70bd5032e18d85d6807301a406586ff008a00e47bd81168197011403483070196190c34689ed20d5032e08e82728073032c1838b570c8200e408ec391188d01a60228293055a06b4183820d044e357c6fc85cf0d521ac409c403985020cd40d781e10aba1ac4022803500160d2452980b5031e065c08e8ef90eb6126c03485cf1d4205ec0638135041a00e40e0861701b209d409241e18d1a0cd401a8a5283bf3fd43818122830f2a9c5578293155501fe1dc807f01a62f845ea8bdf17a22f4c312818680ff00d41f4807f11461b4c4524141806a059c07b84af0a3602d40a084611602189459a41d383a6077c6d08d93052a30420efc1df03c20a546098609181d07866cf86091b45077e6ca86091b21074e0e9860f0c4230e46f982951c29074e7e681d3052a30dc30a8c3c83a737c430a8df68383) (ReplayFast.packedGroup 6 0x114346802309ae11c44358ef90ce200ac2f18e490ce603d40058035011602d40f4826f01b500ae07a812316320a041448313008a09bc0d180dc8047135c011802b08e221ac3468ef90ce2048c0ee81db05020a241898103008900ae01c802b00c500e601180390722414c1474039808a008c26b80210d5a000c1a38099013500ae0118f2f000602040df8f270942129401180351e5e05a42d9800b026a1abc0e386ad0d4e14142e983ff0071008e011802b006a0f743468ef9016a077472c83910115008e0118665018e105407380370062010c04b4063806a0242021c0810cea1a1c0cf81e28047008c2d980c080471ce435784d70d4e198c35680810016071c01a86930942129408585050bb20ffc01c846100c6011435a8022807300d4231402b8102025c01c802b0d0e079c01b810d008500ae34685b7012e19c41ee80390cea392401a846903e61bf405d802a8073025c33886751c921294040803500de01ac02183dd0d1a076c05084690071010e25284a1001600d434386650d5e071c35680e7018e174c32384690085025e79380c0811302240e840058042025c0588004804b154c0124055806e1cca006c1110226003414b822100a902c618982c48153135c07981de814f00d4393403983e600e414980d88133048407b80b6812f03c411080990cc10016010829d000a025a04dc09b05dd028601a846903e6051204dc2211f95026604c82af052a365a04ccc15052e301a04bc055055e05445fc40058042081c110800480471b8c1138022804b0f4c2bb80250b3100166c38097180640346c18005052e35740648309006e277425e80e702361ec204bc2af1ad1024605a808b8d961b24045408d994a02d2045c3e9121d020626b81ee80fb025c522406d8fe219a42f5840480b3113448540578cae1ae201fc675045d00b65368018804f0234114822719fd008e10a8cc4801b17e4050829d0046375c0064023800a0a742fc8023042a348c0e581830a6606340588bae8047001401183d3004a18740da40238bf208544ee8d64800b0a742fc8d6902e201f46eb89dd001a383c1e980230736154c0028e1907e214440e58c271a6a00fc016871901221d340688026805b00fc2bb81710dce05bc15d81ed0e42376413d827d0db900164ee8e0f0aa6196402b8ffb0306060461380f10a66001401680cd0e960aec1d686e7033a34d202bc3d3073605c40d081cb1a6a15dc01285990cba196c013874b075a14c40f6816e804b1e643a680990b89006600c8b8e803f06ac10e8223156d006e0128211040e2bea007c06d0036003c1c8808102c2015c7ee86ed003e15a41af8133112217ac0e481d913ba02ac1a58e970fe2001400387b71de6016200fc0451e46004c835801f0e0a016c06b808b041a08445f6408b97fe088c5f2405780da0204022800f0c82015c200906a8103011400d800f00da0e44000821104460e3c040863504da04cc04d86bf19850206022835b0d92022a007c06d0006006c0228551012615a474b80090102029c0548f2301ae1c143ab84910116003c1458413040e356414a8d60815301b40b08000814f2ffc1038c0a810308741088081054e2fe2045c09501322482044c21d0475020610e82111a8901660af8401014e119200dc06d0112173c022800300b241ac00d8f770bd615742b280e0803701b4044804500b241ac00180e502b6057c28e8045072613443c28f7b0a1e09b431f81590266128c07086ab0035016600180e502b6057c28e808b1e9a02047bd8f5309a21e14355881d1cfa0162044c5cf008a0224009906b022e0224009804520d6133c2e781790152062c0e3408b8b9e045a044c06d0006023c02280eb0116173c036863f09a2120c287816502f21e7c044800120d60384355822301721a0c564815c81732afc55e8504811703bc02280b9158603ac07686830906266c04580890d4a1aac28281910b3e0202077c04501d601b40b285cf02f21e7c83540ed808a000405c82a907f503ae2e780450bd615942ae8f7703ae41ac070c0fd044610dc33f86831a3102e63b48223043a3342036c0b90b9e03842f580c11eee1cac1ca85650b9e01b4241801705161e1475585170bde0ad2072c3730f09038605c80e10d5a1ac41a380f881c302e47da83950f0a0c7413440d584da03b204dc09b0ed902e61468044813708440bb408d9a1a088c710407981361dc203bce370446346a039cb2704462b2a029c51908da144c077401380261b0c05a4033806a14540464013802600d41cc80450066014c630863f02a9014e0198013006a0e64029863f18c1014e0098035073200cc02283cd04da19ec6308fc10ac614346554033802600d41cc826d0266004c019404f823e01e2025ce870766159c1da853502860d02019c0350ef600cc029855080671c5407f8515006a047426a848f09061a94044857a8027015c0098035072600cc025804109aa120c3c28089064214542bd8e70809700cc02b8035009e1544022813f0095013e022803500ae15440258b190066055c10e8211017a3532025c04b043a08440be86831a89012e10c82071e3a35ca019c057002600d41c9804502be0584291845f08ba18f431990410096154474a834b0e0a00cc02786590a2201cc05c8eed02020264097895c80e7035479180770209013e07e821d01d5))) (q (ReplayFast.packedGroup 6 0xe2b480030bd6172c00689dd0a2a02ac1a5800b00d9000e00b80150c7a003422f80031d2a02ec00440178066098c00240098066002401d4015802a02ec05e8038802b00cc05f803480270114008c0150009003e006833f008900261e98040800f010c026801f005100060008272800b000403d4003800a01240018005800201f448440038d9a0fa448b40018002003c01e80130006008c0078001008a001426d85170012001c00b8072800f004c0118e570002011400780710006027473e800680130004022800f0026000c00c80730012004200cc00f0026000c01184db0a2e001400bc7f10a5d00260098003013e0022008c00d008a0d140a34009801a066c379400380120004022800f009e00f413680b5002207bc1c2800300aa16dc0f9846900c50046269902f03e6018a004c00904e20004007804e8013008c000804500120074008831d001e1cca008c0190022006c0274009801e008c0008045004a1d54038800d054a0a9c00483730106016c1148bf080130114000802300ba00f40128009004e00843cf85d503ee3f940398017014500860b28020804f008c69381c302c900960bc803c802f011c81680750f6d00260068023008a005c025800906e204940304009807a01140cc80b307ea030c1c780268003004c0004007a0d63c8c1f482e51dbd00060038001004604cc794826d0351001e00080451bae003482389dd004604cc0d0826d03960024003803103520e3c33d806f042231a462b80251689001e099806b00461a7c02f8301000e09b404784d1090e01441e1838f0119002603580370012001c011802b011e0c8c18e800500ce00bc351402b804601a40d4805900ca40e41454003800600aa00fc003003d01b6001806c80eb000c39f40738006033a013c003004d01c6001807880df000c838406b8006087a034c0030149019e001810880c7000c06f4061800640da02fc0030fe90176001816c80b3000c1154057800605ca02ac0030d01014e001852880a3000c098404f8006123a00cc003003101360018ac28097000c541404380061542020c0031b5100fe00186b8807b000c1a0403b800636b201cc0031b5500d60018b868067000c5b6403180060c9a000c00f0006064c01180e30006008c34f804513ba000419587210d76145c3828ffd0075000600180450a523b0c10f80370002000c10e841280472764001800106720112010c0030361007600183928037000c2888551003e2b0c0624017800608a4039401180060cd2006c003000100162e180038182000c0078017006a000c00787268007011400880030042008c00286b5201a003419980c9062e269401940058022001400140118062006a001c045007200441a4800300461072008c01d00220d1c053401d804600e42708733068e040c356805b003a049c33f8069015900e60118035007200c401e816b029d00f60088031014d00e600780350d5a018c7a987268067008c02a80e68047008c022402f8cea1102011c023005e0d24018c0d5018100be179801a80470d1c00dc071002f005c1f480350122008c382801b121e0044043802f1212114c1b4900e805f00d4487850709723d04475805900cd008e01a801b0022034c043805b007a0bb4074401b806a004400d82e90e0a035c02d8011006a03a200dc3e90d9a215200bc011024d002e00580330016173c06580170cc617aa00bc035001602ac32b8007043e043c19a400b8196002c0098272801700d45a084cf00261544294809304ee087c004800b0d3e02ac02f8017066e058a00bc00b006a14a434f8551043e0024055805f0026032c115837d026d002e01a801307d2154413b8b4100ea002c1a6808906f2052c0b9400b806a154410f8009019608ac735801307d2001c00d852900c21454267800b0a3219d4057803f005e0d4c3708ea101120b540a6813a8027003c00987570a2600d426d80530681004e00b802300263a5c003800f005b00d428a80568047004c00b8183005a008a017c1ef038d008e28a8013001600d400785c3004601b426781ee805b00d4136800f0a51008e01a841e802f00d400780330681004e01a81c5001e00d4186801302c2057c29a8533008a00d424783410d020e3c297802f004e01e402780cf008209b403f906b05da008c1fa40138a66004c2b88e81008a00d42478681005e0f34136804a80273a0429a8533008a00d41a086810a5e033c009802f00823a140fe8363002e17bc3898035004600b2017c0350682011405a83850057184430e80768047133c2af4011804600ac0188011005e00d433280f506920c3c0b48282806300bc015802314da00247e380308023008c07a8063004603d40158665005e02a407984d7006219d473086df002207ac0228039062609bc0814039882a2b72018c0f50d5a3de4189826f0e6500be01180f50056008c01a84d700621c447fa8043031619943568045082a09bc130819d005e014404a81b68063008c01880f5069100c601580230e06135c021818b00722cc4028806b023201bc72b838b00620fd402e40318056008c381803909ae010c0c58b3100d6046411680390056008c381806b00622cdc08c8115030e0132037c02304de00e2035c02304de0e440dd40398056008c38180f5008a098401c4043804603d4031403985de046435682d08057) (q (ReplayFast.packedGroup 1 0xcfc002400180020044004400d8a1e00fa005c5150013011400780048007003400180130001000e02b800300a60214016800c8007015c0018f7b0085) (ReplayFast.packedGroup 0 0x1140008003080e0012000c0010016003402940058002002c00340038006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23353 : (runProg 6 (evenMask 217) (s23353,get4 s23353 0) p23353).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6704 := (m.poolC false [54, 57] [46] 0 1 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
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
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h6 h8 h16 h26 h63 h64 h72 h78 h86 h87 h90 h92 h102 h126 h127
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u70 := (R u6 Z247 6)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s23353 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4326 u86 86),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1094 u87 87),(R Z5521 u87 87),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u109 Z1931 109),Z7219,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R Z2837 u87 87) u127 127),(R Z7737 u92 92),(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4973 u87 87),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1267,(R Z5989 u92 92),Z1267,Z1267⟩,⟨Z2201,(R Z7345 u16 16),Z2201,Z2201⟩,Z3067⟩,⟨⟨Z559,(R Z5142 u78 78),Z559,Z559⟩,⟨Z1471,Z6472,Z1471,Z1471⟩,⟨(R u109 Z2326 109),Z7454,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3454⟩,⟨⟨(R (R Z930 u86 86) u90 90),(R (R Z5332 u87 87) u102 102),(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,⟨Z1626,(R Z6845 u92 92),Z1626,Z1626⟩,⟨(R u113 Z2604 113),Z7619,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3735⟩⟩,⟨⟨⟨Z35,(R Z4376 u87 87),Z35,Z35⟩,⟨(R u6 Z1111 6),(R Z5554 u87 87),(R u6 Z1111 6),(R u6 Z1111 6)⟩,⟨Z2032,(R Z7248 u92 92),Z2032,Z2032⟩,⟨Z2853,Z7772,Z2853,Z2853⟩⟩,⟨⟨(R u8 Z309 8),(R Z5067 u78 78),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u26 Z1316 26),Z6218,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u107 Z2233 107),(R Z7379 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u109 Z3150 109)⟩,⟨⟨(R Z614 u92 92),(R (R Z5167 u78 78) u102 102),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1507,Z6569,Z1507,Z1507⟩,⟨(R (R Z2457 u16 16) u47 47),Z7489,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,Z3519⟩,⟨⟨Z989,Z5409,Z989,Z989⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7059 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2662,(R Z7648 u92 92),Z2662,Z2662⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4904 u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1161,Z5744,Z1161,Z1161⟩,⟨(R u8 Z2058 8),(R Z7293 u16 16),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2882,Z7834,Z2882,Z2882⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R (R Z5090 u78 78) u86 86),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1365,Z6314,Z1365,Z1365⟩,⟨(R u43 Z2251 43),Z7414,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u63 (R Z3237 u47 47) 63)⟩,⟨⟨Z724,(R (R Z5208 u86 86) u87 87),Z724,Z724⟩,⟨(R u26 Z1531 26),Z6758,(R u26 Z1531 26),(R u26 Z1531 26)⟩,⟨(R u113 Z2514 113),Z7536,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3595⟩,⟨⟨Z1005,(R Z5449 u86 86),Z1005,Z1005⟩,⟨Z1807,Z7138,Z1807,Z1807⟩,⟨(R u49 Z2682 49),Z7675,(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R Z4064 u86 86)⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z4944 u102 102),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u8 Z1213 8),(R Z5792 u102 102),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R Z2096 u102 102),(R Z7320 u16 16),(R Z2096 u102 102),(R Z2096 u102 102)⟩,(R u126 Z2978 126)⟩,⟨⟨(R Z507 u78 78),(R (R Z5109 u78 78) u87 87),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1419,Z6406,Z1419,Z1419⟩,⟨(R u45 Z2308 45),(R Z7434 u92 92),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3339⟩,⟨⟨Z822,(R Z5232 u87 87),Z822,Z822⟩,⟨(R u63 Z1585 63),Z6806,(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R u113 Z2551 113),(R Z7588 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3670⟩,⟨⟨(R Z1037 u92 92),(R (R Z5473 u86 86) u102 102),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1873,(R Z7184 u16 16),Z1873,Z1873⟩,⟨(R Z2755 u62 62),Z7700,(R Z2755 u62 62),(R Z2755 u62 62)⟩,(R (R Z4158 u78 78) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4334 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1099,(R Z5527 u87 87),Z1099,Z1099⟩,⟨Z1955,(R Z7228 u92 92),Z1955,Z1955⟩,⟨Z2841,(R Z7743 u92 92),Z2841,Z2841⟩⟩,⟨⟨(R u65 Z237 65),(R Z5013 u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1302 u90 90),Z6008,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2206,(R (R Z7354 u16 16) u92 92),Z2206,Z2206⟩,Z3092⟩,⟨⟨(R Z587 u16 16),(R Z5148 u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1489,Z6488,Z1489,Z1489⟩,⟨(R u45 Z2331 45),Z7458,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3462⟩,⟨⟨Z936,(R Z5355 u102 102),Z936,Z936⟩,⟨(R Z1646 u16 16),Z6851,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2614 113),(R Z7633 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z4402 u87 87),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u6 Z1115 6),(R (R Z5562 u87 87) u102 102),(R u6 Z1115 6),(R u6 Z1115 6)⟩,⟨Z2046,(R Z7254 u92 92),Z2046,Z2046⟩,⟨(R u64 Z2857 64),Z7778,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z5073 u78 78) u86 86),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u26 Z1320 26),(R Z6242 u16 16),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u107 Z2238 107),(R Z7388 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u126 Z3193 126)⟩,⟨⟨Z618,(R Z5178 u78 78),Z618,Z618⟩,⟨Z1514,Z6588,Z1514,Z1514⟩,⟨(R Z2484 u128 128),Z7503,(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3566⟩,⟨⟨Z993,(R (R Z5421 u86 86) u87 87),Z993,Z993⟩,⟨Z1754,Z7078,Z1754,Z1754⟩,⟨Z2666,Z7653,Z2666,Z2666⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4909 u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1165,Z5756,Z1165,Z1165⟩,⟨(R u8 Z2062 8),(R (R Z7297 u16 16) u92 92),(R u8 Z2062 8),(R u8 Z2062 8)⟩,(R Z2890 u128 128)⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5094 u78 78) u86 86) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1397,Z6332,Z1397,Z1397⟩,⟨(R u107 Z2271 107),Z7419,(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u64 (R u63 Z3272 63) 64)⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R Z5213 u86 86),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨(R (R (R Z1566 u78 78) u86 86) u90 90),(R Z6770 u16 16),(R (R (R Z1566 u78 78) u86 86) u90 90),(R (R (R Z1566 u78 78) u86 86) u90 90)⟩,⟨(R u113 Z2519 113),Z7570,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3620⟩,⟨⟨Z1009,(R (R Z5456 u86 86) u102 102),Z1009,Z1009⟩,⟨(R u107 Z1827 107),Z7142,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2708 113),Z7680,(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R (R Z4130 u78 78) u86 86)⟩⟩,⟨⟨⟨Z177,(R Z4955 u86 86),Z177,Z177⟩,⟨Z1219,Z5807,Z1219,Z1219⟩,⟨(R (R Z2101 u72 72) u102 102),(R Z7325 u16 16),(R (R Z2101 u72 72) u102 102),(R (R Z2101 u72 72) u102 102)⟩,(R Z2996 u90 90)⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R Z5127 u78 78),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u26 Z1425 26),Z6422,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u109 Z2313 109),Z7440,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3392⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z5270,(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1589,Z6812,Z1589,Z1589⟩,⟨(R u113 Z2555 113),(R Z7593 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3688⟩,⟨⟨Z1042,(R (R Z5481 u86 86) u102 102),Z1042,Z1042⟩,⟨Z1879,Z7191,Z1879,Z1879⟩,⟨(R u126 Z2771 126),Z7705,(R u126 Z2771 126),(R u126 Z2771 126)⟩,(R Z4174 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4346 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u6 Z1103 6),(R Z5538 u87 87),(R u6 Z1103 6),(R u6 Z1103 6)⟩,⟨Z2006,Z7234,Z2006,Z2006⟩,⟨(R u64 Z2845 64),(R Z7757 u92 92),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u8 (R u6 Z251 6) 8),Z5044,(R u8 (R u6 Z251 6) 8),(R u8 (R u6 Z251 6) 8)⟩,⟨(R u26 Z1308 26),(R Z6132 u92 92),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u43 Z2224 43),(R (R Z7360 u16 16) u92 92),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R Z3102 u92 92)⟩,⟨⟨(R Z591 u16 16),(R Z5153 u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1494,Z6526,Z1494,Z1494⟩,⟨(R u45 Z2338 45),Z7472,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3467⟩,⟨⟨Z960,Z5385,Z960,Z960⟩,⟨Z1665,Z6863,Z1665,Z1665⟩,⟨Z2628,Z7638,Z2628,Z2628⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4538,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1152,(R Z5572 u87 87),Z1152,Z1152⟩,⟨Z2050,Z7263,Z2050,Z2050⟩,⟨Z2867,Z7787,Z2867,Z2867⟩⟩,⟨⟨(R u8 (R u6 Z354 6) 8),(R Z5078 u78 78),(R u8 (R u6 Z354 6) 8),(R u8 (R u6 Z354 6) 8)⟩,⟨(R u26 Z1324 26),(R Z6264 u16 16),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2242,Z7399,Z2242,Z2242⟩,(R u126 Z3204 126)⟩,⟨⟨(R u109 Z657 109),(R Z5184 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1519,Z6620,Z1519,Z1519⟩,⟨(R u49 Z2505 49),(R Z7522 u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3574⟩,⟨⟨Z997,(R (R Z5426 u86 86) u87 87),Z997,Z997⟩,⟨Z1772,Z7098,Z1772,Z1772⟩,⟨Z2671,Z7657,Z2671,Z2671⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4913 u78 78) u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1171,Z5769,Z1171,Z1171⟩,⟨Z2066,(R Z7302 u16 16),Z2066,Z2066⟩,(R u113 Z2928 113)⟩,⟨⟨(R u26 Z469 26),(R (R Z5098 u78 78) u86 86),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R Z1408 u92 92),Z6342,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2275 107),(R Z7424 u92 92),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u64 Z3283 64)⟩,⟨⟨Z772,(R Z5217 u86 86),Z772,Z772⟩,⟨Z1575,Z6781,Z1575,Z1575⟩,⟨(R u49 Z2524 49),Z7574,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3641⟩,⟨⟨Z1021,(R Z5460 u86 86),Z1021,Z1021⟩,⟨Z1841,(R Z7174 u16 16),Z1841,Z1841⟩,⟨(R u113 Z2718 113),(R Z7689 u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩,(R Z4142 u78 78)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z4959 u86 86),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R (R (R Z1250 u72 72) u86 86) u87 87),(R Z5832 u102 102),(R (R (R Z1250 u72 72) u86 86) u87 87),(R (R (R Z1250 u72 72) u86 86) u87 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7333 u16 16) u92 92),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u107 Z3028 107)⟩,⟨⟨(R u43 Z531 43),(R Z5132 u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u26 Z1429 26),Z6444,(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u109 Z2317 109),(R Z7445 u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3432⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5293,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1599,(R Z6829 u92 92),Z1599,Z1599⟩,⟨Z2574,Z7599,Z2574,Z2574⟩,Z3712⟩,⟨⟨Z1064,(R (R Z5485 u86 86) u102 102),Z1064,Z1064⟩,⟨Z1886,Z7198,Z1886,Z1886⟩,⟨(R u63 Z2792 63),Z7723,(R u63 Z2792 63),(R u63 Z2792 63)⟩,(R Z4193 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4351 u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u6 Z1107 6),(R Z5548 u87 87),(R u6 Z1107 6),(R u6 Z1107 6)⟩,⟨(R Z2021 u47 47),Z7239,(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R u64 Z2849 64),(R Z7764 u92 92),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u8 (R u6 Z263 6) 8),(R Z5061 u78 78),(R u8 (R u6 Z263 6) 8),(R u8 (R u6 Z263 6) 8)⟩,⟨(R u26 Z1312 26),Z6176,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u107 Z2228 107),(R Z7367 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u63 (R u45 Z3121 45) 63)⟩,⟨⟨Z602,(R Z5161 u78 78),Z602,Z602⟩,⟨Z1500,(R Z6552 u92 92),Z1500,Z1500⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7481,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3500⟩,⟨⟨(R Z983 u87 87),Z5399,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R (R Z1677 u92 92) u128 128),Z6872,(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨Z2652,(R Z7643 u92 92),Z2652,Z2652⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4580,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1157,(R Z5578 u87 87),Z1157,Z1157⟩,⟨Z2054,Z7284,Z2054,Z2054⟩,⟨Z2873,Z7792,Z2873,Z2873⟩⟩,⟨⟨(R u8 Z360 8),(R Z5083 u78 78),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u26 Z1330 26),Z6304,(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨(R u43 Z2246 43),Z7407,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R (R u126 Z3208 126) u128 128)⟩,⟨⟨(R u109 Z664 109),Z5197,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u26 Z1524 26),Z6704,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u113 Z2510 113),Z7532,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3582⟩,⟨⟨Z1001,(R Z5444 u86 86),Z1001,Z1001⟩,⟨Z1781,Z7119,Z1781,Z1781⟩,⟨Z2676,Z7665,Z2676,Z2676⟩,Z3883⟩⟩,⟨⟨⟨Z141,(R Z4918 u78 78),Z141,Z141⟩,⟨Z1206,Z5780,Z1206,Z1206⟩,⟨Z2080,(R (R Z7310 u16 16) u92 92),Z2080,Z2080⟩,Z2946⟩,⟨⟨(R u26 Z478 26),(R (R Z5105 u78 78) u87 87),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u26 Z1414 26),Z6356,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u45 Z2298 45),Z7429,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3319⟩,⟨⟨Z776,(R Z5224 u87 87),Z776,Z776⟩,⟨(R u63 Z1579 63),Z6789,(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u49 Z2530 49),Z7579,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3654⟩,⟨⟨Z1028,(R Z5467 u86 86),Z1028,Z1028⟩,⟨Z1861,(R (R Z7178 u16 16) u92 92),Z1861,Z1861⟩,⟨(R u113 Z2726 113),(R Z7693 u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩,(R Z4150 u78 78)⟩⟩,⟨⟨⟨(R Z192 u72 72),(R Z4963 u86 86),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u26 Z1255 26),Z5972,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2176,(R Z7339 u16 16),Z2176,Z2176⟩,(R u107 Z3045 107)⟩,⟨⟨(R u107 Z551 107),(R Z5138 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1438,(R Z6456 u92 92),Z1438,Z1438⟩,⟨(R u109 Z2322 109),(R Z7449 u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3437⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5319 u86 86) u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1621 u127 127),(R Z6839 u92 92),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u49 Z2588 49),Z7603,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3719⟩,⟨⟨(R (R Z1089 u86 86) u87 87),(R Z5496 u86 86),(R (R Z1089 u86 86) u87 87),(R (R Z1089 u86 86) u87 87)⟩,⟨Z1890,Z7215,Z1890,Z1890⟩,⟨Z2810,Z7728,Z2810,Z2810⟩,Z4270⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4328 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1096,(R Z5523 u87 87),Z1096,Z1096⟩,⟨(R Z1939 u102 102),Z7223,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R (R Z2838 u87 87) u127 127),(R Z7738 u92 92),(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4974 u87 87),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1292,(R Z5992 u92 92),Z1292,Z1292⟩,⟨Z2202,(R Z7349 u16 16),Z2202,Z2202⟩,(R u64 Z3070 64)⟩,⟨⟨Z565,(R Z5143 u78 78),Z565,Z565⟩,⟨Z1477,Z6476,Z1477,Z1477⟩,⟨(R u109 Z2327 109),Z7455,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3456⟩,⟨⟨(R (R Z931 u86 86) u90 90),(R Z5335 u87 87),(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨Z1630,Z6848,Z1630,Z1630⟩,⟨(R u113 Z2605 113),Z7623,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3737⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z4378 u87 87),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u6 Z1112 6),(R Z5556 u87 87),(R u6 Z1112 6),(R u6 Z1112 6)⟩,⟨Z2041,(R Z7249 u92 92),Z2041,Z2041⟩,⟨(R u64 Z2854 64),Z7773,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u8 Z310 8),(R Z5068 u78 78),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u26 Z1317 26),Z6220,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u107 Z2234 107),(R Z7381 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u109 Z3151 109)⟩,⟨⟨(R Z615 u92 92),(R (R Z5168 u78 78) u102 102),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1509,Z6572,Z1509,Z1509⟩,⟨Z2476,(R Z7491 u92 92),Z2476,Z2476⟩,Z3536⟩,⟨⟨Z990,Z5412,Z990,Z990⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7070,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2663,(R Z7649 u92 92),Z2663,Z2663⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4905 u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1162,Z5747,Z1162,Z1162⟩,⟨(R u8 Z2059 8),(R Z7294 u16 16),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2885,Z7837,Z2885,Z2885⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z5091 u78 78) u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1371,Z6316,Z1371,Z1371⟩,⟨(R u43 Z2252 43),Z7415,(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u64 (R u63 Z3269 63) 64)⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R Z5210 u86 86),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1533,(R Z6764 u16 16),Z1533,Z1533⟩,⟨(R u113 Z2515 113),Z7567,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3613⟩,⟨⟨Z1006,(R Z5450 u86 86),Z1006,Z1006⟩,⟨(R u107 Z1815 107),Z7139,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2688 49),Z7676,(R u49 Z2688 49),(R u49 Z2688 49)⟩,(R Z4066 u87 87)⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4946,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u8 Z1215 8),(R Z5793 u102 102),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R (R Z2097 u72 72) u102 102),(R Z7321 u16 16),(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,(R u126 Z2983 126)⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R (R Z5110 u78 78) u87 87),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨Z1421,(R Z6410 u92 92),Z1421,Z1421⟩,⟨(R u45 Z2310 45),Z7435,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3351⟩,⟨⟨(R (R Z824 u72 72) u78 78),Z5247,(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z1586,Z6807,Z1586,Z1586⟩,⟨(R u113 Z2552 113),(R Z7589 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3680⟩,⟨⟨(R Z1039 u92 92),(R Z5475 u86 86),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1874,(R Z7186 u16 16),Z1874,Z1874⟩,⟨Z2757,Z7701,Z2757,Z2757⟩,(R (R Z4160 u78 78) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4336 u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1100,(R Z5529 u87 87),Z1100,Z1100⟩,⟨(R u6 Z1956 6),Z7229,(R u6 Z1956 6),(R u6 Z1956 6)⟩,⟨(R u64 Z2842 64),(R Z7744 u92 92),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u65 Z239 65),Z5015,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1304 u90 90),Z6012,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2212 43),(R (R Z7355 u16 16) u92 92),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z3099 u128 128)⟩,⟨⟨(R Z588 u16 16),(R (R Z5149 u78 78) u102 102),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1490,(R Z6494 u92 92),Z1490,Z1490⟩,⟨(R u45 Z2333 45),Z7459,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3463⟩,⟨⟨Z941,Z5377,Z941,Z941⟩,⟨Z1653,Z6852,Z1653,Z1653⟩,⟨(R u113 Z2616 113),Z7634,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4494,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1149,(R (R Z5563 u87 87) u102 102),Z1149,Z1149⟩,⟨Z2047,(R Z7255 u92 92),Z2047,Z2047⟩,⟨(R u64 Z2858 64),Z7782,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R (R Z5074 u78 78) u87 87),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨(R u26 Z1321 26),(R Z6252 u16 16),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u107 Z2239 107),(R Z7390 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u45 Z622 45),(R Z5179 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1515,Z6592,Z1515,Z1515⟩,⟨(R Z2485 u128 128),Z7507,(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3569⟩,⟨⟨Z994,(R (R (R Z5423 u86 86) u87 87) u102 102),Z994,Z994⟩,⟨Z1755,Z7086,Z1755,Z1755⟩,⟨Z2667,Z7654,Z2667,Z2667⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4910 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1166,Z5757,Z1166,Z1166⟩,⟨Z2063,(R Z7298 u16 16),Z2063,Z2063⟩,(R Z2891 u128 128)⟩,⟨⟨(R u65 Z446 65),(R (R Z5095 u78 78) u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1400,Z6334,Z1400,Z1400⟩,⟨(R u107 Z2272 107),Z7420,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u64 (R u63 Z3273 63) 64)⟩,⟨⟨Z758,(R (R Z5214 u86 86) u102 102),Z758,Z758⟩,⟨Z1572,(R Z6773 u16 16),Z1572,Z1572⟩,⟨(R u113 Z2521 113),Z7571,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3632⟩,⟨⟨Z1016,(R Z5457 u86 86),Z1016,Z1016⟩,⟨(R u107 Z1828 107),Z7145,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2712 113),Z7682,(R u113 Z2712 113),(R u113 Z2712 113)⟩,(R (R Z4132 u78 78) u86 86)⟩⟩,⟨⟨⟨Z181,(R Z4956 u86 86),Z181,Z181⟩,⟨Z1223,(R Z5818 u102 102),Z1223,Z1223⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7327 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2999⟩,⟨⟨Z512,(R Z5128 u78 78),Z512,Z512⟩,⟨(R u26 Z1426 26),Z6430,(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u109 Z2314 109),Z7441,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3395⟩,⟨⟨(R (R Z829 u72 72) u78 78),Z5278,(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨(R u63 Z1590 63),(R Z6819 u92 92),(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨(R u113 Z2556 113),(R Z7595 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3707⟩,⟨⟨Z1044,(R (R Z5482 u86 86) u102 102),Z1044,Z1044⟩,⟨Z1882,(R Z7192 u92 92),Z1882,Z1882⟩,⟨(R (R Z2783 u86 86) u102 102),Z7707,(R (R Z2783 u86 86) u102 102),(R (R Z2783 u86 86) u102 102)⟩,(R Z4176 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4348 u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1104,(R Z5539 u87 87),Z1104,Z1104⟩,⟨Z2012,Z7235,Z2012,Z2012⟩,⟨Z2846,(R Z7759 u92 92),Z2846,Z2846⟩⟩,⟨⟨(R u8 (R u6 Z258 6) 8),(R Z5057 u78 78),(R u8 (R u6 Z258 6) 8),(R u8 (R u6 Z258 6) 8)⟩,⟨(R u26 Z1309 26),Z6140,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R (R u43 Z2225 43) u47 47),(R Z7364 u16 16),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,(R (R Z3103 u92 92) u128 128)⟩,⟨⟨Z592,(R Z5154 u78 78),Z592,Z592⟩,⟨Z1497,(R Z6534 u92 92),Z1497,Z1497⟩,⟨(R u109 Z2356 109),Z7475,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3488⟩,⟨⟨Z970,Z5387,Z970,Z970⟩,⟨(R (R Z1673 u92 92) u128 128),Z6869,(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨Z2648,Z7639,Z2648,Z2648⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4558 u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1154,(R Z5573 u87 87),Z1154,Z1154⟩,⟨Z2051,Z7268,Z2051,Z2051⟩,⟨Z2869,Z7788,Z2869,Z2869⟩⟩,⟨⟨(R u8 (R u6 Z356 6) 8),(R Z5079 u78 78),(R u8 (R u6 Z356 6) 8),(R u8 (R u6 Z356 6) 8)⟩,⟨(R u26 Z1325 26),Z6296,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u43 Z2243 43),(R Z7401 u92 92),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R (R u126 Z3205 126) u128 128)⟩,⟨⟨(R u109 Z659 109),(R Z5187 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u26 Z1520 26),Z6624,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u113 Z2506 113),(R Z7526 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3575⟩,⟨⟨Z998,(R (R Z5427 u86 86) u87 87),Z998,Z998⟩,⟨(R Z1778 u102 102),(R Z7108 u92 92),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2672,Z7658,Z2672,Z2672⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4915 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1201,Z5770,Z1201,Z1201⟩,⟨(R u8 Z2067 8),(R Z7303 u16 16),(R u8 Z2067 8),(R u8 Z2067 8)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u26 Z471 26),(R (R Z5099 u78 78) u86 86),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R Z1409 u92 92),Z6344,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2276 107),Z7425,(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u64 Z3284 64)⟩,⟨⟨Z773,(R Z5218 u86 86),Z773,Z773⟩,⟨(R u63 Z1576 63),Z6782,(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u49 Z2525 49),Z7575,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3645⟩,⟨⟨Z1022,(R Z5461 u86 86),Z1022,Z1022⟩,⟨Z1853,(R Z7175 u16 16),Z1853,Z1853⟩,⟨(R u113 Z2719 113),(R Z7690 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R Z4144 u78 78)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z4960 u86 86),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R (R (R Z1251 u72 72) u86 86) u87 87),Z5843,(R (R (R Z1251 u72 72) u86 86) u87 87),(R (R (R Z1251 u72 72) u86 86) u87 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7334 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u107 Z3033 107)⟩,⟨⟨(R u107 Z545 107),(R Z5133 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1430,Z6450,Z1430,Z1430⟩,⟨(R u109 Z2319 109),(R Z7446 u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3433⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5294,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1601,Z6830,Z1601,Z1601⟩,⟨Z2575,Z7600,Z2575,Z2575⟩,Z3713⟩,⟨⟨Z1065,(R Z5489 u86 86),Z1065,Z1065⟩,⟨Z1887,Z7199,Z1887,Z1887⟩,⟨(R u63 Z2795 63),Z7724,(R u63 Z2795 63),(R u63 Z2795 63)⟩,(R Z4194 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4357 u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1108,(R (R Z5551 u87 87) u102 102),Z1108,Z1108⟩,⟨(R Z2022 u47 47),Z7240,(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨Z2850,(R Z7766 u92 92),Z2850,Z2850⟩⟩,⟨⟨(R u6 Z267 6),(R Z5062 u78 78),(R u6 Z267 6),(R u6 Z267 6)⟩,⟨(R u26 Z1313 26),Z6182,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u107 Z2229 107),(R Z7368 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨Z604,(R Z5162 u78 78),Z604,Z604⟩,⟨Z1501,(R Z6554 u92 92),Z1501,Z1501⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7483,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3501⟩,⟨⟨(R Z984 u87 87),Z5404,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7043 u92 92),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2659,(R Z7644 u92 92),Z2659,Z2659⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4632 u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1158,(R Z5581 u87 87),Z1158,Z1158⟩,⟨Z2055,Z7285,Z2055,Z2055⟩,⟨Z2876,Z7810,Z2876,Z2876⟩⟩,⟨⟨(R u8 (R u6 Z365 6) 8),(R Z5084 u78 78),(R u8 (R u6 Z365 6) 8),(R u8 (R u6 Z365 6) 8)⟩,⟨Z1360,Z6306,Z1360,Z1360⟩,⟨(R u43 Z2247 43),Z7411,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u126 Z3209 126)⟩,⟨⟨(R Z665 u78 78),Z5203,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u26 Z1525 26),Z6739,(R u26 Z1525 26),(R u26 Z1525 26)⟩,⟨(R u113 Z2511 113),Z7533,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3589⟩,⟨⟨Z1002,(R Z5445 u86 86),Z1002,Z1002⟩,⟨(R Z1782 u102 102),Z7126,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2677,Z7669,Z2677,Z2677⟩,Z3884⟩⟩,⟨⟨⟨(R u8 Z146 8),(R Z4922 u86 86),(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R u8 Z1207 8),Z5783,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2081,(R Z7311 u16 16),Z2081,Z2081⟩,(R u26 Z2950 26)⟩,⟨⟨Z489,(R (R Z5106 u78 78) u87 87),Z489,Z489⟩,⟨(R u26 Z1415 26),(R Z6364 u92 92),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u45 Z2299 45),Z7430,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3322⟩,⟨⟨Z809,(R Z5225 u87 87),Z809,Z809⟩,⟨(R u63 Z1581 63),Z6797,(R u63 Z1581 63),(R u63 Z1581 63)⟩,⟨(R u49 Z2532 49),Z7580,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3656⟩,⟨⟨Z1031,(R Z5468 u86 86),Z1031,Z1031⟩,⟨Z1862,(R Z7179 u16 16),Z1862,Z1862⟩,⟨Z2731,(R Z7694 u92 92),Z2731,Z2731⟩,(R Z4152 u78 78)⟩⟩,⟨⟨⟨(R Z193 u72 72),(R Z4967 u87 87),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u26 Z1257 26),Z5978,(R u26 Z1257 26),(R u26 Z1257 26)⟩,⟨Z2177,(R Z7341 u16 16),Z2177,Z2177⟩,Z3052⟩,⟨⟨(R u107 Z556 107),(R Z5139 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1466,Z6458,Z1466,Z1466⟩,⟨(R u109 Z2323 109),(R Z7450 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3439⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5328 u87 87),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1622 u87 87) u127 127),(R Z6840 u92 92),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u49 Z2591 49),Z7608,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3721⟩,⟨⟨(R (R Z1090 u86 86) u87 87),(R Z5499 u86 86),(R (R Z1090 u86 86) u87 87),(R (R Z1090 u86 86) u87 87)⟩,⟨(R u45 Z1892 45),Z7216,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2816,(R Z7733 u92 92),Z2816,Z2816⟩,Z4300⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4330 u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1097,(R (R Z5524 u87 87) u102 102),Z1097,Z1097⟩,⟨Z1944,Z7225,Z1944,Z1944⟩,⟨(R (R Z2839 u87 87) u127 127),(R Z7739 u92 92),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4975 u87 87),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1293,Z5994,Z1293,Z1293⟩,⟨Z2203,(R Z7351 u16 16),Z2203,Z2203⟩,Z3076⟩,⟨⟨Z579,(R Z5144 u78 78),Z579,Z579⟩,⟨Z1487,Z6484,Z1487,Z1487⟩,⟨(R u109 Z2328 109),Z7456,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3458⟩,⟨⟨(R Z932 u86 86),(R Z5337 u87 87),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u64 Z1632 64),Z6849,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u113 Z2612 113),Z7625,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4382 u87 87),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1113,(R (R Z5559 u87 87) u102 102),Z1113,Z1113⟩,⟨Z2043,(R Z7250 u92 92),Z2043,Z2043⟩,⟨(R u64 Z2855 64),Z7774,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z320,(R Z5069 u78 78),Z320,Z320⟩,⟨(R u26 Z1318 26),(R Z6234 u16 16),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u107 Z2236 107),(R Z7384 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u126 Z3189 126)⟩,⟨⟨(R Z616 u92 92),(R (R Z5169 u78 78) u102 102),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1510,Z6584,Z1510,Z1510⟩,⟨Z2479,Z7492,Z2479,Z2479⟩,Z3545⟩,⟨⟨Z991,(R (R Z5419 u86 86) u87 87),Z991,Z991⟩,⟨Z1731,Z7071,Z1731,Z1731⟩,⟨Z2664,(R Z7650 u92 92),Z2664,Z2664⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4906 u78 78) u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1163,(R Z5753 u102 102),Z1163,Z1163⟩,⟨Z2060,(R Z7295 u16 16),Z2060,Z2060⟩,⟨(R Z2887 u128 128),Z7843,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z429,(R (R Z5092 u78 78) u86 86),Z429,Z429⟩,⟨Z1383,Z6320,Z1383,Z1383⟩,⟨(R u107 Z2269 107),Z7417,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u64 (R u63 Z3270 63) 64)⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R Z5211 u86 86),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u26 Z1536 26),(R Z6766 u16 16),(R u26 Z1536 26),(R u26 Z1536 26)⟩,⟨(R u113 Z2517 113),(R Z7568 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3614⟩,⟨⟨Z1007,(R Z5451 u86 86),Z1007,Z1007⟩,⟨(R u107 Z1818 107),Z7140,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2694 49),Z7678,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z4078⟩⟩,⟨⟨⟨Z161,(R (R Z4952 u86 86) u87 87),Z161,Z161⟩,⟨(R u8 Z1217 8),Z5797,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R (R Z2098 u72 72) u102 102),(R (R Z7322 u16 16) u92 92),(R (R Z2098 u72 72) u102 102),(R (R Z2098 u72 72) u102 102)⟩,(R u126 Z2984 126)⟩,⟨⟨(R Z509 u90 90),(R (R Z5111 u78 78) u87 87),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1423,Z6414,Z1423,Z1423⟩,⟨(R u45 Z2311 45),Z7436,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3357⟩,⟨⟨(R (R Z825 u72 72) u78 78),Z5258,(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨(R u63 Z1587 63),(R Z6808 u92 92),(R u63 Z1587 63),(R u63 Z1587 63)⟩,⟨(R u113 Z2553 113),(R Z7590 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3683⟩,⟨⟨(R Z1040 u92 92),(R Z5476 u86 86),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1875,Z7189,Z1875,Z1875⟩,⟨(R Z2759 u62 62),Z7702,(R Z2759 u62 62),(R Z2759 u62 62)⟩,(R Z4170 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4338 u86 86) u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u6 Z1101 6),(R Z5532 u87 87),(R u6 Z1101 6),(R u6 Z1101 6)⟩,⟨(R u6 Z1959 6),Z7230,(R u6 Z1959 6),(R u6 Z1959 6)⟩,⟨Z2843,(R Z7746 u92 92),Z2843,Z2843⟩⟩,⟨⟨(R Z244 u70 70),(R Z5030 u102 102),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R Z1305 u90 90),Z6112,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u43 Z2214 43),(R (R Z7357 u16 16) u92 92),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R (R Z3100 u92 92) u128 128)⟩,⟨⟨Z589,(R Z5151 u78 78),Z589,Z589⟩,⟨Z1491,Z6518,Z1491,Z1491⟩,⟨(R u45 Z2334 45),Z7464,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3464⟩,⟨⟨Z958,Z5379,Z958,Z958⟩,⟨Z1654,Z6853,Z1654,Z1654⟩,⟨(R u113 Z2617 113),Z7635,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4518,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1150,(R Z5566 u87 87),Z1150,Z1150⟩,⟨Z2048,Z7257,Z2048,Z2048⟩,⟨Z2859,Z7783,Z2859,Z2859⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R Z5076 u78 78),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨(R u26 Z1322 26),(R (R Z6253 u16 16) u92 92),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u107 Z2240 107),(R Z7392 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u45 Z628 45),(R Z5180 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1516,Z6608,Z1516,Z1516⟩,⟨(R Z2486 u128 128),(R Z7512 u92 92),(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3570⟩,⟨⟨Z995,(R (R Z5424 u86 86) u87 87),Z995,Z995⟩,⟨Z1756,Z7095,Z1756,Z1756⟩,⟨Z2669,Z7655,Z2669,Z2669⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4911 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1167,(R Z5764 u102 102),Z1167,Z1167⟩,⟨(R u8 Z2064 8),(R Z7299 u16 16),(R u8 Z2064 8),(R u8 Z2064 8)⟩,(R Z2892 u128 128)⟩,⟨⟨(R u65 Z449 65),(R (R Z5096 u78 78) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1401,Z6336,Z1401,Z1401⟩,⟨(R u107 Z2273 107),Z7421,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u64 (R u63 Z3274 63) 64)⟩,⟨⟨Z762,(R Z5215 u86 86),Z762,Z762⟩,⟨Z1573,(R Z6774 u16 16),Z1573,Z1573⟩,⟨Z2522,Z7572,Z2522,Z2522⟩,Z3633⟩,⟨⟨Z1018,(R Z5458 u86 86),Z1018,Z1018⟩,⟨Z1833,Z7150,Z1833,Z1833⟩,⟨(R u113 Z2713 113),Z7683,(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R (R Z4134 u78 78) u87 87)⟩⟩,⟨⟨⟨Z182,(R Z4957 u86 86),Z182,Z182⟩,⟨Z1245,(R Z5819 u102 102),Z1245,Z1245⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7328 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u63 (R u43 Z3005 43) 63)⟩,⟨⟨(R u43 Z519 43),(R Z5129 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u26 Z1427 26),Z6434,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u109 Z2315 109),Z7442,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3399⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5280,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u63 Z1591 63),Z6820,(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R u113 Z2557 113),Z7597,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3708⟩,⟨⟨Z1046,(R (R Z5483 u86 86) u102 102),Z1046,Z1046⟩,⟨Z1883,Z7193,Z1883,Z1883⟩,⟨Z2787,Z7708,Z2787,Z2787⟩,(R Z4178 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4349 u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u6 Z1105 6),(R Z5544 u87 87),(R u6 Z1105 6),(R u6 Z1105 6)⟩,⟨(R Z2018 u47 47),Z7236,(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2847,(R Z7760 u92 92),Z2847,Z2847⟩⟩,⟨⟨(R u8 (R u6 Z261 6) 8),(R (R Z5058 u78 78) u86 86),(R u8 (R u6 Z261 6) 8),(R u8 (R u6 Z261 6) 8)⟩,⟨(R u26 Z1310 26),Z6152,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u107 Z2226 107),(R Z7365 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R (R Z3104 u92 92) u128 128)⟩,⟨⟨Z593,(R (R Z5157 u78 78) u102 102),Z593,Z593⟩,⟨Z1498,(R Z6536 u92 92),Z1498,Z1498⟩,⟨(R u126 (R u109 Z2358 109) 126),Z7477,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3489⟩,⟨⟨Z971,(R Z5393 u102 102),Z971,Z971⟩,⟨(R (R Z1674 u92 92) u128 128),Z6870,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨Z2650,Z7640,Z2650,Z2650⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4560 u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1155,(R Z5574 u87 87),Z1155,Z1155⟩,⟨Z2052,Z7270,Z2052,Z2052⟩,⟨Z2870,Z7789,Z2870,Z2870⟩⟩,⟨⟨(R u8 (R u6 Z357 6) 8),(R (R Z5080 u78 78) u102 102),(R u8 (R u6 Z357 6) 8),(R u8 (R u6 Z357 6) 8)⟩,⟨(R u26 Z1326 26),Z6298,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u43 Z2244 43),Z7402,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R (R u126 Z3206 126) u128 128)⟩,⟨⟨(R u109 Z660 109),(R Z5194 u87 87),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1521,Z6660,Z1521,Z1521⟩,⟨(R u113 Z2507 113),(R Z7527 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3578⟩,⟨⟨Z999,(R (R Z5428 u86 86) u87 87),Z999,Z999⟩,⟨(R Z1779 u102 102),Z7109,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2673,Z7662,Z2673,Z2673⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4916 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u8 Z1204 8),Z5775,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u8 Z2068 8),(R Z7305 u16 16),(R u8 Z2068 8),(R u8 Z2068 8)⟩,(R u113 Z2937 113)⟩,⟨⟨Z472,(R (R Z5103 u78 78) u87 87),Z472,Z472⟩,⟨(R Z1410 u92 92),Z6350,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2277 107),Z7426,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3317⟩,⟨⟨Z774,(R Z5219 u86 86),Z774,Z774⟩,⟨Z1577,Z6784,Z1577,Z1577⟩,⟨(R u49 Z2526 49),Z7576,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3652⟩,⟨⟨Z1025,(R Z5464 u86 86),Z1025,Z1025⟩,⟨Z1856,(R Z7176 u16 16),Z1856,Z1856⟩,⟨(R u113 Z2720 113),(R Z7691 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩,(R Z4146 u78 78)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R Z4961 u86 86),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R (R Z1253 u72 72) u86 86),Z5863,(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨Z2155,(R Z7336 u16 16),Z2155,Z2155⟩,(R u107 Z3035 107)⟩,⟨⟨(R u107 Z547 107),(R Z5134 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1431,Z6452,Z1431,Z1431⟩,⟨(R u109 Z2320 109),(R Z7447 u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3434⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5295,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1604,Z6831,Z1604,Z1604⟩,⟨(R u49 Z2576 49),Z7601,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3715⟩,⟨⟨Z1068,(R Z5494 u86 86),Z1068,Z1068⟩,⟨Z1888,Z7200,Z1888,Z1888⟩,⟨(R u63 Z2796 63),Z7725,(R u63 Z2796 63),(R u63 Z2796 63)⟩,(R Z4195 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4359 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u6 Z1109 6),(R Z5552 u87 87),(R u6 Z1109 6),(R u6 Z1109 6)⟩,⟨Z2025,Z7244,Z2025,Z2025⟩,⟨(R u64 Z2851 64),Z7770,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z300,(R (R Z5065 u78 78) u102 102),Z300,Z300⟩,⟨(R u26 Z1314 26),Z6186,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u107 Z2230 107),(R Z7373 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨Z609,(R (R Z5165 u78 78) u102 102),Z609,Z609⟩,⟨Z1503,(R Z6556 u92 92),Z1503,Z1503⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7484,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3506⟩,⟨⟨(R Z985 u87 87),Z5405,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z7044,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2660,(R Z7646 u92 92),Z2660,Z2660⟩,Z3800⟩⟩,⟨⟨⟨(R Z87 u70 70),Z4696,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1159,(R Z5683 u102 102),Z1159,Z1159⟩,⟨(R u8 Z2056 8),Z7287,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2878,Z7813,Z2878,Z2878⟩⟩,⟨⟨(R u8 (R u6 Z366 6) 8),(R Z5085 u78 78),(R u8 (R u6 Z366 6) 8),(R u8 (R u6 Z366 6) 8)⟩,⟨Z1361,(R Z6310 u92 92),Z1361,Z1361⟩,⟨(R u43 Z2249 43),Z7412,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R (R u126 Z3210 126) u128 128)⟩,⟨⟨(R u6 Z688 6),Z5204,(R u6 Z688 6),(R u6 Z688 6)⟩,⟨Z1527,Z6742,Z1527,Z1527⟩,⟨(R u113 Z2512 113),Z7534,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3591⟩,⟨⟨Z1003,(R (R Z5446 u86 86) u102 102),Z1003,Z1003⟩,⟨Z1784,(R Z7128 u92 92),Z1784,Z1784⟩,⟨Z2678,Z7673,Z2678,Z2678⟩,Z3885⟩⟩,⟨⟨⟨(R u8 Z152 8),(R Z4923 u87 87),(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R u8 Z1209 8),(R Z5789 u102 102),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2083,(R Z7315 u16 16),Z2083,Z2083⟩,(R u26 Z2962 26)⟩,⟨⟨Z500,(R (R (R Z5107 u78 78) u87 87) u102 102),Z500,Z500⟩,⟨(R u26 Z1416 26),Z6372,(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u45 Z2301 45),Z7431,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3325⟩,⟨⟨Z810,(R (R Z5227 u87 87) u102 102),Z810,Z810⟩,⟨(R u63 Z1582 63),Z6800,(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R u113 Z2549 113),Z7584,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3660⟩,⟨⟨Z1034,(R Z5469 u86 86),Z1034,Z1034⟩,⟨Z1863,(R Z7180 u16 16),Z1863,Z1863⟩,⟨Z2734,(R Z7695 u92 92),Z2734,Z2734⟩,(R Z4154 u78 78)⟩⟩,⟨⟨⟨(R u6 (R u1 Z200 1) 6),(R (R Z4971 u87 87) u102 102),(R u6 (R u1 Z200 1) 6),(R u6 (R u1 Z200 1) 6)⟩,⟨(R u26 Z1258 26),Z5982,(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2178,(R (R Z7343 u16 16) u92 92),Z2178,Z2178⟩,(R u64 Z3063 64)⟩,⟨⟨(R u107 Z557 107),(R (R Z5140 u78 78) u102 102),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1467,Z6460,Z1467,Z1467⟩,⟨(R u109 Z2324 109),(R Z7451 u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3451⟩,⟨⟨(R u26 Z894 26),(R Z5329 u87 87),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R (R Z1623 u87 87) u127 127),(R Z6842 u92 92),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u113 Z2602 113),Z7610,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3724⟩,⟨⟨(R (R Z1091 u86 86) u87 87),(R Z5500 u86 86),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z1913,(R Z7217 u92 92),Z1913,Z1913⟩,⟨Z2819,(R Z7735 u92 92),Z2819,Z2819⟩,(R Z4322 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4332 u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u6 Z1098 6),(R Z5526 u87 87),(R u6 Z1098 6),(R u6 Z1098 6)⟩,⟨(R u6 Z1950 6),Z7227,(R u6 Z1950 6),(R u6 Z1950 6)⟩,⟨Z2840,(R Z7742 u92 92),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z233 65),(R Z4976 u87 87),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1301 u90 90),Z6006,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2204,(R (R Z7353 u16 16) u92 92),Z2204,Z2204⟩,Z3080⟩,⟨⟨(R Z586 u16 16),(R Z5145 u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1488,Z6486,Z1488,Z1488⟩,⟨(R u45 Z2330 45),Z7457,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3460⟩,⟨⟨(R (R Z934 u86 86) u90 90),Z5352,(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨(R u64 Z1643 64),Z6850,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u113 Z2613 113),Z7628,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4392 u87 87) u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u6 Z1114 6),(R (R Z5561 u87 87) u102 102),(R u6 Z1114 6),(R u6 Z1114 6)⟩,⟨Z2044,(R Z7253 u92 92),Z2044,Z2044⟩,⟨Z2856,Z7776,Z2856,Z2856⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R Z5070 u78 78),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R u26 Z1319 26),(R Z6236 u16 16),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u107 Z2237 107),(R Z7385 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u126 Z3191 126)⟩,⟨⟨(R Z617 u92 92),(R Z5175 u78 78),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1513,Z6586,Z1513,Z1513⟩,⟨(R Z2482 u128 128),(R Z7502 u92 92),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3547⟩,⟨⟨Z992,(R (R Z5420 u86 86) u87 87),Z992,Z992⟩,⟨Z1742,Z7073,Z1742,Z1742⟩,⟨Z2665,Z7652,Z2665,Z2665⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4907 u78 78) u87 87),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1164,Z5754,Z1164,Z1164⟩,⟨Z2061,(R Z7296 u16 16),Z2061,Z2061⟩,⟨(R Z2888 u128 128),Z7844,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z5093 u78 78) u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1385,Z6330,Z1385,Z1385⟩,⟨(R u107 Z2270 107),Z7418,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u64 (R u63 Z3271 63) 64)⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R Z5212 u86 86),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R u126 Z1549 126),(R (R Z6769 u16 16) u92 92),(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨(R u113 Z2518 113),Z7569,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3616⟩,⟨⟨Z1008,(R Z5455 u86 86),Z1008,Z1008⟩,⟨(R u107 Z1819 107),Z7141,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2700 49),Z7679,(R u49 Z2700 49),(R u49 Z2700 49)⟩,(R Z4128 u78 78)⟩⟩,⟨⟨⟨Z165,(R Z4954 u86 86),Z165,Z165⟩,⟨(R u8 Z1218 8),Z5798,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R (R Z2099 u72 72) u102 102),(R Z7323 u16 16),(R (R Z2099 u72 72) u102 102),(R (R Z2099 u72 72) u102 102)⟩,(R u126 Z2989 126)⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R Z5112 u78 78) u87 87),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u26 Z1424 26),Z6420,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R (R u45 Z2312 45) u47 47),Z7438,(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,Z3359⟩,⟨⟨(R Z826 u78 78),Z5263,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u63 Z1588 63),Z6809,(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R u113 Z2554 113),(R Z7592 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3684⟩,⟨⟨(R Z1041 u92 92),(R Z5477 u86 86),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1876,Z7190,Z1876,Z1876⟩,⟨(R u126 Z2762 126),Z7703,(R u126 Z2762 126),(R u126 Z2762 126)⟩,(R Z4172 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4340 u86 86) u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1102,(R Z5537 u87 87),Z1102,Z1102⟩,⟨(R u6 Z1962 6),Z7233,(R u6 Z1962 6),(R u6 Z1962 6)⟩,⟨Z2844,(R Z7750 u92 92),Z2844,Z2844⟩⟩,⟨⟨(R u8 (R u6 Z249 6) 8),(R Z5033 u102 102),(R u8 (R u6 Z249 6) 8),(R u8 (R u6 Z249 6) 8)⟩,⟨Z1306,Z6124,Z1306,Z1306⟩,⟨(R u43 Z2223 43),(R (R Z7358 u16 16) u92 92),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R (R Z3101 u92 92) u128 128)⟩,⟨⟨(R Z590 u16 16),(R Z5152 u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1493,Z6520,Z1493,Z1493⟩,⟨(R u45 Z2336 45),Z7466,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3465⟩,⟨⟨Z959,(R Z5382 u102 102),Z959,Z959⟩,⟨Z1659,Z6857,Z1659,Z1659⟩,⟨Z2626,Z7637,Z2626,Z2626⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4534,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1151,(R Z5569 u87 87),Z1151,Z1151⟩,⟨Z2049,Z7261,Z2049,Z2049⟩,⟨(R u64 Z2860 64),Z7784,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R Z352 u87 87),(R Z5077 u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u26 Z1323 26),(R (R Z6256 u16 16) u92 92),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u107 Z2241 107),(R Z7393 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u45 Z634 45),(R Z5183 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1517,Z6616,Z1517,Z1517⟩,⟨(R u49 Z2495 49),Z7513,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3572⟩,⟨⟨Z996,(R (R Z5425 u86 86) u87 87),Z996,Z996⟩,⟨Z1771,(R Z7097 u92 92),Z1771,Z1771⟩,⟨Z2670,Z7656,Z2670,Z2670⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4912 u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1168,(R Z5765 u102 102),Z1168,Z1168⟩,⟨(R u8 Z2065 8),(R Z7301 u16 16),(R u8 Z2065 8),(R u8 Z2065 8)⟩,(R u113 Z2921 113)⟩,⟨⟨Z459,(R (R Z5097 u78 78) u86 86),Z459,Z459⟩,⟨(R Z1407 u92 92),Z6340,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2274 107),Z7423,(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u64 Z3282 64)⟩,⟨⟨Z767,(R Z5216 u86 86),Z767,Z767⟩,⟨Z1574,(R Z6775 u16 16),Z1574,Z1574⟩,⟨(R u49 Z2523 49),Z7573,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3635⟩,⟨⟨Z1019,(R Z5459 u86 86),Z1019,Z1019⟩,⟨Z1837,(R Z7173 u16 16),Z1837,Z1837⟩,⟨(R u113 Z2714 113),(R Z7688 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩,(R (R Z4136 u78 78) u87 87)⟩⟩,⟨⟨⟨Z187,(R (R Z4958 u86 86) u102 102),Z187,Z187⟩,⟨(R (R (R Z1248 u72 72) u86 86) u87 87),(R Z5828 u102 102),(R (R (R Z1248 u72 72) u86 86) u87 87),(R (R (R Z1248 u72 72) u86 86) u87 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7330 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u63 (R u43 Z3018 43) 63)⟩,⟨⟨(R u43 Z522 43),(R (R Z5130 u78 78) u102 102),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u26 Z1428 26),Z6442,(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u109 Z2316 109),(R Z7444 u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3401⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5281,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u63 Z1592 63),Z6823,(R u63 Z1592 63),(R u63 Z1592 63)⟩,⟨(R u113 Z2558 113),Z7598,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3710⟩,⟨⟨Z1063,(R (R Z5484 u86 86) u102 102),Z1063,Z1063⟩,⟨Z1884,Z7194,Z1884,Z1884⟩,⟨(R u63 Z2789 63),Z7710,(R u63 Z2789 63),(R u63 Z2789 63)⟩,(R Z4180 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4350 u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1106,(R Z5546 u87 87),Z1106,Z1106⟩,⟨(R Z2020 u47 47),(R Z7238 u92 92),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R u64 Z2848 64),(R Z7763 u92 92),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u8 (R u6 Z262 6) 8),(R (R Z5059 u78 78) u87 87),(R u8 (R u6 Z262 6) 8),(R u8 (R u6 Z262 6) 8)⟩,⟨(R u26 Z1311 26),Z6160,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u107 Z2227 107),(R Z7366 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3105⟩,⟨⟨Z596,(R Z5160 u78 78),Z596,Z596⟩,⟨Z1499,(R Z6550 u92 92),Z1499,Z1499⟩,⟨(R u126 (R u109 Z2361 109) 126),Z7479,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3498⟩,⟨⟨Z982,(R Z5394 u102 102),Z982,Z982⟩,⟨(R (R Z1676 u92 92) u128 128),Z6871,(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨Z2651,Z7641,Z2651,Z2651⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4576,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1156,(R Z5577 u87 87),Z1156,Z1156⟩,⟨(R u8 Z2053 8),Z7283,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2872,Z7791,Z2872,Z2872⟩⟩,⟨⟨(R u8 Z359 8),(R Z5082 u78 78),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u26 Z1327 26),Z6302,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u43 Z2245 43),Z7406,(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R (R u126 Z3207 126) u128 128)⟩,⟨⟨(R u109 Z663 109),Z5196,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1522,Z6682,Z1522,Z1522⟩,⟨(R u113 Z2508 113),Z7531,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3579⟩,⟨⟨Z1000,(R Z5443 u86 86),Z1000,Z1000⟩,⟨(R Z1780 u102 102),Z7110,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2674,Z7663,Z2674,Z2674⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4917 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1205,Z5779,Z1205,Z1205⟩,⟨(R u8 Z2069 8),(R Z7307 u16 16),(R u8 Z2069 8),(R u8 Z2069 8)⟩,Z2942⟩,⟨⟨(R u26 Z475 26),(R (R Z5104 u78 78) u87 87),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R Z1411 u92 92),Z6354,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2278 107),Z7428,(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3318⟩,⟨⟨Z775,(R Z5223 u87 87),Z775,Z775⟩,⟨Z1578,Z6787,Z1578,Z1578⟩,⟨(R u49 Z2528 49),(R Z7578 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3653⟩,⟨⟨Z1027,(R (R Z5465 u86 86) u102 102),Z1027,Z1027⟩,⟨Z1859,(R Z7177 u16 16),Z1859,Z1859⟩,⟨(R u113 Z2725 113),(R Z7692 u92 92),(R u113 Z2725 113),(R u113 Z2725 113)⟩,(R Z4148 u78 78)⟩⟩,⟨⟨⟨Z191,(R Z4962 u86 86),Z191,Z191⟩,⟨Z1254,Z5960,Z1254,Z1254⟩,⟨Z2175,(R Z7338 u16 16),Z2175,Z2175⟩,(R u107 Z3041 107)⟩,⟨⟨(R u107 Z548 107),(R Z5135 u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1433,(R Z6454 u92 92),Z1433,Z1433⟩,⟨(R u109 Z2321 109),(R Z7448 u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3436⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5317 u86 86),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1610,Z6833,Z1610,Z1610⟩,⟨(R u49 Z2579 49),Z7602,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3716⟩,⟨⟨Z1088,(R Z5495 u86 86),Z1088,Z1088⟩,⟨Z1889,Z7206,Z1889,Z1889⟩,⟨(R u63 Z2807 63),Z7727,(R u63 Z2807 63),(R u63 Z2807 63)⟩,(R Z4196 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4374 u87 87),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1110,(R Z5553 u87 87),Z1110,Z1110⟩,⟨Z2026,Z7246,Z2026,Z2026⟩,⟨Z2852,Z7771,Z2852,Z2852⟩⟩,⟨⟨(R u8 Z308 8),(R Z5066 u78 78),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u26 Z1315 26),Z6198,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u107 Z2232 107),(R Z7378 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u126 (R u109 Z3141 109) 126)⟩,⟨⟨(R Z612 u92 92),(R (R Z5166 u78 78) u102 102),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1506,(R Z6562 u92 92),Z1506,Z1506⟩,⟨Z2435,Z7486,Z2435,Z2435⟩,Z3517⟩,⟨⟨(R Z988 u87 87),Z5408,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7045,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2661,(R Z7647 u92 92),Z2661,Z2661⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4700,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1160,Z5743,Z1160,Z1160⟩,⟨Z2057,Z7288,Z2057,Z2057⟩,⟨Z2879,Z7833,Z2879,Z2879⟩⟩,⟨⟨(R u8 (R u6 Z369 6) 8),(R (R (R Z5088 u78 78) u86 86) u87 87),(R u8 (R u6 Z369 6) 8),(R u8 (R u6 Z369 6) 8)⟩,⟨Z1362,(R Z6312 u92 92),Z1362,Z1362⟩,⟨(R u43 Z2250 43),(R Z7413 u92 92),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u64 (R u63 Z3220 63) 64)⟩,⟨⟨(R Z694 u16 16),Z5205,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u26 Z1530 26),Z6755,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u113 Z2513 113),Z7535,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3593⟩,⟨⟨Z1004,(R Z5448 u86 86),Z1004,Z1004⟩,⟨(R u43 Z1789 43),Z7137,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2681,Z7674,Z2681,Z2681⟩,(R Z4062 u86 86)⟩⟩,⟨⟨⟨(R u8 Z158 8),Z4930,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u8 Z1211 8),(R Z5791 u102 102),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2092,(R Z7316 u16 16),Z2092,Z2092⟩,(R u126 Z2973 126)⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (R Z5108 u78 78) u87 87),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R u26 Z1417 26),Z6402,(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u45 Z2306 45),Z7432,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3327⟩,⟨⟨Z813,(R Z5230 u87 87),Z813,Z813⟩,⟨Z1583,Z6802,Z1583,Z1583⟩,⟨(R u113 Z2550 113),Z7586,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3665⟩,⟨⟨(R Z1036 u92 92),(R Z5470 u86 86),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1869,(R Z7181 u16 16),Z1869,Z1869⟩,⟨Z2750,Z7697,Z2750,Z2750⟩,(R Z4156 u78 78)⟩⟩,⟨⟨⟨(R u6 (R u1 Z201 1) 6),(R Z4972 u87 87),(R u6 (R u1 Z201 1) 6),(R u6 (R u1 Z201 1) 6)⟩,⟨Z1266,Z5984,Z1266,Z1266⟩,⟨Z2197,(R Z7344 u16 16),Z2197,Z2197⟩,(R u64 Z3065 64)⟩,⟨⟨(R u107 Z558 107),(R Z5141 u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1468,Z6464,Z1468,Z1468⟩,⟨(R u109 Z2325 109),Z7453,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3452⟩,⟨⟨Z906,(R Z5330 u87 87),Z906,Z906⟩,⟨Z1625,(R Z6844 u92 92),Z1625,Z1625⟩,⟨(R u113 Z2603 113),Z7614,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3733⟩,⟨⟨(R Z1093 u86 86),(R Z5503 u86 86),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨(R u109 Z1930 109),Z7218,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R (R Z2835 u87 87) u127 127),(R Z7736 u92 92),(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩,(R Z4324 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23353 ok23353)
