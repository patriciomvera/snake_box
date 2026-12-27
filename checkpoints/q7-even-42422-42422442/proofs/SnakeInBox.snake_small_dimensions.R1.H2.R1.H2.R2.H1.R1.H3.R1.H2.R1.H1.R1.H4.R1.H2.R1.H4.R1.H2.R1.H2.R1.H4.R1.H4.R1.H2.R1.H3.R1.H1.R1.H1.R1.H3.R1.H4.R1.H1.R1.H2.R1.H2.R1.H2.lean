import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s34810 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490135) (lf 57349) (lf 57349)) (node (lf 1008911880453079192) (lf 116557896908816) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 61028197523471) (lf 139651802185806) (lf 61028197523471) (lf 61028197523471)) (node (lf 9224444023324234301610) (lf 93468018163726) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9740205138888510980100) (lf 774698305241579536) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7315365933) (lf 136349643374616) (lf 7315365933) (lf 7315365933)) (node (lf 974937) (lf 1004393985898496014) (lf 974937) (lf 974937)) (node (lf 16443662515) (lf 7674611236765148987428) (lf 16443662515) (lf 16443662515))) (node (node (lf 927828394321764490) (lf 13087522846) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 4228325415) (lf 1144030862041055260) (lf 4228325415) (lf 4228325415)) (node (lf 1728715) (lf 14161362986) (lf 1728715) (lf 1728715)) (node (lf 16980599027) (lf 8781695128555888640080) (lf 16980599027) (lf 16980599027))) (node (node (lf 31337759285257) (lf 1080987066810892384) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115691389089) (lf 131952938975276) (lf 106115691389089) (lf 106115691389089)) (node (lf 7315693605) (lf 882780298319200264) (lf 7315693605) (lf 7315693605)) (lf 3490073))) (node (node (node (lf 1597579) (lf 3211625) (lf 1597579) (lf 1597579)) (node (lf 1417381) (lf 711652306021744664) (lf 1417381) (lf 1417381)) (node (lf 1712209) (lf 9371954909019137376334) (lf 1712209) (lf 1712209)) (node (lf 1135039063399415980) (lf 9932603412) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 13490135177) (lf 734173610880778264) (lf 13490135177) (lf 13490135177)) (node (lf 516139) (lf 9298275989428408090648) (lf 516139) (lf 516139)) (node (lf 1827015) (lf 950360686377500692) (lf 1827015) (lf 1827015)) (node (lf 16443662549) (lf 11140562982) (lf 16443662549) (lf 16443662549))) (node (node (lf 88520417992841) (lf 1008900880973979692) (lf 88520417992841) (lf 88520417992841)) (node (lf 1581241) (lf 9150359766565317345310) (lf 1581241) (lf 1581241)) (node (lf 16980353237) (lf 129757338239036) (lf 16980353237) (lf 16980353237)) (lf 139104664527069)) (node (node (lf 7969822186296669536392) (lf 1144052856904466556) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11953940565910645915652) (lf 9298239971626505338924) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047274567) (lf 666609714691473420) (lf 7047274567) (lf 7047274567)) (lf 3309861))) (node (node (node (lf 10000343173) (lf 3252619) (lf 10000343173) (lf 10000343173)) (node (lf 15637733513) (lf 7822131139562495524888) (lf 15637733513) (lf 15637733513)) (node (lf 123709085573265) (lf 9372081032898448162936) (lf 123709085573265) (lf 123709085573265)) (node (lf 140203907735759) (lf 1044928582776586282) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1155085) (lf 1116999920173121560) (lf 1155085) (lf 1155085)) (node (lf 532525) (lf 1080958476085461020) (lf 532525) (lf 532525)) (node (lf 5973286937) (lf 129757338665068) (lf 5973286937) (lf 5973286937)) (node (lf 8523800679) (lf 129753781469226) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403094675) (lf 1080969474624847936) (lf 10403094675) (lf 10403094675)) (node (lf 137451705548954) (lf 123155906297886) (lf 137451705548954) (lf 137451705548954)) (node (lf 123709890961569) (lf 1071984269629177960) (lf 123709890961569) (lf 123709890961569)) (lf 1148555359906676926)) (node (node (lf 10478164980977407000588) (lf 927820693310242832) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 13490512007) (lf 8265069192104676802624) (lf 13490512007) (lf 13490512007)) (node (lf 66528037642313) (lf 8560054939110678544396) (lf 66528037642313) (lf 66528037642313)) (lf 3178813))) (node (node (node (lf 10134560903) (lf 3383707) (lf 10134560903) (lf 10134560903)) (node (lf 1053936882281627786) (lf 7600923333064909127704) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1990867) (lf 950349690724188172) (lf 1990867) (lf 1990867)) (node (lf 7584194641) (lf 1071961175657136190) (lf 7584194641) (lf 7584194641))) (node (node (lf 1171471) (lf 116559171977244) (lf 1171471) (lf 1171471)) (node (lf 12416606357) (lf 1135017065582231580) (lf 12416606357) (lf 12416606357)) (node (lf 761883) (lf 1004396186532397094) (lf 761883) (lf 761883)) (node (lf 136905775554793) (lf 13959299132) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14295441557) (lf 14227767331) (lf 14295441557) (lf 14295441557)) (node (lf 8523358271) (lf 9298239963929923944478) (lf 8523358271) (lf 8523358271)) (node (lf 1892547) (lf 7674476113383164837896) (lf 1892547) (lf 1892547)) (lf 3326217)) (node (node (lf 8191210140627843104918) (lf 7600833256674315042832) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 128106595147973) (lf 9372081002112122585152) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175145161) (lf 114358605185036) (lf 16175145161) (lf 16175145161)) (lf 3342663)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 319523) (lf 138548129792016) (lf 319523) (lf 319523)) (node (lf 100949364644900102929432590) (lf 138552693194836) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727060930605) (lf 9529950222) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9731907719) (lf 900827137522073616) (lf 9731907719) (lf 9731907719)) (node (lf 59926403915789) (lf 9150512885654113337368) (lf 59926403915789) (lf 59926403915789)) (node (lf 974919) (lf 950360685974847502) (lf 974919) (lf 974919)) (node (lf 66528306159701) (lf 101166076067876) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 9346855575561) (lf 1116982328389730334) (lf 9346855575561) (lf 9346855575561)) (node (lf 11437260579666500304918) (lf 1144037459110920220) (lf 11437260579666500304918) (lf 11437260579666500304918)) (node (lf 1663131) (lf 116010825252920) (lf 1663131) (lf 1663131)) (node (lf 17114816747) (lf 130855843250256) (lf 17114816747) (lf 17114816747))) (node (node (lf 10330573028832560988168) (lf 1135030259721961507) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12953567392) (lf 9150512896649229615148) (lf 12953567392) (lf 12953567392)) (node (lf 15906709733) (lf 7231979435594699227144) (lf 15906709733) (lf 15906709733)) (lf 3440925))) (node (node (node (lf 1089541) (lf 3178861) (lf 1089541) (lf 1089541)) (node (lf 1876133) (lf 10200776728) (lf 1876133) (lf 1876133)) (node (lf 62128917192783) (lf 9371954912317672259668) (lf 62128917192783) (lf 62128917192783)) (node (lf 69826572574827) (lf 882795697656070180) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 2885787659) (lf 774702703288090648) (lf 2885787659) (lf 2885787659)) (node (lf 319503) (lf 864777994168942620) (lf 319503) (lf 319503)) (node (lf 1630359) (lf 1062965520469164052) (lf 1630359) (lf 1630359)) (node (lf 136905641205973) (lf 936842186350624810) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 114908697043081) (lf 1144008874291871788) (lf 114908697043081) (lf 114908697043081)) (node (lf 2039993) (lf 7600923336363444011038) (lf 2039993) (lf 2039993)) (node (lf 1040479) (lf 1826876) (lf 1040479) (lf 1040479)) (lf 139105000063196)) (node (node (lf 2080612379) (lf 7084234350616960499728) (lf 2080612379) (lf 2080612379)) (node (lf 1026937276696404162) (lf 109964048269376) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16577798375) (lf 87970325954572) (lf 16577798375) (lf 16577798375)) (lf 3211569))) (node (node (node (lf 11074117765) (lf 3449251) (lf 11074117765) (lf 11074117765)) (node (lf 15637880969) (lf 9297870665461944008728) (lf 15637880969) (lf 15637880969)) (node (lf 132505178546321) (lf 122606285029384) (lf 132505178546321) (lf 132505178546321)) (node (lf 1144046262788374758) (lf 101165807665208) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 9887652990688889487364) (lf 1144021517937393688) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 925761) (lf 12885426204) (lf 925761) (lf 925761)) (node (lf 16711885013) (lf 1310815) (lf 16711885013) (lf 16711885013)) (node (lf 16712130791) (lf 12348522552) (lf 16712130791) (lf 16712130791))) (node (node (lf 1220629) (lf 1116999922857476160) (lf 1220629) (lf 1220629)) (node (lf 68723839311917) (lf 139648580960286) (lf 68723839311917) (lf 68723839311917)) (node (lf 8302034753247350751392) (lf 1071986468652433516) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3195139)) (node (node (lf 1302559) (lf 1134986279256293392) (lf 1302559) (lf 1302559)) (node (lf 1646665) (lf 8265096213702441074752) (lf 1646665) (lf 1646665)) (node (lf 132506789404873) (lf 828739301277106188) (lf 132506789404873) (lf 132506789404873)) (lf 3309885))) (node (node (node (lf 13355835527) (lf 3506559) (lf 13355835527) (lf 13355835527)) (node (lf 3020251149) (lf 9298023787849274884120) (lf 3020251149) (lf 3020251149)) (node (lf 102762974726248130400632900) (lf 828739302820610060) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192074449) (lf 1062963872007028816) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5301854223) (lf 131952334995484) (lf 5301854223) (lf 5301854223)) (node (lf 16443138197) (lf 15033171996) (lf 16443138197) (lf 16443138197)) (node (lf 1007691) (lf 1004407181648838694) (lf 1007691) (lf 1007691)) (node (lf 1121531563521933496) (lf 15972810812) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 2080579607) (lf 15033983072) (lf 2080579607) (lf 2080579607)) (node (lf 8523341855) (lf 9372080983420424912926) (lf 8523341855) (lf 8523341855)) (node (lf 1925283) (lf 78074452492296) (lf 1925283) (lf 1925283)) (lf 3260685)) (node (node (lf 88521357598865) (lf 9297933711458680799248) (lf 88521357598865) (lf 88521357598865)) (node (lf 128107132035209) (lf 131954818023496) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315742795) (lf 129751768203276) (lf 7315742795) (lf 7315742795)) (lf 3359055)))) (node (node (node (node (lf 1335429) (lf 3473761) (lf 1335429) (lf 1335429)) (node (lf 1368227) (lf 9298167898639304491024) (lf 1368227) (lf 1368227)) (node (lf 131405666967695) (lf 138553498501216) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104127639725) (lf 114358739402766) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 84122371432581) (lf 1080943082922598416) (lf 84122371432581) (lf 84122371432581)) (node (lf 130303739125901) (lf 9371900836136794882072) (lf 130303739125901) (lf 130303739125901)) (node (lf 1777875) (lf 1004407180038225934) (lf 1777875) (lf 1777875)) (node (lf 68727329300565) (lf 1098968476816998436) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 5435957263) (lf 1144021518340046878) (lf 5435957263) (lf 5435957263)) (node (lf 11437512784544570589206) (lf 1135043453861691420) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 6510321749) (lf 1098994319904112696) (lf 6510321749) (lf 6510321749)) (node (lf 2072701) (lf 134155988795496) (lf 2072701) (lf 2072701))) (node (node (lf 88520954912905) (lf 1144037463741677664) (lf 88520954912905) (lf 88520954912905)) (node (lf 565315) (lf 9150539918246993887276) (lf 565315) (lf 565315)) (node (lf 16443613413) (lf 114358336749576) (lf 16443613413) (lf 16443613413)) (lf 3440927))) (node (node (node (lf 4630585349) (lf 3342701) (lf 4630585349) (lf 4630585349)) (node (lf 843815) (lf 1080947480969052184) (lf 843815) (lf 843815)) (node (lf 53331750363153) (lf 9298240000213807661152) (lf 53331750363153) (lf 53331750363153)) (node (lf 7584211023) (lf 11007164452) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476770955) (lf 900827138058944536) (lf 11476770955) (lf 11476770955)) (node (lf 909327) (lf 1080950779503951900) (lf 909327) (lf 909327)) (node (lf 6510288981) (lf 14161182740) (lf 6510288981) (lf 6510288981)) (node (lf 16980549861) (lf 104465013653546) (lf 16980549861) (lf 16980549861))) (node (node (lf 936828446616682632) (lf 12886237248) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 136902151184537) (lf 9298023791147809767454) (lf 136902151184537) (lf 136902151184537)) (node (lf 2089183) (lf 1062972120760156228) (lf 2089183) (lf 2089183)) (lf 14093884496544902529118)) (node (node (lf 2080595979) (lf 9150269686876188377104) (lf 2080595979) (lf 2080595979)) (node (lf 1026937276495052932) (lf 9298059838636526469184) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911047) (lf 6272631652368769122316) (lf 16040911047) (lf 16040911047)) (lf 3162419))) (node (node (node (lf 13221798021) (lf 3187075) (lf 13221798021) (lf 13221798021)) (node (lf 1044936279761125512) (lf 7600833261072361553944) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1080978823360086160) (lf 116007604027400) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1144045712696983758) (lf 104464342564924) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 95117487743115) (lf 94562496643100) (lf 95117487743115) (lf 95117487743115)) (node (lf 7583834129) (lf 1116998268757737500) (lf 7583834129) (lf 7583834129)) (node (lf 15101272217) (lf 116009483075620) (lf 15101272217) (lf 15101272217)) (node (lf 2039929) (lf 104465953177656) (lf 2039929) (lf 2039929))) (node (node (lf 46731190542357) (lf 1144019869408149568) (lf 46731190542357) (lf 46731190542357)) (node (lf 1423205656265465900) (lf 8265096195010743402526) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 106994141370981130044981282) (lf 1099009165123027054) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293443)) (node (node (lf 10551960982613777367054) (lf 86871082516496) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 44535120453641) (lf 9150593972437638709312) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257865) (lf 1062926485121630220) (lf 15638257865) (lf 15638257865)) (lf 3440961))) (node (node (node (lf 1122313) (lf 684626312694005776) (lf 1122313) (lf 1122313)) (node (lf 59926403964965) (lf 8855337958876459368472) (lf 59926403964965) (lf 59926403964965)) (node (lf 121510330671253) (lf 1071979316256817164) (lf 121510330671253) (lf 121510330671253)) (node (lf 1085498367919587536) (lf 1099005863165591656) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 87420906365063) (lf 139651063988252) (lf 87420906365063) (lf 87420906365063)) (node (lf 101167016476820) (lf 17046683676) (lf 101167016476820) (lf 101167016476820)) (node (lf 1827037) (lf 1071979318001647654) (lf 1827037) (lf 1827037)) (node (lf 1121530463204868280) (lf 107764890763326) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 188423) (lf 16913031292) (lf 188423) (lf 188423)) (node (lf 140200686117023) (lf 8265042159511796252716) (lf 140200686117023) (lf 140200686117023)) (node (lf 8929278100447367282850) (lf 10738532360) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3358995)) (node (node (lf 123705863954577) (lf 7822284257551779889168) (lf 123705863954577) (lf 123705863954577)) (node (lf 8560262138234951729288) (lf 8855392028460266979400) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040960235) (lf 87970460172302) (lf 16040960235) (lf 16040960235)) (lf 3211601)))) (node (node (node (node (lf 1335431) (lf 3162467) (lf 1335431) (lf 1335431)) (node (lf 1315075282931302404) (lf 9372026932528314974224) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 8191291231262545068174) (lf 139654083887216) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104127590573) (lf 10738630676) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13490004101) (lf 1134986279256612880) (lf 13490004101) (lf 13490004101)) (node (lf 129753983303820) (lf 9371954879332323426328) (lf 129753983303820) (lf 129753983303820)) (node (lf 1777815) (lf 14966439950) (lf 1777815) (lf 1777815)) (node (lf 136905641320661) (lf 129753378816036) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 5435957257) (lf 954857689941966892) (lf 5435957257) (lf 5435957257)) (node (lf 8120705081) (lf 94568603549726) (lf 8120705081) (lf 8120705081)) (node (lf 6241820701) (lf 116011227922492) (lf 6241820701) (lf 6241820701)) (lf 14020088513050675216444)) (node (node (lf 119309428072601) (lf 1135043453861691427) (lf 119309428072601) (lf 119309428072601)) (node (lf 1663171) (lf 9150593961442522431532) (lf 1663171) (lf 1663171)) (node (lf 16443547813) (lf 720654015100207116) (lf 16443547813) (lf 16443547813)) (lf 3178789))) (node (node (node (lf 2483200005) (lf 3506547) (lf 2483200005) (lf 2483200005)) (node (lf 11208532105) (lf 6346391613663047041048) (lf 11208532105) (lf 11208532105)) (node (lf 123709085573321) (lf 9372081019704308629600) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203907735787) (lf 93469226270762) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 13624270987) (lf 1080947480969109528) (lf 13624270987) (lf 13624270987)) (node (lf 4228210703) (lf 900814488306286620) (lf 4228210703) (lf 4228210703)) (node (lf 6510288969) (lf 101165807853624) (lf 6510288969) (lf 6510288969)) (node (lf 2023543) (lf 8560226092389193351210) (lf 2023543) (lf 2023543))) (node (node (lf 3422724115) (lf 954870336271843392) (lf 3422724115) (lf 3422724115)) (node (lf 16845889707) (lf 8265042151815214858270) (lf 16845889707) (lf 16845889707)) (node (lf 12986944728738600517712) (lf 14161674320) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 115457101795695841518534718)) (node (node (lf 1269907) (lf 774698303697944592) (lf 1269907) (lf 1269907)) (node (lf 4899528711) (lf 131954281152576) (lf 4899528711) (lf 4899528711)) (node (lf 9076870068535266164902) (lf 9002749775282748817420) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359031))) (node (node (node (lf 2617319431) (lf 3416479) (lf 2617319431) (lf 2617319431)) (node (lf 10994736873683535806474) (lf 9150359763266782461976) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 696403) (lf 950337596096102412) (lf 696403) (lf 696403)) (node (lf 7584211053) (lf 129753110380604) (lf 7584211053) (lf 7584211053))) (node (node (lf 774698310208405636) (lf 109955994902556) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1466515) (lf 954873077803057180) (lf 1466515) (lf 1466515)) (node (lf 9150593986187708924056) (lf 1062972118612672548) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 13872496543863466164312) (lf 1044942872669356092) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10268876947) (lf 1135017070347386952) (lf 10268876947) (lf 10268876947)) (node (lf 532543) (lf 9150593953745941037086) (lf 532543) (lf 532543)) (node (lf 1876163) (lf 5239505895649074839560) (lf 1876163) (lf 1876163)) (lf 3547567)) (node (node (lf 88521357582479) (lf 9297870661063897497616) (lf 88521357582479) (lf 88521357582479)) (node (lf 57729259970569) (lf 9298239982621621616704) (lf 57729259970569) (lf 57729259970569)) (node (lf 16712016101) (lf 7674728317161321299980) (lf 16712016101) (lf 16712016101)) (lf 3227973))) (node (node (node (lf 40133852209157) (lf 734173610343907344) (lf 40133852209157) (lf 40133852209157)) (node (lf 4094009381) (lf 113259898847256) (lf 4094009381) (lf 4094009381)) (node (lf 9003002018649834406036) (lf 116009215311886) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8255348851) (lf 15973220462) (lf 8255348851) (lf 8255348851))) (node (node (lf 113810124955783) (lf 878296495940796446) (lf 113810124955783) (lf 113810124955783)) (node (lf 134152365310100) (lf 1135020364117164060) (lf 134152365310100) (lf 134152365310100)) (node (lf 1810587) (lf 122606955495466) (lf 1810587) (lf 1810587)) (node (lf 8389615723) (lf 130854635290686) (lf 8389615723) (lf 8389615723))) (node (node (lf 10671546515) (lf 1080980471888609364) (lf 10671546515) (lf 10671546515)) (node (lf 4362592317) (lf 9371846803936382615596) (lf 4362592317) (lf 4362592317)) (node (lf 7047258181) (lf 8560054936911655288840) (lf 7047258181) (lf 7047258181)) (lf 3293461)) (node (node (lf 123708011454617) (lf 9371810759746200797200) (lf 123708011454617) (lf 123708011454617)) (node (lf 13893197963) (lf 116562057658446) (lf 13893197963) (lf 13893197963)) (node (lf 16846282987) (lf 10738581518) (lf 16846282987) (lf 16846282987)) (lf 3490133))))) (node (node (node (node (node (lf 90117) (lf 3539287) (lf 90117) (lf 90117)) (node (lf 1008911880453079184) (lf 123154966773776) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 100949364644900102929465414) (lf 123159530176596) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1941613) (lf 7010591488410552565774) (lf 1941613) (lf 1941613))) (node (node (lf 9740205143287027277830) (lf 878296495001272336) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 7315234829) (lf 138548666662936) (lf 7315234829) (lf 7315234829)) (node (lf 729111) (lf 1004396184921784334) (lf 729111) (lf 729111)) (node (lf 16577880243) (lf 8560054952304818077732) (lf 16577880243) (lf 16577880243))) (node (node (lf 927828394321764486) (lf 1008913529518686238) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 7986470969) (lf 1080987063388209180) (lf 7986470969) (lf 7986470969)) (node (lf 2056403) (lf 116010422599730) (lf 2056403) (lf 2056403)) (node (lf 16980599019) (lf 8781713142954398154832) (lf 16980599019) (lf 16980599019))) (node (node (lf 10330573011789929414664) (lf 1080987068958376032) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 106115624272032) (lf 136350985551916) (lf 106115624272032) (lf 106115624272032)) (node (lf 7852564549) (lf 936823494652952584) (lf 7852564549) (lf 7852564549)) (lf 3522841))) (node (node (node (lf 1335443) (lf 3228009) (lf 1335443) (lf 1335443)) (node (lf 11611185285) (lf 774702701744455704) (lf 11611185285) (lf 11611185285)) (node (lf 53331750412361) (lf 9298239990318203011150) (lf 53331750412361) (lf 53331750412361)) (node (lf 1135037413930598572) (lf 104463537258516) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 7379382255801213173892) (lf 878288798956634136) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 352271) (lf 9372062965723380514840) (lf 352271) (lf 352271)) (node (lf 2023647) (lf 116008409333780) (lf 2023647) (lf 2023647)) (node (lf 139104933028069) (lf 104464745218086) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 114908697059465) (lf 1008913530458210348) (lf 114908697059465) (lf 114908697059465)) (node (lf 12953526425) (lf 9297933719155262193694) (lf 12953526425) (lf 12953526425)) (node (lf 138553499295956) (lf 130856044576828) (lf 138553499295956) (lf 138553499295956)) (lf 1139548161054703836)) (node (node (lf 7969822190145161576584) (lf 684626310076760080) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 125908377215173) (lf 9372026947921477763116) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047274535) (lf 8707529812508821061644) (lf 7047274535) (lf 7047274535)) (lf 3326245))) (node (node (node (lf 11074084997) (lf 3375481) (lf 11074084997) (lf 11074084997)) (node (lf 12416491657) (lf 8264852997332330070040) (lf 12416491657) (lf 12416491657)) (node (lf 132505178595473) (lf 1004379691844468744) (lf 132505178595473) (lf 132505178595473)) (node (lf 140203773485263) (lf 1062942981286101034) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 15944059559941) (lf 1134996726496591896) (lf 15944059559941) (lf 15944059559941)) (node (lf 368657) (lf 1116987273641295900) (lf 368657) (lf 368657)) (node (lf 8120901657) (lf 130856850292846) (lf 8120901657) (lf 8120901657)) (node (lf 1040503) (lf 130853293113386) (lf 1040503) (lf 1040503))) (node (node (lf 12013707411) (lf 1080969471201927232) (lf 12013707411) (lf 12013707411)) (node (lf 137450900242586) (lf 131951999451166) (lf 137450900242586) (lf 137450900242586)) (node (lf 123709890896033) (lf 1099005866588143720) (lf 123709890896033) (lf 123709890896033)) (lf 1148553160883421374)) (node (node (lf 10478164998020038606868) (lf 1008885487810871312) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 15503843527) (lf 9150512907644345892928) (lf 15503843527) (lf 15503843527)) (node (lf 13282196226605860044900) (lf 8707628891700623392780) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3195197))) (node (node (node (lf 11208302727) (lf 3408255) (lf 11208302727) (lf 11208302727)) (node (lf 1417261) (lf 8265006119719660945432) (lf 1417261) (lf 1417261)) (node (lf 1728659) (lf 1004392886252634124) (lf 1728659) (lf 1728659)) (node (lf 7584161873) (lf 12751994942) (lf 7584161873) (lf 7584161873))) (node (node (lf 2080514063) (lf 116561319460892) (lf 2080514063) (lf 2080514063)) (node (lf 16443187379) (lf 1144024264971190300) (lf 16443187379) (lf 16443187379)) (node (lf 680011) (lf 950357389050527782) (lf 680011) (lf 680011)) (node (lf 136905641238745) (lf 15570108476) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14295408773) (lf 14228414548) (lf 14295408773) (lf 14295408773)) (node (lf 69823350956063) (lf 9372026940224896368670) (lf 69823350956063) (lf 69823350956063)) (node (lf 1892515) (lf 8707493781512778776584) (lf 1892515) (lf 1892515)) (lf 3178765)) (node (node (lf 8191210140627843104910) (lf 8264916043329066860560) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 128107132035269) (lf 113263120072776) (lf 128107132035269) (lf 128107132035269)) (node (lf 16712016073) (lf 8707908114877520871436) (lf 16712016073) (lf 16712016073)) (lf 3375433)))) (node (node (node (node (lf 1106053) (lf 3375457) (lf 1106053) (lf 1106053)) (node (lf 352291) (lf 139647641436176) (lf 352291) (lf 352291)) (node (lf 100949364644899552838074382) (lf 139652204838996) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13429734148749317144620) (lf 8781505941087655018510) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10268778631) (lf 13087408144) (lf 10268778631) (lf 10268778631)) (node (lf 59927477723149) (lf 9298086838244058185752) (lf 59927477723149) (lf 59927477723149)) (node (lf 581655) (lf 1004403881503293454) (lf 581655) (lf 581655)) (node (lf 68727597867109) (lf 936838887815741476) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1140973581) (lf 1116999920575774750) (lf 1140973581) (lf 1140973581)) (node (lf 11437512784544570687526) (lf 1117024657037197340) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 2056347) (lf 950363987328352312) (lf 2056347) (lf 2056347)) (node (lf 2089211) (lf 134154378182736) (lf 2089211) (lf 2089211))) (node (node (lf 88520954929301) (lf 1135030262339436640) (lf 88520954929301) (lf 88520954929301)) (node (lf 106115624272032) (lf 9371873825534146887724) (lf 106115624272032) (lf 106115624272032)) (node (lf 16443580645) (lf 8560145008904202862600) (lf 16443580645) (lf 16443580645)) (lf 3522845))) (node (node (node (lf 872488965) (lf 3195245) (lf 872488965) (lf 872488965)) (node (lf 11611185285) (lf 927825091356753944) (lf 11611185285) (lf 11611185285)) (node (lf 53331750412305) (lf 9298239993616737894484) (lf 53331750412305) (lf 53331750412305)) (node (lf 69826572574823) (lf 936838893184614436) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 5033271307) (lf 878296495538143256) (lf 5033271307) (lf 5033271307)) (node (lf 909351) (lf 10603446300) (lf 909351) (lf 909351)) (node (lf 2023575) (lf 1062972117538930708) (lf 2023575) (lf 2023575)) (node (lf 16712114405) (lf 1044928579018129450) (lf 16712114405) (lf 16712114405))) (node (node (lf 114909770817677) (lf 1144021519279570988) (lf 114909770817677) (lf 114909770817677)) (node (lf 16711622809) (lf 8265006123018195828766) (lf 16711622809) (lf 16711622809)) (node (lf 778271) (lf 1071979319612260414) (lf 778271) (lf 778271)) (lf 1139548161054703836)) (node (node (lf 1946378259) (lf 83572547584016) (lf 1946378259) (lf 1946378259)) (node (lf 954873085387358340) (lf 7822320312737077985344) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15638257863) (lf 936836692819181580) (lf 15638257863) (lf 15638257863)) (lf 3244337))) (node (node (node (lf 13221601413) (lf 3473785) (lf 13221601413) (lf 13221601413)) (node (lf 101166211170440) (lf 9371657641756916432920) (lf 101166211170440) (lf 101166211170440)) (node (lf 132506252353681) (lf 950350789967396872) (lf 132506252353681) (lf 132506252353681)) (node (lf 1080995317913796814) (lf 855785095008075832) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 9887652997286160605194) (lf 107212987154460) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 925713) (lf 927847081589604380) (lf 925713) (lf 925713)) (node (lf 14564368537) (lf 1826976) (lf 14564368537) (lf 14564368537)) (node (lf 17114783987) (lf 7231979461982978293816) (lf 17114783987) (lf 17114783987))) (node (node (lf 15944596496403) (lf 1135012670153392192) (lf 15944596496403) (lf 15944596496403)) (node (lf 68723839311901) (lf 8265069173412979130398) (lf 68723839311901) (lf 68723839311901)) (node (lf 1013431976714764448) (lf 1099008065611399276) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3227907)) (node (node (lf 10551960965571011592206) (lf 1143993478645252112) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 57729259987013) (lf 8855392024062220468288) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175145191) (lf 101164465455116) (lf 16175145191) (lf 16175145191)) (lf 3350935))) (node (node (node (lf 11208417415) (lf 3539327) (lf 11208417415) (lf 11208417415)) (node (lf 7315234859) (lf 9371810764144247308312) (lf 7315234859) (lf 7315234859)) (node (lf 102762089264516544363790356) (lf 116007872462860) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507057856721) (lf 13959954512) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 81605370651179753903570950) (lf 131954482479132) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 16443187365) (lf 16107044892) (lf 16443187365) (lf 16443187365)) (node (lf 614427) (lf 1044951123167608870) (lf 614427) (lf 614427)) (node (lf 1121531563521802424) (lf 16375513148) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 204823) (lf 16107724912) (lf 204823) (lf 204823)) (node (lf 8523341855) (lf 105564659515436) (lf 8523341855) (lf 8523341855)) (node (lf 1990851) (lf 765699906710355976) (lf 1990851) (lf 1990851)) (lf 3293453)) (node (node (lf 106113677910169) (lf 9371720687753653223440) (lf 106113677910169) (lf 106113677910169)) (node (lf 8560262142083443769540) (lf 138551887888456) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315742763) (lf 134149814779916) (lf 7315742763) (lf 7315742763)) (lf 3440975)))) (node (node (node (node (lf 1597573) (lf 3490145) (lf 1597573) (lf 1597573)) (node (lf 1400995) (lf 9371954874934276915216) (lf 1400995) (lf 1400995)) (node (lf 131405532717199) (lf 139653010145376) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104396091621) (lf 130851414065166) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9731907717) (lf 1080953530431176720) (lf 9731907717) (lf 9731907717)) (node (lf 130303739076749) (lf 8855446045267516456984) (lf 130303739076749) (lf 130303739076749)) (node (lf 1827033) (lf 1071972719321268238) (lf 1827033) (lf 1827033)) (node (lf 13724936103172250681444) (lf 11006345252) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1140957193) (lf 900814488306286627) (lf 1140957193) (lf 1140957193)) (node (lf 11437512784544167936022) (lf 1144050653250650140) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 8389402717) (lf 12348710968) (lf 8389402717) (lf 8389402717)) (node (lf 68727329366077) (lf 134156257230956) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 119307817394325) (lf 1135039058432458864) (lf 119307817394325) (lf 119307817394325)) (node (lf 581699) (lf 9298113870836938735660) (lf 581699) (lf 581699)) (node (lf 15906676933) (lf 129751499767816) (lf 15906676933) (lf 15906676933)) (lf 3473695))) (node (node (node (lf 1409392645) (lf 3285391) (lf 1409392645) (lf 1409392645)) (node (lf 15503515783) (lf 1116976278524887064) (lf 15503515783) (lf 15503515783)) (node (lf 62127843385361) (lf 9372026976508780085344) (lf 62127843385361) (lf 62127843385361)) (node (lf 8523735147) (lf 855775199403425830) (lf 8523735147) (lf 8523735147))) (node (node (lf 13624254603) (lf 13087473688) (lf 13624254603) (lf 13624254603)) (node (lf 4228210727) (lf 1116979577059786780) (lf 4228210727) (lf 4228210727)) (node (lf 5973385289) (lf 14966489108) (lf 5973385289) (lf 5973385289)) (node (lf 16980549845) (lf 7674728333653995716650) (lf 16980549845) (lf 16980549845))) (node (node (lf 936836693155233932) (lf 13087801408) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 16711622809) (lf 9371810767442782191646) (lf 16711622809) (lf 16711622809)) (node (lf 1826975) (lf 14161576004) (lf 1826975) (lf 1826975)) (lf 14093884496544902398014)) (node (node (lf 10671579283) (lf 9297843639466133225488) (lf 10671579283) (lf 10671579283)) (node (lf 1630279) (lf 113262583201856) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 738667308729532428) (lf 16040911015) (lf 16040911015)) (lf 3277107))) (node (node (node (lf 7231862348606289805445) (lf 3219847) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 127555698213000) (lf 7822194189957278826520) (lf 127555698213000) (lf 127555698213000)) (node (lf 1080987069898670224) (lf 855758701561626632) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1974385) (lf 107762877497404) (lf 1974385) (lf 1974385))) (node (node (lf 95117487743109) (lf 107213926793244) (lf 95117487743109) (lf 95117487743109)) (node (lf 1369155863667114000) (lf 1135012667535654940) (lf 1369155863667114000) (lf 1369155863667114000)) (node (lf 16711885001) (lf 122606552842276) (lf 16711885001) (lf 16711885001)) (node (lf 66528440393785) (lf 107764488110136) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 46731190509573) (lf 1144021520621748288) (lf 46731190509573) (lf 46731190509573)) (node (lf 1423205656064000028) (lf 9150539910550412492830) (lf 1423205656064000028) (lf 1423205656064000028)) (node (lf 1892581) (lf 15973638254) (lf 1892581) (lf 1892581)) (lf 3318163)) (node (node (lf 86441664369572064459407374) (lf 8264852992934283558928) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 57729259986953) (lf 9298167925027583557696) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905372803301) (lf 1098955282677465100) (lf 136905372803301) (lf 136905372803301)) (lf 3506497))) (node (node (node (lf 13745036271623) (lf 878285499884830736) (lf 13745036271623) (lf 13745036271623)) (node (lf 33538124898317) (lf 9150485864056349065240) (lf 33538124898317) (lf 33538124898317)) (node (lf 134704470204565) (lf 14161117196) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507124990160) (lf 15570567272) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 113809185431687) (lf 774706000279396382) (lf 113809185431687) (lf 113809185431687)) (node (lf 134152768077988) (lf 1008919572671741980) (lf 134152768077988) (lf 134152768077988)) (node (lf 1810643) (lf 1098994318696153126) (lf 1810643) (lf 1810643)) (node (lf 2056315) (lf 8560226103384309628990) (lf 2056315) (lf 2056315))) (node (node (lf 10268893331) (lf 17046986878) (lf 10268893331) (lf 10268893331)) (node (lf 17114325151) (lf 8855337969871575646252) (lf 17114325151) (lf 17114325151)) (node (lf 1876069) (lf 6272631650169745866760) (lf 1876069) (lf 1876069)) (lf 3391763)) (node (node (lf 123708011454623) (lf 8855301925681393827856) (lf 123708011454623) (lf 123708011454623)) (node (lf 8560262142083443769480) (lf 9298167929425630068808) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16846266603) (lf 936836692953399310) (lf 16846266603) (lf 16846266603)) (lf 3375445)))) (node (node (node (node (lf 1597575) (lf 3260771) (lf 1597575) (lf 1597575)) (node (lf 1315106069726666786) (lf 9298275985030361579536) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 8781650092566125297806) (lf 138555109113976) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1135039063399416036) (lf 7674611227969055965204) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10268844169) (lf 1135014318145765392) (lf 10268844169) (lf 10268844169)) (node (lf 1062944631225090188) (lf 9150666008041444212760) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1728711) (lf 950349691261059092) (lf 1728711) (lf 1728711)) (node (lf 16712114419) (lf 765703200144965670) (lf 16712114419) (lf 16712114419))) (node (node (lf 79724190736521) (lf 954870334929666092) (lf 79724190736521) (lf 79724190736521)) (node (lf 8120639513) (lf 7822194193255813709854) (lf 8120639513) (lf 8120639513)) (node (lf 8389369885) (lf 116011630624828) (lf 8389369885) (lf 8389369885)) (lf 14020088513050138345532)) (node (node (lf 6789122479188201341064) (lf 1135043456478969976) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1613893) (lf 9298167914032467279916) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 7674485122781442850828) (lf 15369543845) (lf 15369543845)) (lf 3195173))) (node (node (node (lf 4630683653) (lf 3178869) (lf 4630683653) (lf 4630683653)) (node (lf 15637733541) (lf 7084261376612771282968) (lf 15637733541) (lf 15637733541)) (node (lf 132505178595529) (lf 9298276037806919712880) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192090831) (lf 855777398426681386) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 11476885643) (lf 1080947480969371672) (lf 11476885643) (lf 11476885643)) (node (lf 7449436175) (lf 11543085084) (lf 7449436175) (lf 7449436175)) (node (lf 8120967257) (lf 14161281084) (lf 8120967257) (lf 8120967257)) (node (lf 8523817079) (lf 114360618450986) (lf 8523817079) (lf 8523817079))) (node (node (lf 3422740499) (lf 1008911880586788928) (lf 3422740499) (lf 3422740499)) (node (lf 104465551409306) (lf 9150485867354883948574) (lf 104465551409306) (lf 104465551409306)) (node (lf 1585320401457348696) (lf 1062977069569114216) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 140204310388927)) (node (node (lf 1269899) (lf 864770297587531792) (lf 1269899) (lf 1269899)) (node (lf 98531217785703672605851654) (lf 136352327729216) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 90169349013516) (lf 1908841) (lf 1908841)) (lf 3424567))) (node (node (node (lf 4764803079) (lf 3441021) (lf 4764803079) (lf 4764803079)) (node (lf 11611234443) (lf 9297933715856727310360) (lf 11611234443) (lf 11611234443)) (node (lf 679955) (lf 1004380791624548364) (lf 679955) (lf 679955)) (node (lf 7584211049) (lf 130852622024764) (lf 7584211049) (lf 7584211049))) (node (node (lf 94567664820362) (lf 109964249595932) (lf 94567664820362) (lf 94567664820362)) (node (lf 1990835) (lf 1008916274136809500) (lf 1990835) (lf 1990835)) (node (lf 761939) (lf 1071972720797663268) (lf 761939) (lf 761939)) (node (lf 13872496543863466033208) (lf 1062957271447273532) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 117108257235091) (lf 1144024267454660680) (lf 117108257235091) (lf 117108257235091)) (node (lf 4362592287) (lf 9298167906335885885470) (lf 4362592287) (lf 4362592287)) (node (lf 1876131) (lf 720652915320127496) (lf 1876131) (lf 1876131)) (lf 3211529)) (node (node (lf 105014166282391) (lf 9371657637358869921808) (lf 105014166282391) (lf 105014166282391)) (node (lf 57729796874249) (lf 9372026958916594040896) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241481) (lf 8707745985290935238668) (lf 15638241481) (lf 15638241481)) (lf 3293509))) (node (node (node (lf 40133852274697) (lf 878288798419763216) (lf 40133852274697) (lf 40133852274697)) (node (lf 3020201997) (lf 116558433779736) (lf 3020201997) (lf 3020201997)) (node (lf 9002984002601856041108) (lf 122606285078542) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7852679219) (lf 16375873652) (lf 7852679219) (lf 7852679219))) (node (node (lf 711647915559436422) (lf 864780749256523806) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 134152767963284) (lf 1144027563506122780) (lf 134152767963284) (lf 134152767963284)) (node (lf 1827019) (lf 1004410480452206634) (lf 1827019) (lf 1827019)) (node (lf 8523833459) (lf 8781587035567761784900) (lf 8523833459) (lf 8523833459))) (node (node (lf 10671546503) (lf 1117009268907638868) (lf 10671546503) (lf 10671546503)) (node (lf 4362592313) (lf 113261241024556) (lf 4362592313) (lf 4362592313)) (node (lf 7047258149) (lf 93467615510536) (lf 7047258149) (lf 7047258149)) (lf 3375385)) (node (node (lf 123708011454609) (lf 109960827043856) (lf 123708011454609) (lf 123708011454609)) (node (lf 1053955576127045770) (lf 123159127523406) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943819) (lf 90169483231246) (lf 16040943819) (lf 16040943819)) (lf 3539285))))) (node (node (node (node (node (lf 90119) (lf 3391835) (lf 90119) (lf 90119)) (node (lf 1008911880453030032) (lf 131951059927056) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 100948774286038799349235726) (lf 131955623329876) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68727060930667) (lf 101164599672846) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9740205143287027277828) (lf 864780748316999696) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 33538124849165) (lf 139648178307096) (lf 33538124849165) (lf 33538124849165)) (node (lf 974931) (lf 950357387439915022) (lf 974931) (lf 974931)) (node (lf 9224480056519836713138) (lf 8707628904894762926116) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 927828394254614662) (lf 1080950779503992862) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 3422871575) (lf 1117015860944044060) (lf 3422871575) (lf 3422871575)) (node (lf 1728667) (lf 1062965522482430002) (lf 1728667) (lf 1728667)) (node (lf 2072827) (lf 129756331606096) (lf 2072827) (lf 2072827))) (node (node (lf 10330573028832560988180) (lf 1117015863829921888) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12953567416) (lf 138550008840236) (lf 12953567416) (lf 12953567416)) (node (lf 7852564517) (lf 1044909887320457224) (lf 7852564517) (lf 7852564517)) (lf 3375389))) (node (node (node (lf 1597587) (lf 3309929) (lf 1597587) (lf 1597587)) (node (lf 15369347237) (lf 864774695634042904) (lf 15369347237) (lf 15369347237)) (node (lf 62127843434569) (lf 8855446078252865290324) (lf 62127843434569) (lf 62127843434569)) (node (lf 1135039063399366828) (lf 130851816718356) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 1138699) (lf 774702701744513048) (lf 1138699) (lf 1138699)) (node (lf 909355) (lf 9372080980121890029592) (lf 909355) (lf 909355)) (node (lf 1826967) (lf 950363984912433172) (lf 1826967) (lf 1826967)) (node (lf 139104933028053) (lf 828755793951522858) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 114909770817679) (lf 1116987273641295907) (lf 114909770817679) (lf 114909770817679)) (node (lf 16711688377) (lf 9371720695450234617886) (lf 16711688377) (lf 16711688377)) (node (lf 794719) (lf 134154579509308) (lf 794719) (lf 794719)) (lf 139105000128748)) (node (node (lf 7969822190145161560200) (lf 5829855753602429288464) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 117111478853765) (lf 9298276000423524368428) (lf 117111478853765) (lf 117111478853765)) (node (lf 6912794663) (lf 765699906978791436) (lf 6912794663) (lf 6912794663)) (lf 3162411))) (node (node (node (lf 13221568645) (lf 3408249) (lf 13221568645) (lf 13221568645)) (node (lf 15637880997) (lf 8855148807692109463576) (lf 15637880997) (lf 15637880997)) (node (lf 132506252353737) (lf 1004380791356112904) (lf 132506252353737) (lf 132506252353737)) (node (lf 140203773452495) (lf 11409817642) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 24740957921293) (lf 1135014318682636312) (lf 24740957921293) (lf 24740957921293)) (node (lf 925741) (lf 1135001672419213340) (lf 925741) (lf 925741)) (node (lf 15101272277) (lf 1310803) (lf 15101272277) (lf 15101272277)) (node (lf 16712130803) (lf 134151828045866) (lf 16712130803) (lf 16712130803))) (node (node (lf 12013723795) (lf 1080971125838446656) (lf 12013723795) (lf 12013723795)) (node (lf 1126004372394033306) (lf 136350046027806) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 123709622460577) (lf 15570985064) (lf 123709622460577) (lf 123709622460577)) (lf 9408965512754617893054)) (node (node (lf 10478164998020038606860) (lf 1080943082922541072) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 13893165191) (lf 9298086860234290741312) (lf 13893165191) (lf 13893165191)) (node (lf 13282160193960349040712) (lf 93467883945996) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3244349))) (node (node (node (lf 13355786375) (lf 3441023) (lf 13355786375) (lf 13355786375)) (node (lf 3020251173) (lf 8855301930079440338968) (lf 3020251173) (lf 3020251173)) (node (lf 1744981) (lf 950350790235832332) (lf 1744981) (lf 1744981)) (node (lf 132507192107241) (lf 1062957274937262148) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 43432789811215) (lf 123151745048604) (lf 43432789811215) (lf 43432789811215)) (node (lf 12013838485) (lf 13825064988) (lf 12013838485) (lf 12013838485)) (node (lf 1007699) (lf 950360687585460262) (lf 1007699) (lf 1007699)) (node (lf 136905641238713) (lf 1099008059235991612) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 954846693886673028) (lf 14227767363) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 516127) (lf 9298275992726942973982) (lf 516127) (lf 516127)) (node (lf 1990891) (lf 76974940848136) (lf 1990891) (lf 1990891)) (lf 3195149)) (node (node (lf 8191210140627843072142) (lf 8855211853688846254096) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 114912455598217) (lf 116561655005256) (lf 114912455598217) (lf 114912455598217)) (node (lf 9150666052579048063176) (lf 127552744914956) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3424585)))) (node (node (node (node (lf 1138821) (lf 3408225) (lf 1138821) (lf 1138821)) (node (lf 417827) (lf 9150512881256066826256) (lf 417827) (lf 417827)) (node (lf 131405666967755) (lf 131956428636256) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104396091627) (lf 104463134605326) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 110511187370119) (lf 1008895936393117712) (lf 110511187370119) (lf 110511187370119)) (node (lf 95119232770189) (lf 8265096191712208519192) (lf 95119232770189) (lf 95119232770189)) (node (lf 974871) (lf 116008006680590) (lf 974871) (lf 974871)) (node (lf 68727597867093) (lf 1044925280483246116) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1140973577) (lf 1134996726899245086) (lf 1140973577) (lf 1140973577)) (node (lf 11437512784544570687510) (lf 1135039055815114780) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 9224371956932425629850) (lf 950367285863284792) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2056435) (lf 8781713156148537688168) (lf 2056435) (lf 2056435))) (node (node (lf 88520954929289) (lf 1135030259721961539) (lf 88520954929289) (lf 88520954929289)) (node (lf 12953518240) (lf 8265096202707324796972) (lf 12953518240) (lf 12953518240)) (node (lf 15638241477) (lf 104462731952136) (lf 15638241477) (lf 15638241477)) (lf 3359007))) (node (node (node (lf 1409359877) (lf 3244397) (lf 1409359877) (lf 1409359877)) (node (lf 15369347237) (lf 954846689523630104) (lf 15369347237) (lf 15369347237)) (node (lf 62127843434513) (lf 9372026969911710318676) (lf 62127843434513) (lf 62127843434513)) (node (lf 69826572574799) (lf 1044925284241702948) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 9597722763) (lf 864780748853870616) (lf 9597722763) (lf 9597722763)) (node (lf 516111) (lf 927828389891653660) (lf 516111) (lf 516111)) (node (lf 9076798002143725928598) (lf 1071972719723921428) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16712114389) (lf 1062942977796046890) (lf 16712114389) (lf 16712114389))) (node (node (lf 114909770817673) (lf 900825489529700416) (lf 114909770817673) (lf 114909770817673)) (node (lf 12953526425) (lf 8855301933377975222302) (lf 12953526425) (lf 12953526425)) (node (lf 1843423) (lf 14161526846) (lf 1843423) (lf 1843423)) (lf 139104597410012)) (node (node (lf 1946378251) (lf 8264825971336519286800) (lf 1946378251) (lf 1946378251)) (node (lf 1026930679425286276) (lf 8855337980866691924032) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638257831) (lf 1062937482385784844) (lf 15638257831) (lf 15638257831)) (lf 3260721))) (node (node (node (lf 11074183301) (lf 3506553) (lf 11074183301) (lf 11074183301)) (node (lf 127555698213028) (lf 7379472332187444281368) (lf 127555698213028) (lf 127555698213028)) (node (lf 1080987069898670280) (lf 1004393985495842824) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1144046262788374734) (lf 1062950677867495480) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 9887652997285959254020) (lf 94560953065500) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 4362444817) (lf 1008911876090232860) (lf 4362444817) (lf 4362444817)) (node (lf 15101272265) (lf 950350791846445092) (lf 15101272265) (lf 15101272265)) (node (lf 17114783975) (lf 7674701319752812838968) (lf 17114783975) (lf 17114783975))) (node (node (lf 46730922074131) (lf 1135012667535679552) (lf 46730922074131) (lf 46730922074131)) (node (lf 68723570745373) (lf 8855364983772758523934) (lf 68723570745373) (lf 68723570745373)) (node (lf 1013431976714698912) (lf 1099008066416705644) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3260675)) (node (node (lf 10551960982613777399830) (lf 6346391609265000529936) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 40136939708425) (lf 9298113881832055013440) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835915977) (lf 882782497342455820) (lf 136904835915977) (lf 136904835915977)) (lf 3375425))) (node (node (node (lf 13356032135) (lf 1597475) (lf 13356032135) (lf 13356032135)) (node (lf 33538124898341) (lf 7822320290746845429784) (lf 33538124898341) (lf 33538124898341)) (node (lf 102762974726248130400632852) (lf 122604942229516) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1085498367919587536) (lf 1062977066146562152) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 87420906365067) (lf 136352529055772) (lf 87420906365067) (lf 87420906365067)) (node (lf 16443187349) (lf 16643981340) (lf 16443187349) (lf 16443187349)) (node (lf 1007643) (lf 1062965521677123622) (lf 1007643) (lf 1007643)) (node (lf 9187586568371679461560) (lf 7674728344649111994430) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 188435) (lf 16644595832) (lf 188435) (lf 188435)) (node (lf 12953575583) (lf 109962706092076) (lf 12953575583) (lf 12953575583)) (node (lf 1990819) (lf 828750301493657608) (lf 1990819) (lf 1990819)) (lf 3326221)) (node (node (lf 123705863954585) (lf 105562780467216) (lf 123705863954585) (lf 123705863954585)) (node (lf 7969930299079227113608) (lf 139651399532616) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 8255299691) (lf 81373390077966) (lf 8255299691) (lf 8255299691)) (lf 3457359)))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 1138823) (lf 1138823)) (node (lf 1466531) (lf 9150666003643397701648) (lf 1466531) (lf 1466531)) (node (lf 131405532684431) (lf 136355548954736) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507057823917) (lf 134149948997646) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 110510650499205) (lf 1080971122617221136) (lf 110510650499205) (lf 110510650499205)) (node (lf 95119165653132) (lf 9150593950447406153752) (lf 95119165653132) (lf 95119165653132)) (node (lf 1777863) (lf 1071979316391034894) (lf 1777863) (lf 1777863)) (node (lf 13724936101522781798484) (lf 104464611000356) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 44531361882121) (lf 11544059948) (lf 44531361882121) (lf 44531361882121)) (node (lf 1515577) (lf 1144052852273938460) (lf 1515577) (lf 1515577)) (node (lf 6510321693) (lf 14161477688) (lf 6510321693) (lf 6510321693)) (node (lf 14020088513050675347548) (lf 134156391448686) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 101715631349897) (lf 1135039060579942512) (lf 101715631349897) (lf 101715631349897)) (node (lf 1614019) (lf 9371900847131911159852) (lf 1614019) (lf 1614019)) (node (lf 15906676901) (lf 130851011411976) (lf 15906676901) (lf 15906676901)) (lf 3490079))) (node (node (node (lf 2483134469) (lf 3482023) (lf 2483134469) (lf 2483134469)) (node (lf 126455045701766) (lf 1134990677302804504) (lf 126455045701766) (lf 126455045701766)) (node (lf 62128917192721) (lf 9298276029010826690656) (lf 62128917192721) (lf 62128917192721)) (node (lf 8523735143) (lf 11141382182) (lf 8523735143) (lf 8523735143))) (node (node (lf 10403045515) (lf 954870333587488792) (lf 10403045515) (lf 10403045515)) (node (lf 2886000655) (lf 1134993975837704220) (lf 2886000655) (lf 2886000655)) (node (lf 8120901717) (lf 122606687879206) (lf 8120901717) (lf 8120901717)) (node (lf 16443547861) (lf 8560172049193664806954) (lf 16443547861) (lf 16443547861))) (node (node (lf 936836693155233928) (lf 927847087293972544) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 12819259563) (lf 7600959365160463040542) (lf 12819259563) (lf 12819259563)) (node (lf 1843297) (lf 1062972121565462608) (lf 1843297) (lf 1843297)) (lf 14093884496544365527102)) (node (node (lf 10671579275) (lf 9371630615761105649680) (lf 10671579275) (lf 10671579275)) (node (lf 5302198343) (lf 116561118134336) (lf 5302198343) (lf 5302198343)) (node (lf 16577781927) (lf 7231862344203410636812) (lf 16577781927) (lf 16577781927)) (lf 3309875))) (node (node (node (lf 1105927) (lf 3375485) (lf 1105927) (lf 1105927)) (node (lf 127555698196616) (lf 8264916047727113371672) (lf 127555698196616) (lf 127555698196616)) (node (lf 8855446076609906933904) (lf 1062972116733624328) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 62129856946281) (lf 114359947362364) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 774698310208405636) (lf 105557411520540) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1466419) (lf 1144019866924613660) (lf 1466419) (lf 1466419)) (node (lf 14564270233) (lf 950363985986175012) (lf 14564270233) (lf 14564270233)) (node (lf 66528440295481) (lf 12751192124) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10182728842672787832836) (lf 13423370312) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11658900736126696652828) (lf 9298113863140357341214) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 1925349) (lf 15973736558) (lf 1925349) (lf 1925349)) (lf 3326211)) (node (node (lf 88521357615247) (lf 8855148803294062952464) (lf 88521357615247) (lf 88521357615247)) (node (lf 57729796874309) (lf 9371954901322555981888) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789388489) (lf 9395732492) (lf 132506789388489) (lf 132506789388489)) (lf 3522881))) (node (node (node (lf 40133852209159) (lf 89619861569552) (lf 40133852209159) (lf 40133852209159)) (node (lf 59927477723179) (lf 9298059816646293913624) (lf 59927477723179) (lf 59927477723179)) (node (lf 9003002018649834406084) (lf 14966423564) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507124957392) (lf 1071986464424575084) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 113810124972175) (lf 774708756708950046) (lf 113810124972175) (lf 113810124972175)) (node (lf 134152768077972) (lf 1080977167783411740) (lf 134152768077972) (lf 134152768077972)) (node (lf 1810635) (lf 14161330214) (lf 1810635) (lf 1810635)) (node (lf 8523849851) (lf 114361960628286) (lf 8523849851) (lf 8523849851))) (node (node (lf 10671562903) (lf 17047249022) (lf 10671562903) (lf 10671562903)) (node (lf 139650863194270) (lf 9150485875051465343020) (lf 139650863194270) (lf 139650863194270)) (node (lf 7315726437) (lf 7231889363602151653384) (lf 7315726437) (lf 7315726437)) (lf 3178773)) (node (node (lf 106113677861009) (lf 9150449830861283524624) (lf 106113677861009) (lf 106113677861009)) (node (lf 8560262142083443753096) (lf 9372026963314640552008) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906726091) (lf 1062937482520002574) (lf 15906726091) (lf 15906726091)) (lf 3391829)))) (node (node (node (node (lf 1204363) (lf 3309923) (lf 1204363) (lf 1204363)) (node (lf 10773348923200854310916) (lf 9372062961325334003728) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8781650092566125265038) (lf 139654620758136) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9298240007368016167084) (lf 101165002326036) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 110511187435657) (lf 1144021517400522768) (lf 110511187435657) (lf 110511187435657)) (node (lf 129753983254668) (lf 9298239960631389061144) (lf 129753983254668) (lf 129753983254668)) (node (lf 2023635) (lf 950350790772703252) (lf 2023635) (lf 2023635)) (node (lf 139104664576213) (lf 93469628776486) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 88520417992845) (lf 1008900880973791267) (lf 88520417992845) (lf 88520417992845)) (node (lf 66524816023577) (lf 8264916051025648255006) (lf 66524816023577) (lf 66524816023577)) (node (lf 15101305045) (lf 127557509644348) (lf 15101305045) (lf 15101305045)) (lf 14020088509751603462204)) (node (node (lf 7969714099905612644488) (lf 1135043453861691459) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11953940559313576148996) (lf 9371954890327439704108) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9003074085041038983332) (lf 78074720927756) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3227941))) (node (node (node (lf 4630814725) (lf 3195253) (lf 4630814725) (lf 4630814725)) (node (lf 12416508041) (lf 7379409281792660979736) (lf 12416508041) (lf 12416508041)) (node (lf 114912858284177) (lf 9372063014101892137072) (lf 114912858284177) (lf 114912858284177)) (node (lf 140203907735783) (lf 882798996190953514) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 13624500363) (lf 1080971123154092056) (lf 13624500363) (lf 13624500363)) (node (lf 4228177935) (lf 954857684640038940) (lf 4228177935) (lf 4228177935)) (node (lf 6510288921) (lf 14966587452) (lf 6510288921) (lf 6510288921)) (node (lf 991351) (lf 8707908131370195288106) (lf 991351) (lf 991351))) (node (node (lf 3422773267) (lf 1008913531800387648) (lf 3422773267) (lf 3422773267)) (node (lf 137451705614506) (lf 9298059819944828796958) (lf 137451705614506) (lf 137451705614506)) (node (lf 1585320401457348688) (lf 1062977070374420584) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 1148555360443678942)) (node (node (lf 33537050976269) (lf 900799095143366672) (lf 33537050976269) (lf 33537050976269)) (node (lf 13893181639) (lf 138551351017536) (lf 13893181639) (lf 13893181639)) (node (lf 66528037642343) (lf 91268860657676) (lf 66528037642343) (lf 66528037642343)) (lf 3506487))) (node (node (node (lf 4764852231) (lf 3506557) (lf 4764852231) (lf 4764852231)) (node (lf 15772000427) (lf 9371720692151699734552) (lf 15772000427) (lf 15772000427)) (node (lf 1745107) (lf 116009215295500) (lf 1745107) (lf 1745107)) (node (lf 7584211025) (lf 1310780) (lf 7584211025) (lf 7584211025))) (node (node (lf 94567463469188) (lf 1335324) (lf 94567463469188) (lf 94567463469188)) (node (lf 16308920467) (lf 1080973869248479260) (lf 16308920467) (lf 16308920467)) (node (lf 761931) (lf 14161313828) (lf 761931) (lf 761931)) (node (lf 113643491687329514818043960) (lf 13153894460) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14295408787) (lf 1144024269602144328) (lf 14295408787) (lf 14295408787)) (node (lf 8523358271) (lf 9371954882630858309662) (lf 8523358271) (lf 8523358271)) (node (lf 1925351) (lf 6272523563778688778248) (lf 1925351) (lf 1925351)) (lf 3227913)) (node (node (lf 105014166282383) (lf 7379472327789397770256) (lf 105014166282383) (lf 105014166282383)) (node (lf 99135754527527676485877828) (lf 9298276011418640646208) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136905372803273) (lf 107761535320076) (lf 136905372803273) (lf 136905372803273)) (lf 3342661))) (node (node (node (lf 9739988966106397196292) (lf 774698303698001936) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7315234853) (lf 123155503644696) (lf 7315234853) (lf 7315234853)) (node (lf 9003002017000365523092) (lf 950349690858405902) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 111830139851395719213236274) (lf 91270471270436) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 7600770206283894702214) (lf 878307491057238046) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 4228325427) (lf 1008922871206674460) (lf 4228325427) (lf 4228325427)) (node (lf 2056415) (lf 1071979318270083114) (lf 2056415) (lf 2056415)) (node (lf 8523833451) (lf 130855037943876) (lf 8523833451) (lf 8523833451))) (node (node (lf 711652314142883974) (lf 1135023667417153620) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4362575929) (lf 116559775957036) (lf 4362575929) (lf 4362575929)) (node (lf 7852630117) (lf 7010591485112017682440) (lf 7852630117) (lf 7852630117)) (lf 3408153)) (node (node (lf 864779649745617040) (lf 8855337954478412857360) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1695823) (lf 131955220676686) (lf 1695823) (lf 1695823)) (node (lf 16040943787) (lf 747675607495917582) (lf 16040943787) (lf 16040943787)) (lf 3359063))))) (node (node (node (node (node (lf 155659) (lf 3440987) (lf 155659) (lf 155659)) (node (lf 303139) (lf 136349106503696) (lf 303139) (lf 303139)) (node (lf 100949364644900102929465358) (lf 136353669906516) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727060930661) (lf 855761998687207438) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 84122371432583) (lf 878307490117713936) (lf 84122371432583) (lf 84122371432583)) (node (lf 59927477723173) (lf 7822347312344609701912) (lf 59927477723173) (lf 59927477723173)) (node (lf 778263) (lf 1004400582968360974) (lf 778263) (lf 778263)) (node (lf 2007157) (lf 93469494558756) (lf 2007157) (lf 2007157))) (node (node (lf 1187857) (lf 1080950779504255006) (lf 1187857) (lf 1187857)) (node (lf 7986372647) (lf 1135030259721961500) (lf 7986372647) (lf 7986372647)) (node (lf 2056395) (lf 14161428530) (lf 2056395) (lf 2056395)) (node (lf 17114816755) (lf 9003083079038570184784) (lf 17114816755) (lf 17114816755))) (node (node (lf 84628054252196339615170568) (lf 1117015865977405536) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 106115624272032) (lf 139649520484396) (lf 106115624272032) (lf 106115624272032)) (node (lf 6778560549) (lf 9127297032) (lf 6778560549) (lf 6778560549)) (lf 3391773))) (node (node (node (lf 7158066364012550996100) (lf 3342697) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351813) (lf 900803493189877784) (lf 1351813) (lf 1351813)) (node (lf 44535523123217) (lf 9150593983432754987092) (lf 44535523123217) (lf 44535523123217)) (node (lf 1957999) (lf 90170691387428) (lf 1957999) (lf 1957999))) (node (node (lf 1006739467) (lf 774708756306296856) (lf 1006739467) (lf 1006739467)) (node (lf 516135) (lf 774706000279355420) (lf 516135) (lf 516135)) (node (lf 2023623) (lf 1044951121959649300) (lf 2023623) (lf 2023623)) (node (lf 16980582645) (lf 855777391849996330) (lf 16980582645) (lf 16980582645))) (node (node (lf 88520417976457) (lf 1116987273641484332) (lf 88520417976457) (lf 88520417976457)) (node (lf 1515673) (lf 105563719991326) (lf 1515673) (lf 1515673)) (node (lf 778319) (lf 1728572) (lf 778319) (lf 778319)) (lf 139105000128732)) (node (node (lf 1269787) (lf 6346364587667236257808) (lf 1269787) (lf 1269787)) (node (lf 125908377182341) (lf 9372062976718496792620) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040927463) (lf 828750301762093068) (lf 16040927463) (lf 16040927463)) (lf 3309867))) (node (node (node (lf 10000375941) (lf 3424633) (lf 10000375941) (lf 10000375941)) (node (lf 15637717129) (lf 9150296712871999160344) (lf 15637717129) (lf 15637717129)) (node (lf 123709085524113) (lf 116009215262728) (lf 123709085524113) (lf 123709085524113)) (node (lf 9372026984762366017742) (lf 11946688562) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 80999653353768227677749252) (lf 1144003925751349272) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 532497) (lf 1144008871808172060) (lf 532497) (lf 532497)) (node (lf 14564368585) (lf 1728672) (lf 14564368585) (lf 14564368585)) (node (lf 17114800375) (lf 11945869362) (lf 17114800375) (lf 17114800375))) (node (node (lf 7748434236364146507923) (lf 1116998271643877440) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35738221912093) (lf 138549069316126) (lf 35738221912093) (lf 35738221912093)) (node (lf 1013431976714764496) (lf 1071986467847127148) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3162371)) (node (node (lf 10478164998020038557708) (lf 1116971880478375952) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 8486430125394151096454) (lf 9371873836529263165504) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136905372803303) (lf 97865930522636) (lf 136905372803303) (lf 136905372803303)) (lf 3277117))) (node (node (node (lf 11208351879) (lf 3473791) (lf 11208351879) (lf 11208351879)) (node (lf 4094009387) (lf 9150449835259330035736) (lf 4094009387) (lf 4094009387)) (node (lf 64327135043605) (lf 1004393985764278284) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192107217) (lf 13154648132) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 5301739535) (lf 123158389325852) (lf 5301739535) (lf 5301739535)) (node (lf 16443138213) (lf 14227767324) (lf 16443138213) (lf 16443138213)) (node (lf 679963) (lf 116009617293350) (lf 679963) (lf 679963)) (node (lf 1121531563521933528) (lf 15838576700) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1237015) (lf 14228676692) (lf 1237015) (lf 1237015)) (node (lf 1040447) (lf 9372062969021915398174) (lf 1040447) (lf 1040447)) (node (lf 1925315) (lf 720654014831771656) (lf 1925315) (lf 1925315)) (lf 3244301)) (node (node (lf 8191210140077751713934) (lf 9150359758868735950864) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 128106595131529) (lf 123158724870216) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449976939) (lf 9003074034455920082956) (lf 7449976939) (lf 7449976939)) (lf 3457353)))) (node (node (node (node (lf 1204357) (lf 3440993) (lf 1204357) (lf 1204357)) (node (lf 1351843) (lf 8855446040869469945872) (lf 1351843) (lf 1351843)) (node (lf 114912858300559) (lf 136354475212896) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507057873069) (lf 8781587005880947834894) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 13490004103) (lf 1008913528579162128) (lf 13490004103) (lf 13490004103)) (node (lf 130303739125925) (lf 9150539907251877609496) (lf 130303739125925) (lf 130303739125925)) (node (lf 103367511432038938879508502) (lf 950363984509779982) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 66528306045013) (lf 1062939679261163556) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 44531361898505) (lf 1135014319085289502) (lf 44531361898505) (lf 44531361898505)) (node (lf 11437512781245633052694) (lf 1144046255204073500) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 1810525) (lf 1071972722139840568) (lf 1810525) (lf 1810525)) (node (lf 2056427) (lf 129757942218856) (lf 2056427) (lf 2056427))) (node (node (lf 101715631349911) (lf 1135030264486920288) (lf 101715631349911) (lf 101715631349911)) (node (lf 1597507) (lf 8855392013067104190508) (lf 1597507) (lf 1597507)) (node (lf 15638241445) (lf 8707745983091911983112) (lf 15638241445) (lf 15638241445)) (lf 3408159))) (node (node (node (lf 2483101701) (lf 3309933) (lf 2483101701) (lf 2483101701)) (node (lf 1368103) (lf 1008889885857382424) (lf 1368103) (lf 1368103)) (node (lf 62128917192777) (lf 9150666047623862812768) (lf 62128917192777) (lf 62128917192777)) (node (lf 8523751535) (lf 1062939682751217700) (lf 8523751535) (lf 8523751535))) (node (node (lf 10403029131) (lf 878307490654584856) (lf 10403029131) (lf 10403029131)) (node (lf 909375) (lf 1008893184392282140) (lf 909375) (lf 909375)) (node (lf 1777753) (lf 1098994317488193556) (lf 1777753) (lf 1777753)) (node (lf 139104664461525) (lf 11408998442) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 720655664502898824) (lf 900827140743299136) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16711688377) (lf 9150449838557864919070) (lf 16711688377) (lf 16711688377)) (node (lf 1827023) (lf 1062965523690389572) (lf 1827023) (lf 1827023)) (lf 2089087)) (node (node (lf 2080595987) (lf 8855121781696298680336) (lf 2080595987) (lf 2080595987)) (node (lf 8412670170696942895236) (lf 9150485886046581620800) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577847527) (lf 10738565132) (lf 16577847527) (lf 16577847527)) (lf 3309873))) (node (node (node (lf 13221666949) (lf 3539321) (lf 13221666949) (lf 13221666949)) (node (lf 127554490237064) (lf 94568200896536) (lf 127554490237064) (lf 127554490237064)) (node (lf 1008921229322158224) (lf 1004396184519131144) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1144046262788341966) (lf 12349341752) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 9887652997286160605188) (lf 94568939094044) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 7583670289) (lf 1080969471201902620) (lf 7583670289) (lf 7583670289)) (node (lf 16711950553) (lf 1004396186398179364) (lf 16711950553) (lf 16711950553)) (node (lf 1144050661371822310) (lf 8707718987882426777656) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 46731190509587) (lf 1135014321366990912) (lf 46731190509587) (lf 46731190509587)) (node (lf 1423172670715166748) (lf 9298086841542593069086) (lf 1423172670715166748) (lf 1423172670715166748)) (node (lf 1013431976446263456) (lf 15839420524) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3285391)) (node (node (lf 10551960982613777399822) (lf 7084261372214724771856) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 57729796874311) (lf 9371900858127027437632) (lf 57729796874311) (lf 57729796874311)) (node (lf 16712016103) (lf 1044912086343712780) (lf 16712016103) (lf 16712016103)) (lf 3408193))) (node (node (node (lf 7305658333200028598407) (lf 684626310546522128) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 24741897609229) (lf 8265042148516679974936) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311307415701) (lf 1062965519932293132) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507124990184) (lf 1071984265401319528) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 113809185431691) (lf 138551552344092) (lf 113809185431691) (lf 113809185431691)) (node (lf 16443023509) (lf 16912449564) (lf 16443023509) (lf 16443023509)) (node (lf 104576584825608356753915930) (lf 1071972720931880998) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1121531562716496056) (lf 8560172060188781084734) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 253975) (lf 16912769148) (lf 253975) (lf 253975)) (node (lf 17114341567) (lf 7822320301741961707564) (lf 17114341567) (lf 17114341567)) (node (lf 1597603) (lf 1062937482117349384) (lf 1597603) (lf 1597603)) (lf 3162383)) (node (node (lf 106113677910161) (lf 7600923328666862616592) (lf 106113677910161) (lf 106113677910161)) (node (lf 8560226109437932765320) (lf 8265096218100487585864) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449960523) (lf 765699907113009166) (lf 7449960523) (lf 7449960523)) (lf 3539279)))) (node (node (node (node (lf 1204359) (lf 3539297) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 9298239956233342550032) (lf 1351717) (lf 1351717)) (node (lf 8781650092566125297862) (lf 138554572243056) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104396091565) (lf 1098966279941685268) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10268778629) (lf 1134986279256350736) (lf 10268778629) (lf 10268778629)) (node (lf 129753983303844) (lf 9298167903037351002136) (lf 129753983303844) (lf 129753983303844)) (node (lf 2023641) (lf 14161133582) (lf 2023641) (lf 2023641)) (node (lf 139104933028083) (lf 114360215797796) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5435957261) (lf 13087637548) (lf 5435957261) (lf 5435957261)) (node (lf 4362543129) (lf 7379472335485979164702) (lf 4362543129) (lf 4362543129)) (node (lf 8389369941) (lf 14966784056) (lf 8389369941) (lf 8389369941)) (lf 14020088513050675347516)) (node (node (lf 119307817394313) (lf 1144046259834699888) (lf 119307817394313) (lf 119307817394313)) (node (lf 1630403) (lf 8855446056262632734764) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 134149546344456) (lf 16443547845) (lf 16443547845)) (lf 3522847))) (node (node (node (lf 4630618117) (lf 3359091) (lf 4630618117) (lf 4630618117)) (node (lf 12416508069) (lf 1143997876691763224) (lf 12416508069) (lf 12416508069)) (node (lf 12396716473473078722576) (lf 9372063005305799114848) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 8523735119) (lf 828755800662409258) (lf 8523735119) (lf 8523735119))) (node (node (lf 11476787339) (lf 1008913529116033048) (lf 11476787339) (lf 11476787339)) (node (lf 7449436199) (lf 1144001175226662940) (lf 7449436199) (lf 7449436199)) (node (lf 5973385241) (lf 122606956314666) (lf 5973385241) (lf 5973385241)) (node (lf 9298276040563618513108) (lf 107763548586026) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 936836693155217544) (lf 954868685058244672) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 12819194011) (lf 7822320294045380313118) (lf 12819194011) (lf 12819194011)) (node (lf 12986944728738600517712) (lf 1071979320820219984) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 14093884494345342271550)) (node (node (lf 1302683) (lf 711647907975233552) (lf 1302683) (lf 1302683)) (node (lf 6912811079) (lf 123158187999296) (lf 6912811079) (lf 6912811079)) (node (lf 15503777959) (lf 8707601870102859120652) (lf 15503777959) (lf 15503777959)) (lf 3326259))) (node (node (node (lf 1006706695) (lf 3391869) (lf 1006706695) (lf 1006706695)) (node (lf 1400875) (lf 8855211858086892765208) (lf 1400875) (lf 1400875)) (node (lf 1080987069898621072) (lf 1071979315988381704) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 62129856946257) (lf 127554087092284) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 79174300680324) (lf 107215269134364) (lf 79174300680324) (lf 79174300680324)) (node (lf 1378164161560985618) (lf 13422362652) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 16711884953) (lf 1062965521542905892) (lf 16711884953) (lf 16711884953)) (node (lf 66528306077753) (lf 936856480001851452) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10182981046450943836164) (lf 954873085252239432) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1564735) (lf 8855446048566051340318) (lf 1564735) (lf 1564735)) (node (lf 1990885) (lf 16376291444) (lf 1990885) (lf 1990885)) (lf 3350935)) (node (node (lf 105014166282395) (lf 9150296708473952649232) (lf 105014166282395) (lf 105014166282395)) (node (lf 44535120437257) (lf 9150666030031676768320) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175145189) (lf 104463000387596) (lf 16175145189) (lf 16175145189)) (lf 3547567))) (node (node (node (lf 13745036271621) (lf 107212047613968) (lf 13745036271621) (lf 13745036271621)) (node (lf 59926403964941) (lf 9371846792941266337816) (lf 59926403964941) (lf 59926403964941)) (node (lf 8117540287063797563540) (lf 950340894765252622) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132506990739664) (lf 15839002732) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 113810124955787) (lf 774706001822973982) (lf 113810124955787) (lf 113810124955787)) (node (lf 1098979476094877844) (lf 1117005965339246620) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 2056413) (lf 14966636582) (lf 2056413) (lf 2056413)) (node (lf 8389615731) (lf 127556100358206) (lf 8389615731) (lf 8389615731))) (node (node (lf 10268893319) (lf 1008922877850550356) (lf 10268893319) (lf 10268893319)) (node (lf 1581121) (lf 9298059827641410191404) (lf 1581121) (lf 1581121)) (node (lf 7852597349) (lf 7674611221371986198536) (lf 7852597349) (lf 7852597349)) (lf 3277077)) (node (node (lf 123705863905425) (lf 9298023783451228373008) (lf 123705863905425) (lf 123705863905425)) (node (lf 15772278987) (lf 9372062992111659581512) (lf 15772278987) (lf 15772278987)) (node (lf 15906726059) (lf 1071944681774759950) (lf 15906726059) (lf 15906726059)) (lf 3424597)))) (node (node (node (node (lf 1335435) (lf 3342691) (lf 1335435) (lf 1335435)) (node (lf 1315106069256880132) (lf 9372080975723843518480) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8781650092016033906830) (lf 139654889193596) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1080994218402152620) (lf 1062930883168141332) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 13490069641) (lf 107212584484888) (lf 13490069641) (lf 13490069641)) (node (lf 352295) (lf 9372026936926361485336) (lf 352295) (lf 352295)) (node (lf 1728663) (lf 1004396185324437524) (lf 1728663) (lf 1728663)) (node (lf 16980549875) (lf 855775192826740774) (lf 16980549875) (lf 16980549875))) (node (node (lf 114908697059469) (lf 1008900885470511148) (lf 114908697059469) (lf 114908697059469)) (node (lf 1405189058732695576) (lf 8855211861385427648542) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 16980386013) (lf 129756532932668) (lf 16980386013) (lf 16980386013)) (lf 139105067245805)) (node (node (lf 7969822190145161576596) (lf 1144052854756982908) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 97926681115941660810297348) (lf 9150666019036560490540) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449944167) (lf 6051198665889813790732) (lf 7449944167) (lf 7449944167)) (lf 3260709))) (node (node (node (lf 9463472261) (lf 3228021) (lf 9463472261) (lf 9463472261)) (node (lf 15637880999) (lf 86871619387416) (lf 15637880999) (lf 15637880999)) (node (lf 132506252353743) (lf 9372081028500401651824) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192058063) (lf 936842191719497770) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 7453250302387237781643) (lf 1116982327987077144) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7449403407) (lf 1008900880973791260) (lf 7449403407) (lf 7449403407)) (node (lf 8120901705) (lf 122608298491966) (lf 8120901705) (lf 8120901705)) (node (lf 8523800691) (lf 127554758180906) (lf 8523800691) (lf 8523800691))) (node (node (lf 82814444134824463330082835) (lf 1080969471201902627) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 137451705614490) (lf 116558836432926) (lf 137451705614490) (lf 137451705614490)) (node (lf 1585320401457315920) (lf 1071984268823871592) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 1148555360443547838)) (node (node (lf 10478020865789331144716) (lf 9663905808) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 15503794375) (lf 139650862661696) (lf 15503794375) (lf 15503794375)) (node (lf 66528037642341) (lf 765688906493804556) (lf 66528037642341) (lf 66528037642341)) (lf 3178809))) (node (node (node (lf 9597689991) (lf 3359103) (lf 9597689991) (lf 9597689991)) (node (lf 15771984011) (lf 105563317338136) (lf 15771984011) (lf 15771984011)) (node (lf 1728707) (lf 122606285062156) (lf 1728707) (lf 1728707)) (node (lf 7584194665) (lf 1044939577892864062) (lf 7584194665) (lf 7584194665))) (node (node (lf 94567664820356) (lf 1597468) (lf 94567664820356) (lf 94567664820356)) (node (lf 12416606373) (lf 1117002666804314140) (lf 12416606373) (lf 12416606373)) (node (lf 1007709) (lf 14966620196) (lf 1007709) (lf 1007709)) (node (lf 13872496543862660726840) (lf 1044949469739221052) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10268876933) (lf 13826023502) (lf 10268876933) (lf 10268876933)) (node (lf 4362592287) (lf 9150666011339979096094) (lf 4362592287) (lf 4362592287)) (node (lf 1990887) (lf 630578718649188360) (lf 1990887) (lf 1990887)) (lf 3293449)) (node (node (lf 8191075032088930599054) (lf 94567664025616) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 99135754527527676485877768) (lf 9372062987713613070400) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16712081641) (lf 8560226075896518934540) (lf 16712081641) (lf 16712081641)) (lf 3293511))) (node (node (node (lf 79791760533807327459983364) (lf 774708755769425936) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4094009357) (lf 131951596797976) (lf 4094009357) (lf 4094009357)) (node (lf 729159) (lf 950350790370050062) (lf 729159) (lf 729159)) (node (lf 16577896691) (lf 765702100633337892) (lf 16577896691) (lf 16577896691))) (node (node (lf 927820697673220230) (lf 10940039198) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 3825623079) (lf 1080980466318344220) (lf 3825623079) (lf 3825623079)) (node (lf 1826971) (lf 1099000916034355242) (lf 1826971) (lf 1826971)) (node (lf 17114833147) (lf 8707908152260916215888) (lf 17114833147) (lf 17114833147))) (node (node (lf 1253401) (lf 1144030866671910996) (lf 1253401) (lf 1253401)) (node (lf 1441187619047702584) (lf 123156845821996) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315693637) (lf 101164197019656) (lf 7315693637) (lf 7315693637)) (lf 3424537)) (node (node (lf 1008894837821472912) (lf 113259361976336) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 61028331806735) (lf 138552290541646) (lf 61028331806735) (lf 61028331806735)) (node (lf 15772246187) (lf 765690006005432334) (lf 15772246187) (lf 15772246187)) (lf 3424599))))))
set_option maxRecDepth 524288 in
private def p34810 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1acc2908726a0eb0d641bf5071835214ac838507382a2061281ec52b06d240f2838c5150a76202c430878d20df0d9478e506d8646066a835c323071941a625d85150a75419e3998fff0a754196225854ca097218442f904aa0c715dc2a8881f0f961edc155813b86160c4409d82d6a0c314cc1b98f2688f3058423c505f897e41762e086de9fcb14a41b58fe48a6f12e42178536a0b7118428650599e36009a82bc4430839412e29486c32095415624c90509f9f183438187229f53070c7d48fcea0a314cc828503d8dea40f478e5053897210c429c44a3894612ac828c36d1e4d413e29084789fd714547f54f9588ba3e52826cfeb02d2205c0e687978fae1e5a825c3670e6541262858726a08f1e4418687bb90921eea822c515097a3fac0c29043901e4106424877ea07f1b243628570a07b06947f74fb79f6e073281dc6f506963f9a81cc51f206f1c143935035891e1dec43087fc90271f343e98861102a1e3440981cd09c214ea7f3c35d1fce3fc27dacfb510bd20fe420883ea04314a428a9020a06714c41b881e10a161cfa805d00b0f1940c6208864a8e0f1c243838570a05f007406e502d88c21c1c342502b8a621c2c1b98744a05303d420c502788ba11e242ac5130a4a202c42a853d0cc21c6a812c37d1c9511d622e8474a04720544094f838be219947c15021897a400c29d501f82d606127d6c1a902d23eb40e64f2f9e5e061280ec17b078212b280dc51f0e4d3f0e2e98fc2a03314ac07181d0a02f1a6c3558570a0271b1c29886970d461bfc809501586963972809c73d202318e431e8570a01f149478f880b10c21e3478e500d89ae067a804c5292011402e430880a9f9f14a47e750098a76202c4308fcf8f1a217c7e74fe38a523f8a7e8c51b1fa1401e0da80ed03bd3f5625b84591fa9401678f900386fe204c40a87d2a00305241784fd789a6177437747f59fae1fd27ffc80b1ffb218442f4ffb8bba19da7fcc6f51e3e202c7fbc86110be3fba7fac10903813fce37a8ff18a521b0c1ae87329fdf14a436183690e653f461b18fd09fdb177433a4feb897a14ea7f4c7331fcf217c43087cd06fd3f9631787349fc7144c7d88fd910ae120442c880d0a753f86361835d1fb13f1e2968fc69fbf0ef41f94fdd90b2215a3fbc8490fed3f6e22c84b108da3d0478f4fd98a521bd47d8873310ae3f5e42c88629fab11b40c28fd38fea21643be4fd18a521bd47d8885710b21e3c4318fcf839a12343994fcd8f1a2184405853a9f971c2c363853106de1cfa7e4c7f510b21e3a7e3c4cf1f7d3f162d3873c9f871b1c29885c70ae21c2431c873c9f831a5c35185708f2b20543ca478790b21e1a7dfc51f0a953ef625586ea9f77204c40a884c9f730d6c7958fb786fe1e347dac8610f993ece29886c70e7d3ec637a87189f5f06a47958fad83863eae3c68fa990c21e127d3c1751e4d189629686249f4b1b1c35684c90dd5087601e821c9f470c7426181889f4302c47b44f9f8b6e16d42564f9d8bfa19227cdc84d0f0320543c04f99816203527c1c5890c3d20c6418879a81bf16b47c140db81b6003406f4f7d869e1e767be879c9edf16cc2fe8f6f04693d5624a84971ea91f1e41987c69f2f169c3244f958a3a11e27c9c4d30bc61bb27c8c0b704c10e861c883a09f1f3c6c06e4f8d801603ea3edc8090fb53e2e1c88467073d3e26103858504353e1e053810b018d1bc626384ac8dd31ba424b86f0904721044114f85837606e40134f8380ce08d23b2c8530ec91d1e3a380089f03019c130855d04693dfe0dc833e8e931d240044f7d90821f127bdc65b0b8520f641e885310411ec626384788f0721443d847598eb21e0a392c72509ee1cb21d8c39507613de603684ac9eef1d94418c8530f511d5e3ab8830905320a43054069872e01a420a85b1078d3dd630d8f738be617d428647b38bee09823a7c74f0f65166e1ca80510b360eb23bcc39500a2166c1d747538ea61de23d2c8510f493dc62fb861e9edf0054130476b90121daa7b6c7670fb321043ec4f6b90821e727b4c5fd04c1189628e84c50a91188631085550c493d9e430878c9ecb16342f24103891e1e4442487fe8203040400a810293ff3d9c7b289fe9ecf27fc5f4842d17c53d96219842717f927fe4ff8a05084a27ea7b1c2530496163c2f24f61817a14327afc6810b161ada7aec5710c7e187a7adc5b31eb317c43284f57908e21243e84f558a5a151439e8507082d1f9e41a87e69ea714b426684470a913d46296845d098a12b27a7c52d099e152a79bc52f1e6d3d362fe864a9e970d0c7a4c70f0e1a15c27a3c1b5004d0fd61df83c104690fbe1fa849507dd17e62fd85f90a193d1626a81a09e8713540d14f41901a3cfe42c87f48f1307043fb88490f113cf628a81c10a721e1c42c880c9e770fe420f4f35899a14b421c8f3509ea151a79cc32702c20682243c48d090e1cca79bc3bd08393cd61de852d08721062327c70b0e811936327855d0c993cce29584c302d20c740e88f3183123cbe3c688610ef50cf639981a58f2a2054434419b834a12640cd433b867a142c19d4f2d8b161792795c52b03523c8a794c6110c3215c2793c1b703c13c96261831b0db53c8e1ad8f1c9e430c9c0d04f1f8a4a12c4288853a9e3b05bc0e64f1b815e02cc2864f19840e087278bc04701ad) (ReplayFast.packedGroup 6 0x430e2f186e8a0d30c5480f5057809e0eb23a4c7490191414e31783670e6d411689883dea03b178c1f74fe58dea3f927edc58d07511d2e114822707611d263a58766829b00b40a680810e921d6a7e8c51d0a953eb60228f818b260eb27b7c041008a11da7aec06509593cf6343814908f53ce6293912e90c3132c89148598be23d72429c4d72239214629290449027149440948498a563eb2423c5251e7921062888fda90730d2c7e848378632430a419c52f20ad20ae2929052843b161c10e48278a4a41a240ec5332039206e1098f80903315fc1d0481584263dba404c4cb1e71073e29581ce8a7f149429f42d7841a0b5a12cc20b04b10e761c8839c873f0e441cf421b840e086a202c527080911b622c846c88d31164234453d8a4a14f2399c5290e65074e29581d2839714ac0e541d18a56074239ac5290e691cc629487308e7314a439c440b8a4e102a204c5270811100e2938402880f149c203421f840e087a10cc20704311dce40a87728e9721043a5475d90821d723a4c8530e911f0e42987c28f37214c3cd480790a620aa3efc8490fbd200e42488468fc321643f0475590b21d523e5c861100504fe430813e8ee31f2c3b848058f96209a3eec7cb0fb90eee40483ba8ebf20243af477790661dda400c85110011d1e42887468edf21443b7467d907219f2401c8370cf9154640d8550900320642a847ff903a1542277c80709dd1f8640284ee891f200c24747df8ffe123a3b9c801091d0eee3ef83ba8ee31f841dd413f8ee204fa3aac773027d00263aa80088e9b1d34004474b8e96002229bc5250a6d44fe0b781cd8a56073289ec4bd0a73149429c513b82ea078239bc5290e6d3c9635e8f249e4714ac7914fc58a623f1287fc4d521fd44e60fd90949f4f14cc7d34fbf8a623efa06fc21101bd3e461098f909f43084c7d043f584220fd289bc5b31e99193e298864e9e7714bc79d43a9872a0ea21d7c395075d1a162308684828f118c0a34235842208d22a6c52d0a99152e296854a8a9314b42a445478a5a151a23ec45d08f911de22e847688f7117423d43fb87320fea1d5c39507550eb61ca83ac883314bc20c454f8a5a153a1e3c397078d09861098260883714bc20d44178a5e105a20ec52f0839107e297841e8e8b14c43a2473d8a621cf23a0c5310e81079629981e483bf14cc0ef4f278a663c9a0f0c53303c1078e29981e28e7f14c439f47438a621d0a89ac6ff1f6540b6365902ca26705cc0ce51318b761ba20f3c53303cd44be0e584eb080944b62ee86e6a257423436d512982d60c427e2c6cd1f89449e357869d20214496306908a8e5b184c358872ca247067c0d1815b010d401e2999006a24314b426984450a9d21763fc885ca23f14cc1ab8fa6a23b1b1c195911b8dd61bbc34d8fc29fd714947f5511981da03c4013509f8986146c84f511782ea418229dc5250a7544560d4906ea22706a481e511186ce419a887c52b02d20732886ca5702a22e3a885c6a70dd544260a49026a20f05240cf51018e061c042b847e590921f9286ad0d50dd11f5e30991008eff1dfc42487d106fd1e2e3eb878aa20b147c87751038a3e4192880c60d0ae143fe0ba81e9013a067287ec51f210143ee2dd8674a1f31b7c421885f90c214a442f8732a1ef14b47df5009a012120c240833ca1eb1a9c879c32b0dd1419629681f120c940a629983bd087a40a2878c6bd0dbd11e6265847888d7116423550ef8a5a152c2a390ed889607f2875c51921d305447ea50e7876a0f7a872c149209f132482750e386b64362870cf830e49437e10782f29f9b14540d48fcca1bb1b1c3754fcd8a563f3479150db8f221eec1884751801220243a8478d901621843c68f2aa1b314540d4904d8a56413223cc6b308f13da61098f68a1af05a40c250d58cca1c9278ec52b06d23c72869c459029211b2867c515035214ac86790d1901621843c6906f8a5641ba867c4bb0a754336254819c8ff320543fc47e990c21fa23d9c2130f65432e28f90c98e0a1a9c39350c78a3e426629681ed2131431627684df0385413e22e904ea1870d741bf4fbd89323ef2860c6c90b8e1b9a85fc4ad0dce17741e347b188ba148435987b0a17b398c1bc8e5c903f0cac3538725103e1baa827c6a5209d42ee3dc880aa0e712dc839447988ba148423c47b782ea14cc0f481df0346067c07687b6903f184c306903e8f6f0564043413b8aa204ec40f87cb0f6d3cde21d8f369f6f14ac7db50b988ba11e2854c6bb0dea0d847f44857a152215a19ec529067942ae26190aaa16f130c28d845902a21a3423690b5a1261b6a7f4c5291fd142ce3438726a13f11640a8909ea163058c0ae8026a15f148439550ad8d0e1c92833c5250a261bd483350ab830a3e6c36d50a990b22112853c51902a205a47ea433d867a0732852c4cb033d41ee298907aa14713dc27c833ea143116484fc68d08d942762969098a1371044080509989a2152a84bc09d1e8542562969064a1273cfc42240878122021c01350918d763f623dcc8610f71423e42286daa11b3ff442147fd90c21ff4247508b8d961b342b850898e4e1ca42f885910c3d421e16a830ca10b1f041a9508389da3fba840c52d088a13342a347d58fae1f5241ac8670fdb20d43f6507f82a21a347ea507d8d0e40da83dc6ff0e7d41e603d8188a0ef)) (q (ReplayFast.packedGroup 6 0x203479f846d0d0e11ac40790411016149422c81ef02d621440c183151f9648745928b1706071b0c1e687fc827f49bc55d81c903fe0c0c09f8a5303524b3c5c6413f820e293c0a8813f173647145cc413f82d2054428c81a921b23fac428880b101a203c7b387871e7e41040e581c108d6060c053803100ae04fc3a4d157174904fe1c8815108b2427c49282fd027e1d22181cabb16d60c0c5298b8d21b23f2c1b58b9486072aec9378b6b0606295494e8a5a86072dac7e58b7702d205445ce8851062a0c0a968c1a9259f41bc7b3880b1fd52dde0d4903d06d243645cd430382d2054428c84590a5607245ce90d91fd62144181880b101a203c3fe8f3f208211b423581830d0e0f3490e8b76a59b1dec7b39294a597479c20452c989ea151a963c32107094b1637f90130d8e44d439e838121a94b0e16d8570a08b20344078f3f0fca410482252c18d0e200c79252bf8162098295ecf1f2577475c40552b9808a0ec295bc3990a194ad61908252a56703a40e552b1a0463c7a957cfbb1e3d40661b59018a55b144429c52ab8c82105a954d00b1e3d4a9e0d28736a1131bfc1c090890e814a9637f86c7226a1cf41c090dd0dde1ca435186970b4e4a02951c1690dea1aec8e652a18bb21ba294fc68d237944463619110a53b3fe47e58a5c96ef2c5c5bb8ff916f14a6e2d38706a53312ac0f34f9b80f63e6a94bc5a70b1615c294ac36520314a4e383873ca523420c52e836f20f54a3e2ff80bd04c14a363de87bb0f2a4a2e4329082a5131aec36d52878ba2176c2b85285972a420c58d52838b224a062f88570a4ff3eec79247ff8ffe1f6c1ce527d8e160cfa93dc6f50d761c5436c86550e6149e67b6839ca43f039490f8406a4ef07240ff527581ca072a90ec071030248748915273901e410440587b902d606140c4814900e20bd412982d5045e0c3a938c3651da149be9378a53097a2e32937c4b709622952936c7dd0f4549ae32286430ae149a60d48f1ca4cf06a40e65265878e12b2849d0930db147763f5886523b9495640187e50fbe1b7c1ef8167062a4952931c7df10c9498607181cea4bf178422283f2a4bb1e5c427525b909a4966811853aa4af200c36d525580e2068a929c3bd082d49468808722a2fb1e1c7ee917c87bb200c3f283dc838706a40e1524fa04614f2926c08b02ee48aa925c6132249492624b84ab0339491e02583aa833f12ac0cf524589ae177c921c3330ddd49060798026a31b4634236523f80ce08d2414c801105148f636386eea2371b1c88d523b823a106291cd00b0a7148de04d819aa46b1bfc919c6c70e7948c624a84a9034148be3619180a45b17642b8522b89ae0ccc0d05173876a45ca914c2f11ebe0bea913c4ab034520463f68810a44b05d40d1522382de4642910c5bb0db1487e27581caa43b0e6c235521b8be2187a7e8c4c51fa14866031824ca42f05ac8a75215899a11142a752138f0e0702897d043225d484603d91aea2af05ac8ab520f8bbe1ba2906c5a70c95482e85a846ca4131a1c236520780960eb2902c52902d61b0c3b988690e61480e20188350e6148067b78254a3ff05a4072818323fb410479c51fb815a03628fcc4ab03c147de2ef91f586521ba28f9c3b501ca47cc79c514da29a11b28f9c7e507bd470e8e19072a3e31c1439151ef80be028a7cdc5c11f3547b61b991e8a3d71ab419486eaa3d31c2c39f51e78fda1e4a8f2c7050a19434e34390d2a08b11b40c18687091641128f1c6f50e61478628f8546a3bf1fa47fe91dd8806476e2748730a3b313b439943a5874a0fb28ebcf671ffa420e8418f1ca3ab0fdc31d8416a3a7201c41051d18dea473e35d8730a39b038c1b581d1034a1cca7cdd1af1f3643c28e5c041014547263bd8ffd06ce1cca8e3c151238b0c6c84751c38eb221aa8e0c55f0d6d46fe05b8f689e731e443f58f38a37b46bc7cd8f24a3770da48d18feea3731aec39951b78c6e1cda884c687221146d62fc841307f543c618d90f0a3670ef420c51b1a182440439351af82d60c6c0c451ad8d76419a8d5c3b5080946a602283aaa34f12a420c51a5815a03728d1c86923431e540e8518fa31e1fca8cfc4cf0a8d467624a85468f13146c0a88789213d466e1b590d8a33305a40d481caa32f06dc0f351958dea1c528c9c5110d1a3c7c7a08468a323145429d81a91016463e7b381caa31b3cfc406853aa31708bc1275189881220d439a5187863606128c2c179004d460e35d91818dea1cca8bfc1b703bd45f68628718a247134c2f1912307e145ee0388182a2f3165c1d65177876a10228bac51f0a9945ce3188408a11f12dc346851708da3f5479f848d211d45c6267854ea2df1af425b84590d1a145c7928843108a1ff479f83cd08d120c678c883105a545b62758404a2d7144434691698a723d04236516782f2051a8b2c5b30469458e23e91618b360bea8afc6ff0e814576887879510d2456e3178736a2b30eec3ff5157863641ca369c6d3091d45562668546a2a70f4c3fe51518b1a0eb28a7c4c302a2427c8a6cfd30305452e05880dc87bb0f7436c51498a3a13142a351478d0e3c923bac7470ee945163468f24a28306248209140a2873eec29f43dd89120f728a0c80f0a7d44f637f873ca24f449c39e513187a61b7a897c5152279448e25386eca23b11d481381630759) (q (ReplayFast.packedGroup 6 0x203c78f45bf862a0e040b585be922b204420445bf82a214647ea86870b7e1c920d5c1ab163116fe5c38915122e492c83d407796d600240398b8100ee248c48f92c5173901de5b58abb001249bc0398b8102a2146403b8f4103de16fc4f58ba516f217743144f4196d62aec0398009170206ac744cb2511ea23e49624077870244d45c34073a4de2aec0048b6b00e601dc52a911114b504fe34686da80ef49bc03b813e974b01ec415843120892dde26985dd07d501de937807724de2e945bb8b1d1c3b0c94489c36d0709220e0b58850827f2e5c441832502a2146478f880d1e7e11b4343846b101e4104405852908b205ac36188510ffa244c0c14073a4de2dac0398a5514b629747e58a590d1a3c7c407880306de1af409f86da80e72aec937800900e62daa3ffcfc30dd10bf62d6823480e7054417e80731e3e203c820862b03561ffc4eec371258d220e4418b9e85fb277417e8ba582a2146478f880d1e7e11b4343816b10a227a618a920e93bb3f2c5d14883972e220c5d0407793ba05ac18d807693bb2e648888ba48fff1ffc5904913879a48745b948839e3e3d0484f407782a2423c4288b9a80132aec5b5800900ee294c4418912924f1aec490c36b22b9220e28f81f31636194c8658b9111062e5493487911006451c81b4883a1120c6c441491383e62c6c4898b95035240f45c9491394a607cc58d8fcb12262e4248ec00d0145244e18d832111070dbc938407796d6002403b8aba90ff41f442dc169035212dc0a88519229a11b43f987fb1ece1e2c7fa81ca860749a43ca886906d21b0c8ad407780ee0c0c527474982a214643a489eb1faa1bfc8594303896e054428f851903e6194c181881b0d86432c590831b10b5206e25b81510a3e14640d48f1d0f1e3cfc9049036860712dc0a8851f0a3207cc18188f511f22c9440d8b2106361af442dd07d2415206e28f881a86070c0c382851f096e054428c831b0d7a42cc9054303970605a40d484b702a214645c3913506060d5c34381cd1f9211b2423c51f03f621fc44189e713d6206e26792a480ef01dc52747f79f9627aa03bc15103e607ec03b86f78dee1fdc3ffd1c516451fde0b492cd22ad1f2e0b481a90f12427c8a78109231d1bde36889e90e92423a03bc1f300ee181e58c81ad835240f45c2407797063f2c5c3400995762dac00481ad24de2e3428a860700ee2e42303cb8d0a2a49bc329853b10163d9c7fe8fcb250a1a9c19285bd8c0e1ba20d6c1ad001249bc55d86f70b7a293a3b8c0b7004d16f628c871116d605442de8b9902d60c6c7ea83211c3a3b241a88705036e0db419f87c505ca3dac7c48e888b7b05440f7851908b2194c78f880b101a203c79f904108da11ac343839b0ee218ac3e587f710361c94292816b06361b0c0c187fd00e201ec1d9836d0c0e16f45ba83f10b2a12643ff825090373c7c407904102a214644068f3f08da1a1c0c281670e0a06dc1b6834103ce3e442fb87248fff1c140db834103ce1fe605b881a8fef455c4f347cb9e3e203c82090688ee33c7c0a8880f20820dc483483848e930c6c4f346f796d61bdc52a8b1d1732455c3bd8f671ffa420c37c8b9c8def3c7c4058ffd1ece2dac37b8a392106297437cc3210d211bde78f880f20822dac0a8816b10a20c5433e862b0d230dbc1c2467d9e3e0544428880b1ffa3d9c18d9083164118ae8ab8ba68c531a9c37446078b7a18162c48724860744d41c086e90e4a162439286ff0d8e486c39e41ad96d6002455d926f035a07bc5bf85190ca63c7c4068f3f060611b40a486a7064a0bec39285950b790c0e3438a4f0b7e3c7c4068f3f0a320544235880f20821e1c405852508b205ac3b8907303060c0c0e045bf86e244d22dec705036e0db41a08f710e4906b60d68b7e85fb3f2c5ce41ad96323c7c40581ab1ffa3d9c84192910d8e29720d5c15102d243644288357027f0c541c24009a4de2aec5b5813f05fa00245c88b8d24de2e4c28d80778a76203c4018a530d7a0c6c79290f10d0e16ec190927280132dac0048a5500e72e6c8e38b9880133c7c407904100121d2452d40099e3e203c401880d1fba3cfc4058ffd0a32116400488a5115228e452c868d232649ec35e846d14ba1b640a983710e1617042df85bd036e0cfc16a80730dee1be43ff40738e2a1f2c30287fe80133c7c4079041101a3cfc28c8151213e11b42358b21124a249c34881ef02d6279c0c1843500ee01ec03980090226211a004c1ab035a00243ee839c85fb2dac17e8b8d172649bc7e5911117290bf69378b6b05fa295452d8fcb2222297217ec13f24de2aec5b58913163a2e6c0f789e302d6248448e81510a3211649378fcb173a14a437a86c3064a2774825868708da45343f987f70ff201ec0398ffd0ffa216c39987310e2a0bf431586290c5a181c33e915893bb49bc4ee504b93c605ac825877b0fe6060c03d921d16e1277636186f502d647240c2491396d64a745b58fcb0a3205447f5880d0f0e1dc40e081510a323fac4068f3f08d611b4343880f2082202c292845902d621440c18303862a487408983028ee306b40d584ed02a214647f5880d1e7e11ac1c8846d0d0e203c820880b1ffa149422c816b10a2060c18a8031243a0c0c03d807316f2244c00486c30e621ff4315862d0ee10c0e4f5830313b94a7628c81511fd6) (ReplayFast.packedGroup 6 0x115a9abc4c90a421a9423a53558c7e0f0c20b43e787ce163402283aea6a716242c886e6a6a312e42118538a69f12e429f534d888619c28efc4b9076a108c31b853f23be202a9a5c0670e894d2640884028b7b12e421785bca68f01142c683e7075939d62fb8595051e187a737ce750cbe39ba9a2c28d009203729a1c8bd063625e445e90e911d54a76261851902a24a7423653418a420ec27c6c011003e0372747c3c90bc93a362c985970e4936ee6dd8e9304f637526ddc27904fe36ea741cf8d01ad39fe73f8eab04ca3a3273fc26704f23a0a6dbc6ff20ed36ce320844f0ced09be1378db71b7e09c46d94db784ee39fa137cdd11d1e09bc75642859b6e09cc1428e849b6f370c1368db6a67f036c85b533d801a00740b240178016005c0b240b583aa02d407d533b8042004c06e5339a1461ca28b4c4b122d14cde0f581e080ef12c403b533583f243da73fc2891cfd4cce6dd82831d3148fe0458026838f16cc91f41bf837e13840e35331809e009a997c4bb0a751abe29086130d5e1c8a996c40709ba14e2423c5e1108d03e6052802681ef03e407b8026a657012c994c0ad01ad4c9e05880d6a64b12f4218807b0a7e410c8d75323904a1712990c677082219ba98fc211041e093a98ec04d00a211da98dc5610ace192a98cc5550c951d1611a86cd0b661d12494c16f0d7a12ec1b48929262f4aec29d531586ca1dd6016910f03a2139c0d481b1035e015c3ef815707261dd27a3c7291e8e1c9a8a1c35721b1442640190412211417625d842f22864172104c209041a0c3a989c34d03894c463bb8156a61f4974792530d842a084c19d530b8f261fb43c8852b01ca0ed43ef930989c61012909d2130f1d4c1e26181849f37130c7cd510989864424792530589d2100a981c80320bd44268848184a60313dc27c8340a54f0da49539268a5ff11242f083f2a11b1e5493447318dea1b6c8468730a5fb002c06b50359f3e08d2629c52702d61af426183b500f647246299034a5f712a40bd841925f30fe401352f7883a106c25492f58a12079a979c4c707e54bc613085fd0bee19ca962c55d0bc9449e023804b08ed079696281e4a23344043944f478dfe492c89341e5a232078e96281e503c605ec7a352ef8126022401352ed815a03fa897d12f20e54bae25e853aa5d3012c1d885930ced4b9e2e292e5900a1e8a971c1a921a23c7a954c16f03520da495481cca5c307bc96752df8bc219d296ec36d036e0cfa96dc1b703c54b667b39114a5af126425483f0a5ab3c947dd8feaa5a70f140798418a59f0db41c452afa55e3c92966c59707e1456604f9158a5971b0c83352c5836605e40f0518d8a2246328b3c1b322cd4a961b681e2a53b1fec3ac9156a52b1714040875f1049114e2088452a52300fc06b52858d0e42aa93dc6170e51495e92b8790a4bf133492f52718c5a1cda8c2c17b230949be0a884b724a306a4797521d88821532819c4b5097e29b21b8c3710a96125c24c9032a3f3133422383f286e313e427b837123f20dc439f50b58d1a42d2908c447013e13341f95209899a111c2a750e98a3205ac87451ff8352443a8e4c4c3242142d685a8468a38b159430f518fa596074a841c3b5210545767b58766a2b3178422483eea28f185c14e50b7a16e099413d82791b7d42de85b8db104fe39fa895c26504fa09e475650b784d2099c6d94a8d89762a32847c617052d3cbe0b48f2f221d422602783b0a10701ec8ff507d89be14ea7ffc7371ffe14e2834c16f02d6291a546c4b509862a322d5c5ab0b5212b2825d18b06214116288846c9feb12c425b84b314dd3ec654784bd184d18162c5860486ab086c3ce83548b7b16f429c485d90ba3ec27a0c6f522561cca744c6db1f7614e25d2c00d04c12e8621f854c92570a443d9492989c2137c19e491f84ba15c2489c4b50d1a145c90548f5899a152a43fc3d91ccd217e35e90b690a336640898d66908f0ef421d83f2903710d429e481386b605bc409837e8fef49fc29d400980122df23a4c5dd064a3f5c37bc6e9094e1aac1f9867da5720faa315c73f0e821b2c92590110c0f1ac439240098012293a039c16f252900265b5807303e607ec55d80090c56181c0f98b191036147c0f981fb0cfa2c640b4887f0e9119f628f81f30da2133c8cf8e89108e216c34390c10cfa1ba486e85d30cd624a449592508cfb0e0489a87250e4e24a449586132201181e5b586070dee2144267867d064a1a1c3fb8b2511ea23e488d47f790b61fda37bc1510ded21465d38b2113ce0dbc327864102021f2e1b280e31c1919f6267832521ba2e1a315c1f303f6279458f885b0d0e18ac81c8ba08c57216c34381a90f962e7c267832521ba40f45d1407380e6293a2dec85f101506ae2e386e880ef402c956407380e62aec03b81ab16fe2dac2de8913062a05ac2df45bd96d616f40b5867c8b7f054442845bd865e1a9c90741ab80ee2aec039926f00122dac5cb815102d606ac5cf831b10a106ae0d5832f24d22c7c35385bc835705ac0a885190f1e1e447b38f3f2082202c235846d20e6060c29c8687062a0f5c37485e316e501de55d807300122dac5c0807702a214640d58923123e2e645ce816b06361af48ab86ff1faa1dec34387b90e4a184c925907b0e7a0d5c808830d05aa40b20d5c1ab0b7e0e141b8862b2082)))) (q (q (ReplayFast.packedGroup 6 0x46ee0b791ba8dbb130c36e5089865e42229c9c3211a792fa65f18be897cf10a45f350538d86414a8b4c51122d13ec65468fb0a3d70c941c251938962464a878c4c321e146be26191ae8eab13248f541c38a2a070a22dc45b0ea90eee1c983ba907306a441c43af8b2e0eba99bc175266d4d160589344a067130c819421d899e4372103c2070439206601b8818a7231fcc7b3910ea70b05d49c24cf1898a33c299ac4d126690dc60f98370a71f147c8cf538d8e0a41da9c5c2db205941fe28d907ea7130c647dc50098dea0d8c80452f9883a106c1e292f8a70f07e47e8538583d641429c1c6cd0d961c1c80887408de31174378440388460ed420153818a1a46d605c91b4a6ff0bec17886810d6d1b7635e831b0db94df60f481750346401c043502586f240929bdc41f08994dde3538724a6e725c44b58609122d4dbe4318fdd0e294db6262851d08e94aee1cc8567072e158422092baa6d30e541cb84cd088e027c1f652c3872a3c06265816108ed3bfe77f86591e014aee3248416a557192420f522d8a161ca28b5c6310c6e265a8aec48d039942262ef82529f13085c137828705093d6e19b850c9aab1c143944d4d92be108c4aa4d4988860e641cb92aa9a83185c3924b77872a0e5c5bb407780ee073269ec22104a934de0b282f49a6b05f42564d2b8d4e135c19590dc9a430c749834d1784420bca67ec0ef07f2106267cd35b0c3617cc39e4cf78c4e16ec3374cf18a3a11da239c0c516310ebe23983ae8e3b173c91647178e2e137c38e4cd989a23efa4f0c0e901c62782669c4bb22d532ce6598d29037a31d2667c515262d332e0d48c44998314f480581ce997f4aec29e4cbd8f2e21ac8db4cb789be13b48264cb58f2e21ac39a4c678096317e2c983b0969b086c6278b6b169a318c62f8cd304ce0a04667892b19b1317e10d8c4f16d62d34631827904ca332c4958cf8969b14b42998c5f18ce317c5a68cb5197d317e10d8c4f16d632f462f8267050232dc4958cc098bf32f413f8c5e99d32e2431b8ba698af0b9419f4c4f989e315a670c21504260d0a495c0b11255248e46988ab11f243644914c4f86ee14b41938533189d337e2ca86229997348413e8cd298db19ec16b4c63999631b413c8c62999709ec13f8cd2998724a44644cb58a5a14cc65a8202997f14b4252853309264dca65ac09b040132ae3d0875f00f9327e3af87a09933157430f4c95936e271c4e589291385315e62b8d28990f0b941a14c8385be0cfa305c2db0d09179e2f3860a89fb13f4278927a87cf042c169421b87ce086c0608221053a0c8414a8c83190e32641588d54992304b433a4c87a6d202dc655824a9903042402b807c98f7069439c4c71864a442a62ac3c908990f9e22a8221043603042978533053a0a541f38c7118aa320c00d8021020a0cd464043e7866a32fc1f382a7055a330c65a81c718f531562fb82150a5a14cc62a8c710402026c12582550b1216b49614c8187ce3202641d37b26de09321f3c2af07cd320664a82ad1a5531c6296853318cf0c9c1004bab89722eaa62dd15d018d315e1be8d1698ab14b4299820289ff145425c931688ab13fc27e85310a661152627c201199531363b580c6988b1bd48044b4d8a6214cc27f84fd05ca11561ba833e87cf0ac41558c9126d233a210dc3e70436088422a8071169a4dbc9bb824e98871aec8ef4b4d87ce355222ac297052a14bc2998b4d015a04140808067023a32d414f8cb684370f9c110852f0a66086c14b8295169a02b422a8105189e019c14f8c4c969b14bc2988b4d1eb6310c641829f1901310e151936c969b33f41518c9488ab14bc2998c5484370f9c10d829118e2310c29785310a663d6c63382a918b602dc64f421b87ce337c11082630a5e14b414e80b104361e6c3d48c4518ae35246558c95055a34ac6438b4d0ca6197c3308d411a6e0fa40948454969b0aa4678852f0a660b4c07180e7048219bc5a64c878a6214cc624c37706e93116058852f0a664dbc6438c4d05523114080811d1891321e9b78cab19ee0aa41538c91066a321c298853305fe0dd41908c8a995714bc2998c9f80be04121f3ccdf1956327c670421b840e087410c821b1f1200e42bd858107cd327e1488c9f04c614bc29982ab05620abc69e8c990202041c08f8d3505a534f6298853306ee34f41ba8c909a7b14bc2998101023a4da465a4d358cba196469a4ce199c232aa698c65b19ff167c2e24ce18a5e14cc15282ab056233846418067015a041267dc10701ad327e10382630f563dac10e8219043600bc01c85730af616142c083e705220a9467d8c9f19fe11cc84443e787ce34f2655c221052a0aac1588c6726d2316a62ac11b02010f9e62a8cab1a9a34c423983e6a6f714bc29886650c994de604d825499bf088466f536f8a5e14c42fe936ea6ef14bc29885fd0b4e19429bac1a90a2a07029b9c1a104014ab625892aca6e31b0c2589066a6df16cc328536d855233829b5c03504314da6297853326cf02dc03381048617135c3774309861612341845365805e3c629b1c06d00ce1062973c59f0af64b9c9b050318be216cc3339030a6c300d478c535f8b360eb4022825487cb0f942cd535d8fba1d82994c6370e692ff601f811b26512fa65f4842317f92f9e2128be697c710a42178be2a6b717c430d53598246) (ReplayFast.packedGroup 6 0x5a479881caa747027c2f093a322b14136289904ca8ef060470c413f896a04faa2dc1c906ea392aa28c86b20fb0aac39b41b9a0fa46e20a3c1b9028d507616394198592285a55fc319157d505604d81a3216b0954125817705f92e6e04b815f03352afe55f8b9b216a0c9c72754139c6a0aa46fc50b582aa0b041af8fd1216a2a0c0d49419221d42d652d926f17252006400883a973705545774abf957e05540b7835b06321af485a8fb91e560d1c3c88b9b0f760c441179413283a0c9c110809b0495504e1ad8319030e2a5a85ac155160d2afe57e8abf06be0c6425d815528c2517416a868705822b1441ec3271a2d1a5634a883d0b892afe55f8afd8f1a209a55fc15506320d7c55f8791058228d40c38ac4957f12eca2d941310151dd60b3945082ab5134a32877502fe42d40aa8afd216a1dd4a32808511cb0b1c4e14775a89a51dc85a9465145e0c740b484c311ca1af41ad9415058e435c7d189c300e21dd41a48abf291650640e8548b81c203a409a844315e51dd60b4831d1f6e13843ba54898ef63e8aa43c57b1e31521618a8fe8a89f0dd4731516f89a2513a85ad16f02fe5214a2681558d1a145c25a84590a561af418c835b02de508c85a891310860e4401d8f670f721ff479181d104120552a42cfd12907513457354818442288aa3fc4b528fb1a34a11547b81ca51e60808df8a2df5134a3b92151fa240cc2958a2915ae2b9c0b4916ea8ef5134a3ac2c915d551ce04f8136a8e3019c07d5127a24e035aa37cf550c8210fc27a84f7082e129c39e546d858e0b244d7546b9016516419e54698976515a9f1c51727c5519e18e8f2ea8cb12eca299456a8c7111c31254618d7a05bc18687bd20461e54a2d545f815a04daa2ed423108621347b3902328b73c8ca2cc4e10a75515e289853aa69313a41da842326913a2628984bb1d11515618e90d6a8a7202c7b394138f720c64a09545186be0732a27c44b0a9d51361a59388a4af3cac35e831924ad504e35e835b02de504aa25c32727e50f060bb83c0a8933d8428648478142211aa23c28d1f314b3626a80a1064e0884918937f05f648a496654458b260ea2a21c0e1025d44c63ef880322615106358869f0ae150fe21f9148a87b16eca1dc6870db150e626694378872151aa16c59b285a0eb27b0c70b1ec20d042ffc5ff07f550d61108a50a8671704878516fa2de4a7a7cac4c51f2950c626683bd08720fb2a17c3d30fbd50b62c98296a857180c38b525f8766497a33ec439077a133433e8fdea853164c2c483eaa84f1d943ad51d9863a130c35d836323b145ee0a4917a9eab190421f8ba11eaa151aa12d0110e791d361328e9282ab01740d781b10e9a1ddc0aa54238d7a0c6436d54218b1217925cbc2c905822e5aa0fc221228d50761638a10a8370bec2c8937e8eeb0c740b484c30a560dfc7db87cd0f9e1f442768f671fba1dd43468718a833061c3c8541786d6460aa0ac35b0ef63d9c3dc941383a20aa418853a79ece3ff49d354118dfe49eaa07c09f07e5503611a83c30b66107aa05c5b304a54f7e2a993dea81315842b586cf274916ae2d585e4a80f092c06f8254a55715841cb856707324aaa905c4b524155016056940380be03eaa00c32107194ffe7fe8736a7fb0eac1d4859b008a163412a53fb8cce1cf29fcce8d0751476636d88431ece3ff48ec910ea7ef027c12953f582924fce11082faa7e302b407d408fa432023c12a53ef8d061b3a9f6c8430de33ff482943c187821bc28e2c55723893a6613c8e98a7d7083c1098294a7d3095412585ad1e594ede1b793b70a954f9e19a8296a7cb088414e515187c645429f1c4b521414f862fb861aa7bf157430d4f0f8e263c3a855c31b21554f761e0808f07e110160728404a7af1bd49eb53db8aaa159435b53b3849a4ecc12a53d982d249d29ebd36f23054f56249850ca7a716442c9847ca7a312d425f8bee9fef0da47fb52418d7a0c6c0b790aa81df03bc92053cf84b60d029e6c3651c194f2e7b3807281070c3418882d70b4a020a945c79125154f2618d86bd10061eec792830d0d0e0b5417a53c79d5e09e474353238dfe1ca21ddc3bb26454f161b7864ea433486412a53c38c1e15c29e0d3930442486690c80a29b6736cc33753bf86de0e1a988d3110e994ef67708ebb04ea3c129ddc2671c894ee61908382a76f125c8f453b5877a33f27b0c5310e163d841a05163a04e131c8b153b380c608d29d8c20f05e14ebe27681cea4ab170492a53ad8016003407d4fdf899a10e47ef53a99ece3ff49d44187844205ac35e88030f76061c79293ab861a052434382d505f13fde0b581851e5e1dec2768ff6a7530d8c9d3d1b909da443a42bc4c3063a1b7a38ac8570e2934ee69d865b1a8d4e961cb845f095944ce06880d3004d056e265815b22654e8e3a58254828f0b640a350cd8922127c0ce414782e6051a0cfc497033d322e24a90cc91c30fcc1f6858d07611d3e6458c890959154647088e3004d02160b093a081071d3c2a840018106000404253a1864e48da487c90d121e009a9cfc0a1064e066a9cec6bb06c63f628d9c43d23654e6e2948ffd0ffa13948dc53998882152424a8499083214240ef418782d61af4261880320821eec8788187062216ec0389397845e4e56110824e8e631aec39851bd898646f28dac4f52369)) (q (ReplayFast.packedGroup 6 0x841cb80fb083151862e986e8a2db1fa47b380e503a2073c245916ca8bb05a40e8545b897a515a96bc0a125ad06e625d81b8a8a732dc0b484bb0d764e9ca3554518f861d6aa23c5950442187aa21c5af0d9d4ed621e93b4a85f0124a2352d789aa4b5c0d053ff84420bc21e7c2c9079d4f461108b86a56f117c95b53b1a7a221a27a2d3ff101527c610a93b08d2b27dc23c89f089b702347a243cf8976517418c835b28c219ec0b794650d7a14aca29853b1e3e14fc27084db1e461e4440187df0dbe0f3c2bb85a10d29504e0b48d20a7a3408c29f53a98bc20faa8a0c43100f64502942c1492509487e072921f09161022996c68d0db14956297935520b547769e5880a90231cf439f862706ae44c40e784e109d614e44088406a0b715c47a4905aa2631e4c7b387ed10164cb2868c3c31065424e2178f2f8352145486885389737424c2364789864e2e6a2a4c6d300021e242958f2f293244c425f8bb7176a147c2688cd91f6e152422c8bbf1772108422086bb17660ed4316925523b944c600087892262147c9d45059893e05dc82c53a99ea62ea29d0c1a503a540b68169010a44f125c9134f2fa19e3cba898cf2f0002433c5db415982e605640ce492782a211b2369c00114be1e248988fb71e5e06a400086d3177e249c5dc53838636442494546d3898605a43c4851f1ea606a4000852b184a3f442a68cc506ae1104887878f0f221e5c79f904117522ed45d9851902a241cc1da86d308d94dd625d8ccea26300048988a5ea61f071c12952638dfe1abc6b651319e5e00049688bb6a1f31f7c4074f2f80022b226b6d3830e7d32e62178ba895b71af418c8ada8f9f3fa43e7837e8f3b0dd4728418786ea4092000c0010f3a061c04d8327097e14ac0b786bd06323cac6b68cb922621e42616d1791c9d061e18c8789030e498c3ce800105920d7c7db8c2d153e1aec0b78f2b251a1e5ca288310985b06a425f90f91e5e05240a890af18593cb67e28723a8423cb4391526385921e243ce81870a3e30941ab8fb70dfe06a453f8727221e1a1c9874187a4c60c643c4879d00020d7c25f938d1cba0d1c53e81a9221e3cbc3c88151030e2e32931cafd0f390ebe02783aea1f305a425f852b0d760d8c9d480b910861dec27384ed21f21b7a92ec2c90582295a92dc42f0a7d1e7618c879ca4b3125420c517986fa39720dcc8430372213287ccfa323720f4c93150858f0642123cec00107921e243888e4f271a4fe472e8e670f3a39cc1ea83d921f239aa3cec249048a35c4718803104f2161c10f879d06a543e66b8823d0246504a56dcf2b24ba417a4adc47722f2409a41ed2590fa50e7e35d839f0dbe137c92d439f8d7643e205cc31d02d212fc29586bb27520d8c19e88430ef6443c27286df1f4650bc3c840018f120e7c00084d119b2147c7a9809b0e0a14b41938b9b028e068c24f817701720d8c18c945a817325744ad8f85004e143478d80b8828f05640a3400180020e7c41e878909aa027423c8adb172e1dd619393a0817302e40974001873e20f4000882710163d9c4068787035202743ba814926ea03041af9443039d1dd60d484d50eea0672000c789073e000441e52e982de42561ad81d095b711248ac85e125d204da000c319013a05fc3888107064e35b472480010eb61f0c1608352907b1e241cf909515b605bc35e835b06324e2479583470f222dc440187bb08f20c349e882d50db61a1c41e41b99ffa408c0dc5095a8ea514c84a5475873e11e43c450959e3e2f923e7c7cf0f0e43125f8d00b104d29b61af8e62873f1e24536839f17e13ede28f909497e3147c7a9854d08960b24538439f8f121c1418e84c302d229b428f8f53073e0d7ca3a81a91e5e3edc0a48151068e42bc5b782c924f62fc2a3ac51f15c642cc8ec439f8e0a147c7a987111f7e30947e8854d1c9e39743938729092e0d5c9fc844b0d620bb4175873d1cce386471885f10076161c10f861f0f3e1e8413187c70fb60d4c937839ea15f1acc7ca4c259f7e125c83d4a6da8ea29f43c49475063a130c53690af06be0b2458181a91e5e05240a887b11849526e8128e50a8eb29b43c490af28a6209ca3a50af88924e348ac809f026e012c5f7ce8d076129be35990ae94db526c5368bef14de2b6c18e81a902a20d7c7974befa8a63c7a536c78914da4e345f74a6da93229b48718ad8a93712ec2618a6ea9334e343c4cabf0f122ef2a4bc62d0c9a39e2a0ac1bd1b5d45160338026a1430dac0e747898f122afc29590a1228a297c5da84d108b21a3425a9209175245bc5dc85c102de1af436c88431ece1ff41d983b5176611042a484f506ca106456480e10352074a9d0c221282945167e890a1957e2edc8a28789157e12ec2899497176a515c4068f3f214205249d05497957e297aa4ac73d27164042a47c5930b2211d28a2c789157e45140428a62a28b523c8a2549389764344a2b540f879a1f7a46ac04702c91e263c48abf17791fbe3f7879703951e268a281a902d223543c4914f213e030403887f31ece510c0e548d5957e2ed47e888d5157e2eda98ac4a7092e1784a075145957e2b2246ad2d1157e2b4c18d84c328ae203c820880310163d9c55f88d502d214ac0c28189228a1af498a54918d7a4172a47c4bb28ae523696c880aa917219440186d88feb460c3fa93e29e63) (q (ReplayFast.packedGroup 6 0x4472ac0c1fb1fa155fe0f7838ca1bb0c9486e49278a32249aa1bc51d098a50daabec03f014655ee00a80d6aaf314640a881c0aaef178caa75575899e07cc2a74f938d8e3e4aab9c1f321ed55c631b8738aadf1484286500983524022ab6c6371cf155ae0fb8fc6aad305d40f4917eaacf1ae4a64556581ce534a9bec4d726f9558e0fb9506aac306a41b1834b038a1e147b38ffd24ce12348c0555f8d921b14794555d812e0682aadc0e32141556635690b8aaaf0dac933555589e612b29dfc1f906464efa989c0c5262554ae110952aaaa7026c0d0526186be49822fdc803027d0fee2fd83faa99b533430f55518b1a1b9aaa7c4d307e55536208864ca97315e4a5c554b836e1c2c1b98340a4871aec39b4eb3894e12549214d779d660f646bb55498b12186aaa3cee91d5e0adc75055458a2e1a348484f43864e02847a15543a16e0a545b555418d762a9c51c938d163614640a8816b063616fc9059537163954fe3598521215e4db4392872702c6164c381953eaa7b1c14a9e553f875a420430f553d86ee41dc004553b8d4e47da801d0031fd554e6a1195378d0e40e2a9ac3191fcd54ce05780d6aa63085410983448fbb0b1c50a407f8fba1d8403f40cd9eda033282cc17320b154be37a834b1fd13c4626485212a1d06d60da81de9e1f3c3c788552d9dd61b5c771552ba72609340318744a79f009c7c293ce8c0f184c30355298c76494a8c7c3b5084e03948c752a583d2445a0ccc1ed2a0d063e0cc818f09590a262c0828926c1492e0f992a48fcb12fc21387e52082439c36a90788e5b1bfc28f94c10e521cb434f924b2849549e25e9066a8eb146c1a69474a8a70daca2955258de214eaa91c4cf064a147c9bb86a71c92543aa90c63506ba1b0c25d906386321b6c831839e903f135c40f551f9fd61bc6378880aaa3b0dcc89a551b8c2e4dda8d6c4bb235954660f69116aa2f0d2c83ac31920e954561a586f52a19544e36391ecaa231b1ca5d500d86564032a55c62f2955543e39386e90dd616a4880408d82ee02347a1518782d6461aa86c3171fcd09c67738e9304e23abaa4dd08b22793c8628f87a78c2e35523a8c7510f4d393624f84911e41392635585890dd138dea4d902506f639226d3ce4904ce0a0413f8e4d1c6e24ac6d3550b8d8e1d0a9e9d3d308fa409c2639206aa130f5c1ce550789a2153a6d8c2630c3d17ae2f58258850b37e40858dae84df09bc142828b04ea36c2341c6590bcd087e33f868305f100e62c28039043d327e0188c9f0101407e18b901eaa0b07c4904550381d254060b781d0a52719048459292a2ab111c8aa509d83ee427283cc4c120f141160a49044a9ff017c97641b38366077aa7ec1f921394e662209398a9f705dc0f480f103bd53e66c383d91db953de010801301b153d62cb9206a9e70fdc20f49fd8cc60f6c4fe54f18a22145457354ef8352403aa76c20f04220cb41254c9f993e081aa75c51b182153a619194e783ea0e32a72c4bb232133060d48cc0a0db07d404e906c9ea707c47a954e386e606dc8f4864f095646fc0f3535da6ba0e72a70c0570056042404054dfa1623e52a61c05f0146003407f5333a9864ccaa24c373036e1c2c2989448a5334e0494c43df8906122c1ef54dd8e8a4d2c0bd81e6a173132c85c54db83f20022a6cc25f0ae1535e0de8156a9ab12ec29f54d38fd23ff420354d189860c7436d54618d921b142b88fc128c1533e3209234a99b17dc2f98340a997105c20d83c501f5532626b86eaa98f00cc0de80c6a98b029c06454c384fa09e413d8dd0a4cb3e7c93254c18dfe406aa5fc6c3062152f60f6817522fd52c61bb8548880f1024203848923b54e6607a939903e213d427c841920fb12a40ef41d3a0fa1ccc43288690fbe1e5427381d2a0fb13b4272810303a520d639b883508151fbe4058ffd0f720c7435d816b06ba41f418844dd88561fbc40594b109b913ae0e881cf0916123427584ed081620d439c54bb8e161cf2a5cc3d90739493e9279052a96f0cbc1c654b58a421a9481b54b3889645c29bec32b0f6f1edc0d9937ca95f1b1c922521f8bee3e42898c5150a7521260a88848890f0d8c7fe8f67090d1fbe3f48f67243d11fe3c991310fda11fc20444dd8a7a14fc26e87eea2db144c29e4405a2da202c202539983e24e628dac509236941162589044a62b112498a50bfa18242fa884c31b22111d262698748a013144c804530b884e4c2a97dc17925f54a7e25a929e87bb12fc1ee514d896e4532a4cc513105540661b59018a75f16cc7ce51e782de526280ccf67275e4062202c0e5085652bc29f84e109ba11fc0e791e7080951c605b94708fdf120c3f753af81c64ebaa58c4e10a791fbe07287ef080d121e0e781d109da121aa57c42b0a7a45b4405481181d22042a56c5df0ddd52ae7b38ffd0e6a1cdc276915ca0333ff47b3836b090e4062a54c6c90ddd529e405853ca01701cc805853ca94b1bd438d4d9b8226366a8d0c36b2341528e65b8c4090032004349509581d242528d0c6f52652468443484832046515a8d0d1a12651204e25e83171025468643480e92341528637a8734a93b1dec8208f67101e5272a4fc86920461e54a4ed2eb09c2443a65bc4bd02d20da43619317196e138419e54998d860cf2a3ac6090e35493e9278868a8d70dac99454658036) (ReplayFast.packedGroup 6 0x39cc8bc83d907960de47278d7105c60bb411e8e471c3238d418381bd057e0c1456381d3154d4c16982953f2ba252b45118a5915b6295aae8c9b913ce2b6c4f254ad82d2475c18b94acaa7f2e9c4f58a5d1f362e8a982d5df13993cb652c8ac32b262e42391cb6d07923f1c28f8fbf0a9a125c391913d1ce63cb4ae48b6b213637e407191cf85922792796cfbf092e147c2a686ff27f61ca2426c31d2b9d212e37f8f2c8fcf0ed4212862d260a473a1efc07b0b8210cc82f884b109a1f9c3c083dea16754fcae84b73834a556a5b7c2c914ad2c6e1bb817f03fa0b241bb817f0a3e45545b98ac516362a9ca9b91d896370c7435d8b6f1636054428c87052166482a5b7c31d0352573c05c8b6e96e72c7c5608b73035202e2af5c9272b1620062c18800aa83550459055e985922daaaa6d54d1cf1579e0f98fd0a2a705ac35e90f122a646baaf2c44b0c49578e0b0847aa70705a49c155e1a3ba3c7aaeec0e3232152b63bd9078a21305bc94694bea1bb133ca564407885a101a5bdc6ad1f292db686e8b6d22122aec90495dd13be2e1c1b89507163210e4a3d8b7aabbb48244ef95e1270a5772af0d3350359577e1688b1eaaeb0d2c5c254978dea54d2884cb6d16d6482416389de880f0d8c316840701ca13aa86ecb6d22124374a4b502f808e40bc0b2549796d6482416889de90bf0c7442f5109a42a2e0286ecb6d2bbe2e0455d95df21ba0dc45278b8722122e0caba8439292e2dea884c371170e133487b8b85221218bc8e85109899a43dc5c2886310ca3cfc84f8b7d0a3a442482855df86ee46c286ecabb149e577c86e95dd2bc14376af095e3099a3f445c38b7d10b61a1c34690dd1705578e26690f71709577eaef95e1a412277aaefc4cd21ee06b4aeec1072bb7036c2398daeabb310fc2a7510982ce4422a9ed05521ed2c8e0f9953d1645575e0f894b2abab4c2c3ef84e724e9296e4d38a5b08964e3aae9c4e70fbd57460fe837700111bde2679081088a17747eb851d0ded573e1af926ea3fb039421383b502d247f483c47238dfe3f1428f90f711ea125c89e86690e455736260807b23e5572e590831b1471572658f8b210b822c5aae3c2c713715716108820f049949967bc9264ab871ba40b19150a5730c5c8744fab83f20e32351c5dd0d45070e0d481c31f560732351c4d70616129c37483eb07e61a9435192b8ab831b242e386eeab7f1b243628677250619d2adec0ad1e2d56ee0fa89b8a663027484b808d033605cc99854b9806252e2adcc6390c0156dea71954aab6b006c012817d2749542e1b29502a5371b1ca85929b0e7d48760fb94b2a3634854840851d00113a369ab86a50a423a348d850ed83f64872424c51910912e4e0d4918e92371a1c874491996d60dd45628b9320721a1c87690e91232246c39650ed914e22ac3964b9394b62c8cac98b92958b3f448769148919f2b1456088d3119e1cb2ad9c4bf26153d1e29086ff1e8d56c622291488d331a648084f559eaa1904ad7c4f7246556b6821901eab57295cac98ac0a997532c0804f8b80963e3a087c58d240d01fe02b80310afe0f5ca84810f00fd38e609480da9b4b09ac6d2403b80763e2a6d2c2811c7131b609c8c6c84ef09dc6d48da504ea36b2ad3c9ab018a28a2721c2e706850a2e50380c515d909de13b8e4304e6396213bc28b04ee38e2ad0c9731b5d4f464b98c019b5e09a4722497384c6036a430caf117da30744ba89731802304c1ac937d150a0c5c9e8886098032fb460e897512e630049be8a8498032fb460e8fc7183e0d2c18b835910c2304c9cc8c0117da3074a598c192b3f19343188e788347026c0d153d197da30741a58347183e2e1ca8d95a690c32fb460e897512e6400c8028a85181605d4803833310c12fb65788afda7a22d245f68afd18252fb69e88b492b42307c28f8bed18324e241a387a7170d2fb61bb93d116922fb4542959d05a2282aacec1f70a912fb69e88b490352130ca33959f17da4f445a4816909860c740bf95a1183e0ddcace8c13040245042a48a0aab3f568460f95ab02920544acf55ab89864f445a481a928cf0d7ca3353d186b2568460f82c714164f4460991032b4f0b2460c53d1ab4e2a1457884c3063a209c801880b101e0d1c3dc904127a205ac35e92d52756407aacec1512b390f7e1ef9078ab4f05d44ba8973036e051c1638a0b03d2401cad1d4fb0f12009aad0caf10e220ddcad18a85063a217c60595a72b423f42ad1d5a1064e0c6472755a1ab42568c54255a1ab42304c18e834b02d641fc60584c50a3a4424ad4c7d120e9568638883772b41569ead08c12ab471c443688377289a2d240f695a3182556960d49260ab47307c5df8c1d15e20d2cad08a85064e0c6476455a1983e2efc578834b063a400c1ac8bbeab3f1ec4605559d98160524857559b82d64422203c79710d61e4c3f680e50c5a101aaccc4cd08724b24929526da4da081aacbc06701fd5656102820302ea465aac9c35b062e49ba0d1c4d7034556461da84270811462631b918883470ccc0d1558f8d86476aac6c4b51e831a3435d8f409a7f196432f8d3ea4ff49fc99751dba6a218dc40587e91ffa476c201558b82a211aa369c2010da530961b98c24ab130d8c86c4f459e8a3faaac3c68d2319561636391e8ab0707ec7a755518a3a1314356936d2aa2))))) (q (q (q (ReplayFast.packedGroup 6 0x470e36394bb25da49143254e0b8042006c082895f0ace158432883751c1626827c4cef9219625b2730c6f518f70da43618c7b24d1204640889691f1225b44af95031cc24c6c0f688b311be4edc18b816b238625e4839877b1ffa3fcc99c8994a3874edc5bb896702d60c5c361852708b212dc839877b1ffa1ff47f983b526722562730c96d2a0607b49db8f891cc2257ca8995390c5a0b44500887310ee0d74361831702d6470c39b553985a22272a81cf891cc225b498d950305a23f1c4b886f51f8e237c1a5953eaa073f1c44d961510e6544c44e951510ed3e267308ef91266008400d80ff24953be640889689cc320444b68e611df224f41b681ef065e0e0a77ccef912ea0dc44994ef9abae257c2b385610e5e191c499896b06da18b41b38ef89cc320444b68e611f1207c44b44f8992d23f1c4b888df2a2a54e44594e6192ea544c4b6481192da3e247308810a94f534ca534e619cc2257c2148d4d295a25aa730ce612637544c4ba4e6192be159c2b0872f263625aca5689552a0624cc32886371cc1540e9a7880b0fd23ff431b960ca637493c2878513265a25c2730c1ef06da0d9c730481192da2044480895f12d610a4318961b263625d407486c70e860d5c23f950290233e244b6895f295a3534b0b89012c3a12e4b0d8810ac3b52b4a88961b12b9585e48094ad12aa12e46a6895f0ace1584408872f0ca120464ba86c70e1620427c4c96d12be222c7c496170c4e257c26e8900ac2f5874b0b9511122110161af8404ac3b10acb0d8900aacb199c0858de09f1325b4a89897512da58741ca935729e2222c4af842b0a7a202c7c49564ac3b25b4b0e8970ac2b05d4010801b2c29587670e893312be222c289842b2a2614f44058ffd1fe625d2b0dc0e90c6e0dac23f84eaac3312e4965561788560d94202561581fe45fab09c35d236d58461ab9266ac1f03a485052b3a5662322b06c40309d23fc2b05c34b294957de32595f6a56705a40d492b2ac130d2cb03c31725f9492e0db924a9c1718dc1b38e0aac0b1a340fc8e7aac07455c4b35601898e57c629083952be157fe4bf868d134157f63468958abf71a3478a55f9a2d637da740cea904f23a02afbc6311bed57d69568966abe710ac2148894abe31acc23a55ef872a1acc9b65079862e41e2af6c0e51139578eaf190f69c2b039470a55e99d5e09ac77345fb8bf61e42af1c497263644f2aefc44b03e21892ae8c1511bd9573667882ef26d9572629a8200a7530e541cb84cd088a4ea2ae3c0ff03cd56ae03883152245561e2b0801b0469222621188889f1318dc4af426f9f1209ba91cd23924cd4f0e28993c2aa8324cc0fd888aaa7f25c44b5851b1fc23f9c34389e8834707a40d1553983da068a9e1c5150a224f0a5bbc44516ed52b62248b7690ff21fc73953f9872a25fc9ab89a092ef0e544c7935712ed4f0e1ca8013004a008400d855126ae23ba9dbc395274b1ab49b653398a3e4cb638290b2a60b054480f52fd86b2400a55fc201157d4bb68f695b4a5630d74965522d8d5a3cb2859c533036e4ada855c4bb0292561a852c4bb2b0d410e28e92c29ec71a1c796c4cb2bc53a3629684cf2749391e25e911099970dac6654d5b89f248b2674c705267133260b495cc972b04ac06d4b8f818a282a5c4c615278500ee2bb83d900752e0626786e696db0e141c6812116470774a014b1b896617049964adb8216356a52dc0ad25fa4bb252bc31b1e8129460b5831b260e410c99749df82c24292492c16b0d8642aa467c8cf072a4d5a240d4570902460248cc62d1cf1233e2648e8c85fb092c17e8254909708d47b141a382ea068a19ec5df0ced0c1e9588868860b2e140e9830503e2440ca9e8b6b05922e02182c1d3170a0c1c48c953d218e2dac8658919060a0c6416388cf134d0c165b58c2513ce0c143918b6d14b205ac83c877b1ffa147c19e8ba710960d7439b8ba119d124660f68a4f219607cc5b581ed0e4605ac9c690390d0e43ac5be48cfa71a40e448d8a00860f2e140e981c92b8e2dac183953c90970b445cf4723862e0c6452c433d8d861af45d341d3970a074c19e81fb266a42ca19ec33d076f0b1c5b5433d93be2c645b581d3170a0cf41db8f2b0f22200c28f81f70e46295c52d90ef14b212bca9c472383ee147c8aa8a4d15b6432452c43b7944607dc4dc433dabd22c640bf8b8516d60cf4ad5938d171d0cf65b5831702fe2e140e98b190a3e43bc56284cf1e5a0cf458d8ac72b262e5219ecb850a3e43bc24b907b1232233a183cb85266a2c8a0e9cb8503a62c641838fc717050c1e2a49335149e0c6c1908e4e83a72e140e9830589a243da0e9cb8503a643dc24b851f0a9a2db41e48fc7060a0c1ca9f9541170a3f447e38b6d23ae1dec391833d13ce269c8ab8a00867b49a43cb886b02de0da436181a9067a1bf437d84df16da2e146648cc521ee12bc94587df076e0e4c8eb87f30ef63f447e3884b20a6295a425c07b235e2494af58b908e47288c56191c913710c1e425913d1ce6426cae48df90642038c72789e70636269a182c1d321ee12bc7e38b6d0a3e2e8418293b7170d0c166628cc92a82475c94586c302de210c3ef9037076a1a1c5c48f2514a1074e5b683c91f8e147c5b58723260a43dc562854d199212bc06d87051b5e40e43948e5d27f2199c3358e671cf2) (ReplayFast.packedGroup 6 0x257c344854503b6159c2b0864722d639e2471cf151ec63bf244dc9010a8a1fae25591ec83b712ac0b381b7238607c40f981db0fd647a43fbc7f7118a232435e889f06320d74a9747f7872a0c743fb888910be33c49b686bd25092226a8a82c710ed1fde009801b11362684168835d132a4ea40518c5312b11fae0f981b723860e54457894f11ae1af418d907f127233c4942936c8a8b2404010801b0a8a0dcc830919703e203fa2a2c901036e470c344853310221b44a0484af099a13142a287eb20a23c9c457894f1272254c1ab8a568fd707c40f98887115e253c49c892f11ae01ec90b454590221b4448085332812131426687eb03e2151434480130036028c1bb8901036e470c408885f0ad61b442ac86b712be0e542b385610ca218dc6ca8f151e123bf41eb8e8c8fd7204436889010a66502426284cd095e06dc8e1868912be3c9c1ab87e706ae0ddc0db91c310be0c6400980250042006c7a088b52a2a15423f3c527118a25f435e8959134211640b58637076a1f7c43292428d13240429988110da205d434487e709a250223f3c38f12d11a2677c890088ef1fac43287e6871f24041c7938508ed128e35e816b0ff911de3fb8811097614d429986d112be008400d836d094607bc23b84d9111214fc407904101fe465c3448e0f09561a1c62188e310224bb4aff48e38ac2159c010801b01fe465c25591ed0ca2257c44481b70a6a1c1422783411e1209846a0916a911310ac44446898d1211de25181ef06da06dc3fb881112be0e54010801b01fe465c24c8c571a9a42cc23a84770e161a1c47188b10d7a477c4644d4d872a428c6a682e305c211ea6a6c01b0026028c17e4c5790da13dc8518c5705ce11ea436c47505de11da251c7f706da4b6c070886d094647b44af8d4d12ea57d44058f3d8c6e534a436d05109320db41ca886c8fef4b843fb492592ce1a344b847f791661fdc34388110976257c1ca8925098e11ec23a81490a1e3cf429c880f208212ec8c3492592be249479ec42b1115249645987f700260094010801b124a154440884bb0a7e203c82083950636461c23383211da524964598feb101e4104b0188108fef1a243fb88b290db21b4492847721460b8c1c1492585da0e0a436c39508f611d485182e107051fde40884c706da06dc25d839510da238c3fb847691c70524174833f0e164b5449288f090db131c25d839508ea1fde28787f68d1320444598689255e2042344d2d511c510260a8918c871f240440885330da2257c204838f0d12254c43688af1f12235c7f5880b1ffa18dc79e468988121a244ba486d82ea132ca044689871e3e2420488110a661b4434484c710da05d4a04486d90da202ca34882711dd21b67fe8ff311de23143f788268d130e3c7c4881110da1a244ac4f898a424cb2436c95f18862042344c36123590e3e4998409102212ec1c789750d76237c4368967104e202c40787b91ffa200ca118ff106ba1a2437e95210e6d217e4a9897f134223c442f88c89ec7119c7124f3d8d76474439b8361129d3a36afe89569c17565496d44098e1642cc287881109760e5429d880b101e1fa440190411d1a382c20488d71e7a508c7b1889e9c171c2c859850f102212ec29d8e8d101e200c7058013004a008400d88d711de51fc2a84e8d9f1247947058373036e008400d8e8d118947964088f8906e606dc010801b23ca1c2c859850f097614ec40b87d52a2d3e267c4870b2166143c40884bb0a76205c3ea880f2082200c40587e91c160e5498d84091e7b3c9479e918688130dcc0db84970932131c81581e70c4e0384204531b92fa545c49c4f898e1642cc2878811097614ec407904122ae0dcc0db802100363e248f2ce8d115d3e2638590b30a1e204425d853b101e200c7058ef928fa231277cc373036e008400d8e8d82ea4a94ae34e0f92ae236c8ab88b09c171c2c1b981b723da12ac0f390b30a1e204425d853b101e410429080210036237c4b3915711664a9407f440992be353420483b512a937b61b0954496ef159c2b0864b278920464088b7712012e4e1a58fe096ef25b477c84cf0a5a257c7058ded1c1e254c363958529763e2474692ed06ae189c5bb8167243a235c4978b93110d42260fd94b29c1f25b47e589751bdb382c77c881112da257c2b380210ac2006c3978ded263653f407e95030a864224323863701d2383a844c96d23ca540c9db94fd0026006c77c81f90146158411a9088aa070084a7e801b102203f4397895f0c6e257ca81953981d237daa81c5670ac21942a7ecef912da4794397895f0ace15840fd94b30c8e55b29dbcef923ca4edc0fd9208a76f3be46f6856712da2ddc39785610c8e20444af8021003603f49db94fd0c5a25aaa7ecdf701ca222a9dbc4cf072a0e5c2a193b6a637133c1ca8397084245c498d93b78bc60faa98dd541084e25526f6cded23cb382c4994ded92da3be49db896711be3be44b6801b10220084ac180fd12be4794ac194fd10e605440098025276e05940748deca3cb004c77c896d29fa00949db816500362044010958301fa257c07295d11165470e296839908be147c8f24f8992da159c2b086c70c9652ea0e7c1a9039d382e46f895f01d20ddc795879710d6382c7f9897512da3be4267852d0ace15848e14e0b92da3be4267852d1022159c2b08f891c16)) (q (ReplayFast.packedGroup 6 0x307270ac0b701f5384ea3783749c1f0f247c04df786723d6a08ac02b022a02026e4c38d185a550a0a1c14302c9367e1638d958592283a6a6c1b724f93526056811f0822565a4fec11913f933c601994d6873f12ec1cf4cc389824502640c02b1901102625884089983130c8c34c578a36582a591c0b71645314e0e495c88173130405c4c438e1256e25cdc4b72b152e062bf950896ef09ec9b043a18b0e0e8257ec1f32a792afe3638b8094af047c995499582365012493c4b7124d25fe1fb952892fb1454a754919873224624bcd2ab000125d695d800092e314048da45ff817a17fa4b5cd490001257e16382c316d5020e245808292b3000485f49578e1652524aac16b279124e627a8f60925f12d45cd408f8016023a492c6bb27352466a32800091d712e492d48b3813e4bfa458c51f24f50e8601e83a0915f09340ca824e86171b242d6830a913b145491c489b83524c4a0e1c16f0385225601f91fa9117012c63392f31f01217e109800d004202dc0f148118b024d923fbce6f0cb2196c73646579cf239ac32b8e768c8f4184255902a880f088417e415383ee45ba061c5190186054c0e041db84420c9c125400183b605bc4af881103b6237c3fb800081fb0c9caa940019022076c00088df080e06a407e864710be253c462831d1116573c4be488b918a130c1ca8cf10292519a42fc81103b6000446f840701fa191c1ca885f115e222c678936d02921a1c920488b915e24e4439c68d1139217e40881db289a237a323c1c9157e24f207ec81103b6000446f840701fa24f4a26898e81fb257c40881db0002237c20381c90da215ac01085590036410c35b959d01fa191c4a78939110e1a3470a4647a89a25c2203c85f080e076c46f81a9000220444af816f0c8e21cc49495ed29c9191ea74864691131a1c3468f2d1401217e40888df10be209c4058f67222a076a42fc36f0c8e217c0fa838b86460e2a42fc1db080e0dbc0e4895f0042006c07e888f01ca4f32323c95f1022076c00088df080e06a437c864710be21ce4c7903d1321191e66188b689bb0884914440780022044368856b0ab2137435b95810ad600042ac88110da2137435b904303b6257c2038b7711be076c0d480011022257c4598169111649d43cb897122d625d443591d0880f0e546788149275222cc261840689bb00044b8895f1022076c32384dd00360724010936901fa1a3470a888a8c8f0e549b681db11be06a400088110c8e21cc4be903d277e25fa439c8df12be20440ed80010c8e149c22c84b510e60ed444486bd02de1f7c3c89269277e2682444c81103b6000446f96050c8d21ce0d48959277e40f44ae4647872a4db4492837709ba004c1ca936d004a0594459815110b6550470b44dd872a4db44b34407911622cc4aa80b9884e420a000c0010172076c408896912661be4494897483a7368413c8d9e800302e4000851f03a60e3e89c893283a7076c0e48001017220444af8021003603f446f8f212676072438881d3080e0e3c0728d9c871f147c4439335206e57bc4398687253a280205cc0010e22076c0e4838f01723c840e982cd1115101e062888a880b147c2a691e1034f13440fe40b99022076c000838f11be147c8e181a721fa112c84e9149080a2fb41b180b911620c7420340b9817222ca203c95724de22c2202c38f0002112c8f084970a3e20440ed88df0e0a470c38881c90042006c83d8319020a0cdc93d81d326760d1c09890b7048637241348ea4871f25a40ed83cf102100060ed881112be137420386470df20e3c4c1894500022254af98404871f191c37c840709ba076c408895f0a920e3c49e88d7110e12ec0729222871f191c37c840703b6072426e88110ace152400d802101fa257c2b0838f01ca57da1c7c1db12be223c1c788768c8f13742b385610c8e076c0e4895f0042006c082916b2a71101e26e881112be159c2b088890c8e101c44d88eb123223c2475c1db039220444af8021003623ac99a89530c5a152407e888701ca37da475d5ef0a3e40dc3438919119225fc44ec31b214d226e28f8945266a40dc7e886872685101e0ed881112be226c1bb88eb11e2152420388769137159c2b0864703b60724408895f0042006c44d94b101fa225407295f89137076c1bb85670ac2191c0e4881112be008400d854901fa2bf4316953891131374af147e7892e44f226ec4dd059225aa26ec93303b620444af888909ba226c3f388ea913712ec0d4913110163d9cb0744dd9022076c44484bb0df2257c478913110163d9c26e81f52565137644481db0df213744af48898ace158437c86470e0a076c44d88891322147c99a81fb11e21c9caf788c9113a1a1c42d897e9137260c28f933503f61c9caf788bd11d62254343885b12f122260ed81c912be004c0128021003618b44b4933503f657bc07e81651c263894072887310ee054450044dd911222748b584dc911357ccb0d485f82d21fde07494e48fcf10a4b0d438f88521454074835f1981076e1c781db12d11cc60738e088d130c6c87545458d1a1cc20edc7e712be204448086890a8a076c96789328fcf257c40889010d12151424c816703b6226c49781b723860ddc3688395002615ac01285590a9e399c7e8921502ca217c22586b7206638643fb8e7b06ae119c3f38889116924be40889011136) (q (ReplayFast.packedGroup 6 0xac464445858442060401982571a02126c24e849f092200ec2dc8239046e068468a845d0b0a09fc69345858da21c8c5b580090719060612381811a8600cc03e827f006616140de8cad055608ec64e458584422aea03ecd1f18a2328c6918d1b0506044c015857f0d0620b441787d90eba1dac40c80c9019e00140a8807c8303095c680803b0b5a349c0c082e705d633d468a82ff1a0d0c0667382ab1a45060612b8d01007616b4123828f0bee084c230845f08ba09fc122871d250e39343bc8181193a3e44375418188ba06f455e8ac3290234340c0831d188d085e1588c7c8077084c230845f0bee16542b840339962349c01d81bd0066326c12b8d01237e098c66e82191efa08643d0876b058e033a01dc03b037a1d4c13f80331936095c68085fd04260304230845f042e3e1c3b387691ed61f1c9b58ccd0b6620542b8829d0b220d3c17c8379066a335210bc5fd0426118422f8c7d18fe08642d988150f3e15c414e87c70b220d3c17c8379066a323a01dc753060200cc64d821704ae340406082630bfa084c230845f1a123344673829d0b663f642b88cd71a3a16142c98d250f42346c3ed803b047a3142180c2571a022e445cf403384ae340418082df05d608dc2f58d031a4a328c6738b910066084c2fe8c4b1a3a117c22e8463016e46fc115802718da015402f87b518a21f6c3af81130076020483d8d1a8bd7095c68085eb06a61d4e1548c9686a708848df4139837a09fc22e813918da1ed43c187530f8233c41a984670e261d2c69745eb84fe0c0411b82571a020bac16f8cf3193a338c0de85eb237e0a3c6768c6d0e2642122f5c1bd04fe00cc6798ce318fe31b47c3876b0f690c0610b8d09042e0c046858ca104ae340422e827f037a0de42f591bf16d632241c1810b2b7600222f5c2130bfa118422f822d0ae216cc1538ce48603095c6808217044217f4109846108be46fc644833505520bd467285990f49085e12b8d01062a0c0410b879904c609fc14191bf0bd60cd468f8c8d14a60aa467345eb84ae34043cc8263237e17ac3d64c4b88c2117c2d3858f0ae12e7e40a8ce68f5b205467a47998602095c68085fd0426118422f87990b661eb23ccc30104ae34042fe821308c2117c3cc87ad845215c23ccc30104ae3404109845f08c6169c5cf8ce7193a33ac3cc837d037a00cc3e487c70ed61eb47c38c7f016e46fc147822b19da009c32f805f05a6044c6254b9f8602095c6808221237e0a9c15482ff191e0cd46424b9185523232375c2a918ed0f9e6738c9d19d631fc676837d006606f432f8f871eee0f9a2f5c2a70552323a180c31504ae340410980c10bd6098c17d829d19ae16cc18a82f104ae340419a86eb26d633341808cd48dd71e7c3e38799054e34643758ca48f33339c64e86eb86fa06f41a745eb862a095c68085fd04260bec40a824d056f118422f929684af030422e849f0922095c1348d530bd60c5485f82b7052a349c6e4837d001206840459164856f354c85f85b3056e17ac69c8d11042a095c060846108be0b9c8598315042a09a424e84910f32199c7ec86eb0dda32bc65386d7173d1e6613482570182140c279872b17222e1437587991a4e1c4c6ab46eb89220c5424e82691e321bb43758b9f1a4a1b5c68e4f1988ba127c2488669048e2b040d0910c856f0adc6584b91995e328c28184f319521cac14c8f62856f354c13482b719ba4dac3d0876b17220a7c151916a972309a405482cb298d0ade1108d1105ce17ac18a826904ae117424e84910dd634946a18d1b08ce0adc3768d1d0dae2e426a1c45d0e951bae13484f3062a140c22e849d092206f455e87271aae1bac5c2868d158517ae68885eb1a2a0b7c66e45eb8bd6345410b825701820c8416495428b0b521c78c85851a8517ae2f582171a72354c12b80c1052a1e641348ac11aa60a7c151916b037a3d023ccc6671a9d17ae01a82690152160478c85eb0f3145ae67381c71919326e01a8033193544e622e849b092244e269ccd39196144e662f9445008a0fca69cd139018234e412b829904d22aea8a0c24d04aa41fe03191649a7334e46888d5320fe44e60de8d26a0ff02a4019811704d2031c3b38f6b042a3f64060849d092244e48a0948719ba0b7c1738d150dde41fc6ab5141842a3f646a25139842a17c412b846108be0a5411685710b6642fe14f8cf49a2342fc6834d0d9a22119c6864d53854a354a85fc2570a0a140c16a8342a16708b494082989e83327415282a3195a071c63b4cd788c2117c9414a538c0617c45294c8783ba0802529c46108be08442d9857104520bdc2c88cd68f4b16cc2b842b7856e340411d822104d21a1c28184f3053e33b43958f6319cd0ade6808269048e083c22e849f09223f6411d8221056e1e940a484670342294c14f8f40856f343c15b8ce4988f002462347a59a021e946435083821631e2643c2a519591e962828503190d17ae3d285eaa0ff1b5c561507b87921de2828c04518bd410e2bd85a30b8940ce33484529fb3169c230845f0b124a027b0c057021a0202020c45d08c601047b04f638e262e127b0c19102c93d6e651818118a13d06625818119393c5624893d49ba3099c6e84f0984f60a0c66b4efd845a0bca77cc34b1fb13a9670b8bbe9d1b006c01080fa9cdf129c39d84169c4b13d420b4e1797da) (ReplayFast.packedGroup 6 0x91c999800911a60e2634e8570866f1004306861304261c141c484430cd600042ff87fb207e22741c286ef0dd20cdc3908f14913b0c943fdc4010c1a0e24224938d097a14542108539101e4104401880d1e7e202c970807706421fea370c7050dc11fee7b384bd0a4a0e141ab8261066a47fc006801d02ca0bd43438927166e323c5a94389a71a0e221e8c5cb0ae10e2603b84010c1a1fec44e838904c2003400e816504c202dc0998381066a4b8428a82f50d0e0f4459f43898e0a0ddc1c4489d925610023fdc40112561fea342c70505b61a7c10f86848ff71c1403b837722860e261c28389001236ec370c2eb05be428c393440180ee084c2008ceb1aaa1c9427a86e10f1719cc67785fd237e331ca2046e18e4a0ddc210889d06ae33a41c482e702564ccc004440199d61c9428a84bd0d0e10042fe86730cde10842dd8539101a203c79f8803124e4b8436e937716a5100620092e1167d1006343815122d210843398077237e14541e8c15102d6453403892bf026101de10983770e22098c30b87250d0e1c149708f210df2355412e84f50a1e1484678852500ee12f4200816b0dc22cfc0a8892721d245a48a687f30ff60c5418d84210f160e1433983570c4e0f4419e8b6687a33ff40a8845902d61b0c39c87fd09da431402d83d12af20d44a2881148dc3185c392868709ce302c93f8369113a1084677951b12f65102273c169214e249c18a87f3070a3d9cb0844018c2e1c9403b8af10c2e1c9434384fd24fe1004a8d8ab288031c94343927f02d61004339867719de19449699441072e0094476817d0dc110061b4868724fe1b0c25e85250842110c29c800110163d9c7fe8f1d28ba139c27687fd0e72189c200866f194a2bda03bc077146e227c51089291466329433b84210886586c515407780ee2a4452088b512522a3c65286770842110cb0d8a8680ef12c403b8a4b11923cbc2108cef288101de51f892902de06a41b48077084233bc9bb88c1288133c63438c2914fa1a1c6788b51155e43a418d937716b133c63438ae902d2555c3c78f3f124e300a614cb5d18522a6458481a906ca4e444934cef8ce6169c33b469d8a421c0434e872699db331c22188590835331e1cb8cc7000133ae2908d5499cf06e49444ce58022008c0b289f099c7249c7e491fe83571a9c0d54cdd8bfa19a4a05865099b709a41338dd499af141c9aa910099ab335466b82691ba1335e66a8ead04fe370a66ac281050609ac6df4ca9803a32a2666c45d2add331e2218418995f135cae08fc128c2532223ec52108f932b62f886651f2d32a600780dc994f02842f18254994b171c7e04ca3823204346cd4ca19cda39941ea8e68993b154c8e04c9b86de0e2262bc36f1cc51f9e3f390f6913b05a425e889c90534774a3446c1836e0d0235fc6c30dea17a60b791cc8afb1e5c4359052812307d4048819a89b705dc26d44858e163f1209cc36323021afc36084850dea14a428d81a9107204e4ab0878f1fba1f8462b85e90afa0a0c4144139835204e264cc3672359325e3858d6c9927105c20c862701c24e8439c4c8f8636344c8a94c8d83e23f1a644d01318d92556820895502923302642c14305e531fe130928f0376143263ec49d253131e6193955c98db134c363912c9897483cadf86ee988f0db41c1471d865e1c743744b9f8a3645f25c8d36d20ae3e52561c43f22e12af626b832b22152a361b98d4c94a7017c20881231059179e32a85e693c315fc01b839c905b02dc07f482b905636440868df29057044408c8d668dc7154c64c46978d2e1a12370c7250e521b843719554900f2ff46c347c78d6a409a3e0cfb1151a12c425b8a948f6b38243d6c2a91d411e6626487988f4b0e5c000896b1d1a190420f479988ea1aa437344758b1a162c23a47698972424a395c80b22611bae8d381e68bd71454415459f862e400a2c2c2011cb9117e7ba859505290f9e2d883c6869f05d40f681e084af019c81a4217838e3a820c0d15503f904e61b1915d230101f60ee8125040500ce019807d193604e40c08503093a1cf410c87a10ed61e7c3e38d27196206f47c38c97069e0ddc1bc8cc71a5a07741ba418180fa337209cc27b00fa095c6808f0904c600cc66d921f042d01f601982571a02088403e827f0ea6117c691407d844201f40c0803304ae34041f38d230272117e90f82b119190f9e11085050182060401982571a02140422e849b093a127c1f3803b0b7208cc90f8239046e50342f58e4d06fa00240ef9083025e1da44e643e7830200cc1f38d3f1a750f9e110807d030200cc22f83e70cde2b0222fc1811a890f9e0de8cad1952167c2ba868323a63dea09ccd1f1a46347469f859f0aea170c41088070d0501f62c287530442089c27981810066095c68082130a06117c23183e7016e1fe4013805f04a60b7c175872b170a1bac03e87991952341409c8d4a80fb11743a5807c8f331c4c1558cf28dd7348c6a387131aa10f9e01983e70bd608dc3758cef0552324a375c2ab056231fa1f3c2270452060401982571a02084c230845f08c6126c24e849f09220c541f381a1011608e401385b929b10f9e24d85010066107c2c2875304421b4428280c10302117424f87230012077cae5876904720f9c3758b91037a0c6ca404769825e278463c475384fe0a0c68f45eb9a1e)))) (q (q (ReplayFast.packedGroup 6 0x4e4601896118164024604958914f6259c4b18929103e301a4b0cc531922258462f8a7a92c304e4601896712c630a425e8c0712ca3d9c4059457181232244b08be492cb04e46018c29180e05a4a888641212a2fe24b0c139180630a46038169246a533c3138bf901d2108c23f90948273259c1648c05174a301c4b181391816133c194911a8273329453d82c912c225941b18cb318122b9c8ff81a5027132ce65282c9180a2e9460384cf03920ddc8824ca5859230145d28c07243a2b9c50081a9194a302c1b1816f1e561e5c4358ff318124e3c87e843f17ca2fe431b918e994b0b246028ba518be301a648cc07174b0b1c50083cf18060ddcace8ba514f5323e1688c0498bf259c4b18852974b2e94629c2c9180930a60bf837718512e960bf8377174a300c614cc530a92309e1638a00974b2e94a418c08974b1c447908b5385820c125a5cc0b058e280459bcb370c4e18bc31b8c050e762fe259bc6f515ce0d2c59b8c032a1a29ec59cc4d103e2026c1939224966f2b9c37a8b3714f63fac4058ffd06c21cd259bc96712c607a488f91ad15ef4df46034a91853a0a54a4793e0951f17fc6fb486d8b3621b2543c4e3240525ee98e92009247480c271920491a713440f6817503390e8693683a0919f3fac40587b9062e05ac36194bf05563d1245ac63f21a1227607a9568906753c429d474d862e408239dc0f50886106c419850920f91b3e000852f256d19fe38288b48b6f16dc13c827b1ba516de748827f1b7113c6816949a84db3a04278826d0b6d13c63a68e8a830b1cec33f86ce801353a4004407783ea0cb491b4009801201dc30b87251ab6423c3828e428013061400484f106420e340958127009219d419080dd04a600548b2471f8016005406e45b580b2168c94a44f1830a0c840a0838c817f4bbc127400980ee02fc85b938d00110506126825500c64594648400986ee0024a0040bf817e1664173820f030a01dc1bb8321044e1acc34f838d00123354306871f0282094c0908089068614246638f848283561c2b882331f0a0d0a05fc1850e4a02fc0288f810892027c96f8321261e04c205fc077017e0b94026938d02ca050426cc705068502fe8ac8725041e061423e8321071a1ba40fd81ef09b202fcac384f104662272278c07722ca08d433a85b508861c1481b84f109e613e49328343028b05140be40bf871a083c0c2825302420bd405f874f8732331a05fc38d024201dc16c92ef206e13d427c80be848309a413f8eaa830b090412281850482083c30280770e9e0bbc17287250cca172c1389101116b1c9c3fdc4f906851d3e120820f0c0a01dc3a780492676172c06e80af0ff61c9444ec2f505b61f5a3fdc20f2202390a3a7c74f00ee1e2e66d8eaf04fe37123a7c2410e9e07bc1bb8711060a0024122838506ae248c107860520ee172c880474f848a0e32120c24100ee1e2c0c2823f049204dc1c082a18e9e3a8c1508e9c8e9f0a7c1538eb0848301dc3c590b70e220c141bb8107071a0e140f7800906ae248c290869d0e9e048412087fb1d0e37ec15a8e7c8ff70ddc32982d30f563dac3fd82a326d637123fdd36b1b391e2e03b837706420e3499d8127091e0024290869d0e9f18142e5824b04221f5c88c474d84ce3a022dbc2651d51123e9e382670e9909c61cb8399082e00020d5c2712256099c1408e84830b06140959400830b5004335807719aa0ddc675800880ef06ac03b818503f607bc39286f91aaa1484678418580ee1be497087250d663edc0d58cf080ef50049c6860d00ee098400e80b7001a24ac30986e1042605940c2866b0b9604c42b882470d090616306807706420e14130800d18be456400e8165066a1c140f7801502fa02f405b80bb06ae07ec37c86130dc206ac10982f50d0e1c84353869f288230a478a87c119da06141298071025a19d43138a7d0f161b0c294816b03121dec3ac8f671ffa1ce427684e5221e123c5a583b5167106163e0838506ae08bc2db85b514fa1b0c3c5816b06221d3c3de87810f2a06143fd8aaf01d22bca3fdc15124d22d423c5c31b184e2c142738b588e070b647bf46e1872e0e640008443066d06ae3708725113a13d403b82130f161be429a889d0a421b849bb87c10e4a1a1c3818515035601dc1bb842108865004004812d025614e4999880f0ff6200c542866f0d86488454046e1916a2274390860d0a4201dc370838504c20cd400e8d368dc324ac03b889d0a420ddca00800907021b846dd48b58c1a01dc5d2489d8e0a1ca449587050e5201dc306870304c2003400e938d02ca22746598c7e913b31cc69381bd19611c0e0d58a28866f100420b41ab8df2500419b81ef03561b76555892915e110068df928f083106ae19b82130e0606ac57688cf0e9106ae38184010c1a1be4309833704261b7446f8aed15ca335c81f83250d4e06ac30587d68dbb05ac25e852515da2b5c57888cf08461b72381c6f9066e05ac25e852504261084224844315ca2bb456b8af1119e1b761da86c329e22b9c29c845921f118a619286288803500419b84bd00ee1c9434384010842110c095812d1576000499987fb0cde16ec34f889d0e061ca42878539101e200c36e937715d92276392859904260f423fdc72505ce1be4674838119b9100603b821306ee19cc33b8cef0bfa46fc3028fa10262) (ReplayFast.packedGroup 6 0x20ce1b28e628fd756fc37447e58662539a3e8c51519951d3625584990652177c376474984a6320c127473fa62613b4a3a45eb861a0b5454643df86b20c321d0c35d119d0d3e1ae84bd06fe1cfca864139886a493a03dc07b18062b9c09c807b18060e8460384bb1066203c82088030bd60d3c59f938514f60c6c87891af0b7601c419093931b4e2df21a7c3a1180e0d3c605807b1252300a1d0c07b18060f7c1d046a386d652aa1efc34f1816259c4b186a314f64e1426b8b3f07be302440f8c71180a1ae4573862f254d0f7e3518a7b028e135c19285eb00f6300c4b3896307be202ca2b916d097210845f28749180a10a421a8bf914024ed41de808726620fb21efc6a314f64e141ef8b3e8d470c942f586a3188e2cfa351c34f181601ec65b8c028bd70d3c605807b18061b0c1b38ae70e9a2ed42f58b3f036e0db499b8a7b2a4e3024382833f05aa05ac03d8c030e9a2ed41a78c0b06ce1b0c7f5880b0f720c3418d91eb180d17ae03d8c0315ce1d345da834f18161b0c0d4903d181217ac00481f5180a248453d45eb80f6300c573874d176a0d3c6058929180e06a481e8c0924d21e5c4358f6710160724a788a0103fe17ac1988be5069e302c03d8c030a7a414c21086a318091cfe26f883c88ef0d9462b434f869e2cfc4b086f917690f7e7b3911515cd0e8609c8ae6869f2b9c4ee807b180604e63a68bb480f704e459f83df18120d3c5da807b169604e459f807b050b1fac830407b87be302409c8b3f00f6150c1428a7b069e2ed457395151816077e3858af680f701ec602834f176a04e459f83a103e2077a1d0c3df18120d3c5da8ae7069601ec602854f1cd613345f284330fa228021a7c139167e07cc1a790550a9d0d3e09c8b3f249604e459f81f300f630141b88c0b0c5e5532142c139167e4e1403d8c271809077e1688a0080f704e459f83df181201ec50081f127324194a8294b308962fe427c8be5180e541c2a78ae7076a12fc53d849903c2077c1ab80e1050a2ed41a587d0850b04e459f83df18120dc460586bd0dea18dc90284e3106901ee03d8139167e0a140f68a7b07be302457381f3176a5454605946f17f2039c1ac83731c1901ee09c8b3f050a07b453d83df18122b9c0f98bb52a2a302c4b3896303ba01ec5f284cd088a420427b873f1ada129c2ea94290ced01ee1428139167e07740f68a7b07be302457381f3176a5454605946f020e0f2403d94c306b23632142cae7242a2f94083834f14f601ec6b8957d235236bc73380c5074238c402191ef05090d3e90a8be502722cfc84c8175033213e4210843f03be2fe407083b5069e2ed423b9117181511de1ef8c090696146c37a8b932a6a3f9c34389e9180d0d3e09c8b3f069e0d5c1ef8c0906e2302c37a91888273072409c8bb508ee29ec0fc8c4b1402317c3f2843f28f62fe23f2cc4b0fca280262fc139176a11dc53d81f92a0d314e18a838c88ef11dc5008c4b82722ed4614c321174b07ec1c64a8786363fda23bc4770fcb0b2c602447787be30244b3896308ee2fe4a37843f18161f945f284c100f64a8c60384cf15ce06a40718f31062a25962ef8c4a8fcb0f7c604847717f251bc60586f52b322b9c3138c7a88ef04e45da816902fe0f7c60480e508ee2f9422290810a1e2b9c8cc878f0f221e1c820889b23621d2460384c3064217841108677272645eca0d447781ca05a429584c100f6109c1da8f3908ee301c3f295d488ef05a4260842700f647cc2dd91fd062a039426786ef15ce1ae4985919887bf259c4b183df167e04e45da84772a46301a23bc3df167e04e45da8477180a43f45f2896514f6147c5434b378352556a543c009140201ec81b8687237911de1ef8b3f02722ed44b28a7b02d22cdc60585290a3e0b2c50090ed03f6560c8aa8bf921ee301c5f2862d084a0ed425786bb08ee1f7c2728a8687bf0f7c60384cf191a55cc5008bb51852323a1efcba507be3014614d10314022bf41638bb4974b259418d8a7a87bf2cdc60586bb0a3e0f7c5d28a0087bf2cdc60586bb12ca29ec1ef8be5099a55cc613c2c917692e969cc8f5317f22f94981847692cb431c99a8ae7167e25945da4b378df21bfc28f8bb5174a2cfc57bc1b70a660dcc8f68c7d0c9d1d3629a8af70e9a301a57bcc03104e205c3ea8af72a2e302257bc4bb104e203c40194230d0e205c3ea9075068e2df41648d4118091d366018515174a2cfc4b38963166e302c1ae8af718121d341a38b7d2a363014467924f14f610d49be8a008e9b0d745d28b3f12ce258c613937d0e9a29ea57bcc030d860d7457b834b25961bd4a8a8a0109720b347f48a7b17ca2df418a85e30442028412a4af7980630a46058af715cd30a65d28b3f254a2b9c53d960918052cde5d29513167d2bde5d28b3f12ce258c1ae91ad2a2a2bda3e8c7d118162cdc60486f518512cde361835d174a2cfc9cc8bf9191a440c6038c05106e3ed493847d1974a2cfc0f88b3718123efc64684af099a301c3e88be4966f2e9459f8b37254a544c53d84c3180d30a65738ba5167e259c4b195152a6a2bde57b8a7a966f2e9459f81f124122e9459f81f1166e302c5f287d12a26301a3e8cba5167e4e645fc83b50a4e07c435e831920ea1f343e8880320be30140a98cc5094629ea5d2cae712cb258460586c312ca4a9c3178c0492cb)) (q (ReplayFast.packedGroup 6 0x12c478f880b101e3d9c7fe90411aa2354c795905319b1354e0f4832b185935461ae86c3260a1cdc3178a9c9a9b0b2461849a19872267c4d084b11e3e202c4078f6720823cac9828b6926fa2a924b3c9671a9a0ddc1ba8d5106c63b526a8c1a919e60b246194d4d92ce0b2466ccb5716c633645b04d2b9486292c9588a4899b30d749b8496792ce07a472e496785920d6466c8a9d12ce2a4a66cc151096e1dfa4b3c4b12596401418b8a9e8a17190479b421d9a56259c10e850b19b207dc3ee8f211a1d259e10e89670696306a4b3cd4d1a56259c6a882c9043a34ac1638a0d93ae2854a378101141a03a47044d518a161dd626881f70ee93536695850b043a1464a8c8d0f188607dc5a28d4b9f5e3ee40a48315246d310e1a3834b0609181e69f86ff0f4a504430b860709ea0bdc8088c43297534ee691937e9a5708744b385191a7634aa6a3c29d052e030419a90010381351619382210136076c17e82331e520a7414b80c104ba0704a2093f49a7f1a7c9c54d3b896214ec4058f671e562d1269cc29d228e506a69bc519173212c429d880b1ece0b04697cf2b1641259e4b3850b043a4a941b9930d0fba157e315855f22bd259e4b3850b043a4a94696c2c7143534ae10e8c0e9a4b0b045c24b9985822e62691c5530bae4eca68ac1e9246d0dee76a837b1d91259e10e850b254a1194388911706e606dc38594dd12ce343e16382c113cd31e60af8c788fbb0b243ee450b843a142c5404a7b884a29ea285c50b1a1e3454a3780010e16054425b821d2b260c5c874901f12121a1c3be938b20721e1c1608b6516420d2c0df82c70182275c11082950896097466d908b28493456687821d2b26344e1648b5e9a1f344c10e850b28de0dcc000870b036e54c43158d0f1835344e2858c91043a343c688c2c91875343e1a58d0d82a212dc1ac877e8f83564c5b2450b843a1f042858a4706b622823e0c50b0f8130263038725224a255a3e0c21d02a211943e095ad1a1922fe2c983ee8c571c2c315450b86e6343c10e8359152a22fc460850b0e1606dca6e8d11200a0b1c18a82c113621c8caa5822104b62a34604824a9a2322fc460834b0c562a82687c1510a16087423287c10a321c2c0db95311a1e56b429d4d0f930e0d643bf834b0c5630d2285c50b043a0d644504d0d9e3e2a54ac98b58914311943e088a102a205ac18b92510b7e2d62450ca9529de291a3a0c51920e63f4c5cd450b86e606dc38588a129ba1d243a0850b0c8e0484486474191420dcc0db870b043a53743a4954b2a62343404987411e9a1b348f4474181ea465c96d812d12da4bea285c377040a1d0c25581e10a161d02686c3771a0d22861bb88a11a0f0814142490d921a40aa450c8a119d30dcc32748a1914203d466ed1ed121b0dcc2559196868b0dcc0db83449143169c203cf4d2a950bde6ad8ce0843b0874a57821d080e0bda3ffc66b0cca56bc8cf44079eaa000426786c706ee544438591ed0c7218f487784f309f2101c6709016880f1b1c8f68f550002133c2988abf27163f0c00c802302fa256217bc21d080e0bdc0e484652a2218e431e87a5202e0ca467242f7839211949c587a506520bdc3ff4407880e08723d2c3990f49157e320800085ef08540088023041e059417b44078d8e54448f686410c7218f4000855f080e0d2c5248b5b169e24340b58317202e44bc63684231679101e19484068abf544432080010e161b1c35390c90c0e13e46708956880f544432080010d8e47a41ab91ed0c7a18e47eb8ff50bbe1ba480b88a102a21dfa10eccdd080e0b24163821d14090ba62af8ce8843b1b1c26b832b0dde08740fb9563213a110427b84f90e7a3f1404d819b05d23d341a14407880e337468382c92a263432383c7072465343669584b1283a515c4058f671e560b1c4ea4d07880e367a682c34b1821101e164840719ba4a9425885190a76202c7b38f2b1685101e1648cdd254a2d5c28c832b1a5630c41a58faf0292026c9268407172d340ead289aa99f33cac4d24ce98aca192a66ed51319ba33b467c8a3f096e05446748b4099f344d41ab81a92b26403c53e4cdd99ba33d61648a7e99e70d6c8074cf189623f3266ec4b702a2564c5a3834b19b933b63538ceb86520872674d5ad1fd53376ac283570eff0c5c3bf901e9887422c12e8c4299b718542eb867699af1c4479083049997190422180f525ed331e29384c32392109c1da877b0fd24c2425149259fd6203c820880310163ff43dc86bb09860d9c0b5831b25aa43c466091b9061a249433d857702961bf40414cc581ce5642659d43d04a932960d48be586d62f9247ac3731c1506060c088f499231c1428f8af6991f07240fe815499130fdc3004c838bbe08849d94c7d81420bf2638d327052d317ea2f81348123057c0484c5798160bf2625c3eb077e1942613cd9d022237822eac6150baa19da605c00b2af5302616c92ee887310e42a74c078d8e4d4c67c49238a0e142419f462d89820ed431686c3124530160d489209807556c0d2941697f3169c3774be596e6456a5dac43520152df607a80009697045c29e4b3f8456451a40dc51510352b9e0c882fa94f703a48b949e9864e089c04b824a93bb3eeca114967864e08840ed88af032213724b1c5fd0b6219424b0c2031cb9233e6dd883d9256123a41ac41f0001) (q (ReplayFast.packedGroup 6 0x13523c1c18705ae08cc1a58f1f10163ff405284ef20a62a6a3bec347014a2e0a3a8cf1f10163ff41a580a50a3211942d28999133a1b0c1ae84ef1fe21cdc55086fd0df6414c31a8c3b10020c9c11081491a751d361108d468e2f088468b82f12882057c2e5802701160952358c1971f3d17be2f782f28d0b1ac477e44d581a64be216bc2d70466061c78f880d0f0e202c7fe80a50a3211941ae8ff1200a13b48628315038a052406087dd1a1e088469c42d785ae08cc0c38f1f101a1e1c4058ffd0962029428c835d199e4b2c7f888a1121624245b284ed218a052469b82210d0a351216bc233030e3c7c406878710163ff425880a50a320d74965834f1fe2401427690c5062a07140a480c105ae345455082c1283e1c8a16bcd1504b30b2454d4233814a303a118c2c71439082e26a8846837f051c0f481b702ea401ca7d9133167e009a0c3c21d014a385a0b6c09d0892553a052c16d0466029416b8187037e444c19584d72b8248741fb8c83170a0b3450441bf87ee2d1c28c832b21ba483c35c868706c23be20c3c233043a0b5c052816d037e082c1bb820306560ddc0c3420b85ae05b41fb821d014a08cc0df820b0b4906fe0df836304620ddc101879c8463444c1fb820b1a4906fe1fb832b06ee06fc1a58230837f0d841fb832b06ee06fc118cb5b1e3e203479f8258837f0cac28c81bf09623f8c83386872acd082e19585df041506fe1fb837706ba2d6c917834b1726218c34387871fba1d3411894a50292180c0df80c105064f9458e423382da029416b821d04660fde38286a706562af487a90c90ba6435439284f90c1a19ac6708271207d08ce195823309ae570490e8c83116908ce5a481a9046633cc61c4259a48a483c2558687208a08c2119cb49069606a428c83771e563ebc3c781490f0e3f740e280c104621d3434387170c060a0c9f287828463135c07e82032019082e04d8d3c82e31b243628b8882db08c41fb4143aa2a2d6a052c2d70286029487a832b0d4e1c140db90d50e4a33843358271103d02960a182d7014a07b426b832b2b8239746418c42814b1df40a182d7043a22ec0b682d7028612c478f880b1ffa20347f98f3f0f0e1ee40a3832b036e05d426b853318f2282416680a5170a1584641416d982214644f240a58bbe1464361835d1fe20b3427686f30dfa2e1406182210cf633841268c8305aa08bc11986c91f3e0c4c01386ed02da05c4052825b0d0e3404234820b04b20e443a849e58bbe0cac26b8b930d0e1bb43648c83058e0b044f148bb98260cac0ba84d7183e14cc28c834b117612c4a2b880d1fba3cfc2ef88b51906088433d86c9066a1bb414b89a18d0e50aa45dc3591175259e3648c829177177c45a8221190634647cf824c91730a5c19a867a916b0b1c16089ea8efb068c0a1c14321960fde1fb82d70efa14648fb868717262a0a3bec3f7043a2a121fbc3f723ee0b5a2f6d51509df14a425b8459257205ac39983170d860d743a0877b0efa41043fe83910b061ee47fe8f3f297e0824277830c828708c40a143f78d0e4ae2118d53b05ad050e0a1821d07ee08c445a82c70bd922d67f9886920463c7c16389ac87ef0fdc44cc2c713690fde0b583170b7e34341a58c388287087416b88990d860d741188143152e3c7c4058ffd2c261cdc5458627088603d420d85df065222d41fb86711906337c9d941438a3211945c98ff320761a1c434831520463c7c16085df14aa088468b825505f6024c0a1423182d608c244cc9a1069634345424231aa2a0c5c2df898d131208c22d2c3472ae90b5e16b90cb0b490b5e44c82d7043a0b2460c84b10a324c5c5a1489991720cac2d286a7043a0b2460c82d71e3e202c7fe83610d861cdc7f886f3101a3cfc3c387b9096214640db8ce1113222ec1a382c706fa0aac4f2830905aa19ea45dc2c7218a0b040a493f313c922e616b821d0b4a0b2460c8f1f101e41044058ffd06c21c4428c86c30e663fc439b88bb11721bf437d86350d4e0ca4400814927e6497216bc2c9181908c61b086c30e660c5c95c816b0ef61df482087410f723ff479f8583297e0c3411882d6913355a45be937c912f1b0c953483b81260bf23c1cb2519e22e7234bc7050d8a0b6c34b434f862e0d3a39cc30313b119ee1108d170bdf434c17845a58592259c1638a0489df169416bc67b096e14a428c84592bd61a4c37e883b0e721e0c2f782d7027a13ba2f6c5290a3211644d98899112e12dc399816b062e4ae41ae86c30bd92106a8a946c8e3708847ee8787173e43140df86870e36030468b8603066a0a6a400cf1f101a3cfc2588841100211aa378c6f11e3d29b616482c714312176108820f049511b642e846c82071b0c294926902de040a4c9caa52b262da24b3c967184608745368d510d86264c953862f182d264e4ba82c913264df45b04c23843a29b46a8896706ba1b0c1648a9d2b261ccc5b0877b27323ff48db8c228e6712dc98245ed8ef61df43dc8ffd0ffa3cfca5f830d0e661cdc2d2867b0bda57aa6a8c2c9187d29b64b3851914da444c66cccd90592068c5a14cd98dea0d2ca8a8ff31fc23f9c4318687062a3f74a52860324ba0b2452281f10442345c9f38e3694db08741bb8cd903920dd46a881f714d9354610e959305922a7a66ccb4910c307c44304967843a259c1a589a11a9a) (ReplayFast.packedGroup 6 0x5b410180a50f0a066c00c834b00461cbc0be834f1a0905f64008142804700641a5802300f61d5455290e31871008e5b4875516a9006600c802302fa40241a7d589150505f639787ce804700643978143069e545451f40198b9a01ec3ce851500320e9c54240198d5a132422e8c4f0d8e56d40c389570032008c0be89590c8248cc27b874d204d1e763aa8c128b9b17345a487558d8e1d522e6ca412c0e2d420cdc07b0656135c3568161245a066c0cf85cc8d5308bc86d45d38002110c138418789921aa42e986e682db1c6c3568785030e0584195922d22c202742ee923102d91e6619586ad0f31061e38d81e50f0a1f043ce87d3030e4c543aa4187830e438c55284ff14e9061e804878d030d1f4e3e087d310030d2c40e434f869e29223e9c7c10eaa4c5442088130f821d5498a88410fa60c5c4004841947a12e46954801a00640ec52547d38f820d745a4479d83ca1c6c3c287c102861ab4264879d0f9f1f4c0d48fb9062e40f454c41439486050c5ae47c192d61b1c29884c908ba1ab47d286e70656174c4ab8019004605f44ac86412a211e1638d86ad0f821e1428a81e506ee08043e78801202a438c5528a9d112e197465f480190022076524881387422da2400c377040240523e7c1e50f0a1c6c3e786ad1002438c54e8f2b1ece202c47583291f2629d2400c6ad069620041648f2b1f723d9c18a880b22623e4c25c8a7090030d2c40947cf8f9e1f761648b608f9f582451f47858e361ab43c287c10f9d1f4e1d38a968f9f35341a582c9074e2a4a3e0c32b0f333ef4376478583ca2d02277d01723ed0e9e18b8fb883cb13bc86580a503ca13bc03d851d213201ec1d386ad23ee50723a8c6c306ba0c5c3e743a780f60e9c3c2834b0dea147484083610f321a1c3a847998a3a133c5c884750f321ba435c94848f0b21041d347518a362e4a277c0a509de171c03d44ef814a01ec3e081e5014a13bc3c2875107422a0a3a8c1e509de02943c2851500f61324a8a8b930d0e0b1ca3687510582269a3c2c07b0f0a1f060ba86ec8f0b0b1c508951513591bb63568161245a0cac91593470dd11a5e32092328b9b4d1c37644ef83ca0e9e163951314150796052869709de3234aeb81c903ca0e9c0d18a82874f146c66c41e5991a575c2e686c306ba0c5c0f885332bae133c28e946308ba1cbc4ba93990d5a44747ca936d0ab60e9c0a481e50f9e2a3ca168c428b9b54541648c2a89df1a5c052807b0b9a171c27787c10b4a0d2c3c285150d5a132419487550ea208843648a9d2766493c2f1842f14e91f063c284ef06c21ab426487c1062a1ab426487550fa60b2454e87511a491f4e1b086f51fe64b2c7fe84b910aa0b043e98751262a29323e9d0c314e11f06361851506fe40ec3e787cd0fa605247fe9023204e584c39b853d09ea2a2c313842101ea106a3c2c4c90d5a13bc16482c115261d4452a45cd8d2e0e843c245c79f1217321e3c5c7078d1e16052869700f613243568785069625dc2e6879d869635343a885a48f0b01ec361835d062e54543e78149209e304234bc6970e361e0e0f88fd08efb1174a478f748e37029403d4697814a544c38d871127f201ec2e6c705036e33842998521036e1174382850d209e4d5c02786a509921a5c8f8815d1f023dcca47903f0ae220742e680270dda02f417084d88e37544c052871a8ea3177c19489670dd91c6e03d84ef0e36307cb048a848e37544c60945ed856a3a82277c17503d2058480642598832000210ec3171105061e28a8feb0a7612e453b40a5858e061c10e80a50e360d2c621825914363c8450a84ef136218bc863889713ad096610e8c430eea096410e8c43069617b479087508bdb09640c380a50bda225c3178a9a8ea3072405287c11541096610e834b014a09640fb84d121ee051c5b2899b2ad21cd6078808684b30874621834b030e087405282591e4217b4550471b830e087405285190e6a1c6c3a882c9142a06a48eb91130f0a286c0e28f210516279a3a8c21d03ee14646a5474d82923eba38dc735043a02943a689d703da05d426881870a323e9c87b8a1b20763fcc687831510c6441c38d474d814a2d1459c821c810f07dc0ba90072732000404347358e6a061c1b18849014a2a0239ac187043a029428c825909de291c4d8836103e24e648818a89154218dc37a87350582218c4358a591fba1f541108719294a0dfc3438603062a345c9f38e5089df17b40c344d58592285212cc187014a17b412c4087810e009c0af88d2846713e4824421d830e08cc10e80a50962333c5a242d7999e414c5af421d830e0b5c11984d509de1d443be8f1f101a1e1c4058ffd189e029410e85191fe213b4193861702ea051c38281b719c208843a68297228e3e9c0f3825b280e065c01f805f2812009a0dfc705036e338444e8001037d13be0c382331e3e202c7fe80a520a6305226ac18705ae08cc3a88705036e33843be8f1f101a1e1c4058ffd0f720d2c3c184d5062a08848a380c1058e0d8405285190d8613bc7f887372c2623044d884ed0c4e0aac54480d303820c2407a844302920b548b392f889ab061c16b82330efa1d443c18617030e0d841198f1f101a3cfc3c3880b1ffa12c416b834b014a14641bb86c309de3fc439b9613118213b43138a89044219ec3a682d9228e4094102811d0256)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x55a40a38734891b3f54246920a8e3723ac38d802292132e24110825b052d1c6e34684b50e3523ae042807a91a742644ea4085a71a0212460c91f068122ee262851d2b3522d61bf8f5729a122861b491088a031424280489b84e24be217bc70505ed06162d781848bcf15d42f34895a712008a1a2c70b0689024619180908e1b00bca43460b8e1a182a42ac11b112921460908b22908f14645cd484180622e0241cc57b16ed20d60259150903b10ec4bf44fb89f625c2409c8270045006636880188fa718f431c8641000215c2041c48901051f0626191528f4b0c84a95479d8d4a3c423c1c32127811dce05b8b6c8eab129482c45018a0224e2251c4c309451d462138cc88e57146c44d4085810a3f422cfc851021a2b6a168c51d098a0a7414b80b1224d02163a8872b03da0b442cf82c713b202142e6c02306321732042c0850c011d4601187550ea20b44329851d098a566c1ddc86506bb3fc427286bb06ba1cdc18e816b0a52130cb098635055652fc3de87b90f021dcc42191af00b6215ca6883d30aee0eea3aac72b010a1d443aa8b690a3a1314011959b0f223caa3aac72b010a07c41638a1e8b9b0d8c2e6475195061cae04280230696525c30040858e560b448a4844b2b6251bc04281ed14122d1c01186bd1e5605bc5ff95b317d51cae168872b01091d260858d688e57147485c86b528de000435084c52b6205844ad801120221cac1a5845d001651bc2968a8f29761b3411a9546810b0b44a378377010a2b12395d46f000256c4262851d0f8e256c0088c9686f70aa470442d186f60b440fb941c85a3008c168944d06f607b45a1471ba846213c26ac7d520e90b461bd81f7283a0b441bd81ed03ee008ca2689d086f70b1c1bd4475a4d640aa042c1b70e160dcc042437b88ea0deca0c834b08ea0dec01182c9135e286418e90a886f7452428e84c503e24554095886d09aa18841bd933306090dee1648b4306f618065f6802289ab14742628a9088eb14741bb847503be07f223ac1f109aa07c423a44d589aa0b2454e44d580461474262959b0f223cac3ee44758046513451f802306961474262959b2b51008e011871a874705bc8238f2a833f1ad41d1936c810b147422e852d0a1a17fc1a04023858e006423a8601004611e44d84023803218040428a1d08ea008c85781490ea2067c26a408588ea0214011851d0dfe2bda300c023010a577c3aa4475810a008c28e9099010a008c28e801908ea286c4d8951503be287223ac7830045021604284790032008c042847506be0ddc56290691e561e443dd8db7059230f454d86c3112e0c5c155831088eb0ddc5628d12810b008c00c8475010a194c2cf89d71436444c1a58a0d1439021623a801909aa008c0fb808488eb008c1bb8ac508e9173688482ab112d11d600c84750696344223ac2c908e9167e0fb95e488eb00645af83a7153510ae23a85e486f70d2c28d81a906c620e437a86871f2a05247d4423184ba18020cfc0231e42310a0cdc637198903f631d825d191102962158637294d008e011801906ee029407e872f0e3611e40cd82030e9a067c8048c1a833f006480a8b6483371c6c07e80a500321cbc01184790e9a167c1bd40fd80461c6c00c80fd03360b042cf8ba68337006411840fd814a0ddc011871b01fa0dec2e682030eaa1e940b083270442067c4f88d2305e20b6c0cd45cd86f6008c2cfc16109960c9c2e6437b804605843aa837706f64e7c101809d02c2132c193923111650dee16080191a5e2dd47b384b90e55071625c945681fb1c6c00c8c37014a00645ac81a9004611e461a851b0f823cac3c78787038a03047ee81611f720c545cc822105f6268414e40a580461c6c00c847901fa02940b0837b069634b21bdce5d064e08841bd82f103ba0cd4203ce0902fb0a8c75740fd8032343c052c161099605d407e40238032008c0528407152a291c551900906c605f43e944c9a71a01ea203c40707421322203c0a5004600645b390e3186d0296052801915010296203853300461d540db84c90e0a029400c807b0a42117435991f10c1a185c63f834106ae167c1a383a1174d101e0118407003230dca8a8c3480471e741bb874904020d6401180a5003201ec1a5938d0fa51d263aa837706b21d24400c2050e160dcc0db8e0b0c8e4184a6e864102f638cc416829f1c751d263aa879d06e6029403d896b0e1606dca98926329ba1d241e885a48e930b0400c96070e160dcc0db94dd14b20f461b9870b036e54c44b5954b151a096c12e82d905b64bbc1e840238e9200642cf8a47004626c23e9caa121b22d923a4c5150032167c52381a91e561e3c7b387871016071429d853d09720304210947314e50f46a9887490bae0f423cec019152a1e745ac80a500f60e9c3e0c019130a261c3aa834b1e8e30d23cec019130a261c052807b0eaa0dcc9318c3506960dcc3c2c3591da91d56164801918291d3661b8b59222630d234cc397073220d22e6c0fd0442026c85a44c98032303a203c01907425824620434f9e5229ba0f2d1ed19ba33a436680f5080d066e385942482c71474aac40198e3600643568f9502c64db48a4915123e9061e3568f9502c64db455f91512291006600c817da71a1c6a0b6c6c72a2231b40c38698804714540d48f2b0f1e1e1c0e28f6710162d2a00cc1e506ee) (ReplayFast.packedGroup 6 0x35f47018ecf00fe04ac76641b980320b1c31586330d6202141af86a9064e11e42958347017e008c30389e3171a026c9d186bd063205bc7958459096a35fc0dc8b71281e1e42354c34b010a008c2d28a11064e088404d86bd063205bc79586a904951ac6042862b00320d1c5ce82c7142618cc1af809b03b608bc01186bd063205bc86d8f2a8c6718ac1a3834b017e02145ae8b5b163a181c1648b568c57225426ac085017e2d0209dc085168102fe00c80bf02761352184c2211a2e093416a822f061104ee011831902751806117824c827706dc0118813101e200c25d92890d0e1aec36f857710163ff43dc872f06c20b041639243237218cc31a82ab0de61bec6708147036e05d4300813b03d2401c2af95a28277220443e813a8c030c9c68b82d50611135616080bf09aa00622afc00101ea1d3c4bc44d5828e06dc0ba84d503d2401c44e94fb00020c9c04d878910ba009a26ac023058e021418c888f13c60d8481d82c91422283c0db870519c2051c110832702ea14cc691908f04b6097438b82db066a15c47d391971a16172ca0386b102f502fe16080be891b031450141bf9f020a720dcd3fd1da502fe0db80bf00321804952911706e61c2ca6e81b9058e473c0118813101e200c35e84bb06321b7c2dd817a837306dc38583732a62157c3858373036e537488b8813101e200c01184bb0d1e1694a11832703b608843438ae682f7088445740bf8032021405f81e9113a4a946108b9d02f6567c619417ba54a07a404281bf202a30e205fc0bf010a367a05fc085017e0d2c1638a13111a19ec50840bf8f0a02141b982c71425006600c84d500460ddc042820102f6152405f8a39068e123200cc62b05820d8401186bb017e021400c8a5511522294391839f0976204c0dc94230aee202c3dc8ffd248646e4319863505561bec09d468f9026205c3ea868e8c570b04315468fa0ea008a315c0bf16de02fc52e808514aa0dcc40988170faa22ac453802320ea18ac2d244d589aa1a3c40988170faa02fc01182c7134e0d1c41b468f810a02fc52a82cd135913560bd84d51026202c7b382c719f113560428377040a0a1444c40bf859213540428377040202fc3978361289d135626a817b017e0d8401180bf1026202c7fe92430c4e46b4407880309761aecb09868f14fe200439d8a78900320042dd8319073d200630b82630ce24d340959435228d1a3e54e8a8b0632110c87d86de89ab05ec26a82c7135d135601180bf06c246b426a881310163ff48dc86f30c2e29bc03d83190046204c4058ffd06c2490c31a91b90df61bf440788030f7212ec35d86db058e0aac347887110de04ea26ac2c7136505ee0428a7c817f0b2405f808506ee0724100802302f6204c40585491ece340a0bdc0bf02f602140e48a990c0e2a4a0bdc023010a0ddc0e4820102aa06a454b8813101615247b39261136502fe26a817b017e292c3038a44817f1c140db8ce110022a7c546954b04b60dcc45e81b71026203c40180230976537435e8319058e1b7c4d785bb04420b6405f48018e0a06dc670867b0c0113560bd808515322a4c521808506b20ddc37f828519ba35040db8373067e200408e82e7228d0f4618c837e82f702141bb817b06962a945248a9d0e1606dc1b994dd06b20f44400417b82f613544698a450c9733748f68ce92a9603d4366825d0c95234e0428023118a123452148c58e1606dc1b994dd07a1135604280231532123641383a389aa205a0bdc08506ee081472e408791ea4184323817b0c8220b2042c023010a0e8c043807b096a123481c48c396e646e2430c51900f5213621f84048e6b129c470448d8d0e495c011447385b6345a1d1c2c9109a0e8c246873516850e8e2468735010e3c840a98c43074611cc4e8484d810a01ec2468735010e231451f4735810e431c042807b0e6a33d40439103010a01ec46280870e223c841828c432b4e0e8a246c0870a3e123484e884d10c20b2446148c5aa6e4ae2461c087010a01ec0118a4520720c7448d4861891a07c40438c2510c21232426c48d010e112c8f08497220618044b5913d0c7a18e481c88ff28811d0664293f2891b021c3a08f21091a147c16382c911a51d063888b528cf70dcc2af448d91d6146404380231e4251b418c8151091a1a1ca608a6c8747036c6ea4087874617343a0884d0cf6230c84e80870fb9230e3a081531099021e27c94fb028e25bc043484d8cf60b1c50447418cf60e8c042807b15061cd6164871b8046455c3bd8ffd06b919ee01183a3010a0d2c6f6807a8747008c38d87410e6a23ac28c84b506be1af418c8f2b07461e3c16a8f3f064e0b0433d83048e6b1d0438d82c70e6a54644ec81530fb91cd650f8b69133e1cd23a0c741109a06a438d88eb06be05bc0e68791208224e446282c9153a112c4614939804612d40a89454918723ac38d81c913260d7c0d4816f039a3d9c3e687911006008c25a88c320ea1af418c83a32846310c36f82d50d0e336c2dd902d0ce921363a0871b058e008c475884d13651d064ab87410e36507438d890b0fb91d0638d88eb08b2008c49c895728de242c5248319169e05ac39987410a4e1dec1cd84a322b20ed459e49578e36307a49cc2c70e3623ac01189b3143e27640a8831d06b20dcc5468e2305c23b42485c1f105091c6e1a5871a8e6b)) (q (ReplayFast.packedGroup 6 0x49457582c928022b22326c0430882349c6948e09025e150c54782ad1da911460608043026e07ec203caeb05922b22167cae501d22aaa021c04315d102d642882af1da9010e4df80b501b63754203868502163b8472e8e090a86017c1678445087e010c84c86b08087036c05180431b762aea167c68f0e220c141678aea816b26fc20386851dc202d4222843f08a237545fe957d1c1252f422fcaab01ca2b92228c6851dc202d421f84070182042c704805f105a3abc14c86670c5902d63428ee10c9a101c05a8dd52afa39740fc8836816b1a14770845102163824207840700be39742a180c11a4e34a405a850d0e0a20ec0f6940304b6117c14c483b8216382402f8e5d1076028a3bfc6351ba9101e6c3877f1baa101c42e84451025085e10b8eae90bb361c3bf8dd510ba26fa326ce5d0a861932203c813080e10fc4378e091a4e34a415182ad1cba3abc76a8543151d21be2038813087e296a203c81308a2101c42ec10d1cba382405680d710774eb40f98837858e0b2c56748139dc21a144df477f9b0e18d608989be880f27143c2863508221dfc20346359dd24f1431a477f8822382415482ad1d423b542d9836f1f391936a1c86b103be19343bf8ee915ea18dc5874109814e042406348078b363b722f6c5ed1c1120061e4844e8fbb10447a647178e2e28b23e7c0d7016205f23e6c26301b11e361558ea08f1353e4771478585960b244dd4439899a10e23bfc64d1dd21abe31786ae8e832f9c5fd473b8c5e18c461047338a9228ca398c2a51d5d1c8e39180e301d227ba391c9cf01ce2ca2342c11702220464342471b95de56345764717946628dcac68a348d631c5c35842bb85763aba38bc1011c121bfe07180e913811ac655689b702021cc2357cb0f0c622bea10bc29f05460a9410b46a995a21a7e346807a8d1f18843048ee688a327fc2288ee08d0b38244038dd48c6b18bc4e5460995d62bbc3048aba8c6739d42ca8eaf26b618b61528ee88c5700fc90c45cd84c6173230cc36b197a583a308cbb90c122ef22f5c019018a27b22e6d333216e523c7b845a580322c9a278d113186113561b491e688eb0a8c70443df9e9223021e8c00b044620ea1ddc4250c590e9e00c8bbc874300645dc4347ab36219210ed38716d5050e00c8bb68277146c848408580322efa011ca5f0033006409d90e30276008c1bb8085003205fc0e48201028608741a38549058e278a10ec019074e04ee1dd8143043a04ec409880b101e1ee482083a107be0d1c1ac82c907a22c7a1efc68f02750e861ef813b877604ea10ec3bb02860064011831d043a0d64801834707422c9210ec3bb06ee0dd4042801902fe08040a18b1d043a0d1c72843d18dfe006401184c3063a1af40b59157203e0c3403d814905aa148435786b30f6211f47e78395075a004427843bb87a20eea239d54b251e33321e8c1b71026313c1ef880f2082202c3dc80230d7a0f421efc14300321694b0343bb8776050cadb43bb836e0b041dd43d18e0a050c0118019063a05ac399835900f60c3466682d5251e0d0a1ddc023010a1af4627814300320c745ce83612a2a0b240b5871b170a01ec3828ccd251e136416a830d0f760eea184c6bd02d60f7a10ec35f06c22d720a1c21d02860c241ac801902d6008c35e83d1063a0214239807b2b26455c3bd82c90f7217ac5ab44739a7e0f4437f801902fe0214011837708ba148453786190c220b246cf89831302422c23982010a922d5a239c47528910f4637f80191a8241dc34392b900f50c2610e814300461af4184434b84421d02184c359003205ac011831d010a0d2c9c6807b22ae1dec164830918650d2e3828019010a194c30b8a6f00f61c6c6094225844a348a0a1c143043b0d6400c8813101e410401191af00e2130c40180bf0b7605ac35e880b0f720c749cb83108287050c00c8023010a08741a58d4d02fe0ddc1638a11118a08042a48b5a843b0064011822102d61af4261831d20ea0d643e688b50efe1ee49d541438046050c35e822107a2008c00c8813101e200ca68868710161ee418e821d02d605241ac908705f10f46011834b0d7a021400c831d18720d840b582c90612210c3bd835d10ae46bc43285bb00e21eec82543098f723ff418882ab2485050e00c8023063a4bf40a142179dd206e610b8e08828700640bf808500460c743e781430d7a05ac83a83591cba1f3476a87b903ba0dec18840bf8d7a0c6436f407f8d0e1a3485c807a803306e4409878d06120d6401182c1003202fc1e88319064e0b1c16489d5163e11cc03f43d180460c640dc8813102e1f5405f837f06961f72184c023061206e4409880b1ffa02fc1b0924323721bec37e83d10d761cbc40788030f7212ec00c8085058218d426a88f711e6418a26ac37706ea0c9c2398e6304060c6403f430986b2006419381b91026205c3ea880f1006202c3dc8023097602fc1e886bd0632508c36f837f0d0e16ec1a395c506122c9447c8c0887a3006419381b91026203c4018023097602fc1e8834b0b4a088435e8319058e1b7c4ec85bb26f10f460dc8813102e1f541e8802288e71a7c23941b989aa17340118319010a0b1c31981b91b2a18ac358801906be1aa469f8b9700ff026c193822103b6217412a82fd280e16b400d8f29052e0a7412e85710d0a163419a8ecb1c96) (q (ReplayFast.packedGroup 6 0x104411d85ec80af165410783890c4500e600293451d5e00dc1498049234a11d2002cd871d2603ac08380390792001477080571baa36ec08a87a126d5015e6c380eb007200dc41e83c91d2600bc10c87a10ebe1fc2002c3c9020e3a4c017803700ae37546dd83911dba0f8c771857b107201643d087670009015e749802f023e38247b0875b0ec21e6c40280571dc615ec3868d3104c61a0c24740579d2620d415d8edd04c6081a01cc0eb020e361c74980571dc204246ea8dbb026200e477183db107204543d040399b7637547498ad7006e1624083802f0086108c21783d711ba237c0678abb15ca2bac76e87670ed6183c30b80f50b96177c82b8f6b0f5e4a4c5778aab15da388401c82d315e2144c9ce4109806e24ac10b4057806e03ac02b8dbb1baa361c749802f0212086202bc1071b0e3a4c438811f1dba382402b810f1dc653e43988263193d043e15d829102f903ae6c3877f1b0e00dc02180db04c603ac1e488131d2614d42f38ee3073a1c32075cd87006e010c0758ee10d0a21bc4de40eb9b0e14d42f3862d1dc5029e56b842f15d500de0878dd51dce0a0c0538ee10d622aec33b829d048e043c6ea8ee70506029c7708abb053a1ac433b858f006e041c6c3802b019e1d9c3ec8841044617841d68edc814f00dc05380eb1b0d029e2108037021e375477382830512029c1e4813d827a083470440a7821e375477380a7100d0a266ea802b1dce0a0c749828902131e843b581091c1204f60928e5c806f204c3b78d87021e375477380430a6a1eb414e83e51dba00dc09e84568f5b043c6ea8ee705062aea3b7c10f0efd18ce033882c821f043c319810f17fa382401f87ce821f043c9a280491d5e21743b780d6821f361c7738e93005e09f440887a10fb61d7c3d6883b021e0f243f8cf610fe11eb66c38ee71d2609f440887a3100a1e843af87db005e010c29a80db052e02c406b804b1dba210477087ad1dd22064771865f29f2410c7b08ea11a92382240cc6692066115c70483c91ec11eb66c3827d10221e8c402858105560ac47508e0901be3b8ca7c857e88a70a7c75040d9807e04a42298f9901b23abc3b7c0ad08e9114e29a812905223abc1528ee90cce114c23a476d8be219d23b1c66724351cc6749857b1b0e015c0178edd29f23d8464f8761091e201469886839f423ba215dc5890cd6187c90d85f705763ba232ac2910e610e762bd802f0f421e8c3af88051ec234c4704839d1dd118b6749857b1b0e00bc22b86671dd221c476e94f91a622084412879b0ebe081c7b08263091e487c70445e79d26162433585e704c621422f3c8351dba161c29a866b08ae0f2401793650f421d7c7b08e09073a3ba4152892b1d5d043e7738ee110de21047b08edd1c12043c72e8ee30cee04744fe457f8caa33fa08ac02b0ed61d7c08a80c6841b00ac08494271ec100163af80c7000a0202091ceaf041a382409183fd873a18b2066c6831d5d00de1e4857f13c20a0c1fe87db006e0334085882f1dc202a470485e71d5d1d7641c87a10f461dac4028f871a6238247748123073b199c2294037806e045c93c80ce819b00dc066839c8bcf0fa45298ee30bce3ba202cc8230eba34c40408f611dd2016470490311d411d5e1e48d8702260ff47738595041e00dc1cd83ef019e1d9c3ec839d0b063bac3418eaf0bee39d414786230b92245ca204683853e08ec75043fd806e0a0c4f08f6d019d0e466ea8113006e3a4c6dd8207193e1e840028c4c8547375401b80430a6a3a4c6dd82070f421dac7c38e0905464d6477042a3822e033a09ec0430a6a113c09e8e09041b08e43d6413d848e4c82075c12d1cb9029e1c88ee10056044c0218535050615fc06787670ec61db43ec875d0ede1d5ca5c88190d063b8c9568ee9101619a47b3844d07fa10447048057014e0a8c0758eaf055a3b5419a8ec7041a32043a3813d221d0456002811490fb0a9475785f707b215e46988821104a1e6c3af883929c23a4c704828f1f21010e0218ae890e3164c903486f87b60f5c771810f1db9217615187f19c121a3e08e8e5c88a30a3c10b443785623ba21ffc59b29f1010e228804324120ffc08e8f351c12541416743ff8086114404f804307fe112c21b8131042e02dc97844379baa361c015804308a20f241ff844b1dc2194c0838263086e033c3b287f088a3010c2288d870c66010c1ff844b229211446c391a91dba3b8456b83d51dc61a3c55d82471b751a3e02183ff089645242288d8723523b747708dd515ae0f547718037020e098c06787671ed61a3c7578299054a1994774468f84c61a3c1478837840e3a4a347c2470539193676e83d715ad114602183ff08963b848a48ad707b60f5c7718edd0bae0ea21ffc04307fe027c2284633824e3972228c3ff0086114422081231c1220dc0be44519dc21ac45758ee70cc61974771864d1dd10ffe0218451099a4554904844723c21474770868f0c6604740698e091e6a23841df817d05223d347738ee90cc20ffc57a46339dc21ac4773885d0c66097414a485d8c36552445f46b18cc22baa228cd8708a21ac46ea48518c3e17dc24746b180861ac441dc12b1cb920de15482b11d4244dc77446b1a2923b849238edd07ae2b74331865d0cc23b8c7748ee70c9b16242d394210be24e3c30d4451842e010c22880c10c9a) (ReplayFast.packedGroup 6 0x382408684111dc6194c0028019006e199c77083db08ea3abc4958dd529c21d7c3d782d304c62052208c0370cca10da1ffc169097a4642152cd8708223b8c207803707fe071c774865b089a3b841ed82a51d5e487c1f4892b04c63a4c9738dd4889b103c1ff8d8708223b8c22681131baa39749c98b94889b00dc0e38ee90cb6001400c802f854a3abc90f83e904c600bc74943ff9c1210dc704840f006e17c42d982ad07fe1922208c40f08221134228c40f047608fca03444d9dd20ac47044411806e08fc1c2836f1959103e75082ab1dd24ad401b8cad054e0ffe1b78ed487fb00dc1c4c26324350ace1c485f1082248320d9c2b303650fa6147921e873b154c1ce43e38b2a0a4c311439d8aba188a1c8cbd700322c2a146c11b29fd09ee5f48c0c84b30c6c53142378a6237da0d9cedf1b060f6476b417997c61d02017c57b005e20c2075c179036503661cb839904b101662fb8058819b005448e40b5881e17fa054ccd104f631aa02cc70518fd01566d08dcd08ce374a01bc037000a3b9c00c80b500aa08ec11c8ee31b0e197c02c80d91baa0a0c08982d30f521d940e38e090056044c7738283298901667738055006e08ec7718575016a197c11c8d87046e001400c8ee901520e341c282b11c12019c02c8dd5020e049414182d31dc21eac1ed88230afd02a602a803704763b8c773866f0cbe10dc7048221000a00645b5895f050627cc3478dd480ab02d401b8055015216cc06686f91f3903360668e928153015401b8ee901520a7415782b11daa38240339400815300dc05a8ee9056202a202ace931dce09f405a803701d616cc0668f9d22ca071c66e805500c638246c3810d07c605fc2c240cd9dce09f42c080050032194c0e38e0920fe0332075c00500323a4c773827d16d60a7401b8ee9055e0ac476a8e0900ce3972066cd87005e03aa033c11d00cd02d67578037054a3ba40be81c71c11019e03381dd27e101660ee9470806f3b9c7508059006e03346ea83911dc615d432f82a91c120a341f480b487233b9c6ea8283000a00641548e09051a091c1228d87070a0aac0898ee90b4e0dbc7ce86530bc219a41698ee10b361eac76e87d907ae2782146c29d08a1033675080cd055238242298ea1073a093a066cee7019a194c32c86611dd23b842d38390821f098c13040cd855238240668e9307fa361c1248772819b50bc122810e80b3001400c8ee700b2113205acd87022600ac1ff40599d4202d402c8043051a21541bd4059816a0334750824d0552382408d8058816b0334750824f00860a3405a43ff8b6a0f241ff4453851a11468df8388819b001400c8ee7019a11366ea828327ca2daa066cea11dce033432986590cc23ba477085a7055238243ee8042819b3a841548e09019a010c347942e819b3b9c75082a91c12001400c8e9304fa2dac14b83fd1b0e09240668ec887fb160413e8005003200bc15588311dd2046477083e58cd20f9203eced500fa39721f4c2430ee50eb61d694e087cb169c3ee43e3805e32ac40843ad8792115a1cec2a705523b54704836d13290e463ee837a87130aac77442bd80c23d7215dc0191461016602c8e5c856b3d6c68442b3856a0aca15cc69b0fa50ace76c83db1b010a8e15982a2856b0f541eb8d8485670ad46fe82b31bfd0ad615e82b91d350a8e7038e9f056a3a9a144c5a30af6170c9729360844717f49064219a7b632743284217832e063425641098f0a0422106c6a915a5079e8c281e6819f16bc32840cb8c560952001c0cb0006033a0dcc49d0a061cf209ec03318d5048e3a583e3229104561e483ac821f04741c640fb820e03ea084c9c5058e2b3a075c10d106103661468fa0819b0a9c76a833505fe3b1a05ac2ab1dd246fc1bd40a98ff23822021c29f1d5d00de2298eae800b001401b8ee10d0a010c04f89be808700dc77080b51dc602a42cd8edd07aa2b5a01bc005015200dc2ca80430ec603347744043800a02a401b80430a6a0a3c09140cd84721e32063c2931c7102d60548247000902a600280371d2602a477081091baa36ec01a80b51dba4d1c7d68ee30792198c41c92e70f421e8c774876b100a3e1c82181b8816b3a4c01a8685019e1d9c7b5883681533a4c0028037008614d406c8dd51b7600d405483c907d23b8c2bd875c81533a4c0218005006e03646ea80351b763eb476e883705461e84333876b1dd23e1c70482a51d5e02d472e4059832a081202bd0770e9500e60178c5b0e1900166c38037000a00e402c8ee10152031c1f783950e96131c1f983bf019a015c55d85f70f1503362288036818f361c01c8dd500b200dc31a8131018e033490f878a819b01647708037018e3e0c774865d1b0e001405485e11581031e6c380050072375402c8ee1015200dc2ca820f04c60a3c3ab8eaf1dba0e543a582a51dd219942d3935b0d3a3ca2054c59b0c9901666c380391baa001401b8059079202a42248e750f1604f2054cd87000a00e46ea811300b202a477183c9006e165406389b90ec61e2c77485f710fa188c76e938d0e95031e01b80430a6a098c147820d1d5e0ff470440a9806e19ac73a80cc80b3361c01c8dd5022600ac01b80050b2a166c76e80eb1dc653e42bc80590ece02a43b1887d1dd102a6131828f018e02a475740eb806e010c29a866b1cea113475782a51dd2)))) (q (q (ReplayFast.packedGroup 6 0x2ee2324c5610ace192413846f18e5e039a358c023099200643d680230992145400c86b1126a24b4442842326a255a440580e11e791ac639783068d2b132428a80191752563c5d94307860e008c44e858189921e8a183c02301ce160426480190de21ac44fa89ef0d761c4434a83670c6e0c1c39b46f18992145400c86f10d762ea48ed8bb28de32f0cac78bae8b03039c38884c9004600643d588870d2a207c37889f281cf13242c080e71d4916062648019177a039c64c84c90b011ebe35e8b1a814b145405284c900322eca3d6c89d13d9039e07380848ddb088445c408589920212073c02302ea1bb426480190e1a2ef2052c0e701491eae19584d70abe1eda3d4c16106561ab48b0922c8f4700644f64751829213749d946b182ea07a47a1464b88522eca2e3c21521bd16fe638829c8b6f505470c4501842a156c107856d0d6e0bca264d385004511ce6b881131b5d0e4602480d6869f145409c42bb8d860d9cab840878bc6027cabb83f527ed008e011875f0d623fac4079041010e0aeca8e83911a7e0dcc0db870519c214cc7c48ccd069e1404366864520550aee01180870d623fac40790410ebe0aeca8d938d07231ea403d42bb8046021c3588feb101e41044058ffd0ebe006415d938d00f61d4482983908577008c04386b11fd6202c7fe875f0032171c1c890531771021e3af85350576552c23984c9040a021a264c2bb08e62314011447385761d7c29a8d070046192c15d439182d63fac4079041097a00645e7840902a216fc3438183062a01c411082fd002e0bea1bdc22105f10b1600c8932837f166c0df420986520bea011d5b700461d7c358820909923fac40790410f51082600c8bbf097a0b147238feb10161ee4361816b0636082400c894d12490b1688884748047008ca9d82bb80321d7c3588bbf0032391c5de4023858a1c140db85b70ebe14cc00c8023127e0aec4a1839106f605ac49285bf17b611cc03d4023858a1c140db85b70ebe14cc3d1954b251e333403d8f1f101e410401187a98032455c5dd47a38ebe00649c6807b00463fac405880f1ffa41048ab905317bd0b16adb82c48b6f16dca8e85c70d4e0ca43af85250032008c25e8feb101620344078f3f20821e8c5ed8bcb02d61b0c0a8884703061d241cd807122462eb23d1c0192a3e2efa2dbd513058b0b1425e875f003216dc5ed911117b116de3af801916d61e8c1a685b68f47006429a80051cba081404f812d19723b82162c0190ebe0b145b546e9a46a438437446b18ebe008a2dbc6b117c1074e0e985b704f2119c6da46d79bca372c36b8dea8f3754b4764478d844234ea3c2c22705f5195632a91f68eff472c17e47739fd612f435e92d50d0e1c3a152c647054a552a387c80f10060c6c87885bb24e5096618c82588667036497d427b8666329a0c7c31b031d05e60bc827a8247048c2cd40fd8e1e03f2159c1ed0565020e1c9808286bb0b241ae476f865e25923b3c377191d1d9628d93128ec30c940a4815105f61ab403d475f86da4b1a32ac6870d5a19523aec325188d1d6e25884bd14591d5e23c8bca8ea3455c5eb474988b2054442387fd079a060a3a0cab502a2292239fc8e7003224f239ecab700322cca398c01915e11c3634e807a8dab2cac00c8aae8da72f8400c8b148d630064a8f8a688d53006455842bb8576299234ec4b122211a3e19486ab25411a1600c8aaa8d070064577465989622eaa1a2c21504260d1232ac40900f50b161628a648c9b0b1c4e44635a8d2203c40184bb28f905565668155155d18b621187c101c2138c8d542a1836e1c2c1b982a08c570064131895f13d90a86a6e837304c6538c15045ed83921b4a2e1c51b0b85179e6d28e768b87206c40687871fba1cfa2d9d51303f911465d889f708a229a22d1d51315d916163a48d648b0300645dd457f97fa36ba2bdc01915d915d600c8ad681cb03941da84bf0a5605bc35e95d51e7111d6588801917b911b657c80191789115e5ec80191619114e5988019156911465ee8bc5089a2cc20d6c1ad16f111361da84270a4e130c0b480e523fa1d4479c86d52ba910de28b807a814713147b78061814601840328f5088671314acd4411896e05440c1440f92660ff600c88de87d324c400c88dc875b273c00c89b6874310cc5d4437b86362992169ca3b0a92299a159c4d124490a9e2aa92c4854b46fc96d418f8d7a44a20bec01915d501f628b846c8087044408b8d58806f0d7c7994005806e010c7708ee30cc600bc1d08004806f05f406f80370b12010c0be802f000a00646948d271d420aac77485a707fa2dac14f8eaf051e3d341258415082632b41538ed51cde39740c78c86808705f401b804320623ba401782af00f9010e0be80371d420a9412783e900850a967508037056605f6017800500320a94771817d1dc2198c5dc417d9c1210dc3da82a51dc6361c704803702fa44dc49588151baa0a3c74988390f421d7c8b283ad29c2002c21e8f8129f10a9670484371b0e3824086802f000a006401b837b1d4208ec11f82a502fa24ac09889ec854b00dc2c48d2702fa4ebc89b840d055a3b5419a823726b61c84179402f9b0e00dc2078ee9005e041c0898dd50caa036a017c40f1dd20b4c15286531b0e001400c803708a200bc771440f85a6071c20742d3854a103c6c38e09086e) (ReplayFast.packedGroup 6 0x40d40b392671ece202ca34825e871700c40b0944b0d0e0884176825304360c8c265845d0706097c25d9469101e200c35e86d90b7605ec9c993b3031a3e7a12fc1a902de40f450e8bf701c612e48c84253864600c40b081a90a2a07d483689df0716059c1ab8c4524ce3d9c405946928ae12e45fb40a5810e00c423b83f70e160dbc29883230f3205844f884cb08ba0e0c05286b504a6025c045818d01421d142d588af05ce428c19f92c31f09094e052870b0a62117440484ab02ee1d0c17e82e70676428c2fe8c7e814b1c2c0b08f2d05f602941ca859b09b602843a2825f04a511de018808707ee1c2c1b7879904360c8c0b084cb08ba0e34176944b04421e949f486b5031a16aa1fbc031010e1e640d4851529d21f44a498c3d176a2872043c32107ee021c34881a90fa2231c83788c91ece202ca34916d28ae2a8c21084b90caa29da043c5350046021c0ff83f708ee135a1fbc1a907ed135e28a87d1136a2ed454f445b8b6e3972043c321010d10f698693ce8813523497540878352021c1c2835706de41343e894931545097e381930d004e3e1419f834105b6097c94343f786ca41321c3c295053a097430d434585ca166c23d40879f964b1c1ab81a90a2a41343e8906f153e3d9c405853722da29dc2108086844f1a849c5414fa2262e1a040c4bd02d25772018c08100621be40118b48806301ec2588515006214ec4058f67166e01dc0a78515004600c4113807b096214ec4078803020e14d41a2831506464a240ff86871a82576a1a2c077029e145411386bb00f612c429d880f1006202c7fe83451a82185c1c2868706ae1b6467b8736868b00c401182c31631089e03d84b10a2a00c429d880b1ece089c01186f9068a01cc5b3434580f612c428a80310a76202c7b38b37044e008c5a241cf90163d9c0e742ed8646088426d8c7c844f01dc0118535044e053a0e7c0e3039d089e1fb834482bf5324aaf8724829f020437c8031004614540af8b428123053c22d407780f612c40188077004614541c38b4680b7008c28a838700b501de04883230d22020403b8091064600c403d84b10046089c8888b67214a0524161878d1649089e19184d72b82320c03d84b10a2a00c429d880d1fba1e1c0118227069a1d9427687190bbe1a1c8794227a2222c9203bc08100f612c428a8031004601dc7e5853b101e200c385836f044e2d7c34686bd0db216ec3d282c3163d089e03d8031004601dc7e580910646089c1768b45214a052496642ed8b8612c428a853b101e200c0118b21214a1a348c986bd02920e6c17642278062170c03d84b10a2a008c7e5853b101e200c385836f0812089c3d78b44844f2cec8528149044d102659087af162d01de0408076870f477429d415f82722d22048c08100f600c429a8023020e07fc048815f1936145403d84b1004614ec4068f3f09b2427c3868b66812301ec29a80230062041c0ff8fcb064a02442c0838681233f2c28a80230062016c03bc07b0962008c03b911116c501de165803080b72d8409c8b68806301ec97185230062016c04086f9001201ec0118515087a1024191809103ea051c280838306ae15844888b690d1a1af404d80770292334c49784210b76317c09a914504a5158601191ad168d102621e807b0962008c0af868d0812136221ec02316ce1c345b2403180f64b8c018422789ba1e92018c031044e008c37c89da844f00c403d84b10046145439782270ac62752113c07b09621454a92408d844e025c65980a48063016c018807b25c653a41908023011a1dcc51f408d80461be45b3403180624aa403d403180b601ec01185150062051c5a186c3011a026ca76408d83ea0244191872f0962026c9dc8357087a18bc7ff8421085210bc09a8c5f01de009c0468b34887b006c2b080010c9210f4425403180f612c428a853b10163ff4011803120a629120afc02302bd16061ab85808cab3f5c2ee87ea8b0353bc01185810caa292a2c0c0230b02195452445818962145429d880b1ffa48ba2b1d3171431016e03d805b25c6148e01189d080b701ec971805a81034b8c03d405b8fca3f2c03d8023147e2d24018cfeb101a3cfc423880f20820544258816b030600c420485831016116429286c30e921ff402d935d010113668888a4a868b00240ff94b685db1b642dd92d682bf1d045248b6501cf0c6c441402380460bb40af847901ce0d143208ce8868b1324176802308f2039c29a92a511ea552c05b8175028e0d14000834f8996202463c923e85db0bb40af8085060f0d1433d42ed804605d407384c90a6a4a9447a82ed02be19048158497068a051c38581b70a461b3c63c80f685db132429a802301ce4a9447a954b105a017c31982ed03b6257a176c4c90046039c95287a282bf00642648bb90596008c04292a50b0102960af8784810b021401180a508f21bc2052c659014a008c264801905da082c5dc42ed869e0bb2052c0a505db19640db872f004605d42648019060e08542b182130ad2221449b81e9113a43fc84b89350ca20bb431b832b09b2251cafd894a8cb3196437884790045196626486b10046006432c869502ea465c3d586f10a2a14ec4068f3f00f60c9c4af86170dd91a5626486b100461a54378895f036e1c1467080191266051c07b822b064e025ca0347ab8d62145426480190272)) (q (ReplayFast.packedGroup 6 0x1ac40b781cd0f221af403d84590a5612d43ef83b30a32200c3c78f3f0e220c8413183770272194c30b84fd070a1e9c6a084f30d0e11a436c83cb0b7616842bc85c50cde20840c287c3042e0d44017413980b650040f593350d62303435e81a902de07343cb886b0207456c60940f98196016c99a8ae88197016c06584790061032e065940103d62aaa065d40103d6016c99a86f901f200c429087a701964b1c1ab81cf1036209c60a40f98df250040f5805b266a16f407c8705031a49ec29095e100f503e608181388197325428a80cb01f2285213dc05b064221ec43c89b702be1a94018424d831e086e2dd8600832f272c0188a12831b2c3c5818929161504e60b78b13160a1b0c168813882cf15f40394103886a4774a6a40f98976158a065c0cb01f224a450540f994260c0c4e140cb943a0c0c4e340c389da2f92048d3df0499023e2c2810d02263672031c71927c5018626b8b6480b7018402d82210642018c267832280c70c2c030c3211f56016c7e58147270a0e0c110827b0f5201ec28c845900ee05fc368806306420ddc5f98649131628444c78989131a30e435884b3035205bc88a86c302061e3c3c883b90f0e3cfc3dd80c30bde0b54186831301220c7c11787bf13d2076c3a3808b01f1016e0c6805b04420c840308691044a023c06584c50a3a059c0058f6f05f906360cb805b86164b1c190838d03d60e0c03186f900b6063403b8c10831b1584110821b08ba132c0b0944b05e21a8419a829518160bf40c69291281240d448485cb02f5016e1ef805b186a2d6c61c8c310d7a32921efca1b142227644948a1e8707018c577430b86421d7c185405b8a2a0e0c02d84bb187604e462043878d8630121c1ca1f0e72285a168c4df2399059e8a4851d04424204168866b0f05018e031832102ce0e3426781f904420c8e1918c83099e0c8c9d985e307060932191c5cf295109369d985d9070d059e19080630d2214b4126822100c24b1c112808f0196117428e9149087e0e0c5478294819716ac9bf408f8bc20f7a030c2210642059c04784c50a3a0c8c3c1842b0b5216b4030824a811f088419085b72726023c06591cb28364f922dbc22109ba16ae00b877e82cf088426685ab0646147429682d102ce2a422d5c221064216ac11084dd0bb64cf478b83868b574e4c04c93b30aa63274642937e89b3355c699846719610f7e84084cd088a147496f86770cfa45042f8874b18950e0eabe8c5685bb3d247c28027067e0b741ef424d86423eac031419786423eaa031c24d0642088403185df0ebe52dc9c993b303fe065cae040638ebe0e0c1268fcb00c61364358922f10d21e549348b4089b3284c1658c328707093403183210062008c11087990d5a07fc68b91f705f60e0c19a85b7052a302c9ef82fd2766178c8e5424d8ebe0c84126830b83fe0e32176c9550f21093637c8063258e093426c80630df24b1ca00824d06ae088428d832105da0894185816128960bc43438335052e180c9eb8c1286171c6418542ed8442086c19085c308ba132c0b0944b05da1ad49f4808b031a40d42d5817a8b87088403183210b860c2c2a98750849b0d5c018808702c20bb41268b672c322cea2e1d37f02920c2c26cc501186d0c2e03d87f527c6170c96c87f2849b46b45a4408d8e8248ba031c321011a1be411084d90bbe483c9c9824d0d5a1a6c031807b22ca52dc190920f0d0e177c12685610cde19d430184210bd2239c5c4830b0e2917a628b92ad101a3f748ca8af089b31be426c85e916122c1437a8a2f06421d222f4c4d90df20c8432c843d962628dc25d843c89b31be426c89c316122c1437a86bb270a17a455744d9a70a16f426c8c990ca9136655b8b1323ba136232ccc990b0328cc1b38581259516f64db89cb1252271a21ed46904bf1af440792c10e1d02363af808d0cb2097c5578ab10e1a26da12fc08d0cb2097c35f865906d61bd44e189c50d9e144c36189a30b7a26f4110827a84bf023432c836b0dea19ec8dc886920461e540399469138502367e5808d15620b2c4db408da80207fc33d808d10520b2c581408d8e1610f41b78321138612eca3486bd101e200c3d28221011a16ec36c825f11111d261b38745a3721d064aa8864814b02941b38b66814b0da4052471982924dfa38ac75f03fd1c3628981388cab195455946f182d21e4482084108ddb2a640438a4a8d9f26dc4e489c3139627141b5949f1fc91ac61b3869586ca2d7232cc9cb16122adc32c8b0e8cf7271c5888b05161619662898bb4814b30dc0528c408cab2c4c4e386bf162110f61b7870b087919265ad80311569186e35d868d2916460a2e1cb5d00ee2ada2dbd3e705e5160625e84c316090c8e115800d098a14741914561803e004406b93ea80071dac0014545896a151229bd08b23d104fe35d86f50d1a1c5409f4523996e28ca26dcb11162a136c55a4501a2262d6226dd4531469136625d853b28d2138426f84d5162910f60108015001a007421e44d7a9462a821fbcb13156628cc65b8b0487170c0c5514323a24e2a4212fc0d70b7e164c1c342539d1a25e20b3d5330ef9021e0d48031010e0c8c3cc8691292606a481e8c1c814b02940438323006205844f884cb08ba086c3cc869104a60bb4a25822127fe1a841c58357066a0a5460582fd2522008448485cb049a) (q (ReplayFast.packedGroup 6 0x41c28e85470392426c3e540c98192032a0c2d5e904ce0a04760415f976e006457441418852192c081c01915c903e64a0801911d1036e109891e81973bfc32e86611e19032632d86631e0502ae015800901b5029671882651c8901de13c82811c5d0186173834480b712f425c8a26805701dc052818500c2016c01580090ebe2d6c030805b005600240c280a5160e06a461a83210436065c54b40a580ee02ac030818506421a443af80c90196140435880a481972d7461b869502de47fc35e831b09861e4492887bb02920c3416a93fe814b1bd48dc886510061eec05240c98ebe0c8434880ab00c2061410d827a81571d7c05540a584420292055c0ab00ef0c84015807700b502ae0c28061160a2abc02d83210d222c241b4922f10ca200c3dd8221014a53a451740a5849a43c2030c75f00b600ac030832100ef0e3411085df02810186190805b00561a440528185001250040fa80770a2a018425d821704be4cba052c3210d22086c05580c91932016c0158009010e061452384bd014a4b2a064c0ab06ce0322055c185064202ac04381c116cd03260c291ad0b0102ae55b8b1302be28da03bc75f0642016c01586910012136a015c05b064201dc065838d03de539c081818501f21be4a5a807b10c2304c2948a7d1682040c0a8845900b601dc19080cb070a0d5c3688711020e098c1bb81a923fe2124273808d0f1e0d440488f3f0f8a1f240158847107e1dac2c186930cf21f8405580c881971d7c37c8103030a03e410d80cb185e2a5461b838716b1032e065938d00ed032e10d875f0206061407c832101962d5c0e68a92819703e437c81850642016c081875f043601ec06583d106961a1c181929d1485032e54c8b5d0636429c34380ca8207061457480f980ee1d7c07c8031296a086c0f586f90462040c25e8feb10163ff416b41038206291a118c51516ce102455141eb81f200c403b86b30a420c848b1814903d61d7c10d892901ce28fa0f5c75f0df2086c07c8321219e14d40e0c231149503e60f581c100ee1d7c10d82ed296a03e2176c21b0ebe0704555807b0a221d6c98b41eb80b60c84abf81ea85a324a455841eb83821cbc36e41c18df22bc203bc05b064255fc03b40918352484c8ff407783d60bb402d940103f607d403b8fcb05a2016ca0081fb03d62d0417681a900ee500402d81f503f607ac17b897d06424454110878f0ec21e1c0e080c101224f9217bcfcb04f507ae176805b280207d417b8a831fd6202c7fe81eb0616414c5b0430b83d60bb4a00805b03ea0bdc8cd8a8283d70bb403b940100b607d417b8fcb03d50bde17b8e4705da01dc7e5808716910bde176805b280207d40438a3e85db0bb402d940103f62ba2176c05b280201dc7e581f5039d0b465ad8c3118720e1c54b427b9486444c54c41eb96d20d9455290d916d1073e5788aab196e28a2046c6f123fd01de10d808d03d61be402d832100ee01ecac081cf0e9a0e1425e835700c24b2c86c8b6680ef02340f586f908ca01dc0c2874c843753a402d408d830a0c8437c838506ae07ac02d94e90642023435e821704361dcc5ad421b8352436461889211871085e54b8aa526ea2922046c05b29d20c8410b821b011a08c63b98b5c84370bb48ff42178dda46b45498303148507ae37c81eb030a016ca7483f683d7016c1908ba503d61be402d832116122c1ca7483850dea28bc1ab874483d71be402d832129d20e141ab84db235a10f20e7ca95154211dc52341cd8352065e1b282ed20dd0616614805a82bf0d9425d89550f22203ca2c913e81f3148c55940c38d922fe202dc05b0186432c061805b296a3f2c07c832102be1d7c2b0830b030a2ba40cb86271682225c60941978c2e19cc33785dd089e03f46578e8d0d31061603d80311e3e202c9e58aaa82bf030c7e5805b06421a9c2e3830b00b6030ca00832103d6094c0af40f980b6030c865940101f205fc0ff89bf0046280a07cd40101f207240f981eb039903e6061805b1f96061499a8f2101f226920c2c0c3030a274c13d81cc830b030c02d94b514021c147e594010642073c30b87a705ee13d40ff8197030a00c44478897195e189c11841cf9402065c0c280310606283a0c2d2bd1385032e110831b02d61af49f98d1702920b54983877b0eb21ee4427830f043643c2061c6f90186032ca0081cf03e62d1402d940103e6147c3d38321042e0b4481b868703090b464ed89d506ce1d04829421780b650040f9851f0f4e26941658a44839f032c18541cd934a26b426489a2830b0c6c8de8113021a372c7028c0b27e104e618d816f24ce49bc3c8843300f5040e54d838b1465030e081816f0196016c37c87050272147c45890370d0e06140618c1d0d86073442d907700f5073658591cd09da2482061caa30d86030a0c2c9b1143a28541c389c68207032c37c86bd00b61c1408181390a3e22c481b868701863c949e58842818705bc0618a85112e18bc53f40c3946e030c5184139839207fca0040c381864732081c05b0e0a500493b851f116240dc34380f91e4a210c7b391d720de06a44e540f9936a268c18189ae8197032c07c940103d6016c99a8b4081f3032c02d9335181e500407c81a90df207ac065805b266a1ac40b781cd0f2e21ac09c85210f4e303435e81028273500407c81a90df207ac065805b266a) (ReplayFast.packedGroup 6 0x139437e86fb1086052c3ef86db0dbe15dc04140018002036a16ec00105b903de00080f68857000429b434f80020d3a0f3c00103cd107e0008706881f0004277416d800205b20b8c00102e11026000876e87fb000481643f7800232ba1efc0010e390f460008c96879700045c443b980021f5a1dbc00125dd0e66000929a81df00040774397800251021cac00123090e3e000875487170004a91438780021cb21c1c0010f390db600094de86a30004949434b8002416a1a3c00124a90d160009132864700047c241e38002078a18fc00124d50c4e00088528617000488043058002446a17bc001202d0bb60008fc085cb000485842d780023f0a162c00121150ae600087b68537000442c429980023d2214bc0011e9509ee0008570804f0004013427795be56345704271925635e2129c2671ae509360158dbb00e908c63428b268437185c03a421781ae07aa0e7c213041e4fac85b8074835f0a5c0d5807481cf00ac03a80d98426083c24740d58aa64c62012c00104261dc2010d3770c52162401580750c3e17dc01080250fca4cfa012c0010d4e0c9401082fb26ee18a42c4802b0c3e17dc33f82d90b8e1e7403a88d5216d008600086a726ee18a42c4802b0c3e17dc33f8233064a1ba401085c70f3a00c47de824705ca48ac0e7402180560db4a66401b80021c94724851f099e543a009c4bd02d20d6c18b949d03110006000801b0a42004c0108013081e006c06a88e70df223c4494827a8027000400d8479003600041ca801302921acc23e40138002006cb00840f004a09ec25d86f90026039c89880d9101e265c4ae88c9100650ca073c025004609ec07388a281b300949ba827a804b000400d840f0df2035413d83951322009448184790d6657c445b847d095e0524543402580023e2400d4021a65a232a009c01b0026002420740138042159c00982610002006c29087a68027004c010801b01ae009430b81f4804b004c01080d70f1601d200dc3fd1266006c01585670ab2188c99d896900020e54ae68216803709ec25d8013004a008400d80d911de008c838890e81b3237c011808712010356af7800187fa086c0d7894f005601d411880010026159c2ac80d5088207ec06c8271234a46fc311827681ab086c0d7894f005608c400083990ace0e5c2ac824d087e0cdc31180d4849b06bc10d894f0056159c2ac861d26e653dc12641af853215ac0d7855904361adc2b38021126600ac03a82610c463bac76282751e2508c6118825312650a660d7869f12d9094e00c821b11de09ec129863500f509ee0d7896c84a71cfc118c29911ce00ac2b38559043608c430e802b00ea159c01082610309093601580750ace00846f48ee704e60984760423184620a642b585590ade09343e993c4849b01ec34e88f084630a64477821b835e086c12980190462261c01889488463094c00c821b046209ec14d873f11fa254c41381a910163d9c35190192142251412680e10e9d0a6e129821b053300c44b44253843608c413d81af11e223b4465892911cd086e13d821b12ea08c4129421b8a3e08c41fe821a84630a6401580210ace1c14118429985324ce439f429984f6004c01280210036008c4788551035e008c47688d700023c7c3f7889f113a0b1c126427b91be1be4162423184c208761b686c08437000421f838f123106be207802b004206bc2b385590c3e4cec10e41af846200044b585d30e9e110c2af862701c2086c90e9089271e24cc00c889f119623c447783630dea06ba10dc21b046224cc01580090dc200ac2b385592676188c0fa421b846252b400c88db003208c44b588f100320ddc118896b0abe1cfc25c93c3043509bea8d807484bf0f546c5424d90ee0064443423191be006449982310ace00ac01082610ab2187c01580d58026008406a81f4846300ac009802101aa00041cc8567072e098470e89191d1a107c33381f4843b09840fa421ba62e232a10bc567004209840f541f599aa0a6403a41ef8522452a0f5c29b04de01d20e6c4bb13ba51a20d7ccb528b9065e8fb95110d1e0ae20a7c6f5062e228415491ba80eb01d40cb41398d4e1ba203ac075157600645b58139029e45241928b7b0d5a570a0a7c075274a04e603a8abb00322dac09c814f0eba2c620a7cabb003201d45b58fcb1576053c182407580ea065e5bf8abb035e065c0118b18835f00645b5938d0061065e00c8b6b010e2e1203acabb00322dac5c1807508ca04e4835801900ea119409c83050d1a12d45b586bd032e314c36d419780ea0c144228f3f213e293a09cd4db16d501e6a3581a509d501d603d819700ea3f440f881f316d600644dc407580f63f4403d819700ea273455381fb00322daa03ac07b032e01d45b5958103f2269c0cb95811372147409c407580f6065c00c89b903ee288c00c807b02d2234446684c50a3a07ac55c81cd28263e8c03c80752b361e4479181b1035e4c420f5c0190a3a42041648ac0839b1dec3dc8f6706b64ba40e0c2a9031d065e0e0819716310706af383b6835b0d1c7f94197832e0b1c10e4197838206a40cb84c50a3a0c148898a5d2b361e449ec8b8b035a2e8c21f8546835b1474262959b0f22065c182911303524f645c587111f3650dc0d641c1832e131428e8a2327062b1a0cbc2c7032d04e61b28138832f2dac1b793c5098a))))) (q (q (q (ReplayFast.packedGroup 6 0x84c12e81bf0a9e0a7421f946f03ee08d40b886750dce18fc17b423589e204841af801904aa0c5438b823d098208d211ec27715b108d61bb812104aa093c1ba831501e60d7c0708019155651743c8904121ae08d40a4935500a6141c38180ee837f011c01a84f102b251bc258835f01c210fc29686530922133c26881bf0a8219d42098df700073a5477a8dd700063bc20dfc01906ee04dc2888071035a3ccc576415980a2011c01a859b037e056414e84c5288906fe2cd80b70b7a4cca0acc0510b36011ca3784b106ee10fc10981bf053a135ca22851d172205641ba892305c625ea0acd3550d420f2a028c03501e6011c05b84b106ee084c40e810f00a2048421c4051a8de3f7ca18858d0b920564028829d195a56620acc37505b9011e21f8035096202dc741811d1f6e2b0c4ca946f02b2034c0238563066e322c11e4159806a12c405b8e83023a3edc56180f3132a51bc012823d09a2056211ec01906ee14440d6854915d906b600c8377035a1cf201ac2c1096251bc1af80351c2e51bc258835f047a0ecc1bb843f0a52176c35d83fb0c4e490c43288690f2a08c400c833d058e0df4ab189be8bb751bc258835f006a15ea19ec1690986574c8874035887e467c27a823d0da20f14258837728de194c2ef833d06ea5034147892b0069176621f83fa8bab08ac14e423d887e106427a823d0a8d14463998a20835b06b4559423d89a210fc20c84f5096251bc5d0837703fa0d7c624823c86bf0ddc1af83610e790df600c8a28847b3b54706837d05523b44751823d047e04c4495867689634e64252c2c7092700644df447d8e363a9213bc27715c510764b99332881b17dc2c484da87f7107420d849525910da619183428087010c6518d90861b2b440118bd085a336bc1418e768087328c02140db8b4e036a152c373054906b639781ad0d760c7400c8ab506ee0d84ac6952700f63f4436a41ad863a05fc00c8ab506ee1cf410082d100f6131428e81ac85a30d84ac64289881a0fea131c56f0261087629885f9246500d674a80351ded081e16294ba806b3a8c1448dd68007045c01a8587040e20c43d080190005067624984a50339070e6d5810b1be506368b884390bc9032e13f8c728193032432f80ca82fb091c33b40878032008c5e94085873a3d62041d48f09b501d603a8083010a2c3c043807b02fa4e1495e8ab082fb021403a808700f62c3c041818d161a3fe40be8ab0831b01d40418085146205ac043807b0a222c3c0108b0b06360b441b3818d10164cba0c6c6c30f723ff418691b905aa1bcc96e4087810a2c3c03a80830a6a021c558818d0f3232dc5184087810e05f6042807501062c3458793851c8e28c2043c0750d661484299845d0056087402c91f0810b01d4041802b00620214043834d02fa24144838b6316c252d423c8b5f124a29120bec0750056021c1a68083006205f423c8c3f0f32098a0bec075010600ac043834d006205f465b8929153a52d454d417d80ea020c0158087069a14540188525153e30fc9758521296a1acc8f8880b101e30f440190410636566c66084c7029206f45fa93d30f820c84634408780ea020c018817d010e070c9688a9e83870da465b91131252070c54e90e51535021e0be8075010600c429a8479010e11f461f8263925230ea0bec075010602145a1407582fa2b3c2588075165a098c1c581a9196e0da4807875714c9098e0be8acf00ea2cb42588263211a21a2131c4b102fa2f6437a817d00ea2cb47f784b080eb05f456780850715000600080748273098c09c42dd85ba01d2112c22500e915862b080748b7f16fc03a41db83b601d2015c02b00e90dee1bd8074837f06fc03a439d84c60e72152c2630549016613180588ba7098c3b145cf84c640ba2e6c2630c1103f607e807482f705ec03a45c5a72a01d22e1c60700e905c60b880748b7b098c3d945b78baa01d22d6ccdb00e916ae3ba80748b53098c7c745a184c646922c2c2631951160e1318f8c8b03098c38f440184c6100219bc263066d15f613186e28af3098c42a44dd89ba01d21e5c3cb00e915c61318b948adf098c90f456b84c63e2a2b3c26329c5158e131928e8abf22c403a4559a85a01d22a8c26323890d161a280748a6f098c8df452384c63da2280c26323f513f613192f089e3451c03a44ef84c63e8214dc26305350a4e1498074845708ac03a4291852201d2147c28f00e9097612e80748443088403a44eb8c1e01d2272c2630c41136e131862281bb098c06e429d853a01d226bc61500e908b61168074852b0a5403a40d181a201d2069c0d300e9096e12d807489ab1734548807489932bfc00c8bca8717020c1c544b197b60064587438b82fa2ee2041caeb005601d460684b1058630a44488a171126286499a838b15fa26bc50a808313a912c66068c190962444c5a144b183e600ac03a834d1cb911f63cc807b08fa00c42588511262e2c3a23dc02b00ea11ec219447d960613c461941b5836a009a132cd0104ce099466844778502378a234c02b00ea2e3c578444f84fe099c6ae443d84ce0a0475e443380f60986130827f0502376c6f384671b450876382821c84c301541418e1f1db6119c772407780ee396413e8e26829700ac9e2863904c1036e2fe827a810706a40b484c30d7614a418d836909aa475c945928d24a2) (ReplayFast.packedGroup 6 0x4f4205ec5e11cea099c6804033817a0b9c2828503068605e401980bd0b32126c24e8491268a04f40c98c6f00760a3c12383eb0472074e2e985b882f300cc24d849107e20fb40bc9345027a062c6378193850208820c5c66b1ce905e628185051c8602f2066c49b09220fb412383ea817b117426c807a8157353c1408d2680af31941548c5880ab09a41338c6a80632394566402f82f202a2010c435137d0026004802a802b37041338dce801300bc3af85f704265004015800903f600c400a828b004213942a8857d05da0f7a010c009006250040fd802b002a0a2c26785f70426008419b82ed065e5702010c02b09b60c9472440158012005428f802b0a5a008463980588063033400b8e74802b00242fb80210056136c2ca85910b264db403d801503a6015200ac0090bee00ac26d85910b264db4a0081f9267a16f2004c057015617dc015859509b6500400481ff08f24b1c196821306621be40108015051611a40188c9515d20fdc5554031805600c42464015866a103405e801503fe31d46398dcb1b8e37dc39082f50316064c81a82ff1b7905e613c8c60801317dc0bc802b1b62002426d41798042165412640ab9cea015e010824c805f1e2c010c02b004225cc0939400804300ac4b98321052a4d1402485a1174a008405583e30be200bc1c685710cea08ec1338e9d1c020afc761402180560c8414a859509ca15f41c4802b0b060c2c0108973174a012406e80af016616849a294e90b020e3483b85710b9e106c02b913d1096125c39a4057861641dc03d805702f200c4137836905ce238a0bcc0750e76238c09cc2e7052d00860158973174a012406e80b30b424d14a7485830706008431486a7027252dc017805700f6173c1c585e30ae2106c39d81791e0e07cc2338efa852b24ac247802a84a709e412941f384ce386a091cf2710be0e52037c49f0936118c03740cd805636ec0158c2912e5005e00b940081770d3450440178642005a042c5f70b2a136a00bc6d1002e0e140f981fb0056033409180510bfe17dc2de80bb0d220ce40b284db010a09862c4867482cb147c78a91e0824707ec01589730f1503363688017070a07ec015897303f2150c222843f0f1625cc29685ff0b7a03346fb845d267a032c4b98c6b056a569a00bc1fb005625cc0f981f903ea09ac02880170cde19dc2fe8543088a0a542cd800d003a1a446aa95cd02ca0864219401783f207ec015897304d6048cae6807b0b1e07cc0fa80510bfe0e140e7852d0826150c213829d27b6098400b933d009a009c2318df6884f163c14a80bb0b960d2a209c67319de17f43488650881b17dc14a44098cd609aa1fbc36b08110a762ae829c86630cc41fb4409a032202c99784e109be230a191c72706461c921e9c4bd2b5a516a14ec56505390ee62248fec8727515c240848323450df621193b12651011e2b6804681471474051421d8e120872072c42701c904fe28b813e86c753a4ace433d823a56f206dc21301b503f627580fc852b043c0154277842a1a0413d426f8d5e01d20d8d4450e96491c13541ad8f160a520a7c2c700b90536353826f066e25cc0e7405d803226fc0a9837700ba133caeb90ef029a000c39783752601053639795d706be112c9c78153029a1a0c37a801900f2053c515407981d218dc03c414dabae1a1202ec72f00ba124c2258153229205340d6906503e213e42a7849903c20d5c8bc872f00320ddc23e807a835b00640d68a20829b0ddc881823080bb124c2bd805d0032054c514405d803205fc8ec868700ba1d9c81c89c880bb1aec1b193a71086215c2dd831d02d21dec983827700e20ddc0e4817f158a14a400c844b0cea189c921886510d21e5419e945d221e0ecc1c9805d07a606c48fc88d9029a2b6219bc4cf20361c9486083238e020ee214ec3b906161ca213bc16906c64e9ca44426ba6660a7211ec4f70ff506ae2ad820f0ad2136c0d542359a02099c1358d1e834f2b8400c8bb080df01bc013413b9b0e365c3898d9280a308d411e81a702760144001843f28de2eec5938ac9177e467c0d486f506d613d475986c302de324a11ec13b109a000c5de4235827621340018bbd0276000ca378bbf13da2c9c60181a91591069e09d800303fa2b0c5dd8003027610fc426946f034d070e27a9258834f07f4312807b034e2ef43468b271592216c52f41bf8386044408b8d98834f27e44fb89cf137626a41b581510fe9056624a854e8277014421f802b0ac60cdc24a83c523c2385420d85fd12e619dc26d85951b75014621f946f04260144015856312e6452419b807b092a0f141de95d923c238547ed81f9037e106c3138523267a033423d80430d0e4b1c204835702b226fc505802b069a1bd463d813b13ad05664ec89c909ce26ca028c84d087e51bc0ac81a7046a02dc9d685bf195a014211ac00328de2efc0018b27000621342ec8627177a398456441bf887e51bc65683fa834f103420e4159800610fca1782210ac6091c19b83c51c2a010c4f6400380061292028d4cb09ea00d62a381a70a99000e01a815900a250fc001404785ee182a001cfdb008e12c421f946f04420d7c1bb865306ea000a01ac43f006a02dc27e4159a87e05620b8c323068d056601a80b7087e056429b85bd0cd9056621f8159051e19da0acc15900a2011c2588035087e)) (q (ReplayFast.packedGroup 6 0x33a41b981d72a9500aea2b8feb00b500260a6802b268a00240a3402b805605ce46781eb02e63a4a0f5c2811d310536004814c82e709f4773414d81ae00aa0a3c1850055042e00c8023178103560b980268187085417c40bb9bba09cc75b407d809a015602a83d704ce35ea037c04d00aa0f541338ebe80ab099c75b404d84ce3aea00bc017137e00640374017937e005c02a802b12e60024503804d064a483c3568a01017627ec2598a0900121be4343802b14164ccc03e82ef02a2116c0fc89aa80ab030c0078054818727b400c80d4802f124c00b89ec80df01bc4f64057851a017c41681ea803f09ac00f8057018606bc085802b028e080c31c8101029a0dcc2eb842a840723d44b04147803e09ac085802b035e015c101814d121a051a0a6c28d0299080e0d7801f04d6042c06185d700ae00ac0a3825d03ff0b14815414b84ba06e454641478202080c6f882b11cb500ee0a3803a821706bc05884ef029633a41114057803e015c061850b0c82042c25386cd0d9653cc13d85d71b65042e32094ba80af09ac056810b018606bc0ff940300ae0b6454641ff847607fc127423b8e164d2c1b9947083ff03f42e585d706a1042e13580ad0c8233a49d687cc808f302c8b2401fa8de1be400f8a5b1baa011c0fa882d00be044c6c3401f803e1be470494bd008e043408581111b0e375477084452af9007ea3786f902023824391801f0032117c1d641bd87920eba0dcc58b04ed050e27284db0896098209ec5470256152a063c26b03ea112c33986770a6e091c0984081810202a600c82a10152080cad0408181021c2c268951912e6406c28f9323047616448f08019039e031c23081b9027a426c18f872318ee06f462c40c78a3e4c8c29880ab80b21e2a040c70b0102031c0e481fd0156147c80d84050fce4c8c2c885d28157031c0e481fd0102003c00c80a912e602ac6d4946f242a0d3422840ab815625cc2728dac818f031c15081fc818f031c15283ad08a603141a689731b51031e040800f00321c2c80d82a10d0e07f451d8b2f1fa20c6c0b580c68103006410282a5164e006452f814301021e8c120836f00560a844db81ff1065090610289bb050a00644e18377075a09041e789c68483006438582c9138a1a5c1bb83ad003e51e211dc2ef047636ea11ec46104ca084c2fb827a84770bbc41e4237969a333211ac21b009200245a68973041e184c01285e122b2027c2249341111615ac1df830a834305dc15e81a08447080c03b421d888613f210bc39522fd07ee2d793ee83e7049c2f34057807e02b402b41e7981a008c56741d78bfa10aa0a7c019029e2bc2020c04103e9074e13f8de4835709fc6ee41a7834e364477683d91de5069e0d38d8907b63bba0d3c3d704bd064e13f8d62802b090400a418798ba09fc65d402d805a16d20bcc11d01a2034c0f3414d8c66093a09cca250046298a08fc0d30ba9035e06b80e7850609fc77340d79bd20a046ea40d580ba272a066c57b1775030e1078213035d02ae30880190b9901e61b58078815317ac564408b80921402008c44b0ced003e0618ceb0116004426780a9015613cc27b84f91f6648cc34d86ab063e0334363853104d606bc0588c0b066a3d34a8980d71e2e0bc42d8800f065634d2066c6c705ce0bac3778223068502ae05484cf0a8e02ac066826b035e02c4a88828901a9033626786c701ce033437740e799d61b9404585990d36133c0618fcb01523d3c05582ef01ce121413d40e787321574384821d083e075c12380db03ea01240fe838f034102ae0548ceb011611840dc80e70b160adc06d80ab046a0882073c4cf0d8e0ca437740d5846e5612066c2eb19d502a62678ceb00221a9c603402f805e09fc05440c3830e30a4a89808b0186133c220854709ee48cc3228ceb0c860bda061c4cf002233b46038ceb01161b1c066909d09f252ec17480d506561bbc06180db027206ba066c0cd04620064ac2835719d61a1c03d8ce314bd03360088406818f43ac03d40bd8fda102a05ccb2d14fe49bc26440ab8bfa17c40d7408b8022133c107821319da301c0d74047892627b200fc72300321bfa008c4cf008e0854109801f01ce432c11e801102a643ba00fc01f06e2575c43a80191109011e36395110c7a18e417b804705ae2afa00fc08b003e00648658aee8117007c1bb81070e22544c008401faa26007c38881071f960046a88863d0c72022c008866922e207f4189821303561582008c4cf157e004491e408b8c7218f436384cf0cca4d4c26d8abf0ac21a6c1e5401faa26007c045810728de133c0a680ab06560c4c91e820f04261ffc0d740ab81560c9467283048157114c5e68ad3178a069c53481510171007e08386c721023f5c89084f71f660e042d9832b1fad004617582f7003e0044109821681171b1caa8406f8a3e00246aa405780be009a02ac9f50032271a026c4451ff501062fe866e8077022c01340259a860092019c1fd24220802012c221093a1244019806f09360fac1f8804100aa3404026846304524f7411c802500ae1d4c0e9803a80df010402a8d010936124412383ed031602aa020c033009a083c24d8491008208d4a1780b1019a047c094806f04760fc2020c20f008202f47ec823b060102f624d849107e2031c1f540418066126c24880bd07e20fac0208129285e) (q (ReplayFast.packedGroup 6 0x86c023892b03c9011ea37843f035a019c20c85070a12072c9cc8046824710040914069887e19d431f85f102363f7c8a4944500d2077c2a38495261a0f2c13d84010b2a048a0efc51f09f213dc034843f0cea18fc670930107960214467406982363f7c21f86750be2155c23081df00d24c04495805103b6079c098406989f213dc230843f28de14b4102806903b207842a084ad0d8a07ec19f41d9893207642a7420589f213d437541df887e19d42f8854d0a8e125424c81df040a4bd420c42058ada155c21f84fb03aa0d1a0efc009087e151c24a84610ada155c08d86750c7e14b401a829903be142420c820505b60cea102c4610aae17c40ed81e7838e093a0efd381068224ac09841cb80120dd41a04159889e0f6405d411b839610fc0ef811b041e0a4c4b98585076e049c0ac8cfc83bf00fc21f84d712e6049c2a780dd092a33f20e5c6030396086c27581df03cb06b4001843f0cea18fc0e7914928de103c053807b22820c5409f41df8396088209fc009177e04fc5de41cb887e07940e5820f0cea17c431f829b03be136a0e5c1e503ce17c40d6802f0395079e21f867483cb1654467401d8bee043c2b7800d003a226a0efc20f0e02147c1cb872683b70a3c0e5c1b709b5070e0048a5e836f14b410d851f00b10236004807b014e023439e81c308a5023600481b703862b4c534836b0119070e35d868d0a2e1bd49b791e2836f00243698ad514d606560b4914e82f702f4051411b887e05ec08d81270a9e070c2a6417b887e19d40bd9507032a45020bdc43f229219f4abe41798aa61554328843f2292175c2ce804b07560ef42668f3517fa23820a5c6d704fe1e6a09dc32b244e2af2092c00915aa008c5ea409d813a028a091c20902130fbc05140c38ab6083c2b686b7018502f67398e6b07aa399a03cc07909da02f2072c4b908460df49a4853e819b06a428a847f0396120c24589150a7102f607480792c1e18642748793091202f2054c13126ce06b204ac4c7012a0e92053c0090199021e1cb832280b70024018801f0b4a002400f8087158a054c02d4087801251bc00f80a3010e02045d98009002e003c0728bba810f0024018801f00f62c9c0048153001e2eec1f48a5f070e21cc5de408180122c9a02dd46f176600240078bbb0146039400b405780121522018c009159100ae0048319063604e200fc0090056007c01882a119ae057a018c01f1922002401580570032016c952803080b7015c117801900560c640518c0d0d7a417c42187b9151a0b540308a2e803f00ac02b822f0032007c0518b071216272400c9519146a2a3416a82150ef61ee4030402b8012015c117801f0146016c015845723da1ae418c905c8057016c02b8019003e00ac3264061863a0c2202dc05b0056016c9528a8d05aa015c11780a301020c64a48806121764d3a040c0570032029a030c319061229fa02dc3070012015c00c810880af002402b89ed1216075a015c02b19b9015e00f80a300ae54640eb40578012041c02b8d070012041c02d946f03be337428f80e114d2331c236405b8012544c23a8ad1061a020466b405780120dcc02d805700c20c3489a808680c300240078c9108e9016e0048a69192204e202bc0091f36079c6488bd8803f015c00f80a900b6124c02b801f01520b1c02dd1ed001e016c0048bba80b70dcc986805b054208b4aa5825d093a12ac8cb8531092e095c3669519151a018400489ed06e64c3402d82a1045a33a425591970d9a5464007954b0296175ca108f6507ca09ac9b6957d00f604ec34681191e1503c60048bb880c300249d9824f05c201c4030807b253e297a054c37301e247b4327800906e612ac7938205093a23d4298849704ae2b34054954b016e048c07f805f03b5048e00489ed0c820b2c60640f18032239202bccdd03ca00ae1b9930d050a0a8402d81250b59007e00f81e50012007c0118108803f002401580a30a6a1c44a89954b11ea02dc00f89ed29320024011880f10062b4429a8373261a06dc38584b90e06537435e9325027205d489d834f041a1b642dd82c302f5007e004802b0a6a23d41b9930d2a96015c674853700b6135c116801e8057144c01180a32a264a9401593511452202c4078817100641043ea80f1045e015c18e837f055e1fa421182ad22ed03c600487e9076a008c2928ad101e2189c20184e3094503c63f485250c5a2432015c00906e6332c0118acb254a008c1b98ccb145608bc02b83a30055015e0918009069214d438583732a962a3498687430c8e0974381890d05b6125c25586cd058a0f2c02b822d01e203dc63c8204824718f43208373261a015e00483492a962a3416d8001045a0dcc38581b729ba1c0c12d8535079605e407880ff00ae002c09181db040903c6078834504d505e60048373036e23d496d817904d508be00c85a2814715d4117401b8d4e0ca400d4061898a018428e8f950f8e0b8c13b81ff058a169c0518250845f00245d442238012131428e8fd1158a07f443684c50a3a04f426a421582d641e20fcc66b03f1021e004808715a5079e00481e6841309b473f83db04a606ca101c009020e08142394113822637520fccedd1b0e0f5c770404189d601020f5c2210411075e0048ac90046057a0bbc1771ef105360048cb9085e15d20a3c22f0b89032e0658d2680b7) (ReplayFast.packedGroup 6 0xf64051402f835a318c017805881b709ac9f081ac819f0ef405140c78926081205fc4cd014502e61048205086a03c205bc1e100322ab204cc01f06e64c3401a84492a960f442b385b6811b05ac35e9469039a0f4c405880f0d161ee44019041061e02fc016818880cb048c35980b880bf0d940b48f2510863d9c3dc81c103a1014645d8c0c808f1aa4079403595d60064078401d945200640e14017984e045cab28e108023004403280170896000400789630cea0ee41e340178896004424a854f024e01940008017013e0f9a008c44b002200744958672803b004400e8034806f2bec00c81e6806b112c3398fb70bee050c225854f0a9a143c24c950722e21894000828f026619d402f80b70b7604147938249066a0bcc34380a7185a0a2c03d401d8022112c00e85df0ce90076008801783e207dc2258071229219cc33a8247002e086c0008035014d005e22586730bee050c01781b68023112c00085ff0022007400b80c70b7a06ec3858165010a36ea00bc44b003a452400780a7002e07c40fb80710002335c01ac07b046200d40e18031032a075201ac23100320b3c01b8a28803b00042fe8651019e005c0f88627089617fc6778603003a043c66b80c303e207dc22580710a5a00d42798541214612b415e8144806b45248cf814f0119007612d81bb073a1c140b24017889645c405386251f6e00442fe81070002153c24c813300be02dc29b810520c23c9c3288219066a33bc301828f05f20bcc0a48315002e04fc03d4017814e006402e8b150d7a244c58040118bfa112c000892b024e48240088cef0ca2016c001c249185900060008035003a000c00b81cb04d5000e00180a3020e007401a8001013210742df400382fa000c1e48107008e05fc00e8035000255f41354047820e007401a80010386011c04b85be808f00d4000841c803b0074a1f817d000651bc21f8051092a133c2688401014e01ec66b80470b76097c0ea84370d1a1aec142405182fa0074000803504d613bc31d8cd70162036c20a84a9051a028c31f943f0006084ca37843f0a8e19dc27b85bb02f2014478b919706ae0cd417c82f7014e01ec25f825f0c3607520bcc00102fa007401a826b09de0f14109946f27320d14061870281b700d4000843f04d6036c2a3854f09ea48ea06dc001006a09ac0be946f087e007431f840104b63c5c028863b0a5a151c2a7867709e613d420c81d903ba12b4851821f037205e406d428da87e00d4000843f077a1334a1888e1009609aa145c6bd050b24bc0e18151006108761b6806b28863d420bec035000206ba021c28515dd00d610e801702fa00d421f8001008607d41a98672843b05f401a8001087e07d409880b7043a08820bec001087e05f20e5d399024e2b0c08580a6806b0a2c9a28035273213e427b946f03950a2e4b982208217015c11840098012042a144c0090c5508de00482368273002409c428580120e9a05cc009017100ce004803284630024118428380121b5207cc00901f10506004814082bf00240af427d80121cf20aac00902a909de00485ec84df0024229426d80120b4a134c0090741099600483e884b3002412c426180121c8a0c0c0090301097e0048ea484a70024562425180122d32126c00908a9092e00490ee848b002449a4241801223ea11dc00912750806004820083fb00240fe422f801222b210ac009177d08360048bb2841300245db4205801227b20fdc0091595079e0048bc683cb002453041e180122ca20efc0091781076e0048bc883ab00245de41918012298a0b8c00914d5048e0048ace823f00244a8411b80122aa207bc009165503ce0048b2c81bf002451d40c380120dd2034c00917ad019e0048bca80a700245ea4035806a011e000843f0ced00d621f8035008e0fe40298017048e0e440214053806a011c2848507087e51bc9cc824702624d140e54047887e467420c40358b1e10fc1078001003a18ec27d854d006a03cc08e81f50a6e047c0b84035887e00742a384d10a9a18fc31d858f0a5a002427d820f03fa07541a5401d887e19cc000c009000210fc023866500ce0fec0ee8e128003000401a8069008e199421f84f5082e0f149aa851f09f213dcacc9149288a0fec2c485df0186037c12283411256007405b805305b9037e02385df000200d428f84f909ee10fc8a4858926fe137404283408003011c21f866507f6019c19e81cf006a13d420b84a726aa13e427b8589068217dc00082772145000600e860b000101a60238665087e13d420b83c50a3e019cacc83fb229204840348191239501a6123824905f6177c12482471ebe0bc201ac43f008e1994033959907f616242a3849509a2475401a805f024209248e585cb048e0bec13b82f0806b011c332843f0a8e125420b85090a0e47542488589261a0d0419f892b03b60b6401a80470b1210fc2a38491092a47540ed914905b224ac3329599288a0fec03480f6806b002421f80470cca56648a4944507f600d4077806980a60b8406f824a80cf153c2a684951c49011e08d843f0cea011c27a8067049e4d8c8b24067808e13e4279811b263e10fc33a863f0be216540ed827b05b60a5a023c00900d251bc1ba8047087e1534034811b2732077400b804312e60a4a023c43f02363f7c8a494450cea151c24a854d00d217c4301824f0246)))) (q (q (ReplayFast.packedGroup 6 0x1f63688ffd20a6097a026c0191982455c0a487b103b500be04b8019009a14c4118836500de14545da8769005e4364a7780c7014644547b3880b104e14f4898801d041a01ec13280a7084202cc25783bd08ba025436384ad07820352037c019041101a61a6808a80b3005400c810d01150136118801906060852017c4290c6203a40664025804a0114017859708f20ec2017c0250e4a02847d64025808a2fbc290802500e247c434386a5014e46f400e4025a71a414200bca7f062e0c6c0344015809a00544b982510195005600b804d002a00940e7806f004a1e2c0178e7500990096026802510e2028c02c8127025624ac03e808a80df18342e58086805f233c0264025802a174402680150b1200940378251005d0096012823c805f02bc017406f809a00542c480d9061500be00b85a8802b013402c80150256049c017887118ce012c2c9888b227212841df8583098e005c04185a8805f016400a8127011604ac13383ef01460134017806f01560f5c4958eb8815724ac75a406f824e022c1338270805f049c045826702560fbc051802f07aa0f6c4958d74805f049c095892b1aed005600a8017005e013200ac015013e0054026878b00de112473a406f818a013200ac0a3015a02ac04580b9089605142cd806f002902e6055804d1cea02ec00a40ab815a14b40268059002e04b42a38491015502b6056804d00b2080429980ca815b028c23c809b0ef2022c05c81ab07b202b205dc08b0146166c73a815880df01bc1ea80ba8173074c77140ad84fe359202cc0ad00b2179a059c13b276a044a02cc0ad00b24d1403b40ad80b202b4094803f03de123c2ca809f048e090c9af817a815b01642c180d7015902be0248172815b02b402c80dd00920292056c48f00b202e42be8c5f015e02b405980170b2a0944a2385d306163dcc78a813d028102e662f8059017221c40d380a28173005c02c892b0e0a029401280b8823b09e4714410384f238b2078c2791c55016602c82d081cf54ec0534059802e0944600818700b1032e00b80cb0155035e05885bc8173012412885a880df022c03780f104e635da037cedf1bbe09cc75c405582060832026c0171aa9008605c801902be008401a4017802e14840b9874b009a01bc09180550146039c1ea80d681cf039c23b8dce80ab01340b985210e96005c037811d00aa13d428f812305a2048421091b30226052e33b80348247005c02681730a421d2c037811d00aa4d140f9411d8842022c1f780a3023a4d14091843c80df005c29081730e960134123806f014605e408ec08b01ae0f5c140819281af039c0da406f82e6091c02a80170a421d2c02684210a3e13d48ac901d006a029c0899253236640a429b811d0215015600b897301ad005e0b9804d0a3e0154063897300de028c06384210f1639d496f878b0a6e005a037c43102bd01560b98721009a01543c58e752a76029c03782470486052a037c78b0842098a02ac1730b2a1c84290874b009a147c27a8049268a16840a6953b046a029c051842100aa091c121806f0f35015602a808a829b108401a83890836044a09dc14d02bd013602680e7009a0304390813b1b76091c3c582431cea483c0a580a68277013413f808a809b147c16081d7031625cc160804d025604a429089730102015c053813b0652173c00e8e4f28ee35c2026cee1009a24ac7708f05277a0a1c9a28e968317062c06b41b59bb60a046e6418b836614843908de10f1636ec0c5874b1cea37946ee953b0892029c05186d707b2090c6b241b38586031a078cdd91ac2377c1f780f0834f19ac0be411d823a07d20cac5bb0065063e0cd80a2831307dc063402d859212f41ac816b062e339c1cf835d0aee219443490410f76408c8d78d21031e14fc1ed802c82d305a40e4817f04ee031c661844d063a07ec13083fe830b08b4135417d90fe35c20b2ce6b0cc639ca0a7ce6b0cc239da0a0c49b004a4dea091c3db07aa363c13a8d748237069c084410d84de0d3408d40978032075a01dc09700750316098856f0f15022e062817d021a012c438859318ce131c2c180dd015e02cc0a0808b024612841df83e1010633340a7414189ca15f41858236824703140be810d12e621c463384c71165022e062817d021a21c4224808a821b048c0868004822705040af410f83be0064579410d824605f4272812302fa15f4086938f02fa048c0b2810f030a4554a10410d821a0614091803502fa0314095844709ca3f1c2be80a3014e50842e0892b1cfd04362968123030a05f4062820f00921654086812b088e13947e3857d1b620374051816506160a9c0898f1a821b048c01a810f0312169c0864189821e048c0be8189099a133ca10418982fa048c8f084e4824706140be812322b2028a0c2c973018904e609c80de82fb03140bcc173268a0612062c0c501ad059628f8004829f1db426d408389ee17cc1858082818b03143c5411398a2346c1ec8d1c818b031473a8dba818b044c06281450892028c0b9859b0245051609885370ce9044e2c485f7018a15bc098866b1b610436770865d1dd1031606381131abe0b3406280308117031c6c38173021a022c7044085810a0a3a0a1c133037e031a097c12f0b3e031a09fce551ca60f5472b412383f21e22087c3ef0366028a082c449014503ae07581b481e3) (q (ReplayFast.packedGroup 6 0xbc15d88670fda066c7a180a2804708c4004801b003e006410a8637005e31ea00fc01f00de008c118401f8032082400480e902de006c008801929ca011c05394af0429006e00d80348013006c01a801f0146013401d8051021e002401b80b7199e1f4425d805381ce010a028c20b002100ee008801f0146082c02680110032043c0048245016e0c4c88a8bf1014d007e00d8051003e00ec03a8001006d00ee00f83c90036006402d8034803f0144008801b0032014c00f84bf0972029c11d83131819007e02880530792007c008801b0032016407b810f181a44543c787871e7e015c021803b0e560d3404580638136031a01dc01904760c4c0538057064e00ec1108043044a018c0ed40598a2a014402983c9003e004400d80190a76202c7b3911501e602dc0328059013606ca032c057064e0064120831304420894033803b82c2132c22e8327044a0884320853101fa0b1411381a104f60bf41e1809b007601949f88f3a80cf010c053807b21564dfa02bc0150b85014e1e4801f0032014c13e84b920e1007e00c801f02490146028805680cb088401d825b0359015e04b823109fe01ba028c01b0e5e01d4026c01900ad00be37986f5008600542af4011803600440268051005e01d453f8065008602bc056406580ea003c053801f01f200648e3806708ba14740cf954b2892089c12e831f03fd00be008804d005e007c00790fd2b62010c043807a805f00bc04a4051809a00bc008801b003200540218289006a02640288170805f004404b8019005e006c397807500af00041064051abae577c05391c700f500be017801c8067005466b402f8c6e006c39780750d860d9c39b8865100600bc0218015043654ec05390ad1e4900be1b386370d861cdc43288670fda006c3978075002200cc026802f0a3a1314acd80a6809b025c008403386ce18dc361873710ce1fb400c8033005e075a019c0a700f60c6c2a2402fabae0ca406386f7031d004600d8011005e003c26780750496147c02180330461011e31b8078806700648898214805f004400d8019002e010c0178a7f02720644117836522264454a7781711ece01ec405816d038a028a017c043003600640178c0d047603dc889819700a500be021801b1fd6202c7b38035222a12f400c82412222065c13e4017aa7600d2008c011002e00bc0538277018e038c00c816f222a53943c88191208201348e480a2805f005c0088015014e006c00c80f30506037c10d90ad25a9005e00880150036006400b8cd701e5005e008801500360d9466b801900ea005c03294c08023029c00d801900860044063802f14fe011c0b79115238e038ca72879100a2019a017c01103fa00640178001020209846fc402f8022031c11880e30352010c05380190d7a05bc1b2911529ca1e3c3c8819104b21e1c40187bb09863cc439590f1062201c411085bb23150046021851b014e0064008827702720a0c0b58a5106361af47f592d50292202c40786870f72200c82090f1235e16ec038805906f60b540a3830e8023006c01a8043014e006400880df238e094c03d4011814e015c00d8035008600bc05184bf0d7a00442dd85d725b2210c36c86870d1a2e4403d4011803600d400c8043005e016c0618001089600440198069044201f405481b10422000422580d310e2481ca7a80d10ab219c42ab8963043901f61b2811a806708e4019401180fa0d34034812100220a8a03ec2210b8a00ce0938011035900be2f0809f006601a41fa85c480370064017807d003601fc053807b0d7a116425a80830122010c8e3868d0156037c136852b02de44543c888030fbe1ebc36c83b3032a028a055c07f014e00bc03e808306c608c2048c0150b5601ec28c80a70d7a006404880a30b8202aca608687050902ae05380190195024628f8180810f029c8e3801c80ff01f40178019001e08c403f8087018d01fe03f802f2ad6010c04d80690b55021e0b3821480ff00bc007801b00fa006403f807b01be09f422c84b702d614a4361905310c6219479f90410fbe211c04380a3079a1042043c519015501fe03e802f001e02cc00c807f23fe1e5c435808680ff003c00c8090803701f40178019018a028c03f80bb014e003c118801b01230c0c0b8401b82de003c0598019059613048ff80b9018e1e4c3cb90410fda21ac53d905303ce047c00d86ad16f61104021936d0292013c0ae851b0122060c07780c100e204c205dc07f018a028c03e80190176032e065911501be09f49f6943281971e443cb880310d650cc82981708177031403f802f00fa36dc111407f805e14740b180a71e0200bc28e807f213a031a03fc0c50736028c03e802f003209a403f8479008501fe2e0807f07ba1e4405d40c5805e14748aa808280ff147403f40bba22a08c205cc79110ca4454829827c81670d9c1b2827c815f1acca6040ad82d653040078687014e1a2403d40ab82a212dc0b5886310ca3cfc820892708d610448398687073656aa03ec07d0105025600c821481070b2c063407d805e5414017939903e2028c00f807d014e3f1c0418054810f414c10a40838086006410a81a30dea0eec0e1407d803e028c35e85c1097e01f4421943b005e028c00f801900fa170425f86bd10861b7c18a90f10fc6171c041842521ce01c415981c281074e640f284d10571) (ReplayFast.packedGroup 6 0xc400780af015a00fc03880630112007400d80130461006e19980ea8033015c001800f801e00c200ac0150036010a007c01f01060064053800f079e08c200fc019014e003c29a82010042007c00e8073151a0b5403087bd0f72408c3c0884329aa46bc1ed90f0804b0d8403f4021803e015c00785350402006405384bb005600740398a8d05aa023402180670051007e0078019014e00b400e4019803200740238023001e011c041801700860084041800f002e010c289823100aa007c98b402180464684118401f897202740104019801e14d400b804302fe12f410095132222008a007c03102be011400780a702be00bc0218189013208c400f804d004a014400c807b2a161af42fd405180f61a3402f4007800e0612005c25d001607d2027c35b0632228415482ab2a02069401a404d86320c6c0e1403580a600d2010c021006901260558034808f52bc01a4041808200d2022c05d006900f62048034807301a401a403380ea00d2017c033006900a60328034804f0ff401a402584a600d2006d3fb0069002e2758034801319a401a400789ae00d2002c5930b1a02ea000c03d000a0884006802900960114204800104d6164c02d84651b5e38647188e731ae220e401c879f000e1ddc017400184420034025803d081201140058009000a000405c852f004a09ac0978203049e164c866817500b6132c12b402581f604ba006c03d008e00340538009000a00041108e0f004a04542cb82f900b211748a88e0f042602a41358a570136093c19a81e30092132c0ce924902b605dc0134049a17a08240408169038500f6023800d014e001411080350b820124707811522a215cc2cb82f9066a38b472f8e711cda395c1bc871300790126025822104d6000462a852f008a012c02382210b26016c026812f08ba1c1429080b50a1a1acc11940478442011c70781ae808f012c0d6400d801a165c356805a801b00140f54009801a011a002c009000a013c023ce0f0442011c048826a808f383c0124009809e11c402c4005809e383c012804f22a206f470791f1000210841108005015209ac52b809b04aa0024170824c8013088412a8315049e013c08a855b042e0164237845d037a47c402182e500da01ac25686b90652029c0048e8900921c4c0238df08093011c6fa4005806a010c135809b04aa0ca405380050b823c3a012c22100dd00061108049000200d4012807900de09ac0d780a3010e4544050805080f301242c9811500b6013c8574049809200d4000c09f0002088403784d7022a002c006804b008a02dc047406f84d606bc02580c68093194c110804d0b26163413581af009602c467d80a30092026c028c24f226e1fda026c1150096036a024c0a104d6164c06d400f801e008a004c00902a900e60048038808f0024167403d80120d52017c00902ad00860238051005d007e0008034800700c400183291859000e037801f006a39ac02485ad009a01e4718802100ee399c2c383d7007a35c4001883080ef0454043807680f339ac123822b1ae20f5c08a8e6680df007c01a8e6b00de012426b802100f202cc03b80bd007501e67358021006a01bc02484d70cea0a440438e4500f20a7c01d8e35038e030a03cc1150179008608c8111022e35c42bf8df8803f0594735801f0cba39e200fc0791cd645d40898653014e008430285a71d1e007c01d80970159007e21a842d00aa007c0af4079829e010c0b280850ca64d6caa485f5014e010c03c8e6b0226105c03e80ce810b39742c4858b018901f605380791cd610bc0af40799cd618942a6854f09ea125405f85c1084a39cc02a807b082e1a342d38e7b0b16007a018c009006101de059803b01260452037c16502950126024806f00ee300403c803b0af201f41338e55022237c203ece3f022237ba03cd3bb011501de495856f028501be02482d10bce02c429186570176019e0268034809301e402480a500ee17dc033806f0bae01f2024c079010a0b44064804904520452042c079002a02142ca8c010092045406682670195033671e83d507ae39041238d6a80f3005472a80790502099c73480851c7d03260648281019704fc123808a81933284732824707ae35ba03ec59300fa04fc1ea811c818f02c467d40c59cee1c4c73d40c3905602b2060c0a9006902ee06486710069014e92194a100a502ae055810880af02ac01a402f805e033c02b40b9820e200205bc10701fd02ce09b80c6815f04cc06340ad826a031a055c105018d00ee01d80c6813b027406340a98886031a051c441018d028609580c6813f112c063409b8252031a049c093018d02660f880c681130224063409781ea031a04ac0ed018d024606880c6810f034c063408383d2031a010c10b004101fe31b80e480fb040c72b407981e23952032c0650ced01d600a84f080e72fb410a406f802a136a034c0650e49019e00a84e480cb005410d405b87920ea202cc3c90755015e1f980a280a310ec051404d8bc2028a023c5dd014500ee04f80a2806f131c051402f89a6028a00cc1e5003228aa011c7310429007e000818c80370d240454011808e08c2004c01900220024293801b003e054c063802300b6003cad88445014e0664118807b02de01cc35e8459096a1e443ef80a124bd008e008801f004607b40ba80090036054c0638019042a))) (q (ReplayFast.packedGroup 3 0x26c1248028800300640188015001200040098221000a093a009c009001e399a000c00f1cce00042c680b3010e0452002c00f000200140e380ac80130e6c00780131cd6005c0be80091cf1005e007839b02fa003c0188c2d047e0aac71a4013801e10840014005800a01da008c023002200c4022815e802300440098055004600c4012800f00ae00ec056401180260154011801100620d8431b803510d2408c04a853304ca003c03f8f1f00ae00ec033807b0166012422e8037009616841ca822104ae093a008c01300aa00440114013804600c400980e1012e08c41af848710160e4c0218017009e029a009c0c104ca) (q (ReplayFast.packedGroup 1 0x3974018800f185a001402183490006004438580010136073c003800900160bac16f8027040d00260e7803d008209ac162800c800b000401c82eb0066) (ReplayFast.packedGroup 0 0x620b2401882c7001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34810 : (runProg 6 (evenMask 217) (s34810,get4 s34810 0) p34810).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3942 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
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
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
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
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 27] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h24 h27 h38 h64 h78 h84 h87 h88 h90 h93 h94 h102 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u26 := (R u90 Z1307 90)
  have u91 := (R u27 Z1360 27)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s34810 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3722,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z826 u78 78),(R (R Z4877 u38 38) u102 102),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z2015,(R (R Z5822 u38 38) u102 102),Z2015,Z2015⟩,⟨Z2731,(R (R Z7106 u64 64) u128 128),Z2731,Z2731⟩⟩,⟨⟨(R Z164 u20 20),Z3991,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u24 Z1110 24),(R (R Z5033 u38 38) u102 102),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u43 Z2213 43),Z6116,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u113 Z2928 113),Z7417,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z350 u87 87),(R (R Z4224 u38 38) u102 102),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u27 Z1365 27),(R Z5182 u78 78),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u109 Z2322 109),(R (R Z6446 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 Z3137 109),Z7834,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z579,Z4694,Z579,Z579⟩,⟨Z1657,(R (R Z5484 u38 38) u102 102),Z1657,Z1657⟩,⟨(R u49 Z2529 49),(R Z6849 u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3794,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u90 (R u84 Z920 84) 90),(R Z4904 u78 78),(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨Z2049,Z5846,Z2049,Z2049⟩,⟨(R Z2784 u102 102),(R (R (R Z7264 u64 64) u94 94) u128 128),(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨(R u84 Z187 84),Z4054,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u24 (R u23 Z1150 23) 24),Z5054,(R u24 (R u23 Z1150 23) 24),(R u24 (R u23 Z1150 23) 24)⟩,⟨(R u107 Z2235 107),Z6194,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u90 Z2982 90),(R (R (R Z7538 u64 64) u94 94) u128 128),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨Z384,Z4351,Z384,Z384⟩,⟨(R u90 (R u84 Z1450 84) 90),Z5219,(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨(R u109 Z2361 109),(R Z6588 u94 94),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3201⟩,⟨⟨Z615,Z4732,Z615,Z615⟩,⟨(R Z1756 u38 38),Z5504,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u49 Z2578 49),(R Z6908 u94 94),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1025 84),Z4931,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z2084,Z5872,Z2084,Z2084⟩,⟨Z2821,(R Z7327 u16 16),Z2821,Z2821⟩⟩,⟨⟨Z247,Z4112,Z247,Z247⟩,⟨(R u24 (R u23 Z1203 23) 24),(R Z5098 u78 78),(R u24 (R u23 Z1203 23) 24),(R u24 (R u23 Z1203 23) 24)⟩,⟨(R u43 Z2251 43),(R Z6280 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u43 Z3016 43),(R (R Z7629 u64 64) u128 128),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u65 Z437 65),Z4574,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R u93 Z1516 93) u94 94),(R (R Z5287 u38 38) u102 102),(R (R u93 Z1516 93) u94 94),(R (R u93 Z1516 93) u94 94)⟩,⟨Z2474,Z6680,Z2474,Z2474⟩,(R Z3261 u128 128)⟩,⟨⟨(R Z693 u16 16),(R Z4761 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u107 Z1819 107),Z5769,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2645,Z6966,Z2645,Z2645⟩,Z3598⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3881,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1091 u87 87),Z5014,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6042,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u24 Z2856 24),(R Z7374 u16 16),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z300,(R Z4166 u78 78),Z300,Z300⟩,⟨(R u90 Z1336 90),(R Z5163 u78 78),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u45 Z2301 45),Z6352,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3080,(R (R (R Z7786 u64 64) u94 94) u128 128),Z3080,Z3080⟩⟩,⟨⟨(R u90 Z501 90),(R (R Z4625 u38 38) u102 102),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u23 Z1581 23),Z5308,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u113 Z2513 113),Z6725,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3359⟩,⟨⟨Z773,Z4806,Z773,Z773⟩,⟨Z1866,Z5788,Z1866,Z1866⟩,⟨(R u84 Z2673 84),(R (R Z7026 u64 64) u128 128),(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3756,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4881 u38 38) u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2021,(R (R Z5826 u38 38) u102 102),Z2021,Z2021⟩,⟨Z2749,(R (R (R Z7144 u64 64) u94 94) u128 128),Z2749,Z2749⟩⟩,⟨⟨(R u84 Z173 84),Z4016,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1114,Z5039,Z1114,Z1114⟩,⟨(R u43 Z2222 43),Z6130,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2949,(R (R Z7452 u64 64) u128 128),Z2949,Z2949⟩⟩,⟨⟨Z354,Z4242,Z354,Z354⟩,⟨(R u27 Z1381 27),(R Z5186 u78 78),(R u27 Z1381 27),(R u27 Z1381 27)⟩,⟨(R u109 Z2326 109),(R Z6534 u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 Z3145 109),(R (R Z7841 u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z590 u16 16),Z4701,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R (R Z1675 u88 88) u94 94) u128 128),Z5491,(R (R (R Z1675 u88 88) u94 94) u128 128),(R (R (R Z1675 u88 88) u94 94) u128 128)⟩,⟨(R u113 Z2549 113),Z6856,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3454⟩⟩,⟨⟨⟨Z35,Z3810,Z35,Z35⟩,⟨(R u90 (R u84 Z924 84) 90),(R (R (R Z4913 u38 38) u78 78) u102 102),(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z2057,Z5856,Z2057,Z2057⟩,⟨Z2789,(R Z7300 u16 16),Z2789,Z2789⟩⟩,⟨⟨(R u1 Z200 1),Z4063,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 (R u23 Z1154 23) 24),(R Z5063 u78 78),(R u24 (R u23 Z1154 23) 24),(R u24 (R u23 Z1154 23) 24)⟩,⟨(R u107 Z2239 107),Z6218,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2986,(R Z7599 u94 94),Z2986,Z2986⟩⟩,⟨⟨Z392,Z4366,Z392,Z392⟩,⟨(R u90 (R u84 Z1454 84) 90),Z5270,(R u90 (R u84 Z1454 84) 90),(R u90 (R u84 Z1454 84) 90)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R (R Z6600 u64 64) u94 94) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R (R Z3208 u94 94) u128 128)⟩,⟨⟨(R u45 Z622 45),Z4741,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1778 u102 102),(R (R Z5753 u38 38) u102 102),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2603 113),(R (R Z6923 u16 16) u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3861,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1035 84),Z4935,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z2094,(R Z5968 u16 16),Z2094,Z2094⟩,⟨(R Z2835 u87 87),(R (R Z7353 u16 16) u94 94),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R Z270 u38 38),Z4120,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u24 (R u23 Z1210 23) 24),(R (R (R Z5149 u38 38) u78 78) u102 102),(R u24 (R u23 Z1210 23) 24),(R u24 (R u23 Z1210 23) 24)⟩,⟨(R u107 Z2271 107),(R (R (R Z6291 u16 16) u64 64) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u107 Z3033 107),(R (R (R Z7740 u64 64) u94 94) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z459,Z4580,Z459,Z459⟩,⟨Z1534,(R (R Z5291 u38 38) u102 102),Z1534,Z1534⟩,⟨Z2483,Z6692,Z2483,Z2483⟩,Z3319⟩,⟨⟨Z724,(R Z4766 u78 78),Z724,Z724⟩,⟨Z1837,Z5774,Z1837,Z1837⟩,⟨Z2660,(R Z6992 u94 94),Z2660,Z2660⟩,Z3603⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3885,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1098 24),Z5019,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z2176,Z6061,Z2176,Z2176⟩,⟨Z2872,(R Z7384 u16 16),Z2872,Z2872⟩⟩,⟨⟨(R u23 Z320 23),(R Z4174 u78 78),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u90 Z1343 90),(R (R (R Z5167 u38 38) u78 78) u102 102),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u45 Z2309 45),Z6372,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3100 u128 128),(R (R (R Z7795 u64 64) u94 94) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4632 u38 38) u102 102),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u27 Z1591 27),Z5312,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u113 Z2517 113),(R (R Z6747 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3376⟩,⟨⟨Z808,Z4811,Z808,Z808⟩,⟨Z1882,(R (R Z5792 u38 38) u102 102),Z1882,Z1882⟩,⟨(R u49 Z2687 49),(R (R Z7033 u64 64) u128 128),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3761,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4896,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2032,(R (R Z5830 u38 38) u102 102),Z2032,Z2032⟩,⟨Z2769,(R (R Z7162 u64 64) u128 128),Z2769,Z2769⟩⟩,⟨⟨Z178,Z4033,Z178,Z178⟩,⟨Z1131,Z5046,Z1131,Z1131⟩,⟨(R u107 Z2226 107),Z6140,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2963,(R Z7459 u94 94),Z2963,Z2963⟩⟩,⟨⟨(R u24 Z363 24),Z4252,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u27 Z1385 27),(R Z5190 u78 78),(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u45 Z2330 45),Z6562,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3158,(R (R Z7848 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨Z602,Z4708,Z602,Z602⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5496,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2553 113),(R (R Z6873 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3817,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u27 (R u23 Z954 23) 27),(R Z4917 u78 78),(R u27 (R u23 Z954 23) 27),(R u27 (R u23 Z954 23) 27)⟩,⟨Z2067,Z5864,Z2067,Z2067⟩,⟨(R u23 Z2797 23),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R u65 Z226 65),Z4088,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 (R u23 Z1158 23) 24),(R Z5069 u78 78),(R u24 (R u23 Z1158 23) 24),(R u24 (R u23 Z1158 23) 24)⟩,⟨(R u43 Z2243 43),(R (R Z6230 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u90 Z2990 90),(R (R Z7611 u64 64) u128 128),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4558 u38 38) u102 102),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1458,Z5275,Z1458,Z1458⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6640,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u45 Z633 45),Z4748,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R Z1782 u102 102),Z5759,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2613 113),Z6933,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1039 84),Z4959,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R Z2098 u102 102),(R Z5994 u94 94),(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨(R Z2839 u87 87),(R (R Z7362 u16 16) u94 94),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z276,(R Z4131 u78 78),Z276,Z276⟩,⟨(R u24 Z1221 24),(R Z5154 u78 78),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨(R u107 Z2275 107),(R Z6314 u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3052,(R (R Z7747 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z472,Z4586,Z472,Z472⟩,⟨(R (R Z1541 u26 26) u29 29),Z5298,(R (R Z1541 u26 26) u29 29),(R (R Z1541 u26 26) u29 29)⟩,⟨(R u49 Z2505 49),Z6702,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3325⟩,⟨⟨(R Z749 u16 16),(R (R Z4776 u38 38) u102 102),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1844,Z5780,Z1844,Z1844⟩,⟨(R u84 Z2664 84),(R Z7005 u94 94),(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3616⟩⟩,⟨⟨⟨Z141,Z3975,Z141,Z141⟩,⟨Z1102,Z5025,Z1102,Z1102⟩,⟨Z2199,Z6092,Z2199,Z2199⟩,⟨(R Z2889 u88 88),(R Z7390 u16 16),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z331,(R Z4188 u78 78),Z331,Z331⟩,⟨(R (R u90 Z1354 90) u94 94),(R (R (R Z5171 u38 38) u78 78) u102 102),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u109 Z2313 109),Z6392,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3104 u128 128),(R (R Z7802 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u43 (R u27 Z532 27) 43),(R (R Z4644 u38 38) u102 102),(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨Z1608,Z5476,Z1608,Z1608⟩,⟨(R u113 Z2521 113),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3401⟩,⟨⟨Z812,Z4862,Z812,Z812⟩,⟨Z1887,Z5803,Z1887,Z1887⟩,⟨(R u113 Z2708 113),(R (R Z7059 u16 16) u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3765,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z904 u20 20) u26 26),Z4900,(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,⟨Z2044,(R (R Z5834 u38 38) u102 102),Z2044,Z2044⟩,⟨Z2778,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨(R u84 Z183 84),Z4043,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R Z1145 u88 88) u94 94),Z5050,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R u107 Z2230 107),(R (R Z6168 u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2975,(R (R Z7485 u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨(R u24 Z372 24),Z4346,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u27 Z1420 27),(R (R Z5214 u38 38) u102 102),(R u27 Z1420 27),(R u27 Z1420 27)⟩,⟨(R u45 Z2336 45),(R Z6570 u94 94),(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R Z3181 u64 64)⟩,⟨⟨Z610,Z4721,Z610,Z610⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5500,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2557 113),(R Z6885 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3840,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1018 84),Z4922,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z2080,Z5868,Z2080,Z2080⟩,⟨Z2815,(R (R Z7323 u16 16) u94 94),Z2815,Z2815⟩⟩,⟨⟨(R u65 Z233 65),Z4105,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u23 Z1162 23),(R Z5093 u78 78),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u43 Z2247 43),(R Z6253 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2999,Z7618,Z2999,Z2999⟩⟩,⟨⟨(R u1 Z414 1),Z4568,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1507 93),Z5280,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R Z2457 u16 16),(R (R Z6670 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3237⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4753 u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u43 Z1793 43),(R (R Z5764 u38 38) u102 102),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2626,Z6944,Z2626,Z2626⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3875,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1067 u29 29),Z4963,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6030,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u24 Z2844 24),(R (R Z7366 u16 16) u94 94),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4153 u78 78),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u93 (R u90 Z1286 90) 93),(R Z5159 u78 78),(R u93 (R u90 Z1286 90) 93),(R u93 (R u90 Z1286 90) 93)⟩,⟨Z2294,Z6336,Z2294,Z2294⟩,⟨(R Z3073 u64 64),(R Z7777 u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u90 Z488 90),Z4616,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u27 (R u23 Z1577 23) 27),Z5304,(R u27 (R u23 Z1577 23) 27),(R u27 (R u23 Z1577 23) 27)⟩,⟨(R u113 Z2509 113),Z6713,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3339⟩,⟨⟨Z755,Z4782,Z755,Z755⟩,⟨Z1853,Z5784,Z1853,Z1853⟩,⟨(R u84 Z2669 84),Z7016,(R u84 Z2669 84),(R u84 Z2669 84)⟩,Z3635⟩⟩,⟨⟨⟨Z156,Z3982,Z156,Z156⟩,⟨(R u24 Z1106 24),(R (R Z5029 u38 38) u102 102),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z2204,(R Z6106 u16 16),Z2204,Z2204⟩,⟨(R u49 Z2898 49),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z344,Z4196,Z344,Z344⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z5176 u78 78),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u109 Z2317 109),(R Z6416 u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u45 Z3113 45),(R (R Z7816 u64 64) u128 128),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u107 Z551 107),Z4680,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u24 Z1627 24),Z5480,(R u24 Z1627 24),(R u24 Z1627 24)⟩,⟨(R u49 Z2525 49),Z6813,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3418⟩,⟨⟨Z822,Z4867,Z822,Z822⟩,⟨(R u109 Z1931 109),(R (R Z5817 u38 38) u102 102),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2718 113),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3724,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z827 u78 78),(R (R Z4878 u38 38) u102 102),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z2017,(R (R Z5823 u38 38) u102 102),Z2017,Z2017⟩,⟨Z2734,Z7129,Z2734,Z2734⟩⟩,⟨⟨(R Z166 u20 20),Z3992,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u24 Z1111 24),(R (R Z5034 u38 38) u102 102),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u43 Z2214 43),Z6120,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u113 Z2934 113),Z7418,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z351 u87 87),Z4236,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u27 Z1367 27),(R Z5183 u78 78),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u109 Z2323 109),(R Z6498 u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 Z3139 109),Z7837,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R Z587 u16 16),Z4696,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1672 u88 88) u94 94),(R (R Z5485 u38 38) u102 102),(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,⟨(R u49 Z2530 49),(R Z6850 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3795,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z921 84),(R Z4906 u78 78),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z2054,Z5848,Z2054,Z2054⟩,⟨(R Z2785 u102 102),(R (R Z7271 u64 64) u128 128),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z189,Z4056,Z189,Z189⟩,⟨(R u24 (R u23 Z1151 23) 24),Z5055,(R u24 (R u23 Z1151 23) 24),(R u24 (R u23 Z1151 23) 24)⟩,⟨(R u107 Z2236 107),(R Z6198 u94 94),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2983,(R (R Z7545 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨Z386,Z4352,Z386,Z386⟩,⟨(R u90 Z1451 90),Z5220,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R (R Z2381 u78 78) u102 102),(R Z6590 u94 94),(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,(R Z3205 u128 128)⟩,⟨⟨Z616,(R Z4733 u78 78),Z616,Z616⟩,⟨Z1771,Z5505,Z1771,Z1771⟩,⟨(R u49 Z2579 49),Z6913,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3858,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1029 84),Z4932,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z2085,Z5956,Z2085,Z2085⟩,⟨Z2827,(R Z7328 u16 16),Z2827,Z2827⟩⟩,⟨⟨Z258,Z4114,Z258,Z258⟩,⟨(R u24 (R u23 Z1204 23) 24),(R Z5099 u78 78),(R u24 (R u23 Z1204 23) 24),(R u24 (R u23 Z1204 23) 24)⟩,⟨(R u43 Z2252 43),(R Z6284 u16 16),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u43 (R u27 Z3018 27) 43),(R (R Z7631 u64 64) u128 128),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨(R u65 Z440 65),Z4575,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R u93 Z1517 93) u94 94),(R (R Z5288 u38 38) u102 102),(R (R u93 Z1517 93) u94 94),(R (R u93 Z1517 93) u94 94)⟩,⟨Z2476,Z6682,Z2476,Z2476⟩,(R Z3262 u128 128)⟩,⟨⟨(R Z694 u16 16),(R Z4763 u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u107 Z1827 107),Z5771,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2650 u20 20),Z6967,(R Z2650 u20 20),(R Z2650 u20 20)⟩,Z3599⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3882,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1095,Z5016,Z1095,Z1095⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6044,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u24 Z2859 24),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u23 Z308 23),(R Z4168 u78 78),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u90 Z1337 90),(R Z5164 u78 78),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u45 Z2306 45),Z6358,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3092,(R (R (R Z7790 u64 64) u94 94) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z4626 u38 38) u102 102),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1582,Z5309,Z1582,Z1582⟩,⟨(R u113 Z2514 113),Z6727,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3372⟩,⟨⟨Z774,Z4808,Z774,Z774⟩,⟨Z1875,(R (R Z5789 u38 38) u102 102),Z1875,Z1875⟩,⟨(R u84 Z2674 84),Z7027,(R u84 Z2674 84),(R u84 Z2674 84)⟩,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3758,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4882 u38 38) u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z2022,(R (R Z5827 u38 38) u102 102),Z2022,Z2022⟩,⟨(R Z2757 u38 38),Z7149,(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨(R u84 Z175 84),(R (R Z4020 u38 38) u102 102),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1115,Z5040,Z1115,Z1115⟩,⟨(R u43 Z2223 43),Z6132,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2957,(R Z7455 u94 94),Z2957,Z2957⟩⟩,⟨⟨(R u24 Z356 24),Z4244,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u27 Z1382 27),(R Z5187 u78 78),(R u27 Z1382 27),(R u27 Z1382 27)⟩,⟨(R u109 Z2327 109),Z6538,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7842 u64 64) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z592,Z4702,Z592,Z592⟩,⟨(R (R Z1676 u88 88) u128 128),Z5493,(R (R Z1676 u88 88) u128 128),(R (R Z1676 u88 88) u128 128)⟩,⟨(R u113 Z2550 113),Z6858,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3811,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u90 Z926 90),(R Z4914 u78 78),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z2058,Z5858,Z2058,Z2058⟩,⟨Z2792,(R Z7301 u16 16),Z2792,Z2792⟩⟩,⟨⟨(R u1 Z201 1),Z4064,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 (R u23 Z1155 23) 24),(R (R (R Z5065 u38 38) u78 78) u102 102),(R u24 (R u23 Z1155 23) 24),(R u24 (R u23 Z1155 23) 24)⟩,⟨(R u107 Z2240 107),Z6220,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u90 Z2987 90),(R Z7600 u94 94),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z394,Z4368,Z394,Z394⟩,⟨(R u90 Z1455 90),Z5272,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6620,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R Z3209 u94 94)⟩,⟨⟨(R u45 Z625 45),(R (R Z4743 u38 38) u102 102),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R Z1779 u102 102),Z5755,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2604 113),(R Z6926 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3862,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u84 Z1036 84) u88 88),Z4936,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z2095,Z5974,Z2095,Z2095⟩,⟨(R Z2836 u87 87),(R Z7354 u16 16),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R Z271 u38 38),(R Z4124 u78 78),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u24 (R u23 Z1211 23) 24),(R Z5150 u78 78),(R u24 (R u23 Z1211 23) 24),(R u24 (R u23 Z1211 23) 24)⟩,⟨(R u107 Z2272 107),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u107 Z3037 107),Z7741,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z460,Z4582,Z460,Z460⟩,⟨Z1535,Z5293,Z1535,Z1535⟩,⟨(R Z2484 u128 128),Z6694,(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3321⟩,⟨⟨(R Z746 u16 16),(R Z4767 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1840,Z5775,Z1840,Z1840⟩,⟨(R u84 Z2661 84),(R (R Z7000 u64 64) u128 128),(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3886,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1099 24),Z5020,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z2177,(R Z6066 u94 94),Z2177,Z2177⟩,⟨Z2878,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨Z322,(R Z4176 u78 78),Z322,Z322⟩,⟨(R u90 Z1348 90),(R (R (R Z5168 u38 38) u78 78) u102 102),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u45 Z2310 45),Z6382,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3101 u128 128),(R (R (R Z7796 u64 64) u94 94) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R (R Z4636 u38 38) u102 102),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R u23 Z1592 23),(R (R Z5465 u38 38) u102 102),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u113 Z2518 113),(R Z6766 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3378⟩,⟨⟨Z809,Z4812,Z809,Z809⟩,⟨Z1884,(R (R Z5794 u38 38) u102 102),Z1884,Z1884⟩,⟨(R u49 Z2688 49),(R (R Z7036 u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3762,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4897,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2038,(R (R Z5831 u38 38) u102 102),Z2038,Z2038⟩,⟨Z2771,(R (R Z7171 u64 64) u128 128),Z2771,Z2771⟩⟩,⟨⟨(R u84 Z179 84),Z4034,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1140,Z5047,Z1140,Z1140⟩,⟨(R u107 Z2227 107),Z6158,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z2968 u26 26),(R (R (R Z7460 u64 64) u94 94) u128 128),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u24 Z365 24),Z4333,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u27 Z1386 27),(R Z5191 u78 78),(R u27 Z1386 27),(R u27 Z1386 27)⟩,⟨(R u45 Z2332 45),(R (R Z6565 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3176,(R (R Z7851 u64 64) u128 128),Z3176,Z3176⟩⟩,⟨⟨Z604,Z4714,Z604,Z604⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5497,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2554 113),(R (R Z6880 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3823,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z972 84),(R Z4918 u78 78),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z2068,Z5865,Z2068,Z2068⟩,⟨(R u23 Z2802 23),(R Z7312 u16 16),(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4092 u38 38) u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u23 Z1159 23),(R Z5070 u78 78),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u43 Z2244 43),(R (R Z6232 u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u90 Z2991 90),Z7612,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R Z403 u88 88),(R (R Z4560 u38 38) u102 102),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u84 Z1459 84),Z5276,(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6650 u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u109 Z657 109),Z4749,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1784,(R (R Z5761 u38 38) u102 102),Z1784,Z1784⟩,⟨(R u113 Z2614 113),(R Z6937 u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3559⟩⟩,⟨⟨⟨Z87,Z3868,Z87,Z87⟩,⟨(R (R u84 Z1040 84) u88 88),Z4960,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨(R Z2099 u102 102),Z5997,(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨Z2840,(R (R Z7363 u16 16) u94 94),Z2840,Z2840⟩⟩,⟨⟨Z285,(R Z4132 u78 78),Z285,Z285⟩,⟨(R u24 (R Z1227 u20 20) 24),(R Z5155 u78 78),(R u24 (R Z1227 u20 20) 24),(R u24 (R Z1227 u20 20) 24)⟩,⟨(R u107 Z2276 107),(R Z6316 u94 94),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3056,(R (R Z7753 u64 64) u128 128),Z3056,Z3056⟩⟩,⟨⟨Z477,Z4588,Z477,Z477⟩,⟨(R (R Z1544 u26 26) u29 29),Z5300,(R (R Z1544 u26 26) u29 29),(R (R Z1544 u26 26) u29 29)⟩,⟨(R u113 Z2506 113),(R (R Z6706 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3326⟩,⟨⟨Z750,Z4779,Z750,Z750⟩,⟨Z1847,Z5781,Z1847,Z1847⟩,⟨Z2665,(R Z7007 u94 94),Z2665,Z2665⟩,Z3618⟩⟩,⟨⟨⟨Z146,Z3976,Z146,Z146⟩,⟨Z1103,Z5026,Z1103,Z1103⟩,⟨Z2201,(R (R Z6098 u64 64) u128 128),Z2201,Z2201⟩,⟨(R (R Z2890 u88 88) u128 128),(R (R (R Z7391 u16 16) u64 64) u128 128),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨Z333,Z4193,Z333,Z333⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z5173 u78 78),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u109 Z2314 109),Z6394,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3105,Z7803,Z3105,Z3105⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4646 u38 38) u102 102),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u93 Z1614 93),Z5477,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨Z2522,Z6780,Z2522,Z2522⟩,Z3403⟩,⟨⟨Z813,Z4864,Z813,Z813⟩,⟨Z1888,Z5809,Z1888,Z1888⟩,⟨(R u113 Z2712 113),(R Z7062 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3771,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z905 u20 20) u26 26),Z4901,(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,⟨Z2046,(R (R Z5835 u38 38) u102 102),Z2046,Z2046⟩,⟨(R Z2781 u102 102),Z7221,(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨(R u84 Z184 84),Z4044,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z1146 u94 94),Z5051,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u107 Z2232 107),Z6174,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u90 Z2976 90),(R Z7492 u94 94),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z380,Z4348,Z380,Z380⟩,⟨(R u27 Z1423 27),Z5216,(R u27 Z1423 27),(R u27 Z1423 27)⟩,⟨(R u45 Z2339 45),(R Z6574 u94 94),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R Z3182 u64 64)⟩,⟨⟨Z612,Z4722,Z612,Z612⟩,⟨Z1731,Z5501,Z1731,Z1731⟩,⟨(R u113 Z2558 113),Z6895,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3842,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1019 84),Z4927,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z2081,Z5869,Z2081,Z2081⟩,⟨Z2816,(R Z7324 u16 16),Z2816,Z2816⟩⟩,⟨⟨(R u65 Z237 65),Z4107,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u23 Z1164 23),(R (R (R Z5094 u38 38) u78 78) u102 102),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u43 Z2248 43),(R (R Z6258 u16 16) u94 94),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u43 Z3005 43),(R (R Z7622 u64 64) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u1 Z420 1),Z4570,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R u93 Z1513 93) u94 94),Z5282,(R (R u93 Z1513 93) u94 94),(R (R u93 Z1513 93) u94 94)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6674,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3255⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4758 u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1807,(R (R Z5765 u38 38) u102 102),Z1807,Z1807⟩,⟨Z2628,(R (R Z6945 u64 64) u128 128),Z2628,Z2628⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3876,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1076 93),Z4964,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6032,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u24 Z2847 24),(R (R Z7367 u16 16) u94 94),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R Z4156 u78 78),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R u93 (R u90 Z1287 90) 93),(R Z5160 u78 78),(R u93 (R u90 Z1287 90) 93),(R u93 (R u90 Z1287 90) 93)⟩,⟨(R u45 Z2298 45),Z6338,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3075 u64 64),(R Z7778 u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z489,Z4618,Z489,Z489⟩,⟨(R u27 Z1578 27),Z5305,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u113 Z2510 113),(R Z6715 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3352⟩,⟨⟨Z756,Z4783,Z756,Z756⟩,⟨Z1856,Z5785,Z1856,Z1856⟩,⟨(R u84 Z2670 84),Z7018,(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3639⟩⟩,⟨⟨⟨Z159,Z3984,Z159,Z159⟩,⟨(R u24 Z1107 24),(R (R Z5030 u38 38) u102 102),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2205,(R Z6108 u16 16),Z2205,Z2205⟩,⟨(R u49 Z2902 49),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z347 u87 87),Z4214,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R (R u90 Z1359 90) u94 94),(R Z5177 u78 78),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u109 Z2319 109),Z6424,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u45 Z3117 45),Z7820,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u107 Z556 107),Z4684,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u24 Z1630 24),(R (R Z5481 u38 38) u102 102),(R u24 Z1630 24),(R u24 Z1630 24)⟩,⟨(R u49 Z2526 49),(R (R Z6817 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3432⟩,⟨⟨Z823,(R (R Z4868 u38 38) u102 102),Z823,Z823⟩,⟨(R Z1939 u102 102),(R (R Z5818 u38 38) u102 102),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u113 Z2719 113),(R (R Z7081 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3735,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z829 u78 78),(R (R Z4879 u38 38) u102 102),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z2018,(R (R Z5824 u38 38) u102 102),Z2018,Z2018⟩,⟨Z2736,(R (R Z7136 u64 64) u128 128),Z2736,Z2736⟩⟩,⟨⟨(R Z167 u20 20),Z4010,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1112,(R (R Z5035 u38 38) u102 102),Z1112,Z1112⟩,⟨(R u43 Z2217 43),Z6126,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2942,Z7419,Z2942,Z2942⟩⟩,⟨⟨(R Z352 u87 87),Z4237,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u27 Z1374 27),(R Z5184 u78 78),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u109 Z2324 109),Z6518,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7839 u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z588 u16 16),Z4698,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R (R Z1673 u88 88) u94 94) u128 128),(R (R Z5486 u38 38) u102 102),(R (R (R Z1673 u88 88) u94 94) u128 128),(R (R (R Z1673 u88 88) u94 94) u128 128)⟩,⟨(R u49 Z2531 49),(R Z6851 u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3799,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z922 84),(R Z4911 u78 78),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z2055,Z5853,Z2055,Z2055⟩,⟨(R Z2786 u102 102),(R (R Z7291 u64 64) u128 128),(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨Z194,Z4061,Z194,Z194⟩,⟨(R u24 (R u23 Z1152 23) 24),Z5056,(R u24 (R u23 Z1152 23) 24),(R u24 (R u23 Z1152 23) 24)⟩,⟨(R u107 Z2237 107),Z6202,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2984,(R Z7588 u94 94),Z2984,Z2984⟩⟩,⟨⟨Z388,Z4357,Z388,Z388⟩,⟨(R u90 Z1452 90),Z5221,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6594 u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R (R Z3206 u94 94) u128 128)⟩,⟨⟨Z617,Z4734,Z617,Z617⟩,⟨Z1772,Z5506,Z1772,Z1772⟩,⟨(R u49 Z2591 49),(R Z6919 u16 16),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3859,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1030 84),Z4933,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z2092,Z5960,Z2092,Z2092⟩,⟨Z2830,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2830,Z2830⟩⟩,⟨⟨Z261,Z4116,Z261,Z261⟩,⟨(R u24 (R u23 Z1205 23) 24),(R Z5100 u78 78),(R u24 (R u23 Z1205 23) 24),(R u24 (R u23 Z1205 23) 24)⟩,⟨(R u107 Z2269 107),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u107 Z3028 107),(R (R Z7632 u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u65 Z446 65),Z4576,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1518 93),(R (R Z5289 u38 38) u102 102),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨Z2479,(R (R Z6686 u64 64) u128 128),Z2479,Z2479⟩,Z3263⟩,⟨⟨(R Z695 u16 16),(R Z4764 u78 78),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u107 Z1828 107),Z5772,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2651 u20 20),(R (R Z6970 u64 64) u128 128),(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3601⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3883,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1096 24),Z5017,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z2155,Z6046,Z2155,Z2155⟩,⟨Z2867,(R Z7379 u16 16),Z2867,Z2867⟩⟩,⟨⟨Z309,(R Z4169 u78 78),Z309,Z309⟩,⟨(R u90 Z1341 90),(R (R (R Z5165 u38 38) u78 78) u102 102),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u45 Z2307 45),Z6362,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3093,(R Z7792 u94 94),Z3093,Z3093⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4627 u38 38) u102 102),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u27 (R u23 Z1589 23) 27),Z5310,(R u27 (R u23 Z1589 23) 27),(R u27 (R u23 Z1589 23) 27)⟩,⟨(R u113 Z2515 113),(R (R Z6730 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3373⟩,⟨⟨Z775,Z4809,Z775,Z775⟩,⟨Z1876,(R (R Z5790 u38 38) u102 102),Z1876,Z1876⟩,⟨Z2675,(R (R Z7030 u64 64) u128 128),Z2675,Z2675⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3759,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4886,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z2025,(R (R Z5828 u38 38) u102 102),Z2025,Z2025⟩,⟨Z2762,(R (R Z7151 u64 64) u128 128),Z2762,Z2762⟩⟩,⟨⟨Z176,Z4030,Z176,Z176⟩,⟨Z1127,Z5042,Z1127,Z1127⟩,⟨(R u43 Z2224 43),(R Z6134 u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2958,(R Z7456 u94 94),Z2958,Z2958⟩⟩,⟨⟨(R u24 Z359 24),Z4246,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u27 Z1383 27),(R Z5188 u78 78),(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u109 Z2328 109),Z6542,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7843,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z596,Z4703,Z596,Z596⟩,⟨(R (R (R Z1677 u88 88) u94 94) u128 128),Z5494,(R (R (R Z1677 u88 88) u94 94) u128 128),(R (R (R Z1677 u88 88) u94 94) u128 128)⟩,⟨(R u113 Z2551 113),(R (R Z6862 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3813,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u90 Z927 90),(R Z4915 u78 78),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z2059,Z5859,Z2059,Z2059⟩,⟨Z2795,(R Z7302 u16 16),Z2795,Z2795⟩⟩,⟨⟨(R u65 Z221 65),Z4082,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 (R u23 Z1156 23) 24),(R Z5066 u78 78),(R u24 (R u23 Z1156 23) 24),(R u24 (R u23 Z1156 23) 24)⟩,⟨(R u107 Z2241 107),Z6222,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u90 Z2988 90),(R Z7601 u94 94),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z397,Z4554,Z397,Z397⟩,⟨(R u84 Z1456 84),Z5273,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6626 u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R (R Z3210 u94 94) u128 128)⟩,⟨⟨(R u45 Z627 45),Z4746,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R Z1780 u102 102),Z5757,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2605 113),(R Z6928 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3863,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u84 Z1037 84) u88 88),Z4957,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R Z2096 u102 102),Z5976,(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨(R Z2837 u87 87),(R Z7358 u16 16),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4129 u78 78),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u24 Z1215 24),(R Z5152 u78 78),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u107 Z2273 107),Z6294,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u107 Z3042 107),Z7742,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z463,Z4583,Z463,Z463⟩,⟨Z1539,Z5294,Z1539,Z1539⟩,⟨(R Z2485 u128 128),Z6696,(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3323⟩,⟨⟨(R Z747 u16 16),Z4769,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1841,Z5777,Z1841,Z1841⟩,⟨Z2662,(R Z7002 u94 94),Z2662,Z2662⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3942 u38 38) u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1100,Z5023,Z1100,Z1100⟩,⟨Z2178,(R Z6068 u94 94),Z2178,Z2178⟩,⟨(R Z2887 u128 128),(R Z7388 u16 16),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z328,(R Z4180 u78 78),Z328,Z328⟩,⟨(R u90 Z1349 90),(R (R (R Z5169 u38 38) u78 78) u102 102),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u45 Z2311 45),Z6386,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3102,Z7797,Z3102,Z3102⟩⟩,⟨⟨(R u43 (R u27 Z528 27) 43),(R (R Z4640 u38 38) u102 102),(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,⟨(R u93 Z1601 93),(R (R Z5473 u38 38) u102 102),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u113 Z2519 113),(R Z6769 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3380⟩,⟨⟨Z810,(R (R Z4860 u38 38) u102 102),Z810,Z810⟩,⟨Z1885,(R (R Z5795 u38 38) u102 102),Z1885,Z1885⟩,⟨(R u49 Z2692 49),(R (R Z7052 u64 64) u128 128),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3763,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4898,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2041,(R (R Z5832 u38 38) u102 102),Z2041,Z2041⟩,⟨Z2773,(R (R Z7172 u64 64) u128 128),Z2773,Z2773⟩⟩,⟨⟨Z180,Z4036,Z180,Z180⟩,⟨(R (R Z1142 u88 88) u94 94),Z5048,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R u107 Z2228 107),Z6160,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z2971 u26 26),(R (R Z7467 u64 64) u128 128),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z366,(R (R Z4338 u38 38) u102 102),Z366,Z366⟩,⟨Z1413,(R Z5192 u78 78),Z1413,Z1413⟩,⟨(R u45 Z2333 45),(R (R Z6566 u64 64) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3179 u64 64),(R (R Z7852 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z608,Z4716,Z608,Z608⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5498,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2555 113),(R (R Z6882 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3830,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z988 u87 87) u91 91),(R Z4919 u78 78),(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨Z2069,Z5866,Z2069,Z2069⟩,⟨(R u23 Z2805 23),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨(R u65 Z231 65),Z4100,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u23 Z1160 23),(R Z5071 u78 78),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u43 Z2245 43),(R Z6240 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u90 Z2992 90),Z7613,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R Z404 u88 88),Z4562,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u93 Z1503 93),Z5278,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨Z2435,Z6660,Z2435,Z2435⟩,(R Z3235 u64 64)⟩,⟨⟨(R u109 Z659 109),Z4750,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u43 Z1789 43),(R (R Z5762 u38 38) u102 102),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2616 113),Z6939,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3560⟩⟩,⟨⟨⟨Z88,Z3873,Z88,Z88⟩,⟨(R (R u84 Z1041 84) u88 88),Z4961,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z2100,Z6016,Z2100,Z2100⟩,⟨Z2841,(R (R Z7364 u16 16) u94 94),Z2841,Z2841⟩⟩,⟨⟨(R Z294 u78 78),(R Z4149 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1254,(R Z5156 u78 78),Z1254,Z1254⟩,⟨(R u107 Z2277 107),Z6318,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3061,(R (R (R Z7775 u64 64) u94 94) u128 128),Z3061,Z3061⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4592 u38 38) u102 102),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R Z1545 u26 26),Z5301,(R Z1545 u26 26),(R Z1545 u26 26)⟩,⟨(R u113 Z2507 113),(R (R Z6708 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3327⟩,⟨⟨Z752,Z4780,Z752,Z752⟩,⟨Z1849,Z5782,Z1849,Z1849⟩,⟨Z2666,(R (R (R Z7008 u64 64) u94 94) u128 128),Z2666,Z2666⟩,Z3619⟩⟩,⟨⟨⟨Z150,(R Z3978 u78 78),Z150,Z150⟩,⟨Z1104,Z5027,Z1104,Z1104⟩,⟨Z2202,(R (R Z6100 u64 64) u128 128),Z2202,Z2202⟩,⟨(R (R Z2891 u88 88) u128 128),(R Z7392 u16 16),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨Z335,Z4194,Z335,Z335⟩,⟨(R (R u90 Z1356 90) u94 94),(R Z5174 u78 78),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u109 Z2315 109),(R (R Z6398 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 Z3108 45),(R (R Z7807 u64 64) u128 128),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4648 u38 38) u102 102),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R Z1623 u87 87) u91 91),Z5478,(R (R Z1623 u87 87) u91 91),(R (R Z1623 u87 87) u91 91)⟩,⟨(R u49 Z2523 49),Z6811,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3412⟩,⟨⟨Z820,Z4865,Z820,Z820⟩,⟨Z1889,Z5813,Z1889,Z1889⟩,⟨(R u113 Z2713 113),(R Z7064 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3773,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z906 u20 20),Z4902,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z2047,(R (R Z5836 u38 38) u102 102),Z2047,Z2047⟩,⟨Z2782,(R (R Z7256 u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨Z185,Z4048,Z185,Z185⟩,⟨(R (R Z1147 u88 88) u94 94),Z5052,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R u107 Z2233 107),Z6178,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2978,(R (R Z7500 u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨Z381,Z4349,Z381,Z381⟩,⟨Z1432,Z5217,Z1432,Z1432⟩,⟨(R u109 Z2356 109),(R Z6582 u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z3184 u64 64)⟩,⟨⟨Z613,Z4723,Z613,Z613⟩,⟨(R Z1754 u38 38),Z5502,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨Z2574,(R (R Z6900 u64 64) u128 128),Z2574,Z2574⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3843,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1023 84),Z4928,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z2082,Z5870,Z2082,Z2082⟩,⟨Z2818,(R Z7325 u16 16),Z2818,Z2818⟩⟩,⟨⟨(R u65 Z239 65),Z4108,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u23 Z1165 23),(R Z5096 u78 78),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R u43 Z2249 43),(R (R Z6260 u16 16) u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u43 (R u27 Z3009 27) 43),Z7623,(R u43 (R u27 Z3009 27) 43),(R u43 (R u27 Z3009 27) 43)⟩⟩,⟨⟨(R u1 Z423 1),Z4572,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R (R u93 Z1514 93) u94 94),Z5283,(R (R u93 Z1514 93) u94 94),(R (R u93 Z1514 93) u94 94)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6676,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R Z3258 u128 128)⟩,⟨⟨Z688,(R Z4759 u78 78),Z688,Z688⟩,⟨(R u107 Z1815 107),(R (R Z5766 u38 38) u102 102),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2633,(R (R Z6958 u64 64) u128 128),Z2633,Z2633⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3878,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1077 93),Z4965,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6038 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u24 Z2850 24),(R (R (R (R Z7369 u16 16) u64 64) u94 94) u128 128),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R (R Z4158 u38 38) u78 78) u102 102),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u93 Z1299 93),(R Z5161 u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2299 45),(R (R Z6346 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3076,(R (R (R Z7781 u64 64) u94 94) u128 128),Z3076,Z3076⟩⟩,⟨⟨(R u90 Z495 90),Z4620,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u27 Z1579 27),Z5306,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u113 Z2511 113),Z6718,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3353⟩,⟨⟨Z758,Z4804,Z758,Z758⟩,⟨Z1858,Z5786,Z1858,Z1858⟩,⟨Z2671,(R (R Z7021 u64 64) u128 128),Z2671,Z2671⟩,Z3641⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3989,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u24 Z1108 24),(R (R Z5031 u38 38) u102 102),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2206,Z6110,Z2206,Z2206⟩,⟨Z2916,(R (R Z7410 u64 64) u128 128),Z2916,Z2916⟩⟩,⟨⟨Z348,Z4216,Z348,Z348⟩,⟨(R u27 Z1361 27),(R Z5178 u78 78),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u109 Z2320 109),Z6440,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u45 Z3119 45),(R (R Z7831 u64 64) u128 128),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R Z559 u91 91),Z4688,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u24 Z1636 24),(R (R Z5482 u38 38) u102 102),(R u24 Z1636 24),(R u24 Z1636 24)⟩,⟨(R u49 Z2527 49),Z6840,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3433⟩,⟨⟨(R Z824 u78 78),Z4872,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1996,(R (R Z5819 u38 38) u102 102),Z1996,Z1996⟩,⟨(R u113 Z2720 113),(R Z7086 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3737,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4880 u38 38) u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z2020,(R (R Z5825 u38 38) u102 102),Z2020,Z2020⟩,⟨Z2745,(R Z7137 u94 94),Z2745,Z2745⟩⟩,⟨⟨Z172,Z4012,Z172,Z172⟩,⟨Z1113,Z5036,Z1113,Z1113⟩,⟨(R u43 Z2221 43),Z6128,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2946,(R (R Z7422 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z353,Z4239,Z353,Z353⟩,⟨(R u27 Z1375 27),(R Z5185 u78 78),(R u27 Z1375 27),(R u27 Z1375 27)⟩,⟨(R u109 Z2325 109),(R (R Z6530 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 Z3143 109),Z7840,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z589,Z4700,Z589,Z589⟩,⟨(R (R Z1674 u94 94) u128 128),(R (R Z5487 u38 38) u102 102),(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,⟨(R u49 Z2532 49),(R (R (R Z6855 u64 64) u94 94) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3800,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u90 (R u84 Z923 84) 90),(R Z4912 u78 78),(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨Z2056,Z5854,Z2056,Z2056⟩,⟨Z2787,(R (R Z7298 u16 16) u94 94),Z2787,Z2787⟩⟩,⟨⟨(R u1 Z195 1),Z4062,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 (R u23 Z1153 23) 24),(R Z5058 u78 78),(R u24 (R u23 Z1153 23) 24),(R u24 (R u23 Z1153 23) 24)⟩,⟨(R u107 Z2238 107),Z6214,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u90 Z2985 90),(R Z7597 u94 94),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨Z390,Z4359,Z390,Z390⟩,⟨(R u90 (R u84 Z1453 84) 90),(R (R Z5269 u38 38) u102 102),(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R (R Z6598 u64 64) u94 94) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R (R Z3207 u94 94) u128 128)⟩,⟨⟨Z618,Z4736,Z618,Z618⟩,⟨Z1777,Z5507,Z1777,Z1777⟩,⟨(R u113 Z2602 113),(R Z6922 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3860,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1031 84),Z4934,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z2093,(R Z5966 u16 16),Z2093,Z2093⟩,⟨Z2834,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2834,Z2834⟩⟩,⟨⟨Z268,Z4118,Z268,Z268⟩,⟨(R u24 (R u23 Z1209 23) 24),(R Z5101 u78 78),(R u24 (R u23 Z1209 23) 24),(R u24 (R u23 Z1209 23) 24)⟩,⟨(R u107 Z2270 107),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u107 Z3031 107),(R (R (R Z7704 u64 64) u94 94) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z455,Z4578,Z455,Z455⟩,⟨Z1533,(R (R Z5290 u38 38) u102 102),Z1533,Z1533⟩,⟨(R Z2482 u128 128),Z6690,(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3317⟩,⟨⟨(R Z697 u16 16),(R Z4765 u78 78),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1833,Z5773,Z1833,Z1833⟩,⟨Z2659,(R (R Z6991 u64 64) u128 128),Z2659,Z2659⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3884,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1097 24),Z5018,(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨Z2175,Z6048,Z2175,Z2175⟩,⟨Z2869,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨(R u23 Z310 23),(R Z4172 u78 78),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u90 Z1342 90),(R (R (R Z5166 u38 38) u78 78) u102 102),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u45 Z2308 45),(R Z6366 u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3099 u128 128),(R (R (R Z7793 u64 64) u94 94) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z512,(R (R Z4628 u38 38) u102 102),Z512,Z512⟩,⟨(R u27 (R u23 Z1590 23) 27),Z5311,(R u27 (R u23 Z1590 23) 27),(R u27 (R u23 Z1590 23) 27)⟩,⟨(R u113 Z2516 113),(R Z6732 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3375⟩,⟨⟨Z776,Z4810,Z776,Z776⟩,⟨Z1879,(R (R Z5791 u38 38) u102 102),Z1879,Z1879⟩,⟨(R u49 Z2682 49),Z7032,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3760,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4894,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2026,(R (R Z5829 u38 38) u102 102),Z2026,Z2026⟩,⟨Z2764,Z7160,Z2764,Z2764⟩⟩,⟨⟨(R u84 Z177 84),Z4032,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1128,Z5044,Z1128,Z1128⟩,⟨(R u43 Z2225 43),Z6138,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2960,(R Z7457 u94 94),Z2960,Z2960⟩⟩,⟨⟨Z360,Z4248,Z360,Z360⟩,⟨(R u27 Z1384 27),(R Z5189 u78 78),(R u27 Z1384 27),(R u27 Z1384 27)⟩,⟨Z2329,Z6558,Z2329,Z2329⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7845 u64 64) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z597,Z4704,Z597,Z597⟩,⟨Z1678,Z5495,Z1678,Z1678⟩,⟨(R u113 Z2552 113),Z6865,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3816,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z936,(R Z4916 u78 78),Z936,Z936⟩,⟨Z2066,Z5863,Z2066,Z2066⟩,⟨(R u23 Z2796 23),(R Z7303 u16 16),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R u65 Z225 65),Z4084,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u24 (R u23 Z1157 23) 24),(R Z5068 u78 78),(R u24 (R u23 Z1157 23) 24),(R u24 (R u23 Z1157 23) 24)⟩,⟨Z2242,Z6226,Z2242,Z2242⟩,⟨Z2989,(R (R (R Z7604 u64 64) u94 94) u128 128),Z2989,Z2989⟩⟩,⟨⟨(R Z400 u88 88),Z4556,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u84 Z1457 84),Z5274,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6638,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3211⟩,⟨⟨(R u45 Z631 45),Z4747,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1781,Z5758,Z1781,Z1781⟩,⟨(R u113 Z2612 113),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3864,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u84 Z1038 84) u88 88),(R (R Z4958 u38 38) u102 102),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨(R Z2097 u102 102),Z5980,(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨(R Z2838 u87 87),(R (R (R Z7361 u16 16) u64 64) u128 128),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R Z273 u38 38),(R Z4130 u78 78),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u24 Z1217 24),(R Z5153 u78 78),(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨(R u107 Z2274 107),Z6300,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R Z3047 u91 91),Z7744,(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨Z466,Z4584,Z466,Z466⟩,⟨(R (R Z1540 u26 26) u29 29),Z5296,(R (R Z1540 u26 26) u29 29),(R (R Z1540 u26 26) u29 29)⟩,⟨(R Z2486 u128 128),(R (R Z6698 u64 64) u128 128),(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3324⟩,⟨⟨(R Z748 u16 16),Z4774,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1843,Z5778,Z1843,Z1843⟩,⟨(R u84 Z2663 84),(R Z7004 u94 94),(R u84 Z2663 84),(R u84 Z2663 84)⟩,Z3615⟩⟩,⟨⟨⟨Z139,Z3973,Z139,Z139⟩,⟨Z1101,Z5024,Z1101,Z1101⟩,⟨Z2196,Z6086,Z2196,Z2196⟩,⟨(R (R Z2888 u88 88) u128 128),(R Z7389 u16 16),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨Z330,(R Z4184 u78 78),Z330,Z330⟩,⟨(R u90 Z1353 90),(R (R (R Z5170 u38 38) u78 78) u102 102),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u45 Z2312 45),Z6390,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3103 u128 128),Z7798,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R (R Z4642 u38 38) u102 102),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u93 Z1602 93),Z5475,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u113 Z2520 113),(R Z6775 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3382⟩,⟨⟨Z811,Z4861,Z811,Z811⟩,⟨Z1886,Z5802,Z1886,Z1886⟩,⟨(R u49 Z2693 49),(R Z7055 u16 16),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3764,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z883,Z4899,Z883,Z883⟩,⟨Z2043,(R (R Z5833 u38 38) u102 102),Z2043,Z2043⟩,⟨Z2775,(R Z7186 u16 16),Z2775,Z2775⟩⟩,⟨⟨(R u84 Z181 84),Z4041,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R Z1143 u88 88) u94 94),Z5049,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R u107 Z2229 107),(R (R Z6166 u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2973,(R (R Z7478 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨(R u24 Z369 24),(R (R Z4340 u38 38) u102 102),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u27 Z1419 27),Z5213,(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u45 Z2335 45),(R (R Z6568 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3180 u64 64)⟩,⟨⟨Z609,Z4720,Z609,Z609⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5499,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2556 113),(R (R Z6883 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3833,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1017 84),(R Z4920 u78 78),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z2075 u38 38),Z5867,(R Z2075 u38 38),(R Z2075 u38 38)⟩,⟨(R u23 Z2807 23),(R Z7322 u16 16),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R u65 Z232 65),Z4104,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u23 Z1161 23),(R Z5072 u78 78),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u43 Z2246 43),(R Z6244 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2993,(R (R Z7617 u64 64) u128 128),Z2993,Z2993⟩⟩,⟨⟨(R Z405 u88 88),Z4566,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u93 Z1506 93),Z5279,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R Z2456 u64 64),Z6664,(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4751 u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u43 Z1792 43),(R (R Z5763 u38 38) u102 102),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2617 113),Z6942,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3561⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3874,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1042,Z4962,Z1042,Z1042⟩,⟨(R Z2101 u102 102),Z6020,(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨Z2843,(R (R Z7365 u16 16) u94 94),Z2843,Z2843⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z4152 u78 78),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R (R Z1279 u26 26) u29 29),(R (R (R Z5157 u38 38) u78 78) u102 102),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨(R u107 Z2278 107),Z6334,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3067,(R Z7776 u94 94),Z3067,Z3067⟩⟩,⟨⟨(R Z484 u26 26),Z4600,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1572,Z5303,Z1572,Z1572⟩,⟨(R u113 Z2508 113),(R (R Z6710 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3328⟩,⟨⟨Z753,Z4781,Z753,Z753⟩,⟨Z1850,Z5783,Z1850,Z1850⟩,⟨(R u84 Z2667 84),(R (R Z7015 u64 64) u128 128),(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3620⟩⟩,⟨⟨⟨Z152,(R Z3980 u78 78),Z152,Z152⟩,⟨Z1105,Z5028,Z1105,Z1105⟩,⟨Z2203,Z6102,Z2203,Z2203⟩,⟨(R (R Z2892 u88 88) u128 128),(R (R (R Z7394 u16 16) u64 64) u128 128),(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨Z341,Z4195,Z341,Z341⟩,⟨(R u90 Z1357 90),(R Z5175 u78 78),(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨(R u109 Z2316 109),(R (R Z6400 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 Z3111 45),(R (R Z7811 u64 64) u128 128),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u107 Z547 107),Z4676,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1625,Z5479,Z1625,Z1625⟩,⟨(R u49 Z2524 49),Z6812,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3417⟩,⟨⟨Z821,Z4866,Z821,Z821⟩,⟨(R u109 Z1930 109),Z5815,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2714 113),(R Z7065 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3774,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z907 u20 20) u26 26),Z4903,(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨Z2048,(R (R Z5837 u38 38) u102 102),Z2048,Z2048⟩,⟨(R Z2783 u102 102),(R Z7261 u94 94),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R u84 Z186 84),(R Z4052 u78 78),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u24 (R u23 Z1149 23) 24),Z5053,(R u24 (R u23 Z1149 23) 24),(R u24 (R u23 Z1149 23) 24)⟩,⟨(R u107 Z2234 107),Z6184,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u90 Z2979 90),(R Z7531 u94 94),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨Z383,Z4350,Z383,Z383⟩,⟨(R (R Z1439 u20 20) u26 26),Z5218,(R (R Z1439 u20 20) u26 26),(R (R Z1439 u20 20) u26 26)⟩,⟨(R u109 Z2358 109),(R Z6586 u94 94),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3189⟩,⟨⟨Z614,Z4730,Z614,Z614⟩,⟨Z1755,Z5503,Z1755,Z1755⟩,⟨(R u49 Z2576 49),Z6902,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3845,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1024 84),(R (R Z4929 u38 38) u102 102),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z2083,Z5871,Z2083,Z2083⟩,⟨Z2819,(R Z7326 u16 16),Z2819,Z2819⟩⟩,⟨⟨Z244,Z4110,Z244,Z244⟩,⟨(R u23 Z1167 23),(R Z5097 u78 78),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u43 Z2250 43),(R Z6264 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u43 Z3011 43),(R (R Z7626 u64 64) u128 128),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z429,Z4573,Z429,Z429⟩,⟨(R (R u93 Z1515 93) u94 94),(R (R Z5286 u38 38) u102 102),(R (R u93 Z1515 93) u94 94),(R (R u93 Z1515 93) u94 94)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6678,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R Z3260 u128 128)⟩,⟨⟨(R Z692 u16 16),(R (R (R Z4760 u38 38) u78 78) u102 102),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u107 Z1818 107),(R (R Z5767 u38 38) u102 102),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2639,(R Z6962 u94 94),Z2639,Z2639⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3880,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1088 93),(R (R Z5013 u38 38) u102 102),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6040 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u24 Z2853 24),(R Z7372 u16 16),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),(R (R (R Z4160 u38 38) u78 78) u102 102),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨(R u90 Z1335 90),(R Z5162 u78 78),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u45 Z2300 45),(R (R Z6348 u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3077 u64 64),(R Z7782 u94 94),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u90 Z499 90),(R (R Z4624 u38 38) u102 102),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u23 Z1580 23),Z5307,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u113 Z2512 113),(R Z6722 u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3357⟩,⟨⟨Z772,(R (R Z4805 u38 38) u102 102),Z772,Z772⟩,⟨Z1862,Z5787,Z1862,Z1862⟩,⟨(R u84 Z2672 84),Z7022,(R u84 Z2672 84),(R u84 Z2672 84)⟩,Z3649⟩⟩,⟨⟨⟨Z163,Z3990,Z163,Z163⟩,⟨(R u24 Z1109 24),(R (R Z5032 u38 38) u102 102),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u43 Z2212 43),Z6114,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u113 Z2921 113),(R Z7414 u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z349 u87 87),(R (R Z4222 u38 38) u102 102),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u27 Z1362 27),(R Z5179 u78 78),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u109 Z2321 109),Z6444,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 Z3134 109),Z7833,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z565,Z4692,Z565,Z565⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z5483 u38 38) u102 102),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2528 49),(R (R Z6847 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3434⟩,⟨⟨(R Z825 u78 78),(R (R Z4876 u38 38) u102 102),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z2006,(R (R Z5821 u38 38) u102 102),Z2006,Z2006⟩,⟨(R u113 Z2726 113),(R Z7098 u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3719⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34810 ok34810)
