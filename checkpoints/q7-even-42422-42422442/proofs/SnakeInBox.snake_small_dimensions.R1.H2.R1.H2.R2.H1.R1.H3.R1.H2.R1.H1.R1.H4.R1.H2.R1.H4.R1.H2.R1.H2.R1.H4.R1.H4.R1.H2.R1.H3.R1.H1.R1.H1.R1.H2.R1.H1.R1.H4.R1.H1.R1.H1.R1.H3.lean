import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s30833 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539321) (lf 57349) (lf 57349)) (node (lf 1279072873654468620) (lf 864774695634042904) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 175926223028280) (lf 123157785346106) (lf 175926223028280) (lf 175926223028280)) (node (lf 7047274567) (lf 97867541135396) (lf 7047274567) (lf 7047274567))) (node (node (lf 79791760605869320014209028) (lf 116559171977244) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 127004935774343) (lf 864777994168942620) (lf 127004935774343) (lf 127004935774343)) (node (lf 13758980235) (lf 7822338327135587500096) (lf 13758980235) (lf 13758980235)) (lf 206715971502136)) (node (node (lf 43432789811215) (lf 16912449603) (lf 43432789811215) (lf 43432789811215)) (node (lf 95119165653132) (lf 92369580261406) (lf 95119165653132) (lf 95119165653132)) (node (lf 9003002017000365523092) (lf 14160822320) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3408153)) (node (node (lf 117110136283269) (lf 711647907975233552) (lf 117110136283269) (lf 117110136283269)) (node (lf 1107989974220161190) (lf 6715425583125804515368) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2056347) (lf 765688906225369100) (lf 2056347) (lf 2056347)) (lf 3506497))) (node (node (node (lf 1597587) (lf 112163272884259) (lf 1597587) (lf 1597587)) (node (lf 8191210140627843104918) (lf 7527028270378879615000) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 42336097181701) (lf 138552290541646) (lf 42336097181701) (lf 42336097181701)) (node (lf 7181262891) (lf 11140956198) (lf 7181262891) (lf 7181262891))) (node (node (lf 7379454313395251101828) (lf 810740302842593320) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 57728185999399) (lf 12080021532) (lf 57728185999399) (lf 57728185999399)) (node (lf 14832738445) (lf 855758701561626632) (lf 14832738445) (lf 14832738445)) (lf 14020088513050675347548)) (node (node (lf 9346855575561) (lf 900827140072210486) (lf 9346855575561) (lf 9346855575561)) (node (lf 63225878470707) (lf 100066161770526) (lf 63225878470707) (lf 63225878470707)) (node (lf 2023647) (lf 1826920) (lf 2023647) (lf 2023647)) (lf 3178789)) (node (node (lf 84022336846697872777953286) (lf 92368640737296) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3825639465) (lf 7822257249148155150376) (lf 3825639465) (lf 3825639465)) (node (lf 14832804045) (lf 1098966279539032078) (lf 14832804045) (lf 14832804045)) (lf 3457359))) (node (node (node (lf 10000375941) (lf 1008895936393117712) (lf 10000375941) (lf 10000375941)) (node (lf 1008911880453079184) (lf 116558433779736) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8412670172895966150788) (lf 7822284277342989189172) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443662515) (lf 13153894448) (lf 16443662515) (lf 16443662515))) (node (node (lf 13624270987) (lf 878301994438541356) (lf 13624270987) (lf 13624270987)) (node (lf 92919873962120) (lf 954862082686615580) (lf 92919873962120) (lf 92919873962120)) (node (lf 1843407) (lf 950349691261059092) (lf 1843407) (lf 1843407)) (lf 3162371)) (node (node (lf 10805715085) (lf 900827140743299136) (lf 10805715085) (lf 10805715085)) (node (lf 1482805) (lf 7084369466302363254814) (lf 1482805) (lf 1482805)) (node (lf 729113) (lf 87970057486344) (lf 729113) (lf 729113)) (lf 3506477)) (node (node (lf 10330573028832560988180) (lf 6715425569931664982032) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 138001260109995) (lf 105564659515436) (lf 138001260109995) (lf 138001260109995)) (node (lf 942187) (lf 90170691289124) (lf 942187) (lf 942187)) (lf 3440993))) (node (node (node (lf 10134610055) (lf 918841536568459288) (lf 10134610055) (lf 10134610055)) (node (lf 95119098552453) (lf 7379535382582227583000) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729259970569) (lf 8265006136212335362102) (lf 57729259970569) (lf 57729259970569)) (node (lf 134706483601589) (lf 884840) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 95117487743115) (lf 12885426211) (lf 95117487743115) (lf 95117487743115)) (node (lf 1053944578863022218) (lf 900825483422728220) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1745107) (lf 134151156957267) (lf 1745107) (lf 1745107)) (lf 3326217)) (node (node (lf 15944596496389) (lf 1008922871206674499) (lf 15944596496389) (lf 15944596496389)) (node (lf 99517749035156) (lf 9298059819944828796958) (lf 99517749035156) (lf 99517749035156)) (node (lf 614427) (lf 855758700152291336) (lf 614427) (lf 614427)) (lf 3522871)) (node (node (lf 1269787) (lf 7527136352371890192400) (lf 1269787) (lf 1269787)) (node (lf 4228341791) (lf 116560312827956) (lf 4228341791) (lf 4228341791)) (node (lf 8929278100447367282850) (lf 1310776) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178861)))) (node (node (node (node (lf 1138821) (lf 3391869) (lf 1138821) (lf 1138821)) (node (lf 1288046537603203086) (lf 1008889885857382424) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 12953575585) (lf 113262583201856) (lf 12953575585) (lf 12953575585)) (node (lf 15503777959) (lf 104464611000356) (lf 15503777959) (lf 15503777959))) (node (node (lf 92919001325703) (lf 138551552344092) (lf 92919001325703) (lf 92919001325703)) (node (lf 1035920284480454790) (lf 1134993975837704220) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 42336231399437) (lf 8265096213702441074752) (lf 42336231399437) (lf 42336231399437)) (lf 1024123)) (node (node (lf 87420906365067) (lf 864790095440904244) (lf 87420906365067) (lf 87420906365067)) (node (lf 35737416605737) (lf 7084306415907579953182) (lf 35737416605737) (lf 35737416605737)) (node (lf 679959) (lf 679992) (lf 679959) (lf 679959)) (lf 3375389)) (node (node (lf 954862087049461892) (lf 837748699420655632) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9076653868811560468630) (lf 7822230227550390878248) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321741) (lf 9395634188) (lf 6510321741) (lf 6510321741)) (lf 3195205))) (node (node (node (lf 2483101701) (lf 878288798419763216) (lf 2483101701) (lf 2483101701)) (node (lf 88521357598865) (lf 6641602569237720039448) (lf 88521357598865) (lf 88521357598865)) (node (lf 97926681079912863791333380) (lf 6863008549512073887796) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 68726792478765) (lf 93465736577066) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1138699) (lf 918826688060915747) (lf 1138699) (lf 1138699)) (node (lf 57727649128485) (lf 13422362652) (lf 57727649128485) (lf 57727649128485)) (node (lf 61028197556295) (lf 116007872430092) (lf 61028197556295) (lf 61028197556295)) (lf 1711436585663037532)) (node (node (lf 10035244958226898321416) (lf 1008906383028650038) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 92487031319406406267060242) (lf 112160789856286) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 2023575) (lf 1728622) (lf 2023575) (lf 2023575)) (lf 3326245)) (node (node (lf 12282175639) (lf 94567664025616) (lf 12282175639) (lf 12282175639)) (node (lf 3825541145) (lf 7527136365566029725736) (lf 3825541145) (lf 3825541145)) (node (lf 1843423) (lf 134149948997646) (lf 1843423) (lf 1843423)) (lf 3424597))) (node (node (node (lf 13221666949) (lf 10200834072) (lf 13221666949) (lf 13221666949)) (node (lf 352291) (lf 7084360455804573614104) (lf 352291) (lf 352291)) (node (lf 6912860231) (lf 8265060178308352278580) (lf 6912860231) (lf 6912860231)) (node (lf 8389566579) (lf 11945836594) (lf 8389566579) (lf 8389566579))) (node (node (lf 15944059559947) (lf 12080021539) (lf 15944059559947) (lf 15944059559947)) (node (lf 10994520700901422022666) (lf 864791188308672540) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1679561) (lf 122606553661476) (lf 1679561) (lf 1679561)) (lf 3252619)) (node (node (lf 1543675923) (lf 954870336271843392) (lf 1543675923) (lf 1543675923)) (node (lf 29140480991253) (lf 7084387480700872769566) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101272265) (lf 90169080578056) (lf 15101272265) (lf 15101272265)) (lf 3309873)) (node (node (lf 84122774184073) (lf 7527082309176361648144) (lf 84122774184073) (lf 84122774184073)) (node (lf 1126004372998013082) (lf 116559775957036) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1990885) (lf 90170691780644) (lf 1990885) (lf 1990885)) (lf 3539297))) (node (node (node (lf 13356032135) (lf 107212987154460) (lf 13356032135) (lf 13356032135)) (node (lf 99517413499013) (lf 7822284261949826400280) (lf 99517413499013) (lf 99517413499013)) (node (lf 12101532535098123517960) (lf 8265069186607118663734) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 134705544077493)) (node (node (lf 112709673787525) (lf 13423370312) (lf 112709673787525) (lf 112709673787525)) (node (lf 59926672416811) (lf 1008911876090232860) (lf 59926672416811) (lf 59926672416811)) (node (lf 1744981) (lf 14966620196) (lf 1744981) (lf 1744981)) (lf 3293453)) (node (node (lf 29139004465157) (lf 1135023667417153620) (lf 29139004465157) (lf 29139004465157)) (node (lf 134152566636692) (lf 9298167906335885885470) (lf 134152566636692) (lf 134152566636692)) (node (lf 1810643) (lf 9127690248) (lf 1810643) (lf 1810643)) (lf 3391803)) (node (node (lf 3959660571) (lf 9298059812248247402512) (lf 3959660571) (lf 3959660571)) (node (lf 106115691405471) (lf 105565330604086) (lf 106115691405471) (lf 106115691405471)) (node (lf 7047258181) (lf 13154648132) (lf 7047258181) (lf 7047258181)) (lf 3342701)))) (node (node (node (node (lf 1138823) (lf 3539325) (lf 1138823) (lf 1138823)) (node (lf 10551816850382935736334) (lf 6641539518842936737816) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 581699) (lf 116561655005256) (lf 581699) (lf 581699)) (node (lf 7047258185) (lf 134151425392676) (lf 7047258185) (lf 7047258185))) (node (node (lf 92919001325701) (lf 918841536971112478) (lf 92919001325701) (lf 92919001325701)) (node (lf 26940786663461) (lf 837761893560287260) (lf 26940786663461) (lf 26940786663461)) (node (lf 12249052438445024641036) (lf 9298167931624653324364) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 1007675)) (node (node (lf 113810124955783) (lf 954862082686615587) (lf 113810124955783) (lf 113810124955783)) (node (lf 11215908654132547092496) (lf 9297915704756752678942) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1827033) (lf 122608297689144) (lf 1827033) (lf 1827033)) (lf 3490077)) (node (node (lf 2080579607) (lf 6198817656675055681552) (lf 2080579607) (lf 2080579607)) (node (lf 35737953558553) (lf 7084369471799921393704) (lf 35737953558553) (lf 35737953558553)) (node (lf 8389369941) (lf 104463000387596) (lf 8389369941) (lf 8389369941)) (lf 3424585))) (node (node (node (lf 4630618117) (lf 810727101253836816) (lf 4630618117) (lf 4630618117)) (node (lf 123705863954577) (lf 9297933715856727310360) (lf 123705863954577) (lf 123705863954577)) (node (lf 125908377215173) (lf 7822239241346715402292) (lf 125908377215173) (lf 125908377215173)) (node (lf 13429720636300764741676) (lf 11409391658) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 5033287691) (lf 954855485616971816) (lf 5033287691) (lf 5033287691)) (node (lf 31339370061833) (lf 15033171996) (lf 31339370061833) (lf 31339370061833)) (node (lf 1504245711217672206) (lf 1098994316951322636) (lf 1504245711217672206) (lf 1504245711217672206)) (lf 25636585582)) (node (node (lf 79724190736521) (lf 878307492936286266) (lf 79724190736521) (lf 79724190736521)) (node (lf 102816485367955) (lf 6715425577628246376478) (lf 102816485367955) (lf 102816485367955)) (node (lf 5973385289) (lf 14966177900) (lf 5973385289) (lf 5973385289)) (lf 3260711)) (node (node (lf 12282224791) (lf 98965710602256) (lf 12282224791) (lf 12282224791)) (node (lf 11585104751532957909018) (lf 9298023796645367906344) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 193520556802136) (lf 90169885884436) (lf 193520556802136) (lf 193520556802136)) (lf 3359063))) (node (node (node (lf 2617319431) (lf 878301993096364056) (lf 2617319431) (lf 2617319431)) (node (lf 1400995) (lf 8264952076524132401176) (lf 1400995) (lf 1400995)) (node (lf 15503843527) (lf 9298113875234985246772) (lf 15503843527) (lf 15503843527)) (node (lf 8389566549) (lf 13153894456) (lf 8389566549) (lf 8389566549))) (node (node (lf 15944059559941) (lf 12214255651) (lf 15944059559941) (lf 15944059559941)) (node (lf 102815948431499) (lf 1008906378532012060) (lf 102815948431499) (lf 102815948431499)) (node (lf 1843401) (lf 122607493185586) (lf 1843401) (lf 1843401)) (lf 3318163)) (node (node (lf 10403094675) (lf 954873085252239432) (lf 10403094675) (lf 10403094675)) (node (lf 64325255864357) (lf 8264979101420431556638) (lf 64325255864357) (lf 64325255864357)) (node (lf 761939) (lf 91268592222216) (lf 761939) (lf 761939)) (lf 3277107)) (node (node (lf 119307280490633) (lf 7084369458605781860368) (lf 119307280490633) (lf 119307280490633)) (node (lf 35738356244535) (lf 8264961094718503436332) (lf 35738356244535) (lf 35738356244535)) (node (lf 1990887) (lf 11409817642) (lf 1990887) (lf 1990887)) (lf 3260771))) (node (node (node (lf 13745036271621) (lf 100066497314844) (lf 13745036271621) (lf 13745036271621)) (node (lf 8412490009117514285188) (lf 8265096191712208519192) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13490495625) (lf 8265006138411358617658) (lf 13490495625) (lf 13490495625)) (lf 1103514964915290292)) (node (node (lf 918813498284261508) (lf 14227767363) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 26941055082509) (lf 1135017065582231580) (lf 26941055082509) (lf 26941055082509)) (node (lf 102762089264516544363790356) (lf 14966636582) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3490065)) (node (node (lf 83418980840614172431630340) (lf 1135030264486920288) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 34638441930791) (lf 102265856147496) (lf 34638441930791) (lf 34638441930791)) (node (lf 1827019) (lf 81373255860236) (lf 1827019) (lf 1827019)) (lf 3244351)) (node (node (lf 10671579283) (lf 9298113855443775946768) (lf 10671579283) (lf 10671579283)) (node (lf 864796144299327646) (lf 116560447045686) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 7315693605) (lf 16375873652) (lf 7315693605) (lf 7315693605)) (lf 3482023)))) (node (node (node (node (lf 1204363) (lf 3441023) (lf 1204363) (lf 1204363)) (node (lf 105014166282391) (lf 9297870665461944008728) (lf 105014166282391) (lf 105014166282391)) (node (lf 1663171) (lf 123158993305676) (lf 1663171) (lf 1663171)) (node (lf 7449976939) (lf 11140530214) (lf 7449976939) (lf 7449976939))) (node (node (lf 110512261177481) (lf 1135014319085289502) (lf 110512261177481) (lf 110512261177481)) (node (lf 31339370061863) (lf 1134999473395925020) (lf 31339370061863) (lf 31339370061863)) (node (lf 13758980237) (lf 1004392885984198664) (lf 13758980237) (lf 13758980237)) (lf 16846315707)) (node (node (lf 927828394321764490) (lf 1008913530995081268) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 11215908654132547092496) (lf 6862963501421172195358) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1728711) (lf 14966833214) (lf 1728711) (lf 1728711)) (lf 3440927)) (node (node (lf 3691175955) (lf 6715326490739862650896) (lf 3691175955) (lf 3691175955)) (node (lf 3825655833) (lf 9297978760649094119464) (lf 3825655833) (lf 3825655833)) (node (lf 8389369885) (lf 134149814779916) (lf 8389369885) (lf 8389369885)) (lf 3457357))) (node (node (node (lf 9463472261) (lf 878304191582781456) (lf 9463472261) (lf 9463472261)) (node (lf 123708011454617) (lf 105563317338136) (lf 123708011454617) (lf 123708011454617)) (node (lf 8412670172896167502018) (lf 8264979113515059462196) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852679219) (lf 458800) (lf 7852679219) (lf 7852679219))) (node (node (lf 11476770955) (lf 1008913530189774888) (lf 11476770955) (lf 11476770955)) (node (lf 89464347826477860678565896) (lf 864790088797028380) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 15101190349) (lf 122605076414478) (lf 15101190349) (lf 15101190349)) (lf 2072769)) (node (node (lf 9731956873) (lf 954870335869190202) (lf 9731956873) (lf 9731956873)) (node (lf 8929061901273753084066) (lf 7822230222052832739358) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 794713) (lf 720654014831771656) (lf 794713) (lf 794713)) (lf 3195179)) (node (node (lf 31337759301641) (lf 109960827043856) (lf 31337759301641) (lf 31337759301641)) (node (lf 105015911276699) (lf 9298167911833444024360) (lf 105015911276699) (lf 105015911276699)) (node (lf 23623114840) (lf 97866467393556) (lf 23623114840) (lf 23623114840)) (lf 3391835))) (node (node (node (lf 79187223900077411688054791) (lf 878307490654584856) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 88253503491431971867082756) (lf 7822239225953552613400) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 57729259987013) (lf 7379562420672666271798) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852433461) (lf 16375513144) (lf 7852433461) (lf 7852433461))) (node (node (lf 42334217805837) (lf 12482723875) (lf 42334217805837) (lf 42334217805837)) (node (lf 837764100167843978) (lf 918836583665713180) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1008919579920498832) (lf 1728672) (lf 1008919579920498832) (lf 1008919579920498832)) (lf 3358983)) (node (node (lf 7748434236364146507923) (lf 954875284275494988) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 99517816152213) (lf 8265006123018195828766) (lf 99517816152213) (lf 99517816152213)) (node (lf 680011) (lf 9127198728) (lf 680011) (lf 680011)) (lf 3359031)) (node (node (lf 972865490711134356) (lf 7527109330774125920272) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 4362592311) (lf 105565196386356) (lf 4362592311) (lf 4362592311)) (node (lf 1925315) (lf 10738270256) (lf 1925315) (lf 1925315)) (lf 3211625))) (node (node (node (lf 40134926082057) (lf 105557613084700) (lf 40134926082057) (lf 40134926082057)) (node (lf 10847144912192706764834) (lf 10603446300) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 5302231115) (lf 9298167921729048674362) (lf 5302231115) (lf 5302231115)) (lf 135805928259766)) (node (node (lf 918828891648401540) (lf 15033172035) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11068532857727317475340) (lf 1008919572671741980) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 9003002018649834406084) (lf 14160429104) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3277077)) (node (node (lf 117110136283283) (lf 6715299469142098378768) (lf 117110136283283) (lf 117110136283283)) (node (lf 11437233557518980268054) (lf 113260972589096) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 2056403) (lf 10738565132) (lf 2056403) (lf 2056403)) (lf 3375425)) (node (node (lf 12550627467) (lf 774702701744455704) (lf 12550627467) (lf 12550627467)) (node (lf 1581121) (lf 109963645616186) (lf 1581121) (lf 1581121)) (node (lf 16443547813) (lf 93469494558756) (lf 16443547813) (lf 16443547813)) (lf 3424633))))) (node (node (node (node (node (lf 90119) (lf 3187075) (lf 90119) (lf 90119)) (node (lf 10478164980977407000588) (lf 900803493189877784) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 175926223028272) (lf 138550948364346) (lf 175926223028272) (lf 175926223028272)) (node (lf 7047274535) (lf 11006312484) (lf 7047274535) (lf 7047274535))) (node (node (lf 84122371432583) (lf 116561319460892) (lf 84122371432583) (lf 84122371432583)) (node (lf 127005875298439) (lf 918821190502694940) (lf 127005875298439) (lf 127005875298439)) (node (lf 15772278987) (lf 9298077853035035983936) (lf 15772278987) (lf 15772278987)) (lf 206715971371064)) (node (node (lf 43432789794827) (lf 16913031292) (lf 43432789794827) (lf 43432789794827)) (node (lf 11611226252) (lf 6641584558137745408030) (lf 11611226252) (lf 11611226252)) (node (lf 729159) (lf 14966128688) (lf 729159) (lf 729159)) (lf 3424537)) (node (node (lf 810731505810817156) (lf 9663905808) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1107989974220161174) (lf 6862999535715749363752) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9224371956932425629850) (lf 93467883945996) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3522881))) (node (node (node (lf 7158066364012550996100) (lf 878285499884830736) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8191210140627843104910) (lf 8264898033328603856920) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 55531042054213) (lf 123159530176596) (lf 55531042054213) (lf 55531042054213)) (node (lf 16846250155) (lf 93462246850602) (lf 16846250155) (lf 16846250155))) (node (node (lf 7379454317793297612932) (lf 810740296400142376) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 57727112241161) (lf 12214255644) (lf 57727112241161) (lf 57727112241161)) (node (lf 121509793800333) (lf 122604674154504) (lf 121509793800333) (lf 121509793800333)) (lf 1711436586065756268)) (node (node (lf 26939175854093) (lf 918841538581725238) (lf 26939175854093) (lf 26939175854093)) (node (lf 92484965266054652776169490) (lf 102265185058846) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1826967) (lf 884819) (lf 1826967) (lf 1826967)) (lf 3195173)) (node (node (lf 10268893331) (lf 6715371526736136437776) (lf 10268893331) (lf 10268893331)) (node (lf 3825639449) (lf 8264979106917989695528) (lf 3825639449) (lf 3825639449)) (node (lf 16980353237) (lf 93468018163726) (lf 16980353237) (lf 16980353237)) (lf 3539279))) (node (node (node (lf 11074117765) (lf 1008913528579162128) (lf 11074117765) (lf 11074117765)) (node (lf 1008911880453030032) (lf 123155503644696) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1630279) (lf 9298023803242437673012) (lf 1630279) (lf 1630279)) (node (lf 16846315699) (lf 852016) (lf 16846315699) (lf 16846315699))) (node (node (lf 11476885643) (lf 900827139401121836) (lf 11476885643) (lf 11476885643)) (node (lf 11342758024) (lf 1008905279020367900) (lf 11342758024) (lf 11342758024)) (node (lf 15101190289) (lf 116008409235476) (lf 15101190289) (lf 15101190289)) (lf 3187075)) (node (node (lf 10805715081) (lf 918839888039215168) (lf 10805715081) (lf 10805715081)) (node (lf 31339638579237) (lf 7822239229252087496734) (lf 31339638579237) (lf 31339638579237)) (node (lf 15101272277) (lf 10738532360) (lf 15101272277) (lf 15101272277)) (lf 3178801)) (node (node (lf 10330573028832560988168) (lf 6862999522521609830416) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 855786745484361882) (lf 109962706092076) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 106994141370981130044981282) (lf 90170691354660) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3473761))) (node (node (node (lf 11208351879) (lf 954870333587488792) (lf 11208351879) (lf 11208351879)) (node (lf 125905692598437) (lf 7527109335172172431384) (lf 125905692598437) (lf 125905692598437)) (node (lf 12101532535098123534404) (lf 9298023804341949300790) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 139104664461525) (lf 901228) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 112709673787531) (lf 12886237248) (lf 112709673787531) (lf 112709673787531)) (node (lf 1417261) (lf 918839882200645660) (lf 1417261) (lf 1417261)) (node (lf 1728707) (lf 122606552743972) (lf 1728707) (lf 1728707)) (lf 3358987)) (node (node (lf 29139004497941) (lf 1008922877850550356) (lf 29139004497941) (lf 29139004497941)) (node (lf 134152566751396) (lf 9298077834343338311710) (lf 134152566751396) (lf 134152566751396)) (node (lf 1007643) (lf 74773770469384) (lf 1007643) (lf 1007643)) (lf 3178809)) (node (node (lf 2080612379) (lf 8265006115321614434320) (lf 2080612379) (lf 2080612379)) (node (lf 4228309023) (lf 123157382692916) (lf 4228309023) (lf 4228309023)) (node (lf 1876069) (lf 104464342564920) (lf 1876069) (lf 1876069)) (lf 3195245)))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (node (lf 1288063580369010710) (lf 1134990677302804504) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 12953567392) (lf 116561118134336) (lf 12953567392) (lf 12953567392)) (node (lf 135255433986214) (lf 107763145932836) (lf 135255433986214) (lf 135255433986214))) (node (node (lf 110511187370119) (lf 774706000279396382) (lf 110511187370119) (lf 110511187370119)) (node (lf 8486322021408760414342) (lf 11274616860) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 59928551710733) (lf 9298113881832055013440) (lf 59928551710733) (lf 59928551710733)) (lf 8389615675)) (node (node (lf 87420906365063) (lf 878307492533633076) (lf 87420906365063) (lf 87420906365063)) (node (lf 26941055115281) (lf 7379454321087469649950) (lf 26941055115281) (lf 26941055115281)) (node (lf 581655) (lf 1728568) (lf 581655) (lf 581655)) (lf 3391773)) (node (node (lf 954862087250813060) (lf 954842291477118992) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 35737953558581) (lf 8264952085320225423400) (lf 35737953558581) (lf 35737953558581)) (node (lf 8389402717) (lf 97865930522636) (lf 8389402717) (lf 8389402717)) (lf 3227973))) (node (node (node (lf 4630585349) (lf 878294295977984016) (lf 4630585349) (lf 4630585349)) (node (lf 106113677910169) (lf 6715389545532692463640) (lf 106113677910169) (lf 106113677910169)) (node (lf 97926681115941660810297348) (lf 7084369478396991160372) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 68726792233005) (lf 104465013653546) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1006739467) (lf 918826688061136936) (lf 1006739467) (lf 1006739467)) (node (lf 31338833158153) (lf 13690830876) (lf 31338833158153) (lf 31338833158153)) (node (lf 61028197556239) (lf 14161117196) (lf 61028197556239) (lf 61028197556239)) (lf 16980599029)) (node (node (lf 1224988445433233416) (lf 1008906378532118582) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 102816619602099) (lf 116558836432926) (lf 102816619602099) (lf 102816619602099)) (node (lf 9076798002143725928598) (lf 16376291444) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3162407)) (node (node (lf 10671546515) (lf 6641602564839673528336) (lf 10671546515) (lf 10671546515)) (node (lf 94298575369917379513745432) (lf 7600923341861002149928) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1827023) (lf 87970862792724) (lf 1827023) (lf 1827023)) (lf 3473749))) (node (node (node (lf 13221798021) (lf 10201096216) (lf 13221798021) (lf 13221798021)) (node (lf 417827) (lf 7379508360984463310872) (lf 417827) (lf 417827)) (node (lf 5302181895) (lf 9298077846437966217268) (lf 5302181895) (lf 5302181895)) (node (lf 7852679253) (lf 11946262578) (lf 7852679253) (lf 7852679253))) (node (node (lf 42332338626571) (lf 12080930868) (lf 42332338626571) (lf 42332338626571)) (node (lf 10994736881380184383522) (lf 900819985864507420) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 1843405) (lf 122606687879206) (lf 1843405) (lf 1843405)) (lf 3260675)) (node (node (lf 3422724115) (lf 1008913531800387648) (lf 3422724115) (lf 3422724115)) (node (lf 64324987412517) (lf 7379535385880762466334) (lf 64324987412517) (lf 64324987412517)) (node (lf 15101272217) (lf 738665112659066888) (lf 15101272217) (lf 15101272217)) (lf 3326257)) (node (node (lf 88520954929289) (lf 7600869285471334072336) (lf 88520954929289) (lf 88520954929289)) (node (lf 1126002723126591642) (lf 123156845821996) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1876163) (lf 91270202916902) (lf 1876163) (lf 1876163)) (lf 3162467))) (node (node (node (lf 7305658333200028598407) (lf 1335324) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 125906229502117) (lf 8265042148516679974936) (lf 125906229502117) (lf 125906229502117)) (node (lf 13490512069) (lf 8265096208204882935862) (lf 13490512069) (lf 13490512069)) (lf 1135041812513980628)) (node (node (lf 112711552868493) (lf 13691805772) (lf 112711552868493) (lf 112711552868493)) (node (lf 24741897609229) (lf 918844280247222300) (lf 24741897609229) (lf 24741897609229)) (node (lf 51132995510293) (lf 122606553202724) (lf 51132995510293) (lf 51132995510293)) (lf 3211535)) (node (node (lf 46731190509573) (lf 1135030259721961507) (lf 46731190509573) (lf 46731190509573)) (node (lf 1499191) (lf 94569274638376) (lf 1499191) (lf 1499191)) (node (lf 1810635) (lf 720654015100207116) (lf 1810635) (lf 1810635)) (lf 3522875)) (node (node (lf 2080595987) (lf 8265060158517142978576) (lf 2080595987) (lf 2080595987)) (node (lf 106115691372703) (lf 109963377180726) (lf 106115691372703) (lf 106115691372703)) (node (lf 7047258149) (lf 1310824) (lf 7047258149) (lf 7047258149)) (lf 3162479)))) (node (node (node (node (lf 1204359) (lf 3359103) (lf 1204359) (lf 1204359)) (node (lf 88521357615255) (lf 6715326495137909162008) (lf 88521357615255) (lf 88521357615255)) (node (lf 614467) (lf 123158724870216) (lf 614467) (lf 614467)) (node (lf 7047028777) (lf 91263223595046) (lf 7047028777) (lf 7047028777))) (node (node (lf 110511187370117) (lf 954852741804097566) (lf 110511187370117) (lf 110511187370117)) (node (lf 31338833174565) (lf 864783491727163420) (lf 31338833174565) (lf 31338833174565)) (node (lf 12249124504285601153036) (lf 9298113889528636407886) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 16980599027)) (node (node (lf 711647915559436422) (lf 954870335466537012) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1369129474381414440) (lf 94568603549726) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1777863) (lf 14966128696) (lf 1777863) (lf 1777863)) (lf 3522845)) (node (node (lf 1677910023) (lf 6346391609265000529936) (lf 1677910023) (lf 1677910023)) (node (lf 4362543159) (lf 7527091329569755938856) (lf 4362543159) (lf 4362543159)) (node (lf 6241820701) (lf 107761535320076) (lf 6241820701) (lf 6241820701)) (lf 3457353))) (node (node (node (lf 2483200005) (lf 810727102260609040) (lf 2483200005) (lf 2483200005)) (node (lf 123708011454623) (lf 98966247473176) (lf 123708011454623) (lf 123708011454623)) (node (lf 117111478853765) (lf 8264961099116549947444) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449960527) (lf 134151828045866) (lf 7449960527) (lf 7449960527))) (node (node (lf 80396297311661228071944203) (lf 954870334661230632) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 57728186064937) (lf 16912449564) (lf 57728186064937) (lf 57728186064937)) (node (lf 13893197967) (lf 122606285078542) (lf 13893197967) (lf 13893197967)) (lf 25636585534)) (node (node (lf 88520417992845) (lf 900822184887795747) (lf 88520417992845) (lf 88520417992845)) (node (lf 133603213615283) (lf 6862999530218191224862) (lf 133603213615283) (lf 133603213615283)) (node (lf 729173) (lf 134154579509356) (lf 729173) (lf 729173)) (lf 3326247)) (node (node (lf 12282159239) (lf 100065222246416) (lf 12282159239) (lf 12282159239)) (node (lf 11585104751532957843482) (lf 8265060171711282511912) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 193520556802136) (lf 93468420816916) (lf 193520556802136) (lf 193520556802136)) (lf 3424599))) (node (node (node (lf 2617368583) (lf 837753097467224088) (lf 2617368583) (lf 2617368583)) (node (lf 1466531) (lf 9297969744653746339864) (lf 1466531) (lf 1466531)) (node (lf 15503777927) (lf 9298167918430513791028) (lf 15503777927) (lf 15503777927)) (node (lf 8389566517) (lf 852024) (lf 8389566517) (lf 8389566517))) (node (node (lf 24740957921293) (lf 12215148598) (lf 24740957921293) (lf 24740957921293)) (node (lf 129205167038635) (lf 1135007169977434140) (lf 129205167038635) (lf 129205167038635)) (node (lf 15101141137) (lf 10738098232) (lf 15101141137) (lf 15101141137)) (lf 3326211)) (node (node (lf 12013707411) (lf 1135017065582231587) (lf 12013707411) (lf 12013707411)) (node (lf 64325255864341) (lf 9297996769550045495326) (lf 64325255864341) (lf 64325255864341)) (node (lf 761931) (lf 747672311913824264) (lf 761931) (lf 761931)) (lf 3309875)) (node (node (lf 119307817394313) (lf 7379517363785671557136) (lf 119307817394313) (lf 119307817394313)) (node (lf 35738356244511) (lf 8265096202707324796972) (lf 35738356244511) (lf 35738356244511)) (node (lf 1892547) (lf 93469226663978) (lf 1892547) (lf 1892547)) (lf 3309923))) (node (node (node (lf 22541666230281) (lf 107214597963804) (lf 22541666230281) (lf 22541666230281)) (node (lf 8412526037914533249156) (lf 9298167903037351002136) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 119310502109321) (lf 8265042167208377647162) (lf 119310502109321) (lf 119310502109321)) (lf 1135041811574325428)) (node (node (lf 7527046280383705464964) (lf 14228676692) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 59926672416805) (lf 954875276826345500) (lf 59926672416805) (lf 59926672416805)) (node (lf 102762974726248130400632852) (lf 93464058789930) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3522833)) (node (node (lf 83418980840616371454885892) (lf 684626310076760080) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 34638441930775) (lf 105564391079976) (lf 34638441930775) (lf 34638441930775)) (node (lf 2056415) (lf 738678309214519308) (lf 2056415) (lf 2056415)) (lf 3277119)) (node (node (lf 10671579275) (lf 9298167898639304491024) (lf 10671579275) (lf 10671579275)) (node (lf 105565935583390) (lf 123157516910646) (lf 105565935583390) (lf 105565935583390)) (node (lf 7852564549) (lf 747687701318516772) (lf 7852564549) (lf 7852564549)) (lf 3252619)))) (node (node (node (node (lf 1335435) (lf 3473791) (lf 1335435) (lf 1335435)) (node (lf 105014166282383) (lf 92369177608216) (lf 105014166282383) (lf 105014166282383)) (node (lf 1613893) (lf 138552156323916) (lf 1613893) (lf 1613893)) (node (lf 7315742763) (lf 855775192826708006) (lf 7315742763) (lf 7315742763))) (node (node (lf 110512261243017) (lf 11275624488) (lf 110512261243017) (lf 110512261243017)) (node (lf 26940786663433) (lf 11543085084) (lf 26940786663433) (lf 26940786663433)) (node (lf 112713566560397) (lf 122604673695752) (lf 112713566560397) (lf 112713566560397)) (lf 16846250171)) (node (node (lf 927828394321764486) (lf 1135014320561684532) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1466419) (lf 7527046288075924013086) (lf 1466419) (lf 1466419)) (node (lf 2023635) (lf 13154017348) (lf 2023635) (lf 2023635)) (lf 3473695)) (node (node (lf 2080563207) (lf 6862900443329807499280) (lf 2080563207) (lf 2080563207)) (node (lf 35737953542169) (lf 7084387486198430908456) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101305045) (lf 87970460073998) (lf 15101305045) (lf 15101305045)) (lf 3490125))) (node (node (node (lf 10000343173) (lf 864780748316999696) (lf 10000343173) (lf 10000343173)) (node (lf 864779649745617040) (lf 109961363914776) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 7822338331541218279556) (lf 7379562419573154644020) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8255332403) (lf 6979780656) (lf 8255332403) (lf 8255332403))) (node (node (lf 13624254603) (lf 11543085091) (lf 13624254603) (lf 13624254603)) (node (lf 92919941079177) (lf 900818886352863260) (lf 92919941079177) (lf 92919941079177)) (node (lf 1695949) (lf 14161133582) (lf 1695949) (lf 1695949)) (lf 16980385985)) (node (node (lf 10805715087) (lf 1008913531397734458) (lf 10805715087) (lf 10805715087)) (node (lf 8929043885775664726162) (lf 8264952079822667284510) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510288921) (lf 78074452492296) (lf 6510288921) (lf 6510288921)) (lf 3244331)) (node (node (lf 31337759285257) (lf 116557896908816) (lf 31337759285257) (lf 31337759285257)) (node (lf 105015911211163) (lf 98967589650476) (lf 105015911211163) (lf 105015911211163)) (node (lf 1843417) (lf 9932570644) (lf 1843417) (lf 1843417)) (lf 3318163))) (node (node (node (lf 9597689991) (lf 900827138058944536) (lf 9597689991) (lf 9597689991)) (node (lf 88255274414894044227608610) (lf 8264961083723387158552) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 40136939708425) (lf 7527136373262611120182) (lf 40136939708425) (lf 40136939708425)) (node (lf 68727329169461) (lf 104460852903992) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 81000834017446539126980612) (lf 12483584058) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1053944578930204834) (lf 954865381221548060) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 696403) (lf 1826976) (lf 696403) (lf 696403)) (lf 3211529)) (node (node (lf 1220629) (lf 1008918479804039244) (lf 1220629) (lf 1220629)) (node (lf 134702322573477) (lf 9298023791147809767454) (lf 134702322573477) (lf 134702322573477)) (node (lf 1007699) (lf 74773770403848) (lf 1007699) (lf 1007699)) (lf 3408183)) (node (node (lf 972861642219094152) (lf 8264979093723850162192) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362592287) (lf 109963242962996) (lf 4362592287) (lf 4362592287)) (node (lf 1925283) (lf 10738303024) (lf 1925283) (lf 1925283)) (lf 3228009))) (node (node (node (lf 79790579942186610048679940) (lf 107215269134364) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10847144904496058220550) (lf 810734797835190300) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5167996939) (lf 7527172407557188288576) (lf 5167996939) (lf 5167996939)) (lf 7852597305)) (node (node (lf 1171471) (lf 15033983072) (lf 1171471) (lf 1171471)) (node (lf 95119232770189) (lf 1008922871206674460) (lf 95119232770189) (lf 95119232770189)) (node (lf 8117540287063797563540) (lf 14965735472) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3293461)) (node (node (lf 99516071190661) (lf 6862873421732043227152) (lf 99516071190661) (lf 99516071190661)) (node (lf 11437260579666835849238) (lf 116559507521576) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 1728667) (lf 87970326347788) (lf 1728667) (lf 1728667)) (lf 3408193)) (node (node (lf 1279038238836817932) (lf 10200776728) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 35738356228145) (lf 112162668904506) (lf 35738356228145) (lf 35738356228145)) (node (lf 15369543845) (lf 90163711967268) (lf 15369543845) (lf 15369543845)) (lf 3449251))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1279072873654419468) (lf 918817891967795224) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1441187619047669808) (lf 109964048269376) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7449927719) (lf 855774093315080228) (lf 7449927719) (lf 7449927719))) (node (node (lf 92918464454791) (lf 123158389325852) (lf 92918464454791) (lf 92918464454791)) (node (lf 819747502366670982) (lf 954849988058529820) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 13893197963) (lf 7822347334334842257472) (lf 13893197963) (lf 13893197963)) (lf 206715166064696)) (node (node (lf 43432789794823) (lf 819754091852234787) (lf 43432789794823) (lf 43432789794823)) (node (lf 95119165653132) (lf 6715371534432717832222) (lf 95119165653132) (lf 95119165653132)) (node (lf 729111) (lf 134154579509296) (lf 729111) (lf 729111)) (lf 3490073)) (node (node (lf 954846693886673028) (lf 810727101253779472) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1107986125593821334) (lf 7084360464600666636328) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1810525) (lf 801717702841729036) (lf 1810525) (lf 1810525)) (lf 3547567))) (node (node (node (lf 872488965) (lf 711647908310794256) (lf 872488965) (lf 872488965)) (node (lf 8191210140627843072142) (lf 9297915701458217795608) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 55531042086981) (lf 138552693194836) (lf 55531042086981) (lf 55531042086981)) (node (lf 15772246187) (lf 11408900138) (lf 15772246187) (lf 15772246187))) (node (node (lf 7379454317793767399558) (lf 878300894658461736) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 31339370061861) (lf 12482723868) (lf 31339370061861) (lf 31339370061861)) (node (lf 990904631520952460) (lf 122604674187272) (lf 990904631520952460) (lf 990904631520952460)) (lf 1711436586065756252)) (node (node (lf 26939175854089) (lf 954870335600754742) (lf 26939175854089) (lf 26939175854089)) (node (lf 92487031301390908245950482) (lf 105563719991326) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 2023623) (lf 1728620) (lf 2023623) (lf 2023623)) (lf 3227941)) (node (node (lf 10671562903) (lf 6862945479326081286160) (lf 10671562903) (lf 10671562903)) (node (lf 4362543145) (lf 9297996775047603634216) (lf 4362543145) (lf 4362543145)) (node (lf 16980353229) (lf 9529851918) (lf 16980353229) (lf 16980353229)) (lf 3375445))) (node (node (node (lf 13221601413) (lf 1135014318145765392) (lf 13221601413) (lf 13221601413)) (node (lf 303139) (lf 138548666662936) (lf 303139) (lf 303139)) (node (lf 5302198343) (lf 7822320306140008218676) (lf 5302198343) (lf 5302198343)) (node (lf 9224480056519836713138) (lf 884784) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13624500363) (lf 918841537910636588) (lf 13624500363) (lf 13624500363)) (node (lf 11342741640) (lf 1135006070465789980) (lf 11342741640) (lf 11342741640)) (node (lf 1695889) (lf 14161182740) (lf 1695889) (lf 1695889)) (lf 3195139)) (node (node (lf 720655664502898824) (lf 918841539252813888) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 31339638579221) (lf 8264961087021922041886) (lf 31339638579221) (lf 31339638579221)) (node (lf 14564368585) (lf 6125057697579801018376) (lf 14564368585) (lf 14564368585)) (lf 3211569)) (node (node (lf 10330573028832560971784) (lf 7084360451406527102992) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1126004372998078634) (lf 112161729380396) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1892581) (lf 11007164452) (lf 1892581) (lf 1892581)) (lf 3490145))) (node (node (node (lf 13355835527) (lf 1008913529116033048) (lf 13355835527) (lf 13355835527)) (node (lf 99517145063557) (lf 7822257240352062128152) (lf 99517145063557) (lf 99517145063557)) (node (lf 12101460469257547055112) (lf 8265060179407863906358) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 139104664461493) (lf 16375513196) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 112711552835723) (lf 12885450816) (lf 112711552835723) (lf 112711552835723)) (node (lf 26941055131685) (lf 927847081589604380) (lf 26941055131685) (lf 26941055131685)) (node (lf 1990867) (lf 122606552809508) (lf 1990867) (lf 1990867)) (lf 3178765)) (node (node (lf 46731190542357) (lf 1135023662652096547) (lf 46731190542357) (lf 46731190542357)) (node (lf 134152566751380) (lf 8265096195010743402526) (lf 134152566751380) (lf 134152566751380)) (node (lf 12765696388744587329562) (lf 74774038904840) (lf 12765696388744587329562) (lf 12765696388744587329562)) (lf 3211577)) (node (node (lf 1946378259) (lf 9298023783451228373008) (lf 1946378259) (lf 1946378259)) (node (lf 11732417495893935570974) (lf 138550545711156) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 7315726437) (lf 134151156957240) (lf 7315726437) (lf 7315726437)) (lf 3244397)))) (node (node (node (node (lf 1335429) (lf 3441021) (lf 1335429) (lf 1335429)) (node (lf 1288063580369010702) (lf 6198817661073102192664) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 1597507) (lf 123158187999296) (lf 1597507) (lf 1597507)) (node (lf 7047274569) (lf 11006705700) (lf 7047274569) (lf 7047274569))) (node (node (lf 84122371432581) (lf 774706001822973982) (lf 84122371432581) (lf 84122371432581)) (node (lf 1035927981061849222) (lf 810740295393411100) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59928551661581) (lf 8265096218100487585864) (lf 59928551661581) (lf 59928551661581)) (lf 1007731)) (node (node (lf 113810124972175) (lf 918833285130780707) (lf 113810124972175) (lf 113810124972175)) (node (lf 35737416605713) (lf 7822176178857304195102) (lf 35737416605713) (lf 35737416605713)) (node (lf 1540279456575832086) (lf 1826872) (lf 1540279456575832086) (lf 1540279456575832086)) (lf 3440925)) (node (node (lf 1237015) (lf 1008885487810871312) (lf 1237015) (lf 1237015)) (node (lf 31339772813337) (lf 9297969753449839362088) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510321693) (lf 9395699724) (lf 6510321693) (lf 6510321693)) (lf 3342661))) (node (node (node (lf 1409392645) (lf 9663963152) (lf 1409392645) (lf 1409392645)) (node (lf 123705863954585) (lf 6862963498122637312024) (lf 123705863954585) (lf 123705863954585)) (node (lf 97926681115943859833552900) (lf 7379517383576880857140) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13429788191944845590604) (lf 107763548586026) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 2885787659) (lf 918841537642201128) (lf 2885787659) (lf 2885787659)) (node (lf 57728185999397) (lf 13825064988) (lf 57728185999397) (lf 57728185999397)) (node (lf 61028197523471) (lf 14966423564) (lf 61028197523471) (lf 61028197523471)) (lf 16980549853)) (node (node (lf 1225005488064806924) (lf 1008913531129298998) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 100617462112403) (lf 123155906297886) (lf 100617462112403) (lf 100617462112403)) (node (lf 1777753) (lf 1098994320709419076) (lf 1777753) (lf 1777753)) (lf 3211559)) (node (node (lf 12282159251) (lf 6715389541134645952528) (lf 12282159251) (lf 12282159251)) (node (lf 1531963) (lf 7822284270745919422504) (lf 1531963) (lf 1531963)) (node (lf 1826975) (lf 10738630676) (lf 1826975) (lf 1826975)) (lf 3490133))) (node (node (node (lf 1105927) (lf 13087473688) (lf 1105927) (lf 1105927)) (node (lf 1351843) (lf 7527082313574408159256) (lf 1351843) (lf 1351843)) (node (lf 13893181639) (lf 9298086853637220974644) (lf 13893181639) (lf 13893181639)) (node (lf 7852679221) (lf 134152364916786) (lf 7852679221) (lf 7852679221))) (node (node (lf 24740957888523) (lf 12080144436) (lf 24740957888523) (lf 24740957888523)) (node (lf 10994736873683535806474) (lf 918834384642424860) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 15101173905) (lf 122606956314666) (lf 15101173905) (lf 15101173905)) (lf 3285391)) (node (node (lf 3422740499) (lf 1135014321366990912) (lf 3422740499) (lf 3422740499)) (node (lf 64324987412501) (lf 7527109338470707314718) (lf 64324987412501) (lf 64324987412501)) (node (lf 14564270233) (lf 747672308155727880) (lf 14564270233) (lf 14564270233)) (lf 3162419)) (node (node (lf 88520954912905) (lf 8264952072126085890064) (lf 88520954912905) (lf 88520954912905)) (node (lf 9224227823600260169882) (lf 138550008840236) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876131) (lf 91270202982438) (lf 1876131) (lf 1876131)) (lf 3195235))) (node (node (node (lf 1122313) (lf 1597468) (lf 1122313) (lf 1122313)) (node (lf 6641602578041397330052) (lf 8265060162915189489688) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13490512009) (lf 9298167919530025418806) (lf 13490512009) (lf 13490512009)) (lf 1135041812513980596)) (node (node (lf 112711552835717) (lf 13826023502) (lf 112711552835717) (lf 112711552835717)) (node (lf 59926403964965) (lf 954873077803057180) (lf 59926403964965) (lf 59926403964965)) (node (lf 64327135043605) (lf 116009617260582) (lf 64327135043605) (lf 64327135043605)) (lf 3375377)) (node (node (lf 46732801187861) (lf 1135030262339436640) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638441930803) (lf 98967321215016) (lf 34638441930803) (lf 34638441930803)) (node (lf 2056413) (lf 78074720927756) (lf 2056413) (lf 2056413)) (lf 3162431)) (node (node (lf 2080595979) (lf 9298077826646756917264) (lf 2080595979) (lf 2080595979)) (node (lf 105015911309471) (lf 112162400469046) (lf 105015911309471) (lf 105015911309471)) (node (lf 7852630117) (lf 1310828) (lf 7852630117) (lf 7852630117)) (lf 3285391)))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 1335431) (lf 1335431)) (node (lf 88521357615247) (lf 7526983234382605828120) (lf 88521357615247) (lf 88521357615247)) (node (lf 1614019) (lf 138551887888456) (lf 1614019) (lf 1614019)) (node (lf 13282128667113555558440) (lf 11140464678) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 92919001391241) (lf 954870333990141982) (lf 92919001391241) (lf 92919001391241)) (node (lf 22542605918217) (lf 954855485616750620) (lf 22542605918217) (lf 22542605918217)) (node (lf 100344827939107644646129676) (lf 9298167936022699835476) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 16980599019)) (node (node (lf 7600770206283894702214) (lf 1008905279020367907) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1369121227708629008) (lf 6641602572536254922782) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 2023641) (lf 14160855096) (lf 2023641) (lf 2023641)) (lf 3359007)) (node (node (lf 3691192343) (lf 86871082516496) (lf 3691192343) (lf 3691192343)) (node (lf 31339772715033) (lf 7822239234749645635624) (lf 31339772715033) (lf 31339772715033)) (node (lf 8389369933) (lf 9396092940) (lf 8389369933) (lf 8389369933)) (lf 3391821))) (node (node (node (lf 4630683653) (lf 878300893047848976) (lf 4630683653) (lf 4630683653)) (node (lf 106113677861009) (lf 100065759117336) (lf 106113677861009) (lf 106113677861009)) (node (lf 125908377247941) (lf 9297978767246163886132) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449927759) (lf 11945787440) (lf 7449927759) (lf 7449927759))) (node (node (lf 9597722763) (lf 1008898681950502947) (lf 9597722763) (lf 9597722763)) (node (lf 57727649128457) (lf 819754091852234780) (lf 57727649128457) (lf 57727649128457)) (node (lf 113813078204559) (lf 122605076348942) (lf 113813078204559) (lf 113813078204559)) (lf 25636487230)) (node (node (lf 9731956877) (lf 900827140340645946) (lf 9731956877) (lf 9731956877)) (node (lf 102816619585683) (lf 7084360459103108497438) (lf 102816619585683) (lf 102816619585683)) (node (lf 5973385241) (lf 720652915320127496) (lf 5973385241) (lf 5973385241)) (lf 3522857)) (node (node (lf 1253401) (lf 102264245534736) (lf 1253401) (lf 1253401)) (node (lf 11585104749883086422042) (lf 8265096200508301541416) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 193520556802136) (lf 9932505108) (lf 193520556802136) (lf 193520556802136)) (lf 3490135))) (node (node (node (lf 4764852231) (lf 837753098071392280) (lf 4764852231) (lf 4764852231)) (node (lf 1351717) (lf 7084369463003828371480) (lf 1351717) (lf 1351717)) (node (lf 8486430125394151096454) (lf 7084387493895012302902) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852564565) (lf 884792) (lf 7852564565) (lf 7852564565))) (node (node (lf 42333143965709) (lf 12214362166) (lf 42333143965709) (lf 42333143965709)) (node (lf 129204227498123) (lf 864793387331960860) (lf 129204227498123) (lf 129204227498123)) (node (lf 1646737) (lf 14966587448) (lf 1646737) (lf 1646737)) (lf 3350935)) (node (node (lf 12013723795) (lf 1135017065582231619) (lf 12013723795) (lf 12013723795)) (node (lf 64324987297813) (lf 7527136360068471586846) (lf 64324987297813) (lf 64324987297813)) (node (lf 1007709) (lf 93467615510536) (lf 1007709) (lf 1007709)) (lf 3326259)) (node (node (lf 720660063086346376) (lf 8264961079325340647440) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 4362592315) (lf 100067638165556) (lf 4362592315) (lf 4362592315)) (node (lf 1892515) (lf 10737877040) (lf 1892515) (lf 1892515)) (lf 3342691))) (node (node (node (lf 40133852274697) (lf 107214866432028) (lf 40133852274697) (lf 40133852274697)) (node (lf 8412526040113556504708) (lf 756691601501437980) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 972888033719779464) (lf 8265096210403906191418) (lf 972888033719779464) (lf 972888033719779464)) (lf 16577880247)) (node (node (lf 918828891648401546) (lf 15033172003) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 59926672416781) (lf 1135019264605519900) (lf 59926672416781) (lf 59926672416781)) (node (lf 134704738771141) (lf 14161362986) (lf 134704738771141) (lf 134704738771141)) (lf 3178773)) (node (node (lf 99516071190675) (lf 5829855753602429288464) (lf 99516071190675) (lf 99516071190675)) (node (lf 11437260579666835947558) (lf 109962437656616) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 1826971) (lf 87970325856268) (lf 1826971) (lf 1826971)) (lf 3326271)) (node (node (lf 12550660251) (lf 711652306021744664) (lf 12550660251) (lf 12550660251)) (node (lf 105565935550622) (lf 138550679928886) (lf 105565935550622) (lf 105565935550622)) (node (lf 6778560549) (lf 747687701855387684) (lf 6778560549) (lf 6778560549)) (lf 3375481)))) (node (node (node (node (lf 1597579) (lf 3506559) (lf 1597579) (lf 1597579)) (node (lf 105014032031887) (lf 6715371531134182948888) (lf 105014032031887) (lf 105014032031887)) (node (lf 46734412161093) (lf 116562057658446) (lf 46734412161093) (lf 46734412161093)) (node (lf 8255299691) (lf 91266444886054) (lf 8255299691) (lf 8255299691))) (node (node (lf 6198790635083801870468) (lf 13087604776) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57727649128487) (lf 810742494416699420) (lf 57727649128487) (lf 57727649128487)) (node (lf 14832738501) (lf 122604673761288) (lf 14832738501) (lf 14832738501)) (lf 1135045111048913082)) (node (node (lf 927828394254614662) (lf 878304194132918326) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 32439284441139) (lf 8264916051025648255006) (lf 32439284441139) (lf 32439284441139)) (node (lf 1728663) (lf 14161576004) (lf 1728663) (lf 1728663)) (lf 3490079)) (node (node (lf 3691241495) (lf 8264852992934283558928) (lf 3691241495) (lf 3691241495)) (node (lf 4362543157) (lf 7527109343968265453608) (lf 4362543157) (lf 4362543157)) (node (lf 15101305037) (lf 87970460139534) (lf 15101305037) (lf 15101305037)) (lf 3359055))) (node (node (node (lf 11074084997) (lf 878307490117713936) (lf 11074084997) (lf 11074084997)) (node (lf 1008894837821472912) (lf 112160387203096) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8412634141899923931268) (lf 7527136372163099492404) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577896691) (lf 7248216112) (lf 16577896691) (lf 16577896691))) (node (node (lf 10403045515) (lf 11544059948) (lf 10403045515) (lf 10403045515)) (node (lf 92919873962120) (lf 918833285130780700) (lf 92919873962120) (lf 92919873962120)) (node (lf 15101190345) (lf 1004407180038225934) (lf 15101190345) (lf 15101190345)) (lf 1843393)) (node (node (lf 88520417976457) (lf 1135014320964337722) (lf 88520417976457) (lf 88520417976457)) (node (lf 8929061900174174208146) (lf 9297969747952281223198) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 729161) (lf 747685508200841224) (lf 729161) (lf 729161)) (lf 3326251)) (node (node (lf 10330428896601853558792) (lf 123154966773776) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 138001528610987) (lf 100067101294636) (lf 138001528610987) (lf 138001528610987)) (node (lf 1843361) (lf 9932996628) (lf 1843361) (lf 1843361)) (lf 3375457))) (node (node (node (lf 11208302727) (lf 918817891967852568) (lf 11208302727) (lf 11208302727)) (node (lf 88255274378863047984037892) (lf 9297978751853001097240) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729259986953) (lf 7600923349557583544374) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104664576213) (lf 12751568958) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 81000834017453136196747268) (lf 12482797626) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1053936882281627786) (lf 1008908577555300380) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 680003) (lf 116011228725310) (lf 680003) (lf 680003)) (lf 3227913)) (node (node (lf 15944596496403) (lf 1135019269370642508) (lf 15944596496403) (lf 15944596496403)) (node (lf 134702322573461) (lf 7822320294045380313118) (lf 134702322573461) (lf 134702322573461)) (node (lf 679963) (lf 97865662087176) (lf 679963) (lf 679963)) (lf 3424567)) (node (node (lf 972865490711134344) (lf 9297996761853464100880) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 34638576148511) (lf 112162266251316) (lf 34638576148511) (lf 34638576148511)) (node (lf 1990851) (lf 11946688562) (lf 1990851) (lf 1990851)) (lf 3309929))) (node (node (node (lf 79791760605864921497911300) (lf 109964249595932) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 100616656707719) (lf 819741997224149020) (lf 100616656707719) (lf 100616656707719)) (node (lf 13893214411) (lf 7822320312737077985344) (lf 13893214411) (lf 13893214411)) (lf 7047159865)) (node (node (lf 17043571204107) (lf 16912449571) (lf 17043571204107) (lf 17043571204107)) (node (lf 95119165653132) (lf 1135023662652096540) (lf 95119165653132) (lf 95119165653132)) (node (lf 9003002018649834406036) (lf 1728560) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3277079)) (node (node (lf 117108257235077) (lf 8264825971336519286800) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015642841255) (lf 123156577386536) (lf 105015642841255) (lf 105015642841255)) (node (lf 2056395) (lf 90169349013516) (lf 2056395) (lf 2056395)) (lf 3440961)) (node (node (lf 10478164980977407000588) (lf 810731499300290584) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1441187619047669808) (lf 113262180548666) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1892455) (lf 11006246948) (lf 1892455) (lf 1892455)) (lf 3473785))))) (node (node (node (node (node (lf 1106053) (lf 3375485) (lf 1106053) (lf 1106053)) (node (lf 1302559) (lf 927825091356753944) (lf 1302559) (lf 1302559)) (node (lf 175926222979120) (lf 112163071557696) (lf 175926222979120) (lf 175926222979120)) (node (lf 16577781927) (lf 90166933258276) (lf 16577781927) (lf 16577781927))) (node (node (lf 110510650499207) (lf 138549404860444) (lf 110510650499207) (lf 110510650499207)) (node (lf 1035927981128999074) (lf 1008893184392282140) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1679437) (lf 8265069192104676802624) (lf 1679437) (lf 1679437)) (lf 2056315)) (node (node (lf 9961593089371192508422) (lf 819754092724666420) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 11611177100) (lf 6862945487022662680606) (lf 11611177100) (lf 11611177100)) (node (lf 680007) (lf 14161428530) (lf 680007) (lf 680007)) (lf 3522841)) (node (node (lf 954862087250813074) (lf 819734300642738192) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1107989974220062870) (lf 7527082322370501181480) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6510321749) (lf 76969572433932) (lf 6510321749) (lf 6510321749)) (lf 3178821))) (node (node (node (lf 1409359877) (lf 711647910458277904) (lf 1409359877) (lf 1409359877)) (node (lf 8191210140077751713934) (lf 94568200896536) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 46734412128261) (lf 138553498501216) (lf 46734412128261) (lf 46734412128261)) (node (lf 137454725709994) (lf 11408965674) (lf 137454725709994) (lf 137454725709994))) (node (node (lf 7379454317793767399556) (lf 878301994170105896) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 26940786647049) (lf 12885426204) (lf 26940786647049) (lf 26940786647049)) (node (lf 1695823) (lf 950340894631034892) (lf 1695823) (lf 1695823)) (lf 1711436586065690716)) (node (node (lf 26939175837705) (lf 1008906378532012067) (lf 26939175837705) (lf 26939175837705)) (node (lf 92487031319405306755432466) (lf 109961766567966) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1630359) (lf 1826924) (lf 1630359) (lf 1630359)) (lf 3260709)) (node (node (lf 10268893319) (lf 8264898028930557345808) (lf 10268893319) (lf 10268893319)) (node (lf 4362543129) (lf 7379562412976084877352) (lf 4362543129) (lf 4362543129)) (node (lf 1135030266232471756) (lf 9530343438) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3391829))) (node (node (node (lf 11074183301) (lf 107212584484888) (lf 11074183301) (lf 11074183301)) (node (lf 319523) (lf 6715425574329711493144) (lf 319523) (lf 319523)) (node (lf 4899528711) (lf 9298059832039456702516) (lf 4899528711) (lf 4899528711)) (node (lf 2007157) (lf 16375513136) (lf 2007157) (lf 2007157))) (node (node (lf 1155085) (lf 954870334929666092) (lf 1155085) (lf 1155085)) (node (lf 1400875) (lf 837769590141796380) (lf 1400875) (lf 1400875)) (node (lf 15101173961) (lf 116008409726996) (lf 15101173961) (lf 15101173961)) (lf 3227907)) (node (node (lf 1204243) (lf 954868685058244672) (lf 1204243) (lf 1204243)) (node (lf 64325255864371) (lf 9297978755151535980574) (lf 64325255864371) (lf 64325255864371)) (node (lf 14564368537) (lf 738665108900970504) (lf 14564368537) (lf 14564368537)) (lf 3244337)) (node (node (lf 88520954929301) (lf 7379508356586416799760) (lf 88520954929301) (lf 88520954929301)) (node (lf 1126004372998078618) (lf 113261241024556) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1925349) (lf 90170691747876) (lf 1925349) (lf 1925349)) (lf 3514795))) (node (node (node (lf 11208417415) (lf 1135014318682636312) (lf 11208417415) (lf 11208417415)) (node (lf 125906229469349) (lf 8264979098121896673304) (lf 125906229469349) (lf 125906229469349)) (node (lf 12101532535098123534344) (lf 9298077847537477845046) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 139104664330421)) (node (node (lf 95117487743109) (lf 13087801408) (lf 95117487743109) (lf 95117487743109)) (node (lf 26941055131661) (lf 954868679756480540) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728659) (lf 14161313828) (lf 1728659) (lf 1728659)) (lf 3244301)) (node (node (lf 46732801155093) (lf 1135023662652096579) (lf 46732801155093) (lf 46732801155093)) (node (lf 1098977826827436180) (lf 9298113863140357341214) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1827037) (lf 9127657480) (lf 1827037) (lf 1827037)) (lf 3359035)) (node (node (lf 1946378251) (lf 7527172381168909221904) (lf 1946378251) (lf 1946378251)) (node (lf 106115691405495) (lf 102266795671606) (lf 106115691405495) (lf 106115691405495)) (node (lf 7852597349) (lf 12751994942) (lf 7852597349) (lf 7852597349)) (lf 3309933)))) (node (node (node (node (lf 1597573) (lf 3506557) (lf 1597573) (lf 1597573)) (node (lf 1288063580368977934) (lf 86871619387416) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 565315) (lf 138551351017536) (lf 565315) (lf 565315)) (node (lf 7047274537) (lf 11006738468) (lf 7047274537) (lf 7047274537))) (node (node (lf 92918464454789) (lf 13087522846) (lf 92918464454789) (lf 92918464454789)) (node (lf 1384489) (lf 819747494782369820) (lf 1384489) (lf 1384489)) (node (lf 12249124504285601153092) (lf 9298113886230101524552) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 1007723)) (node (node (lf 113810124955787) (lf 918841538447507508) (lf 113810124955787) (lf 113810124955787)) (node (lf 35737416572945) (lf 8264898036627138740254) (lf 35737416572945) (lf 35737416572945)) (node (lf 1777875) (lf 116011227922488) (lf 1777875) (lf 1777875)) (lf 3473693)) (node (node (lf 1677910035) (lf 1134986279256293392) (lf 1677910035) (lf 1677910035)) (node (lf 3825655861) (lf 6863008542915004121128) (lf 3825655861) (lf 3825655861)) (node (lf 6241820749) (lf 76973062160396) (lf 6241820749) (lf 6241820749)) (lf 3408201))) (node (node (node (lf 2483134469) (lf 13087408144) (lf 2483134469) (lf 2483134469)) (node (lf 106113677910161) (lf 8264916047727113371672) (lf 106113677910161) (lf 106113677910161)) (node (lf 117111747322053) (lf 7527091336166825705524) (lf 117111747322053) (lf 117111747322053)) (node (lf 13429788191944845590572) (lf 11409358890) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 2885804043) (lf 954855485616750627) (lf 2885804043) (lf 2885804043)) (node (lf 57727112224777) (lf 14227767324) (lf 57727112224777) (lf 57727112224777)) (node (lf 1504262753983479878) (lf 116007872823308) (lf 1504262753983479878) (lf 1504262753983479878)) (lf 139105000128732)) (node (node (lf 1225005488064790536) (lf 1135014320695902262) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 133602945179827) (lf 138549069316126) (lf 133602945179827) (lf 133602945179827)) (node (lf 6510288981) (lf 14966161512) (lf 6510288981) (lf 6510288981)) (lf 3227943)) (node (node (lf 10671546503) (lf 8264916043329066860560) (lf 10671546503) (lf 10671546503)) (node (lf 34638576115755) (lf 8265006128515753967656) (lf 34638576115755) (lf 34638576115755)) (node (lf 1843297) (lf 1098966279941685268) (lf 1843297) (lf 1843297)) (lf 3539285))) (node (node (node (lf 1006706695) (lf 878300893584719896) (lf 1006706695) (lf 1006706695)) (node (lf 1368227) (lf 7822230218754297856024) (lf 1368227) (lf 1368227)) (node (lf 15503794375) (lf 8265096207105371308084) (lf 15503794375) (lf 15503794375)) (node (lf 8389566565) (lf 12751192120) (lf 8389566565) (lf 8389566565))) (node (node (lf 42333143932939) (lf 13087703092) (lf 42333143932939) (lf 42333143932939)) (node (lf 10994736881380117200906) (lf 954863182198259740) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1679505) (lf 14966587440) (lf 1679505) (lf 1679505)) (lf 3293443)) (node (node (lf 10134659219) (lf 918844288233209928) (lf 10134659219) (lf 10134659219)) (node (lf 31339638464533) (lf 7822257243650597011486) (lf 31339638464533) (lf 31339638464533)) (node (lf 1008925627771322520) (lf 747672308692598792) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3195187)) (node (node (lf 119307817394325) (lf 9297969740255699828752) (lf 119307817394325) (lf 119307817394325)) (node (lf 1564735) (lf 7527082324569524437036) (lf 1564735) (lf 1564735)) (node (lf 1925351) (lf 11141382182) (lf 1925351) (lf 1925351)) (lf 3228003))) (node (node (node (lf 13745036271623) (lf 107214463729692) (lf 13745036271623) (lf 13745036271623)) (node (lf 8412526040113757855906) (lf 9298077831044803428376) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14564270277) (lf 7822284280641524072506) (lf 14564270277) (lf 14564270277)) (lf 1135041812513849524)) (node (node (lf 774698310208405636) (lf 14227767331) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 59926403964941) (lf 1008916274136809500) (lf 59926403964941) (lf 59926403964941)) (node (lf 102762974726248130400632900) (lf 14161330214) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3457297)) (node (node (lf 83417800140907063963435012) (lf 1135030259721961539) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 31339772796967) (lf 100066832859176) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810587) (lf 666609713886167052) (lf 1810587) (lf 1810587)) (lf 3211583)) (node (node (lf 3959676955) (lf 9298086833846011674640) (lf 3959676955) (lf 3959676955)) (node (lf 105565935583414) (lf 113261912113206) (lf 105565935583414) (lf 105565935583414)) (node (lf 7315693637) (lf 1310830) (lf 7315693637) (lf 7315693637)) (lf 3342703)))) (node (node (node (node (lf 1597575) (lf 3408255) (lf 1597575) (lf 1597575)) (node (lf 105014166282395) (lf 8264852997332330070040) (lf 105014166282395) (lf 105014166282395)) (node (lf 1630403) (lf 116561923440716) (lf 1630403) (lf 1630403)) (node (lf 1925227) (lf 91266444820518) (lf 1925227) (lf 1925227))) (node (node (lf 110511187435657) (lf 1008913529518686238) (lf 110511187435657) (lf 110511187435657)) (node (lf 57727112241189) (lf 1008898681950502940) (lf 57727112241189) (lf 57727112241189)) (node (lf 13758980293) (lf 122606285029384) (lf 13758980293) (lf 13758980293)) (lf 16980598971)) (node (node (lf 927820697673220230) (lf 1008905279020490804) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1369129474381381648) (lf 6715389548831227346974) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 1777815) (lf 14161526846) (lf 1777815) (lf 1777815)) (lf 3408159)) (node (node (lf 2080563219) (lf 6641539514444890226704) (lf 2080563219) (lf 2080563219)) (node (lf 3825655849) (lf 8264961092519480180776) (lf 3825655849) (lf 3825655849)) (node (lf 6241755165) (lf 9396125708) (lf 6241755165) (lf 6241755165)) (lf 3440973))) (node (node (node (lf 4630814725) (lf 878301992559493136) (lf 4630814725) (lf 4630814725)) (node (lf 123705863905425) (lf 102264782405656) (lf 123705863905425) (lf 123705863905425)) (node (lf 117111747289221) (lf 7822257255745224917044) (lf 117111747289221) (lf 117111747289221)) (node (lf 1648378493627318350) (lf 97863783039024) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 10403029131) (lf 1008898681950724136) (lf 10403029131) (lf 10403029131)) (node (lf 57728185999369) (lf 837768490630152220) (lf 57728185999369) (lf 57728185999369)) (node (lf 999912930287337614) (lf 116008006647822) (lf 999912930287337614) (lf 999912930287337614)) (lf 2072801)) (node (node (lf 88520417992841) (lf 918841538850160698) (lf 88520417992841) (lf 88520417992841)) (node (lf 133603213631667) (lf 7379508364282998194206) (lf 133603213631667) (lf 133603213631667)) (node (lf 6510288969) (lf 76974940848136) (lf 6510288969) (lf 6510288969)) (lf 3162411)) (node (node (lf 31337759301653) (lf 105562780467216) (lf 31337759301653) (lf 31337759301653)) (node (lf 105015911276715) (lf 9298113868637915480104) (lf 105015911276715) (lf 105015911276715)) (node (lf 23623114844) (lf 81371108605972) (lf 23623114844) (lf 23623114844)) (lf 3359067))) (node (node (node (lf 4765048839) (lf 878304192119652376) (lf 4765048839) (lf 4765048839)) (node (lf 29140078370853) (lf 7527091320773662916632) (lf 29140078370853) (lf 29140078370853)) (node (lf 1646665) (lf 8264979114614571089974) (lf 1646665) (lf 1646665)) (node (lf 7852564533) (lf 901176) (lf 7852564533) (lf 7852564533))) (node (node (lf 42334217707533) (lf 13087719478) (lf 42334217707533) (lf 42334217707533)) (node (lf 129205167022219) (lf 900822184887795740) (lf 129205167022219) (lf 129205167022219)) (node (lf 1843345) (lf 1310803) (lf 1843345) (lf 1843345)) (lf 3547567)) (node (node (lf 12013756563) (lf 1135017070347386952) (lf 12013756563) (lf 12013756563)) (node (lf 11363446580124630417428) (lf 7822284265248361283614) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 761883) (lf 74770549178376) (lf 761883) (lf 761883)) (lf 3391797)) (node (node (lf 7969714099905612644488) (lf 9297978747454954586128) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 35738356211743) (lf 102266661453876) (lf 35738356211743) (lf 35738356211743)) (node (lf 1990891) (lf 1310768) (lf 1990891) (lf 1990891)) (lf 3178857))) (node (node (node (lf 40134926016521) (lf 105557411520540) (lf 40134926016521) (lf 40134926016521)) (node (lf 1368103) (lf 774706000279355420) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 9298113878533520130106) (lf 1663051) (lf 1663051)) (lf 16577781943)) (node (node (lf 918828891447050372) (lf 15033720928) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 59926403915789) (lf 954876376337989660) (lf 59926403915789) (lf 59926403915789)) (node (lf 134704470204565) (lf 14966669354) (lf 134704470204565) (lf 134704470204565)) (lf 3227925)) (node (node (lf 117108257235091) (lf 83572547584016) (lf 117108257235091) (lf 117108257235091)) (node (lf 11437260579666835947542) (lf 112161460944936) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 1728715) (lf 87970325921804) (lf 1728715) (lf 1728715)) (lf 3350935)) (node (node (lf 12550627475) (lf 756688302966538264) (lf 12550627475) (lf 12550627475)) (node (lf 105015844192414) (lf 105565599039546) (lf 105015844192414) (lf 105015844192414)) (node (lf 16443547845) (lf 747687705076613156) (lf 16443547845) (lf 16443547845)) (lf 3408249)))) (node (node (node (node (lf 1335443) (lf 3539327) (lf 1335443) (lf 1335443)) (node (lf 8191075032088930599054) (lf 7084306412609045069848) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 55530505183301) (lf 123159127523406) (lf 55530505183301) (lf 55530505183301)) (node (lf 7449960491) (lf 11140923430) (lf 7449960491) (lf 7449960491))) (node (node (lf 7379382255801213173892) (lf 810740295393411107) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 31338833174537) (lf 837764092583575580) (lf 31338833174537) (lf 31338833174537)) (node (lf 13758931085) (lf 14161084424) (lf 13758931085) (lf 13758931085)) (lf 2072701)) (node (node (lf 1187857) (lf 878307492667850806) (lf 1187857) (lf 1187857)) (node (lf 63225878454323) (lf 98966650126366) (lf 63225878454323) (lf 63225878454323)) (node (lf 1827015) (lf 1728616) (lf 1827015) (lf 1827015)) (lf 3522847)) (node (node (lf 3691175943) (lf 9297870661063897497616) (lf 3691175943) (lf 3691175943)) (node (lf 31339638497305) (lf 7600896320263237877800) (lf 31339638497305) (lf 31339638497305)) (node (lf 16980386013) (lf 10738581518) (lf 16980386013) (lf 16980386013)) (lf 3440975))) (node (node (node (lf 13221568645) (lf 918841536031588368) (lf 13221568645) (lf 13221568645)) (node (lf 1008911880453079192) (lf 113259898847256) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8412670170696942895236) (lf 7600923348458071916596) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16846332147) (lf 12751192112) (lf 16846332147) (lf 16846332147))) (node (node (lf 11476787339) (lf 11543273516) (lf 11476787339) (lf 11476787339)) (node (lf 11342758052) (lf 927840484519739420) (lf 11342758052) (lf 11342758052)) (node (lf 1695945) (lf 1098994317085540366) (lf 1695945) (lf 1695945)) (lf 16913268928)) (node (node (lf 9731940489) (lf 900825489529700416) (lf 9731940489) (lf 9731940489)) (node (lf 8929061901273685835922) (lf 6863008537417445982238) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5973286937) (lf 87970057420808) (lf 5973286937) (lf 5973286937)) (lf 3375405)) (node (node (lf 10330573011789929414664) (lf 138548129792016) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 102816351084699) (lf 102266124582956) (lf 102816351084699) (lf 102816351084699)) (node (lf 942181) (lf 134150351650836) (lf 942181) (lf 942181)) (lf 3408225))) (node (node (node (lf 13355786375) (lf 918817891968114712) (lf 13355786375) (lf 13355786375)) (node (lf 99517413531813) (lf 7084387477402337886232) (lf 99517413531813) (lf 99517413531813)) (node (lf 57730333745221) (lf 7822284278442500816950) (lf 57730333745221) (lf 57730333745221)) (node (lf 139104664576181) (lf 13154222148) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 81000834017453136398098436) (lf 13087752250) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 8633913990596238000266) (lf 1135009369000722460) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 942163) (lf 14966587502) (lf 942163) (lf 942163)) (lf 3293449)) (node (node (lf 46731190509587) (lf 1008922871206674467) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702322458773) (lf 8265042151815214858270) (lf 134702322458773) (lf 134702322458773)) (node (lf 1007691) (lf 9127264264) (lf 1007691) (lf 1007691)) (lf 3506487)) (node (node (lf 972865490711117960) (lf 7379562399781945344016) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 4228341815) (lf 113261777895476) (lf 4228341815) (lf 4228341815)) (node (lf 1990819) (lf 97867273175090) (lf 1990819) (lf 1990819)) (lf 3342697))) (node (node (node (lf 79791760605869320014209030) (lf 112163272884252) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 127005875314855) (lf 837756396002066460) (lf 127005875314855) (lf 127005875314855)) (node (lf 15772262603) (lf 9298059838636526469184) (lf 15772262603) (lf 15772262603)) (lf 206715971502168)) (node (node (lf 43431850270731) (lf 16912769148) (lf 43431850270731) (lf 43431850270731)) (node (lf 11611226276) (lf 1135030259721961500) (lf 11611226276) (lf 11611226276)) (node (lf 9002984002601856041108) (lf 1826864) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3375385)) (node (node (lf 117110136316053) (lf 9297843639466133225488) (lf 117110136316053) (lf 117110136316053)) (node (lf 855784546461073558) (lf 138549740404776) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1663131) (lf 91268860657676) (lf 1663131) (lf 1663131)) (lf 3473729)) (node (node (lf 1279072873654468628) (lf 837753097467166744) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1441187619047669808) (lf 116560715481146) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7449944167) (lf 90166933192740) (lf 7449944167) (lf 7449944167)) (lf 3506553))))))
set_option maxRecDepth 524288 in
private def p30833 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f1c40750098b2605940c88f42a00f1a2c802c6530d493a3e747820aa00706a4800c54703b13ffe2b6856f078d3ff626d8ffb8ca213ca7b1c5ad1ec53fe61ea8f5e9e4f082c79384049fef3c942014f818ade159c7c04ff5812e3ab27f9cea90fed3fc6046808300453fbe32c86829fdb07740ec803b1f793ce629c858b1e711d6e1bb83b10eb61da640587689fd700e40794fe9902a1d627f3cf6b0fe93f9622287b1902a1ec42864fe386360dda7f0cf7108093f7e2b18f6489fb151c27e47838f0a1e0a7eec81b0f431fc43d04fdb82ca19447a14fd982b6191c1b24fd782ca07027ddc3e31f753f5632986829cff0e3c73f4fd38a723f462c685b49f9f1a441ef8f7e9f9b0f44200414d86ea0dec0a683269f970c741e24fc982fe13f27e3c32b06c93f1673780229f871a247b24fc182c607fa7dfc075037d3c7e78f88129f7316b47dc4fbd8b5a0fac7de805b04493ef62d683eb1f0609740f880229f771a247d3cfa71ce53ee61f48e809f6f20544098f669f6b16342d84f0f89c23c3a7d9c5b103223ec63e4820b0e3f1e1438f4faf9bc237c41a88dc48ebb1fec3ae4fad8b1a14ec2d881c11f571f047d4c7fb0e053e9e7468f649e533ca41054fa58d123d727d1c50d0dfe20543d84fa18aae16d27aec3d91eba3d9a792cf2510253e562c68f949f0b3e1438a4f6f8082060c00c80f68e3b1c747b784029f3f13842d084fc9f3b138427e4f9b885e13e27ccc4e109f13e5e3e387c49f2b14ec7b9cf730b693e4e0f481fe9f2307fc7c7c70b0e013c860f181911e42082a053ce93038102960528007014d3cee26d8f3a9f1b0cac1e14f8b8d161a927c4c32b078d3e1e1c683769f0b20543de4f838b5a0fac7c0c1b104413dfe2da8f7d8f7a3dee40a88130d653de62cc8f609eef1f1c38881fe9eeb07cc084821e9e8714d426d8f428ec31e143b04f7388023dc63e28f6f8f8e1e027a2c15b06c11e9e7a287a69edb1ef47b5c81510253da619583829ecf0f643594f6587c61aca7b1c3ed03623a027b0c3db1e7d3d7e3598f5d902620547adc77908013d660f7868b033a0c741ee83b10ed2202c38b820a9eaf0f6479f4f55901620227a9c80d0f5213ca7a8c7bf1ced3d3e3d687c7101e1a927a6c0d500ea34d27a5c80b0f1d1ea63fd87a89e93164c7a3c4db0a5e13cc7558e769e8b202c40b4f4389e607047a0c7a710161c0279fc6891e463cf6404880b102e1aca79dc4f30f521fec38681fe9e731a942da8e9d9d3a202279bc1a903b13cd62b186a49e67191c3524f318f8e1c72385c80b0e153cbe3418f2d8f8a1f1c3ff4f2b87ae3a0c794c4011e4f1c54792c8150ef13c8e34486a49e4307fc38a8f1f902a1c2278ec1a51d0109760f98220806f00dc12e4f1b8b4210bc27d4f19874e15040e146098c12181c29545db8bb6173c02e82889e2f010407b47058ffe1f1c38240f9817203ba07ac0f5001203e2789c2531e253c562fb866c9e27054c1ae8ed09e2302bc1664f0f8b3613f2786c0bf05b910b6207848d08591c8676c87209e171cac390442b881e13b42154f0984a6173c2eb828d00260cfa783c2530022006414685d1067d3c1630c862e9e0713b45f04f018a8a14aa758c0491d611f6e3f987da9dff07e40fb80229dfb1cec3648ec68d831b040024efb82460c4277cc1f7078d1b1636280048e9b188c2c146e78dee1fcc373470790061d3236bc6d70e0d3bde30c85ff0c5e170c3f088030f95110620a84409deb01a42954ecb80c60a223f4c24d1d951b5636a87e88e57200c3954ef3849a012c2fd82728e5f1f8431846c98d921cba39bc5c30daa1f52361c7370d863bc63a183129ddf0c4c776c72b10061d0a775c5e100460a0c2f080230cee3ba60d983869dcf0064168833c9dcb09342fc864104ea002c19d4ee38c8219b2770c3fb06253b7e3968739900a1ce276ec00700120a242e782dc8ea3052c19146cd8d9a1d423b1c74d10061d8a372ced90dc93b6e20a804b0bf610f237dc415009617ec21f46d182e21b4437d4ed990061cda76bc72d0e9f20143a74ed58a2e0e1a374c7bb0dd13b4e373878b8fe61e2a768c64106793b3e126804b0bf609c2766c7e50e4b1fcc3924ecb8bf2190419e800b04e91f3e36487cf0b853b2639b88030fc13b1e124805304f53b1640a87148237143438c87fb0f65046608c801102353b0e320835b0ce13b061d28393074e287275fc3970752295275ec0510c0609ea75dc0c50b053ae634287fd880a1fe43fd877c8f271ff43f887929d6f188c16e4eb58d361a642f04e879d0e089c759c1f300453ac620a84f70bee1102757c54d03b53ab62a681dc9d571efc754c80b0f4d3a9e2c984f103fa3a963d487fb0e193a8e2c681fd1d4316cc74fc70b1d3b202c3df4e9b88f21242242c485096d3a660bf81da9d2f1a5c3574e959a9a355c1508d5a9d271c5440a86fe9d2307bc348820d1d1f1acc746c71d0f8e20721e2c1e90761077e312858283ab077c28b81d487870f142c083c29d17186c3174e898bfe187c31b4e87835607c41134e85873a1002741c1e31cf13a060fa82209cff0c741bb4e7d813611d273dc54107321a0a73cc3d71ce539de2978e758b0e16d2739c19d041539c62c484908b6314ec2d84e6f816e02ec2c14e6d8bb6171c02382749cd7054c19d4e69848a0972733c04101e1) (ReplayFast.packedGroup 6 0x1f7a3c6c7770f191b7e3dd86de83431fb40d047738fda1dca37cc7ed0df11ece40187b28d83200c36047b590061faa3b6c8030ed9170e3e885c28f671f2c2e146fd8fa6170a371c7cd0b8515963db85648db31ee42b2450d8f661432369c7b50a19068637e81a081671b8c05940598db20162002c6d300091b2e36580048d8f1b1c002502f8d2207bc81750cf80320cf278dc5450b423c6a866c1a5044113e62d184f884bb16b412e4f1d8b5a3c72786c2511e193b2e1278eca9d8717e47614ed184a63b423f4c35b0fd13b961ad8ee49d6f094475b44858b56121213ac24d04e909ce12682728873105421c443f882a10fa322c4e50c890566273815884df09341374271849a09c2136c24d04d90a2e127828a851b093c14642d984a20b62144c24f05110a1e1278286850b093c142450189c2140227dc4e109f513fe27084fe8877105421d443d882a10f222ac41708a90b8612882e085b7094416d42df84a20b7a16ec25105b912de2d584b6867b094c19e433f84a60cfa19dc25306750ce612983389cd7094c73542258b5a089210fc5ad043d3a062d68e80844316b411042238b5a088a813c3ed204d432e0d181d6a19300fc04e42278b5a089a863c44f0a55431610490c38ac212c2860c1950a7642fe0e190bd9f5616c285dcf75004542e67f38682a16f162c3449092a16b06541bd44f989c2198c27c444d8b56113429550b386a60d5470150b183b207740bb8ff09eeb16b47ba50af87da06c41c14f538cb63d4a856c5991f25429632d90a4a157078c7dd479b901e1f1c3cd4f5389b616647a950a98f5a203a7a5c4451d3611947a587949ea71a940b68f528f8b16c43e287c70ffe429a084c1090216008a7fdc5410b323fea853c54107524212852c5991e75424e29c9092a1470e5c34150a18d163ce284fc3810d493e467c881bca13b08b40ec509b8afe189a84cc22d1ec5425e2d4822d1e39425634485990ca6424e40486a4a1231fdc33f508f82fe400a846c1910415422e2c981651f2542260ad8f9ca10f056c0ec4f259e4a0ffa842c6130d09420e34a86930bc142062b785810d5d1e463fd8790a0ff3eac0de47038e061fec83ec77d080141ee82f83fc8e271e14389437597820dd45b58bbf074a3fe63488ff8a0f31a147bd87f4a0ef1a441ea8f7ea0eb3cb434250738d220f7c35950718b1a1a44837c1e907c241b67bf85051d1d3f2e34883df1f9541ae29c90698d220f847bf5067872e1a12832c61300ee107423448bd8a8e22f2831c12d056204aa074c0e9004513c626d84f0a0c303541004fd79fae101a7a1c1630b2619647a143758d6e0dd282fc70b0ef541761d28404a03f165c80f505b849a0d8a79dc16d1e7541660238184a08705b40ff481386c6410c1b2437586ea2f2a38ac3db074a06442a088130e291b3e00287bb0d9d415e2c681e31f6522f633388bca0ab06440e044fd89c2168c27e437586ea2f047e987c50f8e1e045b59053874a41461ed8400a09f3a0c5de504d80e6070a825c15b03fd41261958362a08f0f8c739504589b6056c2795043808e09c2820c3cf207940fe0ad80c703f90dd635b83748f5b1f1c3d646f38f0a1bca3cec8150f3940f634b8f88838b00e407741bd838a14140de4fe18ac615540ff4fd783823f267d4877c9d2b163423c8e950dda1bbc40a87f10f3a1f0c25885030b653e6e282837a9ee3136c299816d0cb2164c2794f1b89c23e6a74ac0d50259386e2708f1a9c0b184c29e8077088a119a6b0c783080d2f461ec8400963b3f4c7b88e8489f310c427c4b1783c207fa4d6c5351fad22f627085a31f911d560d285ad0452087c0ee81d902121d52446ce17056e3a523aac1751fe10dd65e0875516262dac1d2869703ea0f1c1e4825306360dd48138f63065602fc4468243026e0b742e3826f1c72357c1538e02911b08a44d48bcb11170c3c3eac3a50eb33f4c3e287c70f02101a1bac37507b22ef21bacb6b074a0dd43ea8bd1145e15040ca83770eb2204e40a87790fea1bfc2028685056a070a3eac3a50a723f4c3e287c70f021ffc2028685056a0a741548d611c36381402e828b007a171413843758b5a3c741148bcb074a14e47e987bd0f8a20543e387590f021ffc2028685061e0a741ba89ac8eab1d541f68b128eab0f3c5b583a5075a22f4445888d163a2c5c29c8fd30f7a1f1440a87c70eb2204c3c087ff0d663a1420286830d0a1a3434785e70c1e0a742e1814d0faa1ddc3aa48bd879e2dac1d281f5117a2f2c7ca8a26917b0f3c5b588bd04523f8245ec1a516d616b410f88bd1fc30e944d48bcb061e34f67f08fd2917b042c5b583a5117a2f2c14285391fa61f143e387810ffe10143428613056a0a745e180971a7940ee0ca83790546070a81cc5a50d5d40de0c88f28a06b05940ff503389c23f22404c68307030e0440450318b32058c7e08f8f038140be1f08e8ea0231504808502d8a82166426d81650ca213cc7f9cff30d0540ae34490249ff7136c0b28ffaa05306040bc8022a04f16b40d881f5044d40963298f38a04707a47e050218b461aba80fc0d503f9407623e8582a03715fc25250198a7239dc32c8f2ea02f05ec01150158b161a247bf47158e2a204c10590138ac61aca808c1c1201f1c14341500d82da164c32c8f3a8703202c3fb437f86fe14a41c0500b8e22)) (q (ReplayFast.packedGroup 6 0x37e28ffc2e505e638c28fec2ed1c8947ee1738d7ca3f3174433851f7808e47d62fc8274a3df14e48f740a78322029c84651f38aaa16d28f8c6b51eda16ca8f7c5330a8229c28f6c58f09e547ae0ca81c0a3d319642c790d8a3cf107427851e5a1523c8a8f1c3e317e13d9634486531ec9478632990b98d1242e435951dfa2de1a0a8eec7b90d09476e1e38eb707851eae20e87aaa3b3155c8ebc5551d1d475616985e08ec31d8440f50db8a66436a8e9c1952021474673d8fe720e5473e4049006a39b1ce43a24d9b83d216641004d399ad634e40938d9aa39714e475151c98a723a828aac58d22a9471e2c68fd31d3e45528e2c09b03523ab2518ca311791470e0b18fac9d93186c2f686311d9209228e0c3e320ad0e360b1838c9e7b1a241f08f3d1f7946fe1f3832b1ffd28c65e086bd14613aae7558f70a37b0ea47a8c0730379062e3858f50830f062c0058186a37701b416251b981aa3a8a8dbc1651f59469e328868294632f0435c8a9b0b26469c5178a311cee1a243df8f55236b194435251a7979a3fec75487bf234d46ce7de8f550e2d46c6004809ea35f3d5435251ad82c60e8c7d6400581aa0324214878d000946ae02180eea35302fc01151a79cee2f2a8d2c73700de00128d1c3eb0d35468674f8fb4a33f0e8c80c519d8c8219c28cdc27705850e361c681c0a09b0ea482651998c8e1ee473d5197a21e1ef28cac4190b05464e2fc866a9d1b3a3435a51918792463e31280c505b93da628b851507ce3da28c6c75f0eba3cc47efc8191fbd462e0fa903ca0b30cac81e836506c6054482c5189808609d28c3cf2d1cf54616080812a8413040410451838f823ea43de8fe9032a07040e1815b00da0d941619181863609dc1bc513583de44d274cc0731d31411e0f19046a2ff078c10550d7833a435a8bec10121ed1eae2c78e9b0f5613ba8bdc68b0ac945e63c8850d08ce06348b147a38f461c7c10651778a1a20628bac7091d8a1e748a0d141041145ce2e8866c8ed70ec43b588108903120425251719d4245528b7c7ff22db3e5c2da516b8c7e19b28b4c0b501dd459e1c78682a2cb1ee4341516380da07728b0c1a903b9457e7ba8804a2bb02240d381d6a2b71efc86fc70b1eaa437a8acc55f0925455e3dc867ea2ab078c0ff515388f215928a8c52903b1439e2c3852f083a439a8a7c61320cd453689586ae8e5f1ecc397514b8c2619fa8a4c09503a9451e04a81dc8c8b0cdc32251458bf611023e1c7a10f85450e0d281dca283142c258513f87ba07bc739513d80ba0afa89dc70101aa445a89cc195073226b289bc57d0d5d44d61f0908ca267011421e4fdd895e3f7435851319d220b12897c0b501e544b63c88464a1ff14fc3238501083611a487f8464a25715f4252512984fe19dc30551278b7a090a892c03f013d448e06384a48f3303ec11347498d9e1d22387c7990e1d435e0f790d6a243004c0c1511f8f421c6a88ec68921dd446e8418582a08b191c822511987461a0a88bc5970e161e540fe85610921445602080eea2273dc432c8ff2a22319d41978644a21f3b147b58fdf9fbe411a886c8171eaa3ef2885c54122151a6e0fa832b204e0f1c1e1869b1e19442e1d19094a2131eec3ec51078d121ac27b2cf651fce39ea882c1f5044d440e01d809ea20300640c150dd8ba219aa862c1ad21b91e7e38c879f21891c1687c87051cf543be1f190ef1ec943fe285867b038543f634886b2a113191c84450fb87321a1287cc1950732070a87bc445096143d637187d8a1e700fc21d50f188fe160a40ac1b3102943be40e8f31041d43b60c881e3041143ae75584eea1d316342da81e30f7a3b1410447ab8f321eaa873c4f11d521efc2d950e58356008a871c6890d65438610f81f507dd437e7f086a4a1bb0cb40ac46738bee10f2337c6730b9219ba86dc6510b2243667f984f2a1af1a441ee8e8ea1ab11e425850d38b0e1944868c5b31d5613ca860c1ab02b142c61e78226a1271404832cedb06d11bf636786fca0771ee42a086849f7b16647c54f478a8205947fd8f41037d3ba613e8ee89e771b0437a4f11809617ec13a4f059d8a1ef42dc4ee788ba1a1276ec70b0fbd3afe195837e9d7b012421e4ea782b63e7a74cc39521813a4601d803f09f53a1e323815b09fd2f4602384fe902b06b4011480b872a40ea402c5472161200e2c590928ff7164c79d47f983623ef23f9c5ad1d0d1fc626d8ea68fdf14c483247ed8b0e3d1a3f5c39317a11f8e29c8fce8fbf16647e045f587c23a4201bc5f5006d1f4e2cc8f228fa3179478247cd848e3c42216c5ef08591f2e1d28ebe8037006c773475184961d423e3c2a31d791e161288edc8653151c74c432784960ca2192c24b06490c8e1258326859b092c191427b848e09ea13cc24704f1092612482cc8593092416442cb84920b2a167c249059d10a6207842884b7091412d44f389b613ca277c4db09dd096612282588ed71e143b547358f0a1cd2369c7c70da51bc63e386f08e231f1c38846c78fe61b1a37bc7f30ded1b763f986dc8dc7201437146c5900a1b123c4c8050f111c8e40287228f7720143f147998fe21e62377c7f10ddd14363fd850c8f731fec3fc46d990161b623cac80b0f291d5e40587568acb20542b240b3902a02ca02cc81500b11d9e40a87668eef1ddc3f747b78eee) (ReplayFast.packedGroup 6 0x47c3618119196532d65db8b090622031c171834104be0bf465a8d19196710246594d19a23a4a6c391874507f23bec9524cb5a53202fc39282bc976f2edc12f8ce916122edc171831107f2097c06382fd081634641a0929b0e461d1465a8efb19fd346605f929c976f15d42b98bb7078e0cac9648d18a597465c53a52c98b5a4b1e58083e316dd4a762d585ad25320af409b929c996b0c4c65a52c58b5a0edc1f952c38a6e31f2584c311018e2c2418352c18b1641aa95fc3db07b20f5459f52bd8b5216b41204ca58b5a0fd2584c5730ace2c2465252bb8512005c2f052b98ae6159c652c6af19492c26584825f049a15d42b9835b06be0f2c16885750a4605642d485ad0a22336c11f824103b622747f852b78d1241b25cdc28307092c2612f8b09255a3462584c5ad173616b41ea83e116114ad65fb83e1164941be2cc868b20dd4ace0288b9ea5630dc413c52af815e0922956c5ad07e5489e08f81188e4b16ac2d6805b02390c46171831119fe0d04392922705c60c4467f83410e4a0c4c1fc85a90b5a090466d52ab8c3e0922913c11f0629096e2f585ff244e096a954c5ff0c2934be08f80f08e4b0b8c3a3872504b617ac2f88d2ea54f014c5cf52a58812333a951cb7107c22c025cdcb9b07b62c1a950c05304f544762048cc8994b16a435f4bb7a51e2dc25cfc60504f50c461888ce8934f014c301827a86230c4417d8cac86230c4465649a383c616340fe499183b608fa188ccff19b6097c1888b9f134e264465289a30bea2edc0a089a4976f15d42b98bb6994b465c4c8c5ad028226424d1c1411345269e5cf8cdb04be16a40a089a6973f0c4465285f5173d43be29c85b8973f097c2ba85730b52159c5cf8ba307960cac1ad8b970d5e067488e8bb8973f097c2ba8573173e0f3c1e48b70976f0cac1e54b9f976e2e7c5d28f7d8b1639d63448d319efa16da5cfc5ab173e15cc2b386af0cce2e8429c85871e0a33de2b18f7e976f15d42b985670a220f2c195835906b61abc7ce8cf717322edc0ce852f1cea3e141074cf78d124054282852f21de2e52652c5ad04be2c02188ccdb04be0c4409e89a10d8716ac2d68b0102022de2188ccf7015e336c17192a107f21b0c08f83110c36187c69846c399b633dc95083f9015e097c17189a1024a329430d86c304914a862d485ad0282090294fc7b70e654a7602d8114a51f16a42d6929c86234a3c188529d96022df48388a8aa53700bc12c52998b5616b405f8063023933ae6758d1319f60aa46724d03869e3842675cceb1a060ab46714ceb854a0acc6755297805239a294ac5f1252a3b343185291815a4a4294ac02f1cd14a4e2388edaa523187c18a928fa39a0922776c0530c061e3618a8eed04f51b863c686e0a51b058c1cf8fac9e0b0404782820ca517152c11c81d8a513190419d524f807204c4927511b8b4a446a752c4f31d4a407a943c5370b6502f60a880bd00454a1629b9240a50714dc2dc4ef78bca3bda7d8c5030a163ec42d9528183620fac1178224a4ff151c046817d03ad49f62c68f72a4f736246fe82f71c89498e16d82e101720c1a6a5c2fb008603da50ec3a1071e0e8c50e4295852a381c6fb829f1a950a5614a82930556354a14acd63052a38726a6c5a30b4a11026a3cd471a8b0aa414e82b51a89351e6a382af052e35326a3d2631a8d49e61b48153067d49de14b825aa4eb002400c8184a4e7001c0098184a4e3099c33283629c1338fc70482f31cb949be37987c8a4db0354097426f8bf209ba935c04304d949a674f8200a4cf0244932c0890045498e1518df2a4c34684811525f8032062292ece6f245e03ba92dd25b07320e3c519525b946a0e8c5ea500d8a66403292cc041031108162cb80d9040507ee0fd85570409495e29c85b4a4ab16242d952538d56160a088c111021e008a928c045249f02d4078524d817203c2925c53b00ea16e47d590f8a1eb43d430a5249849e09341605247808e1402922c047009613ea91ed0750b6547663239220a32f067429c83e323b23cee8cb85b482e7009c846820f0aba078c0f681eb009e14340b984111e75312e2c585891895474e3dc8fa92479386e2a28f1b1c36191c0ad91d2a487091c1258378a483162c2d9471b8e361e8438c8101088a14342ac84b0a47f15040e0523d8a8239ec84481c0a4771684280523983ea08f291bc66d0bee13ea91acf9d1f32054c0248182a46715b42b783c89d1b0f8c7469046a417135476d4fa381aa04aa650c1950a82111403a920b19423e8a918c5451c3548be020804509f5042690e81091d6748741128223035e3aca916c08f010a008a915c0b5022d48a626a8c46a44f1854912c7b70e51488e1f481f5078d488673d8f2d1f69487e6ee8dad0692371290ec1f10356088290dc65b0fd948662c390d0a18307c4860521787d2088a3eec1912385001606880048dbf1b7c3ee5215832a3eb2909c03901e1444e32390109cff14cc889475f9cfe1d7c89f52118d2e0f1a872c1af21c93f2e7e58769102e41ca907c6511fe548360f1908ca417150403a90f89fe73fcc2774e7f833a39fa3afcf310ebd482632990a09cff0f7473f52078b16473a902c5910ca23d3e7a784f2a40718ac35351cf8ca6473a900c6530ca2313a8fdd1fb24064804712520385ca0bc46c1520185d636228fdcdfd23f6))) (q (q (ReplayFast.packedGroup 6 0xb8215ec27d05794e7e126825105f94e761f18bf2a737094c19a8eeaa7330f841f18c56a72f199c84953958a2a145c1c2539386360ed29c8c25f060d4e3e0a983c69ffb14cc7fe4a29875228a29c6c5150a2e0e0a9b5c39920214c7e28b8515070a4c7c9b5538b8b8e175c3365389820212c29c3c191074640429c2c05b01394d3615f934d05894e0e2888582a70319049a84c8d8a6614f4646537f8ca64d529bec2d126d54dee1c791e081e702e4079537985a20f229bbc5f904e54dd61f08c009fbf1c647ef537387321ee43ae8e7b06ee4dc6323936f86360d929b6c7191f5241329b5c27d00454da61fb840aa6cf194c797536587421a0a89ed13d05894d8e29c85890cb243aa9b0ce9d1f154d7e9a78806a6bb1a2c9014ed58a2a3b529add2e104be44f689e809ea6b30f8487e428d8b8a0a329abc62b01ae124a9aac5390b6a1f043dc9118a6a7017405050eb883a43ac2d953518bf219b29a7cf6b21c5059e1d18166a1273e742a29092a69b0174146534b849a0d829a4c541038601b41615347a5721aca85ed0bd20a94d1674881d6a6870644817534188023ca43bd85631eaa401299fc3db266a141475c4f5b87b63d6c999cec51ed64cca99ec30d080d4cee1ed8f290ac63d7a99cd1590d4d4cde2de8deca2b315548ac4f5b874e3d6a99ac3db080a3c9c3bc85631ef54cce1ed93318d66158c84650139d8a3dac809820ca65f15041d386849917322c32986511881322e621865919154cb612f82bca657397471883af1c954ca616f85c704e94c9e20b84e30a554c9607080e70045432e2a3817721954c8e1988159834605628a8c51522a14c860d3806aa63f094c12783849fdf390472384ed1b6932e62998fee996f32e465b852aa63b4c24348831d0763205c3b483b0a637136c2c786d891032204441802290e321cc4388022810305fc8a4407f80fe000404053198b2a4c5e3298f3ea2f707bc8bd53158352451a7f9c53d0b1e107432c8ff2a627026c0ea531187aa163c987c6511e7d429632990a482cf15040b391e8a61b3dac3d8855b0d65479e2c791e6a577093c95d425b8552096a94ac2f725293bb614e8eeca4ef163479d50618b2e41821c6c195071941362a0904c8e0b150438251fd8bd649da681c3531a050b9617291fca1f7150487d50f98a8243e227bc5f709ed4c2e3448f669a9702e46a5518b817e0b62122c3ed231500de1228036885b00c42165303834a4c0a58dc543163547de1af91f689f3151427c53098d220f54359530786360ed416383029fb716647ed528b83524a2a795c3931e553d4e2998f52a5f705b497d53058d120f6c83652ef87621da440b92eea5bb0cac133826525b94c0e1158fb89e03138478050a590123c8a656ccad06d13d4e85285631ea54c060fa85ad0d2e16942c152ff83ea087a97ec229034a07747ba8ff0a5f7161c2979170a5f311e487b491ba5f2244c328891aa5f3196432989689e9f196c7a752058a5e481297bc3cf08154bd62a1859b1f314bce20a85dd0b96151c27d8f9902fe19b20e4c1c90a554bc608984b6852b351c14a52ef87c21aca976c00f003a03bc26780f6a5d70eec2c152e9a4c60bfa973c54d082a105c73e52e58d2e160a6c7c4150832361e2d284a49b03361c6c782e91b014b8e2c392691ced4b8612f82c4a5bf0e9c91f52dd86fe09f413f8eff1d6a0f1a96dc25f06c52c6e2cd84fa8d53034c06a8b1a89ef13dc21f46a38d46155435452d5a5aa2f1a869c53921a54b667da8f6d20e54b5e2d485ad04794b5608089a8a57315542b18fb2a53b150480a4cad86c219043354991823a32645e08ce9253a336c95c8cad13214b4e2ec82dca5730d7c95c4c8999122d5c8cb8c5ea53b047494e8271008e00f44c88cda97632eb43288bb0a5a323fc48185e0a59f040460f529b85b20b6c004929a9933336c1fc92bd02823262966c25304a20f2a3c6c0530f191f1e12387c6a59340f435f52a580ba027267fc25105be17640114ce99a4e33fc1798ce8a53b17e495c529b8b8e09c294cc0b905b14a4602182708597187c165528f8c720c8a672c2a905e22daa671c01105b932b62d485ad19ca090264ccc9919b526462d485230b5a14444c84c99995a0fe464c92bd0b52148c2d685110286338c95c511d807a09c264cc3f9257a047477d814319320b145b550c586560fd277dcce905ee349a672c095047d338e1af8990993b0b9c9484c9b95122bfc8cb8ad29933327464c8ce30556326a64cc2b1054a326264eccfb19ca0a9c64e4d219302261c8cb898c9a330d641c24d138c360922686c1752189333e0318284994734346678ca29a1b0ad41588d1299e32c946048101136d337e30c863086230f6c1f18be8823b0c4408e46c399fe1b0c6864ccf85660ad464e4cb594f232ce8358aa4992f15d42b98f88976f00ec0504b0980ba0a22392c05d05091b0e14c8cf0862333fc68682b31a4104761888b09176e32d408e82e30d86268465980c70e4a05145458cdf079e16ac2d485ad16022df45bc928f020a415c31a8b711436333c3c683e701060a14665472596122edc65a86c313420f3c2d485ad046a0c665808b7d1516415c50d411d8622031c5db8b09081232d436183f905c616ac2d68ccf06321d1c3648d19023a1c940318c9719964acc66f4d19817e0c0a361c5ab0b5a) (ReplayFast.packedGroup 6 0x36a4c5c1ef25dd244648884008da31d440a586d08d8310d428041eb83d612c61fc86be83d7059c1a086c1036a152c9f28817103220743858ea90f723cc452684cb0962136c29985910ca23ff427781eb0cfe1a0c0ad83a51e6e07640c6850d151e11649898aca8963152c9f288170e1620747988a4d140e2bcc26b84c1131612c457b4a4d87b616646224a078a96281a0f5c6510b2214cc26d839307ae067476b920f21b61fd420780351d8a3fa43d88e79041e490c0f54a078b3605fc58d8f9d0bee4e840ea485d85a20f2a368c6d10ea51b0636083a728211b0626586c08deb0c3420146c182ce37949f2881d1e62205c34483db06821b0426b84c1140a25cc2588a068d833d5438581e30b320804526820b041a1a9c055802d0a12065c0cd86d902e2104c24586f510ba1b026f2c5910ca23d826d7c0d30401323e031811292cf48bc078471d8e3a082a387c4790e1e12420b3c96702ce2f92634c53907b6064499992b915db1ef47d08e8e82cf0fe40b386be82e714e4920416792ce059c0b984cb0a964f9440b870b28220e4c61781a903b2056c55e8a4d83c62bb2486c5911ff905ce4b38167099624340b98a4c92cf0fe44b386be98a3184c3404c4d861e101a4b3c4cb12ce0e74a084c4782b6471a622c1e3041607fc0c6908695fb44b43e04aed8b3207fa55fc4cf097627548be8c68949f14e48ef496782ce306a4b2c653073a10043be87b912aa4d042ab8f2892ab14143414911a2ca3ca225ec4fb1e2a3e72247c2a91bd5059e48884bd0b2a059c24789548d4718ac06b91592405123e2ca81e3260a2f8a0b3c6a3122212f40b384c1091e26142588abe891f16540f183db0d124f9474788170a121c2c24786d909160802351c911097a165426b86a312aa078c98294128d47135c48884bd0b2a1a8c4aacac30a7216d47f987bc8d47059c26b8911097a16540f19305122a05cca088a51074a151c98a8b8a891f1e547aa848f26ba1a8a247c5950d4e157c2474953a0160802488c4bd0b2a194c7b047a3820211e48ba8200897b2f9425e8ab30caf0f6c58e44bd897a314c56281e309ae134426089cf07b6311c3d18c4c897b059c6138ab30b2e134425e853d07b6078c2a1839d1d0a1dec3be870b0f721a0c9ea81fe897b0e744aa8953019e141499d416982b6075a0b3d405097a059c0b4865703c625946278c450a7a24442ca817307b61a249f28f612822293c74788190cf6152c284850b22f125963378169073a194c6f246578b2a2bb4560853d186105a625e8167191e259c4b28c5115fa14f4067c59703c60e741ed93f126763a147af864d0cae065c0cd87790ef61df43478f6b0e161ee435a81ff04021a142ff8169019d12f625e86511ef219bc25e865102ce36bc55d841d27fe1e947f9cf6b27c936be328839d1bc912f60b38daf0979033e06786fc9b5f2f942c7c5330cb2502a25ecaf1158a0e747f9416782ce503c5f04167897a061c0b386510cde36bc2c78dab954205945194c31873a42920b3c167158a294c0b283a71b55059e29981670cb2502c50544bd897a5034a078ac11e5630c48e28b8928230f6c3448f5ea81f12f43378c938ca637c225ed40d192a314457e859703c60e744b2896707b64fc499d84011ebe193432b819703361de43bd868f1ed612f4809870b0d6a324c0ff8635020605a437e540da81a503ca08541398663cac56154118ca23de4550540fa81a163e1ce858f0a664292a06d40917ca0e749f8540b83c61feaa04c65917c9501e1d2830f080950161fc94038b5e1afa5cac3a507262e525c4c3a5073a2e225d3cc3b07422e9aa00c41d27fd4fae1ed93eaa7ff14cc2c784eea7d74cd428293e6a4034fac9008c52a18f19dc86353fd874a0e4c5cb53fb85f603ca9fcc30f16f94fde74881daa7eb06a40ed53f380da0752773c50d0f723b9a9f8c3db267610048b2c50522ca1df29f7c1a927db026c75752038b2a480a9f5c3412402196464a53e98cca197c2f044638a7a163c20e84ef0cf6118a9f0c39d1ff11e8e08087a327c14f9e3fe86828963040423c83db27ca206c40e87a11e6212c4285820ea7cb0f6c87153e386564b6a9f0c47922f94f7e329865117c13c3e2a18f0e88bb117428653dd88362c6a9edc543245e4e929ecc5630d614f5e3be8404a7670e9c2a083db27654f560ad86471e1d4d7620d81ed8c8e4bd20f5c05503d607b436586f902dd3b5e1c986828f8f16549ae4323874e1ee47d4875d21f639ec96f8f1906ee0dec31c814b06463b5c3e353d38e5a1d3c19150c5879643141e453d19cd60f2a9e7c3d717e505ce1d381910a820f6c34486b32662206440e87f50dfe3cc43418f19038219440b953cd8cc61aba336c5410ef21df47f487b91f520ddc73d834d0381177e2e685df0cd94f2e0219376a2e717148b953c99c0639241a48dba8ed71dac7c553c78b96177433653278ba6177433c9326a78b174c14453c3871e31b286cc53321b14f0605a93bf80b6044a9dec38706fe19d419e53bb872e2e8a9dccf6b0d6945160259144a76f011c13953b5a31a0f8c1bb53b38d061fd4998cec51ed64cc29d8c25f06d149e693c8362a75f02d408953ad8b8e172434e53ab82a60cf29d4cedb25e94e9e142828700ce18229d2c5431e1e19cc58d53a38512019c1c153a188e23a4421e40c5818a)) (q (ReplayFast.packedGroup 6 0x316c82c8c3c8f0305a460682cd10aa05a48d387810c5b06447da87bf0e1605a48aa81650c5921560b48c0d032205a48d68bd9234e3ed43df870b0b4645540ad939690a739bc07b478189aa3ed43e08fa90f7e3aa482b83cf032246b42a08c7b18fa30ec0b291ed2272191c82c8c588e1b3e7428085451db518b68178c6e88cb1da41d942ed85da3742193c39917210b360b48aa682e30e745f14169859a05c42328327234e18b435b8f2b012a078c38683db1e5210040c687811f2e3f4ca0d854702d21ea2316c2cd064e05c423293152292152c31647a99ebe502c2004753808e0622386c39d2292311c619462d8a8e056c8e3941e859b292c232832702e20254166914902b6469c45e91c70c5a1adc8e381e30a7a4f3c635859303fe1c24386879d1ed61ea435991e70abe2afc632462da62a152c10386cf0d2e23ec31646cf91423782166c53d033a0e4c7418d4119a63b9c38c4171a34e1adc103817107b650820b8c8af074e290c45783a707b64d045258465115e0f6c0b8907106d60cac23281e31fa61ef4762820b032e066c28583a720261f043c887bf1d521c2c2c6839d1496471c1008ddd005a02ac12582cd0da21d4c23184cf10be1b3a0b8d0711fa61ef480983a710aa214c0f18fd30f7a3b1410581970336142c3e087910f7e3aa4385858d073a471c100802d0156133c3658a630df2118c0b848af88ca41441ed8a4303c640da455c393074e296a27bc3a71469012602484f6914709f4035489f85ee376a232c3271bc211948a4815b073a0e4c8d386b71496227c55a8ac3262a151c56090e7099e2af244fd1a7064e37841c984650d6e081c4518697113e22143168ad0913f0c9c6f091a71146304434b8465117a292c1c9914902b6081c44f862d159e439c3f68acd1153191c452c5a51d2d227e441889f21ce4bb4075887e9147378410388a198220fcc6f3489f812a051407d928320261ef2316d0db1cf2025498a832b263e07e486280bf01720512308c6830ab71fd4a0987fe88cb469c23286b71561119663489fa88bb1ddc3994327864e469c35b91dd16f90c9e99981e323ba117452591a71fa61ef43df87c11d8a3aa43c88e83281a0e741938b8107b622f41058b950a16118c2678b92864f133c22e81a91496477499981e31fa61ef476287bf1d521f043c8940d073a163429e83db20da082c2ad868f0d1a142c0cd8197064e228444f88a3114a2e1c2318b890a8e400c40281dd22f2056c054806d0c22183475186fd00621192193d33303c63f4c3de8ec5234e292c22e91dd173a1634a0687bf1d521f043c88e8307b6082c0cb850b20da1a3434783ad0d3e22f4195908d0c22183445788ab11521ecc2e187e10d9a18b41938dde915f118c45788b10b861b341938ddca81b4ccc828cfd30f921e0c8284ba189f619cc7ce4b9da34e1adc8ee8b7d266641c48d38a4b23ba4ccca06839d1fa61f043c887bf1d521ef476281e308ba2e0c45e83db1742082c2858463099e2e72a06c53d149a2dc2999ca8b23bb292c29e8613074a0f6c8b7d16f080145b68b68780a2df47743be4715a0f21a142aa916e88bb469c35b845d0e2a286a846cfd30f821ee4525853d0cfe191c62383648e2b117452183a51496184c38a853d20eb41d47e9445d94961c540f183a7032214f499983db1d1e1fd437f908d0ab61a1478c845d0e311c564fd871518d22a5a525ca4b0d6e469a525ca4b281a50642a68097040e45849e7942187ea379a86dc17521b5507e611941d8b1e2f8aa0dcc6b0b1e30caa0cd40d149650641ed8fd30f7a3b140f185390a9a025c106820b01f606340a281d7018e056c75154158a725052a0cc0970a9a4584a0bd19715455036a068c12a097412c7ce540d9496503404a8de1074a2dd2a0ac7790f02504e7b58f972259503e1ce9018a81b292c0ea815b238e2aa2a05c77b0e163f82a02cf851fa5292e52584d31eb628ea9ffc6471e1d3c5660c870b1e294fc632e8644a7ab0a6c959534194662c744fd4a4b89aa292a608c3fb1bad29ae12982510785298633390209497292c6098a3b1cee1f047d48191074e26b45544a4b94c229ac9a08c690cae292a530ca6114d73d6c5354a619822469c9d0934120e231a453053a18b46199c74b535d8b464e5a9a0cc6914054c8e0ad81d4a627018c011520f84be3a128f9c3a12129477e2228464a35f056c8aa505598762e143f88c2a9f1f3e3c82a517d8b3245f28d3c4d702ce500c606517d8c56311480586a6a2eb46846cd5165871e0e845cb50a5a14a1ffa8a7d157103142f60a284c501f64be46424c51874231423d3d0e30f4e2432852cf9702e5388e6c082ef05ea388a82fc65121413ff67e191af102d3ece33091109e3f162c7d94de38b1642f24f8c05b004527a629991a68fe314f48a741eb8806417c100416782ce07ac7fe83f902ce0f6c10383f51bc5059e85281eb02ce27c48478e79238a12c42a58f37262a056c265843b13d2306c6128c151566035420e853303c61fc24f4c9e91bd12b2e78f8f9293e307ac5658de093d327c44f4841d13d9456632392daa25b47cc35950db83ee4c8a852c1eb1bc20e945bf4ffd87262fd278ac59703fd3a1604a82c49cf302446f2c17b03a931162cb80d904012bde0f58c2695970e9c5224a4d87a649f2503cc21020226fa373c1710dce) (q (ReplayFast.packedGroup 6 0xec05e539b89ce13840c453978bba003c19e818922a20e0a9a2c54702fa4d129b0c641067108460f7819d07ba0842750c59501aa3a846cd534b86be4eda9a0c0bf05c14cce7b8816d0f5e1c4c0fd503380b6027c6ecc009022d0bde17b8dd8837314fc28581b908cd19862a3903285af0f9c998832b07860dfc1b0836304fe09f481486690cc20b5c2f0533187ce458a958c29925614c8e5e59305977a465c58952fd8c460b7a976ce4d1c220d0c72c52dda1de3db67b69308a4f71a241ed908d0805497632893b2a0eb16643858f55215a41d47c552378e12201c8568fbd20eb056c9ff4e9d8a8e168491b8f9e9c0f3a747de4dfb80ba0aec0514dc79bf6381c14e8df49b8737046e182b31b8d0bde17b927b05e2365a17bc2f705e636226ecce0f20ea49ea247c48f1bb20ab46ea52078c460b6a8f6c5890b6d454e2c491529fef3fdc98451e982a2060a283c22d034a43848ef44a98a0e12a436c51e78f7a3dac98487c1032a0f6419151df834a08b4112500f88c210a23fdc16d1ae11c760f487fa87af0f5c0ce81e30e393d2e5e284d71352479c35b8541179a16548ef8bc90a86134426086bd17862f1c5e08075074e3d2c20d84fb25ea056c323900f03793d2e03a8f4b01aa2a6a8f3cbc50b36167c5e491df9e121af45e04f09979a1944299816726222c4c5df8f631e122ef23aac75503e24bf28eec3f923ba2c4c0d29319079e0f547408bbea3bb1a7c0b38bc0a3a714e490351af82ca029a8d3c235262946560c891ac9f0b44fc7c28172a32716343f14ddf9bbe0d928bcc6b917993f9e3288f389e133b5c7f3930a8a070dfc2e886752745083e1ed820f0f7a140a62fc1f718bd2e762978b9c8c8b19d43224c8d8a723232298c53123cd031631280c49e0f0df41db8f071e120b828b8c39923a5458e12692dc9d4b164c752515789c249728a5c53d229544662a09118a283162c9824e1b8732386a88fc53d22ad444e23f8626a1a3162c9b09240a16f3dac9ac4503820242dc2dc85570aa6140c106911f2711430e05f8c8ea17b056c3f64f7b87b63dea85bc5b7041e1ef2846cf7b0ef10e2e344838b1eb941d617a8d7c9e9f162c2978f4ea0b3011c13a4fab9f5606fa82ad1f70d5d1b068fa86c104e9414620c84150949410619b939aa06f1a24353502f89ce139419d439580e60e5280ec53b03220f8c79d92b90aae3a3a6f1c53b1bc50e561ca81c2841f1e747628101041e083428590c28ab714e42ad4aeda572064429c933115d93f1608186350df93ec602193fa9e87097c1b04f2d8b16401a773c7c517f13aae27191949d4707341614ddfa3260d826edd3b90f79334e7328e3305d2391a640c08927e931f62c58f2298d713943384c5f866a0562623c253269531060458eae975b19648b34bab83224b7a5d3ce9d0d4d2e762c384ee972b0c341878b6a972701b40ed4b918746194c85b4b898b5640725c2c1010f3a3b142b1855f22812bf621b84fa95c3056c8894acf8f121f6255fc47f05b92ad62c485b30f7a3b143ce8a6388f204048a04a4b95fa4a1a457c6591cee3cb4628485f8b1a45c2232c465102d0b362c68ea1134505a626782cd02d2469c35b8c0c8f0314740d38fc488d3114429542cd90be16bc3c082cd0c5a05a423488af19022b8c458ceab1ced22be0b4862d0b5e0b343c0885f08d24d8c60548a18c260e8434244698a7230f4620858921ce10742d9815b0f8245243c88b850c264fcc234485f8a7205a442f88af10be18b48d385a30b5e1e04166853902d216242d987bd1d8a228445881e30c5a02542a381dd031a0c4410548b18a723cec56448a18f821ee43df870b0a8e115c29c90551162191c7ce815b22aa228456448b198a2459c5c8485f8c5a151c2d78781059a14e40b4931510be30f45d48ae30c260e8483a485f8b1214e40b4862d0b5e1e048d381a90a8e4c54166885f0b661efc38588b1074207648d78a92916314e42d987c10f721efc38585a30d0a293c309864711622a4a42fc62d02d22e14309885f088a131461f485f8a7216242d987c10f22151c8b184668f0305a460682cd09aa14e40b4878110be316493b8ae08f0305a463d8c3b0a7218b48d38095174e1e0463d85890a72168c2a38ae10b6a1efc3e0870b0f721a0c32388b1a35e3e7242fc16918f6217c63e8169187619642c485390c5a07540ad90d090bf18b40d4816918f6162429c854703ae2b840ad91708f0331f48f4816d15c10b360b48c0d059a05a4603862d234e22f43c0808d012a020c036853d02d216242d987c10f22217c0f18a4b083a49dc4584a4b8a7a11a48ef8613098a2eaa458c53d0b661f043c88949128e317c5d690690c2631bc2338eff20823ec242fc53d0b1216cc3e08791012a01b445e8ae7083a217c234478182d21e0460348af98b649dc57147818a7a16242d987bf0e161ef43ce862d234e22f40b487812646439a3c0c1d502b61e044d180c7217922863f88a9290bf184c549478182b62b8c8738ae6859b05a460682cd0a7249dc0b4862d0f02025c2a6916117d118b6267862c803f064400f485582ca455200fc3a31e850036006801f030518b68d386b70c591e060b48c048c5b05a451c82cd02d221543c08c0d0a8206441668169234e16347da9057235a18b43df87c1079e3aa47d48c0b02ca13cc89c91e70c8e) (ReplayFast.packedGroup 6 0x1a440f494df18460ec48008be2a9bf5344886d0e30ca24432a6dc3cf0d721a44a6d8ab30a72162c7bf500182fe4002a6ec6911a61536e2c68d30a0b70fac35c905b17e6290c1cc8de0a0b70f3c82d8f7d1489416e29d83cf29b6405482d54db9efa2fd29b5c19526d553661e78f7ca0b74b645594813a0b6204aa6bc6bd17c553564028c22a9a714f484a54d18d72309a123c2470c0a1cdaa67c61320f153362d28b88a9973ed451354c9a1b6008a18ec3df063a41ca336c77d072619b2a30c1630b265182a63c1631f0d0a4e1498e3aa223197c888498b8d22262a7c3c39d0f512eae1d38ff88ec3056c5d5431d8ec2065418e8f86a98b19d419b8382a96f52dc8f64e9f81aa47b474f81faa98705fc27f518d833a46341bd54c183c63ca298ec3d9263952fe1ce8cb8a1eb06941f782209f7f0f547fb4993874e40b238dc6550c9643d22aec71b0a1a1574104453f8a7e3efa354c6a9132535ae06a8d6aa97b49148fa51af874e46baa5dc21b023152e606a8d8ca96f3a7c83041df83be0f321aec64106b952d66a087251b9952ce2e88677067a0e0aa58c0b51ccd403e015900ea28f08d48a354af812a0902a56ce1d0552384a8d7c1e30a6a46baa55c53b071952a629d8395832a0e52a53c287199e0a142e980071d6552961198f62a94709bc923826ca943165c3d1503183c6064481840a783c6029a2a8c53f088a154294fc6dd00f53b1e3018615253e3b1aa4fc5471f3137466e882e91bad10ae01a842aa93b027ca4dc01101dd4a3e0a5928e85db0bb46f654999bae35e41738dd0a92f0b8c07a549588ae027a336c66d0645524e0638306846f08dc0b4466d832a19b2a48c2291eea504ca47ce7900453cce12f832b078e0d8c3438f32a91b0e6c8e1548b9d9e13faa44c2311ec545c60ca9170a90f0f6c9dc54858b1a07a40699357a4d216da8d2c81721f901c603891a4a48f012c923512da1ca14aa40dc09502891e8623c93568aa714e42a990f70f3a1e843de881b2259154e29c855f0aa63dfaa41c40529030c3c5b6547f87263f32a3ec5332173194485c51118d2644428c3d18724ad04b62c680d3061a04b2a3dc16509e118b611f862ca8f30f6c82b4ddb9bb63ed2a3bc19103c60f6c747479b8f361a9a9bfc22f0815461662285632405298e2cc937e8ddb035453186ed230951d600880f0a8e7164c0b281fca1ff165c06a8e9a837343fc0ad81bd037e19ec0dc54718b46160aa37c1e32281402e80587d2a8db07d40d28229044151ae0d2822925fd4d3e0f183db04024d3c3844203a016080a3d5c53d0ca21eaaa34c09103b504b609685b68f47078c06a87a2a8cf06340ec5085874a42129ebcfa927ad45362d2914ca8cb127c9284ee38bf20f0c1ad8ee2a8630694a18534b8bf24d2a127c253049e0dfa807c5e9201d0926302861f0491518e1d2861324794c3e2c8930e9d5b026c756507fa0fe16d2a30c65907464362a2fc3e70815517609081bea8b7194c88c545987263d72a2bc0b701e15136044811688db5134236545584a609441e6545389ca0cf25dbc1a9070e07740ec805d176d4e263c98e048ab306748b387f50f3a1ec42ac9388a8a3059c4cc446d88da2cf2a27c0c1022d5136329865916cd50266ba81211a7d037676980dc88db194459c405f88da017c22a51ffa7be502461251dd97ee2c941ee8be88f03068c3c04bcb97963c262de8f089e9714fc8f54551832a0e340b186ff0e021ec4385855d0aa207fa784c4cb1e123d2c5134f098d6e132c5e68bc509a2135c35e89a9178247747848dd717762f245ca8e7902fe4e926fcd41508050b966fc91ff05ca38926fccdfd1c1e0ba46fc50a9821a4a02486c6511f7a42a4486544b9f76309a10fc1f3043d453e8a79358a16742cc6dd434b86960d1c1a88e008697380c1a58e48a16742cc72c544982a639ac1f3833ca88f008c77f9378a087164c82152178466485aa22c1a5045a4bfaa21c09128830994162543f85a2008a977c69103de0f84977543d8d220f7c1d8c31d076241ca1e2c68b078950ee8b68402a873191c3e954379f7a056c18d83678c8e0d9aa1ac689285d43c687885e0a86308b42a5943123bd50ce0348288a8634e8c110430184be0b1c180476b8d161daa83bc53920ed07060ca8399038150be1c88f5ca85b0e9c7af542b817246aa525c537088a292a748ce91174150a62cd8e912749509e07280ed0045509692a91530f793bf66f38c11982237823e6cefd0f99508e6d68df106a63782957c61b255d50866f383af1ba1438687083f49c9b004400480a09b9f37146eb82911b9d38467268db11c220d347004e4d9c9a36e41a58dbe9c9b0d541a48e4c813b0044004809c8e7b1ccc39e824984f6000c12451eb872247aa6f2c1091fe23792a0fc05b2455506e0f8821ea8330cac75f83830c0e3b2a531c79d1d8a078c531470f8b2e3c3c97a815b08361c3c0fd5413834e08a4085821ea81b052c0b751338bee44ca1aec35d1cd5502e24184b695e7004c00c81168e3b161c2c4858d15e5196e32d871ca7ff094412682fea7f70bfc3578e970d2a0b829f9c5970b32324291ec539247949be11a809703a93b7e8f6812da4de04b26e1cf331e1d123e2478dc28dc32df41848bca80ff17a4230807f0dc210a2164c2c91dbe09e29e7ce9f21594e8e0ee81d900b6))))) (q (q (q (ReplayFast.packedGroup 6 0x1b497088c701de034c6c648478ca244e449748238f42208c42388630ca2454a423c647082a151478d84ff108e226443047a199e64864490854524aa21341f4840b124215141f485390b5a23b420a800f003a08bc45c92df114e48c427d80f10b0a3ffc2da835b0f7e1f043ca87b91cf624bc41b89230f420c1c46048a782b60d7c993818d114e4dac43948a78a723ed49108fad0f820ea47d488a7237606fa96fc5450a7210540078021003a005c78d84ff1f32056c2c285b50f821ee473d8871106e4a1674f8922a4ab1054007802103064f1c27f521999e6213490c822f24aa22e491d52558a722eb473b87c111721ee473d8872a43314e47b19219247724949108882a433161c5d6918710e5454e35c8866a2470fa42054bad82ca486243fc88f19e616bc43f86bf1243168ca74487f90fe538c34394e912063f9c479487f90fe500a485c6510fa521fe473841909c64c0443f88eb0a7223b40078021003a005c92a87bd0f3a242c46b902701f64be44909153110124861228921109a23cca3088ce92431534474490b8a7249543e487830fd521fe89185390b5e16b40078021003a005c2d3890b124221fc44092550f821ee48a9932710e606945d691e7108d454e122940f10dd24864798fd30f7e3aa47b887c11f52248412288ce924316b4993818d034a2484426490b8a7216b44a2887b129249543df87c11d523ea47b8890b048a4c9c0c681a512422162891c5af0832138c98086be9d0f17642ee85d30b964b44473884d286a235a4a8ce7b1d0e0702490c16522724b7c48f485b92a221f4490913910b540d61958dde901320243e943818ca20e043e9459f8b521064271859f25c9408e0f1820c9fef21d406a89369dbb13544744eaf812e3aba703c06d1495363e3e486f302550cee1e388ad067535ae0ad8b9299e70c0446f494f82ca47aa487cedd0f7d23162768dbc9173007400b88ad822e409a44cc15b1d3d225e2c6903491230fac205486982b6191c7c548298bb217742e985cb25a120863288962881b166420a84190e16448c10043019b1e23ec414830111da21b420686b910d2219c2c681e90a72105482f90a102e6218c32387bf0e1620840ff886102b648ea434cfb5099e21a42c687bf0e16408c7aa87bd0a720eb420a85d9003a2574487868b2142417c6cd90ad0c8e1a9c4ac80c702b613fc2a2894f088a1f14456939105be231417a8e2305de33cc0db87b090d316343df870b03d208043de81e910d21a448a94869882a346c2468d2290433d54385858d03d21a2c6cd94250d4e123468d440d905e20a442688ed10da163429c85b30f7a3dac34886b10c6a18cc3df8ea910d2240c7fd8891290a163429c85b30f7e3d543858415081a428475090ad0c9e192432386a702b618c428087e10b4220843d94891a9de25a2434c6b9060120a64368869105241c44474829860220a4434823509aa17642ee85d30b9622441f58f810d724bcc47488f325a24a143288e06912321a42c685391f9e235a434cd8f11f520a66c788fb10520c04434886d20e21ae4448889929ee417c44a486990d20ec41804869a9d60c02414cd8f11da20a4434858920d521a644294a1108520a6a7c854d10d24b9c4144869a9f215346c7886925ce225a434cd6b29f21534007801d11da11e41808021002e14e492a87bf0e1653d443485ad0d2222e42b781e1263622047fb92f29ad7363c180822b1ad621a4a5b8896a9f3121c6c784d89fef363c20a85470b4613ec0ad92e71fee20a2973c3010b5a069499383eb29d53fde6b58869112e03548e54d8f8d7a0c0245ccf831b1d20ae431865110cd0c0618088e710564b7445c8ff7175621927fbc6b717563fda45cc4d1110920ae96e882b110a1adc265888929f221fa415d2e709aa4b7498488170e1607a47fc83a5117220ac83084cb1159256e23c895a9feb08a40d28ff487030e044f451a18ef651fa845d1a121153e2e2cc90ad0e2620447c54d8f834a4c9a180c8e71b1e0c0443654f9a612205c7aa8415001e008400e80172622165479181ed11010c0626b8300a0a30f549874ff790ce166420a886707aa443479f81ed10c520fe20e90fe8603003c00e84cb01e207a4828883f0d220f5498493e11ff23fdc40b890f074a0c343b488ad118a0c041d95051905e07a483090510e11363e47488e711f614dc6c78f6d24a941467b593089b1f23ac47d886d03d2163429b85b90f7e1c2c10080c71b1e240c82f90510b4223caa7bc5a125e553d60f49060a9e7059448654f1963647dc97a50918d4a3d54848526981a649a2a77c58b0b621efc38590ad02ca23caa76c52f21d54bb60938c9c86970d2c97654eb803a005c11581a5022e08926b5c1ef03d221a2689c1011ad51b9634585991b3642b4353802d015a036c3728d129f931504a3f8fc923d553a634b94e2a9cf08fc0b354e58a8e13eaa71c5ad03ea3aaaa61c59b25e54a5e2a394c285db0bb46e24ecd8c3217c43178ecd252d5386100812b0f3307843cc50318a820e8c8184f8f9f1e07eaa6fc5a31f31536e0a080f4a2b73ed40b1915aa77f086c9df50b9893e03c21d8c6bd076134d60918d349bb306240038dd8a0b70e6485c4b75a0b6286c03a8b74a0b701cc03b8a3a876310241f483cf0762300435c8f7d18050ec682d81a507d60f3ca6d8bf31562) (ReplayFast.packedGroup 6 0x21c61c791d290cf1624a76486585d24aba431c34d251d218609a94648be704c49e0442b8be610aa42dc03d1bf521662c693f2907b1a6441e41678d3e059a42bc6331f8921460ca9372909f093c7754005881e0012360c5a10d81211e29e88a0908b06749da483d8cea4fc241cc59b27b520d62d193cc905746cc89f482981aa16543858f5520c207ec2b1815b1b851eae0f18dae8f47069493f81088c8b00e48b445dd8d3219122ecc039017204fc07745cb87de0ec41fb42ad85e60bd46b9429f8b422bf214bc297053e223415982b11aa50a7e14b8d4f1c260ad470e4297852e0a7c14d829d1ac50a7e14b8d57054638ea14bc29905420a7c6ad4293852e0a4c6e38299054237fa14bc297295a0a941568e16852f37d46f982b31bed0a4e148829705250cee8c5833a8a93153404981d68677088c0f982d8861306c49de430188ae115210ccf97250507b60c48023034e2012068c59301a205ac0fe40f1859a00c4278401f8b96174c2ee85d906024b440f6886d003e03c4a3788e6822b0c243ea40f1860217642ee85d30b964b44078801f11cd03c60f6830110da03c408a94111ef20e9c415411583da21b4180801f01e2045420a92f50c8e3de208ac20729ce252a078c1ed060221b400f841501e2252c4b883db1ef225943238549252e2462078c8ed03da0c04436801f040e177400e85cb002e530c3358237022a03c44a68949107a194408085bd1b4103c611b94c301e226ec10c884481e308dca6180f10b321e8c2658959043319447bc40f1899616f4007801d01e22114689895c803f07b4436830111da1af400f82190f560cea410c1a90a8e451a3d5c5d90bba174c2e592d103c608d43d5902b119d1eae9e38971123216643448f530ca6258c7918ce129ee201c4ad856486770c0410c801f0d7a21b40f6820711da007400b81150f5625c4421891902020cea3d5c7ab108a40ac41a47ab83c63f4c3de8539156a2e1446788b1204a2574a7b89688433086418081ed10da078c7dd8828843333cc180801f0b3e1af4496821903d9167e2ec85dd003a174c2e583e71d7e46fc19592f3078619ac95d832b25b60b7219dc3410ca64f1c6d4401f83da33cc180886d0d7a078c00f821912e23eec496401f909a007c19d88292062233a19dc3e7082a176400e8f69237e0cac27d88370786056c16e88fb0a82524c166401f8b3e007c19d884c803f003c01081850bba40d400f433ba3de0cea2cfc00f004206142ee891b1056152481a8fd30f823ea442388f28a9320844b8433b8a922eb419d9008803f47bc48d859f003e258c4b489130b1a456a00fcbad003e24622cfc86510c622c44274549a476258a298c15d0d8d0cee1cc892c86030c0435c88e686031adc0f688fb0a720f6c180855719ed0c0647681ed11f60f6c29c8f05105e33cc47681ed11f60c04634919707b614e4782833b0a92167c19583f9040e05a411f88bd09aa16e43df870b1d5223ac3d585311106311446345318a623f64a0047ab90fa3114461459f90e6214449188c1117a036497189248a9307b447683db0a723c1419d8c69043214e4679832b10da20bc42688eb0b1a3b7445e946311e622748ac90ea8677133c417430191f60f6c2ad85390d2e003c010801d002e0c042d188cf073a2c7480c888086031abc3238683073a233a10cd19711ad07b618081ed067624ec35b81ed06021eac19d893b10ea215c49e82191272264c35e893084330c040f687ab067624ec43a88570a82105497a864710120c0419d81ed12761eac42b888f074e0e64498891d046622420f6c839111e007400b81ed1ec6218481341ed89ae23b444787ab03ea152418081ed10b6132c00e801709a2086408b92168433003c00b809f003a03c442c894510f620f47a6894083db06340fa859f0462086443f81ed10ce21441c98fa483db229c1d38541082a003c010801d002e22b44388993101207b449248ad87160f6498583231031229e0078017108a24bc1ec84d1013e32844ab487f846607d42cf841510b2253448f887b07323f6c4a48b1b15c24bd2430c231022d152644781f50b3e1eac2d693270a5a15242a1885b10c23ee47408859129a247c4a483cf20b521861188233107a21644a6891f1292250443d8075032a3d1a42dc7ab07f2223c0fa859f1d0d1eae44785ad034a1eac41c854b21324c9a41cc33b11f51eae19d830112760c0447686b7099624f4a6189371272135c2688839126a3fdc3d5433b911e21fc180833b2606237a19dc30111be0cec29c88ed003a005c1f49123045e21842dc87bd0f823ea408b9027220a216c0c684450a721ec426d88f290c3448c117801d002e22b44909123045e0fa419d85ad082a007400b8117220a145c92a88611f3213ec32388a7109921862d785a109b120de7cc835f09f514061ac835b0a01208e0c18500867733cc19d87a187d24dfa19dc7a119e60fa40fa85dd0042007400b8823106e246c34b833a906f24842a292549047208c3d0864719e614e420a800f0042007400b88b910c2151478d84ff1f32056c2c285b30f821ee47d4883712a24a1443848378a72070441b48618f42003c010801d002e218444086510d722222430ccf31172208c3d08fb50f823ea443089bb227220da430cfb50f823ea42c688b9001e007435c8847124a0e6474c90f91166)) (q (ReplayFast.packedGroup 6 0x354e05c8d529ac7131400f4d57a6ea2cb246fc8df1aae356c1738d969ab738c46abc2f505d2360a6a9c03901ed353e2709470839307449cd81c89a53004c003818885db0bb405c82ac9a27093c854801f0211227e12788d285e3151c67c42ad913e0ab46e482f11af5227e6e0889f1ae9340e6d58be099f3168c78894bd29bd235e0d481db0a2a0e0a467c8d7119d33dea5e8f9899e7006400580ee99c306449464cc18012497a650c2f519f1323e86782de988317e48c44bb58a3a146c1c14bb3807a09b25d6c3a302c615047c74b8f8b8a43725c4c15b26e12bf63048b0895232bf45c48a912846002c9444b8995fa51241ae85c9276e3eba57ecde11bba0d0c1a383451be237149a58dac9523508c9bb8a90821f043c2424a919bc237141a78dac916f16349ab48b58a72459a415c5c904e50c2690e81b1044a0c24a598eca900f2dbc1ef8b708e5f168c74b408d846a02340ea4621834e31022f6c5ed0e5d18061c7909480ab2c045b88b6f0d3e081c57e8a971522166445a88b707ba01545da86211e42288c0bf86008c430f740ad86019056191c89f87170ed202c2108c6030df902c69b783c480ab16641ee81ef0d16067426d85330ca224347de90910ed605ac0af8807101e0c84762876722f61ec43d682110766188405880550c0213bc5c1c5e90df92bf67c28b6e95232a445c68b8116062e0c0f78fba95232bf45c48b8f160e2a445ccc5990ca61a247fe4b8997122a3c5828599200e42dc4034b899eb23f2c53a4afd974a2c443af8b9895e70f9c570c23508152ad65798dd89463499c0ea4a1f8b1a36bc37a812d03c2287a4abc7c10f721efc7548537173a118433f478b92ae1e2a515c64702b6255a50fc0fb216127c66c78e76934f1efc8f649699f3e2fea4b1c5910d120e9c328909f13d121467d4885102b607024aed07b1b5d21b60c3886d06c5256e16e918f05b607e42c14959874a2a3a4abc59921bd254e97a8ebd1e1d25362f780310851252e05f8116864f0c9c7608a1e864f3b0419349498bd60abc73442eb9ba235ec6e982eb1b9125162d08b88927b0ba40928865239a0c5249dc58d239207ea3cdc5610ac61e6c24949398cd23e7249bc3a31b7524d60f4859912a63ef2498d4211bb924be8b480072455248e003912092271c4483048fb84fe0e1a44ec009220120369a893a88fcf504c85d43898c120e223e8c5390ca642948b3478b8f7e3f4a394c3a3247d18c62c692608be314e493e44eb8ca6401440687b9223112f62a384bc840716640f482031f79138e05c82f6854b0694116822084f31664343856d0e163d540ff90890d49096e1878b7e84b3139ca2940db843604ec120402f891a3472001cd25125e036c00180c7060e0d0401782a504b21c8c3a287290daa09e467a892b068217c42708d291a3e32ec30c863104b64a5468e8457090e10e42e38f0c854b000c67340db9226000e3748d25125e000c5b5826b01b6138427282a481b7036c685442d8b0e293a06dc5690af224bc00186af06b61a7c063857709c234a46628d1f1a0e22743e8867d0496115c3f286fb0f16129468e842d081e12342758ef70c761adc35c8bb317520fec7bf400381b61ba412f892f0af2146c28e856909c62f34357835b070a0aec00144e384ce1394270869f054b19ac15240db84ca24bc13c8cf504a2138c27380db017e008c02d800389c223ec00140db81b6342a3c6c1230f19036e374851d0a1e036c3f381da81b71ba412f84e101b628c23f3c2bb12451ba617a8d2481b70e9c1c98a2a8007349464f8cc51a52347417a8127004a17bc24686310fca1f9c3c586dd0dd210b406d80df0006059403d46318c321234318492f9a3e0acc685492d853a269a495c1230629249600482e0924733bc65d8d1f02463bb2489c2f119cd1c8615f829316d500be017802d19810a964898d2a84f309e468383411226248c17380ad1a52342c67392ab0e420a92491c35b1a55244e68f867b1a1509e613c825506360d8213ccce704f234a2364c2bb161109e668582e7015a4aac39d86c9122633bc14c836f0c0a09e2489c91d1225247e2de86be923b0b1c48dc0c70605244e48982e716d624661598d1e92270a3c15d92ed193d0a9601782a504b1240e159831291f7451426486fa91e704dc9c2475389c2139c3a9407d809e049403e48eb89c2139c01d88ea91db00e427184e7016a27c2475c1cd030923a6287938288bb1814953845d0c6d237e7228d8905de389246bce231b020b9c71448cf9c4638f2463c26b06c5230e1d283931609230605a8c8e917324ac37e44b58b56146425a8582822702fc08948b38f72429a1a8d0b31a0636c41a88dbe9143482464143bd877a4baa436c153030920be45088b30d7e105c00f8419114223ec4598903096e03ec29c858b0b661f2437984c5105e12fc47484bb11d622b44368ea11f46237c03a9303109922ce00f84bb11d61314417886d01aa12fc47488a111f61ae447392830f7e1e543de8f6b115a4b7446f892111e64d8c20e88cf1ce209142af8f6711ad22b600f84c50832105c453c01d002e4bc2450c4c1003d22762f285ff0fa2442430a488f839a51d4881488da57e477203fc02b00fd1c5629c8714910714bc5d641c18a820702440c599206d21fe05f93be903708d440d487d8a6a51ea43dc5432851) (ReplayFast.packedGroup 6 0x2d3c0f280710d4a1afa038c6b70b5e15041d388ef11e23094344943522162024a168bf117c2191c1e78e3d065626ec0388bc907860c8426594b9182d0c8617d836283cb2d3c7148a4080e30e9c2a088090c9e19242cc933d01a60c343bd877d1ac21c2c7aa87b91f5208040fd9037265e07940f381610c5217fc038406b84524c542899149012a06a47ba8e7902ea042498f802306fa042c035421183d20802056cf5b165501460ca8599074e07a43458fcd07a23f243ad87790ef61df40b0815d06423fa43b3870b1eaa1ee47d4837b0766366c7de86a721f643e402880ad0c9e186c1084e3da912308a714cbab17fd12d625a852a969f1a9460547f98906189a352caaf169e1a9471e87f897a70ad48334b4f8ff21a9476e8c17169e38a40f18af317a53af619590351d3319d41c14c6f98de3a5a70ec25f2722385e92682fe9bff069c0ee47f997fe2d3c3fc8ebc9bef05ec04647f98d4a2d943fc4bd3a96e26ea5b2c22b11212d3e35e8c228ff31ae45ff86bd0ff22d3c5b247f98ff232525b2cedd182e3a64348859716ca0f849ac8f3d102e191c900870b0ed23d541e283b30f8e0c6c1638ddd17a51a9635e86a4969f078c0f48b4e8d4b1a945574dc3873e3d42538c0d51dbd29a611e840a8d4b1ae452086a514e2385c61146a59482308c5388a690d4a370c5f84a7194823b743528a691bee29c47b1822f1376305c5f081631d3d29c676e86a514d229c46fbcf63045e06c481383e923460caca0c825f1bee0d82534ca4114d237fc6114a69984a308c70e8b2b0d4a0f9c1958edd182e308c7da87bf1dda078c0c88bc9081608f46b18a6916f6140c1d4903502b63eb2534c32b26620d840ad8a69239515f62be857f078d3bb67aa870b23091a9635286b9184939a61178890986f07a462246a5955e308c34f86a51cd230da352cbff18463b7460b8a410d1607a42ca8fb522fa1ef43df87670d4a2f22775ce5505e6380a76ec6bd1db937761b2903f06050cee19d8dd09b7f0fac1278ddc989f102471f4afb8762102a538cafb14e2061c3379201189e058c6df4edd890e308c760c209155d29a612f9492881b034c18681ea84130824206858d20ee302a3fcd07116cd103660b820914d207a474c822b1d7a0fac7c18f81049e15fc35c8fd30f7e1c2c612840d215a366c0ad80c703aa129401f87f89d7b464c5f84e99a0e22caa48dc1271ba91a967aa870b0d1642b43528b8903d2246c1da4e7b83d236ba52cc61914b129a61048e7b14d22eac6054a698b1a41dc5344e7b83d20eb47348a411f6a1ef43df87671ed61c2c87e93590d220f3c59586b9184a42848568d9b0c8e056c0638df31792034c4dd822f0676526248dc2c7123539a6520863117c108261048aae970b08a47b1420984122ffa2adc1a504ba523a104c209182e39a45c2855b0352163474c8c0b1cf60cac5958c2503ea3d8c81383ed215e3f4c1148ebf0cee1efc3e489bb1d961c2c7aa87831e66287c5e44eab873a101a74ccc0b1656091429c8fd317c21f041ce87b911521a0a2adcc0b0ab630947128f7c8ab7169474b864717e238942ad85391dad0e2e5f8838b18492ce65a18b3907162d9a712c3d917e12e167348c171816078c2c68fd30f7a0f6c83684bb183a2e147124e87a8de3092734c20926062cac73483e7049e06a4743832b1ed23afc5da83c30706102c64b86090cea08d435c90350b3e056c4dd8539059a031c0698bc905a6178413583069d0f1ae473dcc250d1240945f0491b8e16246c1004e69a60638a45954e3da6062caa714d19717e108261048aae94b317fc2f6420997fe082452c85af1c5238ee7b190270276090a714c2091482302ca3c8b2a84132ffc35c8a4114b2305c1f382091ec6409c1178e2906560f0c1bf80bf00c612ec08b4e29984a16345f093df22b508265208c1716563ed43de819103c63b1425d8c1d0412389626789ba8a6305842984e1d97c22cac7da87bf0e16078c3ef8c2498df3b0c17f4a5994b238745208c6f17e2389455740e981c603a2712cc251f6a1ef47b5930b181531be6378bfe8a7f056c29f4c6f97e231bc5574e13896e149c8824c6f9482370c6374dd9832a0e649a44dcb893e0c1a6e1c3e914d63ed43e08fa90f7214ec910839921f643e4323918316f652a415a82a3137608bca538dca98df384c5204a59982e1ae470e8a59155d29961ec83910a76376252cca5917e20d045328dc318dd388e346829b27a64aca532c5a523b23a5a52cca5914ca29a42d285af1d2e47bc323839307b2184270ece1d155d37d61ec853b080237d4a174e1d9482385e5f88fb50f823ea4a558be09bff384c6ff8b429c2740745954dffa3c6415a6fdc0d303f530de63b8adb14ca298c61b4df7a3460f9c7c682d11cce0f9c1958bb5192e3da475f81b1204e18249c88eca9bb337642028df58aaa45b26f9d30706c901c637e807103263c626eec22d0a9645843fc803b251537667b383911e49358688383a71ac2207a6e9d0872159372694c82f692a73b6c41b45dfa48a44c2184cf63061117362e685df12a5371e2a5822d034a075a25ac0650a32160c25a944e9b87479c7e94dc18a7641fa6d5c01f0b563aaa6d4c23522913686003801101ed363e34b83ca9b0738e46c68d8185ea39526bdc3311df135d69cc8b4507be2d426b9c697240d))) (q (q (ReplayFast.packedGroup 6 0x20c60999168904f00a44a44825891a2532322c1310c891eae1ad93808dcf04dc43f45cd8b2621f214fc6a515cd08362a3829e82931a242cc83db21c6205c7aa86a70b9a078c74785090db2122c93d881d1e620834091870b03fe00b417a80ab28ee05244b2930f0dcd0c8e0ca8322837314f40dc402180424e5a3c0c10510ad1cde2a089508b9b16649a744f78a461e02266c3e728310f461f091a4840b16643d5405189ae081441481190b7a5144795899f13362094413805112ce34d2102c5bd0b36150c27b94c3034a4d1410284cd09a63dd45d0817f02ee1732102c4f7034a04642de82052002433a102c829023216f42cd84f7034a4d142a184cb09a213045d0815b02fe08144eb89dd139e07a498e4205840a274ca6989c0840b08144e389c913cd08162cc853d12f2270c0f4868b07a2473c418883313963d6422284791eae41e440b88191fba192432786130c1a1c2c3b486d90eba18cc39b82051a720eca4e1c9c313930f6498c497993b2473c4e444f792f20e4c27b497989ae20a408c90bb105204644bc859b0a8626cc714917120f925e64bd90eb12f134e6284873d06f534d64bf816712e920a626b8119137e16f44148f63023234d2414c1190b7a0fe44148393074e34e4a28816921be230c0408a129a730e9c1c985431a720694a229143200204e48674d3989ae25e2414c8290232135c4df4d3582ce26524b3c5bd02ce04642cd84d728a23d5c32386530cc2265a43dc599262d20a608c84d71f4a26ca1f8cd392812049469a4119823e16f42cd85430996134408c895307e21e3e2cd8543060e0bfc387c0b912cd0fc678480f5055904661f881190aa3300c9f08be482330fc42de84c10aa204641ce8be48233047c5978119140e36722a8c5bd098213442a184cb07e2166c7b18551034a3c749a283cf17ea2e841c9815b0f510fc6387878f0b7a0fe4268882910f6423c1f892bf1bcd21ee2de816718be2ccc8598b4a905316f426884cb0e1e1e3c2cd81a5268a4e940bf8c5f17ae42cc5fc470f8f1e1c3a404c39314691c3e26584c120ea0e9c2a08c5f10122fec3878bfc8f1f16f40b3868928b2132c268878f1052423c0bf8b2110f6371a414c16710522c7c8598b2690533c7484c83cf17aa4c645f6478f82ce166c4148f63141e2ca43c78b2690531a24a2c859b146a2fb45f5878f874e1504414807510121e3c38081b8a26339bc4b3512197562c8a83ac68922121acc40b9075146d3ece34c8fb2a2332eac5eb510987aa28da881c3db163d440640b90e287130fe41fa41df83be19dc1c450bb92fe275c85d89dca1e303ec86a50eba0ea468286fc393073a2cc286ec393073a2f52867c393073a270262fcc5f261142ee2cd854322e21df4a3f50b3873a534a858cf1129e142b60ad93dd092142a603a812e98bf3dac91b45cd8b9a07b23fcc17718bd16ae16987f888d316ac33b84688da300b436850a58cce4ec284fc1b304fa0e120efceb503be1782844d2db2072094c841507fa0fe26ea753c6471d4d41fea5b8208a0f7058c1cd8fcd0f513e2e7c58b22853f05f414f504f83225232387c0d50c8e1c3a2a8cbf517ca2914610855118293cd63858f551e6a4182782cf0518f13d5e2cc8f569c4747b46ed8e9f0f7e106c0ad8f55287213fa6edc0d523da52dc3df85610f2a39c2532ceb521e109e6270856108ee09e42c14433886613fa0e1cfb50f823ea43de8f6b1fd214ec1ec8391032a2994827837b1ece376c1bb81c302ba388a825c56f03c2412a836c16307363f243d44b1782c62c5a833c3d517fd416e601863117c92f467888bd0886310c427f4869a46221a478d504f872248526b5cd6b0251231e2bf8eff0c4e231c2f04ef9834a436c34b81f5259a097c77c82ff060e3c7411382d1058a074c01c805b264e008a77cc25f1df1411e12f836102f6008c822c089058940fe0e986089e8f3d1c1b1501986563e341bf938d176a0b4c30492ba97370b4c16885e10046231e33b8b9a83cb0cac7c68fff06fe4e345da82d30c120792332c665118d4026a5793f4a00b05ec13483609ffb42ac5f94ff784823bf21fec6e107f93f668558a349f9b0f6c5964fc987b22fca4f5c0d913d53f162b4857709493d061ec81eb1e82100a7dbc9bd061a2f2a7d7c82f00453e8e31986350e6d3e3e086946a9f0b3cec5f3431187f20f641888b209ef33d141c24f5b81d645327acd073138137d61c88df49ba7205c3858dd29ea310347844f4d84be4b6c7a3d04506c13d16295860928653d063bc85631f6d3cf61ec853507224f5a190c3d906413cce1ea8c009e4b2754855899c9e0b3f2c629494f87b228d242ec1b3102a3bfc42e44f3a3ca13ca08dd047033a046a29ac535129d0c860b28535064102b638587690159125627684949df30c1c17f80c7076e3d140fe4edf8b8a4d3276ec17b28d126b62c989ad1e8221f2760c4990942160a71ec2ff27960c0a381c4e90e0538a61e889b4815b3d5405642ab855637f26b0ce391c7e0dc470a4c1da09e2c4a520c05517711d6e0b6921a8dcb0ed417786e48e0705b4681432187221c0c8f541e5a7d23a5a056c3c5286e42b2038ca41169e02b45208321169e079403886a518463b047e987bd0f3a1d6c5f88f63204e091407d8be1235a142c86a8243021a30723adc7c11f5215041c691e68643) (ReplayFast.packedGroup 6 0x343c162903f0a0d0c863ea8005023e0dec3d288bd000a047c1bd87a51f924ff45f98005023e0dec20287791ed61acc34390e30efa1ee400288f911ea308c2998321092a1a0a3d2cfc927fa1e9420247d5800a11247e48f5f0ac61554200877b0e1608043bc90610f3a157c0028e390246306425d84c9183e43dc60941219ab204846d247a58ef23dac8718c268eab07cc11346f181a635ac0fd46e38cf6390a36cc30d13791b5e06989ea8d9b03d42d091568c97236c4178fd30f7e3aa458e8f71079e1e8c5ff4211a926084231dc1cd1b9d18764528bec8beb0a7470c45c3a4ce4cb229ac5a10cc1141e12f82be89873f4c3e487830faa3aac5c044b9839a0b12258c0fb14e104662a385a3106a046224ac64720723062236c00517e511261ce8393186510460028be287af0e4c5f9437ba7f226f20f5cf9f1db505361fc8005029a08fc1eb81ea829b00140a6844914850c8e12286be83d707ac19189771fa61efc385858d082107ae191800506f628bc4be8a1701a60c340f183db03d61bd42aa908c86470dec236858d1fa641dc3e48783064628b44bd91090de911b600283f904860dec517897d01a60c347df8a671ec622ac52d8f5d08b315547a04411882236bc0f18a0e8823289c1bdc37b082211262c69077146d10461bd800514ce07a49f0869126120f547fc8a51102e0e943b48a230766097c16382fe86f700141fc814d047e0dec1ebc169141d0dee1bd8fd30f921e0c3e087b90f7e3aa42c68539029a10442248697141e25dc1eb83db14662984a03832b00e23d3450d4449941e0524522441186f63f4c3de8a0f221e28d20a6c1f5000a0fe41bd85391fa61f043dc814d07da0f5c9648a3287af0e7484a8cb90d0629141e8c0710717191c397414d86460dec7e987c10f721ef47b58fe90a720eb44a78b1d0d661ad4347868d146a212442583931dae34f434285ff0bce13142e186e309aa28fc366872d1476154c496814c86470dec7e987c90f0600141fc82431ec6253c191437b800a290a191c80908010b9e00284b084631f44509411b87b6078c34883d11f7e1c2c3b4821105ce0eca02bc4db07b6078c1c98e8d108a3e9c1eb861d0c76015a07ec33325b5034629a81950dfe26b47f4840f248608c2028c30d12b9001635b800502920fe4068823707b60144447807081a300140a489bf01a2046c2c9800502920c8c60180fd07a10c8e00281491f7e300a068c005029226fc00283db03c6046c2c981491ea203441d2853306460dec1958b7f1e9a4b6c7a187a50c8e056c8098ea5140e12e460d437b800a05241c58be481a300140a48ff9180600140a489bf000a0f6c08d8593064605240f1838b17ca3d4419588fd1202034412d89491e86191c0ad90d882370144236800481fb17d43858123042103461ed81e3266a4fac99f8405032e066c32586550ef21dec7b593b920261c2c35985ff01fa034434786fc80af3a3442b86051fbe1ee429986830d0a046c32a829d0822015c123873304f50c8e002814917ea3cac002432181aa0f642c9853327ce3ae4202864b0ef21dec7b5870b0f2a3d9c35a85630abe3bdc24a901e846305941d3859321b22eac29983d91e7a44e40ca83230dfe1b5c98689ad10323fa44008f670d6a0dec342868f0bfe0a7422c41dd8a661944279400587161bc4002854b03ba2cbc47f8be5105e1d520eec0050a961bc402889bf184a2cbc2c9822d03ba426479b8c0302b61b620eec54b045a132c60d80d5034a0fe45fa8507072607749278d76800b001402880710b2614cc378838b165e23f44808a45098608c40b283a71756308486c8c031ec62fd41ec8f3d2272065419186ff0dae4c3440c8fe91002111422486b306f643ec347829d0e35001602880710b261bc41c58321137e23f45f28a4502ca0e9c5d590d91806191c0028949861a096c9f18f0888b3116438d432180a201c43788a4506422fd2378c4d70de10e0659583810e070e9458046f18e0625241b581a90de220bc4a6930f079e0f5444f9431164525362a5805116562ffc1168dd326111bc64a49099132a42642a58599071601445958b1f0a660e04328930f06560e943e984f307f62c04407815b1e861bc49fa8b1300da034c09749498d1201444a4945917e241445f349498d120144a2c8bf116421eb698783cf212d1c0e344859900a201c429983810ca2264c9879091074a1f4c2799109129e0fec50d880f02b61c0c4bb8a0f204e0cac37887ad01f63d0c2778a2701a604a423084d114751ff63fe87f0911f46bc5224005874e05942c985331fae101c0c781930ef61df486c870b1d523ea481d865503f617340de846100090e2e35b80510716163c236c14918490e2e1c5839d00a239fc26b89ba87171adc2658051073a39fc60b80d500e24f841a0866f08da08b41c58c9318ed11b61ce8e7f00e20d042368b67167242543e9853d101e20445ae87110f0607ec755815b061e4fbc586438b80a20e7473f807121320e2a414d08314c11b665659308896b47541e441198bc219dc25a40518d6e16f44a480511052423c447811909ae132c26089dd139e27b44f781e9073a165c23c86912612205c68486d89293223c414811909ae25fc5d589dc911f135c414811918be26d23d1c2290f4521fe01c888e90fb011485c485787c64632419c5e519bd)) (q (ReplayFast.packedGroup 6 0x163483b81a50422287c5df421184b605c4060812d04f2163483b83a516e20fec1e78fd30f921bcc3df870b0f7a3dac0d2825f04221ac4171858d060e37f472280c71d9a5382108c25f04223f4a13ccfd30f7e3d542c690770d1231f48da864720ce151c711817f12d1096e0b8812d074a03047e987c90f06163483b86f516e22efc12f8fd30f7a3dac35982118ac61efc385858d292608020b8c12d0726030400283f902e2096c1e7821084b705c406090db03ea04b41c983a5034a3df4417825b048a234c5b794911365096e4df8b8517e905c60fa812d07260e940608fd30f921bcc3df870b034a047c12d83cf07f6441407d8a7105ce091434b817117da0f242d280bf04f22ef48c788e90de109e612f84bb289a0b1212dc12d07260e940608fd30f921e0c3df870b0f7a3dac2c685ad1efa1acc37a856304b609145b78ef91779096e4178bcd11fe2dfc3d28bf4825b03042c69077034a04b412d85f1079e0f6441789b511b62f9c1148f75065a379212dc12d1fa61f043dc85390d06191c060858d20ee1d64187830d16e22efc12f93b1058a07346f0412d818200141fc812d0be20f3c1ec8211a8da0c8c4d9412d8eb23f4c3e087b90a721a0c32380c1061e0c342f883d905ce1a7c1228171177a046444c93b0823318745fa40c18b1a41dc060839d17ae03041ce8211170a26c410880c107da093c81380fb170a07d41ce8fd30f7a3dac0d285ad025a0feca40830d105e096c3598bbb17ca158c34394b71a2e0f1c1e48bdd066e0b4c08c8494825b084406083ed049e409c07d81f5074a0e740d285ad105e2db412d8be514e22f7413c812d177509e634b83ed049e2e1481381f5078e0f2419b82d3092a33f408c425b905e3f4c3df8f550f7a1e7463e93df0c8e13842a38e230bba2f7478d85a117b63e6413c90f7086a2f7c2348a648183163483b80c117ae03047e987c10f7214e434186470d0a1f243c187bf0e161ef47b5858d20ee2c7473f90951d5619341e790670aa2192c4da88d911ba151c2d1933d20963e74866815b039a07ec7f081270d623bdc6b240c184222e1406089b11fa61f043dc85390d06191c3ac830d04b6229474b8bdd0b46376c7818e9e84b723244668fd30f821ee429c86830d0a1efc7aa87bd1ed62f948ff9107110219242a38e2314b1030610883ed170a409c12d824f1ec607d47e987c10f7214e434186470b5a39fc84a882f064226ec4df84e10a8e1fe42d186971f3a160c2ef8ea301824c4a190cfd30f921e0c75585391cfe08445c2825b0f821ee434186471ec600141fc830d0d7e0c845e485470b4633e425c8f9c86431a5c4178fd30f821ee429c86830c9a425473f83ed049e191c2ee8b85204e07d434287bd1ed6342c1e482d30232395483f88ef11e23bdc9ec425b84b62db444589b084b73f4c3e087b90a721a0c32387c90f0639fc84a8eab04b626ec39789be84b7222c12d872f16f508461088fd30f921e0c2c690770fd62f9a108d0dd1fa61f043dc85390d06191c2f883d917aa39fc84a8e250e5e2fd2085c10b136105c61ec8b6e82173f4c3e48783163a520a056c68d1ded01467828c6c802b05340d28005002a0b8c028810b04523dd45c28d631e6623dc6009309103e1e0c0568be300d61b8482e8b7c815b001447b839d0159042e02881a5000a0fe436c8fbf1802409c07d8323000a1b644de8be3073a39fc7558c230ef61dfc2a3870b0dde1bc2028c2e3034a00141fc8fc900a20fbc0b882291ac64874112810b11ee2fcc60083931f964c245f1881f0ab61e0c1fe417180a2001436c8fbf180101460028fc905c606940fa805121b605c41148f751ac6504c47b8bf300460e4c0bd8e790a921b845be87fd182505c60028fc90db22fcc4de839301a611647af4051800a0694224805104523dd46b188f717c602b673f94d480a300142248fc90db20ffc3bc8f6b0d66158c2aa8051137900560a68005015a05c419083d71e661f541148ff5211e32346b180151802304c5be86910c260e9483c4015845206947ba832d0422005403547d5800a053405689bc87af06942d6832b204e2e141f68ebf271a2ed44d78843108218243d28eca864305c405681a5000a0fe47e4832107de20bc5e588f717e630044de87a307261a4498482291eea308c40f8225243a04247f885330f0639e4134907907fe2df46678d44864305c405681a5000a07d486d882f179623dc4de82291eea51aca09821100462df466782691b9d084604a8e792492008a0b8c0ad034a001441788f717c626f41ce8e7f04523dd4a6a40ad800a0c840b883d7074a02b445e824517962df46118c0104be164c98488170e1608422e1c25f060e0bfc05c85c2865b05d419690c08b87097c2e1837d04fa405c1b040ad87ae0e941908171000a2f2c41788f716fa309c12f87a51e66300487180ad102d1e960d290db06560fb49c6837f07863b749be43d7864205c40028ff905ce09146004171800a05c41eb44958d2e40e425d8ec31296018c15f4119834a16b408c43d7800a3fe4600832105ce06942d681f5204e0fb45e5869728aa047c00283c9078e0b4c19b882f17c639fc685811918450cce32987d2864300141eb8bcb1ff2001460087d506420b9c0028fc9105e07d434b92cd21b6097c0d285ad1dbe0bfc16882d3208e0ccc1db85e11e3a) (q (ReplayFast.packedGroup 6 0x542628bc7020618d40f286470caa3f1c0788780802b033c08a8057005a05340568fd3021622f45e487c10f221efc7548015000a0fe412089a925aa471425d8bc3178a03d406a84631aed05263a48314825b015c7e987bd019e02b47628e8303c61efc385858d002a042c60e8c451b5e2fb426789b2822b015c7e980cf03c61efc385858d022a09e46228daf0292306c26789be822b00b402b80cf03c63f4c3de8ec51d060454195814d015a1efc754858d0a72046c7a1817f1d0d04568a08bf4815b04b417380cf00ae0fe40568375022a41c45b840ad85c604b4173869f019e015c2c6801507f20fcc05683a520ee2dc2056cfd30f7a14e452688d911ba0f6c7bd94870e2a02b472d412d85ce033c0f180571fa61efc385858d07f204b41ba8115188a36bc5bb84cf134104b61738697042200b4195814d0352436c888882f002a0fe43329005025a0e9444d8b9b118e4312096c02d1932053410881a905ce4444195866520320f3c096427982922f32108c0571fa61ef476280cf1d061f243c1905316dd03c60ad80f083cb3f4c3e087b90f7e3aa429c8f490cfe2e740b58b8282370cac7a6410b805a053402b8fd30f7e1c2c00a800507f2097c9c882ff018e268c0ad8361057e0b1478380951fed033e02b8fd31eda0054591802d029a042c00283f9023606a419580cf079e093c75f938d105e09f476e8eff2591033e01680571fa61efc754870b0f7a3dac2c68539002a05347be86b30ac607941088b13081a31140674211865649c488888bd0352436c12f8f4d200a0bfc44a88931735079600a8b2e8237005418880571fa61f243c1801508020e4c590410b802a2c8c0168c9900ae00540a6810b06d606a4195811b079e3afc44f8bb5271a20bc5808609022a2c2458981db03ca05fc1c08b2e825b00b40a6832b0cca015c7e987bd1ed61acc2b181a921b61f043dc87bf0e16163429c80150d06191c2ee836506c6056c0bd824d03fa031c74b83030ad60b445cd8017082e007c6b192f08237015c7e987c90f06005438184008217015c7e987c90f06005418888c3080100b6085811b005a015c8388bd68237046c085c02d002a015c7e987bd1ed64c24591406b84c60c1a016c12d00d6078c02b8fd30f7e1c2c108802d177631142678bdc805b0c8403580571fa61ef4762812d005a0f6c811814d0216084404a84c517be040c46488cd1ac6047c14781e30416066c0cb82e304f20c545f084cf09aa1d1c5ee8bdb0d8e05ac873432180ae01ac1ed858d0a7250ea13cc14d2492015c29c8015000a0fe43fc80c102b605f416680c706064df4161421180ae01ac7e987bd005a05340d4812d0422042c76283db03c6082c28586970f921e0c3e087910f7e3aa400a800507f2090475688cb105e26c45ed820f0dea17c45ef8bbb09762f742d5846304f22f82085c3db02162db41d287150c26096e26a8bda8217042c1d28b6c842301ac096814917c904b6035811b8cae015a060c5472012400a035c06b0182015c7e987bf1d523dc41ce87c10f7214e400a8b2b07161a0a083c0d9019f26542678b288183005458f8057073a14e400a9095165d00b602b8fd30f7a3b1401680c11d06033c8388c28819f015c00a92bf163901ae00a8b1e805b01ac14780571fa61f043c887bf0e161ef4762858d0a72053406081e31d06471c100815b005a0f6c7bd948720262c746fc820b0d1a048c0558905120e063428581970336270475786c5185a1b6c375807b020e119c52585e90f01030602b8fd30f921e0c00a90df06221002035c0571fa61f243c187c10f721efc7548539002a1fac261806b07b60fec5828b310d063dc48f9864716861cbc5a3406b9fa61f243c18b1d08020e945c04057825a0534108806b012a033c060805703520ca4190800504b6164c08d8c0086430eec5e54057829200141c488bd00ae435c5f94057800a315c02b8c74825b0eec067812d04220534060806b17960c841959271117a096c26784d508720fe40b480051826306420e80d90282364a1ddc0cf04220534907806a81fb197c07e4389800a3cac636406b802a00141fc824100d60fe4367406b802a00141fc824104220534067838900d60eec0028fb71bad0eee9f1825f0d2e436c77e82ff0d5a09441dd8dab0b8501ae00283f900d50e2600a800507f209041c48efc819f033c1ce841084f306a434b84e10a8e20f441a84690bc1033e0a680cf0181096e0028c22842308441d2800516f908460a680c104b63cac1ed81e3002a00141fc8ff91ebe100499d87a912221554347868d0ef21dec3be818d0a0a065c0cd815b0c8e521c809870b0f7245bc10085e70bfe00b405582791bc209047578fc704210c860a48005184d096e060814d000a096c067c0cf07b6078c0028f5f08024cec3d489110aaa1a3c34687790ef614140cb819b02b6191ca4390130e1645bc2ff82010bce00b405584fd0642163c48b89150df90c864af89610df909e649388b8819f0f6c0a481e3000a25ac4b78c530b1e53047c38911192a14140ad86470a8e033c7cf8c9084b70e741d28b8a842331cc8428ba2825b04b40604171800a2cb2096cf2b08d903060028015165901ae1208af7165900560a680150b1a41dc060812d074a0e4c0b88211105e26d446d8b7100d62f9a108c1711fa61f243c187bf0e16) (ReplayFast.packedGroup 6 0x2b2053d38918a100860108bca805b151c0d484bd1f3a19d43208382804b19440534021804a00b40668a43015a2cb40d4822b07d63e0c1278f81243a09741848225277a09f4078802114624e8c05e81d1008e0b12078c54725e64e8a066ca4301a202b2016c02d019a03c40838103163d041e0028bd881e303c40818b2f2516056c3298f8a820708e40d483eb1b7e530c01040f1800a2c940028c0f045a06a42a585a910f6132c1e791df054a09742bd84d109ae130408b800700ca016ca2b852b1b8e0c1c33a880d1569033635e8014805b033401683e70472102a016d0990059033600a94a5141d009601280cd17e62f8c7e58c00819b03340128a4301a34c0c59640cd804a02b60028c0c804b009435e8005015a03345a08b491f962cd2066c3ef000a0a940f08be917ee50f45ec40ad800a297c5248fcb14a9029e2cc8f3e80ff0e3c73f402589ae1af400a8025005b00145924025a12e0f3c265802d000a301c5ec8c0f0b2e194c012402d800a279443d89c4804b3cd488040159472001600a80050322078c1d383db1e5100160168005002a06d41fc8025047e0e9c6088f94805b05c4012c02d00fe029c7e987bf0e1616341a08015074e02b47ca83cf019a06c40128015074e06d400283f901a207840f9820105b2031c46740d18442089c121918b0266233a067c67711f5033600a8bab03862f9a056c0a7004a00545d58bbe814f029c0fa800507f20c8c7e987c90f0600541d38407061a3e541e787c11f521efc754858d193200940da82e70d2e0f248c78d4f00e2059489c85cd207637044d9846109aa2faa053c3ad0682009400a800507f2070c1918bbc80ff00b4067800507f20c8c1d68015000a2fcc7e480ac805b029c00a83a7005a03347ca807f2205033600a9119004a3f4c3e487830f7e1c2c3de8f6b0f82163400a83a723862c740b1863102063aac0c683cf1b8240ec7f081fb03c20ad411381270d62031c8c58c9d1ab62efa016c0a7005a2c7c03fc0151fa61f243c187bf0e16163401283a702c63aac6e081fb024e041c589402d802a3f4c01280cd005a00141fc81b51ec6090c1f681f50b5a1f043dc82e70d2e4cbc03f8fd30f7e3aa42c68015074e06d40388d030b9a3704230825a805b00b45ea40cd83ea16b47e987c90f061efc3ab870b0f8216340128015074e06d48cf8b1d02c63aac03883cf1b8240ec0fd806d05ce1a5c6a7918f079a0c6c1ab8255058a3392053c015000a034483d8b3a80ff46446a74025802a029ca3c801501e24484002802505ce029c06690811fa61f042c680f100fe00541d381b527424f8c81e8071079e059481d8d3d1b820ad418c40a782160f6c08583f9000a00540da80f1047e05a40c881e3004a0b9c2a083a7014e46bc793815b00e242941bd410b81e205c2012c3f9000a00540da80f1047e04540b48b1f021600540da8115023e163417382e3233e4d5403886470b463a5c01241158216045408580f1002a0e9c88185f0822b3f4c3e487830f7e1c2c2c680f105ce00541d381b5233e413c0b1863126aa3aac0388dc103f6191c2d181271d2e266a085c00501e23f3400a83a717c6058c3d441039fa61efc385858d1f820052078c2e700fe06c4078824502060334840810b022a0f3c110813b044d045600a8fd30f821ee499783a70a821a0c5d587bf1d521ef47b5858d036a1acc35a86870d1e17fc530807109aa05942e68ee71b82103c23089330e35042e00a81031fa61f043dc932f17560b9c07880cd21021efc38587bd1ed6163403f824503620e9c0da800507f2090c11083cf1a7a1acc2b1868714c201c40b294731b82031c09382b527222692081c2e700fe03c412280cf800a033c00a40f180fe06c41718015036a00141fc8e3b01a203c408f8025802a3f4c3e087b9265e2eac3e487830f7e1c2c2c683a7080e2f5c46c88dd2386058c0c781931b8207ec0ff82b5004a079c0a440f1802a06d400283f9048600545d58fd30f7e1c2c2c683a71f2a0f3c1108b1717ad03461fc8005002a06d403f8e3b000a3ccc00a80051756531c61c40cf9756300203fc015175601fa066c015036a191c333888300e102b60ca83a70cda100203fc2e700fe02b40668be70d3e00541d38fd30f821ee42a086830c8e04646348b210d2e1ef43ce81b5000a0fe45308071236e0594873818d0a162fac26a84bf04862fbc74090f121c103361a081c3002902b61a082e7002a0e9c0da800518022fcc06893a100e101fe00a81b505ce15041d3807f1fa61f043dc802d17aa2f9c341919f07a101fe00a800520da2f8a02bc2631dbd00b66fa801580ae033c7e987bf0e16078c00a802d00fe133c8388bbf188a2fea03fc015019e078c02b8fd30f7e1c2c2c6802d00fe0f4c4da8daf177d01fe02b8fd3002a033c0f187bd1d8a408c7e987c90f061efc385858d0402100c0919077136900b6056810b019d005609680cf03c6015c016814d015a3f4c3de8ec50656045445e828f105e1f043dc87bf1d521c2c2c68539002a31146d791c7040208240ad815f019a3d1c7e391630c8e0f3c5ce867f0416103c03f819b1ef6521c347868d0bfe0794125882d012a357200ac0cf022a04b40f18057005a05340568fd30f7a3b1408588bd0f7e3aa42c68539117e22ec5e483db1ef6521c809820b0d1e1a3428581970336)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf4e1e98d37024634ea1e9c125024e35b2124ced904910f4677793d4879b04946a143bb8776359c1588e5287770ad41598d5e87130bcc73043818702352415a8e0c87030aa41538d6686f71b9c6f64377a44a00da1bac3bd25310cce22b843c80571184015427b828237b2000c6030c2a1f5c3ec872b0f1209ec000842886472b3c954413980b604e2190c4a70c6d01f6031894a805700ac2f4807d0dbe4aa206ec6030c2a1edc39e40318062037421440df80620bd424688251da6037a09cc13901410c662ca868909d50c46553830987aa2a9216fc623268109e64dc8079134109be4c181011559096e4fd83991545095e062874c844b034c06c89ec822b00142cb85991905038e2a581a521390086006802117c61aec08340d185c63a5c35792fd05c90086068802101c501460c191e9271d00860068051036a061c2d1889d00420b8c1128f6f008247a408a90550d2e4ca4101c14102e337446f6411585c633a41728abf0406353a068c05102c600340da80210d6e034408a818702e21a9208ac02100a206d400682e30b46045444e9115044b0b8c46f82f720aa080e34b92fc822b058c6da8dbd05c60bcc17a82e91b6204546b841719b6a36f417182f305ea0ba46d887fb022b50ac6d940cd80725272006c051019a00345f140ad807244f2006c115015a008402880cd01c605c41d1825b079e080c6eb800d0082133c6bc80d9192100364b881b5001a04245b48bad05ea37b2101c3a3045e2da45d680c71b0505c6885805081c701440b180e31b7502b60288163004203340da82e3015a034c49b889d222a0e8c6c64115822a0142068c2e3000a278c12180d31b5a03446bc40cd8d7a00145ec86bd0199038e1d1805081a3227488a40ada21627ca028c22517c60344056831101c60084171805102e2469c6d4854703a31a9466082d905ca47dc101417181a202b402880e3044a05c46ab81d084232ecc136804703a9074643d94d080a30c4407180d1015a0894010823505c607446d4840b079e21ec0288e8523ee0bc473686a519820b7c101c65919a5074617191651cfe1a942a381d104ae380c0eec26f17a209b20e8cba31f962e5a0cbcceb1e89038e05686b901a202b407183e715c20c42078c22f1ec5038e06880ad044a0084521930301e2077435281d101c6065c570854705c6080c1ab856d0ade084478891891882352c2e493d109fd08466c68d970c564f0a101c2e304220b941db80b906964e2c16e40e3844a02b40688a43260603c410181dd0d4a074401082e30b4253dc1ab8ae1046a038c108cd8d1afa0d0c8fd83b71b15080e4948b9912d907762c9816d00fe077463641d1844a02b40688a43260603c401080d9032e0b8c27085a106ae08d420580c705c63bec8fd918f0779065e6488b9918c9034605686b901a103c61128b2c81a3089401082e3032e034407a86d71af1034611289bd044a309c010819706220894190822517c6166401080ad044a03c406882790d490346069854729ee400c0ad80d110f6194c1e78203049e08445a840f1844a2cb4056822501e1065e112819710b2008405683110632078c36b82010e2620440e889cd066627ca0e8c2250042309c0f1868922fa0c246244197844a02b4188831903c608ac0e889cd13e63c9480686a50b42065a0e8c021044a02b4188831903c6034c0e886a50b260804389881112164ccc62942a58d1246d20e8c021044a02b418883190646314c0e882a518d90d5e2a38f11297a527a191c021044a0c861848be2863308ac5964311844a290a056c0ad044b1af4112427982da0772112c02104f21adc11241d183c6443c0e887090aaa36ba173c15324b1089600a8237000a132c1128c8b0cde0b9a184c653040b402c10242798042005435b8225000a322c33782791be10b9e171800501ea366406980d913c109e6002822d166a2d6c7a98b56844b0b8c85884d7099603a607a82f681c7038c40281a3034e03a2108c22b034a3fb205ed3a30449008610894d705ce008405e82110d7a0c240b182071aae09e2184cc2702c606440f193870e52191c38088a51e290b9e01090310179084605e8211015909e60c881e323ae3c82108c00517b21adc06641f383c6512c5f940bd979607cc01080bd04225074352421183e602f4010821117c6078c600869107c24d6485b898b04b6205c38483450ed207ec48e83b2842307cc01080bd04221ae413c8af317c60a960f18c27137a194c0cb87d30b42203c4898c1884f32f8c9ce825b071e2fca12eceff00463ad49bc425b9bc210247274211817a290a0f9c0bd015907961a6835306ed02f635b80bc83a30f8c7d341c389c244c20cdc005181102f601086bd020e001405e8015181e066c00284d7136d066e0f180050386066c64587d3101e1c448309043182d066e2cd819a838700140f181c319161f4c40787112086302a0e1c59d0337078c0cbc59910f6194c1e787d3005a203c0ad8f76817b001460781e3000a3eec5f4402180421ae405e8020823300145fb402182321af40108be2831f3ad425a417187d608bc184414d87624dfa010c02102321af48858c2682930014605412d800a303a08cc021022b0334083410b8cea0cdc8574103a2e22062066c0052216303a010c0210d720332078c0f126063002078cfcb17e5033601080bd8d6e) (ReplayFast.packedGroup 6 0xf1602c83e926fe25dc53581f5097628fc1e28a2725c24e4403784eb206603b41ff43c581a61d2463e81fb0ac2191c0ad8f1b1f3e28ec28b83c521ed156e0b987bf1eaa00142ad858e861714e402c84cd109a0fa4142868902e61efc3e087b906163f9c3528a351436428c3f8864714763c6c51e8eed144e0fa453581f508160a5c149809d04d214c647983fe888f18dc3df430b8f420162123c05907d229ac34f800523464f8c16b810b0c8e163c85e9034825309941b440b18f921bcc3df870b01a61d24185879902510166362860f01620164421406f84be0bfc9c880b90992484c97040598c1e016412f82e3100e39a41b586c501623ed43e486f30f821ee43df8f551d521ef47b5853b051e081c2c680051ff61a248838f7d0d4a0f943b8876d0fb61d0c189806f0c8e1a8433f88112722115c056406f84be39a41b48181272238740638f1b21522fe202cc80707d606c41b586c501623ed43df8f551d521c2c3de8f6b040e163400288dd11b22efc7be8ffb0d12441c06987290e920f9435281fb18fa1a9c5fd81e103ce1dc43ba86470c9e19243148f1b044e14c41238bf901f6064c037844700b1201e73486c5016226d2064c4bb1c3902c606480b08f531efc0b946178ba24d32307c60f0d8a3ed43e08fa90c2e03247be880729522f9a30bc6c501620ec49bf89b481633ed43df8f550f7a1d9c29d87a90ef63ef49bf815b0c8e0f3c058460f8d8a0fac9bf884101923ed43e08fa90f721efc75483eb049e06c41b5853b0b5a081c2c68005105e237446c8b710f8a3fec1d491bd253a2fe435286830d0a056c1f2854509c2191c32786490c1e1dc4863836508621f3c19786170bc1032629d858d03d21a2c75090d11f6a1dec8ba86470f7a1efc0ad80d301920d943b38f5506361a9c76483b4908326d43d4cfb50f7e3d5438587bd0ece14ec2c681e90d161dec8ba8fbd0d4e056c323836506360ed4177884113511b1642c887b146e07a408f8a350f521b1243dc14d12ed1da634586b3102e0ece38587691eaa0eca42cc3eb26fe25dc0b987bd0f7e1d9c3858859146e210629c90a10ef62e24420485982e61efc385858d146e39ec5134845905a2fd2421c82d17cd21060f48d9b0d1624741da482d9f6a14ec91086470de30e648c146df8b321b7a1e8c58b0de10a6e14d83d0904b0e6485a440785c6101a015c2b5005520462f292a8836706cc45147fd845e1ff2404c13d10fd197e352865e87fb0aec1fe42f1917a0bc2402c251173507b60f681828f370d0454841c9807607222abc5570f351ff61f58d128e9316646d7466d800a19b21e2c0fb22090ece34481e9078a3c8c1d9831b0c8e0b1c6ee44cd836213348134285999e0a140d7910481271534049445b986e1d220dfc4db02ca17343d8845b037d1f4e544816514311b160f4859907be1a2483988170e161da47aa90611b361b143e986a701923b2205ec1a5017a43323fdcc61000a2b423ecd0ab18ad14d62c586f11e7218ac29a8b4c8fab01d456b47cb8d4a1ed63448fe689bb05fc2a390d10c8e3e7c26e4755811e51022f6c6490bd90b668c5875505b10cee171833a8f031e0450747a9837225da3c0c52f0f011e965ac8005150d1e7e5a2920d14b51e262b7901a8f0305943bd477d846a423a3bdd3cf24811de60d290008eb314bc961475784a246a43f9474d899e36823a4c20903d2225a39ac735100113766038ea108c5104e20984dd0dbd1cf6186943a8e533bb44d3462d840e18b229ac6470ca214d238dc15b02fe243435247039cf626fa380c15b02fe481435245358a6a1a920dcc59924d205ca03ac075037110ce2a284328deb417c35246f1974e05ca375d38d1f3110c62a284308dcf05cc85080750f821e447d481b88dc317148fc4093835205ec04981da8dbf1a2c0f485648db3001460346d782b63a722aec1ef15a90676222853d033a15743cf46cf96b6001454446c7a0e6316a362c6910765164600285908d770014552468f800a2a82071c15b01c519b61c989588cbf2d5c0028a848cb30e8c61f4657836a1f2a32ac1e31691193653d838f14f9119634884648c97350448d8d768c6f3d542ad461d87c20f8c5634603a31e160a184c005061117c60028aaa8bbf0f8c9bd4591a61e2aba279c5330ca2164427945c3874e00147fc8aa48b571adc0028ab28b2f0f6c53c458f80e20a7a2adc5912369155600289fa8aa300145454549800a2aa2190c7b50642045a2a0c1910a7643a2098c131283d14167168db309da38ca0d5c1ab283513ae00891b0898702e47f544bd800633f21ddcd711b2613b46cc429985320a74729421b8266086a1c0c63d26a1086e031821b275d0ade1dd8e431c720adc6ac42af870237f46ac82af1c8512d610d90c2894f17142e38ce305111256003949a87a70b8c16e412187a60482236cda705d2368a233c0b905f646aa1e6c3cd1bad118e4db80051305116617180ee88933bcc3339144887b15b48954439981a0014558427996ea09e44bb4435886a38041a28db0886b0d0c1a78db888530a1c14285c5000e09c2090c1211b1110469bb89251c7910360e981cb0a55028e00880090145101e5ca830b16e510062d6912c87ff439411343cd879a367a056c0ad05890ff601e92a484df09bc53c405580aa2a621ebc04300961292001c0031955)) (q (ReplayFast.packedGroup 6 0x572056c5af015a003c1218f63019200540028118802b003c00a40c98446003e35c800e8163376413b8824801f032c06480b1035e3ed43e08fa90f7e1c2c00781631bf6370c5e683e914d63ed43e08fa90a760e340b181f517ea20bc5bf81b1019e042c1d1818f037a098c8dd400f801e2f92065c0c9015a26fa064c1af14c602c408783ad035e3ed43e08fa90f721ef47b58fe90a76003c88380c924b62f5419d92150d0a1a0c0ca924b2952179c2ff93490c2a09dc3eb83790e0e218a064cfb50f7a3dac8838f7d1192233434483ad0f821ee43df8f550a76081c2c6800506d6409c1f280fb0ede1dd43b687bb0e86032419f8bdd0976032c5ef433f9f6a1f24379800501aa29c409580730625032646488cd0b1a1ca47918bdd019212ec5ef433b97aa52a45b6410f835e298c056800f136102c6058800f20b606ba058c1af015a003c1938a6317ae1a247da87bf1eaa1c2c3de8f6b0a76163475084131cf640dc4648bdd220e186425d80b10c6a043a193c689204a26c2185c4e1128906be35c81ae85bf18cc37e819f089614320d7ca45205606ba0f3c4471fa5077e45886a4815b077c056800505be079c29d8fb502bb1f047d4815c83bf06c4056800f0b5a079c18581f5204e0fb46b180fb021a041c19386971f6a1f043dc87bd0f3a14ec19d919f00e2353c23b90f70b4620f4270869728aa16340028c0526aa13e42a28647246a077a19dc0050cb21a0c65c86470e5e3212193c00514c6303a185c0ad03ce001408c82df815a088e007810683cf001451c80ad801e08bc0f380ad04463ee40c691ac84473ed43e08fa90a760e34318822317cd02b600781e7044608bc89180ac84473ed43df870b045e1ae40788f8303c2088c31887df1805088e1178f8303c24a0407d83eb01e2131435c8fb50f7a3dac3ce87bf021e16345eb88cd11922f9434883d1220e0cec30c84a90c6a435405841e7835e079c35c8a35148a088629c860083cf06bc35c80f10b1a291451b9007101e13547cb9287147506be0078a3282bb0e345f441198c622fda087cbfd0c622f7a056cbd525b22f5a007c0ad03ce09140878fb50f823ea400793a102ba01c2056c00f000a2fdc0f38119001e16bc1f78221015a090c185921d00e2199c53090810d261a54111833f268224c2056c1e7035e003c08c82211f6a1efc38583ef03d2163419380710cce168c53084cf21021a54974825f0e1a056c0fe80c706060b7c113818d015a3eb2110c00f0232163400287e314a90466007811903ce06c400785af021e0f14121830b00e2199c8408221079e1634a6e430b9f6a1efc754870b0f7a07a42c6800509b6220ca3985cd0c8e031c20d914d06150f160f3810f035e06c4007858d1ac6058419380710cce168c53084cf0d2a4ba4126870d10520d6433b8383065f0f3ca6e43279f6a1efc754870b0f7a07a42c6800509b6220ca3985cd0c8e106c7ad830b8d2215942448c06826f04dc12142479db60c1a0d7c247001e0c2c08794030d2e06bc530807086170fb434d424783ce043c00780051f6a2fdc3df870b000a2f042c681e908b6080433385a3018e1abc90388de83cf003ca0141af9f6a1f047d4815d800a44e45f4410f801e0052056c657064d003e35c815d015a003c42281ae815b0574734810f00df097c03780ad2721043e35c800f02ba06bc4228bcd0b1a468c7348fb50f7e1c2c08741af801e29120c9c32f1d3105862e3826b25d1057635c800f0b1a05741f484cd050a291492b87c11f522dfc0598bf482bb05740078a4518063ed43e08fa90a7616340f48691137e2dfc82687c50a1230542648c1b097e5094610415d8f4239a435c800f17ea16343f18c02821f1c0c60140cb81921a84419867e8193193c3248fa281633ce42f683d080b33b3c280400f821e01641f480b11f6a20b406582e30f921bcc9bf828f075a081c7be800f25c201b4064800513660f945f6876d1de249b2064c4bb003e0fa453581f509764e4407280ed02620ffa007c059021e02c406583e926fe3e348138ebf048e01f400780c881973ed43df87bd1ed6081c8d1882d177a441c7be8f55000a3bb463e864f0c920eb41f288d111aa2fb43ba84bb1f462fba059d0f900da0a5a058c10f02e61efc7548ffb0d4a1f047d487b90f7a3dac7f48059099a14ec1f48a6b03ea1634002910701620b8c3d080b3032a461c1cc90fb21f20704323827902b620bc70d84330a8a45c47ff923306360b44405837907fe26845bb829b096102ce0b987bd1ed6441c7be87bf1d523fec35287c107d214ec7d487b9075a081c00289b307ca2dbc46888d5237a1dbc3b983a9116641340b0815d0e721a0c5f5818d03260b2c3238f1b220a1b2c5f680fb03ce11ec06580b28163043c0b987bf1d523fec35287c11f521ee43ca805907d21334142858d0f4202c48c390fb21f20704323806d04f2056c70d8433086215141388737097e351c20d8b79134243fc5bb40b18f823ea44d98b6f177a01cc826818d0161043e02c83e9061605cc3e486f30f7e3d543ca870b0f7a3dac3ce937f051e14e453580050d12441c426855b109621244bb83c5147a3bb406a8a2725c201b4095812f01f60c4c88287470a2e063429381af09be28fc0878e13097e40a42b58e9089bf03542c690ff0c6a18cc23c84ad09261ec42f784df0f9d) (ReplayFast.packedGroup 6 0x24c0fa810f0a9a01fc08881bd0d2e168c6a7847701fe47b406a87bf0f2a124420d889909f503fe08784c901fd044603f800f0126032400281bd1242238c0c5407f821e12fc03f40ff81921b6203fc0c9000a302c03f8e770f7e3aa43ca87bd1ed61f0429784db037a04440878093001e069406480051812301c47088e521fe3dc4212842717b209145f4811901f603fc88283cf0d661ad42b1868d2372057c0a441198192001460387bf0f2a302487f841b0f921bcc3de879d001e153486a819b088639f2088c093021e121c1048e770f7e3aa40de87c10f7214bc00781a5019200147b88bd9048a22945f486470fda428c0ad93ed16e501fe064800511c601fa087c09303da0464088812902d614dc2c685b70f821ee43df800f0a8e13840fa81a5019216b400288e3105e301c0de80d5021e1a5c45e86470cc619746a78bd90906459c2f0846917d105ae2c68005019216dc3e087b90f7e003c2a384e103ea06942d68941127e31ec0de80d5021e1a5c45e86470cc619746a78c3b090614e42f0916708d23162094c4e108fa4c040de41118126003c0f681a5019200143ac816b022244141e781e70b1a16d43df8795000a302c603841d01aa39c42af8f7e8223001406481ed02d6024c08c858d0eb216d43e0879103ce003c064800511c620bc6058c0702da1fbc43390e721b62dcc323815b025204420b6c0051816301c5ec816d21cd05ae25d8119823207b408f85af09b1046604981f5019200140de86970b5a05ac6a78477001e22f42c685b70f821ee43de879d023230145ec853721ee03ec8138be91152459a0b5c0c9000a1d642c681ed0b6e1efc3ca8c0b02d604640028c05107e301a0b5c4db03da032400281bd0b1a16dc3e087b90f7e3aa43de80931ee2046447088e5180a2f647f28245114a2fa4323819f03321fb434184ef0cfe05ac1b984230c1a154c8f88f7f01fe18cc34686fc83db024c00780c90b1a00140f68f8f1076277c0de807f0a6e22f44e285b30f821ee40ff902713a20e2c8b341ff83ea1a5c2d684b31a9d07b6064800511c6007c064800f000a062c03f41498c6a0b7a087c54709fa537c0ad841b222d01fe007810f012605247c7807e82930324002814880ff003c7fa80c9000a01fc0a4c9bb1162271203fc0c9001e0014a35946d170a03ec1e7814903da154c61d807f18b1043e064800f000a024c087800f012606f406481ff1fea118a0ffc01f001e436c0fa80c9000a07fc0bd89b70447069411487e683ff00142c680c9048a003c602928708c62fa43e082290f7245243f88b7283e306941f68ebc837b16bc06486be833716340028c09180e2dcc06a8e950256418c15a923c831726dc0d2822922bd05260648148823303240cd410f9f1e26da049c00501922fdc0c580c9099209dc7e987bd1ed6024c0f48005296e1b1a049c09303160324087800f099209dc0de8fd30f821ee43df870b0a7207a42c694b7000a30f47c9815b27de13f408c8ba8837b07a400294b7114206f208cc64726c9043e08780930316003c0bf9231117a14e40648005180e3a84096410f81920014049800f117a043c4f2853909b9024e29c810f01921634002809304a609344a38fd306ce1efc4848ea91e8d024e08c80c903fe003c0c5854d021e07a406481a50b1a001404989b71fa61efc3e4870b0de6132460380d5203e056c9fa862100da04ac07d88e7065e1fca0dec005188621a461e418b801e0cec2a3800501920de42c68fd30f7e1c2c3e087b90f7a3dac19f853903e207a40d281bd031648247c994b70446056c36385a309fa13ec25d86470836459c62e8b9314950de619f81f1021e032400289c51f96274219fc005019216347e987bf0e16003c19d854703ce0cfc9048f9302b604b42d184fb08360de425d8e9127e90de60ad8c091c0e4fd21b3cfd30f7e3aa40f48f7120fd0cfe06481f1020d0cee0f88119821e04620f8c1f1001e05fc2a3833b0c8e4a5c7cf90648677032400788bd214204b20f8c0c9029209dc00280c90b1a1d642da87bf0e1639ec5e087c10f2207a40f891b902b6301443387ef0c8e4ec45b941f1800a03240f88c0684ef0014064810f136d07c60f880c903fd088e002919318c507fe002919317d107c606480050eb2121c10484bb0192043c002858d11ce417c00785b50f7e1c2c3de8f6b03d206944db812d1cf62f0434886b3079e1f043c887bd1ed6136c1d686910aca1ac46028c09095638145b9825f019e0c1c0b080c7211227c43238956837b00148c98c58821f032400288e3001e08a4262801f021e06be0d2915e821f003c7fa810f0192052406485390b1a00140de410f819200140878253049a251c49f84cf03fe250c0ad836710cd043e0d7800f075a032411481a51eea043c1f78d6303e237920d7c0c9000a238c00781af02b603240a4890d02f6358c19681a504523dd40028023282615bc2c084cf04461abc32387ec8447320c8738c7e83ff24fc873894283db001461f807f18b9079e00280c9180906f62d987bf1d523dc45ec41af834a08a47ba832d1ac607546238ff083173f3c615411983d20324002811920fe05b45ec415d9c2e0c1a08cc58d03fe062c83f410f845243d2065c68903cd0326007822b15f502b630b866b24f10056003801303d9003e002800f019200547da80ad0a76))) (q (q (ReplayFast.packedGroup 6 0x3604100407983c6003c2d78079047a07fc205407982f2078c03f8f1f25ee003c0f1858d1e3e0f3c5358d6300f201b409e81e7037e0ea40ad92c70eaa097c7a1808505fa0cc4a1f407983c63c7c08e820925c2078c78f8111001e4b1c03c90ab044102ce0598545274d08862708beb0a8a4e9c14b4209801e16340f383a925c24b1a0ffc3cf1e3d07b60dd915483d729aca2341e78a76064485f41dfa31e12da0dfc53b03223eac2d8419386b207ac27f418b83c63c7c7ec418586b2522a0bcc07f001e16bc1f38a6900fe05cc3df811107ce0cac1bf8f8d14d6057c6b182d70f0a129c138881314560d820b0c3a91bc5057e1f38a6b002e05266b182d6802f0cac1bf8149002e4f120a4cf8d05a60b441958fb301260d841b1818102f219a442740939f1a0b4464b8a6b04d209ac40a901880ff01fc0a49071012504ae04d919a8127300c03fc093025601fc0079209163d024e095868b03d201fc0498111001e14e485083d102e61dec32387bd0f7e056c3b3870b1b36031c0af929706d20d9476d831b24de0ed41778df30d51057e2d785390ef605cc3df870b1b361ef40ad90a10c8e1a2c1e8800f0232123424586df19ae346c11e84d520c904ae0078b2300ff41bc8158bd720de06fc837811102be423c11a809317f605cc3de87bf1ed63bb45df882f02c2438c1e781a9032605cc3e486f302fe151c9fa806d188e13844da80d50dda04ac5fe80fb08d212fc2f08e910906502c2b6856f0a4a189c686838705aa01fc2ed415fa0de28dc0c2815f1fa61efc776800f0b5e2efc205823d03162dc40dec1412721062e2c687c509aa2fe20c2c09317f504660078b288127024c601902b012604645eb4093a0e2003c591800f165e024c0c581108127046404981110b42003c4349209166e1b9c50841198232300c8388119022206f40bf85a10a8e13ec91886610c8e003c0498b5316c23f4c3e09485223e2f3430981df162104660de81110b42198432380930b1a04648508185012606f40888fd30f821ee43df8f550f7a3dac08c81e3037214e42d086610c8e06d41a084870b1a00141b581e72296447c34183ab0eca1eec344910710661a820f3c1bd022205fc2d086610c8e48c48508bf8823304440bf85a10a8e13ec91886610c8e003c8508b4b1fa61efc3e0911f0e16184c08c8b071632077e12f8dca837b06f40ef90711805077e0de8148837f14e42c68f84837b16bc0078093023e08f4a6c840a830b14e47c24093837a300c0c281bd012626d40df902b17ad06fe11a85391fa21ef476281110a8e05fca3392f722fd06160de81110126151c29c800f13362d4c0c28b33037e088459f41bfa34e47cc58341bda0e2003c59781110126062e2a385390315066659b91f31615024e04984cf1369024e838814920e214e43bd815b2142191c243819906360d942678092833307a42c68fd30f7e1c2c1008f550f7a1d9c34586e507a1062e8688ea70ef5061611a908f26d105964878fb482231ae4065c6a501964bec35280cb0eb60522065c0ff01962f9207fc6a50a5e032c07f800f0b1a2cbc087cf3b17e903fe065810f02220cac1f381a90326377c0ad83e71f1a03fc08f800f065615f48df86a50a5e16342da87ed0f7e191c754836309e2119c20d84a5165e078c8dc8c1a8253003c982411b97d6452c5b741118196300c83881108197032c3524111801e04445974119801e1d242b185348223003c37a8b22821f043c08886a501fe16bc007811f047a517c0df41118d4a14bc07f810f1cee044452286a50a5e03fc73b811120be28da088c7c11f521efc38587bd1d8a078c0b2819121da5174a39410f821e1a9407f85af001e047c11e945f02521634352852f001e16d43df8ea91ff6283a087c6a5001e044459140ff8d4a22c408780ff1361043e0ef86b90d4a046c07f810f1cee1efc2979277033230d2087c6b90d4a046c07f811907ce2b8473b87c11f521efc75487bd0a5e06147fd810f245106160cc8a5282d749dc5ea411b81fe077c0b540ff8d4a046408d818b01fe06141f381a903261ae481a815b21a626fa07fc11b01fd062e0de818b030b26cc29792768237046435281851cee1ef40f186b9023608d4579840b079e3b147398f6b21c62fd208dc1850d721a942c6811b037f39dc3df8ea90a5e49dc5fa8ffb1469046e1f3811a830b1ae40c2823508160f3c0078f7d165d06163528185079e0f9c7be8128830b1a94007858d023604a43288883141d046e352852f06563da475f8c97176a16d43df8ea902363d1c281903524e6011c1448185035a18220dec5af001e067e11e945e83371b2474b835f27e9062e00785af047a25d40b28fb50f82517c7d481c11331046e1958f4707ce3e3408d9331003a4b4a01dc03d00760da2094c00f0251046608c818b0d4906667aa858d0549062e35c87b51805057e1e79057146d046683886b902321a94007852f165e196c58f4119a0e21ae4352800f0232057c007823508160fdc0078b2f046a06a420583cf03d21a942c6868b0e0219446d481d522a21dac041831b070a0d940b6cb8f051105ae0078b1e82bf417c4cf4149801e2cba094c7d314322d1c1cc92148233003c088c11121162862088c00f0f01043e0c881be81ff003c4ca4093801e265c318897480ff151c1948edd24c9003e00785ad0b1a) (ReplayFast.packedGroup 6 0x10240b58397074214e4590831b17a905ae7e987c10f7214e4088854709c233ec9d3818b164214e418d816a8317428c323818b0525064e35e8192867726344b98b911309064e5588ab300aa064c1ca823d07d6260c0d8858b067627ec29d92410f7a1f043ce87b91f520ed41d487c5209a46f44f486831552142c0ad86a50c8e132455590930ade12fc11390f115590cee11e84cd06760b7a1cac19300aa08ac53c8ab3072a07cc7be8ab0872b2ac42c5882f02e614e43df87c11d521ee40f38aa107170e847ea43738b1632ca0f9c3e11549079e1f38277002e0cac0498f470d49064e35e8aa303262ac4559898302e614e43e08fa9072a27ea0c9c0550456064c53c405580aa079ca2f81f308160f3c1f58a8b00fe286c241920d0e3e207c1b990fd17490dce1c5844b16e1079e35e80551122079c02a81f328be01fc2058021079e0dcc1f78c7914e64d0c5b443ef87620fbc2258b5087df078c21943b18896299a1b9c9db12fa4d0c4ce41e78d7a015444883b106e612cc03983a907de079c543934315b90fbe1f78ade83cf162c0f38a78896726244c0898f258226321d8d45f00a90dce0f989fa85bf27f41d0837280ab1af41d884b30816015420583e905bd12ce1d881f30966003c96384b70a76415c80a8b10896f003c5068165144912ce1d88a8a89630f8c596448b801e283c0b28a44876307cc1d884b10916296c1d48de089630e5c6f044ab80fe0e32245c07f15450ec689183b108160f3c2458491892212a65a28ffd18d912462c685391efa043c5a3448b872e0cbc6ea85391fa61f043dc868517a60a74a5a43b19562102c1e78f7d156501561d8805488f7162c65a445b80fe309a211c423152e3df454c41f38d7a116c5b2845b03e6102c245807f1802309c1e7847b20064434352448b95660f3c2458ab1258229e2245cadd1efa2b7a244c07f1801120e5838b1114ea16643b4800c88f71c6c0064477876202f222dc1f30b96102a02aca4100fe0152225c5990ed107cea2f93030d7a102c1e781f308962c447be8b0e88974c0c35e81f308160f3c2258b471efa2d12225d3030896151c27086bd03e6102c1e7839719aa37549d38dcd053a1c5459641f388160f3c0c9879b03e6116c7be8ffc88b731b461a8539063507ce0f18e731d8a1ef47e981f28327505c558418b8326062a225d45f08961a94981840b079e1af422d82d328fa0e5c53e80cb1689112e35e840b079e112a169c2d301960b7a225c6a50896032c0f9444b8a662ac47be844a88d30f8c4d9445b96d20444544444b8b0e043a223c589149d110e2e3826325d110ce0c8904d1d26082a218c88510ea21cc4388888884f1f645a8442580fe0082211c07f16f9104e54390d715a10ffe56e8ac7232e29fa1f7ca89226a06449b643e587c20f7c53e438d871a2a8a18ecad3158a0c7450543c580fe0ed65528ab324122a821c6c3df15490b4e1698a96871740c45b643798b5e00820cec5af00190406080819c86e7162c4fe853926ce495a1b3c1e30d123eec8128bd4816702cc593433f87c62a8a19dcb9115410cde29c91e0866340ac5b6432f83e62cb218dc58d0236043a17ed02b163d0bbe5228ce117c90b7e5878b97152e42ac5dc42d3a5962a3a0ffc00d156105ae7e987c10f72163429c810f0a721a0c329853902d5007600e82d28317151c0ff818a85a70044004801903d50a965688a091eca2bfa0e0d13b038108c600782310a76003c2c685b50f821ee41188163242a516c5a34231846228620ffcef326964ddc27d800b25123ffa0c5c5471de6527c27f8fff02fa20ac735416580fe062c0c281650b5e003c03f840b047a07fc0c28111105e0a9416982d594d6098c13087ab070245ac42e8382854b0a94169c307056b04f416242a58bba29ac1318261054a22748f48815019e063a152c2630bba082407582fb24661c32110c2d3213507fe03f818b030a08840b2c1e31fb205940ff42218b5e003c03f840b047a061411082b526960a9215ac5af001e102c11e8111054a3bcc023818300a20cd42b686ea844316bc007840b047a0884152c141060d09de19b85028443061411093510f56140a110cef303c6044427f85150a2e14b42a283872482216c3e087b90442059415b8a1a83170f3c1f3818a84430884519426b8e161ea2110cb6d214e2f6a104ca6b06060c1c16882d304c2178440a80ce83ff05ac29d8fbb148d06160f1807f022201e40bf811b037e06146d48fbb1366078c0dc8bbc830b044403c854702fe046c0bc8647030906fe0bf8c470a8e0cac8df859f27ea0d8449c82d7223906160b987bf1eaa31f208dc079022205fc03f81850236097c7a181bf03db0edc17f41bf822204a612f811d0a8e1384205850725c24d340e586088237078c08d83cf0251046e088807f00f205fc0c284e10a8e102c0c990ab023a4e9c0b987bd1d8a06fc0e5932702360a4c5b7411b82e61f043dc8647188e436c1348ee305a2008c310811a837f003c0ed818d22fe0a5c9634193a1b605fc2a38661252e0da41b2856d082a09a40c9862103d506161f3832b1e86005a0bcc369030a0d92094c58d256d01e603c81791fb101e60bc807903c616342d887bf0e1604a40df85af03c63c7c00783cf081608f40a1858d0b621efc38581e3001e4c1410081ed1ab20bd46b441bf9c72)) (q (ReplayFast.packedGroup 6 0xb4579818f17ca3f4c3e087b9003e1ae4007819d108e0bbc26a8b60831f007c35c833100fe00b45798165001e0bf2016c6b906621af40168199001e08240c78be4833300b419886b902ca003c58f8539143a4252016c01f066208d4205802d0d72003c29c879b167a49dc61a402d803e08d4198840b079e1354007879b03320d9c0168b02833314e400783670d120664a678b0286631af45588a8b0d722acc550832f82e61f043dc8539071508e6544823914f50c762e5937e86371e8400f42d583f20b446c742a583224ae4747425d8b42527a110cd750441095e50b90ab14b5093e963901484632074798920d1659088621383b30e2e205c839879e841329cc52e8a190a7249da0fec82d164107b629c88510e321f047d08e72833b12dc8ca8b10831f0e8c3ee82308253151c779924526ee527a02ad245245e0c1a01dc987001e275200fc6b9003d00b61d083971661007e35e8257005a116c104802d04ae00ec00f805508b6436c1f3832b1f1a167c1278ebf200a4df202ac257005a07f402a801f005a08f420583cf025231b45b48a7310a23f7a094c01f0076015411e840b079e095c016853909220c6c4168a1880ab088402a401f84ae067400f8055805a07b200fc12928be007c11e802d184e003c559401f825200b461393030076517c1f3802d031e032c00f805517c907b622d8ab2825300b40f6812884af00b455941ed83da00b411084250a8e221c4448c9b045611da110c02d2606326c613858d260600b4087cb2f0a72043a094c129041300b410483cf07d2309c0168ab30916415c5974209805a102c11e8ab303fb03246134129825201fc18e8ade83db00b4613818b82222aca094c02115fd02c612b82e0805b1af4016406f811237fa035c469132900b6037803b005a01ac03f8c010d1607a412f939105fe031c16389351b36191c38483630ece4e4a04ecd5708961222035c02d007601ac04e83e91f1a0b4475f827d204e045c1958f43272212ec733409d805a00ec035806f01924b84036930304be2fcc04e8a43032a0e6487c86470dfe4b6c15f8fe9230102763828a4280d700b401d806b07ce517c1958ebf049e3e3411e900504fa0b4400f94c880d701bc01d806b047a102c1e78f7d09523ff40588a1680d700ec016806b079e097c02b809d02fe07b41b0411b88a2121204eccad02b61e9c352406b805a00ec2058129007600b412f8057195a0734970402d80de1094037818b00760274a2f806f047a00841f381110ff2007c016817d00d61a6433a8ee903d501ae29c806b05f9007e20b8419114e007a035c02d02b60b34063806b041100b62a387f927ea00b464080910ada07aa02ac5470ff206a406781fd00aa09f47518c80813b01bc04e80208163438c40c8fa90eba02c204ec06f001e40ac04e83671661027600790ab163d01be558803b013a01bc01d809d023608845b2847a84434ffc19593e31e86191c0ad87ed0d4a05fc16b8181003e12fc9ad411b8076027412f822104ba046c56e8ad114120f7c83981950732474440c86470eba3f8c1b1411b82360976110803b013a02b41ff8413044200ec04e80ad0b160972056c25f04561de422180ac84bb0ffc1f294dc84432ac4110811b813a00ec2c592570a722a8c08d89fa84432ac49818f7d067e29e204ecab1013a0ed2095d35f1e59027604e8aa1260605cc3e087b928b627ea04ecab102560dcc04e412b8256517c11e818f8076517c1f381a9019e4ffc4178aa103fa098c16a8eb50bba1784110818e83fb07f433787f9058a024404481cd03d615b401641fd89720d42095c03b03fa2b445438ac31f860f8c2ef82a5071e206429e875d15de04ac7cd42398c9a0cda0fecaa30b161f4429c8f3b14f5064e1b4815306c5046e3e091990de10156535826304c2097201dc03b16fe1af40c9803b03fa00ec02a92a30845015601d805503262df41f38111002e0cc202ac03b16fe00ec5b7811b00aa00ec0c9823321562c0208dc03b023606d402a823d032607f60648b7c823700ec02a811b0472286a08dc03b00aa064c0fe803b02362c020fec22b0192288a08dc03b16fa2dbc08d87d116d9064e01d8a8a82db1044974416b8676263a04eca87151229ec049d20914fd01ce049927302da0d8a01dc6bd032605ac0648c27032605ac06480550456166401d81fd14860ea481686a5137a01cc60081e91f22357c0ad80a5013a48c490994b9183100ee0c9816b019200ec600802108960a161ef8bf280774ffc0c980c900aa08ac1f49239050a290c0c589bd00e620bc5f987050c8e0a5c01d809d0a6107f606484cd0041062e064802082d7062c0c9816b1aae0084600844b184d05ae0b5818b07ce064c0fe8017001907f60b583e700aa08f40c5827703261a942c9853300420cac2cf903503ce4014049815b0f5e3aa40ae8363060e1c4c3fb8647018e19fc26481fd0c26078c5af418b82d6015411e819300fe0f9c088801703160bf4597418b83263f4c3e087b90a7201fc1f38111002e078c0c58be50742211c3418647137e305478d94b71835062e0c981e31fa61efc385807f07ce044400b8277205626c4a5b91550dae2f720b5c19302d601fc197416b83260cbc02a8193047a10240888fd30a721f043dc816b03162c845fa831b06cd062e2a384e103161c9465193a682d7) (q (ReplayFast.packedGroup 6 0xb40df818a80a31ae402880a5805a2aca028c00f0b5e01440cf4075873e2912039c00f171a2c448ca8a2480a300b400691790d720f9c0d494c50222151c016800d00a20664788935104ba13fc112815b1275014600681110a8e077402885670ada1b3417b4051822200342a381dd035203e400fc547003d00b63e5802d00a201d4734807307ce29ac0a480a480e700342c5869f00e50296028800d16d600b403a8e690efa0f9c19591bf01260d840ad80a514ee05844fc40a58d3e00340c28b1280eb0144006807501922a6a03ac051005a162c34f800d0b5e01cc00683e7037e29a2028c0511cd200b4028800d234603245b289fb02e61f047d487910f7e3d5463e80a50f8e2aac3238f1b0b42260c03a8aa8814b05cc3df8f5518fa191c3e08fa90f22162c4c489ff206e18ac56c85a11e361f52049c16500b24e32028c02d00a211ec1f38a6b012622b416b409387ce46fc1958c971f1a1a7c00681bf1ed213840b283610302024c267809d813a138c75b409d90a60bda049c3e70b5e29a2028c02d0d3e003403f83e71ed20cac8df8a6b00a220dc0b2841505ad01461b183610c8e056c3c5402d8d3e0034016805100fe2a7c9048a9c80a3027401680a5001a0144410812b01250146016800d153600b405283e7001a0144095409d805a02940068b6b013a02ce5d982b6814b003406493030125027601683e7014a102c006823516d602747018e390552394a052c02d001a2dac006802d014a0f9c2d7840b047a01460d494c50a8e1a7c05980511d3902ce8158bcf1c4626aa052c32f153901460ad826b021d00b6016869f078900b62c5869f001a16bc1f3802d019203c4981902702d602947888051016614b476a807d248212ec3df87951eaa03d431580d7267103d60d78abc814b00b481381f501e216b4270800d05ee0b9407a85a1017e463c75b8582805b16bc052945f033a08f426a802d24821efc7aa8aa1035f194c63e40a5801a02940ce85af28be08f41f3869f099e014429692410f7e3bb48158bdc80a33c44056856d00a102ce1e19233066a02ca052c19d0b5e517c11e80a5056a0bda0cec0a507ce1a7c00681a90a8e469ca62945f035e0d5c78893510ace15b427f86cd039a39b49198f0d033906be05281998a8e469c00682f7033203d20afc2f51af1029605281af001a057c16f83a903ce09b40218d8283cf02940d7815f05be0ea40deceeb1c71029657980a4835f0294006945f046a06bc0ee8bb30a5a490426787bf1dda0adc5c38a63144106be052945f001a133ca6d82f681d31a241e840a58b5e067c052800d0a8e0774074419d82420c9a052c5af014a08f42d08129001a066610680f985ee03e417240a58992066405282791a8506662d084e1001a06a42a38211268a13241f381a922c207640068bb726a63934290837f222a0bac1e083bf0c05063e6e482e482cb3b3c41b40b38f5602ca0afc9f717222a32095d4cb0f7e1c2c5dd810f02c6289a087d1551fc2409458a40b3a48e208a028cfff0f5613fc5e88050815b3c4467b409d874228a2049ca9d172227e2039c07f153e41ac53b402d8a7614dc501401f82fa4fda006c0930d721af4613801f0d721af40068093015a00b40398e69013901ce00f800d015a517c0de800d07ce0cac00f815f1d7e1ae45798277206a358c03940ad815a053400f40ad815a06d4087802d0b32024c00686bd044102b6087802d0126003435e801f01664dfc1e783b1003e00349bf83cf0d721af4117810f005a024c05687790d4a112ca3e93bb18ad043e01680930d7a0c6c087812b09623ff45a2412b8d1208c4359410f863602ce01680930d7a095c344800d003e1af411a84d5241e102c1e78bf30d6620643dc8b7d0fe2304a016c02d0127007c049822f11220c6c18e40938126007c35c810f00fe2b7c54481ef001a02cc9ac83e1103a0a947cb8a0b046a423c73b86a48167024c35c810f00fe2a2456f800d15a60f7405981ed141502ce00f80b3021f003400f80930d720664065858d02be043a049c6b9012601fc23d411d8a5e4052059c23526d1024e2c5800d0d7a007c0498af30656057c35291ef1cee1efc7548f4d1ac6079a049c00d0d72063c0498165016607f450740b38d7205940658539141e093c59081730f823ea42c587c509c2003408e80b28127505c53c400d801a1af435c81fe801b1ae40068be50d7200340ce8093001e059458f40939542003635c81af00fe2acc00f86b9035e01fc00681f3012604ac3fe808f04c20b12095c19d035e1ae403f838d0a7204ac8f083a313fd07ce35c81af00fe06740f98aed13f506be0ce902b0d720c6c0cc8b2f0d724654522419d803e003404a84cf0d7206bc62584d5249236a40ad819d00fe2adc55d8ac510de2af473a90e7079e0f8435287a314f506be00f86b9033a01fc0068235012a135492484cf04122b7c5788af5111214e42c493630d4a41a40d78a888413007c0068da902b61a2410491a70a8e3d3c35242098d72067403f86bd086208241c6801f0d72003411a8095249236a40ad82390f4e06bc35242098d12162c30e8d30833b007c35c800d046a102c1e79303031e06640658547228e063459781e3280a082a0ccc6b91565063e2c5801f046a102c1e78e74805b1af4558400d805a0cc435c800c805b0cc400f86b900fe) (ReplayFast.packedGroup 6 0xb8c8fa427585c6476a079c2e301e509c699680a481ff03fc052426d85c633fa135c2e322d109a6171918a84c70b8c8fb426185c63c5a12fc2e31d9d095e1718784849f0b8c3f4424985c63b9211cc2e31d6d08d613080a4846309a4052422585c609d2111c2fb014903b607680a481cb0394052422184be029210fc2e304e10876171826c81ef0b8c07b4211860e0292106c2630149038607080a481cf039c052420b85a20292075c0eb014907ce00680a509fe07ca077c49501de02cc05c83c88413087c7d741ff9fde141417488c51cbd07f641b80ac83df0db43a88763075501d60f78cd300ea395433d8e6083e7077435241ef99a61b8c71c41ed8a26149c2928f7883d70a1460041e78e5609220eecfef07760bd46de8e5f09da39920e8c00d037e0292064c1ef019106fe6f68dc505e6375a039c82f00e506be4179426833f20bc0f5419d905e1d5a05ec82f0179066e4178400833320bc4024185905e48b20bcc82f286105d641790e4823b20bc27b4119905e4cc2081c82f263d03fe417932481eb20bc40a40cb905e458a05bc82f223502ce4178efe815320bc759408d905e420a040c82f1d6901e641787f2804b20bc2f04023899e008635e8023004a324457a800f0041009601286bd1831009601186890166005403c8081004a2a0a040c0150d1202cc08c807980a240745668079185d00960078aaa80471af400a8a6d14de2814028800f14ae42ac50a402199222bd45b180512382319a00ac82f046a009404a92491b52003420580cb004201441fb8015034a37dc0ba8f750152008c3a6881a80430084012823508160f3c35c86bd011a36a40ad8ac3016e0204352402181961ae435e807f184e08d401280cb0d7201fc01080810d4a102c1e78da902b61e9a065c235004a02549248da902b6102c1e783e7002a020435287a70d72009404a9249046a102c1f38015010236a40ad86bd079e1a9406580ff184d032e07a80b78f4e2bfa046c341011a040c012408d804a08d420583411b520034052882107ce0742012c4cf046a102c04686b90d4a1af405b83cf023a032c0128bb8823b2a6408e8a96811b02342a38235001a08446fb817f02f219a4138408d846a003405282ed055a061478b808c830b003405282ed01ee0ab205dce0d0712390a05bc19b03521af435c828f046a00340ce84cf0332102c6fb877d030a169c138929b0b8a4eb40788da101ee0a2405b80bb0d8623a42c18f370a3634620cecaf303370a3c11a800d0332102c6fb818504e2171c0cd828f05b610a4078813f052d066e11a819908160a3c0c2800d1bee09c421482970b9217e476792970d7a04fc35286c30d72003405280f11b06133c1db918f0b4e377c1de815b1a56066c07f8651072e31b20cdc0f5156106661478235001a08440cc418f801a063c0524199881606160068199030a0f9c94c812a830b0664006812b01720b742e781848333003417b80a4832f0d04010418b8d9e18ac5aa8005150506161438292805b4b1c0168b7c8303003494c416d8a760e6c7b9416b85fe02920a4c149000a21aa0a4c14911c505861288253079e0f0c1ea88da819f0944126939f019d04ae17f812a82930944126800d02570b94052410f905e09448d44107820e2a82081c0952492005611a800d1b52025400a82c302060b12084cf132756190c3574103851a416200ac82f0022005207ad0d3156503c646f83030149035e18280cfa3f60292059c3a30ca6200a052ca9b014a02cc784932281930f8423290fc81672a6c0028bc100a22f2a054c2290446087408440a5801e2f2a04ed3e5276620643238fa90ec23c3a049c103261501d61748e2f1c6619ec713407384a2475200fc00f154100762a88b72803719dc2e885cf0352151c45e84e100360bc400e8387070a1c8417283b7191d007633b860904fe065c6748b6a803719dc2e881a90a8e22f42d184e100363a5c27e86af275615cc30483848037006c2d6800d0cee174c2e885c5003e06a445e801d07060e1413f83f31c7a1fe4402401d803615cc2e985cf0b8a007c45e807304fe0df40b6801d208101ce33b81a9070e006c00685ad05c617f42ea85d3003e0dac45e86c3258a0fcc71e83ad0ff20b0c04a8089004601cc0548ccb0592333200dc01f09c2151c0d486770a56114c2ea85d30b9e006c18382ff0172008c3fc9262803713842a381a90cee14ac22986090baa174c2e888bd0b4604a41c282c3012a006c03a81772756509c34b81c280eb06a427085470cee14ac22990c70baa174c00f85a309f62e8424d942702ae494a00dc547035213843048677070a033c2e885cf117a0c0c1db801b05c101ce35b8240803f168c0d4801e80a31ae4016807f014900b635c805100e600b403a8d63266101d603a802d805a2acc028802d01e203245f28a451f6a058c3df870b22aa2cba039c02d00a203241f3800d00e646fc03a809301961a945058a990b0e1f1426a8af080eb0f9c1958bb5237e325c7c6800d005a2f34028836106c6056c32387ed0d4a133c0c0809c80e700b4064800d00e602cc01680c900e600345e68be500ea06f2064caf300a101ce0398a9880a300342d78051234603240cf83e706562ed48df8c971d7e3da445e81a90d4a182429785871cee1efc754819b1e8d0326028800d234616bc0cf800d00a2))))) (q (q (q (ReplayFast.packedGroup 6 0x2a9a0f4c37503d219521bac55d150105f60be837487a32b2456a875f150105460a8925887470e741d18a00871f0e741c78ac8879702fc05a80d687930b7c07843c59f5e030e0618eba877737a46f78d431bd6375c0158d9e8763198c32e801b00490e5e71c83471c690e2e74b8108870b010c19b40df81be0d8400f434d803619c21a4c6ab0d3908ee2299320843b0e5c1be420b87162eba0f9c0b901ed058693a8dde81bf10d49e440ab9a0e339c1a48cc4806b016c7d7402f81123eba001c4e1005e000a018c23b09a608fa017c4c92289000e67e8d0b123208740f9803504420034001835f09c2082c22b84c9000600d46928d0b000a0fec68e8cd91a2e17bc0b0802f195600c406f80ab023e32ec25f94ba82c33364111834d02c233d449e8cba869b327c4758cd8843b15e40f9800306be15a4357420b976234aa043c087195500d60f9800306be00d41dd80878dd233f201ac4c90a32143c1d98fb1027e11d2001ccfd03e6082c1ad834108ae093427383d1043a33d400183b1010e093447683b1198a347468f8d0b1a0e32ec69280350bca0acc432861b01ba1cec76c8cef0dee1d0c1fe8313036a0014a064003800607ca10ec1f3043a12f2105cd2b19fa34741058457198a10ac3c38ed9043a33d412685190a1e34944328cbb11da11d210ec4c91a95021e04380fe841712f40f9402f805e32aa0f9c4e10a1e0f143a983d1007a082c13b821d01360d340ee81f300e209ba1a6c38507960f2465383531961082e27284e1041617e4338420b878a1d4c2b4800d07a200f4126857909c2139c07886af07ba022c7d7820b06990f7600683d119b2050c89343d18a1e146423a434d9a56322c27384e5067a0d321e5c385198e0d4c69943c985ea0e1466183531a090d361a6868e878b132428c850f078a00341ab84750132525a1e2c5190a1e11d42648457049a139427088ed027e3ec467a9497078a0a3c10682bb0ce215e427085190a3614742b4850f0d5e347c67e83c90bce322c347839d196e3b1c67643c99a5a34cc2f783c8878b04fc26480431f6233d412688ed08ae09cc2e28cfd1612010c13985e3078a32ea1e4ccbf078b33bc68f829d1d8d0eee6588ca90cf632ba1a6ccc51a560d34683438189c231aa1b1c3531ae10d464c189bd067f0144007806a83270c1c0c981530696007a18cc17f29c90c1e1b482f085ff121c01142f7a59e2cb2178c351003d0a1e1b1801e84df1a3c55c4237823e1162083c3070b9239aa00fc10729ae08dc00f8b1e846f465c0288bd4826f409c09b8f62816f171c05b41ed8a3e07b2108c11f04dd05e61d48aa682cb498c09540ad82ca02b202cc059067d059e0068ca482c304cca58410b87a6003206ec29d01b90346068828681270bdc108406580ca027435b80051566024c0858591079e05840bc410b87521a240328093077600141fc84cb21c6205c40f8f550f06480c987865f046e26eca038a950442510c0ae406581260eec00285ab0b2a0f14032810b0ca214cc6188ab70f5a3d8453d410b8b2a00145608adb0ca64c647b083cf212e197a032c10b023e16ac049854b07761adc26585a909c2166c2de8167098213441e5817d05fe0c6417892f5101a0e048b9863f0792070c0d2852b00be115403283f085ff0bfc07c43cb8b362c6c41c93a51db60bdc02a43c9800a29ec1d49318878b042c08f83bb0b5616543448093000a4c441ea930926323cfc40b8ac10c8e3d5478792f5240605f418cc4cb09a23b6c0ae410b87f2135c2314093800a1adc559809309960c62049c0930aa902762a1859b0996135c268895302560bc438782f68127170c04e83bd021616ac2a1859b000a024a1dec5bd1ec5042e2d58591000a0f6455180050b562abc18484f302b60f6c35b80050656258c4fa810b1bbd0eee00284cb15550ed61978078876733d41d8ccfd05d234921cfc0ed073d0af611080890579027635b809c8757339c69282f319f90ea60028596873f08d4108409d800a29e4559809d000a2acc557925d14f10e6e84387a68127024c5514319800a0fe44fd8aab0632041a1cacd691ab20bcc6a44269817e09d4134438b801e2a4a167c61f015e0b3a1c4c0b307950e1e1428582870b32a46508d1486ff0cac052437d98c2003c5644343999233541a18cd086eb05dc7d7437398e2001456e436b9cba38ac1748e3e816f173c23f80b685c714e430840ef85c603ba0fec2e303f902967a180a486cf0b8c6b9435785c649aa16ac2d501490b6617182d8867f0b8ca51416585c6059202ac055014901ce03980a4815b0b8c05640f985c603e202bc057014906be0d780a482bb0574052405985c601620efc2e303bd0cee6e580a4833f067c0524017802e0292006c00d0149091e12380a4866f0b8c89740cd85c603320e2c2e303890cd617184a686630b8c6a9432f85c61252193c2e309850c76171911c86370b8c948430785c64162182c2e322290c0e171837485ff0b8c85842fda00a029207ec0fd01490bee9d880a485e31e3c05242efa14a02920ccc19901490bb633280a485d731bc05242e59c7a029216fc2e318810b7617191aa85b70b8c4ad42d785c61912168c2e319e50b261719298856b0b8c41842ad85c624ba152c2e30bb10a3617194da85130b8c7884287a7f60292142c2e3231d09e617186c084ef) (ReplayFast.packedGroup 6 0x27c011800d01e2010c06e800d056a08bc0d883b480ff0034085809f06d60e34006810b013e0dac35c807f03d5042e00682c9021504466c582f51c69042e011809f019a1ae42558023013e07ac06640f786e2358417a8d7e81d331b41cc8a7281bb355c1b540d383620b62066c00d004e313c17a8d90816b07fc13c86a4815f360c1288397068e0bd46c5409f8812008a029c439001e096a027c309256901362e285d1069900de229852b00ce182a01ac3cf07862232017c66d043a082a015c54d09b100a686d802e8003398c01480d31c8a00046b48ded0056049c0928d971b4e02d40268e21006a018c72a8e611cba0fec2ff80370446240c71887430c3e0c8201bc0291cc200046b48e45005604946d381271b2e00dc06983850066121c72f900f0bd21184191404d800235a4722802b024e365c0928da70052010c069826b000235a4722802b024a369c6f6804d004e16f406d404d9c8a00046b493d50e5a1ce4014802b024e365c1118e31059639741ea8e4500020a6c6b44035843612d40784001804e00a47228037009a38c401a8e210002398472a804f03ce08843a1801f073a240a027c029009a03c402780d3007a09aa000c0351c42013c722804d1c62187c0788029007a00dc069813908ae11c47308e5f0bd2000406e8487070900d6014824d009a03c40278035007a034c6928d2705760ff49a9854d0199013e0268e31005200f401b80d31b4e02bc0278e2105764d4c22b84711cc2397c2f492a90fae3b6408592aa809f369c718861f006e00a469186052542014c3e6872d0e621ccc3a787390eee39841678e891caa0eb4256867b1cca098c1e4824f1b7a0d04725932b06de052c1d783f3064a081c2df804f1d8e14f48bb90fc809b0134074809f1c4103a601482231b2e00f4722803701a6349469382bb00ba0ff49a9854d08ae11c47308e5f0bd24aa43db874b1256369c08780cd83462bf204fc029009a088c6cb8e45006e181404f878d1b4d027e026809f0e561d0c7228e55006e0dec7708e5c813f39143028e55006e4ac49538e5d06f6369a026ce451cc2013472a809f0cf6399204fc029007a0b1c7308e550576388404f8da700b6043c069826304ee0d6c8608112813f00dc01482551a4624b4029872d0e621ccc395874f0f6e1d0c33d8e6504c609dc6de834106b6392c1b7814b0ea20c942df85c12552117433e84450192013c3d886d30e7e207417c930902460c5a027c1b703410136722803701a6101c4d040379c8a39541598e608053013471080930052034c02785f3275e35a41978036809f37b40148215009a38846f680290796024c0958d251a4e013c01b82391d820a32027cd69009e04c2026c029012604ac069807d009a35a4027c4bb249d013601480d3025637b403e80931182218472f80270b7a10e400784bf1cc2118455440379c8a383c9ea8f0b019900ce24f8045066d00ae069802708c500a66d38e45006635a40928e0f054e00a4027802b036a01ec36d8723009a0332015cda71c8a00cc6b480930256034c0158036809b39146d380331ad2024c069812b005703cc72f802b1cc100de069800d1bda4cdc12140339c8a024c7078033009a01747108291173e1cb4391809f006e397c6f6849f08e244cc4048e611cca36f415591fc813f00e40744033812600e409580b91c8a052470780d31f5e051c73082a901ee027c43e81b51cbe0b4401b87230e8a0c4c0028ded006607346de40f7855217ac0698457099211c4954832706ee397a019c0330e4e1be40b7834f1ca903a606980f88093115c02440d381d2397c0698d691cc23914731802b1b4e04ec6f640e984f6133c26a8edb0125034e0a18dec819b209c73040278d7a008c2048027019a0d4472e40cd81ee35a401380e900461af400680d31b2e525c16b80391b4e03e425084bb0992127c066822b03a60bdc0fe811081ef009c0748e45001a03dc06981251b2e369ca4b84bb055903de01386bd137a009c074802308120cfc72e402781ee008c7228e5501d2095417f82c7004e00346cb80d907c1009e08f800d07f2031c099813d05f2369c6b48741009e0ac4388831703f61d1c01381bb253d0bfe011814101e103de35c800d037a04ac04980df0172010417f80f681d31af435c8ab301d22ac2128c2511cc90d562368da4850f0d2c143431b8a8e48bc08e43078f864a0a01ac039016a00d2182c63d0ce10c0e267824284c317442e4808d207103ce24f804501e5094e4468311000a003c1be83df06e5094672382f51b31074632e86630049042e09580f1063617e403a40b7a72a3cda011c1d104a602e400681bf1a960b7424380b704c6042c3119039004502de00681d104a602e40df80430816042c2e38225016e0d941db82c8816f00340e881bf04a602e4205810b0c4a188c2eb8cdb04a2352c66c80b70ade0c0a129c17100190746006815f9bda057c6eb41bd812607442048253001a525c09e82c5072a08bc35e8e09001a063c0de802c84a709843208253001a04ac67483ab01720c141e083bf07a602de23f80b6860b060409540b78b8e160c05b85a10cd50aae1aa8e0e84c304ac0c783bf0782024c05c800d075633a41838041060a098400a886d0b420e1a0dec1bd05620aaa12ec89d04ba33021f0c6b900450f7629c9283073a3cba1bacc0d001e)) (q (ReplayFast.packedGroup 6 0x1620fccd5903f2390a10ec21d08ce355210ec4671c5e1184716421b9ab20bd469b420b9aa238540938d7e841301440af4205858600720a2c14507e201aa05dc3950176118470541ff8532387a0f9c1f3025507f615982a11c2907ee72985f51c7107e62308e4083eb135402c41ef835608220f5c5f10201001e00392ac809f001c02741e9800e094a01ac0070069079e0038302805f001c01741e1800e0f420efc00703d1077600383a283a7001c1c741c7800e3222096c007025900c60038030826f001c09b41bd800e09ba0ddc0070f49062e003818a836f001c95e4179800e05e20d3c0070ff50686003862c822b001c08a4197800e33c20c7c0070621030600380c081b7001c06d4185800e247a0c0c00721c105be00390c482d3001c4c84161800e09020a6c007047d052e0038ae4828f001c643413b800e2b5209cc00718a904ce0038ae88263001c564411b800e2b8a08cc00710f1044e00388768223001c1f94107800e2f62080c007180d03e60038c0c81ef001c51c40ef800e2c92074c00707e9038e14a82c10039033600380cd0b02132c24f809309920a242fd804b087e298435f40cd800e033426580e30512000c4c8849d092e160c078800706ce1afa071c093019b133c06640d3800e1aac35f40cd81a6119c00380cd09961afc03ac6ab00e903660038c0881a7011407c40cd819a0eac001c4e100061bea066c0070936128c2c18991051233a205ac297003902ce0fa83ed1f1102b6003816880a7001c02940a38002044c6c1409f8462024a040c00717ed01fe00386bb17ed01ae003846280b3152402c406781c6243202cc007180901460038242803b001c00e404788c23652021c00706e900e601c803d012500b600386be8057001c5f4400985ea390c04984d51db63904004802d000a00ac575402d800e002417a8e430126135476d8e4118f600ae2308d590286057a004c093090e482c0044023800e303a010c1a71de900560038438801b2a9c003c09f000d002624682f51c81001e0218023019a1af403f80090056008409883c3001a00b4003821f063a095c14b40078042001c35e807f0012010c01180cd005a00ac028813107863ffc35c8015001a171c2e4833507a60a5c0b080a30a8a02b2010c0430d7a00840154043800e0504011402b8046001c0a0809280130534003c007037a002400640278dc208ec0be400981be024c02080f8800f1af403f800d004e1ae404f802b0bf21eac10f8009000e07d413a4007804e003401585f9043e001c35e807f013e1ae43d58fff063a098c023802304be08f418c88d7171e0b4c14582968057009c35e8047013e01fc126800d0056010c2b68fff01de04c2021c6bd004e011c04f807f0046003412f804300b24a5c7cc83c3247208f428b8269044d011e006835700a1010e352809f0d7a0034013825f0056087c023806700860772033c023045601fc013800d06b207341e18067066a3afa033c0270d720adc1694047804e0034015821f0b92171c35c8047026203c40b083d2808f0034021c46700e900ae021804702620d92013c09f004e1af403f4027801a009c23383c30056046412480748057009c021800d05120b7c23382dd292e334c12e80b4804f1af4028826700fe019c34c813106820eb435c802b00460a3c006806b04c619ac274823d036a008c00683f91b06033401380d3016638dc0408db681a736140f78d6e816704446c48db501030db43684027801a0fe401382f5022207bc6b8406b80a2099c03f824d00ce020409885730af200ac0118365047a00ee0e78ea3038e1822015c02304660086028826700fe0934033808102620f0c006858104d2188c1e9811b00a2099c03f824d00ce02040068d830d0e046401585270a52182c15d803b099e008201dc051081603340068d8300fe04c41e180670b0209a408c810700020484088836d007500ae028826700fe019c20581310786003431183d300221604134857d1ffe046413286b9220a00ac21e84c9099e04ec21f91250576198432380b300d6309c5fa9197165d02ce6908aad155229e40808aa280d700346c1840b0002033407b806b040a2c82015c07f02620f0c00680670b0209a488280511b06099c12680810d0e15cc2bc840b0232008411e84d900564fb43048ea280431ae400680150042096c06c80d322fa18ac2ab406780a2102c098807f0afa3ffc1e1811904ca099c35c824d001a488c1e38d7b03c215ec2ba81f9016604e409982db0b9e175c6c182c300c6019c03481df0cf214ac09d802b002a008406c88b701d100ae015823c8277133c25284c9047a0ca421f40e981d21a248be4139830a022411e413380a2102c006807f02620f1c1e18d831ffe15ec2ba82db0bae173c132824d0166046435c867904b602240d383291bbe073c2958069058504c6028800d1b060d6c1288113004d041e090806a81a703a45fa8539001e0e6493b8a18815f132421f40518d7202bc0698051003e041c0cb8afe820f003435c801f0f56194c12840d3804e02bc0068d830492041c00f825106a6034c17a8db4815f00346c180270222007c057834504c636d417a8d7081bb0bd400040d386c6094203fc09f01ba003409880d300fd04c6011809f00fe03740c080cd00a2355a089c67b0217365417a8e4281bb01fc028818f0292) (ReplayFast.packedGroup 6 0x1860278000807f06c400080050a9608b48478b4f029202f41e7807c80470184094400f8ad644da000c00501f2010c077800f169e0004838807e801f001407c804301de003c07b8e770f7a443c01f400f802a008c00e800f036a053408f4023802a06d4007814d1f6a1efc385853b0b1a003c00280ef03c6217c42a820102b6058c5a780c7003e000403f80ad00464344323815f05f504866eb81211a8504a608f801c807f00fc0154125817234ba08fcdd71bc20acc6f5405d80ba028208dc11f2929028608f80a0822f047c08b4119823e0582028c11f00a101ae0fa806a81d703ac0354113899e01aa087c4c500d5043626b806a821304fc035408f811e01aa042c08500d5041e086806a81c3038403540e781ce01aa041c08300d503f6114806a81eb0194016404d809a45ca064c63f0691030e014818a816b00a407e40ad80520bba000c00f00010296014816a814700a416a40a188ae028204dc4570a9d026622b843e80b311c402c4097885e016204ac46b00b102462378058804b0524012408b80520baa043c24503e1005e888832b00520bb40cc400180020014015919701dd0006043810b02e61f047d48081011616bc0028001020e005c07b81a10a8206440358197209a12fc00e80590a7e0dfa00bc081010e022c08581e30b5e16340928017079e4ada000c5af000a0d048ca800101ed022e085800903c606e403581430159021e04080050b5e4e8400f9195007e03da040c00501dd01f62a586b70736042a03ac4d100b1018604a806a809f1adc0854047898e016201fc001005a00348388081222206a40148539040e1a5c86d832b05aa0bb417e819902de15ec2bf803f0c4e052405280251f5e07b433b82830c15000600f802d0002011c8cb8130808f011c1038fd311621f040e387b90b463a5c32388b50055011e10381df03d207847e987bd1d8a39cc85b81388003007c000800d11622d3a000c02d005214e410385a30036000434b883d1d2e20d4039800d007e0304172403f82b60b3406380f0800300b400d85470b46007c0a4803f0002191ca6f84fd0d5e042404685fb069500fe3fa87ff1f2e3f4c85b813a800300b4014869f003e14e4000803f02760464089914f01924bbc83585e50c363a2c18f85890fc2046c3d984c90c1a016201fc539040e3f4c42f87bd02b63b14060801d07422554027917e806f02343574031807e00dc22482c30d564514333824d0bf6012c6a68edb0a8a011c001802908d6018403a925b04fe09f40e880310a5611342b8862709aa088c03e806b25ae0fc2018c52301ea06b40d88e6f006201ba03ac6ab0a8a1adc26a805119aa01ac02881c30c95018616185210d561adc2a284bf09aa01440e1814500fa03c201bc24d0bf6012c6a6803f006e1abc0468607058602d201bd145009617ec6a68edb008e000c01f870d049a1abc2b9808d089e3c040a780370d6e135403594b100a20f3201bc44f1e0200dc2de814500c201ba01bc54509aa00dc028806e808f00fc0258003228a3b6c2fd8d4d008e1c342a2824d03b6188429181a31f5e01d407886ab063501be078810f0289011e02391451d6222f402585fb1a9a04a402585fb1a9a000c12686af0ae600ec0464047a28a22f402585fb1a9a04a476d854500de4514126803f005205f402380e124a20f340354047828a02fc078403f807e011c04385fb228a3b6c6a688bd013604a2043c047007e021c75885f70ce6353422084730d560524045809103b21384291831b03460f1406b4091812e026c00e84e1039606dc57e8292810f011c01f8087117a10ec04d801d08821714584863b06d1021e0a48047007e0244043808b03263eba043c04721e6168c04384fc812300fc00c82f10312168c043c38b050d011e9498047010e024409e848f003902469498092810f011c00e9293219201741494047a52600fc014804702b901d635580c2808f0524949803f0052026404286730122091a01cc2e1025500a603a8093001204b46c18039044a05a410f8127010e03c40a4804701461adc10480890cf609443558263026a030c014826d218208ca096c075012617e4096807580ea02e40048047038901d60048039008e028c09583b3028e116403a8e6e828f028c2b9816905be1aba0a0c2130281011e0238146825b04b4078414782e2057c2678d4b037d050610a821700f104d61ad8276825b028c1b386ae81bb364c06e8e40824f390c06e8d94814716940518127292d028e35680a304a1049e10183310011011e0a18046824b05fc060410b825a2aca07fc1fb03fa07fc72140f38a9a016206cc2c5055e0072048c19301fd00a6048802881772ab400280d88067051c0028af8801300cc00481f902160162004c0470012127ca4b40338012011c03580bb0066127c0798355024a0872085c009008e1324a4b4047899e13540048047008a3b6c0f94047801204d40a083ba8013042c000821b0416049c02c84cf0012011c6c9420b8216135404980cd1db5049e26a810a8243049c6bc410b81e2042c0358121097601f4105410b812603c4000806b045e0484105810b00fa12fc118420b8416000411782050546042a119c16102bd08c602c8edb03f211840938d92845f086c000421d80020e541748fb11aa902ee08f94970992000402c82f305d2087405d422b8992))) (q (q (ReplayFast.packedGroup 6 0x3e0008aa2801700044fd400780022aba002c00114f1000e0008003003a001c32381bd0742132c11581130976184c34080a70ffe08640194003800206f400585a50052000c26581130676003c00994e50009004e007800300520e7c089822b0292004c491811b0589004e014809301ca41140be400f8002002c0018029073e003c00386ab0126132c08981bd0026037c1628151039a0d0c7604013800206f40c38004801f00040de939b01550016028921e8007044c0038003000a00a411185a50036129423e857f0ae2120411a85f90016004c35b800e802705240448faf02b205dc370867100be18f40e4400f800200dc0de4003845600042d280050052088c00d84a508fa1adc0de800f08fe15fc2b884810006001c2fc8647001605240908119034a009c012803b039e004a012c001046a0564a728faf006a000428981b30055004e0e880251a52004a01ad3f50057074c01083dd0029009e2bf80db24220312007c00f0b7a048200dc001005208d400282230006001c2fc81bd0016052424b801b0056026427a84cb000200a411a82230006191c0138035006f01440ee8de0806b000401482bb046a088c0018089006a02dc0e98de0806b169408c85ad0282494a013c0010a7a003c9fa802703a60464980807f0d0600043ff88011f2e1e0c2dc813328fe069a015c0470122025c04a8059001e009c08c85ad034a0c142954027a2ba075c0d1806e8037001c024822a803303cc2a38098802718f4180852a800f08ac0008007003a06f43098001022612ec721830f029638143c98846800f132c003822a801f01440904007822600040de90390ae615e484088a5000a002c2d28029000e3844058833b04b9001e00788a5029200142d2802904460f5c106914d006e02640038011002613f402140138002063c0de889d0036074c2e58e4e800f169400290390ae615e484088a501610016000800b0b4a00a434f812b04560014003800f07ae004c1068099037a00341ce8e551ca6392472c8e511cae092c31c840f1ded0036000800c802700040958007001e001411580291de6361c07581bd003a132c00086131c860c3c09988af053d001e01482e509960004078802b037a004c00081bd029204ac2fc80050dc20234338863d070200640158029046a191c115800b0b4a126408e84bb004e427c1c183890602001c2954027800214f40e980210d060f743fa8033034e3dac984807f088a156498081ba803304ac00285f902921b840468001000a08ac288850f001605240788ec1037a0544000802901e2143c2888ec1093203942dd809b0a2e145409582350032074c0818383218207dc08840198a2a144c288850f003100860008133085a0a7a00cc001005200ac09582351bc2103408c82c32602085c0a0827d071a393a002c001000a151c00f80130225001600294df093e03c2002c5a5001600a400c80f101ca127c27d8027000205240be85a5000a06f409593770cba1384014828104fa074c33c80690042066c01a81671a21009e01c812b003200a40a485a5000a4ddc07880e5093e13ec0be80890d56009c88981d0807316940958019029200149bb80f10052039424f84fb02fa022403182c280330064015c02901d603c200cc001037a004e0ee84cb00a23782005c00b0455000e2d2857700061292005c0130032055c76883bf025616040058ec301e2127c01540138032004c34b86950191004e00c84cb0072127c24b8049009a0c2c21b8d4f0b5a044c08c809301e23bcc02a93611da20304009803e80ab00042d683b70422489c0bc8cbc809b00642fb919c8073000400580190c8e132c2d280290292007c08984bb0072139c2708577205e09647618d8701160edc17381af009a007430980a71a020c3c0a5404d8002320413e82c100a204dc0bc8cdc8073044c00c84cb00563b0c0498ec10b5a046466d402b8c82169401481490cc613ec02a8f1302a60d740c1804d076201cc889400b80321904265850f0a221aac01586710a8e00e4009800b02ae3b04089804380a200fe08d81208073000426580190c8200ac33881bd0a8e0774355850f1da24a2401c94cd022600040288f630422489c6ce403980324a247688641005619c427a85150b4a00a40a4857f077e0ee4252812b01da06bc77493768057006435585110a1e17e4095802b02ae0efc768402b9d82024a00cc5a5029209844529039067a0ce434a800b005608ac00c80370a2644a41398164805708ac00085a507163e740de814904c2229419e81550016004c81c85730672096403f84cb0052006401b80990c124534075802b04e60a3c102811b1e6e04649f080428057038c15f80a08033002c00c8013005200ac10685fb003a453407580a100ee184c6b3402ba0721a544528038800b491491780d6800300141bc8000800b00042658001098200fc01580050202528405d404f81ce027a015c081005600fe086800080570004015809d000a2d3c00086b70216019c3d6807e80570004265803f000a013c0308f0f25ea056c20d80f70202070401540618002132c35b8115007e191c000859b0a86132c260800501ee040401580bb032a035423c839922e240443cb90ac809f00fc000800500e203dc015819507323f6c027403f80c200fc00280f7000201f45a794f3077a01fa03ec09d0001) (ReplayFast.packedGroup 5 0x1ac00692830f7a1efc3ca8589004a3a6c23c849300460424222879d095e1864210841f002e06d40828ff30002047c08580290c5e1f9436a86dd0e9601ec18a8d3e8057000c0a480010cbe030c865854701ce03846ff8fae804b000406380238046051200bc30725f100462d180488003003400c8011004a03f40008f7d021600a4015801701d200b401c804f0086020c017822104e2015c140803f008a0292017d4150cda00742028715053a001442b800e802f005c016c02d003d005e01281a9003203f40008f7d0216052401480110072009c0278047002e3ebc01e82bd2102007432383a505c500b601280fd000200647be810b002200ac1ce940f05c6191c8108006804b00642d7814d004a014c0358021088e4a0c3e08fa90f7a3fa4005800f1e9606541ec81e523cd0096001806b002200642d7814d005e03ec08381eb25061ef43ce92f90175008600181ea8033003400ac0650029004600880650019004600181eb001a00542c490768007044c001801d045601dc0128d590226006400880ed00060074010822a8007132c01684cb09760044001822100321284072811301a2191c33380d3001a001c05d8015041e10b4002839325ba01440074017802e01fa028c0b300fd0136824807e80970dfc03f40499d2e01fa023c0a300fd0116039807e8087067c03f4013875a004a01fc0b500fd00f66c7807e80773afc03f4039a1b601fa01bc0cb00fd00d697f807e805f409c03f402b8d2e01fa013c32b00fd008602e80fe803312ec00c811301e204840138d9f1bae048c6bc4019802200647e28789087a08ac08984cb023216b402880f1012609540c290390006169445e80350c8e088424080b1010e14f400e802f00ee184c015830f004100d6001835f229900460048037007a0934089803b099601b401a811900a2069401c80f1018e08dc16b801100f20f3c097800d0dde1dfc201403b861a003201cc1130996014415284bb004e03341428119034a1e2406e84a5044e16141e784cb024e044c115845f002a1cf4006403782560a94049403582be044c11b80b902e100ce7c6807e80633d8c03f401980620064049810901b100c600c833b012604ac0228124804f02fc02d8116803317ec0258019004e01d400c402789960cca00cc019005a000c0184019803200c407a800c8033132c00c81e7044204a200cc019004e0162015c2b90e6a1a12013c0270bf6012c04c86610c8e088445e84cb003a042c309853d0cfe1ffc7cb817300290066265804b0bf6006408980af02fe07540ed81a50231009e2ce85a500590096187800c80371c7483b4001800205e2009c001031d)) (q (ReplayFast.packedGroup 3 0x401486a30215000600c800303d6043c05d800d0002008c00b80fb0012033c0a2806b00da4a0c3e08fa90026002c08f801d011e02140f7818d1e31004e03592830f7a3dac011801300190026011800d00d64a0c3de8f6b0012004e1d4800b268e0012004c589018e00040068023002e03ec03592830f7e1e540a48e9b0f823ea4084800b001200c401a800f031a0e4478c846124790026000800d023e00740d580130012039c07080a902ea3ebc0c0827d04e205b400f4023804603ec00bc01700d5008e23c8589001a000403592830f7a1efc7b58795004a3a6c249841d00460424016802b034a4c2401a402d8002) (q (ReplayFast.packedGroup 2 0xf3c1ea83db006600dc01d8027000a09f41b0800b03620cb40bd819c800f001c3ff8f9721dd001e0038009804247b43e487830fd6003a003c00100424b748f687bf0f921e547aa87830012004c0088007003e0884626801c8023191c96e8007009a007a003c647297e194c00380110215004e29c86828013) (ReplayFast.packedGroup 1 0x1a00540018009000e0e9400e839d003e0e9c00080051efa042c0148221012604ac05c8d2f00824d7400d804a800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30833 : (runProg 6 (evenMask 217) (s30833,get4 s30833 0) p30833).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3942 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6285 := (m.poolC false [15, 57] [40] 0 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [40] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6573 := (m.poolC false [29, 33] [40] 0 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  intro h16 h23 h30 h60 h63 h64 h78 h87 h88 h92 h94 h104 h120 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u119 := (R u128 (R u120 (R u104 Z2874 104) 120) 128)
  have u118 := (R u128 (R u120 (R u104 Z2880 104) 120) 128)
  have u116 := (R u128 (R u120 (R u104 Z2883 104) 120) 128)
  have u59 := (R u63 (R u60 (R u43 Z3005 43) 60) 63)
  have good : Claims4 f s30833 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3864,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z695 u16 16) u30 30),(R Z4911 u78 78),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z5537 u23 23) u87 87),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2578 49),(R (R Z7435 u30 30) u94 94),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z167,(R Z4166 u78 78),Z167,Z167⟩,⟨Z972,(R Z5063 u78 78),Z972,Z972⟩,⟨(R u109 Z1925 109),Z5762,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R (R u60 (R Z3074 u59 59) 60) u64 64)⟩,⟨⟨Z309,(R (R Z4415 u23 23) u87 87),Z309,Z309⟩,⟨(R (R Z1144 u88 88) u118 118),(R (R Z5194 u23 23) u87 87),(R (R Z1144 u88 88) u118 118),(R (R Z1144 u88 88) u118 118)⟩,⟨Z2206,(R (R Z6474 u88 88) u116 116),Z2206,Z2206⟩,Z3433⟩,⟨⟨Z505,(R Z4751 u78 78),Z505,Z505⟩,⟨(R Z1408 u92 92),Z5340,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2327 109),(R Z6961 u92 92),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3942,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z773,Z4944,Z773,Z773⟩,⟨Z1744,(R (R Z5570 u23 23) u87 87),Z1744,Z1744⟩,⟨(R u49 Z2700 49),(R (R (R Z7535 u30 30) u94 94) u118 118),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z190,Z4262,Z190,Z190⟩,⟨Z998,(R (R (R Z5102 u23 23) u78 78) u87 87),Z998,Z998⟩,⟨(R u104 Z1984 104),Z5997,(R u104 Z1984 104),(R u104 Z1984 104)⟩,(R Z3179 u64 64)⟩,⟨⟨Z354,Z4480,Z354,Z354⟩,⟨Z1267,(R (R Z5223 u23 23) u87 87),Z1267,Z1267⟩,⟨(R u107 Z2236 107),(R (R (R Z6584 u30 30) u94 94) u116 116),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3488⟩,⟨⟨Z533,(R (R Z4785 u23 23) u87 87),Z533,Z533⟩,⟨(R u60 Z1428 60),Z5367,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2360 109),(R Z7066 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4030,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z827 u78 78),(R (R Z4973 u23 23) u87 87),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1782,Z5611,Z1782,Z1782⟩,⟨(R u113 Z2928 113),(R (R (R Z7653 u30 30) u88 88) u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4324,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1038 u88 88) u116 116),(R Z5121 u78 78),(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R u120 (R u104 Z2083 104) 120),Z6174,(R u120 (R u104 Z2083 104) 120),(R u120 (R u104 Z2083 104) 120)⟩,Z3317⟩,⟨⟨(R u104 Z394 104),Z4556,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1307,Z5248,Z1307,Z1307⟩,⟨(R u60 (R u43 Z2252 43) 60),(R (R Z6769 u16 16) u92 92),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3533⟩,⟨⟨(R Z588 u16 16),Z4826,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1510,(R (R Z5421 u23 23) u87 87),Z1510,Z1510⟩,⟨(R u49 Z2499 49),(R (R Z7295 u16 16) u88 88),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4092,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z921,Z5003,Z921,Z921⟩,⟨Z1853,Z5667,Z1853,Z1853⟩,⟨Z2982,(R (R (R (R Z7787 u30 30) u94 94) u116 116) u118 118),Z2982,Z2982⟩⟩,⟨⟨Z276,(R (R Z4381 u23 23) u87 87),Z276,Z276⟩,⟨(R Z1094 u87 87),(R Z5148 u78 78),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6285 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3359⟩,⟨⟨Z470,Z4675,Z470,Z470⟩,⟨(R (R Z1354 u92 92) u94 94),Z5283,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u45 Z2310 45),(R Z6840 u92 92),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3579⟩,⟨⟨Z618,Z4860,Z618,Z618⟩,⟨(R u63 Z1588 63),(R (R Z5515 u23 23) u87 87),(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R u113 Z2521 113),(R (R (R (R Z7353 u16 16) u30 30) u92 92) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3874,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z746 u16 16) u47 47),(R Z4916 u78 78),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u128 Z1661 128),(R (R Z5544 u23 23) u87 87),(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u113 Z2617 113),(R (R Z7453 u30 30) u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z175,(R Z4184 u78 78),Z175,Z175⟩,⟨(R Z985 u87 87),(R Z5071 u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1950,Z5774,Z1950,Z1950⟩,(R u63 (R u45 Z3108 45) 63)⟩,⟨⟨Z328,Z4430,Z328,Z328⟩,⟨Z1212,Z5198,Z1212,Z1212⟩,⟨(R u43 Z2218 43),(R (R (R Z6533 u30 30) u92 92) u94 94),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3451⟩,⟨⟨(R Z510 u78 78),(R Z4757 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1412,Z5346,Z1412,Z1412⟩,⟨(R u45 Z2331 45),(R (R (R Z6973 u30 30) u88 88) u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3984,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z808,Z4953,Z808,Z808⟩,⟨Z1754,Z5587,Z1754,Z1754⟩,⟨Z2743,(R (R Z7593 u92 92) u118 118),Z2743,Z2743⟩⟩,⟨⟨Z194,Z4281,Z194,Z194⟩,⟨Z1002,(R (R (R Z5106 u23 23) u78 78) u87 87),Z1002,Z1002⟩,⟨Z2008,(R Z6062 u92 92),Z2008,Z2008⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R Z374 u16 16),Z4494,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1280,(R (R Z5227 u23 23) u87 87),Z1280,Z1280⟩,⟨(R u107 Z2240 107),(R (R (R Z6590 u30 30) u94 94) u119 119),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3496⟩,⟨⟨(R u107 Z548 107),(R (R Z4799 u23 23) u87 87),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u60 Z1433 60),Z5374,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7143 u30 30) u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4065 u23 23) u87 87),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4981,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u43 Z1801 43),Z5627,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u60 Z2947 60),(R (R (R Z7688 u30 30) u92 92) u94 94),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z249,(R (R Z4369 u23 23) u87 87),Z249,Z249⟩,⟨(R Z1063 u23 23),(R Z5128 u78 78),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u120 (R u104 Z2087 104) 120),(R Z6236 u16 16),(R u120 (R u104 Z2087 104) 120),(R u120 (R u104 Z2087 104) 120)⟩,Z3322⟩,⟨⟨(R u1 Z408 1),Z4568,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1315,Z5258,Z1315,Z1315⟩,⟨(R u107 Z2273 107),(R (R Z6784 u30 30) u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3550⟩,⟨⟨Z593,Z4830,Z593,Z593⟩,⟨(R Z1516 u94 94),(R (R Z5425 u23 23) u87 87),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u113 Z2508 113),(R (R Z7303 u16 16) u118 118),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4124 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z926,Z5015,Z926,Z926⟩,⟨(R Z1863 u40 40),Z5688,(R Z1863 u40 40),(R Z1863 u40 40)⟩,Z2992⟩,⟨⟨Z286,(R (R Z4388 u23 23) u87 87),Z286,Z286⟩,⟨Z1099,(R Z5152 u78 78),Z1099,Z1099⟩,⟨Z2155,(R (R Z6316 u30 30) u94 94),Z2155,Z2155⟩,Z3378⟩,⟨⟨Z476,Z4688,Z476,Z476⟩,⟨(R (R Z1359 u92 92) u94 94),Z5305,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u109 Z2314 109),(R (R (R Z6852 u30 30) u94 94) u118 118),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3591⟩,⟨⟨(R u45 Z628 45),Z4874,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1601,(R (R Z5522 u23 23) u87 87),Z1601,Z1601⟩,⟨(R u49 Z2525 49),(R (R (R Z7363 u16 16) u30 30) u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3879,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z750 u47 47),Z4924,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5553 u23 23) u87 87),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u60 Z2642 60),(R (R Z7459 u30 30) u94 94),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨Z181,Z4224,Z181,Z181⟩,⟨Z990,(R Z5077 u78 78),Z990,Z990⟩,⟨(R Z1965 u40 40),Z5830,(R Z1965 u40 40),(R Z1965 u40 40)⟩,(R u63 (R u45 Z3121 45) 63)⟩,⟨⟨Z344,Z4445,Z344,Z344⟩,⟨(R Z1222 u23 23),Z5206,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u107 Z2227 107),(R Z6540 u92 92),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3456⟩,⟨⟨(R u43 Z519 43),Z4768,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1419,Z5353,Z1419,Z1419⟩,⟨(R u45 Z2335 45),(R (R Z7001 u30 30) u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3997,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z812,Z4964,Z812,Z812⟩,⟨Z1771,Z5592,Z1771,Z1771⟩,⟨(R Z2757 u56 56),(R (R (R Z7601 u30 30) u94 94) u118 118),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u1 Z207 1),Z4291,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1006,(R (R (R Z5110 u23 23) u78 78) u87 87),Z1006,Z1006⟩,⟨(R (R Z2018 u40 40) u47 47),Z6094,(R (R Z2018 u40 40) u47 47),(R (R Z2018 u40 40) u47 47)⟩,(R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64)⟩,⟨⟨Z380,Z4516,Z380,Z380⟩,⟨Z1286,Z5235,Z1286,Z1286⟩,⟨(R u43 Z2244 43),(R (R Z6692 u118 118) u119 119),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3503⟩,⟨⟨(R u107 Z557 107),(R (R Z4813 u23 23) u87 87),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1489 u30 30),Z5380,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R (R (R Z2456 u40 40) u47 47) u64 64),(R (R Z7193 u30 30) u94 94),(R (R (R Z2456 u40 40) u47 47) u64 64),(R (R (R Z2456 u40 40) u47 47) u64 64)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4076,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4986,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1827 107),Z5641,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u60 Z2958 60),(R (R (R Z7734 u30 30) u92 92) u94 94),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z258,(R (R Z4373 u23 23) u87 87),Z258,Z258⟩,⟨Z1076,(R Z5133 u78 78),Z1076,Z1076⟩,⟨(R u120 (R u104 Z2092 104) 120),(R Z6252 u16 16),(R u120 (R u104 Z2092 104) 120),(R u120 (R u104 Z2092 104) 120)⟩,Z3326⟩,⟨⟨(R u65 Z437 65),Z4600,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1322,Z5263,Z1322,Z1322⟩,⟨(R u45 Z2298 45),(R (R Z6797 u30 30) u94 94),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3559⟩,⟨⟨Z606,Z4839,Z606,Z606⟩,⟨Z1573,Z5449,Z1573,Z1573⟩,⟨(R u113 Z2512 113),(R (R (R Z7323 u16 16) u30 30) u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3771⟩⟩,⟨⟨⟨Z152,(R Z4142 u78 78),Z152,Z152⟩,⟨Z932,Z5042,Z932,Z932⟩,⟨(R u104 Z1876 104),Z5712,(R u104 Z1876 104),(R u104 Z1876 104)⟩,(R Z2996 u124 124)⟩,⟨⟨(R Z295 u78 78),(R (R Z4399 u23 23) u87 87),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1107,(R Z5163 u78 78),Z1107,Z1107⟩,⟨Z2177,(R (R Z6368 u30 30) u94 94),Z2177,Z2177⟩,Z3397⟩,⟨⟨Z483,Z4704,Z483,Z483⟩,⟨Z1365,(R (R Z5329 u23 23) u87 87),Z1365,Z1365⟩,⟨(R u109 Z2319 109),(R (R Z6908 u30 30) u94 94),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3609⟩,⟨⟨(R u109 Z657 109),Z4892,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1621 u127 127),(R (R Z5526 u23 23) u87 87),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u49 Z2529 49),(R (R (R Z7368 u16 16) u30 30) u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3883,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z756,Z4935,Z756,Z756⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5561 u23 23) u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2682 49),(R (R (R Z7522 u30 30) u92 92) u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z186,Z4248,Z186,Z186⟩,⟨Z994,(R Z5086 u78 78),Z994,Z994⟩,⟨(R u104 Z1973 104),Z5972,(R u104 Z1973 104),(R u104 Z1973 104)⟩,(R u109 Z3150 109)⟩,⟨⟨(R Z350 u87 87),Z4452,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R Z1227 u56 56),Z5211,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u107 Z2232 107),(R (R Z6572 u30 30) u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3463⟩,⟨⟨(R u43 Z528 43),Z4772,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R u60 Z1423 60),Z5361,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2339 45),(R (R Z7007 u30 30) u94 94),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4008,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z822,(R (R Z4969 u23 23) u87 87),Z822,Z822⟩,⟨Z1778,Z5603,Z1778,Z1778⟩,⟨(R u49 Z2902 49),(R (R (R (R Z7643 u30 30) u88 88) u92 92) u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4296,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1015,(R Z5117 u78 78),Z1015,Z1015⟩,⟨(R u104 Z2077 104),(R Z6132 u92 92),(R u104 Z2077 104),(R u104 Z2077 104)⟩,(R u128 (R u120 Z3305 120) 128)⟩,⟨⟨(R u104 Z386 104),Z4532,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1302,Z5241,Z1302,Z1302⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z6732 u16 16),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,Z3519⟩,⟨⟨Z573,(R (R Z4817 u23 23) u87 87),Z573,Z573⟩,⟨Z1504,Z5410,Z1504,Z1504⟩,⟨(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64),(R (R Z7239 u30 30) u94 94),(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64),(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64)⟩,Z3735⟩⟩,⟨⟨⟨Z113,Z4084,Z113,Z113⟩,⟨Z904,Z4996,Z904,Z904⟩,⟨Z1840,Z5663,Z1840,Z1840⟩,⟨(R u60 Z2962 60),(R (R (R Z7739 u30 30) u92 92) u94 94),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z267,(R (R Z4377 u23 23) u87 87),Z267,Z267⟩,⟨(R Z1089 u87 87),(R Z5140 u78 78),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u104 Z2097 104),(R (R (R Z6258 u16 16) u30 30) u94 94),(R u104 Z2097 104),(R u104 Z2097 104)⟩,Z3340⟩,⟨⟨Z455,Z4628,Z455,Z455⟩,⟨Z1341,Z5272,Z1341,Z1341⟩,⟨(R u45 Z2306 45),(R (R (R Z6820 u30 30) u88 88) u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3572⟩,⟨⟨(R Z614 u92 92),Z4851,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u63 Z1579 63),(R (R Z5511 u23 23) u87 87),(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u113 Z2516 113),(R (R (R Z7338 u16 16) u88 88) u116 116),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3794⟩⟩,⟨⟨⟨Z161,(R Z4151 u78 78),Z161,Z161⟩,⟨(R Z958 u23 23),(R (R (R Z5059 u23 23) u78 78) u87 87),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u45 Z1892 45),Z5745,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R Z299 u78 78),(R (R Z4403 u23 23) u87 87),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R Z1120 u30 30),(R Z5173 u78 78),(R Z1120 u30 30),(R Z1120 u30 30)⟩,⟨Z2202,(R (R Z6454 u88 88) u92 92),Z2202,Z2202⟩,Z3417⟩,⟨⟨Z495,Z4739,Z495,Z495⟩,⟨(R Z1384 u59 59),(R (R Z5333 u23 23) u87 87),(R Z1384 u59 59),(R Z1384 u59 59)⟩,⟨(R u109 Z2323 109),(R (R (R Z6923 u16 16) u30 30) u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3614⟩,⟨⟨(R u109 Z664 109),(R Z4906 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1625,(R (R Z5533 u23 23) u87 87),Z1625,Z1625⟩,⟨(R u113 Z2557 113),(R (R Z7414 u30 30) u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3866,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z696 u30 30),(R Z4912 u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5540 u23 23) u87 87),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2579 49),(R (R (R Z7444 u30 30) u92 92) u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z172,(R Z4168 u78 78),Z172,Z172⟩,⟨Z982,(R Z5065 u78 78),Z982,Z982⟩,⟨(R u109 Z1930 109),Z5766,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R (R u60 (R Z3075 u59 59) 60) u64 64)⟩,⟨⟨Z315,(R (R Z4416 u23 23) u87 87),Z315,Z315⟩,⟨(R (R (R Z1145 u88 88) u94 94) u118 118),Z5195,(R (R (R Z1145 u88 88) u94 94) u118 118),(R (R (R Z1145 u88 88) u94 94) u118 118)⟩,⟨(R u43 Z2212 43),(R (R Z6476 u88 88) u116 116),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3434⟩,⟨⟨(R Z506 u78 78),(R (R (R Z4754 u23 23) u78 78) u87 87),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1409 u92 92),Z5341,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2328 109),(R (R Z6962 u30 30) u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3976,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z774,Z4947,Z774,Z774⟩,⟨Z1745,(R (R Z5572 u23 23) u87 87),Z1745,Z1745⟩,⟨(R u113 Z2725 113),(R (R Z7568 u88 88) u92 92),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z191,Z4263,Z191,Z191⟩,⟨Z999,(R (R (R Z5103 u23 23) u78 78) u87 87),Z999,Z999⟩,⟨Z1987,(R Z6012 u116 116),Z1987,Z1987⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z356,Z4484,Z356,Z356⟩,⟨Z1275,(R (R Z5224 u23 23) u87 87),Z1275,Z1275⟩,⟨(R u107 Z2237 107),(R (R (R Z6585 u30 30) u94 94) u118 118),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3489⟩,⟨⟨(R u107 Z542 107),Z4787,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u60 Z1429 60),Z5368,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2361 109),(R (R Z7098 u30 30) u94 94),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4032,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z829 u78 78),(R (R Z4974 u23 23) u87 87),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1784,Z5615,Z1784,Z1784⟩,⟨(R u113 Z2937 113),(R (R (R (R Z7655 u30 30) u88 88) u94 94) u116 116),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4336,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R (R Z1040 u88 88) u92 92) u116 116),(R Z5122 u78 78),(R (R (R Z1040 u88 88) u92 92) u116 116),(R (R (R Z1040 u88 88) u92 92) u116 116)⟩,⟨(R u104 Z2084 104),(R Z6186 u88 88),(R u104 Z2084 104),(R u104 Z2084 104)⟩,Z3318⟩,⟨⟨(R u104 Z397 104),Z4558,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1309,Z5252,Z1309,Z1309⟩,⟨(R u107 Z2269 107),(R (R (R Z6770 u16 16) u30 30) u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3545⟩,⟨⟨(R Z590 u16 16),Z4827,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1513 u94 94),(R (R Z5422 u23 23) u87 87),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u49 Z2505 49),(R (R Z7297 u16 16) u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4100,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z922,Z5004,Z922,Z922⟩,⟨(R Z1858 u40 40),Z5670,(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨Z2989,(R (R (R (R Z7791 u30 30) u94 94) u118 118) u119 119),Z2989,Z2989⟩⟩,⟨⟨Z277,(R (R Z4382 u23 23) u87 87),Z277,Z277⟩,⟨Z1095,(R Z5149 u78 78),Z1095,Z1095⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6304 u88 88),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3361⟩,⟨⟨Z471,Z4676,Z471,Z471⟩,⟨(R (R Z1355 u92 92) u94 94),Z5290,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u45 Z2311 45),(R (R Z6843 u92 92) u116 116),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3581⟩,⟨⟨(R u45 Z622 45),Z4863,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u63 Z1591 63),(R (R Z5516 u23 23) u87 87),(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨Z2522,(R (R Z7354 u16 16) u92 92),Z2522,Z2522⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z747 u16 16) u47 47),(R Z4919 u78 78),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R (R (R Z1672 u88 88) u92 92) u94 94),(R (R Z5545 u23 23) u87 87),(R (R (R Z1672 u88 88) u92 92) u94 94),(R (R (R Z1672 u88 88) u92 92) u94 94)⟩,⟨(R (R Z2626 u116 116) u119 119),(R (R Z7454 u30 30) u94 94),(R (R Z2626 u116 116) u119 119),(R (R Z2626 u116 116) u119 119)⟩⟩,⟨⟨Z176,Z4193,Z176,Z176⟩,⟨Z986,(R (R (R Z5074 u23 23) u78 78) u87 87),Z986,Z986⟩,⟨Z1953,Z5777,Z1953,Z1953⟩,(R u45 Z3115 45)⟩,⟨⟨Z331,Z4432,Z331,Z331⟩,⟨Z1213,Z5199,Z1213,Z1213⟩,⟨(R u43 Z2223 43),(R (R (R Z6534 u30 30) u92 92) u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3452⟩,⟨⟨(R Z511 u78 78),(R Z4762 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1414,Z5347,Z1414,Z1414⟩,⟨(R u45 Z2332 45),(R (R Z6983 u30 30) u94 94),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3988,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z809,Z4954,Z809,Z809⟩,⟨Z1755,Z5588,Z1755,Z1755⟩,⟨Z2754,(R (R Z7597 u30 30) u94 94),Z2754,Z2754⟩⟩,⟨⟨(R u1 Z195 1),Z4283,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1003,(R (R (R Z5107 u23 23) u78 78) u87 87),Z1003,Z1003⟩,⟨Z2012,(R (R Z6066 u30 30) u94 94),Z2012,Z2012⟩,(R u128 Z3185 128)⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z4495,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1281,(R (R Z5229 u23 23) u87 87),Z1281,Z1281⟩,⟨(R u107 Z2241 107),(R (R Z6594 u30 30) u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3498⟩,⟨⟨(R u107 Z551 107),Z4800,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1434,Z5375,Z1434,Z1434⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7178 u16 16) u92 92),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4067 u23 23) u87 87),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4982,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u43 Z1802 43),Z5630,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u60 Z2949 60),(R (R (R Z7701 u30 30) u94 94) u118 118),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z251,(R (R Z4370 u23 23) u87 87),Z251,Z251⟩,⟨(R Z1064 u23 23),(R Z5129 u78 78),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R u120 (R u104 Z2089 104) 120),(R Z6240 u16 16),(R u120 (R u104 Z2089 104) 120),(R u120 (R u104 Z2089 104) 120)⟩,Z3323⟩,⟨⟨(R u1 Z414 1),Z4572,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1316,Z5259,Z1316,Z1316⟩,⟨(R u107 Z2275 107),(R Z6788 u116 116),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3551⟩,⟨⟨Z596,Z4831,Z596,Z596⟩,⟨(R Z1517 u94 94),(R (R Z5426 u23 23) u87 87),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u113 Z2509 113),(R (R Z7308 u16 16) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3765⟩⟩,⟨⟨⟨Z139,(R (R (R Z4134 u23 23) u78 78) u87 87),Z139,Z139⟩,⟨Z927,Z5024,Z927,Z927⟩,⟨(R u104 Z1864 104),Z5693,(R u104 Z1864 104),(R u104 Z1864 104)⟩,(R Z2993 u124 124)⟩,⟨⟨Z289,(R (R Z4392 u23 23) u87 87),Z289,Z289⟩,⟨Z1101,(R Z5157 u78 78),Z1101,Z1101⟩,⟨Z2173,(R Z6332 u116 116),Z2173,Z2173⟩,Z3384⟩,⟨⟨Z477,Z4701,Z477,Z477⟩,⟨Z1360,(R (R Z5313 u23 23) u87 87),Z1360,Z1360⟩,⟨(R u109 Z2315 109),(R Z6885 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3596⟩,⟨⟨(R u45 Z631 45),Z4878,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1604,(R (R Z5523 u23 23) u87 87),Z1604,Z1604⟩,⟨(R u49 Z2526 49),(R (R (R (R Z7365 u16 16) u30 30) u94 94) u116 116),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3880,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z751,Z4925,Z751,Z751⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5554 u23 23) u87 87),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u60 Z2648 60),(R (R Z7502 u88 88) u92 92),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z182,Z4230,Z182,Z182⟩,⟨Z991,(R Z5078 u78 78),Z991,Z991⟩,⟨(R Z1967 u40 40),Z5841,(R Z1967 u40 40),(R Z1967 u40 40)⟩,(R u109 Z3137 109)⟩,⟨⟨(R Z347 u87 87),Z4448,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R (R Z1223 u23 23) u56 56),(R (R Z5208 u23 23) u87 87),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨(R u107 Z2228 107),(R (R Z6552 u92 92) u116 116),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3458⟩,⟨⟨(R u43 Z521 43),Z4769,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u60 Z1420 60),Z5355,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2336 45),(R (R Z7002 u30 30) u94 94),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3999,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z813,(R (R Z4966 u23 23) u87 87),Z813,Z813⟩,⟨Z1772,Z5593,Z1772,Z1772⟩,⟨(R u63 Z2801 63),(R (R Z7603 u30 30) u94 94),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z218,Z4292,Z218,Z218⟩,⟨Z1007,(R (R (R Z5113 u23 23) u78 78) u87 87),Z1007,Z1007⟩,⟨(R u104 Z2026 104),(R Z6108 u16 16),(R u104 Z2026 104),(R u104 Z2026 104)⟩,(R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64)⟩,⟨⟨Z381,Z4517,Z381,Z381⟩,⟨Z1287,Z5236,Z1287,Z1287⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z6694 u118 118),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3506⟩,⟨⟨(R u107 Z558 107),(R (R Z4814 u23 23) u87 87),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1490 u30 30),Z5392,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u47 47),(R (R Z7218 u30 30) u94 94),(R (R (R Z2457 u16 16) u40 40) u47 47),(R (R (R Z2457 u16 16) u40 40) u47 47)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4077,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4989,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1830 107),Z5645,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u60 Z2959 60),(R (R (R (R Z7736 u30 30) u92 92) u94 94) u116 116),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z261,(R (R Z4374 u23 23) u87 87),Z261,Z261⟩,⟨Z1077,(R Z5136 u78 78),Z1077,Z1077⟩,⟨(R u104 Z2093 104),(R (R Z6253 u16 16) u92 92),(R u104 Z2093 104),(R u104 Z2093 104)⟩,Z3327⟩,⟨⟨(R u65 Z440 65),Z4613,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1323,Z5266,Z1323,Z1323⟩,⟨(R u45 Z2299 45),(R Z6801 u116 116),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3560⟩,⟨⟨Z609,Z4840,Z609,Z609⟩,⟨Z1575,Z5494,Z1575,Z1575⟩,⟨(R u113 Z2513 113),(R (R Z7328 u16 16) u118 118),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3773⟩⟩,⟨⟨⟨Z158,(R Z4144 u78 78),Z158,Z158⟩,⟨Z933,Z5049,Z933,Z933⟩,⟨Z1878,Z5720,Z1878,Z1878⟩,(R Z2998 u124 124)⟩,⟨⟨Z296,(R (R Z4400 u23 23) u87 87),Z296,Z296⟩,⟨Z1108,(R Z5166 u78 78),Z1108,Z1108⟩,⟨Z2178,(R Z6401 u88 88),Z2178,Z2178⟩,Z3399⟩,⟨⟨Z484,(R Z4733 u78 78),Z484,Z484⟩,⟨Z1366,(R (R Z5330 u23 23) u87 87),Z1366,Z1366⟩,⟨(R u109 Z2320 109),(R Z6917 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3610⟩,⟨⟨(R u109 Z659 109),Z4896,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R Z1622 u87 87) u127 127),(R (R Z5527 u23 23) u87 87),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u49 Z2530 49),(R Z7399 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3884,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z758,(R (R Z4938 u23 23) u87 87),Z758,Z758⟩,⟨Z1731,(R (R Z5564 u23 23) u87 87),Z1731,Z1731⟩,⟨(R u49 Z2688 49),(R Z7523 u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z187,(R (R Z4258 u23 23) u87 87),Z187,Z187⟩,⟨Z995,(R (R (R Z5088 u23 23) u78 78) u87 87),Z995,Z995⟩,⟨Z1976,(R Z5984 u88 88),Z1976,Z1976⟩,(R u109 Z3151 109)⟩,⟨⟨(R Z351 u87 87),Z4464,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1254,Z5214,Z1254,Z1254⟩,⟨(R u107 Z2233 107),(R (R Z6573 u30 30) u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3464⟩,⟨⟨(R u43 Z530 43),Z4773,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1425,Z5363,Z1425,Z1425⟩,⟨(R u109 Z2356 109),(R (R Z7056 u16 16) u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4010,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z824 u78 78),(R (R Z4970 u23 23) u87 87),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1779,Z5608,Z1779,Z1779⟩,⟨(R u49 Z2911 49),(R (R (R Z7647 u88 88) u92 92) u116 116),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4313 u23 23) u87 87),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1018,(R Z5118 u78 78),Z1018,Z1018⟩,⟨(R u120 (R u104 Z2078 104) 120),(R (R Z6134 u30 30) u94 94),(R u120 (R u104 Z2078 104) 120),(R u120 (R u104 Z2078 104) 120)⟩,(R u128 Z3306 128)⟩,⟨⟨(R u104 Z388 104),Z4536,(R u104 Z388 104),(R u104 Z388 104)⟩,⟨Z1304,Z5242,Z1304,Z1304⟩,⟨(R u43 Z2249 43),(R (R Z6739 u30 30) u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3521⟩,⟨⟨Z579,(R (R Z4820 u23 23) u87 87),Z579,Z579⟩,⟨Z1506,(R (R Z5418 u23 23) u87 87),Z1506,Z1506⟩,⟨(R u128 (R u104 Z2478 104) 128),(R (R (R Z7248 u30 30) u92 92) u94 94),(R u128 (R u104 Z2478 104) 128),(R u128 (R u104 Z2478 104) 128)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4088,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z905,Z4997,Z905,Z905⟩,⟨Z1841,Z5664,Z1841,Z1841⟩,⟨Z2965,(R (R Z7744 u92 92) u118 118),Z2965,Z2965⟩⟩,⟨⟨Z270,(R (R Z4378 u23 23) u87 87),Z270,Z270⟩,⟨(R Z1090 u87 87),(R Z5142 u78 78),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z6260 u16 16) u30 30) u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3352⟩,⟨⟨Z459,Z4632,Z459,Z459⟩,⟨Z1342,Z5275,Z1342,Z1342⟩,⟨(R u45 Z2307 45),(R (R Z6824 u88 88) u116 116),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3574⟩,⟨⟨(R Z615 u92 92),Z4854,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u63 Z1582 63),(R (R Z5512 u23 23) u87 87),(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R u113 Z2517 113),(R (R (R Z7339 u16 16) u88 88) u118 118),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3795⟩⟩,⟨⟨⟨Z162,(R Z4152 u78 78),Z162,Z162⟩,⟨(R Z959 u23 23),(R Z5060 u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u45 Z1899 45),Z5753,(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R u60 Z3067 60)⟩,⟨⟨Z300,(R (R Z4404 u23 23) u87 87),Z300,Z300⟩,⟨Z1127,(R Z5178 u78 78),Z1127,Z1127⟩,⟨Z2203,(R (R Z6456 u88 88) u92 92),Z2203,Z2203⟩,Z3418⟩,⟨⟨Z499,Z4740,Z499,Z499⟩,⟨(R Z1385 u59 59),(R (R Z5334 u23 23) u87 87),(R Z1385 u59 59),(R Z1385 u59 59)⟩,⟨(R u109 Z2324 109),(R (R Z6928 u16 16) u118 118),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3615⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R (R Z4907 u23 23) u78 78) u87 87),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1630,(R (R Z5534 u23 23) u87 87),Z1630,Z1630⟩,⟨(R u113 Z2558 113),(R (R Z7424 u88 88) u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3868,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z697 u16 16) u30 30),(R Z4913 u78 78),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5542 u23 23) u87 87),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2588 49),(R Z7445 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z173,(R Z4172 u78 78),Z173,Z173⟩,⟨(R Z983 u87 87),(R Z5067 u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u109 Z1931 109),Z5768,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R (R u60 (R Z3077 u59 59) 60) u64 64)⟩,⟨⟨Z318,Z4421,Z318,Z318⟩,⟨(R (R Z1146 u94 94) u118 118),Z5196,(R (R Z1146 u94 94) u118 118),(R (R Z1146 u94 94) u118 118)⟩,⟨(R u43 Z2214 43),(R Z6486 u88 88),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3437⟩,⟨⟨(R Z507 u78 78),(R Z4755 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1410 u92 92),Z5342,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2329,(R Z6971 u88 88),Z2329,Z2329⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3981,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z775,Z4950,Z775,Z775⟩,⟨Z1748,(R (R Z5575 u23 23) u87 87),Z1748,Z1748⟩,⟨(R u113 Z2726 113),(R (R (R Z7569 u30 30) u88 88) u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z192,Z4264,Z192,Z192⟩,⟨Z1000,(R (R (R Z5104 u23 23) u78 78) u87 87),Z1000,Z1000⟩,⟨(R Z1994 u118 118),(R Z6016 u118 118),(R Z1994 u118 118),(R Z1994 u118 118)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z359,Z4492,Z359,Z359⟩,⟨Z1278,(R (R Z5225 u23 23) u87 87),Z1278,Z1278⟩,⟨(R u107 Z2238 107),(R (R (R Z6586 u30 30) u94 94) u118 118),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3491⟩,⟨⟨(R u107 Z545 107),Z4788,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u60 Z1431 60),Z5371,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2363 109),(R (R (R Z7109 u30 30) u88 88) u94 94),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4044,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4977 u23 23) u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u43 Z1789 43),Z5619,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2942,(R (R (R (R Z7656 u30 30) u88 88) u94 94) u118 118),Z2942,Z2942⟩⟩,⟨⟨(R u65 Z239 65),Z4340,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R (R Z1041 u88 88) u92 92) u116 116),(R Z5125 u78 78),(R (R (R Z1041 u88 88) u92 92) u116 116),(R (R (R Z1041 u88 88) u92 92) u116 116)⟩,⟨(R u120 (R u104 Z2085 104) 120),(R (R Z6198 u30 30) u94 94),(R u120 (R u104 Z2085 104) 120),(R u120 (R u104 Z2085 104) 120)⟩,Z3319⟩,⟨⟨(R Z400 u88 88),Z4560,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1310,Z5253,Z1310,Z1310⟩,⟨(R u107 Z2270 107),Z6779,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3546⟩,⟨⟨(R Z591 u16 16),Z4828,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1514 u94 94),(R (R Z5423 u23 23) u87 87),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u113 Z2506 113),(R (R (R Z7298 u16 16) u30 30) u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4104,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z923,Z5006,Z923,Z923⟩,⟨(R Z1859 u40 40),Z5682,(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨Z2990,(R (R (R Z7792 u30 30) u94 94) u118 118),Z2990,Z2990⟩⟩,⟨⟨Z283,(R (R Z4383 u23 23) u87 87),Z283,Z283⟩,⟨Z1096,(R Z5150 u78 78),Z1096,Z1096⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6312 u92 92),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3372⟩,⟨⟨Z472,Z4685,Z472,Z472⟩,⟨(R (R Z1356 u92 92) u94 94),Z5298,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R (R u45 Z2312 45) u47 47),(R (R Z6844 u92 92) u118 118),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,Z3582⟩,⟨⟨(R u45 Z625 45),Z4866,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R Z1593 u23 23),(R (R Z5519 u23 23) u87 87),(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R u49 Z2523 49),(R (R Z7360 u16 16) u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3876,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z748 u16 16) u47 47),Z4921,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1678,(R (R Z5546 u23 23) u87 87),Z1678,Z1678⟩,⟨(R u60 Z2636 60),(R (R (R Z7456 u30 30) u94 94) u116 116),(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨Z178,Z4195,Z178,Z178⟩,⟨(R Z988 u87 87),(R Z5075 u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1962,Z5802,Z1962,Z1962⟩,(R u63 (R u45 Z3117 45) 63)⟩,⟨⟨Z335,Z4437,Z335,Z335⟩,⟨Z1215,Z5202,Z1215,Z1215⟩,⟨(R (R (R u43 Z2225 43) u47 47) u59 59),(R (R (R Z6536 u30 30) u92 92) u94 94),(R (R (R u43 Z2225 43) u47 47) u59 59),(R (R (R u43 Z2225 43) u47 47) u59 59)⟩,Z3454⟩,⟨⟨Z512,(R Z4763 u78 78),Z512,Z512⟩,⟨Z1416,Z5350,Z1416,Z1416⟩,⟨(R u45 Z2333 45),(R (R (R Z6992 u30 30) u92 92) u94 94),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3993 u23 23) u87 87),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z810,Z4955,Z810,Z810⟩,⟨Z1756,Z5589,Z1756,Z1756⟩,⟨(R Z2755 u56 56),(R (R Z7598 u30 30) u94 94),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u1 Z200 1),Z4284,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1004,(R (R (R Z5108 u23 23) u78 78) u87 87),Z1004,Z1004⟩,⟨Z2015,(R (R Z6068 u30 30) u94 94),Z2015,Z2015⟩,(R u128 Z3196 128)⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z4496,(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1283,(R (R Z5230 u23 23) u87 87),Z1283,Z1283⟩,⟨Z2242,Z6646,Z2242,Z2242⟩,Z3500⟩,⟨⟨(R u107 Z554 107),Z4801,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1466,Z5376,Z1466,Z1466⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R Z7179 u16 16) u30 30) u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3713⟩⟩,⟨⟨⟨Z88,(R (R Z4068 u23 23) u87 87),Z88,Z88⟩,⟨(R u113 (R u65 Z866 65) 113),Z4983,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1815 107),Z5636,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u60 Z2950 60),(R (R Z7703 u30 30) u94 94),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z255,(R (R Z4371 u23 23) u87 87),Z255,Z255⟩,⟨(R Z1065 u23 23),(R Z5130 u78 78),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u104 Z2090 104),(R Z6244 u16 16),(R u104 Z2090 104),(R u104 Z2090 104)⟩,Z3324⟩,⟨⟨(R u1 Z420 1),Z4584,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1317,Z5260,Z1317,Z1317⟩,⟨(R u107 Z2277 107),(R Z6794 u88 88),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3553⟩,⟨⟨Z602,Z4833,Z602,Z602⟩,⟨Z1518,(R (R Z5429 u23 23) u87 87),Z1518,Z1518⟩,⟨(R u113 Z2510 113),(R (R Z7310 u16 16) u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3767⟩⟩,⟨⟨⟨Z141,(R (R (R Z4136 u23 23) u78 78) u87 87),Z141,Z141⟩,⟨Z930,Z5031,Z930,Z930⟩,⟨(R u104 Z1870 104),Z5700,(R u104 Z1870 104),(R u104 Z1870 104)⟩,(R Z2994 u124 124)⟩,⟨⟨Z292,(R (R Z4396 u23 23) u87 87),Z292,Z292⟩,⟨Z1102,(R Z5159 u78 78),Z1102,Z1102⟩,⟨Z2175,(R Z6362 u92 92),Z2175,Z2175⟩,Z3392⟩,⟨⟨Z478,Z4702,Z478,Z478⟩,⟨Z1361,(R (R Z5327 u23 23) u87 87),Z1361,Z1361⟩,⟨(R u109 Z2316 109),(R (R Z6892 u30 30) u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3606⟩,⟨⟨(R u45 Z633 45),Z4881,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1610,(R (R Z5524 u23 23) u87 87),Z1610,Z1610⟩,⟨(R u49 Z2527 49),(R (R (R (R Z7366 u16 16) u30 30) u94 94) u118 118),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3881,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z752,Z4929,Z752,Z752⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5557 u23 23) u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2651 u56 56),(R (R (R Z7503 u30 30) u88 88) u94 94),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z184,Z4232,Z184,Z184⟩,⟨Z992,(R Z5082 u78 78),Z992,Z992⟩,⟨Z1968,Z5855,Z1968,Z1968⟩,(R u109 Z3139 109)⟩,⟨⟨Z348,Z4449,Z348,Z348⟩,⟨(R (R Z1224 u23 23) u56 56),Z5209,(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨(R u107 Z2229 107),(R (R Z6554 u92 92) u118 118),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3460⟩,⟨⟨(R u43 Z522 43),(R (R Z4770 u23 23) u87 87),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1421,Z5357,Z1421,Z1421⟩,⟨(R u45 Z2337 45),(R (R (R Z7004 u30 30) u94 94) u116 116),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4000,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z820,(R (R Z4967 u23 23) u87 87),Z820,Z820⟩,⟨Z1774,Z5596,Z1774,Z1774⟩,⟨(R u63 Z2804 63),(R (R (R Z7634 u30 30) u88 88) u94 94),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R u65 Z221 65),Z4293,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1008,(R Z5115 u78 78),Z1008,Z1008⟩,⟨Z2035,(R Z6124 u88 88),Z2035,Z2035⟩,(R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64)⟩,⟨⟨(R u104 Z383 104),Z4520,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1292,Z5237,Z1292,Z1292⟩,⟨(R u43 Z2246 43),(R Z6715 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3515⟩,⟨⟨Z565,(R (R Z4815 u23 23) u87 87),Z565,Z565⟩,⟨(R Z1491 u30 30),Z5403,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z7229 u30 30) u88 88) u94 94),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4079,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z883,Z4992,Z883,Z883⟩,⟨Z1833,Z5653,Z1833,Z1833⟩,⟨(R u60 Z2960 60),(R (R (R (R Z7737 u30 30) u92 92) u94 94) u118 118),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨Z262,(R (R Z4375 u23 23) u87 87),Z262,Z262⟩,⟨Z1078,(R Z5138 u78 78),Z1078,Z1078⟩,⟨(R u120 (R u104 Z2094 104) 120),(R (R Z6256 u16 16) u92 92),(R u120 (R u104 Z2094 104) 120),(R u120 (R u104 Z2094 104) 120)⟩,Z3328⟩,⟨⟨(R u65 Z446 65),Z4615,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1327,Z5269,Z1327,Z1327⟩,⟨(R u45 Z2300 45),(R (R Z6809 u30 30) u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3561⟩,⟨⟨(R Z612 u92 92),Z4844,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u63 Z1576 63),(R (R Z5509 u23 23) u87 87),(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u113 Z2514 113),(R (R (R Z7333 u16 16) u88 88) u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3774⟩⟩,⟨⟨⟨Z159,(R Z4148 u78 78),Z159,Z159⟩,⟨Z934,(R Z5057 u78 78),Z934,Z934⟩,⟨(R Z1887 u116 116),Z5738,(R Z1887 u116 116),(R Z1887 u116 116)⟩,(R u107 Z3041 107)⟩,⟨⟨(R Z297 u78 78),(R (R Z4401 u23 23) u87 87),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1111,(R Z5170 u78 78),Z1111,Z1111⟩,⟨Z2195,(R (R Z6414 u30 30) u94 94),Z2195,Z2195⟩,Z3412⟩,⟨⟨Z488,Z4734,Z488,Z488⟩,⟨(R Z1382 u59 59),(R (R Z5331 u23 23) u87 87),(R Z1382 u59 59),(R Z1382 u59 59)⟩,⟨(R u109 Z2321 109),(R (R Z6920 u16 16) u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3612⟩,⟨⟨(R u109 Z660 109),(R Z4904 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R Z1623 u87 87) u127 127),(R (R Z5530 u23 23) u87 87),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u49 Z2532 49),(R Z7401 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3885,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z764,Z4940,Z764,Z764⟩,⟨Z1742,(R (R Z5566 u23 23) u87 87),Z1742,Z1742⟩,⟨(R u49 Z2692 49),(R (R Z7526 u92 92) u116 116),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z188,(R (R Z4260 u23 23) u87 87),Z188,Z188⟩,⟨Z996,(R Z5089 u78 78),Z996,Z996⟩,⟨(R u104 Z1980 104),(R Z5992 u92 92),(R u104 Z1980 104),(R u104 Z1980 104)⟩,(R Z3153 u127 127)⟩,⟨⟨(R Z352 u87 87),Z4472,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1255,Z5217,Z1255,Z1255⟩,⟨(R u107 Z2234 107),(R (R Z6574 u30 30) u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3465⟩,⟨⟨(R u43 Z531 43),Z4779,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u60 Z1426 60),Z5365,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2357 109),(R (R Z7058 u16 16) u92 92),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4012,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z825 u78 78),(R (R Z4971 u23 23) u87 87),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1780,Z5609,Z1780,Z1780⟩,⟨(R u113 Z2921 113),(R (R (R Z7648 u88 88) u92 92) u118 118),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z4314 u23 23) u87 87),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z5119 u78 78),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u104 Z2080 104),Z6140,(R u104 Z2080 104),(R u104 Z2080 104)⟩,(R u128 (R u120 Z3310 120) 128)⟩,⟨⟨Z390,Z4548,Z390,Z390⟩,⟨Z1305,Z5245,Z1305,Z1305⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z6765 u16 16),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3525⟩,⟨⟨(R Z586 u16 16),(R (R Z4821 u23 23) u87 87),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1507,(R (R Z5419 u23 23) u87 87),Z1507,Z1507⟩,⟨(R u128 (R u104 Z2481 104) 128),(R (R (R Z7261 u30 30) u94 94) u118 118),(R u128 (R u104 Z2481 104) 128),(R u128 (R u104 Z2481 104) 128)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4089,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z906,Z5000,Z906,Z906⟩,⟨Z1847,Z5665,Z1847,Z1847⟩,⟨Z2978,(R (R (R Z7772 u30 30) u94 94) u118 118),Z2978,Z2978⟩⟩,⟨⟨Z272,(R (R Z4379 u23 23) u87 87),Z272,Z272⟩,⟨(R Z1091 u87 87),(R Z5143 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z6262 u16 16),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,Z3353⟩,⟨⟨Z460,Z4644,Z460,Z460⟩,⟨Z1343,Z5279,Z1343,Z1343⟩,⟨(R u45 Z2308 45),(R (R Z6830 u30 30) u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3575⟩,⟨⟨(R Z616 u92 92),Z4857,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1584,(R (R Z5513 u23 23) u87 87),Z1584,Z1584⟩,⟨(R u113 Z2518 113),(R (R (R Z7344 u16 16) u30 30) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3799⟩⟩,⟨⟨⟨Z164,(R Z4156 u78 78),Z164,Z164⟩,⟨Z970,(R Z5061 u78 78),Z970,Z970⟩,⟨(R u109 Z1918 109),Z5755,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u60 Z3072 60)⟩,⟨⟨Z302,(R (R Z4413 u23 23) u87 87),Z302,Z302⟩,⟨(R (R Z1142 u88 88) u94 94),(R Z5181 u78 78),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2204,(R (R (R Z6458 u30 30) u88 88) u94 94),Z2204,Z2204⟩,Z3427⟩,⟨⟨Z500,Z4746,Z500,Z500⟩,⟨Z1397,(R (R Z5335 u23 23) u87 87),Z1397,Z1397⟩,⟨(R u109 Z2325 109),(R (R Z6937 u30 30) u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3616⟩,⟨⟨(R Z693 u16 16),(R Z4908 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R Z1646 u16 16) u30 30),(R (R Z5535 u23 23) u87 87),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨Z2575,(R (R (R Z7425 u30 30) u88 88) u94 94),Z2575,Z2575⟩,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3873,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z724,(R Z4914 u78 78),Z724,Z724⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z5543 u23 23) u87 87),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2616 113),(R (R Z7448 u92 92) u116 116),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z174,(R Z4182 u78 78),Z174,Z174⟩,⟨(R Z984 u87 87),(R Z5068 u78 78),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1943,Z5769,Z1943,Z1943⟩,Z3105⟩,⟨⟨(R Z323 u23 23),Z4423,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R (R (R Z1147 u88 88) u94 94) u118 118),Z5197,(R (R (R Z1147 u88 88) u94 94) u118 118),(R (R (R Z1147 u88 88) u94 94) u118 118)⟩,⟨(R u43 Z2216 43),(R (R Z6498 u30 30) u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3439⟩,⟨⟨(R Z508 u78 78),(R Z4756 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1411 u92 92),Z5344,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2330 45),(R (R Z6972 u88 88) u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3983,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z776,(R (R Z4952 u23 23) u87 87),Z776,Z776⟩,⟨Z1749,(R (R Z5579 u23 23) u87 87),Z1749,Z1749⟩,⟨(R (R Z2731 u118 118) u119 119),(R (R (R Z7588 u30 30) u92 92) u94 94),(R (R Z2731 u118 118) u119 119),(R (R Z2731 u118 118) u119 119)⟩⟩,⟨⟨Z193,Z4268,Z193,Z193⟩,⟨Z1001,(R (R (R Z5105 u23 23) u78 78) u87 87),Z1001,Z1001⟩,⟨Z1996,Z6034,Z1996,Z1996⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z365,Z4493,Z365,Z365⟩,⟨Z1279,(R (R Z5226 u23 23) u87 87),Z1279,Z1279⟩,⟨(R u107 Z2239 107),(R (R (R Z6588 u30 30) u94 94) u118 118),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3493⟩,⟨⟨(R u107 Z547 107),Z4794,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u60 Z1432 60),Z5373,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R Z2381 u78 78),(R (R (R Z7141 u30 30) u94 94) u118 118),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4052 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4979,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u43 Z1793 43),Z5623,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2946,(R (R (R Z7658 u30 30) u88 88) u94 94),Z2946,Z2946⟩⟩,⟨⟨Z247,Z4348,Z247,Z247⟩,⟨Z1042,(R Z5127 u78 78),Z1042,Z1042⟩,⟨(R u104 Z2086 104),(R Z6218 u118 118),(R u104 Z2086 104),(R u104 Z2086 104)⟩,Z3321⟩,⟨⟨Z406,Z4566,Z406,Z406⟩,⟨Z1311,Z5256,Z1311,Z1311⟩,⟨(R u107 Z2272 107),(R Z6781 u88 88),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3547⟩,⟨⟨Z592,Z4829,Z592,Z592⟩,⟨(R Z1515 u94 94),(R (R Z5424 u23 23) u87 87),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u113 Z2507 113),(R (R Z7302 u16 16) u116 116),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4116,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z924,Z5007,Z924,Z924⟩,⟨(R Z1862 u40 40),Z5685,(R Z1862 u40 40),(R Z1862 u40 40)⟩,Z2991⟩,⟨⟨Z285,(R (R Z4384 u23 23) u87 87),Z285,Z285⟩,⟨Z1098,(R Z5151 u78 78),Z1098,Z1098⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6314 u30 30) u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3375⟩,⟨⟨Z475,Z4687,Z475,Z475⟩,⟨(R Z1357 u92 92),Z5301,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2313 109),(R (R (R Z6851 u30 30) u94 94) u116 116),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3589⟩,⟨⟨(R u45 Z627 45),Z4868,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1599,(R (R Z5521 u23 23) u87 87),Z1599,Z1599⟩,⟨(R u49 Z2524 49),(R (R (R Z7362 u16 16) u30 30) u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3878,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z749 u16 16) u47 47),(R (R Z4923 u23 23) u87 87),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5549 u23 23) u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u60 Z2637 60),(R (R (R Z7457 u30 30) u94 94) u118 118),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z179,(R (R Z4200 u23 23) u87 87),Z179,Z179⟩,⟨Z989,(R Z5076 u78 78),Z989,Z989⟩,⟨(R Z1964 u40 40),Z5805,(R Z1964 u40 40),(R Z1964 u40 40)⟩,(R u63 (R u45 Z3119 45) 63)⟩,⟨⟨Z341,Z4440,Z341,Z341⟩,⟨Z1218,Z5203,Z1218,Z1218⟩,⟨(R u107 Z2226 107),(R Z6538 u92 92),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3455⟩,⟨⟨(R u43 Z516 43),(R Z4766 u78 78),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u60 Z1417 60),Z5352,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2334 45),(R (R Z6997 u92 92) u118 118),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3653⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3996 u23 23) u87 87),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z811,Z4961,Z811,Z811⟩,⟨Z1768,Z5590,Z1768,Z1768⟩,⟨(R Z2756 u56 56),(R (R (R Z7600 u30 30) u94 94) u116 116),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u1 Z206 1),Z4289,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1005,(R (R (R Z5109 u23 23) u78 78) u87 87),Z1005,Z1005⟩,⟨(R (R Z2017 u40 40) u47 47),(R Z6082 u116 116),(R (R Z2017 u40 40) u47 47),(R (R Z2017 u40 40) u47 47)⟩,(R (R Z3209 u94 94) u118 118)⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z4508,(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1284,(R (R Z5233 u23 23) u87 87),Z1284,Z1284⟩,⟨(R u43 Z2243 43),(R (R Z6676 u116 116) u118 118),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3501⟩,⟨⟨(R u107 Z556 107),Z4808,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1477,Z5377,Z1477,Z1477⟩,⟨Z2435,(R Z7186 u16 16),Z2435,Z2435⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4072,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4985,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1818 107),Z5638,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u60 Z2957 60),(R (R (R Z7733 u30 30) u92 92) u94 94),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z256,(R (R Z4372 u23 23) u87 87),Z256,Z256⟩,⟨(R Z1068 u23 23),(R Z5132 u78 78),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u120 (R u104 Z2091 104) 120),(R (R Z6248 u16 16) u88 88),(R u120 (R u104 Z2091 104) 120),(R u120 (R u104 Z2091 104) 120)⟩,Z3325⟩,⟨⟨(R u65 Z434 65),Z4592,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1321,Z5262,Z1321,Z1321⟩,⟨(R Z2294 u124 124),(R Z6796 u92 92),(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3555⟩,⟨⟨Z604,Z4836,Z604,Z604⟩,⟨Z1572,Z5435,Z1572,Z1572⟩,⟨(R u113 Z2511 113),(R (R (R Z7311 u16 16) u30 30) u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3769⟩⟩,⟨⟨⟨Z146,(R Z4140 u78 78),Z146,Z146⟩,⟨Z931,Z5034,Z931,Z931⟩,⟨(R u104 Z1874 104),Z5711,(R u104 Z1874 104),(R u104 Z1874 104)⟩,(R Z2995 u124 124)⟩,⟨⟨(R Z294 u78 78),(R (R Z4397 u23 23) u87 87),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1105,(R Z5160 u78 78),Z1105,Z1105⟩,⟨Z2176,(R (R Z6366 u30 30) u94 94),Z2176,Z2176⟩,Z3395⟩,⟨⟨Z480,Z4703,Z480,Z480⟩,⟨Z1362,(R (R Z5328 u23 23) u87 87),Z1362,Z1362⟩,⟨(R u109 Z2317 109),(R Z6905 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3608⟩,⟨⟨(R u45 Z634 45),Z4887,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R Z1620 u87 87) u127 127),(R (R Z5525 u23 23) u87 87),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u49 Z2528 49),(R (R (R (R Z7367 u16 16) u30 30) u94 94) u119 119),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3882,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z753,Z4932,Z753,Z753⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5560 u23 23) u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2681,(R (R Z7507 u88 88) u116 116),Z2681,Z2681⟩⟩,⟨⟨Z185,Z4236,Z185,Z185⟩,⟨Z993,(R Z5083 u78 78),Z993,Z993⟩,⟨(R u104 Z1970 104),(R Z5968 u16 16),(R u104 Z1970 104),(R u104 Z1970 104)⟩,(R u109 Z3141 109)⟩,⟨⟨(R Z349 u87 87),Z4451,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R (R Z1226 u23 23) u56 56),Z5210,(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨(R u107 Z2230 107),(R (R Z6570 u30 30) u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3462⟩,⟨⟨(R u43 Z525 43),Z4771,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u60 Z1422 60),Z5358,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2338 45),(R (R (R Z7005 u30 30) u94 94) u118 118),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3674⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4004,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z821,(R (R Z4968 u23 23) u87 87),Z821,Z821⟩,⟨Z1775,Z5602,Z1775,Z1775⟩,⟨(R (R Z2810 u23 23) u56 56),(R (R Z7639 u88 88) u118 118),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨(R u65 Z225 65),Z4295,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1009,(R Z5116 u78 78),Z1009,Z1009⟩,⟨(R Z2048 u119 119),(R Z6130 u92 92),(R Z2048 u119 119),(R Z2048 u119 119)⟩,(R u128 (R u120 Z3304 120) 128)⟩,⟨⟨Z384,Z4524,Z384,Z384⟩,⟨Z1293,Z5238,Z1293,Z1293⟩,⟨(R u43 Z2247 43),(R (R Z6722 u30 30) u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3517⟩,⟨⟨Z568,(R (R Z4816 u23 23) u87 87),Z568,Z568⟩,⟨Z1503,Z5406,Z1503,Z1503⟩,⟨(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64),(R (R Z7234 u88 88) u118 118),(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4080,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z894,Z4994,Z894,Z894⟩,⟨Z1837,Z5658,Z1837,Z1837⟩,⟨(R u60 Z2961 60),(R (R (R (R Z7738 u30 30) u92 92) u94 94) u119 119),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z263,(R (R Z4376 u23 23) u87 87),Z263,Z263⟩,⟨Z1088,(R Z5139 u78 78),Z1088,Z1088⟩,⟨(R u120 (R u104 Z2095 104) 120),(R (R (R Z6257 u16 16) u30 30) u94 94),(R u120 (R u104 Z2095 104) 120),(R u120 (R u104 Z2095 104) 120)⟩,Z3339⟩,⟨⟨(R u65 Z449 65),Z4616,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1328 u30 30),Z5271,(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u45 Z2301 45),(R (R Z6819 u88 88) u92 92),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3564⟩,⟨⟨Z613,Z4847,Z613,Z613⟩,⟨Z1578,(R (R Z5510 u23 23) u87 87),Z1578,Z1578⟩,⟨(R u113 Z2515 113),(R (R (R (R Z7334 u16 16) u30 30) u88 88) u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3793⟩⟩,⟨⟨⟨Z160,(R Z4149 u78 78),Z160,Z160⟩,⟨Z936,(R Z5058 u78 78),Z936,Z936⟩,⟨Z1890,Z5741,Z1890,Z1890⟩,(R u107 Z3045 107)⟩,⟨⟨(R Z298 u78 78),(R (R Z4402 u23 23) u87 87),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1114,(R Z5172 u78 78),Z1114,Z1114⟩,⟨Z2201,(R (R Z6416 u30 30) u94 94),Z2201,Z2201⟩,Z3415⟩,⟨⟨Z489,(R (R Z4737 u23 23) u87 87),Z489,Z489⟩,⟨(R Z1383 u59 59),(R (R Z5332 u23 23) u87 87),(R Z1383 u59 59),(R Z1383 u59 59)⟩,⟨(R u109 Z2322 109),(R (R Z6922 u16 16) u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3613⟩,⟨⟨(R u109 Z663 109),(R Z4905 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R Z1624 u87 87) u127 127),(R (R Z5532 u23 23) u87 87),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u113 Z2556 113),(R Z7406 u116 116),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3886,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z772,Z4942,Z772,Z772⟩,⟨Z1743,(R (R Z5567 u23 23) u87 87),Z1743,Z1743⟩,⟨(R u49 Z2694 49),(R (R (R Z7534 u30 30) u94 94) u116 116),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z189,Z4261,Z189,Z189⟩,⟨Z997,(R Z5091 u78 78),Z997,Z997⟩,⟨(R u104 Z1982 104),(R (R Z5994 u30 30) u94 94),(R u104 Z1982 104),(R u104 Z1982 104)⟩,Z3158⟩,⟨⟨Z353,Z4476,Z353,Z353⟩,⟨Z1261,(R (R Z5222 u23 23) u87 87),Z1261,Z1261⟩,⟨(R u107 Z2235 107),(R (R (R Z6582 u30 30) u94 94) u116 116),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3467⟩,⟨⟨(R u43 Z532 43),Z4782,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1427,Z5366,Z1427,Z1427⟩,⟨(R u109 Z2358 109),(R (R (R Z7059 u16 16) u30 30) u94 94),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4020,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z826 u78 78),(R (R Z4972 u23 23) u87 87),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1781,Z5610,Z1781,Z1781⟩,⟨(R u113 Z2924 113),(R (R (R Z7652 u30 30) u88 88) u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4315 u23 23) u87 87),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R (R Z1037 u88 88) u92 92) u116 116),(R Z5120 u78 78),(R (R (R Z1037 u88 88) u92 92) u116 116),(R (R (R Z1037 u88 88) u92 92) u116 116)⟩,⟨(R u120 (R u104 Z2081 104) 120),Z6162,(R u120 (R u104 Z2081 104) 120),(R u120 (R u104 Z2081 104) 120)⟩,(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩,⟨⟨(R u104 Z392 104),Z4554,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1306,Z5247,Z1306,Z1306⟩,⟨(R u43 Z2251 43),(R (R Z6767 u16 16) u88 88),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3527⟩,⟨⟨(R Z587 u16 16),(R (R Z4824 u23 23) u87 87),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1509,(R (R Z5420 u23 23) u87 87),Z1509,Z1509⟩,⟨(R u49 Z2492 49),(R (R Z7263 u30 30) u94 94),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4091,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z920,Z5002,Z920,Z920⟩,⟨Z1851,Z5666,Z1851,Z1851⟩,⟨Z2979,(R (R (R Z7778 u30 30) u94 94) u118 118),Z2979,Z2979⟩⟩,⟨⟨Z273,(R (R Z4380 u23 23) u87 87),Z273,Z273⟩,⟨Z1093,(R Z5146 u78 78),Z1093,Z1093⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z6284 u16 16) u119 119),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z3357⟩,⟨⟨Z466,Z4673,Z466,Z466⟩,⟨Z1353,Z5280,Z1353,Z1353⟩,⟨(R u45 Z2309 45),(R (R (R Z6839 u30 30) u92 92) u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3578⟩,⟨⟨(R Z617 u92 92),Z4859,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u63 Z1585 63),(R (R Z5514 u23 23) u87 87),(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R u113 Z2519 113),(R (R Z7349 u16 16) u118 118),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3800⟩⟩,⟨⟨⟨Z166,(R Z4160 u78 78),Z166,Z166⟩,⟨Z971,(R Z5062 u78 78),Z971,Z971⟩,⟨(R u109 Z1924 109),Z5759,(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩,⟨⟨Z304,(R (R Z4414 u23 23) u87 87),Z304,Z304⟩,⟨(R (R (R Z1143 u88 88) u94 94) u118 118),(R Z5185 u78 78),(R (R (R Z1143 u88 88) u94 94) u118 118),(R (R (R Z1143 u88 88) u94 94) u118 118)⟩,⟨Z2205,(R (R (R Z6460 u30 30) u88 88) u94 94),Z2205,Z2205⟩,Z3432⟩,⟨⟨Z501,Z4749,Z501,Z501⟩,⟨(R Z1407 u92 92),(R (R Z5338 u23 23) u87 87),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2326 109),(R (R Z6950 u30 30) u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3617⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z4910 u78 78),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R (R Z1647 u30 30) u64 64),(R (R Z5536 u23 23) u87 87),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u49 Z2576 49),(R (R Z7429 u88 88) u116 116),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3863⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30833 ok30833)
