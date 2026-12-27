import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1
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
private def s35306 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178765) (lf 57349) (lf 57349)) (node (lf 15503532199) (lf 1144021519279570988) (lf 15503532199) (lf 15503532199)) (node (lf 565315) (lf 9371846803936382615596) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 846767998940528654) (lf 1990851) (lf 1990851))) (node (node (lf 4899282953) (lf 3350935) (lf 4899282953) (lf 4899282953)) (node (lf 26941055131685) (lf 1080947480969052184) (lf 26941055131685) (lf 26941055131685)) (node (lf 1663115) (lf 950340894362599432) (lf 1663115) (lf 1663115)) (node (lf 132506789159081) (lf 801737501433020464) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 3422773267) (lf 3244399) (lf 3422773267) (lf 3422773267)) (node (lf 62126769446953) (lf 864783491727163420) (lf 62126769446953) (lf 62126769446953)) (node (lf 1728707) (lf 950367285460631602) (lf 1728707) (lf 1728707)) (node (lf 9372026984762366017742) (lf 846773498109362214) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1946378251) (lf 109964249595932) (lf 1946378251) (lf 1946378251)) (node (lf 1515689) (lf 8855301933377975222302) (lf 1515689) (lf 1515689)) (node (lf 1810643) (lf 846770197561163784) (lf 1810643) (lf 1810643)) (node (lf 16577896681) (lf 1071971073140834384) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 1335435) (lf 3326229) (lf 1335435) (lf 1335435)) (node (lf 57727649128485) (lf 1135014321366990912) (lf 57727649128485) (lf 57727649128485)) (node (lf 8412670170696942895236) (lf 7822320312737077985344) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443580645) (lf 765699907515662356) (lf 16443580645) (lf 16443580645))) (node (node (lf 1138699) (lf 3375433) (lf 1138699) (lf 1138699)) (node (lf 103915460059301) (lf 8264898033328603856920) (lf 103915460059301) (lf 103915460059301)) (node (lf 15906414733) (lf 950360685974847502) (lf 15906414733) (lf 15906414733)) (node (lf 9224444023324234301610) (lf 103366442352696) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10268876933) (lf 3449251) (lf 10268876933) (lf 10268876933)) (node (lf 1466515) (lf 900825483422728220) (lf 1466515) (lf 1466515)) (node (lf 974931) (lf 129756533588076) (lf 974931) (lf 974931)) (node (lf 132507192107217) (lf 846777896424374314) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10551960982613777399822) (lf 774708756708950046) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1126004373065187482) (lf 8855446048566051340318) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 6241820701) (lf 114358336749576) (lf 6241820701) (lf 6241820701)) (node (lf 16980599027) (lf 130855843250256) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 9463472261) (lf 3490079) (lf 9463472261) (lf 9463472261)) (node (lf 101716168335497) (lf 1008922877850550356) (lf 101716168335497) (lf 101716168335497)) (node (lf 40136939708425) (lf 9371954901322555981888) (lf 40136939708425) (lf 40136939708425)) (node (lf 6912794663) (lf 8781532965983954173972) (lf 6912794663) (lf 6912794663))) (node (node (lf 3020136461) (lf 3359063) (lf 3020136461) (lf 3020136461)) (node (lf 12819243179) (lf 8855301930079440338968) (lf 12819243179) (lf 12819243179)) (node (lf 100949364644899552838074382) (lf 122606553661476) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175177957) (lf 1071961175657136190) (lf 16175177957) (lf 16175177957))) (node (node (lf 10671546515) (lf 3539327) (lf 10671546515) (lf 10671546515)) (node (lf 12684927125) (lf 1135020364117164060) (lf 12684927125) (lf 12684927125)) (node (lf 1826967) (lf 15973638254) (lf 1826967) (lf 1826967)) (node (lf 16846332147) (lf 1071960077219250224) (lf 16846332147) (lf 16846332147))) (node (node (lf 123708011454617) (lf 1134993975838007326) (lf 123708011454617) (lf 123708011454617)) (node (lf 8523341855) (lf 7822284270745919422504) (lf 8523341855) (lf 8523341855)) (node (lf 1843297) (lf 103364831576076) (lf 1843297) (lf 1843297)) (lf 139105067245757))) (node (node (node (lf 10134560903) (lf 3260715) (lf 10134560903) (lf 10134560903)) (node (lf 8560118009301034123400) (lf 1135039055815114787) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 119310502109321) (lf 9371900865823608832078) (lf 119310502109321) (lf 119310502109321)) (node (lf 108807456308923179341512744) (lf 828753601639153702) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1006739465) (lf 3162467) (lf 1006739465) (lf 1006739465)) (node (lf 16040583335) (lf 9298167903037351002136) (lf 16040583335) (lf 16040583335)) (node (lf 7583965257) (lf 1098994318561935396) (lf 7583965257) (lf 7583965257)) (node (lf 69826438291535) (lf 96768029491236) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 101715631349909) (lf 1080947480969109528) (lf 101715631349909) (lf 101715631349909)) (node (lf 4228276247) (lf 8264898036627138740254) (lf 4228276247) (lf 4228276247)) (node (lf 15101272265) (lf 738678308946083848) (lf 15101272265) (lf 15101272265)) (node (lf 2072821) (lf 882808893406216248) (lf 2072821) (lf 2072821))) (node (node (lf 10773096719422698307588) (lf 1144021519011135528) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 175926223028272) (lf 9298167911833444024360) (lf 175926223028272) (lf 175926223028272)) (node (lf 876647) (lf 846777894411108364) (lf 876647) (lf 876647)) (lf 1148555360443678942)))) (node (node (node (node (lf 548883) (lf 3375377) (lf 548883) (lf 548883)) (node (lf 26940786663461) (lf 927847087293972544) (lf 26940786663461) (lf 26940786663461)) (node (lf 1663171) (lf 9371873825534146887724) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 96766553096206) (lf 1876069) (lf 1876069))) (node (node (lf 110511187370119) (lf 3473729) (lf 110511187370119) (lf 110511187370119)) (node (lf 59926403964965) (lf 6346391613663047041048) (lf 59926403964965) (lf 59926403964965)) (node (lf 14027415693) (lf 950357387037261832) (lf 14027415693) (lf 14027415693)) (node (lf 7449976939) (lf 936845490254381104) (lf 7449976939) (lf 7449976939))) (node (node (lf 7748434236364146507923) (lf 3408241) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879686313) (lf 1008898681950502940) (lf 11879686313) (lf 11879686313)) (node (lf 64327135043605) (lf 14161428530) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946225) (lf 846777896155938854) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10671579275) (lf 116553870237724) (lf 10671579275) (lf 10671579275)) (node (lf 12953526425) (lf 7822320294045380313118) (lf 12953526425) (lf 12953526425)) (node (lf 1728715) (lf 8560081958509419560968) (lf 1728715) (lf 1728715)) (node (lf 135256306679992) (lf 15570796648) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 7158066364012550996100) (lf 3473689) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31339370061833) (lf 1008916278633300040) (lf 31339370061833) (lf 31339370061833)) (node (lf 5302181895) (lf 9371846814931498893376) (lf 5302181895) (lf 5302181895)) (node (lf 15906676933) (lf 103364831641620) (lf 15906676933) (lf 15906676933))) (node (node (lf 5033287691) (lf 3490121) (lf 5033287691) (lf 5033287691)) (node (lf 130303739125901) (lf 7084324427007554584600) (lf 130303739125901) (lf 130303739125901)) (node (lf 1062963874826322060) (lf 950349691261059092) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 68727060930661) (lf 1071957877122252856) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 954846693886673028) (lf 3391869) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12416606357) (lf 1080969471201902620) (lf 12416606357) (lf 12416606357)) (node (lf 974871) (lf 1540179) (lf 974871) (lf 974871)) (node (lf 132507057856721) (lf 1062952877561839658) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 88521357615247) (lf 900827138461597726) (lf 88521357615247) (lf 88521357615247)) (node (lf 1581245) (lf 9372026940224896368670) (lf 1581245) (lf 1581245)) (node (lf 16980386013) (lf 6493893502061884063756) (lf 16980386013) (lf 16980386013)) (node (lf 17114816747) (lf 130857722298476) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 10000375941) (lf 3227941) (lf 10000375941) (lf 10000375941)) (node (lf 97318121808009) (lf 1144030864524427348) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729259970569) (lf 7822347338732888768584) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257831) (lf 792723705108496420) (lf 15638257831) (lf 15638257831))) (node (node (lf 94567463469188) (lf 3490135) (lf 94567463469188) (lf 94567463469188)) (node (lf 11879637135) (lf 8855337958876459368472) (lf 11879637135) (lf 11879637135)) (node (lf 8191291231262545068174) (lf 130856850292846) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175177901) (lf 1099005863165591656) (lf 16175177901) (lf 16175177901))) (node (node (lf 31337759285257) (lf 734173610880778264) (lf 31337759285257) (lf 31337759285257)) (node (lf 846777896962130068) (lf 1135023662652096540) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 9076798002143725928598) (lf 6493884492663606050824) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2007157) (lf 8560172052492199690288) (lf 2007157) (lf 2007157))) (node (node (lf 123158188531870) (lf 1144001175226966046) (lf 123158188531870) (lf 123158188531870)) (node (lf 12953575583) (lf 9371810772940340330536) (lf 12953575583) (lf 12953575583)) (node (lf 1585320401457348688) (lf 1098966279404814348) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 1139548161054703804))) (node (node (node (lf 11208351879) (lf 3457325) (lf 11208351879) (lf 11208351879)) (node (lf 1342130966025822242) (lf 1144046257687216240) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 128107668906121) (lf 9372081009808703979598) (lf 128107668906121) (lf 128107668906121)) (node (lf 16175145191) (lf 1071947981517602854) (lf 16175145191) (lf 16175145191))) (node (node (lf 5435940873) (lf 3342691) (lf 5435940873) (lf 5435940873)) (node (lf 1071961176731369638) (lf 9372080980121890029592) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 16174948559) (lf 116011094556710) (lf 16174948559) (lf 16174948559)) (node (lf 16175194347) (lf 855787294299766820) (lf 16175194347) (lf 16175194347))) (node (node (lf 119307817394313) (lf 1134996726496591896) (lf 119307817394313) (lf 119307817394313)) (node (lf 11437512781245633052694) (lf 7084324430306089467934) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 14564270233) (lf 801728703729385480) (lf 14564270233) (lf 14564270233)) (node (lf 16980549861) (lf 12617973816) (lf 16980549861) (lf 16980549861))) (node (node (lf 11611218085) (lf 878307491996762156) (lf 11611218085) (lf 11611218085)) (node (lf 106115691389105) (lf 9372080988917983051816) (lf 106115691389105) (lf 106115691389105)) (node (lf 942115) (lf 1062952875548573708) (lf 942115) (lf 942115)) (lf 9408965512754617893054)))) (node (node (node (node (lf 1204357) (lf 3490065) (lf 1204357) (lf 1204357)) (node (lf 31339370061863) (lf 954870336271843392) (lf 31339370061863) (lf 31339370061863)) (node (lf 11953940559313576148996) (lf 9371900847131911159852) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7047258149) (lf 936852086116188174) (lf 7047258149) (lf 7047258149))) (node (node (lf 110512261111941) (lf 3178821) (lf 110512261111941) (lf 110512261111941)) (node (lf 59926672416781) (lf 7822131139562495524888) (lf 59926672416781) (lf 59926672416781)) (node (lf 14832771269) (lf 1044951121154342920) (lf 14832771269) (lf 14832771269)) (node (lf 7449960491) (lf 11812470832) (lf 7449960491) (lf 7449960491))) (node (node (lf 46731190542357) (lf 3506545) (lf 46731190542357) (lf 46731190542357)) (node (lf 16174686377) (lf 864785690750451740) (lf 16174686377) (lf 16174686377)) (node (lf 134704738771141) (lf 1071972722139840568) (lf 134704738771141) (lf 134704738771141)) (node (lf 62129722695761) (lf 936852087726800934) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1279038238836817932) (lf 131952334995484) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12685041835) (lf 7822347315643144585246) (lf 12685041835) (lf 12685041835)) (node (lf 1663131) (lf 855787292420718600) (lf 1663131) (lf 1663131)) (node (lf 134155989614776) (lf 16376103028) (lf 134155989614776) (lf 134155989614776)))) (node (node (node (lf 2483101701) (lf 3440925) (lf 2483101701) (lf 2483101701)) (node (lf 89464347826477860678582280) (lf 1144024269602144328) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 15503794375) (lf 9298086860234290741312) (lf 15503794375) (lf 15503794375)) (node (lf 15369543845) (lf 1098966279941685268) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624254603) (lf 3440975) (lf 13624254603) (lf 13624254603)) (node (lf 130304812884133) (lf 8264916047727113371672) (lf 130304812884133) (lf 130304812884133)) (node (lf 1695823) (lf 116011094409236) (lf 1695823) (lf 1695823)) (node (lf 13429734148749317144620) (lf 107764757299268) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1677910023) (lf 3506557) (lf 1677910023) (lf 1677910023)) (node (lf 12013838485) (lf 954873077803057180) (lf 12013838485) (lf 12013838485)) (node (lf 1777863) (lf 14161576004) (lf 1777863) (lf 1777863)) (node (lf 1085498367919587536) (lf 846777896827027504) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 8191075032088930599054) (lf 1008895937332641822) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 2072765) (lf 7600833269868454576168) (lf 2072765) (lf 2072765)) (node (lf 794719) (lf 720657313635139596) (lf 794719) (lf 794719)) (lf 2072701))) (node (node (node (lf 13221666949) (lf 3211559) (lf 13221666949) (lf 13221666949)) (node (lf 128104447385737) (lf 1080987063388209219) (lf 128104447385737) (lf 128104447385737)) (node (lf 99135754527527676485877768) (lf 8855446071655795523656) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577781927) (lf 855774099891798052) (lf 16577781927) (lf 16577781927))) (node (node (lf 5301854223) (lf 3318163) (lf 5301854223) (lf 5301854223)) (node (lf 16040468623) (lf 8855364980474223640600) (lf 16040468623) (lf 16040468623)) (node (lf 53331750412361) (lf 950360687451242532) (lf 53331750412361) (lf 53331750412361)) (node (lf 16980484269) (lf 6789149506826970382372) (lf 16980484269) (lf 16980484269))) (node (node (lf 10330573028832560988168) (lf 864780748853870616) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1098981675118133396) (lf 1144037459110920220) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 5973385241) (lf 6493893499862860808200) (lf 5973385241) (lf 5973385241)) (node (lf 1675403390463279188) (lf 114361021104176) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 319523) (lf 864783498371137576) (lf 319523) (lf 319523)) (node (lf 2089151) (lf 7822347321140702724136) (lf 2089151) (lf 2089151)) (node (lf 1013431976714764496) (lf 6789149493632830849036) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 1139544861982818492))) (node (node (node (lf 7305658333200028598407) (lf 3326257) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1417387) (lf 711652306021744664) (lf 1417387) (lf 1417387)) (node (lf 8560262138234951729288) (lf 9298239993616737894484) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257833) (lf 801734202898137130) (lf 15638257833) (lf 15638257833))) (node (node (lf 5436219405) (lf 3309929) (lf 5436219405) (lf 5436219405)) (node (lf 1071961176328683662) (lf 900806791724777500) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 16174948553) (lf 14161362986) (lf 16174948553) (lf 16174948553)) (node (lf 140203907735759) (lf 1062952877159186468) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 7969714099905612644488) (lf 1144021517937393688) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4362543145) (lf 8264916051025648255006) (lf 4362543145) (lf 4362543145)) (node (lf 761883) (lf 1044923083607834632) (lf 761883) (lf 761883)) (node (lf 8523800691) (lf 1071961177536184382) (lf 8523800691) (lf 8523800691))) (node (node (lf 11611185285) (lf 954870334929666092) (lf 11611185285) (lf 11611185285)) (node (lf 106115288670369) (lf 8265006130714777223212) (lf 106115288670369) (lf 106115288670369)) (node (lf 1990885) (lf 8781316789903305113614) (lf 1990885) (lf 1990885)) (lf 3285391)))) (node (node (node (node (lf 1204359) (lf 3178773) (lf 1204359) (lf 1204359)) (node (lf 57728185999399) (lf 1080969474624847936) (lf 57728185999399) (lf 57728185999399)) (node (lf 15369576645) (lf 9298239971626505338924) (lf 15369576645) (lf 15369576645)) (node (lf 7852564549) (lf 12617629710) (lf 7852564549) (lf 7852564549))) (node (node (lf 900812293645844612) (lf 3293509) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11068532859376786243596) (lf 9371657641756916432920) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14832771213) (lf 950340894765252622) (lf 14832771213) (lf 14832771213)) (node (lf 15906726059) (lf 936846589766008882) (lf 15906726059) (lf 15906726059))) (node (node (lf 10182981046450943836164) (lf 3178869) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 132504104607913) (lf 1008900880973791260) (lf 132504104607913) (lf 132504104607913)) (node (lf 9002984002601856041108) (lf 116011631607876) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13577312605488510795824) (lf 107763280150566) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1279072873654419468) (lf 139648916504604) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 12013887643) (lf 8265096195010743402526) (lf 12013887643) (lf 12013887643)) (node (lf 6510321749) (lf 1062952875280138248) (lf 6510321749) (lf 6510321749)) (node (lf 8389615723) (lf 8781695128555888640080) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 4630618117) (lf 3359007) (lf 4630618117) (lf 4630618117)) (node (lf 128104447402149) (lf 1080977173353726030) (lf 128104447402149) (lf 128104447402149)) (node (lf 15503777927) (lf 9298113881832055013440) (lf 15503777927) (lf 15503777927)) (node (lf 7047274535) (lf 101165002326036) (lf 7047274535) (lf 7047274535))) (node (node (lf 1155085) (lf 3391829) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488486540) (lf 7379562404179991855128) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100949364644900102929465414) (lf 1071972719723921428) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16980484331) (lf 130854501482606) (lf 16980484331) (lf 16980484331))) (node (node (lf 188423) (lf 3408255) (lf 188423) (lf 188423)) (node (lf 12685090965) (lf 1144024264971190300) (lf 12685090965) (lf 12685090965)) (node (lf 2023635) (lf 15570985064) (lf 2023635) (lf 2023635)) (node (lf 1085498367650955440) (lf 882808892869345328) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 8191210140077751713934) (lf 1080950779504255006) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564735) (lf 9297933724652820332584) (lf 1564735) (lf 1564735)) (node (lf 1843423) (lf 765699906978791436) (lf 1843423) (lf 1843423)) (lf 1711436586065756252))) (node (node (node (lf 2617319431) (lf 3424553) (lf 2617319431) (lf 2617319431)) (node (lf 128105521160329) (lf 1144037459110920227) (lf 128105521160329) (lf 128105521160329)) (node (lf 128106595147913) (lf 9372081006510169096264) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129454227529) (lf 11007164452) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10671480967) (lf 3473761) (lf 10671480967) (lf 10671480967)) (node (lf 12819193999) (lf 8855392002071987912728) (lf 12819193999) (lf 12819193999)) (node (lf 6510223439) (lf 950367284521107492) (lf 6510223439) (lf 6510223439)) (node (lf 69826572574823) (lf 846770199440212004) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 88520954929289) (lf 927848735823216664) (lf 88520954929289) (lf 88520954929289)) (node (lf 4228325415) (lf 6346436652957855711262) (lf 4228325415) (lf 4228325415)) (node (lf 15101272277) (lf 720657313366704136) (lf 15101272277) (lf 15101272277)) (node (lf 2007283) (lf 8781713125362212110384) (lf 2007283) (lf 2007283))) (node (node (lf 1368227) (lf 954870334661230632) (lf 1368227) (lf 1368227)) (node (lf 35738356228145) (lf 8855392010868080934952) (lf 35738356228145) (lf 35738356228145)) (node (lf 1013431976446263456) (lf 7674638245168773726220) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 14093884496544365527102))) (node (node (node (lf 22541666164743) (lf 3309875) (lf 22541666164743) (lf 22541666164743)) (node (lf 15772000427) (lf 900803493189877784) (lf 15772000427) (lf 15772000427)) (node (lf 5302214667) (lf 9372026976508780085344) (lf 5302214667) (lf 5302214667)) (node (lf 15638241449) (lf 1044928582776586282) (lf 15638241449) (lf 15638241449))) (node (node (lf 1225023082331226124) (lf 3244397) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 4362477613) (lf 1080950779503951900) (lf 4362477613) (lf 4362477613)) (node (lf 696403) (lf 14161412144) (lf 696403) (lf 696403)) (node (lf 16040943823) (lf 114360215797796) (lf 16040943823) (lf 16040943823))) (node (node (lf 7969822190145161560200) (lf 107213926793244) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12953526441) (lf 7379562407478526738462) (lf 12953526441) (lf 12953526441)) (node (lf 1007691) (lf 90169080578056) (lf 1007691) (lf 1007691)) (node (lf 2089207) (lf 1071964476071067716) (lf 2089207) (lf 2089207))) (node (node (lf 8412490009117514285188) (lf 1008913530458210348) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 869299194305052832) (lf 7822320301741961707564) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1892547) (lf 792721504877281294) (lf 1892547) (lf 1892547)) (lf 3547567))))) (node (node (node (node (node (lf 90117) (lf 3244301) (lf 90117) (lf 90117)) (node (lf 15503515783) (lf 900825489529700416) (lf 15503515783) (lf 15503515783)) (node (lf 614467) (lf 7822347323339725979692) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 846770197963816974) (lf 1990819) (lf 1990819))) (node (node (lf 40134926082057) (lf 3375425) (lf 40134926082057) (lf 40134926082057)) (node (lf 26941055131661) (lf 1134990677302804504) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893197963) (lf 116009215262728) (lf 13893197963) (lf 13893197963)) (node (lf 15638012073) (lf 828759099197292592) (lf 15638012073) (lf 15638012073))) (node (node (lf 82814444134824463330082835) (lf 3285391) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7583703081) (lf 900812289282998300) (lf 7583703081) (lf 7583703081)) (node (lf 1990867) (lf 1044951123972915250) (lf 1990867) (lf 1990867)) (node (lf 1974385) (lf 8560081975002093977638) (lf 1974385) (lf 1974385))) (node (node (lf 2080595987) (lf 113262784528412) (lf 2080595987) (lf 2080595987)) (node (lf 1515673) (lf 9298023791147809767454) (lf 1515673) (lf 1515673)) (node (lf 1810635) (lf 846773496096096264) (lf 1810635) (lf 1810635)) (node (lf 16577798329) (lf 13960183888) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 1597579) (lf 3375385) (lf 1597579) (lf 1597579)) (node (lf 31338833158153) (lf 1144019869408149568) (lf 31338833158153) (lf 31338833158153)) (node (lf 1630279) (lf 8265042170506912530496) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 792721505279934484) (lf 15638241477) (lf 15638241477))) (node (node (lf 1006739467) (lf 3408201) (lf 1006739467) (lf 1006739467)) (node (lf 95119232770189) (lf 8855193843688383250456) (lf 95119232770189) (lf 95119232770189)) (node (lf 15906611341) (lf 116011094360078) (lf 15906611341) (lf 15906611341)) (node (lf 1941613) (lf 936849888300892216) (lf 1941613) (lf 1941613))) (node (node (lf 117108257235077) (lf 3187075) (lf 117108257235077) (lf 117108257235077)) (node (lf 1990835) (lf 927847081589604380) (lf 1990835) (lf 1990835)) (node (lf 778263) (lf 129757338894444) (lf 778263) (lf 778263)) (node (lf 132507192107185) (lf 882808892466692138) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10551960982613777367054) (lf 878296495940796446) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1126004373065121946) (lf 9298167906335885885470) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 8389369885) (lf 127552476479496) (lf 8389369885) (lf 8389369885)) (node (lf 16980599019) (lf 8781713156148537688168) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 10000343173) (lf 3522847) (lf 10000343173) (lf 10000343173)) (node (lf 128105521160359) (lf 1080980469741125716) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729796874309) (lf 9298239982621621616704) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040927463) (lf 130851816718356) (lf 16040927463) (lf 16040927463))) (node (node (lf 9887652997285959254020) (lf 3408215) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11879669903) (lf 9298023787849274884120) (lf 11879669903) (lf 11879669903)) (node (lf 131405666967695) (lf 116010423418930) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507057823917) (lf 1098982773421408318) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10671546503) (lf 107215269134371) (lf 10671546503) (lf 10671546503)) (node (lf 16443220133) (lf 1144027563506122780) (lf 16443220133) (lf 16443220133)) (node (lf 2023623) (lf 16376291444) (lf 2023623) (lf 2023623)) (node (lf 16443662515) (lf 12617908272) (lf 16443662515) (lf 16443662515))) (node (node (lf 105563922088088) (lf 1135014319085289502) (lf 105563922088088) (lf 105563922088088)) (node (lf 1581247) (lf 8265006128515753967656) (lf 1581247) (lf 1581247)) (node (lf 12986944728738600517712) (lf 855771899526365196) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 139104664527037))) (node (node (node (lf 11208302727) (lf 3309867) (lf 11208302727) (lf 11208302727)) (node (lf 8560118009301034107016) (lf 1135039058432458864) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128106595131529) (lf 9298167932724164952142) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282128667113555558440) (lf 103365234393126) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 3288457229) (lf 3195235) (lf 3288457229) (lf 3288457229)) (node (lf 16040386703) (lf 9371954879332323426328) (lf 16040386703) (lf 16040386703)) (node (lf 7584096337) (lf 14161313828) (lf 7584096337) (lf 7584096337)) (node (lf 13503584177088541573222) (lf 846777896021721124) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 119307817394325) (lf 1080953530968047640) (lf 119307817394325) (lf 119307817394325)) (node (lf 4228177943) (lf 8855193846986918133790) (lf 4228177943) (lf 4228177943)) (node (lf 1843417) (lf 747685508200841224) (lf 1843417) (lf 1843417)) (node (lf 16443547861) (lf 936852088934760504) (lf 16443547861) (lf 16443547861))) (node (node (lf 88255274378863047984037892) (lf 864785690750451747) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1441187619047669808) (lf 9371954888128416448552) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 942183) (lf 7010591487311040937996) (lf 942183) (lf 942183)) (lf 1148555360443547838)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408145) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31338833174565) (lf 927847081589628992) (lf 31338833174565) (lf 31338833174565)) (node (lf 1613893) (lf 8265096202707324796972) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 846777894545326094) (lf 7315726437) (lf 7315726437))) (node (node (lf 110512261111943) (lf 3506497) (lf 110512261111943) (lf 110512261111943)) (node (lf 59926403964941) (lf 7084261376612771282968) (lf 59926403964941) (lf 59926403964941)) (node (lf 15906463941) (lf 950360685572194312) (lf 15906463941) (lf 15906463941)) (node (lf 7315742795) (lf 1044931881311469616) (lf 7315742795) (lf 7315742795))) (node (node (lf 1220629) (lf 3441009) (lf 1220629) (lf 1220629)) (node (lf 12953460909) (lf 1080956277062172700) (lf 12953460909) (lf 12953460909)) (node (lf 102762974726248130400632900) (lf 116011094704184) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856913489) (lf 8560118003799113007142) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1302683) (lf 116561319460892) (lf 1302683) (lf 1302683)) (node (lf 12416524441) (lf 8855337962174994251806) (lf 12416524441) (lf 12416524441)) (node (lf 2056403) (lf 96766150443016) (lf 2056403) (lf 2056403)) (node (lf 135256306548920) (lf 1071986466303623276) (lf 135256306548920) (lf 135256306548920)))) (node (node (node (lf 1089541) (lf 3522841) (lf 1089541) (lf 1089541)) (node (lf 57728186064937) (lf 1008916280780783688) (lf 57728186064937) (lf 57728186064937)) (node (lf 6912794631) (lf 7822347334334842257472) (lf 6912794631) (lf 6912794631)) (node (lf 15906676901) (lf 855771900063236116) (lf 15906676901) (lf 15906676901))) (node (node (lf 9597722763) (lf 3539273) (lf 9597722763) (lf 9597722763)) (node (lf 97318390243469) (lf 7379472332187444281368) (lf 97318390243469) (lf 97318390243469)) (node (lf 1062970472298791052) (lf 950350790772703252) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 68727060930605) (lf 1098979474886524984) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1237015) (lf 3416479) (lf 1237015) (lf 1237015)) (node (lf 16443187379) (lf 1135012667535654940) (lf 16443187379) (lf 16443187379)) (node (lf 103367511432038938879508502) (lf 1728700) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 132507057856689) (lf 1071960076816597034) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 105014166282395) (lf 927848736225869854) (lf 105014166282395) (lf 105014166282395)) (node (lf 12953559213) (lf 9372080983420424912926) (lf 12953559213) (lf 12953559213)) (node (lf 1810645) (lf 846754804666581004) (lf 1810645) (lf 1810645)) (lf 2089211))) (node (node (node (lf 11074117765) (lf 3309861) (lf 11074117765) (lf 11074117765)) (node (lf 128104984289445) (lf 1144030866671910996) (lf 128104984289445) (lf 128104984289445)) (node (lf 57729796874249) (lf 9371873840927309676616) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577847527) (lf 801730904363253796) (lf 16577847527) (lf 16577847527))) (node (node (lf 1171471) (lf 3359067) (lf 1171471) (lf 1171471)) (node (lf 16040468647) (lf 9298059816646293913624) (lf 16040468647) (lf 16040468647)) (node (lf 8781650092566125297806) (lf 1826976) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16980484325) (lf 15570567272) (lf 16980484325) (lf 16980484325))) (node (node (lf 10330428896601853558792) (lf 878288798956634136) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1098981675520901284) (lf 1144030862041055260) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 1777753) (lf 846753704886501384) (lf 1777753) (lf 1777753)) (node (lf 68727329415253) (lf 8560226095687728234544) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1008911880453079192) (lf 1144021518340046878) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 17114341567) (lf 7822320299542938452008) (lf 17114341567) (lf 17114341567)) (node (lf 1585320401457315920) (lf 10738565132) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 1139548161054572732))) (node (node (node (lf 13355835527) (lf 3178801) (lf 13355835527) (lf 13355835527)) (node (lf 10994736873683535806474) (lf 1144046259834699888) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8560262142083443769540) (lf 8855446078252865290324) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789404873) (lf 1098969579281874982) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5436219407) (lf 3178857) (lf 5436219407) (lf 5436219407)) (node (lf 1071953479747289230) (lf 756691601501437980) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 123709085573321) (lf 122608164323366) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203907735783) (lf 882808892064038948) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 119309428072601) (lf 1135014318682636312) (lf 119309428072601) (lf 119309428072601)) (node (lf 11437512784544570589206) (lf 7379472335485979164702) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 1777817) (lf 828750301493657608) (lf 1777817) (lf 1777817)) (node (lf 16980549845) (lf 104465953177656) (lf 16980549845) (lf 16980549845))) (node (node (lf 125905692598437) (lf 900814488306286627) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115691323553) (lf 7379562415175108132908) (lf 106115691323553) (lf 106115691323553)) (node (lf 106994141370981130044981282) (lf 1071960074803331084) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162371)))) (node (node (node (node (lf 1335429) (lf 3522833) (lf 1335429) (lf 1335429)) (node (lf 26940786663433) (lf 1008911880586788928) (lf 26940786663433) (lf 26940786663433)) (node (lf 97926681115941660810297348) (lf 8855446056262632734764) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852630117) (lf 1044938477173276686) (lf 7852630117) (lf 7852630117))) (node (node (lf 110512261243017) (lf 3195205) (lf 110512261243017) (lf 110512261243017)) (node (lf 59926403915789) (lf 8264852997332330070040) (lf 59926403915789) (lf 59926403915789)) (node (lf 15906513093) (lf 9127485448) (lf 15906513093) (lf 15906513093)) (node (lf 16040960235) (lf 828760198708920370) (lf 16040960235) (lf 16040960235))) (node (node (lf 46731190509573) (lf 3539313) (lf 46731190509573) (lf 46731190509573)) (node (lf 16174817457) (lf 900814488306286620) (lf 16174817457) (lf 16174817457)) (node (lf 9003002018649834406084) (lf 1098994319904112696) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129722695729) (lf 1044938478783889446) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10478164980977407000588) (lf 131954482479132) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 16845873323) (lf 8855364983772758523934) (lf 16845873323) (lf 16845873323)) (node (lf 2056347) (lf 882808890184990728) (lf 2056347) (lf 2056347)) (node (lf 2056315) (lf 130854635290686) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4630585349) (lf 3473693) (lf 4630585349) (lf 4630585349)) (node (lf 97318121824421) (lf 954876381639639118) (lf 97318121824421) (lf 97318121824421)) (node (lf 13490512007) (lf 9371873836529263165504) (lf 13490512007) (lf 13490512007)) (node (lf 9003074085041038983332) (lf 846766899831537684) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10403045515) (lf 3457359) (lf 10403045515) (lf 10403045515)) (node (lf 130303739076749) (lf 8855211858086892765208) (lf 130303739076749) (lf 130303739076749)) (node (lf 61028331806791) (lf 950363984912433172) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104396091627) (lf 114361827065936) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 204823) (lf 3539325) (lf 204823) (lf 204823)) (node (lf 16443138213) (lf 1008916274136809500) (lf 16443138213) (lf 16443138213)) (node (lf 2023641) (lf 14161674320) (lf 2023641) (lf 2023641)) (node (lf 1085498367919587504) (lf 8560118009296671146032) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 8191210140627843104918) (lf 1008913529518686238) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 16980091053) (lf 7822194198753371848744) (lf 16980091053) (lf 16980091053)) (node (lf 778319) (lf 846758103201513484) (lf 778319) (lf 778319)) (lf 68727732084845))) (node (node (node (lf 13221798021) (lf 3227943) (lf 13221798021) (lf 13221798021)) (node (lf 101716705222793) (lf 1080987068958376032) (lf 101716705222793) (lf 101716705222793)) (node (lf 99135754527527676485861384) (lf 9371954905720602493000) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15503777959) (lf 1044925284241702948) (lf 15503777959) (lf 15503777959))) (node (node (lf 10671480971) (lf 3375457) (lf 10671480971) (lf 10671480971)) (node (lf 12819194023) (lf 9298086838244058185752) (lf 12819194023) (lf 12819194023)) (node (lf 62127843434569) (lf 116011094540324) (lf 62127843434569) (lf 62127843434569)) (node (lf 9298240007368016167084) (lf 846768000416923684) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10330573028832560971784) (lf 864774695835664408) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1098981675520786580) (lf 1135039055815114780) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 6510288969) (lf 846754804398145544) (lf 6510288969) (lf 6510288969)) (node (lf 1675407238955302996) (lf 8707908134668730171440) (lf 1675407238955302996) (lf 1675407238955302996))) (node (node (lf 352291) (lf 878307491728326696) (lf 352291) (lf 352291)) (node (lf 17114325151) (lf 9298086847040151207976) (lf 17114325151) (lf 17114325151)) (node (lf 8302034753247350751392) (lf 846767998806310924) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 2089087))) (node (node (node (lf 1122313) (lf 3162419) (lf 1122313) (lf 1122313)) (node (lf 11611234443) (lf 756688302966538264) (lf 11611234443) (lf 11611234443)) (node (lf 8560262142083443769480) (lf 9372026969911710318676) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 128108608430249) (lf 828755800662409258) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 5436219401) (lf 3342697) (lf 5436219401) (lf 5436219401)) (node (lf 1450033) (lf 927828389891653660) (lf 1450033) (lf 1450033)) (node (lf 16175079633) (lf 116011094638640) (lf 16175079633) (lf 16175079633)) (node (lf 17114734831) (lf 1071960076413943844) (lf 17114734831) (lf 17114734831))) (node (node (lf 7969822190145161576596) (lf 107212987154460) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4362543129) (lf 8855211861385427648542) (lf 4362543129) (lf 4362543129)) (node (lf 680011) (lf 1098966279136378888) (lf 680011) (lf 680011)) (node (lf 8523800679) (lf 12752224318) (lf 8523800679) (lf 8523800679))) (node (node (lf 15369347237) (lf 1008900880973791267) (lf 15369347237) (lf 15369347237)) (node (lf 7121298999747529801888) (lf 8855301941074556616748) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1876163) (lf 81373390077966) (lf 1876163) (lf 1876163)) (lf 3293443)))) (node (node (node (node (lf 1335431) (lf 3195157) (lf 1335431) (lf 1335431)) (node (lf 57727112241161) (lf 1080969471201927232) (lf 57727112241161) (lf 57727112241161)) (node (lf 13490495621) (lf 9372026947921477763116) (lf 13490495621) (lf 13490495621)) (node (lf 7852564517) (lf 130851414065166) (lf 7852564517) (lf 7852564517))) (node (node (lf 7379454317793297612932) (lf 3342661) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 97318390292645) (lf 6346436649659320827928) (lf 97318390292645) (lf 97318390292645)) (node (lf 15906513037) (lf 950349690858405902) (lf 15906513037) (lf 15906513037)) (node (lf 16846282987) (lf 1044932980823097394) (lf 16846282987) (lf 16846282987))) (node (node (lf 10268876947) (lf 3277173) (lf 10268876947) (lf 10268876947)) (node (lf 1080969475564863656) (lf 1080958476085461020) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 729159) (lf 116012436914256) (lf 729159) (lf 729159)) (node (lf 13577312605488242360368) (lf 114360350015526) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1302559) (lf 139651063988252) (lf 1302559) (lf 1302559)) (node (lf 16845791403) (lf 8855392005370522796062) (lf 16845791403) (lf 16845791403)) (node (lf 8389402717) (lf 1071960074534895624) (lf 8389402717) (lf 8389402717)) (node (lf 8523833459) (lf 127557308317776) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 2483200005) (lf 3408159) (lf 2483200005) (lf 2483200005)) (node (lf 101716705222823) (lf 1135020368882270286) (lf 101716705222823) (lf 101716705222823)) (node (lf 8486430125394151096454) (lf 9371900858127027437632) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449927751) (lf 882808890990297108) (lf 7449927751) (lf 7449927751))) (node (node (lf 1946263563) (lf 3424597) (lf 1946263563) (lf 1946263563)) (node (lf 8707709974640019669132) (lf 7600923333064909127704) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100948774286038799349235726) (lf 1098994317488193556) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104127639725) (lf 1540256) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10268893331) (lf 3441023) (lf 10268893331) (lf 10268893331)) (node (lf 16443220153) (lf 954876376337989660) (lf 16443220153) (lf 16443220153)) (node (lf 1728663) (lf 1071986467847127148) (lf 1728663) (lf 1728663)) (node (lf 1085497268139327664) (lf 936852088397889584) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 106113677910169) (lf 1080971123556745246) (lf 106113677910169) (lf 106113677910169)) (node (lf 4362592287) (lf 9371720700947792756776) (lf 4362592287) (lf 4362592287)) (node (lf 1827023) (lf 792721504743063564) (lf 1827023) (lf 1827023)) (lf 1711436586065690716))) (node (node (node (lf 2617368583) (lf 3162411) (lf 2617368583) (lf 2617368583)) (node (lf 6789194545579406164104) (lf 1144037461594194016) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128107132035269) (lf 8265096221399022469198) (lf 128107132035269) (lf 128107132035269)) (node (lf 62129453998121) (lf 765703206855852070) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 13892706439) (lf 3490145) (lf 13892706439) (lf 13892706439)) (node (lf 16040583339) (lf 9298113859841822457880) (lf 16040583339) (lf 16040583339)) (node (lf 7583965263) (lf 1044951123033391140) (lf 7583965263) (lf 7583965263)) (node (lf 62129856897103) (lf 6789194542823244169252) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 101715631349911) (lf 954870333587488792) (lf 101715631349911) (lf 101715631349911)) (node (lf 4228325399) (lf 7084306415907579953182) (lf 4228325399) (lf 4228325399)) (node (lf 14564368585) (lf 7674512142180183867400) (lf 14564368585) (lf 14564368585)) (node (lf 16443662549) (lf 129754184122416) (lf 16443662549) (lf 16443662549))) (node (node (lf 1400995) (lf 1008913530189774888) (lf 1400995) (lf 1400995)) (node (lf 1441187619047669808) (lf 9298113868637915480104) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 843877) (lf 8781442889593360089100) (lf 843877) (lf 843877)) (lf 14093884494345342271550))) (node (node (node (lf 1677795333) (lf 3359031) (lf 1677795333) (lf 1677795333)) (node (lf 1400971) (lf 927825091356753944) (lf 1400971) (lf 1400971)) (node (lf 12175328513094792527882) (lf 9372081019704308629600) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 128108474212521) (lf 1062942981286101034) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1225023082331226120) (lf 3309933) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 62126769446957) (lf 1134993975837704220) (lf 62126769446957) (lf 62126769446957)) (node (lf 942163) (lf 950360688390766642) (lf 942163) (lf 942163)) (node (lf 17114718439) (lf 127554355527716) (lf 17114718439) (lf 17114718439))) (node (node (lf 1269787) (lf 105564055535644) (lf 1269787) (lf 1269787)) (node (lf 12953526425) (lf 7600923336363444011038) (lf 12953526425) (lf 12953526425)) (node (lf 614427) (lf 6789149491433807593480) (lf 614427) (lf 614427)) (node (lf 2023655) (lf 13154877508) (lf 2023655) (lf 2023655))) (node (node (lf 1368103) (lf 1135001675037114412) (lf 1368103) (lf 1368103)) (node (lf 869299194036617376) (lf 8265042159511796252716) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1990891) (lf 103364831592462) (lf 1990891) (lf 1990891)) (lf 3178761))))) (node (node (node (node (node (lf 90119) (lf 3293453) (lf 90119) (lf 90119)) (node (lf 1035920284480454790) (lf 900827140743299136) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1614019) (lf 8265069181109560524844) (lf 1614019) (lf 1614019)) (node (lf 1597603) (lf 846773496498749454) (lf 1597603) (lf 1597603))) (node (node (lf 79791760605869319544422404) (lf 3408193) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 59926672416811) (lf 1143997876691763224) (lf 59926672416811) (lf 59926672416811)) (node (lf 14027415749) (lf 950349690455752712) (lf 14027415749) (lf 14027415749)) (node (lf 8855486620552901755048) (lf 103365905481776) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10403094675) (lf 3342703) (lf 10403094675) (lf 10403094675)) (node (lf 7583834161) (lf 927833887449874460) (lf 7583834161) (lf 7583834161)) (node (lf 1728659) (lf 1071972721737187378) (lf 1728659) (lf 1728659)) (node (lf 62129856946281) (lf 96768163708966) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 2080595979) (lf 116553869975580) (lf 2080595979) (lf 2080595979)) (node (lf 106115288604825) (lf 9371810767442782191646) (lf 106115288604825) (lf 106115288604825)) (node (lf 2056413) (lf 7231916385199915925512) (lf 2056413) (lf 2056413)) (node (lf 15638143161) (lf 1062977068025610344) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 1335443) (lf 3408153) (lf 1335443) (lf 1335443)) (node (lf 57728185999397) (lf 1144021520621748288) (lf 57728185999397) (lf 57728185999397)) (node (lf 5302198343) (lf 8855337980866691924032) (lf 5302198343) (lf 5302198343)) (node (lf 15638241445) (lf 801728704534691860) (lf 15638241445) (lf 15638241445))) (node (node (lf 2885787659) (lf 3424585) (lf 2885787659) (lf 2885787659)) (node (lf 130303739125925) (lf 9297915701458217795608) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062970472298791108) (lf 950363984509779982) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 68727060930667) (lf 1044936279357980728) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 14295441557) (lf 3219847) (lf 14295441557) (lf 14295441557)) (node (lf 12685090995) (lf 954868679756480540) (lf 12685090995) (lf 12685090995)) (node (lf 974919) (lf 130856045215854) (lf 974919) (lf 974919)) (node (lf 132507192074449) (lf 936852087995236394) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 86441664369572064459407374) (lf 864780749256523806) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1126003272882405530) (lf 9371954882630858309662) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 15101305045) (lf 130851011411976) (lf 15101305045) (lf 15101305045)) (node (lf 2072827) (lf 129757942218856) (lf 2072827) (lf 2072827)))) (node (node (node (lf 11074084997) (lf 3178789) (lf 11074084997) (lf 11074084997)) (node (lf 128104447402121) (lf 1080980471888609364) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535120437257) (lf 9372026958916594040896) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577798375) (lf 747687708834709540) (lf 16577798375) (lf 16577798375))) (node (node (lf 11610988683) (lf 3424599) (lf 11610988683) (lf 11610988683)) (node (lf 16040468651) (lf 9371810764144247308312) (lf 16040468651) (lf 16040468651)) (node (lf 131405532684431) (lf 116011228725310) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980517101) (lf 12751994942) (lf 16980517101) (lf 16980517101))) (node (node (lf 711652314142883974) (lf 139651063988259) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 16443220117) (lf 1008922871206674460) (lf 16443220117) (lf 16443220117)) (node (lf 1630359) (lf 5239505895649074839560) (lf 1630359) (lf 1630359)) (node (lf 16846315699) (lf 104465416306736) (lf 16846315699) (lf 16846315699))) (node (node (lf 123156108132504) (lf 1144001175226703902) (lf 123156108132504) (lf 123156108132504)) (node (lf 12953575583) (lf 8855301938875533361192) (lf 12953575583) (lf 12953575583)) (node (lf 12986944728738600517712) (lf 882793497290637324) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 139104664395965))) (node (node (node (lf 13355786375) (lf 3326251) (lf 13355786375) (lf 13355786375)) (node (lf 1400875) (lf 1135039055815114819) (lf 1400875) (lf 1400875)) (node (lf 119311039013001) (lf 9371954909019137376334) (lf 119311039013001) (lf 119311039013001)) (node (lf 13282160193960348811304) (lf 936839992696242214) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 5435940877) (lf 3228003) (lf 5435940877) (lf 5435940877)) (node (lf 16040583311) (lf 9298239960631389061144) (lf 16040583311) (lf 16040583311)) (node (lf 14027448521) (lf 950357389050527782) (lf 14027448521) (lf 14027448521)) (node (lf 13503521126143666995278) (lf 8560118002699601379364) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 101715094446217) (lf 1080947480969371672) (lf 101715094446217) (lf 101715094446217)) (node (lf 7986470951) (lf 9297915704756752678942) (lf 7986470951) (lf 7986470951)) (node (lf 15101272217) (lf 765699906710355976) (lf 15101272217) (lf 15101272217)) (node (lf 2007269) (lf 1044938479991849016) (lf 2007269) (lf 2007269))) (node (node (lf 10773348921001831055364) (lf 864785697394393132) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 175926222979120) (lf 9298239969427482083368) (lf 175926222979120) (lf 175926222979120)) (node (lf 942187) (lf 936852085981970444) (lf 942187) (lf 942187)) (lf 1148555359906676926)))) (node (node (node (node (lf 1106053) (lf 3440913) (lf 1106053) (lf 1106053)) (node (lf 22542605918217) (lf 927848738507571264) (lf 22542605918217) (lf 22542605918217)) (node (lf 55531042054213) (lf 8855392013067104190508) (lf 55531042054213) (lf 55531042054213)) (node (lf 7852597349) (lf 855787292823371790) (lf 7852597349) (lf 7852597349))) (node (node (lf 92919001325701) (lf 3522881) (lf 92919001325701) (lf 92919001325701)) (node (lf 26941055082509) (lf 7379409281792660979736) (lf 26941055082509) (lf 26941055082509)) (node (lf 13624713357) (lf 116011094310920) (lf 13624713357) (lf 13624713357)) (node (lf 7315742763) (lf 1062946279820984368) (lf 7315742763) (lf 7315742763))) (node (node (lf 46731190509587) (lf 3457393) (lf 46731190509587) (lf 46731190509587)) (node (lf 16174686381) (lf 1134999473395925020) (lf 16174686381) (lf 16174686381)) (node (lf 102762089264516544363790356) (lf 950367285863284792) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856913457) (lf 855787294433984550) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1269907) (lf 123156241842204) (lf 1269907) (lf 1269907)) (node (lf 12819341491) (lf 9298059819944828796958) (lf 12819341491) (lf 12819341491)) (node (lf 1728667) (lf 846777894142672904) (lf 1728667) (lf 1728667)) (node (lf 1108019664322756792) (lf 15839232108) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 872488965) (lf 3375389) (lf 872488965) (lf 872488965)) (node (lf 57727649128457) (lf 1080973874818842696) (lf 57727649128457) (lf 57727649128457)) (node (lf 98531217785703672605851654) (lf 8265069192104676802624) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443547845) (lf 1044923084413141012) (lf 16443547845) (lf 16443547845))) (node (node (lf 10403029131) (lf 3244363) (lf 10403029131) (lf 10403029131)) (node (lf 130304007577765) (lf 7600833261072361553944) (lf 130304007577765) (lf 130304007577765)) (node (lf 1062970471896088716) (lf 950357387842568212) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 68726792429613) (lf 12349341752) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1677910035) (lf 3441021) (lf 1677910035) (lf 1677910035)) (node (lf 12685041829) (lf 1144019866924613660) (lf 12685041829) (lf 12685041829)) (node (lf 1777875) (lf 1540191) (lf 1777875) (lf 1777875)) (node (lf 132507057660081) (lf 12617859114) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 88521357582479) (lf 954852741804097566) (lf 88521357582479) (lf 88521357582479)) (node (lf 16980123837) (lf 7084324435803647606824) (lf 16980123837) (lf 16980123837)) (node (lf 16980353237) (lf 7674485122781442850828) (lf 16980353237) (lf 16980353237)) (lf 2056435))) (node (node (node (lf 13221601413) (lf 3326245) (lf 13221601413) (lf 13221601413)) (node (lf 101716168319113) (lf 1080987063388209187) (lf 101716168319113) (lf 101716168319113)) (node (lf 99135754527527676485877828) (lf 9298113886230101524552) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040911047) (lf 828752502127525924) (lf 16040911047) (lf 16040911047))) (node (node (lf 5301723147) (lf 3391835) (lf 5301723147) (lf 5301723147)) (node (lf 12819243151) (lf 9371846792941266337816) (lf 12819243151) (lf 12819243151)) (node (lf 8781650092016033906830) (lf 950350791846445092) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104127590573) (lf 15839002732) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10330573011789929414664) (lf 878296495538143256) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1098981675520901268) (lf 1080987063388209180) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 6510288981) (lf 76974940848136) (lf 6510288981) (lf 6510288981)) (node (lf 68727329300565) (lf 8707800048277673082928) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 123158188531864) (lf 774711505823563816) (lf 123158188531864) (lf 123158188531864)) (node (lf 140200686117023) (lf 9298059825442386935848) (lf 140200686117023) (lf 140200686117023)) (node (lf 123709890896033) (lf 6789140486433576091660) (lf 123709890896033) (lf 123709890896033)) (lf 1139548160517701820))) (node (node (node (lf 11208417415) (lf 3211569) (lf 11208417415) (lf 11208417415)) (node (lf 10994736873683535806474) (lf 1144052854756982908) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 7969930299079227113608) (lf 9298167936022699835476) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132506789404841) (lf 11141382182) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 3288440841) (lf 3211625) (lf 3288440841) (lf 3288440841)) (node (lf 1071961176731369614) (lf 774706000279355420) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 132505178595529) (lf 1098994318696153126) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192058063) (lf 936852087592583204) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 119309428007049) (lf 1144003925751349272) (lf 119309428007049) (lf 119309428007049)) (node (lf 11437512784544167936022) (lf 7600833264370896437278) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 761931) (lf 103364831543304) (lf 761931) (lf 761931)) (node (lf 16443547861) (lf 127555697705016) (lf 16443547861) (lf 16443547861))) (node (node (lf 11342749829) (lf 927848737165393964) (lf 11342749829) (lf 11342749829)) (node (lf 106115557171361) (lf 7600923344060025405484) (lf 106115557171361) (lf 106115557171361)) (node (lf 1892581) (lf 12617613324) (lf 1892581) (lf 1892581)) (lf 3227907)))) (node (node (node (node (lf 1597573) (lf 3358995) (lf 1597573) (lf 1597573)) (node (lf 57727649128487) (lf 1008913531800387648) (lf 57727649128487) (lf 57727649128487)) (node (lf 11953940565910645915652) (lf 9298167914032467279916) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315693637) (lf 1062952875682791438) (lf 7315693637) (lf 7315693637))) (node (node (lf 756688309476966532) (lf 3227973) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 11068262641749675245580) (lf 8855148807692109463576) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14027366541) (lf 950360685840629772) (lf 14027366541) (lf 14027366541)) (node (lf 16846266603) (lf 103366039699506) (lf 16846266603) (lf 16846266603))) (node (node (lf 10182728842672787832836) (lf 3424627) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 132503030833321) (lf 927836086473162780) (lf 132503030833321) (lf 132503030833321)) (node (lf 8117540287063797563540) (lf 14161477688) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129722499121) (lf 1071960076548161574) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1279072873654468628) (lf 138549404860444) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 12819194011) (lf 9298086841542593069086) (lf 12819194011) (lf 12819194011)) (node (lf 9224371956932425629850) (lf 936852085713534984) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8523849851) (lf 130855037943876) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 1409392645) (lf 3490077) (lf 1409392645) (lf 1409392645)) (node (lf 101716168335525) (lf 954876383787122766) (lf 101716168335525) (lf 101716168335525)) (node (lf 15503843527) (lf 8265096213702441074752) (lf 15503843527) (lf 15503843527)) (node (lf 1892455) (lf 846770198366470164) (lf 1892455) (lf 1892455))) (node (node (lf 11476787339) (lf 3539279) (lf 11476787339) (lf 11476787339)) (node (lf 6936768500368374268044) (lf 9297933715856727310360) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 61028331806735) (lf 950367283447365652) (lf 61028331806735) (lf 61028331806735)) (node (lf 16175177963) (lf 127555966599272) (lf 16175177963) (lf 16175177963))) (node (node (lf 188435) (lf 3359103) (lf 188435) (lf 188435)) (node (lf 16443138197) (lf 1080973869248479260) (lf 16443138197) (lf 16443138197)) (node (lf 1777815) (lf 1071984268823871592) (lf 1777815) (lf 1777815)) (node (lf 8892402629997261095088) (lf 101166881374256) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 8191210140627843104910) (lf 1080950779503992862) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 16980123837) (lf 8264916056523206393896) (lf 16980123837) (lf 16980123837)) (node (lf 1040479) (lf 738678309214519308) (lf 1040479) (lf 1040479)) (lf 14020088513050675347548))) (node (node (node (lf 1105927) (lf 3309863) (lf 1105927) (lf 1105927)) (node (lf 128105521225897) (lf 1135030262339436640) (lf 128105521225897) (lf 128105521225897)) (node (lf 128106595147973) (lf 9298239987019668127816) (lf 128106595147973) (lf 128106595147973)) (node (lf 9076870068535266164902) (lf 1062939682751217700) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 113810124955787) (lf 3408225) (lf 113810124955787) (lf 113810124955787)) (node (lf 11476983951) (lf 9371873814539030609944) (lf 11476983951) (lf 11476983951)) (node (lf 5436465225) (lf 122608164306980) (lf 5436465225) (lf 5436465225)) (node (lf 1957999) (lf 8560036937906308562980) (lf 1957999) (lf 1957999))) (node (node (lf 88520954929301) (lf 878307490654584856) (lf 88520954929301) (lf 88520954929301)) (node (lf 4228325427) (lf 1144046255204073500) (lf 4228325427) (lf 4228325427)) (node (lf 6510288921) (lf 8781289765007005958152) (lf 6510288921) (lf 6510288921)) (node (lf 16980549875) (lf 8781695110963702595632) (lf 16980549875) (lf 16980549875))) (node (node (lf 417827) (lf 900827139132686376) (lf 417827) (lf 417827)) (node (lf 17114325151) (lf 9371873823335123632168) (lf 17114325151) (lf 17114325151)) (node (lf 1013431976714764448) (lf 846770197829599244) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 14093884496544902529118))) (node (node (node (lf 1677795335) (lf 3227955) (lf 1677795335) (lf 1677795335)) (node (lf 15772000427) (lf 774702701744455704) (lf 15772000427) (lf 15772000427)) (node (lf 8560262142083443753096) (lf 9372081013107238862932) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16175145189) (lf 103365502828586) (lf 16175145189) (lf 16175145189))) (node (node (lf 1225005487863463944) (lf 3178861) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 35737416605737) (lf 954849988058529820) (lf 35737416605737) (lf 35737416605737)) (node (lf 132506252353737) (lf 122608164405296) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194319) (lf 12617809956) (lf 16175194319) (lf 16175194319))) (node (node (lf 7969822186296669536392) (lf 107213658325020) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3825541145) (lf 9297933719155262193694) (lf 3825541145) (lf 3825541145)) (node (lf 1007699) (lf 10738532360) (lf 1007699) (lf 1007699)) (node (lf 1040503) (lf 936856487249707076) (lf 1040503) (lf 1040503))) (node (node (lf 125905692565637) (lf 1008900885470511148) (lf 125905692565637) (lf 125905692565637)) (node (lf 869299194305118384) (lf 9298023798844391161900) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1876131) (lf 738678309348737038) (lf 1876131) (lf 1876131)) (lf 3326211)))) (node (node (node (node (lf 1597575) (lf 3227925) (lf 1597575) (lf 1597575)) (node (lf 31339370061861) (lf 1080971125838446656) (lf 31339370061861) (lf 31339370061861)) (node (lf 15369674949) (lf 9372080991117006307372) (lf 15369674949) (lf 15369674949)) (node (lf 6778560549) (lf 738678309751390228) (lf 6778560549) (lf 6778560549))) (node (node (lf 900812294652502150) (lf 3293511) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 97318390292621) (lf 7084306412609045069848) (lf 97318390292621) (lf 97318390292621)) (node (lf 15906611397) (lf 950350790370050062) (lf 15906611397) (lf 15906611397)) (node (lf 16040943819) (lf 1071954578587369522) (lf 16040943819) (lf 16040943819))) (node (node (lf 117108257235091) (lf 3342709) (lf 117108257235091) (lf 117108257235091)) (node (lf 1466419) (lf 1135001672419213340) (lf 1466419) (lf 1466419)) (node (lf 974937) (lf 122609506680912) (lf 974937) (lf 974937)) (node (lf 13577312604388730732592) (lf 127554489745446) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10551960965571011592206) (lf 756694358199435294) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 855787295240175770) (lf 9298113863140357341214) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6510321693) (lf 12617580552) (lf 6510321693) (lf 6510321693)) (node (lf 8523833451) (lf 8781713142954398154832) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 4630683653) (lf 3440927) (lf 4630683653) (lf 4630683653)) (node (lf 97318121824393) (lf 1144027568137027662) (lf 97318121824393) (lf 97318121824393)) (node (lf 1646665) (lf 8855446067257749012544) (lf 1646665) (lf 1646665)) (node (lf 7449927719) (lf 936852086518841364) (lf 7449927719) (lf 7449927719))) (node (node (lf 3020005387) (lf 3490133) (lf 3020005387) (lf 3020005387)) (node (lf 8707709976289488437388) (lf 7822284261949826400280) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100949364644900102929465358) (lf 14161182740) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906726061) (lf 882809991307231294) (lf 15906726061) (lf 15906726061))) (node (node (lf 10671562903) (lf 3473791) (lf 10671562903) (lf 10671562903)) (node (lf 12416491669) (lf 1008919572671741980) (lf 12416491669) (lf 12416491669)) (node (lf 1827015) (lf 15839420524) (lf 1827015) (lf 1827015)) (node (lf 7852679219) (lf 1044938479454978096) (lf 7852679219) (lf 7852679219))) (node (node (lf 123705863954585) (lf 1134993975837745182) (lf 123705863954585) (lf 123705863954585)) (node (lf 8523358271) (lf 7379562412976084877352) (lf 8523358271) (lf 8523358271)) (node (lf 2089183) (lf 801728703997820940) (lf 2089183) (lf 2089183)) (lf 1711436585663037532))) (node (node (node (lf 4765048839) (lf 3195179) (lf 4765048839) (lf 4765048839)) (node (lf 8560118009301034123428) (lf 1144037459110920259) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912455598217) (lf 8855392031758801862734) (lf 114912455598217) (lf 114912455598217)) (node (lf 13282160193960349040712) (lf 792724804620124198) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 13892837519) (lf 3514795) (lf 13892837519) (lf 13892837519)) (node (lf 16040419471) (lf 9371900836136794882072) (lf 16040419471) (lf 16040419471)) (node (lf 62128917192777) (lf 1062965521542905892) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826572574799) (lf 846773497975144484) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 101715094462601) (lf 1008895936929988632) (lf 101715094462601) (lf 101715094462601)) (node (lf 7986470969) (lf 7600815249972386922526) (lf 7986470969) (lf 7986470969)) (node (lf 1777877) (lf 8559955857719852957704) (lf 1777877) (lf 1777877)) (node (lf 16980549861) (lf 130853695766576) (lf 16980549861) (lf 16980549861))) (node (node (lf 1466531) (lf 1080971124227833896) (lf 1466531) (lf 1466531)) (node (lf 1441187619047669808) (lf 9371900844932887904296) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 876645) (lf 96766418878476) (lf 876645) (lf 876645)) (lf 115457101795695841518534718))) (node (node (node (lf 2751668233) (lf 3424567) (lf 2751668233) (lf 2751668233)) (node (lf 1925291) (lf 954846689523630104) (lf 1925291) (lf 1925291)) (node (lf 1695947) (lf 9372081028500401651824) (lf 1695947) (lf 1695947)) (node (lf 16175145161) (lf 1098971778305130538) (lf 16175145161) (lf 16175145161))) (node (node (lf 1225023082331209736) (lf 3342701) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 7583703085) (lf 1144001175226662940) (lf 7583703085) (lf 7583703085)) (node (lf 679955) (lf 116011094655026) (lf 679955) (lf 679955)) (node (lf 16040911055) (lf 846770199574429734) (lf 16040911055) (lf 16040911055))) (node (node (lf 2080612379) (lf 107215269134364) (lf 2080612379) (lf 2080612379)) (node (lf 1581241) (lf 7822284265248361283614) (lf 1581241) (lf 1581241)) (node (lf 1007643) (lf 846767998537875464) (lf 1007643) (lf 1007643)) (node (lf 17114783987) (lf 1044949475376562256) (lf 17114783987) (lf 17114783987))) (node (node (lf 10847144904496058220550) (lf 1135014320024813612) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 869298094524989600) (lf 8855337969871575646252) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1925315) (lf 10738581518) (lf 1925315) (lf 1925315)) (lf 3293449))))) (node (node (node (node (node (lf 155655) (lf 3326221) (lf 155655) (lf 155655)) (node (lf 1384489) (lf 927847081589604387) (lf 1384489) (lf 1384489)) (node (lf 1630403) (lf 9298086849239174463532) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 7674638246268285353998) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 92919001325703) (lf 3440961) (lf 92919001325703) (lf 92919001325703)) (node (lf 24741897609229) (lf 6198817661073102192664) (lf 24741897609229) (lf 24741897609229)) (node (lf 15906513099) (lf 950350789967396872) (lf 15906513099) (lf 15906513099)) (node (lf 1925227) (lf 882802294725836848) (lf 1925227) (lf 1925227))) (node (node (lf 12013707411) (lf 3375473) (lf 12013707411) (lf 12013707411)) (node (lf 11216124835161333661736) (lf 954855485616750620) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1744981) (lf 1098994319501459506) (lf 1744981) (lf 1744981)) (node (lf 62129856946257) (lf 846774597621006374) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10671579283) (lf 116559171977244) (lf 10671579283) (lf 10671579283)) (node (lf 12953526441) (lf 7600959365160463040542) (lf 12953526441) (lf 12953526441)) (node (lf 1810587) (lf 7674638242969750470664) (lf 1810587) (lf 1810587)) (node (lf 135256306680024) (lf 1071984267280367720) (lf 135256306680024) (lf 135256306680024)))) (node (node (node (lf 1597587) (lf 3424537) (lf 1597587) (lf 1597587)) (node (lf 57727112224777) (lf 954873085252239432) (lf 57727112224777) (lf 57727112224777)) (node (lf 6912860231) (lf 9298059838636526469184) (lf 6912860231) (lf 6912860231)) (node (lf 16443613413) (lf 828750302298963988) (lf 16443613413) (lf 16443613413))) (node (node (lf 2885804043) (lf 3457353) (lf 2885804043) (lf 2885804043)) (node (lf 130304812884139) (lf 9371702677753190219800) (lf 130304812884139) (lf 130304812884139)) (node (lf 990906280788394124) (lf 122606285127700) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 68726792478765) (lf 1062950677867495480) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 14295408773) (lf 3375485) (lf 14295408773) (lf 14295408773)) (node (lf 12416606373) (lf 1008911876090232860) (lf 12416606373) (lf 12416606373)) (node (lf 581655) (lf 134154580099188) (lf 581655) (lf 581655)) (node (lf 132507192074417) (lf 1044938479052324906) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 88521357615255) (lf 878307491057238046) (lf 88521357615255) (lf 88521357615255)) (node (lf 1126004372394033306) (lf 9298239963929923944478) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1843421) (lf 134149546344456) (lf 1843421) (lf 1843421)) (node (lf 17114816755) (lf 130857453863016) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 13221568645) (lf 3195173) (lf 13221568645) (lf 13221568645)) (node (lf 101716705222821) (lf 1135023667417153620) (lf 101716705222821) (lf 101716705222821)) (node (lf 48933166948361) (lf 9372081002112122585152) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638257863) (lf 765702107344224292) (lf 15638257863) (lf 15638257863))) (node (node (lf 11610988677) (lf 3473751) (lf 11610988677) (lf 11610988677)) (node (lf 12819243175) (lf 7822320290746845429784) (lf 12819243175) (lf 12819243175)) (node (lf 8781650092566125297862) (lf 114359947386960) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104396091565) (lf 13959954512) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1253401) (lf 107212584484888) (lf 1253401) (lf 1253401)) (node (lf 16443023509) (lf 1080980466318344220) (lf 16443023509) (lf 16443023509)) (node (lf 2023575) (lf 720652915320127496) (lf 2023575) (lf 2023575)) (node (lf 9224480056519836713138) (lf 7674728336952530599984) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1008911880453079192) (lf 1144003926154002462) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 17114341567) (lf 9298023796645367906344) (lf 17114341567) (lf 17114341567)) (node (lf 1585320401457348696) (lf 1062937482385784844) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 1139548161054703836))) (node (node (node (lf 10134610055) (lf 3391789) (lf 10134610055) (lf 10134610055)) (node (lf 1342096881098178570) (lf 1135039060579942512) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 128107132035209) (lf 9372026966613175435342) (lf 128107132035209) (lf 128107132035209)) (node (lf 13282160193960214593576) (lf 1044926383753330726) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 3288457225) (lf 3309923) (lf 3288457225) (lf 3288457225)) (node (lf 855780697633505422) (lf 9372026936926361485336) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 15101206735) (lf 950360687585460262) (lf 15101206735) (lf 15101206735)) (node (lf 140203907735787) (lf 101166076067876) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 101715631349897) (lf 1080971123154092056) (lf 101715631349897) (lf 101715631349897)) (node (lf 11437512784544570687510) (lf 9371702681051725103134) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 1777865) (lf 792721504474628104) (lf 1777865) (lf 1777865)) (node (lf 2007253) (lf 1071960077756121144) (lf 2007253) (lf 2007253))) (node (node (lf 10773348923200854310916) (lf 864785690951942188) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 106115691421857) (lf 9372026945722454507560) (lf 106115691421857) (lf 106115691421857)) (node (lf 942147) (lf 1044938477039058956) (lf 942147) (lf 942147)) (lf 1148553160883421374)))) (node (node (node (node (lf 1138821) (lf 3457297) (lf 1138821) (lf 1138821)) (node (lf 57727112241189) (lf 954868685058244672) (lf 57727112241189) (lf 57727112241189)) (node (lf 46734143692805) (lf 9298113870836938735660) (lf 46734143692805) (lf 46734143692805)) (node (lf 7047258181) (lf 882808890587643918) (lf 7047258181) (lf 7047258181))) (node (node (lf 110511187370117) (lf 3547567) (lf 110511187370117) (lf 110511187370117)) (node (lf 59926672416805) (lf 7600770210677578252312) (lf 59926672416805) (lf 59926672416805)) (node (lf 15906463885) (lf 950367282642059272) (lf 15906463885) (lf 15906463885)) (node (lf 7449960523) (lf 1098975076840013872) (lf 7449960523) (lf 7449960523))) (node (node (lf 15944596496389) (lf 3482023) (lf 15944596496389) (lf 15944596496389)) (node (lf 12953460905) (lf 1144006672784883740) (lf 12953460905) (lf 12953460905)) (node (lf 102762974726248130400632852) (lf 1044951124375568440) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856716849) (lf 882808892198256678) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1269899) (lf 123158389325852) (lf 1269899) (lf 1269899)) (node (lf 12819341483) (lf 9371846796239801221150) (lf 12819341483) (lf 12819341483)) (node (lf 2056395) (lf 101164197019656) (lf 2056395) (lf 2056395)) (node (lf 135255501242552) (lf 15973449838) (lf 135255501242552) (lf 135255501242552)))) (node (node (node (lf 1409359877) (lf 3391773) (lf 1409359877) (lf 1409359877)) (node (lf 57728185999369) (lf 1135017070347386952) (lf 57728185999369) (lf 57728185999369)) (node (lf 13893181639) (lf 8855365002464456196160) (lf 13893181639) (lf 13893181639)) (node (lf 16443547813) (lf 1071944682177413140) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476770955) (lf 3359055) (lf 11476770955) (lf 11476770955)) (node (lf 130304007577741) (lf 7822194189957278826520) (lf 130304007577741) (lf 130304007577741)) (node (lf 1062970472298741900) (lf 950360686377500692) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 13429788193594314408036) (lf 104466222415934) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 2080579607) (lf 3473789) (lf 2080579607) (lf 2080579607)) (node (lf 16443220147) (lf 927851479636181020) (lf 16443220147) (lf 16443220147)) (node (lf 1827033) (lf 1827004) (lf 1827033) (lf 1827033)) (node (lf 132506789224625) (lf 846774598292095024) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 105014166282383) (lf 954870333990141982) (lf 105014166282383) (lf 105014166282383)) (node (lf 1548461) (lf 7379472340983537303592) (lf 1548461) (lf 1548461)) (node (lf 2072797) (lf 78074720927756) (lf 2072797) (lf 2072797)) (lf 2056427))) (node (node (node (lf 11074183301) (lf 3162407) (lf 11074183301) (lf 11074183301)) (node (lf 128105521160357) (lf 1080987066810892384) (lf 128105521160357) (lf 128105521160357)) (node (lf 99135164195684672269221896) (lf 9371900862525073948744) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040911015) (lf 103365100175396) (lf 16040911015) (lf 16040911015))) (node (node (lf 5301723143) (lf 3440987) (lf 5301723143) (lf 5301723143)) (node (lf 16040583345) (lf 7822347312344609701912) (lf 16040583345) (lf 16040583345)) (node (lf 1712209) (lf 950357388916310052) (lf 1712209) (lf 1712209)) (node (lf 15906676909) (lf 6494001601647080685604) (lf 15906676909) (lf 15906676909))) (node (node (lf 10330573028832560988180) (lf 864774695634100248) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1098979476094877844) (lf 1135030259721961500) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 5973385289) (lf 720654014831771656) (lf 5973385289) (lf 5973385289)) (node (lf 1675407238955417700) (lf 8781587024572645507120) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 303139) (lf 878296496611885096) (lf 303139) (lf 303139)) (node (lf 1564831) (lf 9371846801737359360040) (lf 1564831) (lf 1564831)) (node (lf 123709622460577) (lf 846766899294666764) (lf 123709622460577) (lf 123709622460577)) (lf 9335178535360133824700))) (node (node (node (lf 13356032135) (lf 3244337) (lf 13356032135) (lf 13356032135)) (node (lf 1342130965958639626) (lf 1144052856904466556) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 8560226109437932765320) (lf 9371954912317672259668) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257865) (lf 792727003643379754) (lf 15638257865) (lf 15638257865))) (node (node (lf 5435924489) (lf 3228009) (lf 5435924489) (lf 5435924489)) (node (lf 1071961176731336846) (lf 864777994168942620) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 15101206729) (lf 14161330214) (lf 15101206729) (lf 15101206729)) (node (lf 16175194343) (lf 1044938478649671716) (lf 16175194343) (lf 16175194343))) (node (node (lf 6789122479188201341064) (lf 1143997876692082712) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1515577) (lf 7822194193255813709854) (lf 1515577) (lf 1515577)) (node (lf 1007709) (lf 936836692550746120) (lf 1007709) (lf 1007709)) (node (lf 2023543) (lf 882809993186279486) (lf 2023543) (lf 2023543))) (node (node (lf 15369314469) (lf 954857689941966892) (lf 15369314469) (lf 15369314469)) (node (lf 106115557105825) (lf 7822284272944942678060) (lf 106115557105825) (lf 106115557105825)) (node (lf 1925349) (lf 130851279847436) (lf 1925349) (lf 1925349)) (lf 3252619)))) (node (node (node (node (lf 1138823) (lf 3391763) (lf 1138823) (lf 1138823)) (node (lf 31338833174537) (lf 1080969471201902627) (lf 31338833174537) (lf 31338833174537)) (node (lf 14295834821) (lf 9371954890327439704108) (lf 14295834821) (lf 14295834821)) (node (lf 7315693605) (lf 1071960074937548814) (lf 7315693605) (lf 7315693605))) (node (node (lf 900803497552822404) (lf 3260741) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11068532859376786292748) (lf 9297870665461944008728) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 15906611409) (lf 116011094343692) (lf 15906611409) (lf 15906611409)) (node (lf 15906726091) (lf 855781796473192498) (lf 15906726091) (lf 15906726091))) (node (node (lf 10182981044251920580612) (lf 3506547) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 132504104607917) (lf 954857684640038940) (lf 132504104607917) (lf 132504104607917)) (node (lf 9003002018649834406036) (lf 116011228954686) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129454063665) (lf 12617826342) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1279072873654468620) (lf 138551552344092) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 16845889707) (lf 9371873817837565493278) (lf 16845889707) (lf 16845889707)) (node (lf 1810525) (lf 1044938476770623496) (lf 1810525) (lf 1810525)) (node (lf 8389615731) (lf 8707908152260916215888) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 2483134469) (lf 3522845) (lf 2483134469) (lf 2483134469)) (node (lf 92919941079177) (lf 1008919579315667022) (lf 92919941079177) (lf 92919941079177)) (node (lf 13893165191) (lf 8855392024062220468288) (lf 13893165191) (lf 13893165191)) (node (lf 7449944167) (lf 846774596413046804) (lf 7449944167) (lf 7449944167))) (node (node (lf 7453250302387237781643) (lf 3375445) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8707709976289488486564) (lf 9371720692151699734552) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 61028197523471) (lf 1044951121959649300) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507057873069) (lf 129754989854828) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 253975) (lf 3383707) (lf 253975) (lf 253975)) (node (lf 12685090981) (lf 1135017065582231580) (lf 12685090981) (lf 12685090981)) (node (lf 1728711) (lf 1099005866588143720) (lf 1728711) (lf 1728711)) (node (lf 1085498367919390896) (lf 855787295105073200) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 8191210140627843072142) (lf 1080953531370700830) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 16980091053) (lf 8855211866882985787432) (lf 16980091053) (lf 16980091053)) (node (lf 778271) (lf 747685508469276684) (lf 778271) (lf 778271)) (lf 1711436586065756268))) (node (node (node (lf 1006706695) (lf 3326247) (lf 1006706695) (lf 1006706695)) (node (lf 128104984289417) (lf 1135030264486920288) (lf 128104984289417) (lf 128104984289417)) (node (lf 114912455614601) (lf 9372026963314640552008) (lf 114912455614601) (lf 114912455614601)) (node (lf 1908841) (lf 1071946882005975076) (lf 1908841) (lf 1908841))) (node (node (lf 13892706443) (lf 3440993) (lf 13892706443) (lf 13892706443)) (node (lf 16040419495) (lf 8265096191712208519192) (lf 16040419495) (lf 16040419495)) (node (lf 62128917192783) (lf 950363985986175012) (lf 62128917192783) (lf 62128917192783)) (node (lf 69826572574827) (lf 91270471270436) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 84122774184073) (lf 900827138058944536) (lf 84122774184073) (lf 84122774184073)) (node (lf 3825623079) (lf 1144052852273938460) (lf 3825623079) (lf 3825623079)) (node (lf 5973286937) (lf 78074452492296) (lf 5973286937) (lf 5973286937)) (node (lf 16443662549) (lf 127555160834096) (lf 16443662549) (lf 16443662549))) (node (node (lf 1351843) (lf 927848736896958504) (lf 1351843) (lf 1351843)) (node (lf 1581121) (lf 8265096200508301541416) (lf 1581121) (lf 1581121)) (node (lf 1013431976714698912) (lf 846773496364531724) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 14093884496544902398014))) (node (node (node (lf 2751537159) (lf 3277107) (lf 2751537159) (lf 2751537159)) (node (lf 11611234443) (lf 864774695634042904) (lf 11611234443) (lf 11611234443)) (node (lf 1663051) (lf 9298240000213807661152) (lf 1663051) (lf 1663051)) (node (lf 15638241481) (lf 882798996190953514) (lf 15638241481) (lf 15638241481))) (node (node (lf 1225023080049508360) (lf 3195245) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 3288703017) (lf 1008893184392282140) (lf 3288703017) (lf 3288703017)) (node (lf 1080987069898670280) (lf 950373882396278832) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 17114718443) (lf 8560226089090658467876) (lf 17114718443) (lf 17114718443))) (node (node (lf 7969822190145161576584) (lf 94568939094044) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 35737953443865) (lf 9371720695450234617886) (lf 35737953443865) (lf 35737953443865)) (node (lf 679963) (lf 846766899026231304) (lf 679963) (lf 679963)) (node (lf 2023667) (lf 1044942878306795588) (lf 2023667) (lf 2023667))) (node (node (lf 15369281669) (lf 1008900880973979692) (lf 15369281669) (lf 15369281669)) (node (lf 869299194305118368) (lf 9371810775139363586092) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1925351) (lf 765699907113009166) (lf 1925351) (lf 1925351)) (lf 3350935)))) (node (node (node (node (lf 1204363) (lf 3277077) (lf 1204363) (lf 1204363)) (node (lf 26940786647049) (lf 1135012670153392192) (lf 26940786647049) (lf 26940786647049)) (node (lf 14295801989) (lf 7600959383852160712768) (lf 14295801989) (lf 14295801989)) (node (lf 15906709733) (lf 747685509006147604) (lf 15906709733) (lf 15906709733))) (node (node (lf 900812294652502148) (lf 3342663) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 130304007577771) (lf 7822176175558769311768) (lf 130304007577771) (lf 130304007577771)) (node (lf 14832672909) (lf 950357387439915022) (lf 14832672909) (lf 14832672909)) (node (lf 16040943787) (lf 1098976176351641650) (lf 16040943787) (lf 16040943787))) (node (node (lf 14295408787) (lf 3252619) (lf 14295408787) (lf 14295408787)) (node (lf 1378164161560985618) (lf 1144008871808172060) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 729111) (lf 127557510332520) (lf 729111) (lf 729111)) (node (lf 132507192107241) (lf 846773498377797674) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10551960982613777399830) (lf 878294296917508126) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1126004373065187498) (lf 9371900839435329765406) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 8389369941) (lf 104462731952136) (lf 8389369941) (lf 8389369941)) (node (lf 17114833147) (lf 129756331606096) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 4630814725) (lf 3473695) (lf 4630814725) (lf 4630814725)) (node (lf 128104984289447) (lf 1008922875703066708) (lf 128104984289447) (lf 128104984289447)) (node (lf 57729259987013) (lf 9298167925027583557696) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986798631) (lf 12617678868) (lf 7986798631) (lf 7986798631))) (node (node (lf 1946263557) (lf 3539285) (lf 1946263557) (lf 1946263557)) (node (lf 11879669927) (lf 8265006119719660945432) (lf 11879669927) (lf 11879669927)) (node (lf 100949364644900102929432590) (lf 116009483894820) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104396091621) (lf 936853186835775550) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10268893319) (lf 3506559) (lf 10268893319) (lf 10268893319)) (node (lf 16443187365) (lf 1080977167783411740) (lf 16443187365) (lf 16443187365)) (node (lf 2023647) (lf 1099009165123027054) (lf 2023647) (lf 2023647)) (node (lf 111830139851395719213236274) (lf 1062952877964492848) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 123708011454623) (lf 1134996726899245086) (lf 123708011454623) (lf 123708011454623)) (node (lf 69823350956063) (lf 7600923341861002149928) (lf 69823350956063) (lf 69823350956063)) (node (lf 1826975) (lf 828750301762093068) (lf 1826975) (lf 1826975)) (lf 139105067245805))) (node (node (node (lf 9597689991) (lf 3244331) (lf 9597689991) (lf 9597689991)) (node (lf 8560081976655523119240) (lf 1144037463741677664) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128107668906181) (lf 9298113889528636407886) (lf 128107668906181) (lf 128107668906181)) (node (lf 13282160193960349040680) (lf 801732003874881574) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 927828394254614662) (lf 3539297) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 12819161231) (lf 8855446045267516456984) (lf 12819161231) (lf 12819161231)) (node (lf 6510223433) (lf 1071972720797663268) (lf 6510223433) (lf 6510223433)) (node (lf 69826438324303) (lf 8560081973902582349860) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 88520954912905) (lf 1008913529116033048) (lf 88520954912905) (lf 88520954912905)) (node (lf 4228276263) (lf 7822176178857304195102) (lf 4228276263) (lf 4228276263)) (node (lf 14564368537) (lf 8781316786604770230280) (lf 14564368537) (lf 14564368537)) (node (lf 16980549845) (lf 12617924658) (lf 16980549845) (lf 16980549845))) (node (node (lf 1351717) (lf 1144006675268616232) (lf 1351717) (lf 1351717)) (node (lf 175926223028280) (lf 8855446054063609479208) (lf 175926223028280) (lf 175926223028280)) (node (lf 942181) (lf 846774595876175884) (lf 942181) (lf 942181)) (lf 140204578889967))) (node (node (node (lf 4899151881) (lf 3506487) (lf 4899151881) (lf 4899151881)) (node (lf 1417261) (lf 1008889885857382424) (lf 1417261) (lf 1417261)) (node (lf 1925323) (lf 950337595827666952) (lf 1925323) (lf 1925323)) (node (lf 16175145129) (lf 11409817642) (lf 16175145129) (lf 16175145129))) (node (node (lf 3422724115) (lf 3162479) (lf 3422724115) (lf 3422724115)) (node (lf 4362477609) (lf 774711497837576220) (lf 4362477609) (lf 4362477609)) (node (lf 1745107) (lf 950363986925699122) (lf 1745107) (lf 1745107)) (node (lf 17114718415) (lf 6789194543922755797030) (lf 17114718415) (lf 17114718415))) (node (node (lf 1946378259) (lf 109962102112284) (lf 1946378259) (lf 1946378259)) (node (lf 12416524441) (lf 8265006123018195828766) (lf 12416524441) (lf 12416524441)) (node (lf 104576584825608356753915930) (lf 91268592222216) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114783975) (lf 1062963873886077008) (lf 17114783975) (lf 17114783975))) (node (node (lf 11342766215) (lf 1144008874291871788) (lf 11342766215) (lf 11342766215)) (node (lf 1597507) (lf 9298059827641410191404) (lf 1597507) (lf 1597507)) (node (lf 1925283) (lf 846766899428884494) (lf 1925283) (lf 1925283)) (lf 3326217))))))
set_option maxRecDepth 524288 in
private def p35306 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f841dc90e721c243ae41c893721d3220c1f047f78c86187c3fb50e7860a1bcc5db50e18b6e43840d150e58ef215ac84090e387061e2a86ec51f0b8d42068408bbb0f564372870c5bd01a22ec41e890df8dfe1fa286ed08117761de42de87e321020f445dd50db8eae1d8c86cc6f70df6181a86bc7590eca181a841c6f30fc11bae08884f921051b9e37386eb0c0d43562d88fb511a624dc41c8fb2a1a715ac0b950898b6a4222868c93711a542ce3b7878ea113171c4698937107224d484450ab8b6a42aa849c5a32151422e2d1908aa11f16e4859508d8aa213e48495081a11a2d648408bad0ece2ecc8478afea19f3ed4866c3df2197236c46e888aa193159c33e878ea18f0f0c1fb5081a11a2d643b38bb30e9242048468b590ece2ecc3b0909b1771431646990c3926e24d2860c67d0e75426e3ca8fb511a624dc49a90b8a1032ed42dc9080a13303840c9508d8ece2ecc27c8749213642345d681bf03762ed454d8aff0b3215340889098a17f1e9485ec5af0d8a1f32846d09b0ece2ecc27c8749217a2ed40de8a9b15fe15442d081110a1e22f446e893120b2423285ec76717663ed44698937126a1d845dc90b78f2a429e2da8775077a1f5a84dd08d0ece2ecc8538749216e16fc85d8bad031606d484d83f707f20cac161839ca1770ef476250b7878a42da85cc5b50eea0f043eb50b7a1522eb2845c3bf2115426e84d8767176542d62aa85c6a16715742d285d4a1631f5c857c935126e220c1ef50ad877e16dc855c59b20b2425c494851d125623542e350a98eea0ef484b50a78b3e16645dc8bb5214b16e483750a3885e11ca850c92b1251427e46a8fb4a1032bfc84f85630b4213e40be90810a1e153c7e48baea13f158c0888a9b038242762d385d4a0ff042c0888a9b0ad60e2483f48bb924222ea84dc3a9175a417c5dd8aff077a426a847c3bf211d426e2d087490eea425c84650998a1e3f6c7da50978b6a1e5482c87d7212b24a44958938a127143c0a79091917224ac412508f8b421d240be908b211b1d845dc508b8b6a1e5482c8929125620ec49c9089833e14a43eb5087907224dc46985c6a10b1eac3bc85bd078e1f8a837c56320dd420e2879081917624844188194a0ff06ec09e8172a0fb1ee42e38fd79fae24a283dc7790b7a19a430387a90dce1f8283cc4ff0ec61a74303507786de419c57f50758e921ee23aec7550eba181a839c8dd108141c6495882ea0df16a42ea506b975a419c366836f06e620e454d893720d641bc085812520aa16845d9506f8ad605cc836c5470f1541ae49387490ece1d845d98bb90b42417c82c8bbaa0d301cc07d506787761b34832c3df20c720e4830c9371105417e3d5905d87a2416e2de87790fc541663ca87b8a0af15ac1d88bb90b4605cc0859055079e2d6282ac17d0d9a414e0ca9051907224dc416504f827a3eea7f7c5b91fdd41363bc904b8ece15743c541e3807e078a329c5ab082e1452328c6530ca21522037c1d90ca601ba824c0af0191411e2a38174a08b15ac3bc878ca0871a44135406780ce1522135c0a704d541062d28516a07f159c341878c882b100420a503da002211244cc8d1113140ee4278844a073123c2518594a06f127c2ca5035886600a2819c0a50185104e20085090825247631086848fef1c7c342406f80de08123c8c7f712391e263c485330f2123be48f88eea0631a4c369502f831e0634014502d87860e72815c85f0fde3fb23f5c7eb001540a60c683a0a04f18ac36950258c6e408e386865ea043247c47c501f880218642848414a03b1274245859490e7248c439501b82a21fe63fc882a8fa3163c25547c98f9216143e8501980de152280bc6430d09405644b891b9206246a809c73d0fe3225c3f8891b0ea1404634681d32021216e42d8923112123f63fb88fc909f248c4275011814a3fcc136485391ea1ac23f7c7ef10a523a62f587f711d11316203806b098a193421d500f8d1a09a234bc6950d2e1652806c307109e248c435500b91d6197a804c85110bb249442e48778fe221da803c31106262eb2802d0011001400e20280530c621082800c92310b512be29a878c895312bc2c184a89fff030c47d880591a220127fec8031ff7247c44a4ff983ae014c31881f89fef23e4424c91f10913fd630b803b03cd23963f788e50bd53fce3588ff190b6248c47a4fef8b4a15642e94fed83a6016c0fe4feb926e20e27f4c52b107a24844624fe780b218e40fe48a7921e229a7f2c5b909ce11f4264445f815e0a74064445588be11542a44fe38d3a1c027f0c7af0f5a181a7efcfbf037211d60c4802888df11d4298846e8d3b1a7434d85949fbb15a40ba4fdb91aa199e49588b88ccb199c2ed86649fb3062405b4fd7925623527eac48309993f4e0e08aee8a4714a429187d69fa316ec217847d09ca13227e7c7a504e20ecc1d14fcd885e16e427584c89f971eac3f24fc98b7213bc2d385d09f8f11f42524fc585ba0e8a7e1c839126e208a1cfc7d702f3210446e893e82df05e429a816e873b0e7c2c9839c9f8318dc34886e49f7f05040c381b89f7b1ae436586068d9b16dc0be8fb88d771aec36686069f77062c0d94fb987763eca7dbc70b0e0e3e127dac5b10a9a16642e34fb3826e067a7d8c5b109c615542e54faf8aaa170a7d6c0ad016216527d5c1cf03c5) (ReplayFast.packedGroup 6 0x45ee2be856f032945e60a79177a24e221a8b0c4ff22c1144e27f85128ca713fc32951758de61f92486c90f121941b629a906ca2e71e948b8c5af0d8a1f1a8b3c77b0cd21e1a8b2c133225502d605a905d8f4a4172898c7a507a6416a4d0c88707c902d605a8b7717ee210460b89a1156e0ddc2d881330ec20f3c8b485350a7644ac0858111226230424d0c84117ee0bfc09e818b0b7e16742d88371079e06e406e9165181102d605a9167108226845b8516f82f606524d0c5b506e20ef44d090cd151126862ce856b13422dcc18083e31116237446d8fb50b862dbc5b5916d89fe1d7c2d68512934315ac4d189a122d70e0c3b091638f92458c3c55167879e459a8b4c5bf039a3eea8b3c3bd1ee5459626c915d0b9121ee43d89372231457e2a89006975b13fc2d68bac816b21045b4915f079e02d41ba8aa8816b1e940c583a30b7e04f40dc80b50ad60e841b789e513d21d8419080d9005204840ba804506a5458e35f86b32249457e1e7818b10822fc42df859d0b6a457c55481330aaa07340da807d01ba05445f6882709b2248446b8faea2c31d84898515f8eea1e940c583a1063a21042df859d0b6a04f40dc80cb01ba2fb426c85c911a624dc43d88af22c20da429384bf0dba457a8b0c59d0b6a13642e488df111e204c46d88dd122245648b090bd17e61b7438d51618606457e85e8bf2a2bb236c46e888b07c9456e17f83e4a2b3032c10d821501f6136406e8beca2af04440ca50658b6e41928aac4ff17590e7e2da839ea16316d48585153824e047c014515188fa16528a7c59109592ed62d8859b0f2a2ed28a6c839126a067c2be87d6a29720d446e8930873f0e7c0cf51498b0a161c1d05147833e451683183e2a28741841f0513f8216065289bc93710f544ce37b9116a2471094460c937118214aa88bc77d0efe181a870c57d21712236447888ca18b24f4459c90f1165420603f8150a0ff1dac2d687caa0df0c141f250078222053a5ddc5b70782448a5dcc47d098d2ed63eb90c50b8d2ec62df83d31f752eb609285168b87154c26e85c296b319243424aff89be273603f8da0908343845dd85b515fe2eb489b89cd176a06fc5ac817d07823ecc42088dd127e2ec45dc8bb78f2a42e25d9c5a709e617425d8d081175a2ebe2d78a9b875a445a4e7c133029927362e0913722660714840906f0f12195c57f859d22662a6c5d683d721c22eec2da89cd139e16fc85a88d311ae24dc4908935114a209c5d7878b0a8e1dbc3228777227e2ee43ca87d70faa0ee436a818b0372037406c8bb1040a1b745db8675200e181c13e82e8975f2eb48998a9b0aaa2bfc2ae856717662ebc83f807f09be11448a0c527029944fe83785470b7e0f140c583ad0f4a06e41fa82c3074544de89b8bb5227b16e42b1909ca26f44cc54d913716b204bc57f817d21c22eec2da859d216a234c49b88390782067a89cc07f029944de5d6913720de42043c58535226b16fc89a513395fe43845dd85b522722d641e0817d22662ee4891c79522463eca89dc55309be171289cd08120de15ac3c58bad037644de29f8547226b0f147dd51318b5a145a887c937126a429a86ec0dd037141ae2ce90b4a0af220c445893711ba20e446d90dd033d410627f90409ed742d409788df033e210e4478842975b2eb457f8f6b15360dcc833906b16b13dae840906f1ed62ed42b1878b0eee1e24322905715fe2eb48708bbb037a2d64366884111ba24fc85c879522622ee27b5d057175a41bc8708bbb0b82443c54d81c7077a0dcc7b5510f95fe16745d6908120de1e248708bbb0b6a0ef48998bb90f2a429c49a893711a643fc2e38bb70aa6443a899d08120de15ac3c587770f121914898c3b1139a273c7de87c8a0d743845dd8bad077a41bc7b5c3cf1ed5415e57f8bad20de3ab48988bad1d76332c83790810ad641ac3c58b590a8e415c7dd513186e62a6a897c3b11d7544b61b3887d924221f2837c37d20dd44ae2ce8555216a053c894c8d7224f248441351258ef61ddc303512382f242e288fc92b12521eea837d06f176a2eb41b7911ea2431e54857511fa1c22eec84090af0f261e545dc85a9223b0ec43e5511b8b52445e3d287caa20b14ac4118937118141be57f8bad21c22eec1b783bd20de433454d506f975a41bc1b790810ad605841ef888b11ba236c7da9104a0ef220c445893711ba20e446d819f0ae2171a837cbad20de41da832d065033d41be8708bbb0b7e445c5da906f17721e545d6836f215f0ef485790a6a0c3418449a511991060f7288bcbad15fe444488b8a9aa22716fc889511786de43845dd9115877a4332889c3cf1f7543362da859d219944462df904f879e413a870d0e1210a2eb2887c67d175d43468688838a21b1ea43d38606a217140c3d38746a213187c3425107926e20e43665105a2062eca872c5bd21c9440e27f85ab0a2d440627f85168a27105c28950ff8b3616c444188d3124e0f842e487150f7543f630f86d2a1f702e40cb50f989fe144a83bd07716b143de46e88daa19b155486685c6a1eb04cc0a750f3832a43c68388824a0a705f40979053033d43be7e1814ea1db0ee41f0409f8b7a0f5437987e6813b0274006809ea1c31de48708b5921cf1eac2de83d50fc543961ea87e6a1c31eac870507b8cea41ea870d0e5153604bc3bc85bd0fc6)) (q (ReplayFast.packedGroup 6 0x3f262e3855d1f9145663a4878c9af7195c22949358b8e24a62ae8767024a440a46dc073081611b2447c78b0ef220e65dd8bf6904f16e42d384ef0ba5171e41385c7105f159c7e445c797de21045f885c715520444409c5b106ea45922e3c82717e216c405a8bf517de15342d185670b8e234c49b88391af62104417810b070624a446d8bf311be223c40981c90b7a042c4f289e9027a05d4047808909c6469406583d31fbd24a62b38173025604f45b4817d033a034406591a091b72fc42a68bf50b4616c42e388d5125624a44698937126a2fdc3ca90dd0f7122e60b9813d22b120be5f98bf10a9a2fd42d185b10b8e236c46e891111aa24ac45c882f11a624dc49a84f90a1e1d2486e83830ef21e3432b916116d2439436a84e306061c6a8b0c5a3239135ee5f880b517ea2fbc6bd8826a0431ac444ad021112935ee1c1867d0a9a168c2d885670b8e2354495892913ca27a43c4907b0e92471a67cc5470f1d209e5f780b517ea168c4208beb19f215ac2b18aa917e2044404185b1104d33e65f78d7b19f22ecc555cbf310820c6c1818aaa9147228c412814d0a4e13842284cf997de35ec05a8bf5176646d40de8b6902fa21045f5808117e60c0c18d81bd16d216e41c18bbb17ee1de43c7878b19f2362c310815922c146d65f7909d1af522960be8bba8a2f145c45250df917a24c284ec5b9213942d63a48788976716e45d94d7b97d62fc46bd8841010604442d880b517ea168c413d0b511ae24844138375029535ee05a8bf517d62fc45548d7b17e6168c2a791c511aa24ac46f888f1026235c49088a511b62374488882f11a624dc49a883909ba210432d85b121be43742de87790f5646d45b4817d026e067c1dc87e90dfe2fb421281950a1211328e4c17d032943765fa8bf117e616c45fb879521c6151c29f876f0fae1f541dc83c10dba2da45f6818b21b9437e05a8bf517d62fc45548d7b17e6168c2a791c511aa24ac46f888f1026235c49088a511b6237448888b911a624dc41c84dd1082196c2d884f90a1e042c1c191c90b7a1de486f81c9236b04f48da51cb8c4a1a1286fc7ab0b7a05bc0b98bb100e604ac5b4845102fa067c21283b921be2fb28e4cbf50b462fac2a78bf1238a23544958929238f41645fb4d7b9af6417c5fb4d7b97e2210405a8beb1552153c5fa85a30b62171c46f888f1026235c49088a511aa24ac49488d3126e24d43ca8d7b238e1d248ac836f0b6216fc09e818b09be02045dc865704561e3407d876f01961f5c1dc81b8a38f1e542d187b89af702d45fa879517e22fac2a785a30b62171c46f888f1026235c49088a511a624dc49a91c70e920e0c6bd9159a1362da26bdc5b117d6279442085bf027a062c26f80811772195c3c6876f0ef61f5c1dc81b90196456406c80fb040a08847688d7b008a02625dcc54f08a2108c29284250faa2fb436a84e91771471e05a8bf50f2a2fc42a785a320fb16c483e507b8ef20e0c3c5878f0eb241ea871c74921c541ae2d8906a976304f45d851c58b62171a8e1c54508e5470649589290f7146fe2db812f033d46f6268854aa0c31d843c547a3821644021eed06107b91e863d187a10c0d464649088a4915746443c4482b9056113c44788aa906f223c41b51bb82fa463a8dcc9370b6a24d43eb50838b7a420a43ac91f10e946de1b7878aa36b0c0c27185530102196c22880fb0e36108c21280cb0daa15245f6858909994226844851f0a3a0e7a8d9c76123630e0c3c4519b8abe466a286c4f90a1946b68bc83e49343268441351a38b72070c2ea516d822242328b1c08101f9441e1dd9106a2c315243238684a28f02046c55107a20e4462843c5b7228d401e8388884921716848ab454b884a114205ad11d0169145e490890a816b02d442091a30a2e421c5588377025e1b3441c89371046401c2a585570aa22fec8b68c0aa00f401c0a78c0b229b042c8a2c55d22c1421e28b90870a9a155455785ad02a52eb61dd919c8a2f02d48d1817d0b6e21042b5851713ea27e41d887610706458c60983711f720eec18091448a2f421c2a687610ad6145c8d68bad0ef2304228bd0870a9a210405a91a30a3e14743b0859d0ad605f42db83bf20ae453449b882d0a2e2eb460691af86e20c041f145178ec215ac8d685390a2e27c44f783b10706458a8d6c56b21c5421e05a9087234546ae0eb834aa3531e3c3238548a10f16740be9086a34f1de43c550878b6e421c7dc51a3816a05f42db87a517e216748d18aa9216a469c46951a3816a2fc40be87a50ad6468c8d3c93710723eca8d2c073060603ea8d1c59d105a234c7da8bef09fe1d7c28b4fb38b6e463c7d98bf70772416a8d0cfd117d9461e1a5918706991fce00588d10fe5467e1b883e2a33b16740be8f6b8b6e3daa8cdc76b1759466630f8606a32f04bc0a75195831e12042ca5193a20e234a8bac3d122e9464638f87c88a2f16b428b518f8b6e0f047d9518d845e35e228bc1950216145a8c5c4f90216143a8c4c8d5125620bc0cb5187809e07e205ad11d01694616838880a934324844d048bd91ba22f28c1c88f10252aae420809d1556362a8c0d127101922be49b88ae955701f40408aaaa2ff0104064517da2fa1c6a88ec5a902a71e943b0911c8297054c28f814aa09f16e40de904ea2fb430c48340b5876202d28bac5bd22e9) (q (ReplayFast.packedGroup 6 0x1d7c87c8493248f1e943e348a39552073458891f3245613bc5f584e717da10942d9855700fe13e4451876f026648ca451c1cd1622168455491f3245613bc5f584e717da10942ab807f247e173c5f984cf114644ac3b088290f0e229c923525380be025a926c0d1123d48fe9268beb039a48ac2738bed084a2aa42ab807f17ea173c2e68bf3099e020c9298bef0ece495c87c876f0ef2102c5fb844f0f2a1b7491f52578ece0e043c55253a49a2fac0e6922b09ce2fb421285b315522c448f98bf50b46155c03f85cf17e6020c27c925317ee1e5436e838111461dbc3ea9255927604cc44f48a38aae1e2c3c787490cae228c2875253838649463bc90e6a49f1eac3f1524da45613bc0e6524b916620fa8c5c749231549263ca87d4a48f195c228524588e2490e2a1878ea4830134210523f8faa430c450523d8092032291dc5790fa948e62be87d6a46f09ec1d152359fd6430c870d0e1231d14ae29588a708a148ce882814ca4631a243058661245f1ac446188eca45b0e6c2ca522b9f920732451c667114548a60c581b8a44f010c04b52258082129a911c83d1162247a905c3c1241642e2910c55d228a1d7c08590f9029a102c90fc527089d487600b8096a4371a8c38c47a38e921e8a90cc76f0ef22ed45fb52118e9248428e3caa906de471a90bc4250975485632f88c5918a23b2909c6270da54846205850aa41f11fc2ca520d8b524822905c93f20e6068a904c5630ba1481e097817d0339481637a84caa40716748e2817d11a63fac0ce52018cce23548e251ff8dba44c45fb51fd8a1a199c46a85c4a3f7050401451f98f2a1f5a8fbd17b0f71475e2b3868323ae11c28facaa9162247ce088907b17dd47c649687b8a3df195c3c650118aaa40428f6c6d523d711f426351e98ac617628f3c57b09753f6e2e28fdb0a1d47960a08108a3c70e0404151e1877206e28efc7f3118d10b621688c6a3bb42440a648198fd620628edc8d30b9547662ce91d2a3af150c3c64fb39f66463c3cf8bf6a39b1a0c3c4513b8f1a102c32b844ca2572aa41b790f4a0f716ac83b50798af21eea83bc55d02161d9c8805011a3a6235c89389ce9fdf121c2ca4fc98ac62aae2d385d081072c442e3855d1556020c2678fef17e2137c27184d917d6105c5f98bed0cfa13d6217846a81072104554807d162202d45fa85a30b8e020c7e484f517d6155c2d584f309d22fc45f691d3084a235c8c8844f0816404227ac07d09ea41da7e4caab10822aa403e8b110b8e2fcc18d83031f92359a041caab01053f267e9809c9557073483c84f316223f2455550799622171c49bc55d126d3f7e085910281072c442e38fef17e221045548fdf17d6020c05a8bf50b46415a83bcbf120af0dd48e350538b5640462ae876721f1403e02180470a293fd603285489fcf107487c4fdf9622171c7e9c7670a25248e33e8922926f16942e8492b8eea1f52492c7490d461ed2491c41708dd24863ab9078923f16cc8e649178ad641ea48ac5b12255243e2d89076920b16dc82946eb8b421baa481c5b120ad23fe2df8fde91ef0a2c80848f38b6244ea0f1c61d03c509ae0e8826a91cf185420a48e384363f9a470c1d3201d23760e78ff491a306f47e941a18b6e06822e5c5b10b950c7e0ea831e83fb07440fe426783a6099a136c1d304d909a60e9826884df074c1374411880210420f3c1cf03cd12ee2d984ba8a1f13e4287450b89f2142a2e4c5b10b911f5e2da87d6834b16dc0d2419d8b6e06720d1c5b703451f662da87d88fab16d43ea47dd8b6a1f72260c5b3098112fe2d984be897316cc25c44bd8b6612f20f2c1cf03c907860e781e0913b237444e481191ba204241ac8dd106922a646e88a88fdb247c3f6481d923e2072462c9251189224e49288929037249440d4847924a211a461c92511ed21a64878868901f243c407473f92421cfa44fc921113d21664908858915b24ac45647f592561fd2433c92b10cd220649b88c2820724dc081481591022052467c8811209233644088f29137220444d442d91a210b23fec8d10ff9207e481881e8bd7248c2f547eb92461faa465c92311fd1cfe48a873e9193245c39f45eb91c217aa463c8e70bd5231647185ea8aff233c2bf48c3919615fa456c8cd0afd14ae463852a913f2314295489d919214aa40bc8c30a5511ee456847a885b22742164815913e10b2081c81502051fd640b810280171fd400547ed8fda002a2e1c5b10b85475609b819f8b6e067a8e9c5550b8b16c42e245138ab616ac289510b827a06ca3edc5b50fb53ee62db8fb8a03f00f480f504383a6410a7e5c5bd1f953f562dd8fd48843101421047478a061d1a084c505021107e60eb81f8840b076410245d78b72175a2eac5b90ba9174e2dc85d28ba316e42e8451589fe145228cc4ff0a3113262dd84c88bb316e42ec443b880e10ea265c5bb0995131e2dd84c6899b16ec26647e98b7a1fa23f0c5bd0fc11f962de87e4836f16fc0db41b18b7e06c27ddc5bf1f7506ce2df81b2836b16fc0da47e38b7a1f8a3f3c5bd0fcd209e2b08826a0b71e7c82d477d8efa442a7dfc5bf1f7d474606b8028a39f159c33e878c837316fc0dc51cd833a15ec25d51c782663ebe2aa85b102a244a47d7501b8aaa406c7da51b588fa12aa80dd01b11bd46962b391a18cfa1e1a8b2c0410129) (ReplayFast.packedGroup 6 0x2fac5f680d1084a10fc2d480830aca174426790e3097e22d44218fb2907315945d945c7810610fc0de8b69162205f45fa8839126a1d9c2e34935887e171c2d280830aca44040b091a6911f04dc0ce45c7911e2fd449a8083087e2c442e381bd16d205f441c8083087e15944f289e90ef21e3c3388679221a1f8437b90d6911f020c5fa8935087e2c440de8b6902fa15944474935926a020a900d0f7238947fe05580c8a2df10bc263443f810610fc092916ea3ef41c485091f6a2df10fc041855f0ece440a8b0d0f70b9141de043813f2431402e3bb87469f8f14cc2a3817097e3151c0b94bef8b2212aa45cc56b0cfe0e2c3c7443f91722fc45f7843e99f348042874bf7884218a42554bef81062fbc1c18fb511aa199c5f785990216153428787491622171c5dcc67f0f11279e0dc845381a60364014443fa0ee2fac5f884df087e22e483b845317e1278e274847d2409114e5f78beb010615ac2298b69027a05cc49acb110716171a229c54d0b32171446988af1fd604dc76384e917da1094926443f917241dc5f58bf117de15347da88d72322137c21f80830ad6278c229840b0b5e1b1449a8bed084a11440398081108219fc1c58cf9243124d62748fc688a7114c49a80810cfe21024f1c0830cae46ca49ad1b3010510fe21f8bf490a717ac429443f97e241dc5f588b909be2fbc7da88d72322235433388d3218616642a680830ad6458449a82070cfe2c440e4813d243201cc043808d13c62fdc21f916e93c71de43c7443f8b7e137c7da88d72322234c86187030b621e545dc8795081a103c041813d0ad6137c7da88df2306234c86188d50b32153427c85b113ce27944f189e9087e0f3c47f80cb01ee02ec8e087490f1a1dbc46087d5027204d431b87eb201545be041856b0a16113c3a484230a4a10943c68bed0ef213a423e84c717ee1b549244935926a020a8b0c38301052ec60ff8070926b24d458848b9810615ac45c916117e241dc5f58bf317de16644f289e90b8623548388bb102162c442e3838b23922da409e8177010e010c93b80dd036206240828028a1c71b5436e8bf70f3e43763bc87e097632fcc5f785990b86234c7f580830ad62ec45b4813d070605ca5d8cfb302fa2c4245ccbf317e22fbc2cc907717d6170c46a866711a6430c8b0854d010615ac45c8b69027a2c442e3838b02e6042c2878bb121b922e65f8907717d62fcc8b08bf517de16642e188d311aa199c2a680830ad63fac9088b110b8e0e2c45c810b21c6143a45cc17d0a9a4844041856b02e622e40958bf723aa480c3d583b901a21fa437f8beca2c32fbc83b8beb17e215345f984dd0b32171446a866724de042c286808302aa057c58888d9121a41c446988af22c247245b491ff02160f3c06e916f037147fe5f88beb17e6137427b8bed1b4210948ff8449097e039c38d516197de2fc42cc907717d62fcc26e854d0b8a2354333926f0216143c041815502c62c4483888d321862fd486e812122c22da40c583d30372037406c927117d949be0418b110b8e49bc0e48087011a056493d89e513d249e493bcbf120ee2fac5f984dd17de15342cc85c511a622bc4f289e917da10948ff84bf019649da93dcb110b8e020c4f289e924de05640468087039249c45f6927981ba49de1e788fea4eb1dd48fc527197e22fcc5fa907717d613745f7854d0b32171446990c3115e27944f4842524e22fdc939c79512571b7449552718ef20f4c87288ff0daa032c25f526f9622171c041921924d704f40e452638cf2181a910c47d099948662b5838b02e948463bc921907822fda8fac54702ed476609e8176a257149c25d507797e22fbc58885c70106024c2cc854d07161a0c8e288d50cce1734085850f0a1a1d2420591d695531a8c5544d7b8af60672554c6570d061c741818840939f102c28645cfa18622bc3ca86dd0faa149425f45cda4223f72041c5cd227a173c5f789cf0b5a35ec5548bf10aaa2c44041867f0ebe157483b878924de44ac89491d8939f273c5fa51e380f603da4e7caa916222fc46bd855524d6476446b912723c62fac03f91f5139d47ce2a184cca3c72fc46bd926b23e535ee2e78bef1af616b45548b1117e22fcc27191d911ae15543af851317d601fc9104d7b95522fc45f984e317ea47cc5f5807f0b9e2fbc2d58b1123b223542ce85550aba478c6bd840b21f147ce5548b1117e2476446a85cf17de144c8f1c749214241c45888bf10b3a2aa48f991f68b9f2c44554811117e216742aa85cf24d6476446a866724c6143a2e7cb11155204445f8859d0aaa020c5f984e323b2235446b86672322449c8f1850f0e9247345f5807f2282195c2e7526f8106133c26f84d917d62fb4340841709e948868c89127244149b636a87d4913b16d40998775113a24fc3ea526b899e137c26c8beb17da10bc934c47d0dea131a933c4b9218a1f52807d00f04c5499609780d1029a471e89392229af72fc42e291c711ae1e248c88d7aa4c7020c3a492618cfe0e043c4525f884a034492f9222a3bb4774287525fa322114292ed191089d450622984510a124502908c5670a8a151c23892110f1948ae3af90f88b9b48ac0e684f30b99496e2938150a4b3163c256523f808e025a451c0cb0371173e5548551224e22ec89590b50a1d173691f922b039a173c2e688a317de)))) (q (q (ReplayFast.packedGroup 6 0x2e741e08c74a1bf437c82c5271814e099a8e4c3c3225b09c41d150f3a25a24ea84cc4e30b9142362ce91c888830eec09b890f07bd002e041800b088242323b4c7690f9142369438c0c97f723f43584aa98ef2027a220c00b08822aa494b8ab29553020c2208aa900164a5c5fd4c05a24e457a5fed0f302992fee0df8b7317f61d245fe8c190b522a6a5fecbfb0e9205f42b1837d234e2eec60d4bf3a372234a4f9c5af0d8a129248ac111122922f606e8fd088832aa40058083117a11049438ab288832fcc9438440939f159c33e846a8883304c1be81110b423ed446a86670a1e1d2428688d7224e234c2da84f902661dd44098915118205342208840917b020c93e8aa917e6002c04189cf117a04442d08fb511aa199c28787490266204c48a884106de2ee24e7d0851835110622089cf17f9002e5548083001627cc88e81bf16de05f4607908518072eec60849f38106002c4f98aa897f704bc0be8551022216848ee850f116e22fc7f58837213206724f9d11d13e527de08885a1078224124f9c1bf13e62a240be8ab5177649f24f9c1bf13e6154427c856313ee2dd43ca85a7105e17445b584e716da1b74212889c93ef1544088817d025e2eec8dd883d105e449c93c49f38aa204440df8563210a2ddc2d3882f0ba2300426784e700fe3024212926493d71fcc4f5492d80960322464c7610f11002e041800b118b1d845d748bda10a305a354c0dd0999002e9388aa90106002c5b78c0b155e41ac46990c3181e42140c583c518221e543ba87d50daa1b743548c02801749c4041800b15622ad45448fb511a6430c842818b078a2adc3ca87750faa1b5436e8aad0d5303740dc8545244110b626184f680eb2314331400ba4e22fcc554808300162dc460a813313ee27cc08885a109f22fcc842818b078a305c2da87950eea0df46028bfb0e92143c8ee88b7117622f403f80752186230449687d70faa1ed41aa86d90dae1b7435488c9085930165f9908c97f70dd4420813309f2301441188b7029a01fc4e78bfa980b1dd42da90c311821f5421186d50dba301493bc0dd244142361be87750f2a04cc0a7908d10461d2486187d50dba301406e906d0371002e04190850b42044483588d520e2002c0ca49eb8dae231a40ac5eb1121002e0c0817f0afa04442d0906b11aa199c28684010a1e1d2446b912711a6430c2d884f90266204c48a814d10820dbc01989cf00fe01d460089eb00161dd43ea88c10db21b7440a50278d32409a938caa9010649c45578c0b20d6234c7f590c30336421493b527195522fcc0419271156249fc55a52718106421494d812f0222305c48a836f24e14a7608885a120d6235483891c8a53705f45dd83c1233a3052938c12f0222168427c85b70336305c8ce906b122a204c1ae88d311aa235c42088c10cce449c287850d029a1d2422089cf24e14a6692584bea52f158c5d95295a5161f22949c3230c0d4a467da928fa46a234a946c06322c94a2e3958788a51310242ca4aa99552020c58d928786fa4a161d490d0a5070de4130526f878e47063798fcaa283020407d50d186260f0c1fa4da78b3217126cfd0d11f6905e60bc87da9553020c55481bf010629d4576882f162601fc1be9085163e0f041d483c31b3e0fd4187809c95532c6404191c115522fcc53a8b17162616647da84dd0266235c8c8912700fe2fb4937814d1082042c1da87610f120d4c32b82512282369a940c6790f11470658c8aa9238214d42998bf301062c5c58e8b131f6a237c8c188d7224e464446a90a111a613742cc84f914ea16c409981c525022c7c3ba88c1078a062c21281b901ba2c52940c07f079a1f8c3c985930372032c07d87b90f761c4c8a0527fa13649f68428ab6a4e32dac5ff909b1801470658e8b1717e62aa4589808306fa29d47da88d511ae449c8c888d3218613742cc897912ee020c03f8bed038a210493e8b1f0f2a1dd43ea83c503161b748e08b1501ba49c42a381b8a4fb1de48d383cd0f1e1f8c3b28671221949ee3f187e7234e1e3c3d487a70c8618843035279829a01fc5ff52718e9247bc8a04aa98ace2aa458c50e190fe21f4839905792764382554c08320ae49c458b84e31f6a236448683ad0ec22aa233dc08b012200a2339c6730cf6181a93bcc1121c22dba554c78915521f22938cb19162e29d42cc84e324df2fb41bc8840a49b1a4c3035057962e2c7482b8a74a48b231c44c8410a1c711f416884c69af703446bd84bca0af2c642cf808317e60df47da84e311aa235c33391270266491428590e308162c7c82b877906ea1e3c3418840a48b0ea4922505782a22fb40399057108149163a487890d06210403e8f8308ce3672908c27d07454816068819c939f01cc0a489cf23ad3cd646b912711a644dc099814f02a2042c0398f34a2570c3c1fa50e38f2a42842cf87b8a0af1a0c9224fb383f2192400682049e6b0d34130831d03f60da25fac21f1e692fce5f98aaf0aaa302a5f9c5510a9a2ac25f6c07d20ad2fae44d884c96d31f843f186d507722da425f45c782fa067a21fc43b0a91020e2e38083087e159484e4bb78312034c0d84b69916a210c0d04b11826e2edc3ba889f127527a6895819c93cb3eb40644935886e036c7f245c7887e020c2b28bb317e610fc2e385a9010615942e88b11037a2da40be882f09ce) (ReplayFast.packedGroup 6 0x447e442857d223d10e621c8654a7e7194410253f184924f7a9f7c081153d4fb603f8d74a303460407d50e1a1c20f041b353eb821607a41a953e983ae076c15a53e783d20ad29f2c30f07e54b666ba92d91d214f8e06884baa7c3017c04a53df8c5e0aac9c053dd8e921fd282bc83d20ad4f6e21b84cca7b309c417653d784e20ba21e3c3c71f954f562188654a7a707c415e53138d6e181a276c4ed26254f4618583f4a79f075c1a453cd83de0d4a851c56109d6428a9e5c2ff05f221029e4c30105f621029e3c2f907c941961df90650afa42c2604cb7701a230229e2c4070a021522084c321027604225f8c53317e1080e1018204a78704fc0384bb188662ec29e0c05f008202629dfc987131600a2989c6f522dd26fe4df89c300514c3e1e792bca5db0a4c98952a58b3a4b52905c1372415080e0ec8202a4af0a0c9874fdb80864bb23fac5991fb51cfe14092a489fb157492b44fb89fa1fd2081c4fd020511ee27d873e8807100c23d508b82fa422a9d9c5bd27654ef61da93aea5cb08f494651a78b4e4b920f1c563234d073e0e781e291cf00e447351fd8a9a16648fe5135827a44d29cdc55927351df6191877ca5971b7496587d8a1131e541df9088a77743ac0d053b98382423a89ac1bb22694ede268842509714ed60c585bf0f4a16bc2ca53b38a02101c2b587790a914ec61e5905aa75f1d843e44f998ab2169487c4f979f2e3d2c3848f98a75b09240fc53ab880a101c2b48470a5e74bcc79253a98fae4e9e294819e872b0e542ca49f3880a10244f953a5880a10242d786c50959273e2028407139d46262cc91891b4d4e8e1259382a7431d842b58383234d4e7e1d781e90695145e269854b0a2e1c729cec33307394e6e2d28514a7330ebc13881f30569498e33892628dd71544375469b8c861a6c30347bd85fa4e5a3dbc7b70ade1ef29cbc6ab0e314e569bd878c911f0344447539391a63fac447539181261a0c131528fa51e17229c7c56f0afa3daa9c6c62706a54e2e5e483c116b54e2637786e90c0d4e1e19883a0874b07740ed83a4a6331dd498c53858d42181a471c1d111c5348e81d81e499eb018c04a4cd59a4633d41478cd4a5d3012c97453838c4a4e0602581f8a6ff40f498f537d8e7a0c7a9bbd37719954dee312825126f301140fc535d848a4d729bbc3d726514dd607f873d26e72114439831ea6e3095c9b7c72f06354db6395831aa6af186c9ab427384e600a29b5c64f04094da60628028a6cf119c04c42038bf2080c01453658c9208129b1c06300be0baa9b0c84911b94d7e81e81e691ef185447b535d8c924d6e0318204a6b31a341365357806e079a9aac6890d614d4e25a8fc0a6a3010c04c534f8e1a0c1a9a6d03b26714d2e3389349840209729a3c55318414d162ce855325a94d0e02c9334a683029c13653218b7616fc0559320a67f1a44136533d8e1a4cee31b8660a673016c99a533780b607f299ac63d03f94cce1d783a2a6631af4303532f80b618e40fe532d8b92172c2b6851b09754cae3c7878b0cd2435a6d3c54d1b4d4ca62dc85bf03914c9e3ba854d17694c960fe86612647233442b532180be037a98fc03703c14c7681e826ca63715942ea5319826e0f04870836ca62f15ac3c7531580623eaa989c61726223fde7fb86b0a62300dc7d545db8bb61784358530f814a09b2986c42509a212ea97ac06102ae4bd2985c55d0b5a48aa376c6ed086a131a984c5ab08fa13a4360841d09494c1e2318623008e1082082c55309a21712059c105016600a2966c55325994c162a985caa607375c76e82931e7d4c0633c878ca5ff243446c52fd8026008406452fb8c5218b43e452f99e863bd41468deca5ef35c4733820d1ca54bd6021809a9c97392c72f820f1d354b8e9718ef4a5e73bb41438de4a5c34bcc9708dd50512373a970c28b25c14bce6f48ef1050e3ca2978c00d003204a2895c37922554bbe10782151db94bb60af8094a5d70114974c62b03f13f6e2a68fdaa5cf460c46f52e589ce1742971cded050e3cb2970c2931db14b7e7d6923ca5bb209423ad071032106667d68475019106460c8857103314b6e2b685c4a5b3039c6fe52d7809e014c28a52d5a51e4712969c3b923394b4633686ef0e714b3e2b984b8a59b166c2e245b7907e22cc41e85b701a2109444f857309754b2e2bc84b8a593030417e86ab052d4b1e0c581c4a58b16142c383a282f30f040bc91baa267080432a4653a0e646ea2adc55b0ca511d6024804d0a2906d60d981b7036a050c23a5117a22e1f9a3f2d10d0fc71f8c89987e4a543137c95052c38aaa4712960c8cd1099367e09b817d0782367c0cf52bf8b1e129295ec18b03694aee29a854508e14ae63ba8bb48367061c0a081b299f3166467c52b78eea0d9a95acbeb082147960c391e4a56709c41ce52b18f4a0e82957c58f0fc94ab636e87daa3f7050c8fd50ef822215440be90eea5570f240db51238b66448a295c5b3084a14aa8b6c5a1026645b28e4c3ab2391236e21188daa4cb109493252a99092200a951d2a325564aa478f52ab85020a346ea52a9850e375a951cedd25463b62953c281051e3ca2952c2891e7d4a8e1418dcea1df04bc87791bea54301fc7d7526580fe499294fc56f2389191e32386450a914a6e2cc850ea4ff074c14081e297e71dd45f985c4a4f3)) (q (ReplayFast.packedGroup 6 0x105208ac0ff02293c16106821f1e0954166ce84491ef53ea638687131f51540e1e194e4aa03234c36e94eaa9ff16749c9c17d27261722a7ec17d21a953ee83888d50b9153e697380f8816715ac1c4817702e6017c02180b2a9ef0f241fd4f51a9ee3d5c3858f50a9ef1c3c3868f9aa55704f40dd92aaa9eb182c31c844b0e221982a79c60f29c6238aa78c89310a153be129930382ce02526e7d3031b9d149e28f852708a13f160c587ab1f8a43929c3c341270d45562af9154a9db070400551b98f2a0efc0be90eb07c214a48dc54eb915e430ca1a54938ef61ddc303875d292553a634c86950745539e2b5878a9dcb08849884edb9db63b9410a8ed0a607539c981828d1bd1539e149828f1bad373e7788dcf260510fe328843e86d71dd41b554e586160eac1f954bf876e4eba4f4c8af1fd627a227ac4e509e9486e7e880cb060a486a28dc907122222bc87b85c90b9615b428d84b8a1471a0c04990a2a7ff137c9ff5435897e12f4292923a898313646bd88d3297e50d20d0c1a30342149c294857b0afa130486287dca9c721444498410a9c300b430594df88921042a44d4891846138461e4a9b8b5a1d7c54d54dd877a450c85b54db877604dca6cc17d21d5535e182915d213153562ce91c4a9a704444824523877e148aa68c0db27b5533e04784f68b9b056c0ac81550b99148e8618feb0a451b16278867d0d8a1cc26bdc8af1fd635eaa66c2ff2281532e459851b097d50d62e485cb0ada50d2a64c59b0b91492e26c91e7a3ce234c9254fe78ec615747f34bb181162ec294dc54d2535520e2a69482833313fc0cc50898b3642222dbc4d50b6d2c462da8b10a3bb15448ee49219242144aa19d433094d47ce8f987e6a98f11fc35054c58ebe144aa61c07329831a0c238526d8606196c07d84510196108c292926d0999490e2989242a9770c4ca47521b81f202e490d53e3826e526a925c0d109b252ec2e585710ada146c0d0924b27c550d628f9434a97f15c42e4543581a250d425e54bd8ef21bfca5b5427a84e237a291c1a1034615f4291530589be4c12a5dc4d90b92479c46954b9a3ce220a624c5530a9a312296dc6fd0999247e26c80d10aa623cc21288d325b622bc48f54b787a21f9a8dcd1b9110543fe86190fea96b0efc441888b121e430c87b929f0a4552ce1b7878c9b9f0a446e754b18ef61e3aa57d26304c52f2e03f8bcaa95b080413054aba2520532a54c7ad0f5e498c7f0877b0f19529e20484050959381e3ca87ba9b5b36b40768e06a94b1d2482c542da85a1d3a965c7db0a4a4b2a220c55506e611028dfc823224e3fac46b91bea94701cc8eb54a19fa20b448b753db88fa4f6a9e6c3792799525e03e9496a93f138c5f6549da1ee41cc8dfd2c30ae246fa1cfc555025e0f043ba92d5271e15c41cf549b8eea0e7aa4cc55d2205525e1ba8150a92b1d2c3a688c6a92719d43c451e7915e3fac06881a30342149c8f354918aaa503aa47c37d07e9523627190cb0b9551ee1bf947a8903120405b52898a024a22a45c4e30b95307e26c8c1ea913137c2718c24a90f166c82c53cf83ba4f3aa42c0891fb9132e23e84ca8f9f1b443e74fd79fae1eea40fc81f112d520e2cc850aa9031aac3dd547f8d563e32a3ec1ff278551ee0498fdca4d301cc0ba525d89d249a2376c4ff0b7611f427486ed24b945462dd91508a2b107c28a547988fa13b2a3bc4350ca951d62089473912623b26bdc0d11af5486e23e84e522de12ac36a921a9af735ec29384bea8e31aac17e871ca8df1bfc8b7546d810211428b7c47d09ca45ba9ffc07f01f54b6e41f8feb1166234c96d84baa613312c2ad8c60a4bb4c249ff49e981a227a2082c4d124ba0412a17c37f285d51ae9528b20a3eb14cc8fa5237a05e48dc01454698dba2c8aa33c1110a1d51961448e74a8c742c4a28d45107bd518617d83e0a8bf0a4c746545d911643dc982545b92060f82a2cc6310841515e4678856a40348044454e6d9aea39641068e6c8213046c0845455826e0eec0d1513fa27e4402a29c84703c95146442907122f54bfe97f871aa89f464c7da544d8226477aa25c1f1056951261099342a88f0bd4553544587b23a12a21c0cb1fa15106180871aa87f07740ed839ca87b229c46c543b85da1f8603482048dcf1f843be86e6a87318a431390f8a86f01240945435916a210c0ce54338c521b4aa18c1e904e20ebc15b45ff8bee1b4a035c5ff0da5019e03580669ed7166c7b5500780be00a20c6c3e1200e065a084c18d02112fde5fb84a6a85f0234090816ea10f0eec09b9086a85b17ac48c4fcd8b063f32a03c3af280d50ae30881e6a8530ebc75d5427911a0f82a12c30507c1508e1e89416a8430c7c2ef81e6a83f0be41f0541d8182065aa0dc2fb07c9506635587b6a82f0ebc95950eba1d6067a242c4850b294eee18280d12775174e27385d2a82b15942e9441d883a3e6292ed25d11ad504e30386b5282311fc13e86a0a81f166c8e2540d8daa4e5e17d9396a8172434497540986020f92a03c2712589501628780f9230622fa704c1e9057937766ee8d8b01c23822a01c1e901720ad2a00c56109d617429ffcfe10b2947061e891c0a083156482053fd8ac210bc275846ca7f707cc15b5035880e40d29fcc88707c54fde18480828d031a0439a428185023bd29fac0cb05cd) (q (ReplayFast.packedGroup 6 0xd0c73e86131bee3594710802f2b9239dca2c8507065a0cdc7388e7301fe1cf40a4811700de2082ae4ce7f1c8e39d41a18e7d0c261424ae495d3a0260cb473855c99cfe391c73a8343203e39f26fbce7f1c8e1a8c13f804526f639e430595c92b7639bcadc87131cea574c10382371cb618e432f88eb109e4cdc6fb55d384fe0d0c73e8ff91cee0cb41a08e711c421424809901eab9339fc723827f26f639e430580450d464eb4124862f0c6239f473b93252b8236e419683412b914c96a9080c893cb01840ae80948f8b083c31c805b26491f063e087c513c93e5631c805b1f292d6611f8b58aba318e402c8f94a6fb03fc9be55cf810a015c6fbd1ff1bed39fe1448e7eab9b39341448e72ab8357046e05465a8ca3adaae5c6391f2957267108e710a12404c47353ad808a4eb2ae3ce75050e393aae2d3230cc5570e42788e2aa9b18e4aa655c19d6e0a2c73a55bf887a025aadec8ef10bd56eeadd8291051639baaddce7b05063a32adccdbb1b8e0a146dc55b785fe467aadac3df110e449c87a4527910e46448938527210156ce22988feab631e4c83a545b82fa1674a2d54359ff21462459c309056920fe4218941107e22cc06886dd28692fae5f581ceab5f07340e4813d245156b61dd837321dd56ae8fd8548834b04dc3ba83c1034917a621284d5097d13ee20086190822224444b891b0e9e17a439e84fb0fd552d6a5a8da68463196c118545da8ba0f8aad4c7090e2634d29dbc17d21d60f842948883110a430c838917b0fad48ee91d93b68da3167406082f929f10ece2d786d10765569e088850c8f8f16b427f875f261640743e355a5877e4672927c779249d568e3118518a45b0e6491655958b42519a8f8c8bb0afa47c29f2c41708d545de8bb814a9057155c3b3959f21f2042c205882aa55f049caca51f3a55e47ca1bcc37927c9568605d87eb11221052acfc7672931561e0659586ab3b169c27384a6ab3716840888192ab331a0cabd55978ef240fa913d2f1244d565608f8452905720ac0a555938b4a13fc20e953722a23f943268fe0ab23454c880558f82fa4222ac6c56b070605d2ac5c76f29cd562609e9587879e48a22e3c17d077e065c4168feb2186171c29491f8ab0b1dec3bb86baa2c70bdc8b15583811a05d29ecc30b27b156063b39154a9f353e42e4527b87ca03ec1b79268a1db032c07190ed03710f2e1e583890ad649eaabfc0cb01e955f63a49486a7f3449c9fc557b8ace11caa6fc60f29bd55e60c587ab07a60e8aa86c63d0d22543229ec84f20023fb42f0826a88b314f429885450a6e191c12b84590d0955de12a86849f2b07f4991865e9b4b36947d384491f2955d62a1853107061e3aab9c5ab082e12923f4c3d501ba1fa42c78593099a15140dc55718276046ca99556fa5460ad4041556d88a60b640d9556ba7662892ab4c4930f91559e131826103da07fc91b55658ec24982ab1c0e10299558628984f6a237441c1de83e31106222c86190f7216e55843b0956316de3ed488d8b70aac70ef41f18883218642dcab091070ec2222c87b919b22362a248358b70a2370ec488d556196ea441c58e531d8d1a552c052931caabf00dcaaec68d014a030caadd00504d955660ee81db074d06962db81a4aaaf4f2c04182f705fa2f12a5cc3bb29713ff67fe80c2a54f04fc7fa45ff8bda17fa8eec45700ca10ea453c4250b66155c27c81110b4247740a68749104620a446088a70ede152c32b8786a167195c1b790b29f6f191432384551f1715742104ef19de23edc7be87051efd3bc67c08f870e223e2a39fcef1254e1cfc78f4ef19dba3bc41428ed8aaab15742d687a0aaa73da477a820b1e2d06260c481b0a93704dc0be949a8ed3088c10b8ed28d7f1afc3b455518b5e1b44923554f8b3a4152805c6071fc21d64191900aaa9b51cc331554b8c2e0a4c98855498aaa2ed2aa3c3a9078644aa2e9c5a70ba552062d19480aa8b16bc0a954bf838a0fda9dec56306fa16a41da93bd0ec2549c3d040b3816606da8b5c56b22d53f3e0c58fce8d8f1b1ca5f5543a4020f82aa0c8d3218642daa9fc38103d2498c12e553d877e0f8491a8882aa771e54a975539a41e181a7e7c3cf1f9d4cce1389332aa6f139c2655535871640faa99c38321a552d6a7588d2a1ff43fc93a5239910652d448190c30a3a48e2a98c3cf07411e863e587890f1619143d0552f86e642ba3e6cf8d1dea0a2479643b38f4a0ecc3e6552d8fe6218aa95c3cf037154a63608606820b154c2128104aa4f1d9430f8788a88b03140638028a48b100492253ef9d5e51147505373860e21bc3f79338a05740ac13545dd8bba17949b981e6a70b140428185890b164e123a9c6190ea52f2e9f7807d17954fbe9f78ac6a6831a349a05421888a104280ad00111c117662b285d88ea7142420990150ea51fc628487f108251e4642f884910ea50823a8c5f70d0901be3c8875080db01bc102806d0a9154961e19416a69b4d340f25523814e477aa90c017001e0262a8fc017001e0252a8ec70926a9546e3839354aa33546401d803f1c755466719803d1dd5545e020845eaa2b05b4234809caa2718440f2551184160792a87c85710ca54360fe800504d943d61b990f4aa1715842e850818aae420294dc10b253554260c381b0aa0f070498d50e18eea438240fc117103e) (ReplayFast.packedGroup 6 0x35a62d094d29acf01fc4534d478386423a40fc07f23024202332d12921e9198e30f871f0da501d63498723242501be73f8e59103e01d4037828b050a36c43318e871b8a09fc1a193a30f11198e6d8881f00de0a2c1428e7f04fe3fe41a08343065a198c6dd8e831d1e388c74084951d12199474582391a8d199610387110cca359c11b8d4786ae3972331c27f065a3fe414582330cc6351c24a8dbf1b7a0d5c6db4d479d463a641ab8e648cc709fc7fc823304960cb43318e9b1d4a0d5c733466384fe3fe41198631275a0cb4103834306821c443318e471c3e39ac72f8665889619946fb88ea8cc7081c6a38d6b0cc635a26a3cd4729e936c640f807500de0a14351827f2b823ac47428ea10c623fe49d68207049608cc6b68eb51cc6016424a8eb3089653d447887fd06ae3a541988e291ae705240178084903f01d403782851cfe09fc40f8e4f1d623a141238ff882db05b49f94cc18c7233026a7c6370cc2351eae188ea998319849918fec80eb39fc75d8075103f0cdc72c40759cfe01d472c465d83a6029c02b87ea80eb197403a8ebb19820d041a18ec91d4a00cc7168149103e0cb474d481f8a12185440f4cc18cba00cc75d861500de0a2c14283411a8e36fc6d8814906860cb46e48cc11b79351e13f8341006618549c1834304960cb47418e231d1e3a040a48cc18a12207e07f881e8cbb01d475d806f05160a1413f8cc10cba359c6a393a31ae1197613f937b06863b241a0832d1c5a197474d4cc19cfe39620abc8cb0dc902863c192a680eb3aec037828b0d1a0a1473f827f00ea10f422480a102ae0cdc7248db51ac2094c020932481430d047248db51ac2012406491ff014254846fa82071c8e016c31c81fd1237214444bc85d04dd055e03a8449087a3aec03782851cfe055c70e8d591c4e388c124804501320cb40318e2506ae387a331c3571c8d055e73f806f02ae01d413f828b1b6a11246b0843d0cae01040648017012e2fc498b44138ede23020abc075089210f475d806f05160a1413f834302ae3a3c6b98dc90492011499241578a123aec196803d00ea112421e861500de0a2c209866302ae36f2331c04b0cba35a41248099013a04fc869465d8a1200f430a81568827142401e861500de0a147408157a026105203acebb00de0a1473f80751c920d0c1a08e8f1236388a03ac6631d7601bc34681d304fe055c660804b27be07e41a0832d066e17b4209935b0cba01d474f83571d5501d630a840112363894713873d0c72086403a441382ae3aec3318cc1066e0cb41a093df082635ac44b8d728827055c75d866319820d049ef84131aca1972209c66302ae33049ef8ebb065a0cdc16384131d863a7c1aa8eaa8827198c0ab8cc127be3aec1a0832d066e353c30a889708263a4c4488df790e64df26a7ce31112e389a660c06f1d76055c1458341068636c448d8dc8912f246c6ac8e250e7a225a32ece1f123639aa0abce7f0cc601bc1458db51a9e39146608cbf0c2a0b2c72b865d082200ac019803d1ac2387403192e50132055c2b493f28cbb18dc38288990cb9353e73f8d4f1aca35826a7cd4f0c7239fc037828b1b6a198c32b8ebb0c2a09fc0208df71c9a37e46fa80c92a3e38840b28e1c9c43016c05381fb0802074c2088891109e1fac7f680ff064a392a6fbc28b1b6a010431c827f043238847f691ff1be9353e31c8e7f00de0a2c6da86630c2a09fc0158033007a358470e80c923fe547c6fa81652b9a086472d46638c2a01bc1458e7f04fe081c331802b006637dc72386391a9e36d48ff8e5b1be9353e6fb8e470c72081c30a828b0492396c6a74df7840e185414582851c92359c11b8df71cba18e472dd5c51fd9198e75d806f050a39fc33185e30c72396c7248e5d046a08dc1a18e831ace225c7474e5b8cc618e42f18ebb1cfe391c72d8247046639841a188971cd5396e73f86630c7218dc72d4e6f91822022331c61528ea081c30a86629cb739141658e569c8f391c6b182331ac1391e11e82491c89388630a94e29bf301048ff4df784fe39246dd8df9008a47fa6a7c27f1ac2351c6a7804b23fd36e647886629acb112401994f2923700f430a84130ea61fc444c86ab0bc61976478865c912f1854019822f0822225c44c891b11e21d3c355866480df39d46b28e770c2a01bc21e8e7f1b72391a209c03d082536e673e8341007a38826b2ce7f1c8e09fc7fc8e6f1ce637dc6b282371b72396a6fbce6f1bee39ca737ce7f1c8e0cdc73a4df79cfe391c029827f1ff2081c037843d0d4637dc72d8233047256ec7378e792b721c4c73a8665068223c471087fd005e0524ae74df79cfe391c6dcc3571ce20cb473a406f9cfe391c0378db90466091c72d8e731bee39dca2c80530c62537ca4c8420a9bf0ccc1ab8e709bef01bc73f8e471b72092c73c82331cb618e46fb860b040e3594224866311da224c4104e7d86820d0c7108e7d29be104a6dcce7f1c8e1a8c13f8ff91cee18546dc8e790c4a4e0c0fc95c1009e0d0c7108e7d29be407a6dcce7f1c8e36e4a2cc3411ce936e66fb8d651cfe391c13f8ff91cee1124019861500de1a8c71094592b8236e4a708ff91cee537e1a18e7d0a12574aa2ccff91cee18549ef8e7d0a12104cae98e7480df39fc7238e75068201ba410c03329bd01be73f8e470d4656ecadc804b1cea))))) (q (q (q (ReplayFast.packedGroup 6 0x171409488d311ae430c8938ca713b2264c4cb81331b6225d4341847100e605441b9897d210a49cc4cd49d9939e159c2aa8405080e044481a8a45026636c44ec868308e201cc0a88373142242149398ec89ab31dd49244ca78ace101420383cf222638ac095814d029e01cc23886830bf2007410283591c3d247e2e084f3002a009c011801d01be27b474f81c50252247c2b389cf1ab225cc4d781112232329c7524d5981a237f248fc55509b217144698feb002a009c09485c1038a007404b8d59025e481448f817d130135664d48973135e01fc6ac49cf89e2273a6acc1111ab144e636e923a99931b743808cc8a233272c27985fd0bf21c0451a89baa22b196c2a550f187a21eac2de84090a02501c2ca50e786e62452863c5550cc942fe3ca8fd688eb044423a509d860a536a84ac7ab1d560f4ca0350658b3a455a828d0950f7540d608581110ab6291a2d6c5ad080a48aa80ccf2d1e860a147c6501389e21b24ab94fdfa7360d1c7cc4fc380fe3f0c2b38a049f871014203807300fe53045024f338a361c6a785c567080a005420390c90cfa0e1c4f284709dff02046d04ec9880a042c08889fb14950fee1be83fa9d87024c34193aa9beb06ec6fa4b11884a2c424f6c9ed131e168c2d08a0c93db166c4f64d679ace2812752c7791b8906962a781a49c5f40149ac4a3da52e264a51dd29714d528e694b896693db16742cc89ec946f4a5c4178a2c941b10145064a358dba38ba506ca57261629024f6c405002a009c011801d277e4c2c4cb498386ee50224acc40510731d9c7cc44f389e6260c2dc8839147a158c3bc89ec9073260c4ac8838935716a43d28eaa92b313cc4ac8ea52a7628324c1c4f312b23a945068a370aaa28e451e89831d6a28ea4c1ca39147a13cc4ac8ea5141a28dc2aa898320d6569446b89ab224e1e9475585ad146a39e608890f4947328dc279895924a226ac51c8a3b20b64b4c4c14a399356260c27989590aaa503c46a9071080a42340858111146a27ee2ae89fa93db439c6e244f39cf228dc2798839a23a28ea279ce79146e260c76189ab107228f47528a0d080a10248dc830505f228e44f684f30b4e1b242524ec39cf2413c51b48399072275e09e93b290733a94506898313561b347f588831076428409b83bb0ef24e841c18a3b29ce1d2441c8a3929b21edca3091af05e61a8c4f6943113ad20e673c8839146d3ad61de92b89cf315ac7528a0d1306167420485011d6a26ac2df813d27664f1451e876f077a39e451a854d25724ed451d4e799d4a28341de8405261628ec84b87491cf13ad67528a0d130610140be83bb21aa28d4758c7671cf13aae2df818b251139e62af8e789c9f51947274ea58752260c1be8ea5226a26ac8428a3d1d3e28d46cf8a370382431a752c3a913063a7c51a8015004e256409481111c7d3a7e20290529d37154c8de4e999752034463348a3832e03dc0bd88a29c5b04bc71646c38d864c4a74ac69721f93a4e16c83f49d1f0a6c9d64e8b8d1a495a1fec0e31c310ed61da83fc9d130cfc3c34e87a81e14748fc4e83a356461a732c1d10c7a23a21fec37d07f9395e26b86dd296930761e78ec4980f16a46034c15a23a0f2a607c305077a39c488c4c078ac6468a5ffc3b1217d2dd6239846f083640d24f1c0dd13c52da61058f32963b5654ad3861928592ad6097906493fb0dcc88a49fb8ece14621e5c3cb156a2da460a855502662c742ce906b11aa235c33391271b6221041c089fb181e0444ad394671c9a0534205874929462ffa4fdc3cb156a2da460a8b1d20d6235c89381330aba1d9c4fd8bff1fbe39324fdc3cb156a2da460a906b0ece235c8938db110820e048e643cb87962dd47328e5716d230547da88df111a417c60e83bd2b6e210446990c3214e15e445783cb16ea04f44fe89fb079e48a406580dd180e4c340848bff08a60484a3d4e8186fe114c09095829cff0c14090927a87972c7472b8b69182a3ed44698feb13fa27ec8dd86cd183a0f2c0414e7d8abe04940b94e79824a1462732d1350105395e4948c0e9c730ef491a83732231306626d8e6496d32c7471c8b7502fa395c0418563105e2ffc73b8c07084a13540688bb31832399460e87790f562da273bc563234d397672e93429caf2c7489e81bf03822dd472b8ab5126e39dc73c84cf0aae49942738c069c7339ac041913d037a2ad41b98e389cd7158c0df909c9c7339ac73b8e39028e158c2d3882f234e17445ff8c07099e01fc212882b244e363a735c381108239f489388871cd656da73ece77029601fc73cc82f17fd39de0858111181e39ce3b390409ce3430c45786dd09b64b2a735c3b9249e307473583b9249e307489e81bf077a020a735c3c116e9399e1828b1a9ccb0efc730c6dd107e03440d04e5fa2861f6272ed03b2629396e06881a49cb3109436e80d12532481272bc1c307ae002a726c5572271392e06884d5084a04bc8e390809c8f3f0c8404e318b4e541a716c55700fe497a714c1d903ae097221fd019087d389e1b9916c833f05f48469051033d389645c867f0622524c35986e90e6538861e183fa9c3b1dec334878e9bef43c40a64df5862653da6e4c7612529371600e8027028a4f126dfc13306e64fe48404dbd9e16088477f4db78ed235f21e5c779079536c62aa8d6b8266525a376c5ab0dd9) (ReplayFast.packedGroup 6 0x44749568a66834701ec0d1911d132d068e4cd90b7127e41cc1dd813709e603440d1407b80f61f5c52f83d100f61f5c9278a5e8faf01ec28589b3131e05f45dd807b2a8a295a2dec4db107d142e03d84090a02142c3eb87f312be275c52f89ed0b7a0ef43ca90b7215e24e44a08371214222344ed8e07283e0f8435189f905e650c23f9c07b0fae142c1eb85fd0be6051c0e687f30f6254ec52f87791552439484a8a53261e0b4416e89f90da60c140378e8c8fe7102428085bc8faf142c89e87d70fe64a5c9288a6a8fe706f451c8a3d12b20dcc0999297148a457c41190c3216e26ac53347d7a27a06f428584f30bfa17e438192510e021f5c36e83bd079e3e4a2a0c54107c91f5e4ac899b149625c41828ec90aa21f061b989a121e9173e1b98c0e8a17142c73585cf2222255494b8a1d09e600542fe80270bf225f44ac8a11025204441e7924f144a1c0451a45cf89e64a5c50e84db037a25544ac897d0266284441789550ac6359a285c07b142a0f142e783ab0a160c5ca47450b80f6263c8428a5f226a257c27980150bfa009c2fc8a530e021b7474f850b1481173e03d898f210a297c1e2913509e600542fe80230bf227e406480c10b9e48a43e08a530e021b746f747c18a8e04ac29a807b131e257c2798f0b1456135403f88a71d3e29022e7c07b13f2421452f83c509e6032c3eb85cf0f811f5e8428a5f0dba1f064ea8a528b9f102428084db29d6241c3de85bda76a295a2a0cc05110d142e09481111c8511e646f918301ed10363ca920a87670ea4a474361879e04d6ad7930e820b166caa085c880f713cc26c85c100f6041409a83b306c203444f6840d2726266a206c36109e613641e091e686c317040828135076613cc26c89cb06c226ec36e851b081a27b44b985c911a6237c45790c3230611e423d89a888f33b0c4cf83030e361c6432b86a3275601cc07e80b90182529c4d185850b0e4722206c5c103910ece84281c886c313644e789a90b82103494281c8826b041427984d906c2034423c89a9026a154c1d989bb13e6270c2cd85c511a6430c82f89cb081a42dc1ff89a6876713646638553084a16cca4588d3115e430c23d89cb27660f441d9812b1d7e267c460838b06ba3a8a23dc775227111e6279836101a2041400e84d90bfa17e44e78ec31376267c10283030766272c38086dd0a3639a438d8219181e3aa41c489a68767170484289a713da0dc4a6b4135876613cc1b080d1020a13642e089a909ee04d482f89ca826b154c3ba840d07fe269c1de8bb5026a270a1ffc3131c410ece279836101a2041426c85bd13960ecc4e789a907fe10361b783890716269c4cf83bd05fe51721ffc9cf0a7e15042b5801d02e605dc45c9350876716f44e584f30bfa17e466489ba86c30074011810501be37f209ac0150a021e9485e83b3274a1f048b8410589e644444eb84090a024ed489a84d90b8227b42e488d3115e430c0828a6f14420ef48538e710af2299c4e78a2f079e4c3406595ae820b275c89a84d90b8227b42e488d5214204f40c5856b020a25144cd956b026a292c1b0874907fe032ca9543ff870644d409e956b13ae13642e488df2306235483888d3115e1b4450083af07fe28c498694cd0af627849f5819487ff3b0c4f083711ed10d862a684d90b92237c44688d52142199c46988af0a161fd43dc87b7007a15f42bc87990f2e18548c490ed261a12ec2139244826b10142d590f92b623aaa082c9d7226a13642e089ed0b92235485088d3218616fc2b5813d278a1dbc20287950fae1f541dc86dd2b5e387c06589cf020a429c50885ab2afa43e2082c4d90a9a13e43ca85c113da172446990c30faa1b8436f87d7115e235c2b585b307fe429c4a18a05084a4c34460847907060d8409a8139081a47f4082840f821649a2206c40d081e1fcc8ef949508f501ee27984d90b821024280807b1d3e256c6d388d32186223c9da896b0b9e073484283c512e21e541d4892b2976259a2e7c4090a024ed44b58da711b2243446990c309e64c3c06583cf2226151c48f89710f2a429c2e7895512ce27561d494ba923f062c8428aa921ca43c44aa89670daa4e5c4a6488f89e6136474f895b1b4e234c7f58947129613ee0be888e80f701ec2aa84f309b217044f685c5002a3a7c00e8097123e13ec38184f713b227544e6898093b3273451349d58266235c89388d520e2234c86181111c9a43d4502917b210a24ac51844fb802a007404b855509b217044f685c511ae449c46a866711a616cc00a80270046007409984fb277e26044c984f9084a2aa44608775133513ee09985550b6613ec0888a27148a109403f8aa91d921dd464988c089f704cca4b8e4d029e28b451389d506de565433f90b480f71024280891f276a155427984d90b8210142038567139e27b474f85c511a6235c861912700f6264c4ec8133292e0534a6189dc80f7155427984d90b82247c4e78ca713da171446b912711aa199c46990c30bfa17e40e690850e020f1400a80271d3e04a421e84090a024ed42028ea50dba53ac06580cf019a48a40959273132e40d45238e41029a5654495807b0afa13ea752c555080a292c4cd81112b2a04cc4098749029a27841c094a29c3f29ac8538a1c994f247c2b389cf081214049da855509e613642e08405002a009c20389ed1d3e)) (q (ReplayFast.packedGroup 6 0x1e49c28d0105623fe2643c637190708ac8114875866e0cec66787911a0d21860048283014a32b465c8caf267e0c9c195885f195232ec42493568f23186c0f345e783e61b540eb82650a6e14e432a8d2b05624e122f2c21519b5177670d878c80130a0c05280090bba17942f38caf1a160d0c4308d128bcf0cdc19f8cb110c2349a2f2ccd119a632a419d826719c2217c43a937c8bbb002414180a503be00dc2ee80ff0bca32ba2eec5dd0f2209b22f2c283014a32c4654833b006e32ec30d81e70bbf21dc422405599160cdc64640098506029413281d3017216342c485010a0a002443b88450bc6321c01a80ff0bbe4df418f85e70bca0d5c1aa826d10be1fb402a8c8303b2193c1718205016e0b8401481ed19ad321e004835706aa32ac1708cb290ef4004133400980120a0c0528cb91a4a03fc43b8cdf0bc62114800887304da179418f4877850602941a18d3f10c34df42efc87710c2099a004c36f0506029413280b90b1213fc2c0933f10be212400485df1962178c6548343197601e41ab8cb51956400c983845b047237bc25545e3806e08740f045df90ea212414180a503a600d407f937d063e0d5c1aa85df0bce079c3f680550bc5320e6748ced068633322f1c0e31906326c66682df19ad002614180a5267e400443585e3190e217c43a88490d22074c0048cb71a3e34dc01a80ff06860c7c66d85df043a3eaa643c22b269d002639e937d063e32dc004822b0e1a18dc30692148bc732f40528283267e217c47788751092074c01a80ff26fa0c7c1ab83710bbe179c2f181e50fda01548118ce31906347c1a18d369907321c11c8c82990f4d94641cce9068633b2640c0b90b02102c2c484ac80f3102c05c85890b0212b467882831d1a186420080a503ae13fc29d852d1c3601e4103823903d23a8c640810b0a1205d4557814919060dcc0054c818472081c6788283014a321c1a08cb919020e5c6554c878472081c6788283014a3494348933f10ca3a946408c870662399439e8c889d4b0a0c052839719d13a8e6458d11072e339a03cc1d71c3633c41418e8d00f237bc6858e8d03ae386c6788079050637bc751884100723a92751c229191937be1a082b1195e3204114884080f30a0c01c8401014a13fc29d852d021614240ba8def065a0ac4557884100f208a41bb800b190501e60e98c8b19f6344403c80ff2a5a4cfa6f7c10b0a5a14ec0ba84ff1a1632346f78229153d3a3667881d726f609fc7468ea31c363aa4052901f1122400499f8d249d533a8c9bd8e8d04a200e46788ea5814a075c70d827f0c32100431281d30a0614046588d2506621a4467e826d0e7a217c7fd88e5082218d421e86c30d093a8e746937b04fe33c47518d0b19620cc467e935d06ae33a2751cd210a120294473889120024d62746d37b081602e42c48581056212b272fc045049a4c0a72cc3370f19390ea3986609c83184410786390cc1388621e809c9c3f187c39486849c37190c28185010c3e49326fec5db0cbd37ce2c484ff0b022fda6f8c0410a02141405590069bdf32c40a48c8c9b7b18f499c8db5a8ae1b926b3cf3f1bae0a2c78f45238a46234a1cbc691268640241364395872e0e526afc10702513556221895e89e70bf42794cf9877e48e23a9c03d0ea533261e98fc492bf00fc4af41a58a9a0692663c5a31c0d142e2ab850a994f021ca3e4c058aa2569a5b4c6152841291e1468ee493e718744f94a3d850a4d0251dc2a5204d198e349866294731544aca4a3784b2545251ac2ab274528be15992e8945716ac7f346e78f561b9a513c13721c127ce01f84148bd31f5486285e893c309740b3825e93bb1dec324931693b713c486049d982fa50724e1c30521d60f8428f948c93570c1484383e30ae2222c87b9098934704dc0cf499f808241224cbc1490109262e1a1943492bf187495a81ce92b7185c7d549579d9a1c14765494b851e0a446da45158b5614523f8c6190fe125164a589451db6084410c8ede9297252c6de821d044a3c0a4a5ced11d9e08ac76a49458412083c5b449438c2e4c5248fc30928611fa637f87e8914f0f5437f80dd23e5223e2a1957a907f07a41bf825a8fe73e6c7cf87051f41142e26a926489e7030407c41a5822233e20d1c4d90da101ee03d92970346142c03d81a512e642144e584f3002a17f401385f9003a26ec38086dd0b4e20bca8389a9012e252c4ac812900fe26bc0888d5e834b142c0d1807b09e6417c4e5929713761b740d2911d138506964d383050f2a0ef472f41a3834606943f9905f14491fce84281a500f6266c28584f3002a009c011801d0b4e541c06f897112b2034476481291be5069603d85a7034a13cc0d180d1003a142c01180df00f64a5c3e984f30bfa17e450e87010dba386a0d2c07b0ac613cca8385d112b2133c0d2898b12b605f40979297105e291472c8a26834b01eca8384f3034a03444a3801d0a16008c06f87d300f613cc00a85fd0bf24a5c41787011326260404b86dd00fe35520d2c01500f6541c01389590252158c2e884cf003a142c01180df09e603440be87d300f617f42fc9297105e1c043f981a512ad1fce0688551022249946f886dd146d1f5e26d8e608347417c03d84f3034605f4366884312821f5c85b8a3b07764eea3ebd2970fae447453747d78d9a210c4a083bb0eea) (q (ReplayFast.packedGroup 6 0xa1c66947e5814a083414383968eab1d543a347c387021e3a22ac62308aa3e2c2a447a980de371c73d82871ca91e9e312824b0d091e8e2d784a688db159c236479180f61f94380460d8b3a53ec0c845e78f4e1ea486c91168bcb18e481545e3813a2f2c6ce42a7854e35f22c0c5350b0241b22efc1bd263517761628f2c8b1b071c75d45818c421e3a153c2a71e2514ee1af8f5e8a130b8c78b43378b461e4c2c29071214206543d187b8865f0ad495183ca854f089c76941e3a0be078c60a832f037a2ddc58f94db252e0a9a197c1e3163e0cbc182929718350cbea6d911116ed078e0f18749182a424c0f18749182a42a42cf8767162d0c961c18f6883c7078c420837127960c9489e81bd15da446c82f8b76864b078c9e5884106e20eeca6d83e3110648d482f8b1e85630efc9d391f883c70ac41c58bb91cce0ac41c581e3163e413c158953d15d90ac61c5904f03c62ee460a82a729b653745bb42a7854e05f45dd830518350a9e1828b7285430ef493a8941111a50920f0c3cf13cd07560d781c880ab0e0498040079a56002402a82b105420c94197800719e214ec2848cbd03aa0a9c34c81e11096226419b8d4307621b4c314901f1a610cde3e1921283ab35040f0884d119a075419b8d3883ab19b40ea4509865e002402a82b105420c940f0884d11fa142229dc00900aa0ac4150832503c2213447e832f000e33c442082a70a13350469e83ed8c2e547219bc61120490c9602a8ce2854301541468ce281ff2f541e08b5c80ab0cbc0038cf10a6e14e402a80ff066e0fb4150832487db0cdc07f805500120cbc0038cf10a6e14e415083ec866f03fc02a8009065e001c678833710820a941f6cd211a4a347cad486890c6e182c917865e866f09fc192862b03f201140768c8c864b0a4469042a1a266179207fc52d00aa0d0c29c8e5880ab02e42c4858100aa179c2564055800e33c405c85890b02179415280550cda1ca47fc84a680ab001c6788a3b076234aa004c00719e2081c00482110426015415082a501fd0a86004820919c5015617b800904260824108832f09fe015465485dd19a2337c6428cdd260e336430a951d11f23fec80f8ce10676334a02ac009042a084c10881d1065e001c67880b900aa0a846588d0b1a42349468f8327067e1a2431e85e719fa349c68c873d0c26142420088c71132239a150c2a1066e4dec68740ffa5d60152004ccef000e33c407f800905aa0c9410f935d01c631fa192c2d501c6326a0eac1db0a0614042f1400985ee03fc0ea85df006a001c67883ed043a088468783250676340c00493751a6d0fb63068cdb197e08ac66883ed02ce163429d82d505a606e40e141d581fe0754324868799a6088468f460d8c1a088410f8c908c1b32141168cda83ab03fc103820500c607546694273963e0f0457641d5843e323207fc20704e64d6c0038cf104e6179410380ff191a0a847fc8c81191d03fe306800719e209cc2f285df040e08a411680ff05420cdc7fc8c811a1903fe01a80b91a42349c6858d1f064e0b542f38cfd194634640ea80ff0146015c20085090fd62244473460d86860cfc64682291a15179e2c484ff0b02400c22d84aa8bcb076c28185010d3218ac30342738c9209cc114822d1a1e0cdc68f42738c9209cc648822b00a909ce2f68207000e33c40ed85010a0a0114031827303f1177e0038cf105aa177a2f1c6992331177e0718c98865f001c67882dd065d177610485e487cf0854997432f865e001c67885dd0bbe038c6518325193e0d7c1f345df81c632822eec00719e20b5c0718c9c87cf0b6c652432f800e33c416d800719e20cbc1ab83591a2e0e4467f432f85ae33ba196c3af01050026a1581e70c3634da003c0091a560cb4192800719c6345414185e3108a40047458d3c856300dc01a8ca8800f00246958325065e077400385390a5a177208bc86f00f323bc32f400980123422003c0090506029427f853b0562177c03c832d066e0d0c6828cad19ca33ec6838691267e00d431e821110be0e5c81587ef103a322464f8359266a33fc0038cc307ce06bc0e18147022e14246809003260e51ec2f3884080f3002467e85df05620ccc1938283014a099427f8ce91a4a349c68582110c1a0e5c68f8c8d00f24c1c68c45df856200243c8868719a60ac400487910d0e177c1048ce88bbf0a0c05285df263d1e4614180a51a0a3394667933f04124dfa343c3250d0e33446668359071a335a343c283006e0cac42285e303c20824673432b8506029443b42b180120a0c05282b1196232b465c8861065a4cfc43a8ca88563002414180a5006a0ac4343832706560c946928cd31a4e4cfc30d935e8d0f002401a82b1050602943438791190e0cbc69f8d1319063382643c283014a34946858cd319074cfc43ad03d0bc51e46199832d1a4d1a1e00480350562076413285030a0221d4343832d1a3e192411c862500f24e143038d190d7a3fe2343c875006a0a0c0528687267e217c4248c830f223342641c2830bc6338a343c1d90506029428185011a22337c69a85e30c922114800826d0d0e1a34303861f1a7521d63a485390a5a47ba306c60d1a4a342c99f95bd190d0ac614180a504ca341467e933f10be2124477887519f6178c66783431a0e0ac468186370c1a320a158c3431a0e076432482390c4a) (ReplayFast.packedGroup 6 0x72475d419d833a00ba4c4c6c921f60ae240cc4cd00f51a0637d891f28461b3c35e92928bc713c4340419da26a167484295450bc6292c5cf8a4918ea04dc0be827518e60ea440c88d311aa3fac83891d5033a0ee406589d9240a304463082710616505c17683231311206627194c88bc7551489a8275075204242f18b9d135a26bc5cd87750f2a0f0c27194c911a6235486190a112564924a408b910daa2dbc138830b0de620624edc81913131bf437c89858c0e1b3c9fd4819a9a2474417646f3818e512a2f1c2752a8a0c662ce877525aa22940bc855318e21b5436e8c4d22de317a13ac3892509054604e8d8e82331af413a82b8813f1b24399402faa8a178c18c85550b8200bc04f8b49164a503c46988d92186243485b8b4b07a645a4453854715522cec8728b4709ae1b549cb8c9d162d027e017818b026615542e0859d20d6235446b88df2142449c4468119079e45a429a8547103226141b9815107ca01cc17986f3013e26243d586fb114e4394aac838100f61bdc86b877d260243624c4c59d29ae31ca04fc3cf22d2151c04f83cf22d205040a18a49149619fc0c283810e92098c3dc81ed06861e4c91b46f386e617041e791690a8e276c87286f329ae36c45ec49858b820f3c8b485470a6a283c5088c3b0df6439437b90d70efa43646d88055178120662a2906b11ae449c46a90a111a6430c2ce8775216e1e543ea86d51b622f0440c8c37125649dc6154819a94a06162a38535070219fc3c64119a0d6237c446802f031630e41b983cf026231d43d58aa918e2506c99983ca805f04cc2aa8acf130a26245a48b2515ea503c1b983bb237e234c8cb81511ed63fac0178183030a515408c805710312b3e83588d31fd6430c5678ce519da339a677c6c9123d33b683588d31fd61b3482f8c3a99cf417c5cf4ce5873e42dc5be4acf973a1b3461c4a9f85da0b9c0a1936a8633178c2aa83191692503c46b91271b62551c58343f3899a0ece2a292288633178c2ce906b11aa235c83890a1224e0fcc1d98a9f0632421463a8a4b18e6338c5674a9fa0d6235c8938db1210a2f721d9c3b3153d338e18783a9078a50fc0c5952504e207a419082b517a3031c06291fb03c10ece18783c507652a7e3ba906b11ae449c6d883c511aa428446990c317b61e543ea86d513aa2f64a40892b10822a7c5e849d5878a2752567cc11158f50742be9480955f125415e4319878a42141d9831913b736c45ee43f38bc6276c55783a9078641ac46b91270b8242141be8db117ba0c3c0e283f2955f0f0c83588d5214217041cf8795250e2e6c1be948116de0714a7249db973a467484292788bc7170453e8adb0b3a178c55e89db079e45a429a8547158e2b7445390e515522b3c36a8ad909ae146c9cb8aaf193b0ebc1389578958f2af43ba83bd0f2a425c8578749236d276e53e8abd0b3a2a4436683bb02fa516c41d8feb20e2234c0cb80f12991178e56d8a7d0752178c56c89db0316138ca6488d311aa430c43390a1158e2b743d59579239209949648aae958f0f143ba87950faa520449586d5155e2a7c56749db94fa2a4456389da8bc70ea42f14a9f81ba4f624edd08515b9178e8688313070e3d0c54f82f7155e1b244ed85e282630dcc0984ac78eea4a940bc85530daa1b74563916f159d04c61de855507be04c4a97488788364aea1e6c3cd249d149e0608190889f237c8c18c9c826315bc900412da25236c2087d06f1112203c4439127060a01fc2939081029603f42278659025a04c408795a099c30e2c71242b192820ac21eed0a706e60f72293c07f0a4e0f9266fd2d7201d33763ca8cdba0a242e22b9d2670ae622725f5c5a722a127ce5f589f299b3076c0ee902c99af125449b4cd19b3a3bd41138f88999f37b47c6828b1e5914ce29885330ca933361418f42998708e4661428385063cb2661c6490fc12fd665882e8843b08747738ee1045235e210ecbf51b1e08746c54bf584462fd2140cf2d05023d0a65fc4070812131c03d4cbd849e4e0a65dc321205123261be88c899732f5c5b08b0921de2a8265bccb10e6532d601f8cb38c3a4d32658c6f500f64e22657c013004a04a49e74283850637b2656cd67195a32bc1418de8995f3ca4656c291050a3752655c56b1c3a1d74a4994e6836b114c0da494b909e4d0a146ccab129639541468dc699573924a2f8dba81670f240594ca98ca2191c4a24ca5803e0044064477f85e603cc0738dac8df71bec3bf94b6994335841078d62993f138c38e48ad8c3600ec8ef40d581aa3f52429c9070e311f3e3d285af0f9d1dce498883503211dc62c385de8e8f04fca42468b8f4a0ec491b45c786461d1a290c5ab0aba43e2158c3bf23f21dc43b985210f2a16d42d1817d211646e415885c7107642844568cc70d16184c1488852856305f415840b3837604f4059910a993b03048b14c9ba2f61eea648c59d283a507c368817b19213266289855b0e92042c5e54c91819647825f9c3bd17e511e623c8da6991f05d4646d26b02dd322e1f088831116322686190f71d0d321e6af834a86bf3a74760835f1cd132161bf95829907159c3bc91a099030f1463fc3a907ed2f2e2d191f696bb06f409e953291cf15ac1c19060889f155c8c8912724b6113a463c70526a921de30a8039082121d6382923090c318441138faa903b)))) (q (q (ReplayFast.packedGroup 6 0x434a6b3c5511cf1358e1de8c4f152d2946861907122f6429a526d46107950ac60be83bb1f7243544218c7918ee294452682b09a8705f462483bb1ad22b8a69fcba1175234e45d34d3b95262a6475a8a969a730ef49934d07a0ea2ba23d9c3d70f6634f2627c1110aa22fe23d9c5a1025634ec69c87b3122a433c1de8ae68f671ecc627855115c1313e3d98c7b15c20ef468347b38f2a2b8c62787b31c4d34f61e791689a7316840958d391a770dbc1b9906d15ce2b943a490a89a7342bc63c891515cd34de27094cc9a630dc48334cfb875e1eac13883d1074605ec3668cfb10760bcc8388d30906b1b3c998465d8b4215f40bf87bb126224bc41a886903220a5c14c81130cba2114a894d3585ea467a698c7ab07a21bec1d7942304e250fc19183a302f6065c05c9399056a34140f4943b27ad349e1dd817d020911e6039847887b33dcc1ec8f689a3f1534aa14c85824232125c4d07121422e2268bc5a709ce46d235dc6bb123d344e1eb95571d0934462d0915f21223012687c3d51a1e06cc03d81b49a1f0f543f480dd0a8e06da1d3c3d303160e9a686c48909321652685c1671d752a861b88aa09a1315342a88a929a0f04445fc4d058dfe01ec86c4d0386120f2a680c0732b1933fe93183092a7e1e3410090d699fb0dc48834cfb877604dc8754cef838644f2676c1110aa2338a606d5ad181933961b98eac99c70c143e04c9b86e25022630c1110aa2199262ec3af1c11313e08885510b4243d441290712142326a624c3bb21a930365d08c038266439a5fcc3732b692f761de8dbe97b70f4c09a4b9186e6419a5c4c5a3158d2dbea9d8c6e96771c644838909115e428483c84bc953f09c40414a4380b2477a087c4e1021d1a0609f81768bd32e645218c6c8b2f163c2c883a086331a0489e8681252e0c62276c58f0b22472218cc681223a1a040e085a7001213b453e8319168e2d248428563105e39dc9048b4b16622cec26787950dba03447168e4b216617a2276c681037e13b45cd8c71210a2a7a276c681037e07042d380090b2e13b45ce9085105e39dc9048b9f17122e442678b5f8f2a15ce2ab84250dba1dd42b945978d02165c0df85a7210a39dc9048c7524f2317c2678e608b2f06fc0e085a7210a20bc73b9209099e229462785970cb6551c5ee4a9f914a31ca522c6430f1d290e4528c6e8d03290c004868107520f145208a3f062644ac5228bd718160bdc7a14a45878a062c138952519c61bcc1908453153e279a340ca4300120ea41e2818b06fa0fd41858c0b2a8a31ac636827f0d563e34a748680948700248428c6f0012290caa28c6c948700245cc88a5168927bea40940b0f7926be0c8918501f926b67a183eb1ee51f9e36e85e88f9f168ca40914b28391a06a9386d28b2f2b746278c611c5a2e7a276cad7037e2a4218ccb45037e2bd20c6c59d2131041606082f9031900be2c2858f094d002601780090b820c6457a9135031604f41e78b250372032c06e8b3b09b204145a384ed16961de489887e716921b5428d9397135a2c5a276c4d90eea0ef473892ad0dba234c49e94cb2915041682f8b4b17fe04145a4431986322c941dd84ed168e138c8f38b3b0b2e48d4a5e8b4a8b2f138c40488d3120e4c1484c8b310b2e486a276c3bb20be2d2c91a924b11a62cec982847d09da2cc218cd08516960f0492592351676234c23e9305166213b47e88b470196138c905856f0b910676182942721310026017819d063216742e080090d0244441e795af0196037452287cf0b921b4446f888d230601ec1e7813d031604242b589ad13de303473f89e6935b01ec1e7813d031604241d7943f13ce04847c194cf2b191f3e522859d186e30ac52185c911be460c2798c9d01051a062ce8b7d135a26bc5cd84e32132234c46c90c3121a1f3c5ce90b729ae2e7c1b88b5f0ef21a04a5b940d16dd1f3e2ce909911be22341d893a10f9e2e7c5b78bd9877a507a522c4e309b23172521cc37187654042e449f1861a037403d83cf075e27c4a1f845294671ad4a9449f1875e1b2406393d2911f023412d40098b3a170482f8bff0012223c0c5813d22220f3cad780cb01ba01ec08489f10b92471426c8c4914660784090808f2b1927c6084807b027a062c82f856b11be22348c189f1149231840f084d90242563493d808d05fe2f724f8c8df111a234c86190b7077a56dca0f89f0941f1a8c48f49f197b633bc1e5488f8b3a2e745cf90b707060ef43ca90af127e4ae41b890f70aa62d7c2e48b890cfe133c8648093111d00262b585c1141e28445be8c39187616fc0c5813d22220f3cad780cb01b2037461584d92992234c46f94eb23061b5408481e102425634039808d01f603dc5e082f3001203049f993d70105270e4579071242e15eca0e498989e2024cacc46c5a2c2222a18cc02f033a1b144f8905f02fa0eec4c48319138631ca4c4c6cd107641c40be859d12062624a0f8c0293130ebc138830d131127c682e87a50b5e15ac0be859d0776240c5ff838307621d843e792470d961ae44f8946107be290c5228371224a2f643c685c724c527c62ce89ef13e2304405a912525aa54d42a98bf88d8b05f4362905f19c91b16362905d18751b162ce877525aa05e42a986d518421b148b78c370dba30aa3e7c7610f9d300e60183ca99cb30ec5dd8c38959f) (ReplayFast.packedGroup 6 0x5f491a8179101220b436a819302160d2418e931903f6096c17580732afd1e6618481e9056a2e5449a86f3018a26fa3cbc4db0dba39c442946eba09e2eac0be85a10d9a20ec838941d079633f43758be88e9f3f34a0046eb84e20ebc0be810914de29b42d0830903d20ad405c8193021641dc37993688db707a49cf868fa3160d2214cc4e723d5015e82f80f90202015c14c904f0f2a42dc45290af29ba24e41b882f921422d8c5b98a0f198d0a662d0904f175205f4366883b1fd641c444189d9032e306c05c83af17520eec13882988c370c249f3429987c256dc17993e717cd015e15080f90202417c8278383060a015ca6d8b6706e2326c4428b8916ee0a5e1d78f6880af0c1482f94db00ad040e1d781e904e222ca02bc30500ae040c4e289c9040e0c143558b89110a202c484906f07c20d6c1ae8297172e428c5c784e10e3213cc36a80cb2a6d0a5e484880b0182043408984f90b66136c38c84f301fa12dc06680cf102e1fac2a787fb132d015e182805702072ddc1d783091e85015e4e289c9060a168435580c117121dcc0c88885101624242be87970f3220b44188833106e41bc1f088bb10d224cc1aa835b05321edc081861b00ae2e5c8518b8f0a9e138428689af089251c202bc0c1032220cc4348299052e136c4d7871909e6015c01886db2a45197613883af280515fe2d086ea8203417c27c865d12d231f45728a6514c216d42a883bd0eea359c09983731c4e208c41291271a2244dc86188c10cce18641b3836b0c821cf42a885b50b4213e458e874f0f3a24643ee88730d1e0c7c080857e92d31974676905f01f225bc2d083051922158c1eb89690386358c60c85d315a525a61d783bd12d225ac0c583cf1ad21e4c8538941111a46bc5f98aa499230ef460a83e1020a220c2be910e98cf0ef46b3837327f12fcea0b891f17e60c8c3bd8834989f0ddc03e917720dd2fcea0b8323070233fa5e8c3bd189d25be6768ae88cbb417c32e896f2a760ef485b89391282428444695b7198e507c55186a3123e2aca4b7cae70222359c41290710322030460d83af1c4e1d242a8850704e225bc5f382ff0f811976150865c92e3031406391fb13cd12ae2d382bb095a12ac277900292df0e040f4830906a61bcc643477381821dcca40491381ba132a32ec0f920be25bc32e830507c222145c490a10b4233b4158cab7079e0ac2375c6eb23e228e232ec3b912de417c182856319da25c41b783710cba2a9c499891318ce1edc5f990b492e333b418285a107ca22148508b8905622ada4b7d05f060a536c6768a98856309c44b6897103160ebca0b8d6906421e4c3dd82b10d462a9c1b88f69064e2f4415d465d954e319c4b6896f12e2062c18285a1106e460c6488d030e921d643db892f121a33fc55b8d3f0cba507269fc4e109b62b3445e8ad48cbb030438e84f30cba03f267fc3af123e53a467f4d0398ce25b44b883050f1a4c045f994a91212171c5c49263156e1af448f4c9192da25c42a3877b0eee48a406580dd15aa136c2798ab7106a247a633c6a30d56247c55b4bf38cae1a0c38e84e115991ece0399598856352043dd8a0f156d03e63d9856b20be03e46338bf318ee299c5318fb505620ef446f8d3f111a062c09e81092b6e39645f24c63877a06725f9c7b30706319c82f80f907ae0c1463184e317e607247488ead1f6a237c44685a1077a4a3c1b894611a062d925f9cfb511be22342d084e3027a23548388c9107960ebc2a68bf30f2635a60c583cf2259318e182838307ae318c0e48d691745318e1de8a5514ae04242b5818b027a318c44191af1cb22f82631ce7118c6340606e958898cf417c3d980f920be31f463d84e31f6a234c7f586cd1756237c3d99183060a29bc5368a43821204f40c5958903c2032c0908d0101f503e607c8795054242dc857837129ba24e449f90a121ee331c7da86a317be0be448f8c128d4b0b0c79640f98ad603e463c8a6b14d20ac47da8d3f11be04f408491832b12114c06580dd190a04846338be72b1a136417f906881f303e475d83af22221a947da88d5060a2e24a6d8b768d4b42745d240f9821215ac2d083d7039204f407c83af0d4a3ed446a88df111a06745c483b913fe280409a8c9b1d022102352c13d0212297c52d8c171712221464d8e6517c503e61eb81c9027a0e0c2b585a11cc215347da88d511be23648388667214222348c1890d060a06742718f43077204d4065927b01f603e408580bf01762f2c8bd81950a1a1d243a5874d0f7605fc20087890d4a195c164871b1e2e074431e8a429ccb321422995889cc30e0c7b483d7039204f40c581090ad6297c52d837117c6396664281e09c93073475d4c6197522b9c94e8c788f67417c3d98e4918c239561de8d6302fa56b486a8ae09c931ecc7248c0d15be2a54ac78ae69c933924725d53b114a342469d4e499a862a64684811119c51ece3d98c61183b0f5c0e68c1c98c32ba463d8c7d18c23ec23d9c3d7039a3aec3d983af1c920e049e5831b1d2139261eb81cd1c9230761de8c1c9c930f5c0e68ebb0b423ab4716c37315c642641d788d517122ada712c37116c933f61808cfc9c3b0dc48574def8c461a1248ec78b123a1e3a6f4c1d903ae096a287d0df0a1d371e30f8b589b7f1dd42da91bb026e3fa26b4c3bf02fa4edc875810b0256)) (q (ReplayFast.packedGroup 6 0x221241bd0711067161c0bd913e8a53042c28ec3bd06e6514485883df0a5214748bc4817877a0dcca9d90cd18d920365b78ad68ff7132403d47c78b7e062c3d287c68fdb431c83547b98b3a41ac8e28553159910fe03d85bf03b247ec21f46978d2e1b4a3dbc00915ad1e5e0048c6c8dd3049c28a468f801231ba32ed59f18e5103e20f90db0a410e9620780f4834719740c841018d1e0d2a02bc057252e04020cbc12103e20d22080c19700ae068c08083a502a60e0c2d088a51b3e0f5c0e48d2707960ebc3648ea106e2247c5f043a5877a054c1c183d7074a2e8c7da90cf11aa38943338796874b0e0c2d083a50a9a42ac5da87492b150e960a983d7077a2e8c93a90a922420dc449c94dd0e922d8483890a105e606143748e0702161a8c0c880b9052231745b84197a0be015c0d18101032e054e3d287610706239c8d983b102a619d445587c90b0e1acc39483a5197e44920cbc383252e065a361d1252655065e361817d032e312463d479791722ee42a3874925361ba20cbc6c3032e1e5c2a69193281d1e5e6988be2832f05f42d083d70d9a415441d810b20e242840cb80b90dd206143a487b729b61a8c14882f318ba1e5a374c1c92a651b0e5d592970b422e942a684f90dd21fb4aa1837116ce19fca0788df111a235485090711396271c2b587b90e921e34a0f8b770d86247a3f6c37116ce2e94a0788d30b620d6c1ae87ed11811b0e3bd87770d851fb62118989171e109492e8b968dd32e942a6940f11be223437487dd16cd1ba65d2854d281e237c44683e511aa428483887b90e921ba23dcc5a10f721edc2be86a3032e247c14887968dd319fc5d2854d281e237c44689cb138e15ac3c6877b0eee28cc48f93c70f2d150636690631a6904060d1810107ae1ba2080c0570346417c2a081008fd754ec5d14101a52e0402374cc07038e44ba36dcd3115491b2e1b88a868a970ebc36d454183464a5c82f8e4b1ca9068e2a0838300ae15042a581a28d5332c420486a900f5152e0c587a5079e3404aac807b19561acc374941083471504827854100ae417c0d18d0100f60e0c2b587db0d96152c7da88d311be430c44690b717b20f2a365d58901b20f3c084813d0b7e0ebca0b830d04e235a4a1f83230b16114c9f9812103e21b2c9c68bf48a970f3cac4807b02120e0c09e854b17c229541e5837108a60ef406081211bc637e4ac6454ba79653720d1c9e300f6042409e85bf0b42562406580d901a627c42a5854d0fb6068c03d8a6d18d24f2c26c8a4325ce17120d1d40f11be22340d187dd86e2456a0d1c84103462f523edc1090706062c09e856b0cfe32141888e2903c1152e065807b070615ac52d8c65182e00a406082f9190a04845f1958d06e201cc04780452782325407a8c531b9a4fcc406854f09aa37448c8820f0a951e663ca8e1c8a83015c94b85408ee314d42a387868a83015c5ff854088571fb447281390856227a35cc6df0dc223a22a0d05f00ae0f3c1eb813501ba032c69e818b0d720f5c0e694290a811d563a4836f20d91ae61eb81cd02561dd41de86b9061a09c4a0b83af063a0e8c9f7879306de43cc85346b9877a16845e886b907962b8417c8d1e8d73537435c867f27951ae62a38535215244843a494b28a8304ac35c854106e62b8c56a81a3156d15062a08ae9122a31ea35cc12b0d7206143a48e2705f22ada365c271075e07c415b46b983f61ae448a9447156d1ae660b82f517c515061f2854111162b8c87b854d281d07ee1b98371154d05e63ba8178820b1bac3b085af248e1b2c7de86b9224a19c43c64057820a447402b4105820a015c82f81fb0d161d541c183bd0dd60ec41eb81c90ec2168475083710ee2153496a9543136e26ec5b182f305f22dcc35d81e926951dc65d08d272aa2304a3aacc79289e2ea20fdc10500ae417c0fd8c61181a0ef456f94fd1529041602b911d02090cbe26d8754820b0cbc1c1805720be1a2c3b883d703920ec42d083bd060a3a1475083e11d5e0dc444182c1059e0b1c16690c31cea3ae47318dfb214e1b5c36c902b0afa04123b8c68b07060c143b8479796ee513c60b477187ae07241d887a51d4204242d094db06e22e944e389cb16ce1534aa1942f07720d6491b81ff1cc50cbe02b911d065d1d5627986dd29d62022197d05f0eaa0c1408085a118ce536c197475580ae07ee1eb81cd0f4a0ec4987911303163f3c1e783a301ba14d42a382c300f607ec68946eb8f4a1ddc19187548d17562406e807b01b21e941e7818b2ab204f41d8838302121d84345812106a60114ac6436d87ae07341e783bd07623aba197cd0915260ef4aa141fb8f4a55641d887610b8e0e041d1878d04fa498a080cd43174a300c54c40f98ee206c202bc0f920be040402b86eb18fa413c5d383bf02fa04245318a670b4246ec41d883d1fd641c443e8883283a0f2c1d7827103f656dc5f241fb826e1dd41df817d070607a4184832f0172064c085907706920c741b681fb02f2223c36a802901560baa375d05f01f2040402b86eb209e1e5c18287750f323064883817906e21b545e984f909ce11f48b784c7179a108c2a78dbe8f331dd41de8b651c4a46bc607888311122e54861880f0fb61b54a9b916f019634dc5c6479782120e0c18285a1077a1dd464883af04e207a448f8309056a1a8c05c87970f32) (q (ReplayFast.packedGroup 6 0x2574514812f1c8e1b32012c00917222b5a00dc3d70392339c00d8025081e2a62012c7670aba13fc9bb8779190637143b184fd22ce027403686f70a29006e3b3855d0de226c44d987790ec6459c28a4013821e015c00987d3003624a414b401b87ae072400d83bf034610ec75d8025175a0ebc2ce8cf9149a2b9200dc7d30a361bc2009c10f00ae004c494801b29b60c140048c6a803700245cc4013821e015c00d81a3004a10ec0098bad15d1004e9bb80130db510ee0d1802507ae072436281a3087600960128ae118ee0c141b99106804b168c9bb868f004a1b4200dc10f00ae068c294845500362eaa22ac01b08a91d8e2ae87630cea1e1a36dcbad0db51e663cc8bad15d24d145654799ab1e464c3dc479782622a5a365c3730d951df654685531a751bee1b98aa08da31b440be906706e62eec57146f783ae39b44ce4515a21a420a091c1230a291bc654987eb17491b160be859d2b1e3aec2208ae70776240ca3083af156d146e22a8a9713fa2eaa22ac3d7038e3aec1d78455152a2a6454484d785f6537222ac4552a762ea222ad06b11be22344c184550702339222ad53b16cd10ee3b3844108761b348338feb06de0dc44698aa329aa565c2a98ac8887716749bb80258026536c67d93c880270e04009401b8ef252dc37f83d10df615749bb8dc50ece1df43d580250702006c4db8a2b0d15006e2ce801b151e2a1c26b86c5193500963bc94b70dfe1b541e886fb0aba4ddc6e287670efa1eac3c686570026009454a89b70fda1a2c08595a2804b006c5478a8709ae146ca20401b8b3a157483588d520e220ccaac8336802715743bc87670f1a52dc37f86f70df637143be84ff00aa565c93186f10036004c01290f9028a10ec22a46f18b0e16141e895590d151b465c88ae08d1f2e4456f468b8efa17a668294b68a53043c54983d7038e2e8c2d18ba10ece15743f58373174a1de4294838116c2326c442907110661d9c3be89b313624ddc37d83368a532e8c2d18ba10ece4ddc2ae84ff0f1a3a841d78b710d56506c75388850b5620dc74a43dda1ae498214bc0090bd1068e00487b717222e62087c10f223a068a0fdc3bd07b9068e02b810f209e0a5c0fd81a3252e1d9c820810b0a522b94182868a8a531d9c294904083474a5c0fd82970ece4104085953b216e1e64a6e893905e60c1417c90711546068c5594297a09e4a5c0fd829715b631c418285cf17ba317c45e8c4c852f0a5c0fd43b389ce11f4158c3cf01ba0ecc2644297854254ec56c41fba09e1a3c94b87670b4a256427f818b24a2158c2df829715d225b451585e305620dbc36881fa8563494457385a320de22148508b8905611b463c694a90ce2171c19b429786e604cc14b8c7d060a29b43b385a50ac6144c62c807f09c2207c41580cb084a564c63442978ece410408585630a260a5c5348c570aae1f045fc82ff05f20ee45f38bf318350a5e1b98c4f20de338c442855717122f3c6008381052d1a3e9288c7524a22b7494b925106e6168c5248a4b18e641bc44290a1171230441d7818b079e35a413894170f26163c19087bb12e21a8c25544c5a19656da1b6c55d0ece5642087c10f06da1312345c3bd107a0f821b6c68b06d919362a3903e898b043c02b84c50c9a3074087465d808e0782326c13d0ece0494758810922aa56342028585008e10fe0c583cf087d15ee1e7930f01a60364a039590898b00242628c6d148253743cc830517ae1f6c63544c58fa600244068c6c89771d243c344778de24372087c0570d1e1f1c087443faab2279a1e9c75f22e50cde27f8a2b0b563f84a9c410f80ae0cdc087411d823a048c22943378d1e0f4c2629589155244446808337099e137c26c857a866f4444065859d1552172436888df111a1f7419b81d903ae27fc4ef830d0cfe278219bcd0100f6034c06585ab14562aa427f818b0b7e178c19b88b917a90cde2ae84ff0b7e04f42a484230b3a172446988af1a020f3c2d58aa903160cdc25f84bb17d20f2c36a84770cfe0c441c58cdf202610fc9eb457ba612312c0af8922898b0f5c0e68aa9261e34f42ce855d0a8a13142e487b9099e19f49f244c591aa13140698e9f23f6103c4b644c5a14241c42ce855d0a2a107c08585210fda45ec68343378b3a1724469833711a90f4e3478aa918f60d841e9855d09fe16fc09e818b1552297c52d8a2b0b56178c2a4842301961bb46329111098a22e45f1857b0fb9178e3bd91251fc2483a2bdc883110a0cde45783370975131626784d518a619f42ad841702be11ba1e9c36114562aa463d8a5b14be0f5c5718373026634f406991fb20f6107c29087490eae2f2c6588885104a1f741f293c721022f8c1798c1718a61b242f1436187ae0d82087c0570d1e0f4c494810e866f13fc2bd8477066e1652087c3d7039a3aec08784c515ce1fb4085865c898b1674a6b83731c5a2ba2087c3d7039a3aec52c8a5d18f231ec57183050b4638b41f2810f110a3264629440fa0f61fb21e9c77921ca0f4c0c587ab2ab20f5c5ed855d09fe16fc207813d13ae152432684c50b562482207c3d7039a0f4c0c587ab2ab21de487287e91a1e01ec207468f8f2e44c4347479790d2002434787970ef2214c3bc90e50daa0f5c5ed80cb18d60c142d184db16761aac64e8c0a90d32aa434748538fd2316a41ec88314a2) (ReplayFast.packedGroup 6 0x32f411c8f691e2e0744a24863d10a2215c47488c31036224c46786af08221054371874b088e167c7c8850f0666052408a8f5e89873d0c6ce89ab1f1a23846ce84c31e86012c3ff4a419e860f641fa80828fff039c8ff8e18898712547bd861511c236747a182a31e5a1a342618f890e26408441044c391c23d0c6ce8a0f1f1e12547bd84990c861c9447086251b3a00cc30a81d71e8634ac69780e71d76386417184c31e2e01641098a41087a20bc208889b0ffe02140a381c5035e06a434e879094833d0c4708d9d01ce38641718f170c861c943128685049e3da40738e19147f0d641728f72945340544224a0f892a3dec30a951d11ea23e442790011ff651244108f171f1208e49c182a31e5a28f46618e1891c336747a188e1141a3d0c24d89aa941b03b46f648e19e863e3477a8617051e3674018821f12b6213447e951d1f1e23844ffc0e71c31238677a8f43051e367410f803112b6211480082dd11c23cb2368c6d1126527f640188490d7527c60b381cc8ea71ec412587a703f23fe421e8761009e3dec7c887531c7d27a604e809900c63c5c10c89e892471c9449149df8c261ac2480c2e31c3123be3088f831c323e3c38584b50d223f0448088ef13be081c112951f13d3342c7b449df8c6e36f43308f17087a08f4a9049d98c2218e472088eb11da213c42381fd00023eaa4ebd33f00063eaa4e4d27f108a213c800950d20863c5c70c82452781271e22a8e18938b397c75d403d882200f471f49bf93ca026423293f2936f01049b349b18c721984466950e935703cc7c1499d857e3c5a4cbc7052675262e1658f8e9313147478b496d814a1a3471f86b1006a3ffa4b4c43d0c2a21dc148889901e225b407188fb1f06029470c89691e59260e31582ad275925be7c782691e5925b601c8ffd082125a623382dd1f1225763788f8e92930b747c7493385923862400c44308211aee77a81cf0d762002491c64304a2472a490c2d11c311a9605280a30d4920061048f8926ba3c5a195c32b10011a963528e18923311747bd45e185923c5a284ca7300fe2c0a036c78300d909a616e8e1884cf213c800927104ce09a470c80050bc21a440fe85091f1d245e4718d9c922b092412588aa8c83190402e81fc92130b0c70c4905842208a478b8903a6b63672473c3bb07823102463c04127c122e6a348b2c916709fc18d48abaa0a3e2207cc13d01f1223e1068f16910b2ae40408a9c90eb073c77a487385963c5a434c0d116452186165955290a70b647b9483da00a4cfa41bc7130c16572a419cf99082e102c61384e10f7520ae65294368f7701fc2ab9191224e1eea40cc06f1d6d205e6f08ee3050e3c82406c07f1b3a1fc6020921d01911fb6a1c86968fd7084c76b432f865e30b23f4c5a30d5633723f1cef31bd60a1c795456d82fa03442798809101627a4838856d28391f761e093e28fb722941e547c780fe01f45de47c582160444a4c83188f830fc475d47bba43e39323dcd0c312551ede26985728f3f139c8f6409f861a027a3ccc18b03c10e9606083a503211e5e6fc80ab125a096a0ccc5ab03311df63ca94808edb0ef4956467b88161b1a339c67309de19ec5ba44a5946612923b1cbb12b651b9631e86e48df700f43f840558eca015237bc7af28211bc630588c68dd70a2498e46db8682262a368c70b26a51b3610d94f4821f101c08743a78f560e9a365c03110c1171e3d685c68b03151c2c046c78b423012362c03316d11aee3088a468d530c6459241238abe048a347cde92acd18062f68fb68bcf1d7caaa45ada87e48da2a0cde9295d14a610d8d4e8a3b18443e2451b83b655b228ac63710e9144e2d189d8868b156c1a2851289fb3f849c4941288ab12d46de443b81c6355a20ec93b214d0f563898f88804b0f54012440fa3f610fa1edc76d08390ede1d78d68867701fc26a80fc86030c848f2429786720cec82041a397d610dc817410f8be61804354410586e6457205ac4070812206202bc3bd0f2a43fa012c5e70fc5004e0099297002600942d29581004a004c08783d71a8d0096009911d021e015c012905f29b602d41828c70816b536c452830518e500965cd8b9d20be0a845cf4013802600941e98013004a043c02b83d70d8e559405a800917322f5c1dd8540804b043c0098057004a0a5c0d18105076e4514085919b06020f6c3ba86cb28c50f6e8cd914502160ef41804105820a0ede8a2810b2a9d04168a2810b0702466c2ae85ad0fda252408243018fda2a6214bc7790f3e068c8a2904b067241fa0d1c009004b00940d1829707764514085919b0d1e0c0418293b686032e445714297a33645140858ba50a3a2a4a0d1c0250f6228346358b99147e0eec637923502f2220c36a86dd0dd646bca308c5b17ae302c35d877b040219c4a3b40258f3e00948a2907f06724132012d3a118d62e6456b86cd06e63fac44183d72742071c82d83b907b60c0417d8cb918160e041db8ea080370eec4d54013821e015c009801b125200943e98296804b00246378a41147e245a00dc01b0fa6068c0128767081e144c3cc440f8fa61b420d1c01b0fa61bc40d187670f2e068ca9d87d30de2144c3be41a3902e2a4200dc01b004a068c2ce907b20a9068e0d18c7b15c60eec2d1907b1209068e3b3855d26ee1de46418dc50ec613f48b386fb0a2a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4be414082d705ba128478b8e191ef6110c28e42a59dea3d0c1228f89044201e47c1832b0005091677a800305061a4c03c8d2b1a5e187c321871f048a09fc97c82810cc60b7424784a303b60e543d287910f961324203875c848b3d0c08a8003050601e47c182a51e5a132c7a182451e2e082438f8f83094201047bd81cf12be211421e853d0fee386412c92530ad62aac17283f507b25222122c71f0c86187c34981d9048a1fdc17186ae854b0a0c03c8f83000604547a184cb03b61c7c321861f0d2634ac697848f09460aa41ca82dd0f2229047e882590fed0a0e03c8f83000604547a18f8f0e1e0a0c13f82a5008a18ac9bd81f90e72081c11b8f1705de3cb466686910dc50bbe315804503f208dc1268a3b0b5e132c7b48f171a5634bc24783950c250a9613f8f8f1e8634ac6978ef525f20a042508f7b007e18741528f890442110c208947326790a96251848f072a4d746fc82ee850701e47c18f431f1e1c3c001811505060acc7c482a51e5a1a4426584a1145e3dec10382370886183c4d88f16854b01e47c7828305661ce40018f831e861c3c1528b1a856701e47c18003022a3d0c9bd82b309950a0e03c8f8300063d0c77a82831f120884195c0f11bda128416ccd551ef50a0e77a80791f063d0c42980791f063d0c7c78003022a190478b820901e237b425082831ef63cb44af843d13910a0e154884105b2096452040798006126c6f68f4307fa045403c80030c560114195827f03f209347b482371e2e126c7a1828305b2184e1ac8f728657000c24d8ded09263dec01c8f430c263cb4052832b0185184e3098f8f0006126c6f687571e85184e00180790c560454022849b1bda124c7bd8039092e121c6958d2f0c263cb415281f9049a0e545204613814a20f406140798006126c6f684931ef604547a192f913fa01e47c7800309364be46f684931ef600e47a180e30186386405286e480f3000c24d92f91dea37b42498f7b007204547a186bb108a212c427880501c6030c70c8005014a3cb416a8f1704124cd2001cf4300f23e0c00184cb81e237b2001c0791f063e343098f890c163d0c389800309963c5c10a863910364064438c2dd10a703ac70c481b81d6206a372c2dd1e59132e7c68f4305c6386416b8f2d20322282001c61300f21cec7c18f431f1a3e2438981151f1e1a24001827f2032132c78b82150dc7115431fcdf91c31132e7c78f8305aa132a001cf8d1f1e1a2403c8cbf0c261cec7c18f431f121c4c08a8003008a075c31f86f10156017c47a802911961b8c78b82150dca135428a46e380be01146958d2f046e02649f0856902764fca03ccf8d0c263e243058f430e26000c08a803d1bda0a443718f8f00f23c5c10a863908a23cb43abc2dd07f91b8e7c681150006184c01e8ded0eae3d0c1488f890e261a2431b86f111ea23f44279001119621c44918f17042a0f9ca8686e3060e386479683bd10a5248e0228063046e02623abc1151e8625a448c403d9f1a3e2424a803d0eae182c7a1871300f23c5c10a863908a23cb415182db049a210216dc2a305b6290203cc063046e4daa01ecf7b1f1a3e247a18f8f007a3c5c3ab82150c6e182c38986f100f223e201ec0451f1a3d0c03182370132025421e803d0eaf09fc4cf9018807b182c28a86f1045623e47b48ffb02ca00f2309c00303ae0454312937b0c260ae4491864311d21a7c2548405260e181c3ab959f0aba449419e878a9247184c001811504a218940228d2b1a5e248c39b84a9260e118c342860125ea567a491cf430c2637b408a800304a2011423383fd11c3017c04c4613822a000c9bd827f1f1a3d0c1518f2d0d1a4d7478b88e111d23e0c38a892304223da419f833d146e3e448818e3f0c264c1c3588f7b11f225be7fd901e92473d0c08a800311c223a47c1937b03ae011412880c512ea03ac70c805f27c2042401448e988ce248a470cf43000604549bd82a304a24d7478b8f8d1f1e1c244708737161618fc108805f138a3da2470c11526c626da40dce1905ba3cb4228c68d17f6543a001cf8d1e8611447c187151dea0a3c30b881b1e2e08244678f8f01d6386416e8f2d0d1a1ac447a88f9200221249ac800312b5233e104828f0c2e546c47a88f9109e212499a800112b5206e7c68f4308a23e0c38a8ef5051e185c40d82e305ae386479688a18d1a3fcc51e481b9f1a3d0c2288f830e2a3bd414787370c7e0b5415b8b1a8c7f3e3c7c184cb9c32132c25a8b3e88a33e347a18ef508a237b431f8f170c823e24389822125da1a243468f8f05ae3cb231fc0371e860a3c30b820912b62114426900111fa3a2c31f4641a6ba045231fc0e32a3a25ba228cf8d1e863bd41478617022a12547bd803f06c63e24389822112b6213447e88cd1bf90d8e77a803f1f1a3d0c14786170cae1ffc78b820912b6257c4f98845109a153c42788fd2a3a3e3c1b18a291e590d8e26780731a5234b416e8e19266e190431f8451114223041b182db1ee51ffe0318245136d045608a8d9d1e86130c4d546af9fa20b843c844c38936283208acd9d1e8604545064269a66e09a208acf8d11c23d0c261827f203236744d58d9d092a3dec08a8f8f05ae0b6c78b8f731aca3e2465e844786b23da208acf7b0c2a367408a8f89045a1056a82882128e6265a08ac6890e1200cc30a84012706) (ReplayFast.packedGroup 6 0x3864135885f03ce07447bd41e7807e079a265ca351dea0b1479682890c861c9c1688e190a7a21144a181cf1b3a3dec12b81d188c637ba0abc2cd0c25045601a82cb000500d60018f8f006a04544c18d9d02ae3e240e88f1704360a7c6f68d651ef612d624980ef1f050a7e31b8d9d093612847c18f7b2a0a1c2c3078e43104107460018035022a260c6ce8233145e37b4070893282af000c01a81151306367431582ad1f1e28d41258ded03f23fe4352804f1ef638fc20081d11e5a074c348829f1e2e18f444b88512686085c7b4833f064e3e447af861902ad0a7e08a803500060ab4315824b1f65074608a803500061cacaa28a3a822b00d47c780031dea074414f8f89022a3c5c25a8e1905863cb41438ded093612841ca8f831ef62264385844311e2390225acef5053e3e2408a8f17041e184401a8f8f2672214444983951bda00dc9a643958c22126c2508f831ef600fc40041159f1e0a7c7c48ef50c22074401a8003022a3cb41438ded093612847c18f7b007e110c208889111961b4214fc1d11dea0a7c01a8f8f00061cac30f84cb1e2e0e5479682871bda126c2508f831ef614ec6ce845904ae47ac35795531bf2386425a8b048a77187401f820d00b21114a719334872b000c01a8ef5053e0744265872b0d320b0c87e8e19072a37b46958d2f01c203946ce8f831d76095c2338e1f26e202740b481590c8a0fc48d443958b5e00d478b8d2b1a5e123c1ca87a51ee640e41cc853a89970b2470c82bf1e5a0a1c6f6849b1f0603a416cd35d1b39074677a80350c123e2430884cb1e5a074478b820f05b237b414192a926210b6624d84a105b23e0a0e8c0350d7636747c78691053e000c0e8849b0592010447780c88d771b2c425880511320a0c4108f7b0c8312846f646099dea0a7c01a8f8f00061cac2658f2d0d22182410386411e2e554c1068d9d0d5e07466f686a503a11abe18d8df907d20bc2320c0350c3e000c3958f8f05922d6470c843d2086217c4318ffb100a0a0c6f684a11ef600fc30e84108c133cb47c7884104ae08fc6ce8f170fca4d0c6f688510942211c0e78f7a8997000c01a8ef50586386426595171bda1a9401b80c31006079c7bd849301ca3e0a0f3c8490c3a079a265c003058638646ce84cb0a5303846f644cb800600d41618e1909360aa60748f82853f00d47c7800304fe0abc14f8ded1e5a1a9434881d1aab60a0a01acf8f00063e34344803504fe0aa40e88f2d03a60a2c1448ded1dea28d49f88249275a3e247c88ff90bda182431b8f7b080210549ad82451e2d10567c68f8f1f124d6c78b84cb00b618fa0e8c27f1f1a1a2420a824926f64eb415f8ff91f1218243178f171ef618dc1618f9103a2100470c805b0996091610c8f69067a0c9c1228e3e89971c14ae544159f1a3bd414995171bd90cae30b868905663dec19584950e0e3e0a159c03f26990aa601a827f1f1e3e3434480031b3a0aa41598f2d03a60a2c6f68a351f12182c31b8705082a3deca8280a100664914103822f27be3da47c883270e7a3d7a20aca351f123fe424a82331f063c5c2258528856736747c6868900060afc78b84151f12182c382821b01420cac6f682b305dd10560018a351bda0b0c177c0e11c310aa66ce8ef505520bbc78b43d981420cae24a82c3138e3e0a177cf8f041a3e3401a82891e5a00c430b82b3269a3862159c2c300050aa67c680351dea0a2408a8f2c8143367420a8f7a806b3e3c7c68003006a3e2437888f511f240047fd80a1055236741598f1705de3cb4821933f1c3202946f682ab1bf10bbe1248e8f053618bc31888411f223dec10c901f1ed20cf471f42b3857e3cb48218932855302847c786f111f6201447c8ffb11ea213c4108f7b0552238c78b42a9800608cc15f8ff91e5a0aac6f680a5005a030a050cf8f0de223d4800884f00063bd40508f2d208638641648f17041e5432141c0372065028637888f910923bd43658d9d11ea213c00181151e2e083caa593391bda386414e8df8806b3e347c78003014228d4312824b1bda0a0c6ce8e8f1e5a029499f8863100a030c01a80391c7e3dec1a3930708c616ac8aa809c8507000c51a8ded1f1e00b4141824b0c4a1a2415f829b1e2e07e44208ff903a218f402782171ef638fc7b484010c2a0cfc1938f91048b3d7c0abd01f0e7a2052050cf8d1f1e000c77a82451b3a02846f6803702ae0a0eaae8f2c82cb38bc06141579dea000c7c78f8d048a36740508ded006e095c15f82c31c32028c07280c31f06200c2338849013a552caa9816511ba38fa050c2571dea185c3448d2b1a5e055c79682831e2e18f41548e19208640ac432955311fa28dca8d8f8308ce26dc050809c8553185c02f93c1136e10f42318f831ef6546c01f889508210a0e16487ff1c323e0c8218ff12a35055e12b8ef50c2e1a2414e884105860afc70c8f172aa618f41418f830e0e546c25a815711e90a0e12b846726de0e2404e42459dea185c7c7800305063cb412282a58062185c1648e1926be410a141c617022a091678b820d1cb9045615f800280f318e438b860f08860a92001cf4300f23e0c1418f89048a000c08a84cb1e861c5c2508a2f1ef6081c11b860f08863c5c31c82a58cc223ac476884f112607f4000841085070acc122c28300f23e0c0018f431dea09147c48717054a)) (q (ReplayFast.packedGroup 6 0x85c13f829b01763cb4346830b1b3a000c0098bc51786063427188df1f06460c3ae80fb0bca3e22106c0a50076083205dc30b00060c6c13f829b017603847968e19072e0b447c7405b9e2e029401d8ded1f1a3bd414988410576552c422884f0586116402d8e1888b30b1499a8f8e841b08346f6421781822102106c00301820c3442040a580763c5c3b4820d042e36743c88f8d1bda085c6ce82f31ed21d5c10c827f05363e247968625014a116475d878106b226b23c0cd2f1a5607340af816912524d6471f8781260e217c7c8896f1ef51da678b82171b3a083478b87691f1208647b4879186fa1a7210bc2171ed23aec1f8838303991da6186937a841b3c5c77a9553041a367475d83f113e11d7602288e908ce13dc04c88e127b51d5e9d6937b0c5e1e223a9cd6d1b8203bc75947318aba159c801471f8b0a1f42372c58524b11abe0098a80882b161c5f743e983920cae09e81b8807700ec7c682c51f1e3c5c057829d08be24b402082c31dea367470c820d065507465e280131615028661e8013169900ee0508f8d1e5a00ec1858f2d1e2e3e341f48ef503a20a246fc8841041a36721f4cf171f1a28d40258ff91f1207e47bd860b1aca074c2f68d9d082a1abc10c8f6883a33cb478b8f8d1dea0a244209553041e0fa47c481d105e100ee78b800301720bcc18d827f05563bd401d9553041a367434ec9f11d7500ee0098bc51786167427194f90c1a14f401d884512b50c5e34e864b0fbe1c02050c3171e2e0b147c78f8d015e0a7449680c91dea013402086171ef6367410680a11f121cbc29d8f82862f0c5c78b82ab1ff23dec51a8f891f1a24b40e98d650e62367427895208dc7123481b43178dc60c5c7c68f2d1dea0a2442087c12aa51b8e18680031f1a3cb477a80130512020a368c2cb058e3f2a358c625202d082e1058db71e11082e105820d0ed23b8a105cd7704163632322c6450d623d941058eee8d9b1b347bb844b1b251b3622184451b2d1b2e6bb8d9905123602358c6b10c8918f631e8f7e8d771aec7778d77045e3b8a35dc6bb044608946cb46bb9eca089c6c646b18432083c77146638c72184432f92c126210a9e1538663041e086c6bb46a59bfe0a2470146639dde365c1068f128c8b3c4c76982251e1118f679282891dd918260748e0482d305a40ac85488803093c1fa439588020e522eed38303f20df43b2878889973a243c744b58b7e56aa247d1fb0371100607980ed1bc900de01b8d9501d6354a1f6c04519e903e60de80f8800f001c64b43959a9603c46d042ef81ce03b46d5428380fe2f32135d00d289109161228d9704523d92122c22d04563632036c6490f0a01b20f3c28f1f09073e0318041137d030e0618d77045a3bba061c221043e365a000c3ed11ea23e44278849039e256c78780012669028e30b8ff7128500de07980e71c2100d631e8db5268500b60ed8fe08007000c01a802d0e461a4c01b8983055a18ac6ce86d301863e24051821b10e5028e001802d006e260c6ce80a31bda12d40018035005a00dc15689831b3a1c8c31586930da6030c7c482cb0c123c5a061c6430ea5028e4c18d9d094228d45178f7b1f1208cc48a860f1042553478b4037806a000c01687231a5634bc77a8037040e21840518d9d05963c5c1078f890c3e11643fb843d08d2118c3c18f7b0a92132c01f861d08223cb444d8807018637b41438282818701044f240a39dea083443940379dea00b401a80030146367406184cb1e5a079c6f68037050e0a0c40188491f56073c3088f7b1f12095c23187f683cf0b2c78b8ef5091e0abc1688e1903ce3e2431c839529e23fb20f3c6930e46187c321825726da198c22c93b109921c02061c02d006a000c249849b1ef637b41628f2d050e0a0c95481ce814700d400180a31f0603a449040a39dea00b4249849b1ef637b430e84cb1e5a0a1c14192a9262900b601a80031f1a00b47c4860b03a637b40f3826b040e09146ce82cb1e2e08647b480a31f0612a438886311ff23a3c19e827f12da3cb2051c035000609146ce81e7008a09ac1038f8d005a3e240e98ded05a20b1470c8f2d01460a2c9ac8863100a030c01c891913d109ae00180351f1a00b47c481d31bda0b2c78b863905963c5c1688e19058a3cb4346828b205509160168f89000600d47c681d31bda0bbc00182d10069079e0168f89006a000c77a81e7041e21ca0f3c003006a3e340168f8903a6079c6f641d38c160b1479681d30d1a09ac77a82ab0bba081c9ef8ff91f223dec20082cb1e2e18e412245dd84d63bd41628f2d0d1a17746ce82cb1e2e18e415582cb1e2e0b147968df91c32029c48d8fec8bbb09ac77a82ab05963c5c3228f830d9a17744768f691126091c4108ff91ef5191624a86099aca3dea2eec0590d9a112c47887fd1ae60d5c71f83311ebd09ae1658f17041e0b2c78b8639058a3cb4144868d205624820b2c60b0d96212c426889911fa20843588f7b0e22045624a8f82805b3e3401a80030e4e190c08a8f1703a237b42ee87a704d6000c01a82c51e5a0a2c052802d02c917760018035022a3c5c0e88ded1f1a3bd414984cb2abe3cb2265c003058a00d2135cd9d11d2118c25440c3814a0a2c06141e78526552c4258805050617720e8c6430e4e3e3451a8ef5058a3cb434682890996081c1068d9d05a2) (q (ReplayFast.packedGroup 6 0x3fcc8214079848a3cf4798822f1b0500ee0b3928c806f030c76e8d83044e3cf2019c0370136360a00bc03b1ad90016006801701910006019820700063e3478b8013000201e47a18005014a37b414881571f121c4c10b8e19022a0f9c0b241579e8637b410380e31c3204541278e92822b3e347a18ded0522000c0098ef52a960b744238f8f10da1c2418340a59e863c5c7c68207014a3e2438981151c32055c05d8f891e2e081c77a825f04ba01041c289d9087a494a0abc2071e2e3d0c7c48713022a386413f8df9250504560018013042e039c13f899f1b3902967a18f8d014a1c2438a8f8f1f060b7470c811502ae093c16d41579e8612541b18f7a822b3d0c14783c308023bd2052cf43040e055c70c80bb1dea14546ce82591d25001603c8f430006004c7c68033040e3cb480c868d000a37b492b86eb20023bd4076886b1b3a0c1c12883d4800b01e480c8f2d1e863c5c7c68033040e00147c486390c161c4c228400580f2001415b8f171e864064000800300263e34019820704a2093c6ce83f50c120e5c70c82e51f1d001603c90191e86000c0098f171f1a00cc10380051f121c4c05282170c7e3672002c07920323cb47a180011e2e3e3401980050e2a3e0c24a8f7b022a38641c38796822b406479682070c1214f46ce884504a221d2002c68d0006004c103830710de21ac43687ef2002230c13680050bb607f203cc001061e00ca000c00300263c5c7c68033040e00047c480791e861c4c08a8ded0522038c0418e19057a0ae40b2824d1ed23aec0ea861282cb038c70c8003002636741358948822b00047c480791e2e00cc103811501763e347a187130c1618e4796901908a1045608a800100f200cc34e825c822b00047c48f8d00f23d0c389860b1e2e00cc10395d11b3902967c68f430e26000c0099019014901e67c680011f123c5c31c8003002600cc10380791bda04541248ef50526552c04188450576213c0b2870504d23e3a0b2c2930cc5045603c8ded1f1a00cc6ce81150006004c0b28f2d0536030404141658006004c14593f6822b01e46f680011f12000c0098f8d0066081c77a82932a96020c42682bb11fa038470c82dd12b901e6000800300263e3401980790492010422f8ef51e5a0a249fb40799f12182c78b820700f20aac02591ff1c3204540b286391982198479688eb058a213c99c8f8e822b3674a82844b022901e67c48f171dea01e40b2c70503a63e3a03cc07902ca3cb41628f8f0d12242410384551b7a14747c184b105df10f427b41659b3a0a24346816480f3182c0018013040e0c54041828903a63cb47c7868907b1000600180131f1a00cc03c8f4300021c247c7842d1bda0a4404182bd0572094416e82ef1b3910b67c680791e86000438a8f830e123e3c01986830cfe17941288d9d0c1210b470c460981ce3d0a000c0791e8600cc00180131f1a00046f682911c12020a000cf431e2e3e34103815700020e0470c82511ed2367405d8f430006004c80c826b147e3e3a2f2c4951ef63d0c00180131f1a3bd41478083056e0b7470c836381ce0d8c6ce40019f1a3c5c7a181571c32000c00982071dea0a3c04182b705ba3e3c00088cf02291456147800300260e5c4a44157840e055c77a825101ce36720abc00300260a3c183886f10da1fbc46185db266d01e60198f1700f209540ab8f6880f3092c77a82571b3a00c47c68617040e386403c8f2d058a4d347c74079851201e21f3c24d1d25083670a82851c0502ee05782a31259026e3048f3a80f314f44228942807737040708dfa806700ec7c68f171e8600cc7c48215013602ec0228079108208346f682b901c6386416e88e11f1e10f428a420d9e863e2410a88411f1a1c4c04d80bb0c1600f41518f831e5a1da4346843d136101e601d8f1700663e2404d8f43042a3e3405d827f05223fe46f68f7b007a01e47c140bb9e8608547c687130006004c77a828f10820af44ec8307087a21bc9e087ef07ce386204dcf431b3a085402c88371f1900ce01d8f17041a3d0c7c68003002602ec04d8841006636742f28615178a0df43588ded05723a4c1fe46b190820a8c1338f2c8c2b1c543848f8311d23e3a133cf4300260c1c133886a8bcb00cc6ce8f8d1e8602ec04d88411dea0af42f28f83092a0d8c7bd45e581761da421e846312be3dea019c20d00063d0c7c685e5141a03cc7c180130176026c1cb8f8f0d62116c7bd80330c2a10f442082a31e5a104413388908bcb3e347a180bb0136210477a82b71286211442794491f1e0b744ff43978e1209aa04dc2090426084477a8d9d1ed20cfc19e83271f2238fc7af873d013610f423186fb1ef508367a18f8d0e0608347c4873b0e6618e430582151f2a197c70c88eb109e400448b839705ba00f47968e8b1bd908367a18f8d0006004c33e80bb013621042f28d9d041a1c947c1878110e20ae23c0cf831e861da69e088528bcb19f404d80bb0e0609ac7c787251355026e6978d2b0412084c1088ef51b3a3da41c180450f0a1e0c04d845980c23fd21cbcf43042a3e3400180131dea0a3c42082b705ba386410bd00d07cd08367c68f4301762104381800300261cdc7c7846726e6386447093c1008a0af205dc27f05220a3c6f693831de9029680688e280b709fc064403b841a029401d8ded1e2e3e3400182f300b6) (ReplayFast.packedGroup 6 0x469c2d384b10ba2133c11682a9165a099c59c42a98f2a130ca9782a8845b158c8d39297105e08b2287c82f2b0e143c5968b39060a0dcc099881e8a1f1e5426187e72a5e2c8a261cb210b9e2cba116c55109f22ca459f8b35045a2d52258cb2b16822d5c2e78b5288ab196c6ae4267860a0dcc133445191722ca21f3cac3184e01fc1f34447a47e4892032c0651fc910b64988401902203f21a1c34327290fc62b787dc87db54ec53843e7818204cc1ecc551022237dc0c843d5a56a07921cbc10b022239cc61d43958aa204440a64385860a0eec1f0429f853e2bf21b1c5a52b010c6e5be801315e90c1e5bc801315e1097e3ca825f0f72241a172c56523b10b8e17e80c11c4620ac6dd42e18b7a46ea16fc3c117050b6e27f87ec85b31ba40dac1b303690b5e3ca877d0ee624bc0858111121a39cc12f83b318550aa62b98b22854b044496e915e84d70eec135429f877604dc1354293868a2bc2135c6ab05f6518413590ea84db1b7453d426b8ae2447a134d53b16a9099e09989a12101097e36e84db0f7909664fb8b82848b229454542358a9e2c42116c4250b6a1dd492a90b68453167c28740f181d603c46a2421f81de36a2001cb0f29ba2c32000c217043e000c18d82291f1e087c000823505863cb46ce82af055a37b477a87e50bc108a612c821e8007085c6ce800300260004114822d1f065224077864108dd08b6116821e8453367410f82291c32085c0018013000209541168f83291203bc75d8ded039a07240d682af015648f47ee422d8002085c0018013093637b406093f6842f085c12282c90469085e0008245042e0b8c7c78f431b3a099c7c4822d04bd099e1228d9d0c92182470c87e104860b7c1fa425f81da0a7c6f6425985a208d2122c21f1e2e08d41668f731d760fc422342359b3a3864114c2a90002126c294421f9b3a3d0c4d584c30001085e6ce89ff1e8505b6366816c8423549c89290c883fb380c1438dfe82af055c6a5416582ca26320e9d3cf21ad05b67be8d9508923dd20add2c70b29055e6c082871aed04560ab811502b505ae04e91650ace019423541658026284a0a0c1412a11057620384090ff5055e0ab8daa82b738140728f3a82af375c0758de4828b118c02386851be64bd4300411581e2038c7084007800e33ca061c211042a3d92053c3951b06375c0778f3a814733c440e8c9681373bbc6f382871e4d00eeae38dc0802300440a24001800200ec04d82bf1e860b5470c80e3017637b204dcef51f1a026c01d80010146000c7a1828f0c2e0b5c7c78709002605aa051c0a31de90296233809c814704547a1409b80760afc000403d852637b201dcf8d000200ec01e809b1e861c5438987091f063e247c788e905c627fc6ce409b807a00ec7968f8d0002262c381868d0e0a1c1c7c48f830c920b2451a87a71c3237b421e845b014e0a2c7bd826d10b621da01ec03b1e5a000c0098f8d00023bd4144803d1e860adc389870901063e247c781571082087c16c403d800200f47c6823f1f1200ec382898a807b3cb47c68ef5051200f40528001131600f47968f8d1dea026c000403d8006004c7968f8d1dea0a2404182bb0002262c7968f8d1dea0a2401d80010e0a1c1c7c48f830ffe0a946ce403b800200f401d80a3046608dc11a8d9d07ea182416f8e18814700ec103803d1f1a3cb434680030026000477a82890c2e028c7a1815b01863e3a0abc24302ad056e183886f10d6212480089d68187030c120815785c20fd2061cd9d0c122402051c207047a028c6ce403b9e5a000c0098f8d0002030c0ab8f432032056c15c815d05c6386451e816520023e244358307045608b47b48d9d00763aea0aec1571f1a030c7a190190006004c7c781651f12182c0ae816b860e21b4461951c82bb3d0c6978d2b000208ac1168f691b3a05ac031815d02d905ae1f6800082cb0004796803d02ae3d0c80c80030c92099c1be89051ed1056e7fc88411ef6056c9c193811f1217b4116890282af3e34796803d0186055c05287c106163da47fc8f7b02ca3e2411787571b39059651a815b91ee37b20abcf8d1e5a09fc1458ded022f012c2ee40c39f1a3cb40008ef50512030c7a182b71082045610f82210229030e7968ef5007a00044c58f8d05120004052809b8f82026a052c30b1081026e7b4828904460b1c1648d9d07ee38640318fdb208638fc9b0885e807b000401e809b046608e411b90191b3a182470c82e31f1a3e243058f43040e000c0098f8f0c6e045c183403d8006004c000809b014a3d0c80c80830572030c1718e1901ce03ac6ce8f8311d200f2061c0030026000404d80a52032020c15c80c31ed23d0c6978d2b1d7607344f8815b02d6367432880e70fc23862061c00300263d0c00080c3178a08ac114811585b23e22061cf8f1e863e3400087330e6e1ffc5078d9c814b0004165809b1f1a3cb434680010592386406180a5022a37b4145934110ca23f419f89df1f210456155831a818700041648e191f1e026c7968f8d018604546f6828b2682219447e80e101ca1bc46ce8f830eba3e2208aca3527be1e22061c001014b3cb400180131f1a0c34041828b1bda4e0400285ed0409026e7c68f2d0006004c0008ef50512020c15b82cb0006004c7968f8d1dea0a2404182b71f1e3e3414486171f1a1a3400082c91c32)))) (q (q (ReplayFast.packedGroup 6 0x3040c8810b2b1a09941dc838d176a0d3c3b7834284cb04f409583af010603040c8810b2b1a01cc2b58383034204d445180cb099e137c1d282f305ee1dd43ea86d50e6a19fc33e8bbc82570e0c6fa40778f2a015c0d083a9039a01dc53b86a90aaa3ed495c853d11ae0ee43a491271f7636c40c28b0080ef00241d780830f2a166c27c854d1f6a14f446988d511be1d243a5907110ce42848c18e070d4e01bc132838f07223eec95e812b030a032c16a82dd00ee044429340778f2a14f42cd85b1129e254c54e80c1283a0bdc3ba835f03220a540bf818101ea230431d8077115917a63e281908bcb249c64489308167166c835806f217d015e0d08057016612c61d484b08167015c82f81a101660ea4620826b80262d42059c05703420ea4050805707520cb435580b304d6135c49487e90f2a06845a2859f19b509ae02b80b30752135c0d0832d114a1794097826b164d17960d08a7e89af06841f2cb7f00262bda197c8a516e102ce02b81a1065e02840d08057065e0f945278a5301650cbe0d083a907ca015c19695891a02032c26b832f164d15be2c3914e865b1794009832c87cb0ea402b83e50a1f0684593953b14fd0f960d080570752028400983af01061df449390c300261e5493a892b077230b406e813480af417c02b83a90ada143c1f283a900ae0e5c16b85e9077e0ebc1e582fb07c2220c67c8feb218615c42b793a88bd32cac4948d9f1871143e1f283a900ae143c009852a8a1f0b5c595850f15850f9682f83a900ae0f942b6cc4700262d5a1f2c3a900ae0e5c1f283a900ae24a42b6801316921664631456dab123404065856c87cb06841d4805707ca004c5618d3d0a8e17a48258767067252622f4d06b11ae449c0958013187214743aa915e87cb0ea402b8b2b075e0f922b6cc391cae30c2295c13115050a7e3578ac080af14ac14f80570f2a429c49f90f70262004c2f48a80853f14ac009905f16aa417c2958013075e2c7c17d8105150a24a45a5829f0ad60424009899b0b3604f4a6b856d06e21e4c5878c85087d17a64948fb5168d14ae1d4905f0a5618042f48b81114a2ca22f4d05f0c021e54295859b0bd20ebc04186ab1c0e249c86190b915dd18560be92c311aa41c44858615211914ae3008639143228741d7818b01062ca4295856b070604f44948109186e1534a0788d511be41c48c1958903c2032c6429557074914ae31c8b290f2a068456085550a7a1d2469e906d07020ce4acf852a8c731e542cd85e9075e020c3558e07124e430c49586391a022c8a31cc59b075e020c3558e07126243dca488a768c03180462246158216184eacf80088c130f04a4d4601965a17a61d78413010517960d083af163117861c08765250117764948b4887cb004c1eb8a8307960e5c2aa813306e60bec1f291ad1116042c87b8fb50bb904162aa8105281d1776acf8b488bb715349a345cf8ad60d041a1816e8b7b1de42f487590d150e9e0ee81db074d15ce0048c348adb16643558fd71f6914f62cd907c8a1f41ac46a90710a1d14ae83588d520e242841d78083001204448bd948110262f12294c1dd03ae0d3a28ec1a50011145610093d48a1f05f48469065098514262ae913b0a41130e83d8c38897f0ebc53a44b1987e004c5a7443b85f2550a209c5a3031a235483890a1158d099e1338509010229e212cc01304b10e1621d8d4c84cf051c03e850884bf1cbc3c4422daa760f2a0d0d05f045a15948d38e3104ce06841d883e6834308b42b291a71c62068400982671866229412f42678342097c00985a7045a15942e884cf1c62099c2b6832c84cf097c0d0817d002608b42b28bb31c6220bc6228c251cb6153c4948c3684bf068400985a7045a15948d38bb30bbe38c45bd8b810762004c5c28b8304be0cb20d0d05f0826169c11685650ba2133c8d38bb31c6220bc1338b21164621a45968451084a12fc45a884307820682133c3b10826169c11685650ba2133c8d38bb304ce0c141c28b4129ba2d0a1c2c26729720e12133cb55167e099c5a944138b4e08b42ef8e310aca2ecc8d38aef20be2be41828af315fa0ef473890e887cf2d040098c30872f310c0098b5285af2e0c0098afa85531e543db42978fb63002116c3a90459099e3ca80d1241508b62d385630baa070c928911d0b4e158c2e884cf234e4a5c116826700262b0c55d8ac1158a1b743ca89ef0659099e53b8a83150a0a84540422d8b4e158c2ea81c3045a099c2d180130ac6469c94b882f05520b5c6198c29072e30ec2d984250aae01fc0998297029a2ff482588230aee104a16bc82f0ac6469c94b82a90b460f9c00983af05ae020a1f3c0130b4e158c2e884cf234e4a5c4178c37184a30bcacf82970ece155c03f810b20961e243b78657026614ac2bb8bfc8553004c15483e7185201fc09983d901820cb21f3c11100261e543b9832c855304442a884f900263114134cc25185e16d403f842502661dd491942678026169c2b185d1099e469c94b882f188630c46238c270dba10942ab807f04ce30e4acf82970ece042c825878910661dbc32b813311624b3c295426780260f9c196422da52e169c2b185d5234e070c258822d04ce0a5c825876f0ece41b42e884cf0a1d099e1348b28845b4a5c4178563234e169c25885d1099e08b45a382a9169508b641792970ac6) (ReplayFast.packedGroup 6 0x4c500812d10820c3c0f0800b07f506461e484e3025641ac46f918306fa04140c883cb09e6032c836922883230f24004943f20d6235485088d32186004c3be812d10820c3c1fd800b03c2009c204801500f6067c0c883f283c315741be80090792062c0c1943f034a151c8929229255e4f320d2c5c724c61e32096c12d20d506161db858b0792505c19084ed280e09c4004943f03160c2c2df837d020a06140cf922905da0b9c0a1936b0c9e040c48f8fe309360ac20cfc0dd00f6114a0c2c00903e20d4c02482b483071ebc908412baa8a04ac4b18ae712ce0f242ce800915ca1e543ba8185061609c4a0b83210306172446990c30faa1b5417686f308a506160958ae70eea2b943ca859d156603040c185c90c1a234c46a88d7218641c443390a10faa507482c8e070daa1a242bb817f03021a8c35686f70e92062c08580c112c625944b089670b6200241be959f06a60d3418c81df06420c8c2a6874b022610ac42f826f052a0bdc55193cd24c607b489284af03c1060e26f84d9159222f4568412baa8a0f24004837d22560fdc1fa830b030a063446f918311a6430c2718009287e062c095896b07962a9406084f322c6032c56592290ace15142a385810f1e060c33787932422402a0c8c6d51ab106165748413156d060e3ba892b0faa2b4c36a92208257063446990c3001250fc00984130f2a2534005892b0eea2ab492480dd0daa48a41f981430b06120c1b641058e921d9c0d2831881eb04f4a3d811b0242114c3b14057a33630da004c3b10342002425880570012417c1d4856c80af00241d783cb01ea004c02b83bd05f20f8444590f71f6a177207ac00901ea0ea41d783cb16562e0c0be859d231e20ec838941c81eb015c00483af0752062c0848d012b120f3c1e58b2b07ce032c06084d9144204f450f89e702420b64ac684791871015e02b8013001214aa02bc00907522b0c0998b2b00ae0b7c5c182590986067a02bc00907522cac2ce8ac300ae06841e78d3d01ea2f1c09a8bed01ba13641f340f5830a1d243b3851c80df2bec0888a968013417c0d0800900de09ac037905f034200241d48c4080df417c00481a1075201bc26b88e7065a1e5485c8941111a2294a0f8b2680df01bc1d48009065a09941c1856b0342059403b813d0316042459385a30182562468081e1019630b40908c8502ea2f0c039808f05ee308c07a84d51012270c4054077931e004c50a406f875201bc004850e80df002403783a9065901be00987950012015c0d083a9157e01dc06081a1002628545098133020a30d43b3806e820b004c0d0857f02220f641528749032201cc03e807f06de20c45e18c23016722ec33d91d680ef182426b406fa9320ce42ae84ff031616fc2d58a2b0bc6171c3c68669066d0026082801320be002403780770166166c1d78b1f077624a421d854d1695041682f800900de01dc1d783a9165a020c0598513125241c484f8c3a80ef0ea403b40b380de002482f83a900ee02cc0098441150902ce82f83a900de002403b8b2d158a166c30a407795fa004c5c2406f8012166c02b8077075e0ea4037808300262bb41df8cf9215a0f7c3a4909b25aa0dc458b8553108204940598b1280df166c0378105077e33e4a0f410580ee01bc452909b12521aa2037c00900de004c1de92b90a9a154c1498af480df01dc00483a915de0ebc3ca859b03420e0c494831b0a9a3ed429e88d50e9241c48508e07039201bc06083910322042c5f885cf069d02ce0c2947a80ef002403b83af016606841eb81c726ee166c08283bf211242b464585e502f6060c703828f052201bc1c78393072233146e18e511d2e0d0439e831f1c5621e444c86e3203e3af2082c01307d901de00483a900ee0ebc1d480830012091483588d520e203040c8810b0222184a03bcaef073e29da004d05f00ee0ebc004810500262c7c00989991336042409e818b0b3615ac4948b4b0a9a3ed421d88df077222349e389e706e23214587410580120ea41d7807720be2cb404180c1027a166c4948c3b1f6a235446f907123060644085958d00e634041e78c3309b2228a004c3af00ee417c0048013150a2c7c17c81048013417c03b83a9158a0ea41d7808320be01dc59680c120d604ac46a8475001104ae3b384ff20be0ea403b8b2d0aaa2894511818b0b7e015c83588d723221bb4acf85ab068a28ac61983390bc604ac614407780ee08b4084818b075e004c68083cf00f60b6413283bd2572153458b42d9870604f43b381251d625634294804713cd099617c94dc845b0ebc03b83d70f2a166c02b81a1016634f4a978013215253743a482f5030a29ca059c013045a12fa03bc0770aba1d9c0c580b3027a0e0c08481251d6205d429484050cb902ce1d480770ece015c0d081cd016629dc3ba85552a92503c1dc88d71f76449c0c28d6b160102ce0d083a9039a0ebc04187670aba16fc2cd826520d602cc46a838f0726428409a8fbb0332381c0c286a30db60b0c1464265875225444aa83cf05b104ae26884250a1101de02b8077001204ac1d780830212062c2b5813d034215347da88df230609944bd897d25720ee409a8d0103c2032c5918121190a1364ac68b0100e60bdc07d42658256166c7da88d52142381c35188df230641c446990c30f2a153429e8749075e020c2b58383027a)) (q (ReplayFast.packedGroup 6 0xc2c901832301963a6417382ed0c9e1be4101406980de003c082859d01ee0c642a691c511aa199c1bd810120e2144c03481372406032c7e880cb078604241bd807b181209c4a92830b06960b9c19182ed0226193c41a4069801e0c642a6859d238a2354838851300de0dec3338101020a05f486a81372406234c7f5920501fe032c1e1817b04e2549418582e706460bb432786f9040600740ae80690409080e004898482f70c642a6859d238a2354838851300de0dec333810102fa435409b920311a63fac90280ff0196235c27c82970b62080c36a817b2a8e2102101c47d10b21334211889f06ca0d7410182f3061e2104040823084070f0c1bd819180120fd207fc0cb0786167407b807b18963024138952506160bb417383230daa193c0bd8835123e03fa0bdc303075504162ce83190a9a4b540074069923e126c081400f80de0dec00483190a9a03dc2ce91c511aa235c46c86672322243408083c300d22ea44e584e308262ddca8184ed04e254941858323020a003c8b786d50dfa1be430381f306a60adc5b386a306061c62007c32301ee104c5bb82710562138c4e5859d0a9a471446a86670202428446988af02122e5c00786d50696044c0bd88350af2193c9fa84bc82f70b8c2b581130d461af441a86cf0f6a449432191588227002415b82b9066203143a38028801f15ac13881090012003a082c0f71752104c5bb940704e2138c4e58109001215342e0834b13b609c41a58b8f13962ea40848b9709ee0e445fb8b67018a247c0f480290d7a021c2a0406980de1e5418c854d0b3a471446a90a10cce234c86180f702f60d144da89b90eea1f5436a8069020a45bc5c94069937615ac1e1837b020204240048b730562540c138830b27ae0bb4171806905d2080a082c54d0b3a471446990c30f2a1dd43ea88d5214241c446b84f90b6206442939059030205fc089874d0e9604121a2c7950b3a0c642a691c511aa199c46990c301ee104c3ba892b0faa1b548b78344840709c408493d700d20b8c0148ec304050d161e182b10ad604241bd800900f62db4a8182710616003e9eb82ed00d2037c00782e9815616b4081858b26ca17349f9417b8ad61e541e1859d063215341bd91c511aa199c08090a120e2234c8618109001203dc21482e913761dd43ea86d506b605ec1ff8b7282f703dc4dd83c3001216740c88527075241640bd810b16c61d240c18345224a06921adc3190a9a16748e288d30eea4ae407b84df09f2170427b8b9322460d6c7b142e9863215342ce91c511a6430c46a90a106f6199c080842909be1e541e188df2306235c8c8800901ee1704209877512561f5436a82e907ea0c2c187884108fa0fea174c3c316da13dc2768271280e0c2c1a582ed05d22fdc03480c501bd10a63ca83c302120dec07b859d171626a43ba841312561f545b58b870daa0ffe138830b05da035c06d802905c704840f882e287f7020493643f786064502171c009063e249415b406f80de0c647da854d05c60fec84283f687f70c642e080f7038a3ed446a90710a260fec1be950287f70c642a68fb511a63fac17191bb24f90b8e46b912711aa41c44698feb02fa044409792072ac6566a037c5c101ee07141be83ff06fa42142e080f7038a540c2e080f7038a0c642ce83fb152e01bc5d383cb05c6527c1878b6487f70c642a6859d238a235483888d32186170407b81c507f604442938b7316ee49d4a4f83b906f221021fdc0f7152a104c54443f7a54a2ba21bcc00906f103ee06d80fa87e7002465d43ed8ec20eba080c1dd03ae04021efc07308d90f366cf8318825b0484096424597b61de412243b18eca0c7a1c8c081222909160048cc881ef03dc1e78139801250fa082c6e1027103ee21b8ca681ef0914082892900120e44082813d0b3a004c0849589021e34043cc80cb02425634039808f008a01042ed83b1238a237c8c180fb01ee0bcc0608a9f2add09161c885c1002604142b5813d0b7e00241c18109031656241e78d01033e060c03d81212b1a023c022948909ee0c7c699824503a50436086944c8763137c60f43af83ba075c18d43ab8b86137432d92fe8753167426f844f11e50e961e481b487271c147a74391a26a04121c7c3ab27a104e636f91df027210a444f41058b820414121c1cd0483002475d41e187020c7a0c2c0091e8504164ea8104825b07b418f412b82160c7a082c3cd02560614095906b11ae449c0968db1026604141be88d520e215541e4801304820c3c1fd8243029a3934039838f03c2149c005438f880a475c51642438216044418c855d03c2101428c4241a0d623548388841018217a2096d5450259073e12081ce80db090c03642598a7209621c6c00922d50d7e0048e8286a70e2c9c843518c16265a0cbc009032d0d3e004861a869b0024657434b80121bca1a4c0091b910d1600493cc8687002489542e5837a0b921a0c0090d7d0ce60048350865b00241a6431f80120d4a18dc00906950bd60048348821f181408742d980124f3a158c0091a5d0a560048f3485270024347426b8a72178a0d1c40703450406004810084cb068425542598a5a1f0a122c77b235108b60d08f428323168ca0e412d825606140c884e320d6237c8c183c906fa041409682fd0182104c27980fd019601fc03e922918b219345f4412d8792) (q (ReplayFast.packedGroup 6 0x1ec20284090bfa17e42f986d304261e8c0e284e5076a0c3c34288c882b706ec03480150046032400581e300f616ec20485fd0a0217cc1e1836506960a3436983ad0f4a16bc1fc821302b50d2e03480150be6551c0fc428d802a008c064829703420714146432f83f20a5c1f787a88577002412241e383c6090215cc7ab08ed078e03d8d0103c64214aa281e3038227b42028eb106320d2c15c800f0a9a4b544b942b99366263c4528a5683c7078c0e44297801604341b28dce83c7078c10942738ad6411c98b4245995a0ae4005421380f61014204959c83c701ec680801500460324034856b00123aec8d381c8837701ec27486f5197d06564be83051325049e24d8aaa821b0aec970800a81ff07bc1d840618d06159c03091250a2903561bb854d0b32471446f888d11a644dc1de813306d60f8c109901a81071bf414c40618702002489281d30285002e06a8195021a004c041812713ea0d8400481bb00c20f2c00581e280c323241229307042d002e086819501aa06ec00489f5024e10140098083226a2ac4005855d0ece09cc4208ff901fe0dd403e82e300a23a846c68fdb00c21e62139c10d01aa06540098083226a002c3b3855d03160f140dd800913ea049c2028a2b2b3e1ba4a54811f081e0e8a122c40525f6179a005c195021a0fdc06a80131562002c06a8127081604cc0ca810d06c2305c0098083052e34441ba8245108106ee06a801306fa020a093c0d50026020c842819501aa004c0418127001e305c197800b037609ca197c12701aa004c041800f032a305c14b837d19010a5e0ca80d504e72dc445295450795049e0ca855d261609cc0868c170ece146409383cb032a0354197819513ea27e406a8013074a020a086c0d5002604340414273832a24a40e280d501ee06543b3801301060df44fc855d21f2161428c811f024e0ebc00483c5081e4b120cac273107203540098083105e4a5c73b8273126e133c84781bf27723054205836106fa39cc3b3810b0f12195c0ca83ff15122db45b98b5f16d506562d187b102fa0a5c0ca882d10623fac8c8836d0f762ab21b6c425089a147c902436181aa004c842808284e703540098273227909161e4837883c72dc44528c16834b243c8d741438702069206ac3871632078c06a8aed02862c7c91a88d3260a10ec58984e328f22c6a0a1d4bd03c503560f1824503c603744bc897706c2020c1e492ab0eea0f1c46990c324524c3c2a2814300162a6c1e592490daa133406a858306d90d860f180dd070e0d821e3c3871632078c98288bd16250e1e73b81e284e753b40414245914e2c7a0f1c38704e6020c12281e319dd0e1e1228c1504e6020c1c381bd14ea4944a9d8b1e870f44f41224273848a39ac5768b1501a2091460a9085081a2c7a122cb1516320914041838715da130492586d5078e09ca1c3c24501060f241c3924f163d0e1e58a8b1909b209141c38b1b01061dd436e8413037610ec00588d32186492454d83ca88271b7489a930f14ea032c20943879632020c89a926f14ea2c7c2aa85cb11aa235c85091271b6221041c38bb921a21d241d694870795091658a8b1909b225e44bb83d708522bb41228b1f0876234c46f90c3111a0ef485b8e712b6e0f2c1e78b1b108233840e68ec48877369ca64930507ee0f2ca628b12848b2c5458c842915da0f5c122442b801255e2214c3bb2495109e70c81af1ee5104e26c855529d6476a0dbc1cd036d103e13d840e87ff2ddc0df808300262c7a1fdc883111622bc87b932c87ef0c640418013162d0e161798385071d0fd650c801313210f3626d84d518490eae5ad801315d50ea67a88f5d1f4e1c5c7d0439387263d2c7a987071ea90e4e1c987110e163d621c9c3931e990e3e7cb870f0e2a3e8a1c2c70d0e2e3e721bdcdcf20921cfa1b2c2c5058602d201ecf8d007a3bd21aec6d502f10d6e33894ac86a71dec522434b9336003c52f4151840e0dd403e8150868b37741c280e701da36ba185c7111e790bb633894b085d3101c202846a85cf021c34042e3863e041c18d427584ea151421b88fe84eb3f542668591091d035e06b80db22a501a61be806884635324a0784e30aaa2a020c9cefb1eda088c6d1417b89c20fda089c113161105760bd815d1e0a1faa0bdc15d1af208246bf415d9b163c14770412f89262aba089cb0f14e60e7c575410d821a24a400740ff863e03fc196410d86fa170407b83c3020b0024a5f41018aaa04bca5592c281ff0cc4a1a40cf8aa614f2066c6930e0101bea7395850f91003eaa2908500de0dec94280cd02fa003c18c854d0b3a47144698feb079a31f409b9203240a032c63480cf2a8e2fa2067c00f063215342ce91c511be460c0678fd118b1033603783c3001e0dec18c854d01ee16745d38bab09c6471446f9183019a2e541a1838f16ca0f2c06784f328862e32067c30309c60f0c2ce83a907560fdc1e586d501964f62066c54d0b3a471446c890d11aa199c83888d3218622bc27180f7138226f436e8e57125611ec06780cd0afa15e43ce879b171a12e421380ff05e60bf418183cb16ca07a41a940ff8e321c6c30585eb021a224428688770325003e007827500dd003e842800e80d30f0c1c7400f801e01bc1bd83190a9a03dc2ce91c511aa41c43338513020204141e1806914d6306c09b82712a4a) (ReplayFast.packedGroup 6 0x2a062c0c5001507a60f4800a83f309fc0fc42bd8d6e002a15ac31500150a7e186800a84ef1b240054271857a002a134c6cf001507ae0f5800a83eb07d400541f383e6002a11ac2b5001508a613f86d283cb09dc00541a1845205440d0953b053d06860a880130b4e13e42b285df105e469c57c8b35046a2cfa05fc0a1016608a41eb80bf02a20e5c3ca8b290b4e177c3048b80817f169c0a88397053e09a42eb81c30aa22ca450d8a1709f216d43ba813307b249241d98c2f0dbe1b840d0916d22be34443a69495104620a444c88c12246203c20884b3096e02fc8f141a183421dd42da8b2904d204cc1ec91f90772062c0c183b3185e49242b185510222169c27c83f50b720dbc1ba81d1079a09c41918321057207921e6c8b7117e230489187f9084630943d9814c83cb1b8436f818b1436285c51c86c70e921d343a5840b0f1a1ae490a85470a8609ac426837708d607bc01583cd03ca3bda1ecc551022213e449c893b0cce449c44f86c71c9a0534211840b07be3092138c37503a20dbc2a88b29022216841ce827124ea24e483886670a4e152c005427196520d54138827b0016030471b923d1bbd09a62a88b29022213e427384ef04d10f5e88e80a081f306f45ae957101f204840cf43438b6a1dd409991051c990a9649b81a10ebe55a49854229968e004c61b4151988a004c5aa40b3814202cc7358b5504522d4c3ca8af91c62482c06580d1167e0f0c540837d06861d3c0a88b0a845326441b240b3814202cc7188069001603040d08ded105e1fc46ce822915ca01fc62a422980d2002c0d080c11bda4bf41b240b3814238c40598e6b114a0684034800b01822a544178ded101a2e2a059cae7016639ac5d440b380d2002c0cd8513105a3fac9038e771d3102865a680a100d2002caa28c7708522e841eb8adf026603042298c7908aa31ac15281110aa20f64114836f06ea149c039807f0e922f7c41880b318a1115605084291742062c2df8a4f0b560df43b38a2b0aba09ac3c54429aa8a10a4229d0850141113e7e7800a889b21ec220c3bd256d10fe6e792a30d32484c18f443b92520c64214800f0a9a166496a8b5488532d3463c88a518ed033e2d591010ab61d240678b8a87af03dc89a80a085cf04f41bf8c8502e60b9c08d819f0313062401443bf80262be42b5813d0f4a0f5c0848c85077d104e0098fb5260a2d1ca628b3487af0f5c00981bd169a0744009919b168e3ed41de84c4881f0e1c3c6440d9efe3bb41478f3a80c31a7c0f34015802a0182204c015081d035e00a80d684eb005413a4407802a5112101c015040501be00a806e81eb005407a4143802a050a0dac0150369084600a821083a700540e9402d802a00b2202c01509690ffe00a848e87f3005436143dd802a0f72012c01500490fde00a84a487df005433943cb802a13f208ec01502390f1e00a95b2877f005421f43b5802a20d21d8c0150af50e9600a897084d700541354337802a0cda1c6c01514650e1e00a912486f300544f34377802a1e62149c01505250db600a91fa86d7005428d4365802a4ef21b0c01507190d2e00a85ac865f00548054309802a1b9a174c0150d350ae600a9262856f00548174297802a435a146c0151fc1084e00a88fe83cf00543034029802a00a2035c5f500d5064e0c981e7044a089c6c741e7a31a3b9a0f1ceef03ce3cf20ddc271001506b621e8684834b00542a484b5035a3f620cac56b0f19056e297853f0f15052e6a682911b15043e184800a8203004c4cc40c983b6075c9f492a3001502d615b873f001501eeaa8800a80ef161495f4027826e0eec2a681a4804700543e495270b52158c3d0401d81ba070a00ac015003a008c03b401da52e009a00ac027021e009c4e78023016a281426f80c900fe17040f18015003a025c03d81cb09d235ba05ac101004617040f18015003a009c4e78097019202d408781cb27da26a2080c0230296009c4e78a31019217040f18015003a025c08093ec8297009c15c807a8203043c0e540b58aaa0efca4e938f127e1f6436a8cbf016a133c06585230b95032601181e30191009e01181e3004e03264aa8013128d009e01181e3002a00740648101004e158c2b381cd0375009e0a5802303c601ec00a80270c0a101c2e98fe5033e070a0a5c023019204044c9801d002a06540f1807b080a01dc0e6815b09c6237c46c9183121a052c36a871b0cae13d40ddc09727da26020a5c07b016a45bc06593ff130104060858405002604444fd8a108193008c0f1807b080a005401385f90be600740648095020225f44c9897506ee01f40a5912711ae056c4ac93fd02522604342845482b701dc4f6855509c61712080c01d002a078c06480950046004c50e89d300fa0402064c02303c601ec00a801d019201cc04b85670d060ba426784eb00ee27b480840c9804603240098a1d1f8604060ad807713da03dc08089a682b7008c0f1807b080a0054013895927fa04a40ad8a048193008c0f1807b080a00540138993019207344ac93fd0252260403f815b89c2139c6ad40c980f603242b185d28193008c4be899300ee27b42aa86652131008e0dd8069002a008c06484090a02056c1a593b500d217f42f986d300120a5a0adc069002a008c064800b0be6056c10982bb061e0cba109c1bb00d2005401180c903c6))))) (q (q (q (ReplayFast.packedGroup 6 0x19520a6c077252e0a7c18884af00120a7c18987cd05820b0c057845f09560efc17a839907d101de004829f007a4a5c004829f06260c4418a84b1068e12a439782731c91000e0db829f06220ebc1af80030e8a0f2c2c98585075e097c135866907c61c7c03b91cf2481000e188829f06be0ebc0db814d095e000c18f82e3058a0afc057804900521bdc191838703ce19a421c414d84be06dc004829f062212a418a803c800745d4188829f06be4a5c158834900120c4c257831f029a000c02484830b56357a001c14d05620bcc2b580051c9e057c0aa816327e6004c105800282c705340b18155087e4fcc10541b7836e076c15f86990e461cac945952724860e1c32a8296836f1cac9219527251606dc223872300120a7c18992970d6a0e1c98b8297039a195401d82c7273906de1888313088e06dc0049527252e1ad4108827f013a0a240e68d6c836f111c1888a2f0e5a1c8c3958313252e1ad436084a104fe0e1c94583f9248605ac14b85350326195416482c70da206dc0e583bb1d8909fe2b5827e888f002414f84b303ae4b8a1ddc3bd07762d9a117cd61045e394a21fc1c9046308c45e1443b813a0a246d044379e72360c79e8d651e01106634f86930169104e4ca8013143d0fb602f802886cb0d941be83ec881f021c014440984fa079a11cc2390799001e004800687eb0024695431986322af40098a7c87df38d41438e3287130e24a93426d84da2a121f1c5f70bda15741c940db886e036c26443d7918a28ea1e4c6a51c2907f60fe8daa877f0104024816e87631cbc3948270875b4a7c853439f8eea1db2078c60301e10e4e1d7840e8723076c204438f89a60e4208bc11700d101860ed806081ff0e0407f412d86fe04b211ad2a304690e160ee874303cd0a4e1f9829286c715841f741a38a6e068a135c53f04d5074e00481d284e3373c138435b809a016a1a1ccf119e60a1469042678512004c1334245848a11ec05a406588fa169c032433782220d0a144c7c71109087e6698d21051e33ca0a6ccf11a420a2466940f1852e171a072c14d1b4203940788d50829b053410f42959b32360c1478d7684ff0e0c1fc423181ee2c020a2cdcb1d9a0a4474840f18efe03c2030c64300c1025e311814480cb0194223809680cb017c03240eb8dfe3f2a072c0eb01ca35220a6c0e90299087e6d680f3043d07b600985728343125c7f7419980262a120a8c775156905363bf8dad01c237620a1c62b0451033e0048f8e817f5504a4840b38c5612f2050c0091f0501be1c983850e260e3a02bc01301ee30fa00ac62b03f209da007c0570166003c5aa806f0632005489a929115f10056007805700de2d54059954515020c645a980a106ea2c2c1be800921362be4099854d09f21dd44c885b100d20f24187823111a6235c86188c1224e062c0c1924908461b5405f8073029a042c07f8015166a12e4891827f167e07b406e8274817f26442e0835b052e02fc59a8aff24ee13da05fd1d7207e10641c340a186fa0024540909b15f204cc2cc854d0eea26441e482312542406c59a807300fa062c0c18b0b061e1a0c1ad8297052901be0078b5500ae02cc0378af912520e7c540406f801e015c05995450aba1d9c5a99135150215542df800913220f140c5940f11ae060c8938db11616050c3bb877b066d003e02b80b30b3a003c03780a1017e2b9c96188d520e241ec84640bf87820e7c45289a3229a2b92050c06f00ae02cc00785c1233610ea037c057016603dc0078ba901422a54092806e8143015c059806920d6235483880a10216149a050c0570166567c007406f801e01a42af80c101422e9c1d687a500dd02863ca80ce80df34bc0cc8dec80af01bc594815101422e0405f83d702fa0e7c1e090d500ae2b0205fc06f165202845c08151017e194c49f40bf82a201bc6218795014242e45c040a1856201bc59483f501ee028405f85631ce60d8c27f87671f32042c028811f158204cc4178c251c9a20948388527076e06ec1d883770b1e15142a3836d018a0692037c151077a01bc0d0815100260dcc5408929168e153494892b915f22d4c1df911080df004c0a881a102622a041de83f500de2d4c95c89290a9a2d1a037c01302622a041c18009077a104c3b088df111a0f8c17c806e8343004c0a880a103420a945a98795215e02840d085a500260dccac08a808343028400981a1223a2d4a13fc27f087d12f613f903080d709fc035437b84fe0dea005d2b30015101e203800a8407080c005412f825e002a037c06f001501a6034800a897309fc3f844b784fe17fa25ac27f22fd0b6e13f82da896709fc97e400584fe0012258c27f26f112be13f9380822f09fc08b44ab84fe48f20ccc27f03310ede1db800a813f027c0054197832e002a081c10300150d3e1a7800a84cb099400543b5876a002a1d8c3b100150e961d2800a894b09fc34b41198232002a247c27f1979120e13f92de88f709fc496447984fe329223bc27f21f911d613f943288db20fc005445584fe3a52229c27f275910a613f8df880eb09fc03a441184fe484a1efc91f00150f6613f937a879b09fc9c143b384fe47fa1afc27f06bd0c5613f8ff8861b1af400542ad855a002a0f8c1f100150a8e151800a85570aac00542af855e002a063c0c700150a6e14d800a853b0a74005427984f2) (ReplayFast.packedGroup 6 0x333208cc009023118560048cd88c270024643461180121a1a306c0092739182e0049518869700241a5460980123bc2303c0092aa509c60048270879300241e4460580124bca301c009258908d600482348c0300248a445ff8012374a2fec0091da517e60048cea8be7002478945eb80123c322f4c0091c1d179e0048f608bcb00247b745e380123dea2eec0091b25176e0048f228baf002479c45cf80123c3a2e6c0091ee9172e0048e108b8f00247bc45c580123e022e1c0091e8116fe0048d9a8b7700247c345b18012385a2d7c0091ee116b60048f668b57002478a45a9801238ca2d0c0091de916760048ed88b230024775458180123ba2086c009021915fe0048d768afb002477140b5801202d22bdc0091b6515ce0048e3a8ae30024679455d80123cda2a5c0091a39151e0048e3c874700241d143a180120e822a1c0091e5d15060048d908a7b00246cb453780123cf2297c0091ec914b60048f008a57002476e452980123cea293c0091e21148e0048de48a3f00246a5451d80123bb228dc0091c0114660048f068a2b00247844513801235f2287c0091d0914360048d6c8a1300247b145018012360a27ec0091c2513de0048dfe89eb0024706439d80120e72276c0091e4913ae0048efc89bb002479344d780123752269c0091b0113460048d52899b002470544c580123cc2261c0091b1913060048e18897f0a3c12f44bb80123c841428f3089730e6c03443fd80123d0c1fe8dec842f002410b44b380123df2257cc2301ee2c82241c01301ee30b20fec00903f9111e004818b079e0e8a153c009054d10fe0048eb28877002411a849b0169028e00480a2887300249714419960205e45e4440f80123cb2205c0f70fea1aa2204c383075d06ce0a082cd03651006acf93068503002413b8281250e1b0435a81db252e090413f81cc87f302bc02d43f380123672104c00925de3cf41048eee87e3042420743ed8012012c16e80b4810b052401ad34310aa1ff43488059010a1354270803487d301341d9414f808a053c11b85ed03f10f8e94b8a3a807700240eb81db00750f3600492f882db00240b643cb8012334c68c8ca31a4a32d467443c58012346a106c0090501082e004820d1c09056e004807302b601a408b837d041600149b286ba82b738c482f8069252e20bc00783650ac6056c09383c1801251fa1ddc0091f1106561c1819480c3002480c403d807a087c00180610e750dee61f84df184d087e00483ba809f013c3c4403d801200f4001821e867300243e6428386fa0e040e5421f801202d4057821f19aa12ac2448339093248b2030c00300c103c60048e4e80c3002433f83cd009e02d407883390cea19a4016821f19aa1e0c1cc8d0d00c1056e1418aa481e30024024867f079a0dea030c737083203c4030404f801219fc02783cd000602d43348675005a087c0ad831b07320c8c0308d0d0e6d0eee0018270809f19d433f83bf03f20eec027832c877f002401e43bb8cea0ebc334839b064610221cdc009199d0006004800084e700241394391aa3e12d21afc04101560fb2194c3291f4e3e943848f56869304f488581b905aa2782194cfa91eb61c143898f5c8527189c10042618ac6049a100c699045107be130820104c607bc146829284e709cc7a14325965a0f04577424d849a12c2185c3250e2a0c2a192cf7d0e263cea189c3c507390c461cd903885db000c39a42dfa51e15c41f8429f94ee03dc55f425b810e096a148c3291f8d09ce1398289801237b2139c29104bf00247c640eb987e0e5c2718b2b01ee0b5c07583e701a253fa075cc3f1656167412f8c2711e6234c7f580f705ae05f48dd91d50ada0ee4075425f987e0e5c2718b2b01ee0b5c2ce946f251e15b210dc00903160f3c1f98391074507de1b6837883cf000c65b41df9786004c58441cb800622ca0b5c56b02d506de1c1958d07b20c7a0b5c38b05d905a60eb81db0169058e2008910829f08dc9ad413585c650dc0814077a3ba05a2001d297062601dc004829f029e000c36087cd05820b0c09a414f800618bc31291b1029e0c4c0e6414f853e002400180770c5617d40fb81b5058220620a6c2df188d01de94b800906262b3a036cf891ef63c5c6b28d9c8007000c1588163029a01b40018076829b05ac94b800306220c4c4e8814d036e2f1c5e18009029e0c9454e414f8b36155409991d325423ebc46a88d7177a01cc33391270ace19f40a7810b09e2156c237957b1782102c2a184bb290506de004831306221d849d786b306c21cb41c391a5087505ae94b8163000606dc00483250396077c004829f0622079c97187cd0e061cac3918f8f1f1218dc308816b0cbe3674476803128a5079e009831306220b141608fcb161e073485d41cb83be002414f87030e5a1cbc3e682c3057e3e3470c8f891e2e185c7ca41b7800606dc03bc38300ed05ae250816a836f058c158800300db00247b4800903be0a7c18887031a5601b404e843d0cfa3e240db820f133a4b8a0dbc42925ca262470c406d83be33446ce806d111d058e94b8009053e0c4c1888ef5096207e40278e4907063234ac64155843639120a6c31306222f0c26c84df177e51e45de407780123da2001c36f036e002414f831306224a5c001875900ee12bc0a684b3039a32c472782bf0dee0f2c1c386692486)) (q (ReplayFast.packedGroup 6 0x43c00e407b80f6054c009905f167101ee03d8240813b1e4c18e864280471d841d7802280f700140a983bd002601ec3d280d5166a063404e813114f2072418283cf088e5624161855c831b447403d40d582a64a5c06a407b82a6004c03d809d031a4a5c59a418d82a6004c1508b3680f7054c0098b37077a054c00985c100f62cd42cd819c82a7054c88e800502a607440c68b79140600141e7800b064206ec827818b074a0d3c13384a483a300146138b21031a2de40a9905f18521e5494b81d1209e2ae20e8c005184e30943b9810b0222567c610418d800a309c002905f18522294590415382a6001411283071642280c0c691c1185222941b08c26831b00140c68c2915720894183809d0aaa51aa0c6d05d000a309c5908225060e417c4528c2882a700140a98feb044a2c8418391bb20be30a20a9c00511a6309404e818d164101ee82f801301aa2cdc04e8b3902a62cc4494807a82a7027406a8013166e34e459c40d5802602744bf83d31662054c3b095650c8a0d0453c801d0d660e1c06a83091671044e1de83730266113204ec005013a308a05fc10f04e102760098b3280f702fc53c404f800a073200ec005013a004c82f8b0f003a077c03d804f075648d44698fb50461013e002809d0026417c58783bd009e0f3c0e582f91e8901ee002809d0026417c5878775077a00740ef8a730226155409983732a920f3c0c58b0d0c4e0c741b3887f10fa43dc49d83ac809f027400981bb03a229cc03d8b0d009e180c002809d0026417c58790b7127e43dc00e81df1f6a5604583404f813a004c03d81d114e6417c00e83cf009e08c64948b0680f7001404e801320be2c3c00e81df089e0eac91a88d31f6a2c1c3af807a83a30274009905f003a051c0e8844f02250746002801d03be155404e801320be2c3c75a8b0c813b417c0028bc9160200741188b5b02fa077c9c588a5254a43545e3855317824c2c20b8bbc803b4a5c04e84ef000a0a941a9809d0ac20d240098bc703a21e541aa801d177e3f4c5e086dd125624e449d8667224e04cc27c85510d8e0e5446d889c803b001404e8355028e209c00e8fd0813b00141a4801306aa051c04e87c707e50a96002834900260d540a3835306fa2ef43e3809d0aae0d945df8425054a324c19b8bc086cb00141a4801306fa0d941aa8147013a1f1c2738da086cb00145de84e106c90df6277920c86ab00141a4801306aa0d9694b8bc486ab00141a48013153a0d940028349002648345e391e9000a0d4c1a48013037a0d521b2c0050692004c54e800506a60d2400984e7177e1b742d387d30bbe10645ad4355914a2d6a1a9c0050692004c82f8bc88693001494b81d120be2c045878349241a139c58283051832061457581cb089d0d2682f9297000a2c345878b0105420742189c5290a0211142eb430f8a0214f410a851286170104022827080af001402b8b2a844b001425740798a6e131403c8219044a14b40a7852a8443082429682210bf90bc6140827084c30b4c1a4424381020fca10bcf1d08923c62076c18501da0a22102c289045a03b41f941f9800a090a0f0c0050b1906fe0f481e0810710d4041415b863e148430941058276046c0ba40698bb600d42e7401186b20d5428c400586fa00440348005067206fc718882f020a0c2c187815b094904160028104838317bc3a84005802207e4002820500d210e494b8699038108161b2800483f309840024191830a12fc2d04005800a0f0c1878190800b0014942801100d20f0c63f92c7030607e4aa281c1077d07e610b8069000a0e420e0d527045100160088069037e10e40df928500d20c2c30a9085002207040028429042d07062b5835303821c04a50891d070e549c19c41c18d260ce2002c1bf00d20f0c00282f113ba08120dfc06904f606fc25a8216837f4a140348011077e01a4a938117aa8a0802082c06900220efa027cb0d161e2bac84d8b0880230c4c001804f2a8e045c0828563048206fc0e0804f2a8e0ac41fa837d03ae01a413e83890c4a0cbc0fc80110c8d0e263c4878f0ef60a5a189c37d0615013e1eb92972a8e045c1eb8241118a075c02784b906260fac0e282bb07121ad413f43d7aa8e01a4462811704820f5c32684b887af0f5caa388c500d212dc08b837d048220bc88487890c1a0fac1f144b9809e0e721ebd547022e12e2008c00d0021033e067825e820b551c1eb8105048201a418a827307d618042cb84ac8c9b0fac30d44a5813a0fca067c3bb0e0a033a1f1c3e30c350cce2ca87bf094906de66b8fde820b0ccc5d7804f86660c9c19880690f1241b40db830b009e01a41e18c7f020a4b1c91481830586050c1cd404f8f121cac027430b87860642004c00906150c4e00483128b1b00242c6464980121f8a322c009275d01b6004806c82d300240b44643801254c21f7c00907dd19060048816886f002421b463f8012191204dc00901350ec600483b0868700241a1463d80121b2a019c0090065055e0048156852b002414a463b801218f2122c009048918e600488aa881b0024206462780124ac20f1c00903c5008e00480228193002406444278012109a005c009001504be004812e830700240c140c38012030a053c009014d0456004811480f3002403c4037801200da311c0090ea5005e00480168b2f00242cb461b8012) (q (ReplayFast.packedGroup 6 0x149c30e8059266a40eca884069806202140a4806900621874024c44507a900ee19c800f01ae05b401d803500920384055844500f6128c05340ab8b96151c05584aa81c303a42a583c50a8e12ac05684a32a8a1152024c5cd0ae6012407483b30bd1035e19c849b006902f624d816c810b14242f385ad0a76145201ac085006a02f414483f30066038415f82c10a3613341ac84f4810b00d405e828907e6003c01981cb010a038412a823b0a36359427e403585120fcc05e803501c207f205ec03500660b0c21c404baa8a12f201dc00f00661cb4395816c806b0a2401983f3006a035c01d800f006603bc0c4800f0066020405e8157009613f426e82d101e636920abc00f0066072c12384490bd2179c16683590bc903be0e5820701de173c28d85f30c1e0b4441085ab113218dc6dc40ef8396081c05e80ef009613f426e82d10b7603ce348891b268503be05e88e31aca214404285e910ba176c16885c70d2209ba06bc0e107e5021607082c30bd1012e07082c309f900ee12581ca806b00cc11981ca802f134416683590a81003e1f9800f002e0a22007c0e1001e00cc16184c0801f003c1cd8017802e00cc24a804d001e117c31e863b01d20ecc1e440178066000c000882f036e400a007c0350096005c25084930c4618a4114869509fe0ebc80e905f001e02140d489290385005e01a84a1006600ec00b919b01ae013a042c493082e021403d403b809600cc01a84a10076035e141802280771dac8cd804f228a00ec31180d72ac100d602584a10c520574801842100560144249849d091600d40778200810b13840428da081df4834000408581e613842e5403580f600cc302954502ae112c25b8475097a026cabb81c10c92371c3208207010a03bc01a814907de15ea077c4eb050e17fa01ac03501de135a042c5a90b3a02142fe415d8926012c24e80a681e703a40708522814f542c000404b800600ce053804b094200ca073c47100f502ee1a38013167900ce02580a7017600cc055847b0502000405d80e7062612e2073c2fd07d502ee025849b014d012e073815d014e064415880bb009608e4110807b01e613c4277800082bb03cc24a80a681cf029c0c882b10176012c11c80f3092a078a05dc191014e02ec1a1404b814e064402580f308f602ec1d984991f5a097c05380f3092a093c10580e70322057424784bb0a5a18940b4824503be0ba4175424586620d5a0aec0a703c610da079c25f014e00cc055828508f60ecc1228295009a0fb407985d70b861b1416a889102ba252c296428587d210f405380330156097c2948da1081a0bdc14284ab09da151c16e85c505aa149c02c944910aa215c3fe88cd1ae60d44284848f09650fa60538033015601ec1f4847b08190fa61f480a7006602ac079848388f60a521f4c033014e0fa4189424f8a020a14269414b8e260612053c0ed014e140428f814b05f20bf4060825f049e124c39484a483c705b40f1849b04be0a541428482851f13c403d41e382da12bc00084bf0156126c417825f00f60a3c23d81e2897f12bc00080e70bd213f422484b9905e01ea257c16d094b13c431c807a891b125403642218a02088429b44838176134a1abc3570a85114e09e814083c70a540f184490b21030e06185f28457072c15542198456086429642158a5e131410a8514844311242eb4209841208842f944518a5214dc22185d6842f18442b84189842e144a0a0c1410311022e045807a889f0ab4254442f885e01ea226c56100f51066a85807a88270b74168823487d7417c00743e79686004c1ad43e5837a5052002c00509050dee002837a81d70014075414d800a05320f6c00503d90c960028324853f001414f43e3800a104a1ebc0050ad90f4e00283e482cb00140b24397800a0e5a1e1c00508a10efe00283e685af001416b41d5800a07521d7c00526510eb60028a0a8757001450341c9800a07221c8c00514110e36002897a86fb00144d24367800a284a0e5c0050395071e00281c6838700140e14365800a2c8a1b0c00518550d6e0028c3286ab001455d4353800a2efa1a4c00516f50d1e0028c2c8683001461d4337800a30d2196c00518610c560028c3e8613001461c4307800a2b0a178c00515890bb60028b26854b001453b42a1800a2caa133c0051659093e0028b28849b00145114231800a2df2108c005170907360028a8a82ab00146204145a5ee089c0aa402d800600b425083cd005a1ad410883150cfe1cc40ce402d800600b494b8231082a09c4278863100a610840028929039a0512118c02d015a0d6a108c1d703b608440eb81db067108462508438807b0c8c1ce402d805a00f40018280807b00b401e92970462400c108837f03f108460eb86b5042108c6016849d0c52124c01e9297082e01ec126824f0496114c9458005068e14446478230849f075c127875b25a20e32127d29722aa07e2126c005049a093c1bf8231839a3b2c6ba844b1d8d00b6016800304e500f6001803c844b159c7c5403d862a0bc4016c225005a075c318828d0dde00b418a866d092a1284176402d844a128424a803d0c5a000c01e874102d202d40168cb10cd21cd2112c3f5091a127c158859483bf1d043a2832c82db05b40e8c46f00f506761c083888127024c03d418d904e01ea0a9c945003904c6a1e8e9a81ab) (ReplayFast.packedGroup 6 0xf3c3ca87cf00160c841db858f0b1606ec01e83910266062c2d185b50ac616e41d583ad074a040c1a9807d06ea01941da877b034a00ac374836109f245b41ca8d110c321d2c411882911ca4914440880f02f602a420141a5879e062c1bc81b50a8a0692032c265021a0cc4acf400581f24a5c5ff8347000a01941a4419ba0be0d6c07c819b038642940ee40e181c207b20eec8a5065903e61c881dd01f200120eec34920be0d6c4528161aa8a0cb2093c161009d02c63bc90450f1a56fc08040ad84a60c7a01fc1dd03ae00fa010c00f014e072c0de84b504ae094c1d78021016202b41268563024e0ce2126c789009e0fd419c816b262e126c25184a12a4e0ccc3bb83f68497137c05d424789c202820d4c5350a8a06a2122c1fd085e438a11fc11d08b201ea04bc097080108ee39d83ea84730c0c74842338502077a037c06f0e6a0faa0bcc17907d500c638f803104ed08ae06184188147045c05141fd88fa07f2114c4e907d5018e031809884434a5c1f5421984ee0faa10ac11d0a91082e00183ea84030ad41f541fd885e13220fdc1c904810516039814483ef0a2caae40e181ee03820f3c29123e9078eaa28292816755140594143aa8a050a0efd54508ed01d6aa28074838f551420841c1aa8a08a20dec249045501aeaa2806a836f551425b4099887a02620d5c43d084101ee239807a835311ac03d41a789ca01ea0d1c45b00f5067622e807a8333105c03d4189883601ea0bec45700f505e633e807a8123024403d416d8cd601ea0aec66f00f5055e234807a82a719dc03d415188c601ea0a6c46700f50526232807a8247118403d4089811201ea047c08f00f50476219807a822710c403d41018ace01ea01ac035039903d61aa801314f503ce0cc82f081df040412640ebaa8a0b6a074c43525b503862e0892903c1035e341807a818713bc03d40bd858a09d2004c00904bd02be16a8344802311bc03d80af017a00446c340bd8886112c6c240af88de02bc03d40b5888611246d040ab834e02aa057cf4b1b1211147a440ab835206ac10940a7815e12d4007408d801e09240e540698492003a032c06906a9015e046801300ca417c1eb831500ae0b5c075814d05be492c1bd9479077d019603280ab05ae22f494b839720be029a055d05f252e0e5c05580a7814e0efa055c06520be0f5c046835d22dd0196046806505ae05f405583bf00f6158c82f83d70b6a004c1f185d303861dd409b905702f21f7436a85750f260a6421181a3113e048c2a7830880cb02340099297072e01ec27080ab077e01ec2d384e707ca0c1c03289cc81574a5c1cb905f014f02341eb801305c20b5c8278307014e0edc3c987b70971029e046801307ae0b8416b904f060e0f3c26d86dd01820bf405384470f2624ac3db893d00f6203c486856109e603f438d80cb00e6195c91484ef2385029e04680c105c20b5c1e786dd014e3efc23c82c305ba376a053c27b011a030400982e105ae413c1838133079e062c3ba84db0dba0f8c0fb80a712561edc49e807b101e243427980fd0e36032c0398657110e48a2053c18b079e09ec1f181f7001a023406081830026413c18384db0b6615d43c986430646029c03d84250676155c73740a78b720d8c277801d039633dc6ec807d22ca0c44241409d9fa601ea046c241011a072494b80a6811b02340de8b4f20be0f5c15083e31a0256241df80cb09b20fec04e88d31f6a4c145a4807b023a156a04ed58901960f3c1de88af2186429c2bc9217013a01ea053d05f07ae0a841de808d072e029c00e91af1106430c91a839f05ae34041df40a7811a029c0de82d720be0f5c1cb82a1077a1f5c73b83be814f2d3c046816b20be0f5c1f189290bc20cbc5a4828d04fa15342cc844725aa0b5a04ed5b701ea0072046ca8302660a841b9808d05ae0f3c04e81bb076e002c2158793063a0f5c220887d0839027604682d715060a840c582f920be0f5c0fd809d0225023654182a10336071c046905f07ae4a5c1cb82fb1c7102361508a8306e602341e8815107ad023654182a106e6002c18e905f144e0f5a042c279007501b610a8219018614da034c3bf0aaa166c82f92d507cd01662b4807a809719fc0ce853307b901262b5838323620e243b285fb057a079a01fc38105e900ee05a820d061900d60098a70806709740a94031805a00ba00bc08d07e100467a384491e95003e0198035001e004451a81cb046601b2008c03300220b2c00b803300220b1439383390c3e012a00bc035001e00c2008c01100660afc00b4011806a003c0088031891a05b2008c017001e00cc0e58207047e00442ee857f0b7e144c01f861d05864d3426840118066072c11f8255002e00d400782c1002216b42d583590b5d00460e58255047e0b04008857d0bfa0d642c040118396081c11f82c30076126c12f8617006201241e5934d03960954160823f0bf214542f581cb047e122424c922d0021012601885e90a3618746919342807702bc255803b0c16173428e85270b8a32cc2e5403b81d213dc2d885e90a76146a00bc035001e00cc2d08339002e16fc2e3861d0062072c103849b0092171200bc3390b4200d4007803b017a003c2ee803f0c3a00cc0e5820704aa08fc2618513269a005a01dc5a1001e00cc06b816d007600c40e5820704aa08fc04280690b9a)))) (q (q (ReplayFast.packedGroup 6 0x4d40158015252e05b401882ab018a01bc3258225047e101403d8095080e0724ab8402b826a18c40eb828d025a044c2c9858503d20ac402983f502460634226826b02ba08fc2a4802b00e1048e0968631029e04cc0918000829f0fac09a863103ae0a3409681130f5a163c17484c7028f028409bc4e309b602ea09ac12d051e030c0ce80008267164c2c281d704d6132a096c1e9003a090c0f4863100a606ac4948e20800b00140fb412b800a0c92090c00504d9047e00283c2822300144684105800a0e32081c00506c903fe0028b4481f300144c340f7800a29fa07ac00505d903be00282a481c3001413340d1800a2d42060c629038102b616182d1021e192404d870b0c0902a615a81eb04e1028e31283b081070facaa283c100ad015632d84e11f35011e0e4843e80871354125400780b2157c0d54005800e0014aa280c1001e015c03980a3252e0fac17e86ab09c2097c021822d135e1d240e58983021602b201dc08f0075001600280a2805715140ac807a804704b43a18196802711fc1c3400b870e0192002c007000a15642d2800b002604940e185d4802700ac002c007252e001c00580050026011c0e6856506fa008c00e81e9021e021402a86790ce20cba02ac37d06fe0154090811b021e07a404282632692021c14b8029072607942f8820280ab043c0f48085037e1d640e982b92691008e009800b008e00140e6800700aa015c1c1802280ab0fac32d84e10026002c02382310a9e00140e6800720be084402a89071222430c454838f28da03e421185250f3e492202ac00720be002c009821107d60c0c32d8081040e138400281cd0e3a1c6c35186dd01f2139c68b89351b42031c04c4047800e417c00980e107d6138405480ef0682169c2a780550336139c041893501a200740408da10132031c02340d183d2043c042832f04d20f7a02ac0050026001c82f80a905e20e0c07784e1026e158c21284fb01a216dc911876f23220e3c00e81e9021e0154042934b065d038694b80068153001c452911d00ad001600581470386001c009856301524a5c2e983eb000a001c00581470386429402b905f00260384154821081c3001c82f801305c2142c08581111ce60d02054c00b000e051c036c1c30319011e23e91b504d2129c02381aa805739cc003400b80da028c075802b2a8a015c05184e101c2010c005803f03160c041e7817a8087003c06082fd283201cc216400b814601b405492f10016003c02195be801701b405480f7066a0f3c00540e1805601b405180f50e92038405480eb01ef0e040f4813481eb1d2407081bf01d70074710824281c3001c270800f01820bf40398e21045a26bc1c08249025502a601580070ac6551402b85a70b7213fc37483db2b3e042c08f821b01521e4c3b940a983160f3c10d81bb02720e942c7826b0349028e25c800680e3025403d406da09e001a02ec1b3027a2edc0da8029033e0b1c044811d00e100ee044802880570884003401f85860432006c0dd03f9001e0fd800d00560e0c16c8007027a5634047830101c10036003954500ae00ac009800d06ce0e0c090811b01c20f4c45281550b7a1d940a99044800f001c006c0f703f5001e0158241000e000c006815f000100360098007001a0174001810f005609040e4813d05620d9c2b585072b1a007c156829b03e20fd40de809908b207cc0d586e509520e1ca6386f905dd007e015801300ba153c1208007001a072409e958d00060fac087801d0102196c179838306ce0c7c17a8759003e00ec08686a3076a145c1a3847d01ba03a201dc13d05820b0c1cc81b8803f00ac020809900be5622006c00700060fac12080132a8a015c1588367005615ac00780210d5605640af825f0392030427081cb190a41dc07f89830382028c05585230d2a0682003c2410056004c1c182b106ce15ac054801d003e05640af8007001a17b42fb84b1032232a41198216801b00341ec814f00d9003618f8191052e1a6401d40078056090400f800d0152001c0f88098800f057c0ac801d07060ac42b5831f05ea02143b28385195202640af8041000d007e054801d00560e0c007801f03e2087200fc02b0ad6004c1c18105001a09041b3801f00510066121801c801b00ac009813f00320034120836706ee0722054c241005603ac054808703fe003c23640eb805615ac642813d039102a612080a9003f007c015801306ce0724070c13d06ed02a6015801306ce0424014409d81021432015c02b0026027202ec02b0026017404ec29f03c1019609f821480bb004c0708929066d00f631584b08057051c0fc400581ea05840cd8349000a0fac82f835b07221e540c583cf030600ac1b781dd0d561dcc12f810b0286071c18f402b83360d240c5905f06b61e5400283eb0ac616e42d3802b0d561dcc12f811101d60d82015c09d030205fc2bb83910266417c1ad877503360d241e7818b0b6a158c2dc800507d60eac1d681bb076e002c01e858b0b1e0c7419083a5020601941a983b500fa18d43bd81a500561ba41b0855122da0e5468886190e96208c89b90c311820da4924805d13d502761c8813320be0d6c3ba879503360d2400283eb0f9e02a4924893b224e07748af9081013a0d820eec3cf00160c840c58375003a05ee1d281028153417c1ad800507d61b6436b819b0692) (q (ReplayFast.packedGroup 6 0x30c03d83ea800b009401e8005010a000c103849b02d2031c71080630412007c33a827e800b081c002803d0006126c0b480c705460094710806305d623a402483eb0606196c29b4025851e007e1f5830303090016001849b02d200f40638499018a0d7c99088c71be2017c09d8099136e0a3c0d3814902fa0fac06f8549030e01b418b8328800700f40028269004a007c14780a301520074040800304e20aec0fa82d5006a0c3a00fc03d000a09a400f81eb017d007e01e83eb004a001413485ef0bda007400f86250c5e0eec32d81a702021e1c3bc8701019d007e00f8270804b00f400d800504d20094138810d048200dc1f580390186043c00e8081058a011431080ce808b18cc1f980a502be059c18f4039848200f40028269004a0434138801b0ade013c0e482c1065500de01e800504d2087c012c03d03e60012011c05711122364a6483e101e900161208005006e00f40e4801b04ee000c15d856f051e013c011832b01b20b7439980ed07e601f40224023800607241dc8082800b00dc01181d5009e00f400d83fd0bc60004144810f058e0b0401c8167003a181c20782ad000a097a011c03d003604e401b81c9004a0fac027804b05de11f406e80e9065615bc1da8023003a06b432d83ba804703747df813d01f60dfc01183c68097013c01e804b003a043c049834f015e11b2025c04f0392069c025806100b200f400d81390cae55d41c480e7061a046413c847f011e1b942b786a105a2014a030c3eb0606133c03080f5023e3ccc0814061860600f400d954500ae07242678061299223644868c9f0d461b941db4061817603441b88c0e80970e0c0274025874e0092022c30b013100de01e8037008a043c10240458186006401bd29709ce030c2d385b9007a01c41868037003a38842b2931b02be059c0ac82d920be0e1c98b804b1c36350468a8371023d00de038803d061a139c2d385b9021e03242b18061070e175401b816b00ed00de2b180c30b7200dc022804c8107061414480e3084d01c694b83eb01060074061865b00e215942d3803d003612b42c485b92636056402583ba810700f494b83eb00fa004a038c0c31c4201f401e929700e101f6128825704e101c671083eb0027043c009825e80c3140c15c8258809b00f40dd810f0875012e32381ac807b003c03e807100c2020c315803d046e032430d804d0d321c84025408380c201c41e6407d80e209cc030c0a7093601c4030406d8a7201b2038c08d00fa126c038843880fb01c4086802101e101c61fa8003039601bc34c81df03c6121c24b82c1058609040388771245101c60e181c90b7248b41bf831a80df000c041406d8a7e3432033c10301ea04c49664065822e1812029c48107fd00ee13b803a800f001c2274051830a0eec38b80a0807700ec254404d822e186a01dc00704e100de22c95be806b017c04c402b9df23c6c1078f9a804f138403640158e72005200dc027018600ac06a8007004e068c0ce82a7004e076401b82c9058e006c01a9589009d00d60c481b4803700dc0038027033a068c00183eb00760724026803500a235c4111801a806b07241178d61003701f401a80f7003603ba028c2270a1901361c1816e806f001c013819d034600da01dc02703460674003803b024e064a01dc027000e00ac0ce81a300a200ec15f82c7073a01340cc8d5e809b079c19a819480774bdc0a28ca0804f090401380070392014c0268493035600ac24a85f500760432026c007009a124c0dd810c80a7107c249802b0482009c0e48007092a04340ed803b80060b0c17782c1017900ae003812e804f001c2498495092204bc0868027003a020415f83f31c4200ac018c1670c0d00ae98d8e20804f001c087812e802b0ea41f5401382960eea005c2dd0229001e01580270212002c155829b000e160c2c385a70c060edc16681c9016e01ba003c02702120ac401583f5232a075c0298631000e00ec49481aa800f009c08482b100560fd48ca806f00160edc0e481d700a600a414d82ad055618c400380310356099400980648017009c0eb805302120fd4158802b00e200a40f48631000e005404b806704f2027404a800a813b075c02980290c62001c15883f50139025e084806f00a618c400382b107ea125424f86e3031617440e44067802a07a400e802703ae014c08483f5056200ac03880290c62001c15d830d0926025c072838700cd025e1f58303056200ec04b84e10cb63d2a038c18f018a079480e82ba802b009c08481e900a60054038806f018a079415d406f8c62014c00381d7005204fc089803b035601bc73e411382e20cf40bb4071a52e07a40298015004e0424318800700560ac41fa81d70392062c37182bb04f20794014807109221212038c2b103ae01c404ec38708b101c603881af01c901c609e818b270e0e841938174804f009c94b81f8804f009c038802b03d202540fc818d076e070a04ac3eb003a01ee1819146804f00ac0f48071000600741f583b7038602740cc818d0a1a01f418c80ef01ee009c01a4071805607a4710819d02a201c415582ad053610541d1800307d60b3c304407183d23884015807107d60edc03681c504720072038d297076e0782037c33f067a440a018c0530c62001c09f9155024a0cfc0ba402b8c62075c146812d022607a4158805307ea) (ReplayFast.packedGroup 5 0x10fc027958906fe034c00b81ee8013000c00080090016000c17e80010942004402083f9041a002c00182fd0002128400880410946012c15883f50d2a3eb402d400b8002000c00480030032014c00582348033000400183a8801b000c21f4001801a006400180010142169c270822a801b006400182470032000c0ab8aab03f600340a340198416195c00c803502f200740c280812a8a015c11082ff006e010c0334019844207ea009c4b9026d0016010843e8007004c00e80050036000c01e80130932031c155801901864c6c00e824300c600c200cc20b0032004c001803d018e007c04c807305e6007405c84cf0cb601c4a6886d502c61c6a00fc019000600f4aa282ab053a006c009849b018e031403681a700b2022401181d9058e007c01481c90a0a04ec1ce810702e6332c0e74023829a01cc02b82f30172133c0118025027203f402e8809101e2364a648957017635ec1e94025803a053404494ef0c7d008e1dc82f301fa203c011401980260064000806c803f0b24ac4401b8036030c0fc401b81d6004e00d82210186000c01e95450936043c009801f04a2013200dc01b20a607ec019810b004a000c01e80c7018a006c267803f020a03d4205874903d20e040ad82e30f1200a403e80d6807f00cc08584cf070200fc0b2834d08124f7407c403f804a0c140198003007a551402b80b9018e031400d84cf06da00fc2cd85c929f2237c065918301fa01cc03d80290282046c027407b80f64bc201fc003007a031c062836d070207a401283050066551402b80b90036133c07f859f007e00a4094808700f715ac03d807d81f601c203dc0d7023a039a01fc10b0236061c171804f01ee06c43a4855101965012019c003007a0314120804f039204f401f8017243100960fc803d040207a421d8003093605a4063837f00f607240128087015600d41308032804b00f4100837f03d20094131407b86fe00f410081e90876000c24d81690452031c062807b00fa4b6401e8003018a031c24d820102d2021cab8802880fb0b5412d80de80f70dac0da82e708a60b4c29880872785006e01e801a80ef1c0c06640658e06019201dc03b07d501c638182ee80db0a3c1f5406b8e060302016c02d07d5018638181e280bf1c0c08b40538e0602ca025c7030285012604f83ea808b1c0c03540398e0606da000c703000100de4f183ea806b19fc1f5401f8006015c01284e7000a007c1f5801d0932133c82f85630baa00d41c582e5030a0c1408180e1022204ac3eb40358cae0fcc03f80ef01e60484182877522fa4922012c0050002007e33f801c800b001400f8243051d007e0028001252e))) (q (ReplayFast.packedGroup 4 0x14001800b04420abc0008609000a0aac000810f05960074153800b0b4e3884115400d80060004304400b8416001415782ab018e0004001810f003a002c09b87f3059600aa005c005021e000c23e80db0012138404c8efe8013000c1224005800600241058005001e002c010818d001a10a4008400d8012002c010800c80170024105800b008a00140e5800f0116024412482530006005c302806505820184314802f056e0d2c1d08107063d005e00180050012072c00782490416000405681fd001600e4045809104a6005c04d870b0c9201d40588076802f000c00280090396003c124820b000202b400580450116024404982c100be18a40d48213004e000c00280090396003c124820b000202b4008c1fd026d002e0378008800b00240e580690012082c2708001000612cc004820b09c2000c00580050c09002e00481cb0006002c05a823d04161964270820705860b1428e85270b960acc2e2400b8012082c270800b00120b14105800100061734304869900d5002e00186050c7612842e640098012002c001802d00020744120801702ce024c00e801100f1005e00880090442013c28740118006002401680010016074411082f7003a024c0fc400b801200b4000800308a20024110800100060bdc17c801d020a03d426f8047079e) (q (ReplayFast.packedGroup 2 0x244c00a810f003a015425c81468013002c00280010006104c007820b021e0b2c00e805500560024009400f80160ff2006c0031f91002e00580050002000c006821904750036005800100060142005c005055e002c110800d000a0aac005800f00060b2c087801d0bb2000400881670c7d004600082a6801f) (ReplayFast.packedGroup 1 0x681fb000a002c0048003000e000c000800b000a014401d4009800a000400180090092)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35306 : (runProg 6 (evenMask 217) (s35306,get4 s35306 0) p35306).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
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
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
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
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h27 h30 h64 h78 h87 h90 h91 h93 h102 h124 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u29 := (R u93 Z1466 93)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s35306 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3372,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u87 Z969 87),Z4368,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5480,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2518 113),(R Z7086 u30 30),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u8 Z160 8),Z3613,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1096,(R Z4917 u78 78),Z1096,Z1096⟩,⟨(R u109 (R u102 Z1925 102) 109),Z5962,(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨Z2673,(R Z7332 u16 16),Z2673,Z2673⟩⟩,⟨⟨(R u1 Z423 1),Z3821,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1219,(R Z5078 u78 78),Z1219,Z1219⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6506,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2834,(R Z7503 u30 30),Z2834,Z2834⟩⟩,⟨⟨(R u45 Z627 45),(R Z4156 u78 78),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u124 (R u90 Z1454 90) 124),Z5273,(R u124 (R u90 Z1454 90) 124),(R u124 (R u90 Z1454 90) 124)⟩,⟨(R u109 Z2314 109),(R Z6809 u30 30),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3080 124),(R Z7784 u30 30),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3420,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1002,Z4584,Z1002,Z1002⟩,⟨Z1781,Z5755,Z1781,Z1781⟩,⟨(R u113 Z2550 113),(R Z7175 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z194,Z3652,Z194,Z194⟩,⟨Z1126,Z4947,Z1126,Z1126⟩,⟨(R u102 Z1988 102),Z6130,(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨Z2731,(R (R Z7353 u16 16) u30 30),Z2731,Z2731⟩⟩,⟨⟨(R u90 Z499 90),Z3861,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u93 (R u90 Z1286 90) 93),(R Z5148 u78 78),(R u93 (R u90 Z1286 90) 93),(R u93 (R u90 Z1286 90) 93)⟩,⟨(R u43 Z2217 43),(R Z6586 u30 30),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2869,(R Z7588 u30 30),Z2869,Z2869⟩⟩,⟨⟨(R Z748 u16 16),Z4194,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1515 93),Z5303,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u45 Z2336 45),(R (R Z6873 u64 64) u128 128),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u109 Z3137 109),(R (R Z7841 u64 64) u128 128),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3465,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1023,Z4676,Z1023,Z1023⟩,⟨Z1841,Z5782,Z1841,Z1841⟩,⟨(R u49 Z2591 49),Z7275,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u8 Z261 8),Z3716,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u87 Z1176 87),Z5017,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2022,(R Z6236 u16 16),Z2022,Z2022⟩,⟨(R u102 Z2772 102),(R Z7374 u16 16),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R u107 Z551 107),Z3886,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u90 Z1350 90),(R Z5176 u78 78),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u107 Z2237 107),(R (R Z6706 u64 64) u128 128),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u113 Z2924 113),(R Z7657 u30 30),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z822,Z4247,Z822,Z822⟩,⟨(R u27 Z1591 27),Z5376,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨Z2435,(R (R Z6923 u16 16) u30 30),Z2435,Z2435⟩,Z3191⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3522,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1040,Z4713,Z1040,Z1040⟩,⟨Z1878,Z5842,Z1878,Z1878⟩,⟨Z2651,(R Z7310 u16 16),Z2651,Z2651⟩⟩,⟨⟨(R u8 Z354 8),Z3765,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u87 Z1192 87),Z5049,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u8 Z2068 8),Z6342,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2804,(R (R Z7433 u64 64) u128 128),Z2804,Z2804⟩⟩,⟨⟨Z603,Z4105,Z603,Z603⟩,⟨(R u27 Z1372 27),Z5203,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u107 Z2273 107),(R Z6764 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u124 (R u90 Z2985 90) 124),(R Z7734 u30 30),(R u124 (R u90 Z2985 90) 124),(R u124 (R u90 Z2985 90) 124)⟩⟩,⟨⟨(R Z904 u26 26),Z4312,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5410,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2495 49),(R Z6992 u30 30),(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3392,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z990,Z4562,Z990,Z990⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5493,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2522,(R (R Z7117 u64 64) u128 128),Z2522,Z2522⟩⟩,⟨⟨Z176,Z3617,Z176,Z176⟩,⟨Z1102,Z4922,Z1102,Z1102⟩,⟨(R u102 Z1973 102),Z5986,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u49 Z2682 49),(R Z7337 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z455,Z3827,Z455,Z455⟩,⟨(R u87 Z1228 87),(R Z5083 u78 78),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2175,(R (R Z6530 u64 64) u128 128),Z2175,Z2175⟩,⟨Z2844,(R Z7522 u30 30),Z2844,Z2844⟩⟩,⟨⟨(R u109 Z659 109),(R Z4167 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u124 Z1458 124),Z5279,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2322 109),Z6824,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R u124 Z3100 124) u128 128),(R (R (R Z7790 u30 30) u64 64) u128 128),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3436,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1006,Z4602,Z1006,Z1006⟩,⟨(R u43 Z1802 43),Z5760,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2554 113),(R (R Z7179 u16 16) u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3658,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1131,Z4956,Z1131,Z1131⟩,⟨(R u102 Z1992 102),Z6174,(R u102 Z1992 102),(R u102 Z1992 102)⟩,⟨Z2745,(R Z7359 u16 16),Z2745,Z2745⟩⟩,⟨⟨(R Z507 u78 78),Z3874,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u90 Z1336 90),(R Z5153 u78 78),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u43 Z2224 43),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2878,(R Z7601 u30 30),Z2878,Z2878⟩⟩,⟨⟨Z752,Z4220,Z752,Z752⟩,⟨(R u93 (R u90 Z1546 90) 93),Z5309,(R u93 (R u90 Z1546 90) 93),(R u93 (R u90 Z1546 90) 93)⟩,⟨(R u109 Z2358 109),Z6889,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 Z3145 109),(R (R Z7850 u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3491,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1027,Z4690,Z1027,Z1027⟩,⟨Z1853,Z5796,Z1853,Z1853⟩,⟨(R u113 Z2605 113),(R Z7295 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3722,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u87 Z1180 87),Z5025,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2044,(R Z6284 u16 16),Z2044,Z2044⟩,⟨(R u102 Z2776 102),(R Z7390 u16 16),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨Z579,Z4054,Z579,Z579⟩,⟨(R u90 Z1354 90),(R Z5181 u78 78),(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨(R u107 Z2241 107),Z6719,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2946,Z7668,Z2946,Z2946⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z4251,(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨(R u87 Z1606 87),Z5381,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6930 u16 16),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R Z3206 u128 128)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3531,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1064 u23 23) u29 29),Z4718,(R (R Z1064 u23 23) u29 29),(R (R Z1064 u23 23) u29 29)⟩,⟨Z1883,Z5852,Z1883,Z1883⟩,⟨(R u124 Z2659 124),(R Z7317 u16 16),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u8 Z360 8),Z3774,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u87 Z1196 87),Z5056,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u102 Z2078 102),(R Z6366 u30 30),(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨(R u87 Z2817 87),(R Z7453 u30 30),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z609,Z4114,Z609,Z609⟩,⟨(R u27 Z1384 27),Z5212,(R u27 Z1384 27),(R u27 Z1384 27)⟩,⟨(R u107 Z2277 107),(R Z6768 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u90 Z2990 90),(R (R (R Z7740 u30 30) u64 64) u128 128),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u90 Z920 90),Z4332,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1656,Z5417,Z1656,Z1656⟩,⟨(R u49 Z2503 49),(R Z7005 u30 30),(R u49 Z2503 49),(R u49 Z2503 49)⟩,Z3263⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3397,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z994,Z4568,Z994,Z994⟩,⟨(R Z1754 u38 38),Z5498,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u49 Z2526 49),(R Z7139 u30 30),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z183,Z3632,Z183,Z183⟩,⟨Z1111,Z4931,Z1111,Z1111⟩,⟨(R u102 Z1980 102),Z6010,(R u102 Z1980 102),(R u102 Z1980 102)⟩,⟨(R u49 Z2694 49),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z472,Z3831,Z472,Z472⟩,⟨(R u87 Z1234 87),(R Z5092 u78 78),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2195,Z6558,Z2195,Z2195⟩,⟨Z2852,(R Z7533 u30 30),Z2852,Z2852⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z4174 u78 78),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u93 Z1497 93),Z5292,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2326 109),(R Z6848 u30 30),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R u124 Z3104 124) u128 128),(R (R (R Z7796 u30 30) u64 64) u128 128),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3454,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1014,Z4620,Z1014,Z1014⟩,⟨(R u107 Z1818 107),Z5772,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2558 113),(R Z7186 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3683,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1139,Z4961,Z1139,Z1139⟩,⟨Z1996,(R Z6198 u30 30),Z1996,Z1996⟩,⟨(R Z2757 u38 38),(R (R Z7363 u16 16) u30 30),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨(R u43 Z521 43),Z3878,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u90 Z1341 90),(R Z5159 u78 78),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u107 Z2228 107),(R (R Z6650 u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z2887 u128 128),(R Z7643 u30 30),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z772,Z4234,Z772,Z772⟩,⟨(R u93 (R u90 Z1552 90) 93),Z5320,(R u93 (R u90 Z1552 90) 93),(R u93 (R u90 Z1552 90) 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6901 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3158⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3500,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1031,Z4695,Z1031,Z1031⟩,⟨Z1862,Z5807,Z1862,Z1862⟩,⟨(R u113 Z2616 113),(R Z7299 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u8 Z309 8),Z3756,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u87 Z1184 87),Z5038,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2054,Z6310,Z2054,Z2054⟩,⟨(R u102 Z2780 102),Z7401,(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨(R Z590 u16 16),Z4082,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u90 Z1358 90),(R Z5186 u78 78),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u43 Z2246 43),Z6736,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R (R Z2970 u26 26) u60 60),(R (R Z7677 u64 64) u128 128),(R (R Z2970 u26 26) u60 60),(R (R Z2970 u26 26) u60 60)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4274,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 (R u87 Z1613 87) 93),Z5397,(R u93 (R u87 Z1613 87) 93),(R u93 (R u87 Z1613 87) 93)⟩,⟨(R Z2482 u128 128),Z6949,(R Z2482 u128 128),(R Z2482 u128 128)⟩,(R Z3210 u128 128)⟩⟩,⟨⟨⟨Z139,Z3551,Z139,Z139⟩,⟨(R u93 (R u87 Z1070 87) 93),(R Z4904 u78 78),(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨Z1887,Z5858,Z1887,Z1887⟩,⟨(R u124 Z2663 124),(R Z7321 u16 16),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u8 Z369 8),Z3799,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u87 Z1200 87),(R Z5064 u78 78),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u102 Z2087 102),(R (R Z6446 u64 64) u128 128),(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨Z2821,(R Z7457 u30 30),Z2821,Z2821⟩⟩,⟨⟨Z613,Z4120,Z613,Z613⟩,⟨(R u27 Z1418 27),Z5217,(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u45 Z2301 45),(R Z6774 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u43 Z3011 43),(R Z7773 u30 30),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u90 Z926 90),Z4348,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1668,Z5468,Z1668,Z1668⟩,⟨(R u113 Z2508 113),Z7050,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3412,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z998,Z4574,Z998,Z998⟩,⟨(R u102 Z1769 102),Z5504,(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R u49 Z2530 49),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z190 u72 72),Z3639,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1121 u30 30),Z4936,(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨(R u102 Z1984 102),Z6102,(R u102 Z1984 102),(R u102 Z1984 102)⟩,⟨(R u113 Z2714 113),(R Z7347 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z484 u26 26),Z3842,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1245,(R Z5097 u78 78),Z1245,Z1245⟩,⟨Z2205,(R Z6574 u30 30),Z2205,Z2205⟩,⟨(R Z2864 u64 64),(R (R Z7551 u64 64) u128 128),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z4186 u78 78),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u93 Z1509 93),Z5298,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u45 Z2330 45),(R Z6852 u30 30),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u45 Z3113 45),Z7834,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3460,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1019,Z4660,Z1019,Z1019⟩,⟨(R u107 Z1830 107),Z5777,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2579 49),(R (R Z7256 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z247,Z3708,Z247,Z247⟩,⟨Z1145,Z5012,Z1145,Z1145⟩,⟨Z2017,Z6222,Z2017,Z2017⟩,⟨(R u102 Z2768 102),(R (R Z7367 u16 16) u30 30),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨(R u43 (R u27 Z532 27) 43),Z3882,(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R u90 Z1345 90),(R Z5164 u78 78),(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨(R u107 Z2233 107),(R (R Z6686 u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z2891 u128 128),(R Z7653 u30 30),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z776,Z4239,Z776,Z776⟩,⟨Z1572,Z5325,Z1572,Z1572⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6919 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3510,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1035,Z4705,Z1035,Z1035⟩,⟨Z1873,Z5816,Z1873,Z1873⟩,⟨Z2640,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2640,Z2640⟩⟩,⟨⟨(R u87 Z343 87),Z3761,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1188 87),Z5043,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u8 Z2058 8),Z6322,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2792,(R Z7414 u30 30),Z2792,Z2792⟩⟩,⟨⟨Z596,Z4096,Z596,Z596⟩,⟨(R u27 Z1365 27),Z5193,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u107 Z2269 107),(R Z6748 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u124 (R u90 Z2976 90) 124),Z7682,(R u124 (R u90 Z2976 90) 124),(R u124 (R u90 Z2976 90) 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4292,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1630,Z5404,Z1630,Z1630⟩,⟨(R Z2486 u128 128),Z6976,(R Z2486 u128 128),(R Z2486 u128 128)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨Z149,Z3560,Z149,Z149⟩,⟨(R u93 Z1077 93),(R Z4912 u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u45 Z1905 45),Z5865,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u124 Z2669 124),(R Z7327 u16 16),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3813,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u8 Z1215 8),(R Z5069 u78 78),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6490 u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u87 Z2829 87),(R (R Z7478 u64 64) u128 128),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z617,(R Z4132 u78 78),Z617,Z617⟩,⟨(R u90 Z1450 90),Z5268,(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u45 Z2309 45),(R (R Z6792 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z7779 u30 30),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨Z932,Z4352,Z932,Z932⟩,⟨(R Z1675 u128 128),Z5475,(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u113 Z2513 113),(R Z7056 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3375,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u87 Z981 87),Z4554,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5488,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2519 113),(R Z7098 u30 30),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z161,Z3614,Z161,Z161⟩,⟨Z1098,(R Z4919 u78 78),Z1098,Z1098⟩,⟨(R u109 Z1931 109),(R Z5966 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u124 Z2674 124),(R Z7333 u16 16),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z429,Z3823,Z429,Z429⟩,⟨(R u8 Z1220 8),(R Z5079 u78 78),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6514,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2840,Z7507,Z2840,Z2840⟩⟩,⟨⟨(R u45 Z631 45),(R Z4164 u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u124 (R u90 Z1455 90) 124),Z5275,(R u124 (R u90 Z1455 90) 124),(R u124 (R u90 Z1455 90) 124)⟩,⟨(R u109 Z2315 109),(R Z6820 u30 30),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3087 124),(R (R (R Z7786 u30 30) u64 64) u128 128),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3432,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1003,Z4586,Z1003,Z1003⟩,⟨Z1784,Z5756,Z1784,Z1784⟩,⟨(R u113 Z2551 113),(R Z7176 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3653,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1127,Z4948,Z1127,Z1127⟩,⟨(R u102 Z1989 102),(R Z6134 u30 30),(R u102 Z1989 102),(R u102 Z1989 102)⟩,⟨Z2734,(R Z7356 u16 16),Z2734,Z2734⟩⟩,⟨⟨Z500,Z3866,Z500,Z500⟩,⟨(R u93 (R u90 Z1287 90) 93),(R Z5150 u78 78),(R u93 (R u90 Z1287 90) 93),(R u93 (R u90 Z1287 90) 93)⟩,⟨(R u43 Z2221 43),(R Z6588 u30 30),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2870,(R Z7598 u30 30),Z2870,Z2870⟩⟩,⟨⟨(R Z749 u16 16),Z4196,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u93 Z1516 93),Z5305,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u45 Z2339 45),(R (R Z6877 u64 64) u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u109 Z3139 109),Z7843,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3467,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1024,Z4678,Z1024,Z1024⟩,⟨Z1849,Z5784,Z1849,Z1849⟩,⟨(R u113 Z2602 113),(R (R Z7291 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3718,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u87 Z1177 87),Z5019,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2032,(R Z6250 u16 16),Z2032,Z2032⟩,⟨Z2773,(R Z7375 u16 16),Z2773,Z2773⟩⟩,⟨⟨(R u107 Z556 107),Z3934,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u90 Z1351 90),(R Z5177 u78 78),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u107 Z2238 107),(R (R Z6710 u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u113 Z2928 113),(R (R (R Z7659 u30 30) u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),Z4248,(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨(R u93 (R u87 Z1600 87) 93),Z5377,(R u93 (R u87 Z1600 87) 93),(R u93 (R u87 Z1600 87) 93)⟩,⟨(R Z2456 u64 64),(R Z6924 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3202⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3524,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1041,Z4714,Z1041,Z1041⟩,⟨Z1879,Z5845,Z1879,Z1879⟩,⟨(R Z2652 u60 60),(R (R Z7311 u16 16) u30 30),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u8 Z356 8),Z3767,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u87 Z1193 87),Z5050,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u8 Z2069 8),(R (R Z6346 u64 64) u128 128),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R Z2809 u23 23),(R Z7444 u30 30),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z604,Z4106,Z604,Z604⟩,⟨(R u27 Z1377 27),Z5204,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z6765 u16 16),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u124 Z2986 124),(R Z7735 u30 30),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z906,Z4329,Z906,Z906⟩,⟨(R (R Z1650 u16 16) u64 64),Z5411,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2496 49),Z6993,(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3393,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z991,Z4563,Z991,Z991⟩,⟨Z1731,Z5494,Z1731,Z1731⟩,⟨(R u49 Z2523 49),(R Z7128 u30 30),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z177,Z3618,Z177,Z177⟩,⟨Z1105,Z4927,Z1105,Z1105⟩,⟨(R u102 Z1975 102),Z5990,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u49 Z2687 49),(R Z7338 u16 16),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z459,Z3828,Z459,Z459⟩,⟨(R u87 Z1229 87),(R Z5084 u78 78),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2176,(R Z6534 u30 30),Z2176,Z2176⟩,⟨Z2846,Z7526,Z2846,Z2846⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4168 u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u124 Z1459 124),Z5281,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u109 Z2323 109),(R (R Z6828 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R u124 Z3101 124) u128 128),(R Z7791 u30 30),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3439,Z35,Z35⟩,⟨Z1007,Z4604,Z1007,Z1007⟩,⟨(R u43 Z1804 43),Z5768,(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u113 Z2555 113),(R Z7180 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3660,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1133,Z4957,Z1133,Z1133⟩,⟨(R u102 Z1993 102),Z6178,(R u102 Z1993 102),(R u102 Z1993 102)⟩,⟨Z2749,(R Z7360 u16 16),Z2749,Z2749⟩⟩,⟨⟨Z512,Z3875,Z512,Z512⟩,⟨(R u90 Z1337 90),(R Z5155 u78 78),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u43 Z2225 43),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2879,(R Z7602 u30 30),Z2879,Z2879⟩⟩,⟨⟨Z753,Z4228,Z753,Z753⟩,⟨(R u93 Z1547 93),Z5312,(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R Z6892 u30 30),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3495,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1028,Z4692,Z1028,Z1028⟩,⟨Z1856,Z5801,Z1856,Z1856⟩,⟨(R u113 Z2612 113),(R Z7296 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z300,Z3733,Z300,Z300⟩,⟨(R u87 Z1181 87),Z5027,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2046,(R (R (R Z6292 u16 16) u64 64) u128 128),Z2046,Z2046⟩,⟨(R u102 Z2777 102),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨(R Z586 u16 16),Z4056,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u90 Z1355 90),(R Z5182 u78 78),(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨Z2242,(R Z6722 u30 30),Z2242,Z2242⟩,⟨Z2952,Z7673,Z2952,Z2952⟩⟩,⟨⟨(R Z828 u72 72),Z4252,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u87 Z1607 87),Z5384,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z6931 u16 16) u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R Z3207 u128 128)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3545,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1065 u23 23),Z4720,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1884,Z5853,Z1884,Z1884⟩,⟨Z2660,(R Z7318 u16 16),Z2660,Z2660⟩⟩,⟨⟨(R u8 Z363 8),Z3793,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u87 Z1197 87),(R Z5057 u78 78),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2080,(R Z6368 u30 30),Z2080,Z2080⟩,⟨Z2818,(R Z7454 u30 30),Z2818,Z2818⟩⟩,⟨⟨Z610,Z4116,Z610,Z610⟩,⟨(R u27 Z1385 27),Z5213,(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z6769 u16 16),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u90 Z2991 90),(R (R Z7747 u64 64) u128 128),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨Z922,Z4333,Z922,Z922⟩,⟨Z1659,Z5464,Z1659,Z1659⟩,⟨(R u49 Z2505 49),(R Z7006 u30 30),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3399,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z995,Z4570,Z995,Z995⟩,⟨Z1755,Z5499,Z1755,Z1755⟩,⟨(R u49 Z2527 49),(R Z7140 u30 30),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z187,Z3633,Z187,Z187⟩,⟨Z1114,Z4932,Z1114,Z1114⟩,⟨(R u102 Z1981 102),(R (R Z6025 u64 64) u128 128),(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨(R u113 Z2708 113),(R Z7343 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z477,Z3832,Z477,Z477⟩,⟨(R u87 Z1236 87),(R Z5093 u78 78),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2202,Z6562,Z2202,Z2202⟩,⟨Z2853,(R Z7534 u30 30),Z2853,Z2853⟩⟩,⟨⟨(R Z693 u16 16),(R Z4176 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1501 93),Z5294,(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u109 Z2327 109),(R Z6849 u30 30),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3105,(R (R Z7816 u64 64) u128 128),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3455,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1016,Z4650,Z1016,Z1016⟩,⟨(R u107 Z1819 107),Z5773,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2574,(R Z7193 u30 30),Z2574,Z2574⟩⟩,⟨⟨(R u65 Z231 65),Z3684,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1140,Z4962,Z1140,Z1140⟩,⟨Z2002,Z6202,Z2002,Z2002⟩,⟨Z2762,(R (R Z7364 u16 16) u30 30),Z2762,Z2762⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z3879,(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R u90 Z1342 90),(R Z5160 u78 78),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u107 Z2229 107),(R (R Z6670 u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z2888 u128 128),Z7647,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z773,Z4236,Z773,Z773⟩,⟨(R u93 Z1554 93),Z5321,(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6908 u30 30),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3163⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3501,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1032,Z4696,Z1032,Z1032⟩,⟨Z1863,Z5810,Z1863,Z1863⟩,⟨(R u113 Z2617 113),(R Z7302 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3758,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1185 87),Z5040,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2055,(R Z6314 u30 30),Z2055,Z2055⟩,⟨Z2782,(R Z7402 u30 30),Z2782,Z2782⟩⟩,⟨⟨(R Z591 u16 16),Z4083,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u90 Z1359 90),(R Z5188 u78 78),(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨(R u43 Z2247 43),(R Z6739 u30 30),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R (R Z2972 u26 26) u60 60),Z7678,(R (R Z2972 u26 26) u60 60),(R (R Z2972 u26 26) u60 60)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4276,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1614 93),Z5401,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨Z2483,(R Z6950 u30 30),Z2483,Z2483⟩,Z3211⟩⟩,⟨⟨⟨Z141,Z3553,Z141,Z141⟩,⟨(R u87 Z1071 87),(R Z4905 u78 78),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1888,Z5859,Z1888,Z1888⟩,⟨Z2664,(R Z7322 u16 16),Z2664,Z2664⟩⟩,⟨⟨(R u8 Z372 8),Z3800,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1201,(R Z5066 u78 78),Z1201,Z1201⟩,⟨(R u102 Z2089 102),(R Z6458 u30 30),(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨(R u87 Z2822 87),(R Z7458 u30 30),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z614,(R Z4124 u78 78),Z614,Z614⟩,⟨(R u27 Z1419 27),Z5218,(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u45 Z2306 45),(R Z6777 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u43 Z3016 43),(R (R (R Z7775 u30 30) u64 64) u128 128),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u90 Z927 90),Z4349,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1672,Z5469,Z1672,Z1672⟩,⟨(R u113 Z2509 113),(R (R Z7052 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3413,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z999,Z4575,Z999,Z999⟩,⟨(R u102 Z1770 102),Z5505,(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u49 Z2531 49),(R (R Z7171 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z191,Z3641,Z191,Z191⟩,⟨Z1122,Z4937,Z1122,Z1122⟩,⟨(R u102 Z1985 102),Z6110,(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨(R u113 Z2718 113),(R Z7348 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u90 Z488 90),Z3847,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R Z1253 u72 72),(R Z5098 u78 78),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u43 Z2212 43),(R Z6578 u30 30),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2865 u64 64),(R (R Z7556 u64 64) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z724,(R Z4188 u78 78),Z724,Z724⟩,⟨(R u93 Z1510 93),Z5299,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u45 Z2332 45),(R Z6853 u30 30),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 Z3117 45),(R (R Z7836 u64 64) u128 128),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3462,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1020,Z4668,Z1020,Z1020⟩,⟨Z1833,Z5778,Z1833,Z1833⟩,⟨(R u49 Z2587 49),(R Z7258 u30 30),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u8 Z249 8),Z3710,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1146,Z5014,Z1146,Z1146⟩,⟨Z2018,Z6226,Z2018,Z2018⟩,⟨Z2769,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z2769,Z2769⟩⟩,⟨⟨(R u107 Z542 107),Z3883,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u90 Z1346 90),(R Z5172 u78 78),(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨(R u107 Z2234 107),Z6690,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z2892 u128 128),(R Z7654 u30 30),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z809,Z4240,Z809,Z809⟩,⟨(R u27 Z1578 27),Z5326,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6920 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3517,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1036,Z4706,Z1036,Z1036⟩,⟨Z1875,Z5838,Z1875,Z1875⟩,⟨Z2647,(R Z7307 u16 16),Z2647,Z2647⟩⟩,⟨⟨(R u87 Z345 87),Z3762,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u87 Z1189 87),Z5045,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u8 Z2059 8),Z6330,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2793,Z7424,Z2793,Z2793⟩⟩,⟨⟨Z597,Z4100,Z597,Z597⟩,⟨(R u27 Z1366 27),Z5198,(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R u107 Z2270 107),Z6758,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u90 Z2982 90),(R (R Z7684 u64 64) u128 128),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4296,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1646 u16 16) u30 30),Z5406,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u49 Z2490 49),Z6979,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3572,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R u93 (R u87 Z1082 87) 93),(R Z4914 u78 78),(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨(R Z1913 u38 38),Z5868,(R Z1913 u38 38),(R Z1913 u38 38)⟩,⟨Z2670,(R Z7328 u16 16),Z2670,Z2670⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3816,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1216,(R Z5071 u78 78),Z1216,Z1216⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6494,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u87 Z2831 87),(R (R Z7482 u64 64) u128 128),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z618,(R Z4150 u78 78),Z618,Z618⟩,⟨(R u90 Z1451 90),Z5270,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u45 Z2310 45),Z6796,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R (R (R Z7781 u30 30) u64 64) u128 128),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z936,Z4362,Z936,Z936⟩,⟨(R Z1676 u128 128),Z5476,(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨(R u113 Z2515 113),(R (R Z7059 u16 16) u30 30),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3378,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z986 u91 91),Z4556,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5489,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2520 113),(R Z7109 u30 30),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z165,Z3615,Z165,Z165⟩,⟨Z1099,(R Z4920 u78 78),Z1099,Z1099⟩,⟨(R u102 Z1970 102),Z5970,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2677,(R (R Z7334 u16 16) u30 30),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z437 65),Z3825,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u8 Z1221 8),(R Z5081 u78 78),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6522,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2841,(R (R Z7511 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R u45 Z633 45),(R Z4165 u78 78),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1456,Z5276,Z1456,Z1456⟩,⟨(R u109 Z2316 109),Z6822,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3098 124),(R Z7787 u30 30),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3433,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1004,Z4588,Z1004,Z1004⟩,⟨(R u43 Z1789 43),Z5757,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2552 113),(R Z7177 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3654,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1128,Z4950,Z1128,Z1128⟩,⟨(R u102 Z1990 102),Z6138,(R u102 Z1990 102),(R u102 Z1990 102)⟩,⟨Z2736,(R Z7357 u16 16),Z2736,Z2736⟩⟩,⟨⟨(R u90 Z501 90),Z3868,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1334 90),(R Z5151 u78 78),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u43 Z2222 43),(R Z6590 u30 30),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2872,(R Z7599 u30 30),Z2872,Z2872⟩⟩,⟨⟨Z750,Z4214,Z750,Z750⟩,⟨(R u93 Z1517 93),Z5306,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u109 Z2356 109),(R (R Z6882 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7845 u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3488,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1025,Z4680,Z1025,Z1025⟩,⟨Z1850,Z5785,Z1850,Z1850⟩,⟨(R u113 Z2603 113),(R Z7293 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u102 Z283 102),Z3719,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u87 Z1178 87),Z5020,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2041,(R Z6262 u16 16),Z2041,Z2041⟩,⟨(R u102 Z2774 102),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨(R Z559 u91 91),Z3970,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u90 Z1352 90),(R Z5178 u78 78),(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R u107 Z2239 107),Z6713,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u113 Z2937 113),(R (R Z7666 u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),Z4249,(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨(R u93 Z1601 93),Z5378,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R Z2457 u16 16),(R Z6925 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3203⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3525,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1042,Z4715,Z1042,Z1042⟩,⟨Z1881,Z5846,Z1881,Z1881⟩,⟨(R Z2653 u60 60),(R Z7314 u16 16),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u8 Z357 8),Z3769,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u87 Z1194 87),Z5052,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u102 Z2076 102),Z6358,(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨(R Z2810 u23 23),Z7448,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z605,Z4107,Z605,Z605⟩,⟨(R u27 Z1378 27),Z5206,(R u27 Z1378 27),(R u27 Z1378 27)⟩,⟨(R u107 Z2275 107),(R Z6766 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u124 (R u90 Z2987 90) 124),(R Z7736 u30 30),(R u124 (R u90 Z2987 90) 124),(R u124 (R u90 Z2987 90) 124)⟩⟩,⟨⟨(R Z907 u26 26),Z4330,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5413,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2499 49),(R Z7003 u30 30),(R u49 Z2499 49),(R u49 Z2499 49)⟩,(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3394,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z992,Z4564,Z992,Z992⟩,⟨Z1745,Z5495,Z1745,Z1745⟩,⟨(R u49 Z2524 49),(R Z7137 u30 30),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z181,Z3619,Z181,Z181⟩,⟨Z1107,Z4928,Z1107,Z1107⟩,⟨(R u102 Z1976 102),(R Z5994 u30 30),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u49 Z2688 49),(R Z7339 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z466,Z3829,Z466,Z466⟩,⟨(R u87 Z1231 87),(R Z5086 u78 78),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2177,Z6542,Z2177,Z2177⟩,⟨Z2847,(R Z7531 u30 30),Z2847,Z2847⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4170 u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1493 93),Z5283,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2324 109),(R Z6839 u30 30),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3102 124),(R (R (R Z7793 u30 30) u64 64) u128 128),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3451,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1008,Z4608,Z1008,Z1008⟩,⟨Z1807,Z5769,Z1807,Z1807⟩,⟨(R u113 Z2556 113),(R Z7183 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3665,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1134,Z4959,Z1134,Z1134⟩,⟨(R u102 Z1994 102),Z6190,(R u102 Z1994 102),(R u102 Z1994 102)⟩,⟨Z2752,(R (R (R Z7361 u16 16) u64 64) u128 128),Z2752,Z2752⟩⟩,⟨⟨(R u43 Z516 43),Z3876,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u90 Z1338 90),(R Z5156 u78 78),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u107 Z2226 107),(R (R (R Z6599 u30 30) u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2882,(R (R (R Z7604 u30 30) u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨Z755,Z4230,Z755,Z755⟩,⟨(R u93 Z1549 93),Z5317,(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u109 Z2361 109),Z6895,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3496,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1029,Z4693,Z1029,Z1029⟩,⟨Z1858,Z5805,Z1858,Z1858⟩,⟨(R u113 Z2613 113),(R Z7297 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u8 Z304 8),Z3735,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨(R u87 Z1182 87),Z5028,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2048,Z6294,Z2048,Z2048⟩,⟨Z2778,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨(R Z587 u16 16),Z4064,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u90 Z1356 90),(R Z5183 u78 78),(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨(R u43 Z2243 43),(R (R Z6730 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2963,Z7674,Z2963,Z2963⟩⟩,⟨⟨(R (R Z829 u72 72) u78 78),Z4254,(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨Z1608,Z5388,Z1608,Z1608⟩,⟨Z2476,Z6936,Z2476,Z2476⟩,(R Z3208 u128 128)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3546,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1067 u29 29),Z4730,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1885,Z5855,Z1885,Z1885⟩,⟨Z2661,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2661,Z2661⟩⟩,⟨⟨(R u8 Z365 8),Z3794,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u87 Z1198 87),(R Z5058 u78 78),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2081,Z6394,Z2081,Z2081⟩,⟨Z2819,(R Z7455 u30 30),Z2819,Z2819⟩⟩,⟨⟨Z611,Z4118,Z611,Z611⟩,⟨(R u27 Z1386 27),Z5215,(R u27 Z1386 27),(R u27 Z1386 27)⟩,⟨(R u45 Z2299 45),(R (R Z6770 u16 16) u30 30),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u90 Z2992 90),(R (R Z7762 u64 64) u128 128),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u90 Z923 90),Z4344,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1663,Z5466,Z1663,Z1663⟩,⟨(R u113 Z2506 113),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3401,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z996,Z4572,Z996,Z996⟩,⟨(R Z1756 u38 38),Z5501,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u49 Z2528 49),(R Z7141 u30 30),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z188 u72 72),Z3635,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1116 u30 30),Z4933,(R Z1116 u30 30),(R Z1116 u30 30)⟩,⟨(R u102 Z1982 102),Z6062,(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨(R u113 Z2712 113),(R (R Z7344 u16 16) u30 30),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z480 u26 26),Z3837,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1240,(R Z5095 u78 78),Z1240,Z1240⟩,⟨Z2203,(R (R Z6566 u64 64) u128 128),Z2203,Z2203⟩,⟨Z2856,(R Z7536 u30 30),Z2856,Z2856⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z4182 u78 78),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u93 Z1506 93),Z5296,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u109 Z2328 109),(R Z6850 u30 30),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 Z3108 45),(R (R Z7831 u64 64) u128 128),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3456,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1017,Z4652,Z1017,Z1017⟩,⟨(R u107 Z1827 107),Z5774,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2575,(R Z7218 u30 30),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z232 65),Z3688,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1142,Z4964,Z1142,Z1142⟩,⟨Z2006,Z6206,Z2006,Z2006⟩,⟨(R u102 Z2763 102),(R (R Z7365 u16 16) u30 30),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R u43 (R u27 Z528 27) 43),Z3880,(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,⟨(R u90 Z1343 90),(R Z5161 u78 78),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u107 Z2230 107),Z6678,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2889,(R (R Z7651 u64 64) u128 128),Z2889,Z2889⟩⟩,⟨⟨Z774,Z4237,Z774,Z774⟩,⟨(R u90 Z1558 90),Z5322,(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6917 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨Z88,Z3505,Z88,Z88⟩,⟨Z1033,Z4702,Z1033,Z1033⟩,⟨Z1866,Z5812,Z1866,Z1866⟩,⟨Z2626,(R Z7303 u16 16),Z2626,Z2626⟩⟩,⟨⟨Z341,Z3759,Z341,Z341⟩,⟨(R u87 Z1186 87),Z5041,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u8 Z2056 8),(R Z6316 u30 30),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2787,Z7406,Z2787,Z2787⟩⟩,⟨⟨Z592,Z4084,Z592,Z592⟩,⟨(R u27 Z1361 27),(R Z5189 u78 78),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u43 Z2249 43),Z6745,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u124 Z2973 124),Z7679,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4280,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u87 Z1618 87),Z5402,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R Z2484 u128 128),(R Z6962 u30 30),(R Z2484 u128 128),(R Z2484 u128 128)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3557,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R u87 Z1072 87),(R Z4906 u78 78),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1889,Z5862,Z1889,Z1889⟩,⟨(R u124 Z2665 124),(R (R Z7323 u16 16) u30 30),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z3810,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1212,(R Z5067 u78 78),Z1212,Z1212⟩,⟨Z2092,(R Z6460 u30 30),Z2092,Z2092⟩,⟨(R u87 Z2823 87),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z615,(R Z4128 u78 78),Z615,Z615⟩,⟨(R u27 Z1421 27),Z5220,(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u45 Z2307 45),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u43 (R u27 Z3018 27) 43),(R Z7776 u30 30),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨Z928,Z4350,Z928,Z928⟩,⟨(R Z1673 u128 128),Z5471,(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u113 Z2510 113),(R Z7053 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3415,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1000,Z4576,Z1000,Z1000⟩,⟨(R u102 Z1774 102),Z5508,(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u49 Z2532 49),(R Z7173 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z192 u72 72),Z3649,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1124,Z4942,Z1124,Z1124⟩,⟨(R u102 Z1986 102),Z6114,(R u102 Z1986 102),(R u102 Z1986 102)⟩,⟨(R u113 Z2719 113),(R Z7350 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z489,Z3849,Z489,Z489⟩,⟨Z1254,(R Z5100 u78 78),Z1254,Z1254⟩,⟨(R u43 Z2213 43),(R Z6580 u30 30),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2866 u64 64),(R (R Z7560 u64 64) u128 128),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z746 u16 16),Z4190,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1513 93),Z5301,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u45 Z2333 45),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u45 Z3119 45),Z7837,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3463,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1021,Z4672,Z1021,Z1021⟩,⟨Z1837,Z5779,Z1837,Z1837⟩,⟨(R u49 Z2588 49),(R Z7259 u30 30),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u8 Z250 8),Z3713,(R u8 Z250 8),(R u8 Z250 8)⟩,⟨Z1147,Z5015,Z1147,Z1147⟩,⟨Z2020,(R (R Z6230 u64 64) u128 128),Z2020,Z2020⟩,⟨(R u102 Z2770 102),(R Z7370 u16 16),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u107 Z545 107),Z3884,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u90 Z1347 90),(R Z5173 u78 78),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u107 Z2235 107),(R (R Z6698 u64 64) u128 128),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u49 Z2902 49),(R Z7655 u30 30),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z810,Z4245,Z810,Z810⟩,⟨(R u27 Z1579 27),Z5373,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6921 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3519,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1037,Z4707,Z1037,Z1037⟩,⟨Z1876,Z5839,Z1876,Z1876⟩,⟨(R Z2649 u60 60),(R Z7308 u16 16),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u87 Z346 87),Z3763,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1190 87),Z5046,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2066,Z6334,Z2066,Z2066⟩,⟨Z2795,(R Z7425 u30 30),Z2795,Z2795⟩⟩,⟨⟨Z599,Z4102,Z599,Z599⟩,⟨(R u27 Z1367 27),Z5201,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6759,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u124 Z2983 124),(R (R Z7686 u64 64) u128 128),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4300,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1647 u30 30) u64 64),Z5407,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u49 Z2491 49),(R (R Z6981 u64 64) u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3237⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3575,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u93 (R u87 Z1083 87) 93),(R Z4915 u78 78),(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨(R u109 (R u102 Z1918 102) 109),Z5871,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨(R u124 Z2671 124),(R Z7330 u16 16),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z3817,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R u8 Z1217 8),(R Z5072 u78 78),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6498 u30 30),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u87 Z2832 87),(R Z7492 u30 30),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4152 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u124 (R u90 Z1452 90) 124),Z5271,(R u124 (R u90 Z1452 90) 124),(R u124 (R u90 Z1452 90) 124)⟩,⟨(R u45 Z2311 45),(R Z6797 u30 30),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u107 Z3037 107),(R Z7782 u30 30),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z959 u23 23),Z4364,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R Z1677 u128 128),Z5477,(R Z1677 u128 128),(R Z1677 u128 128)⟩,⟨(R u113 Z2516 113),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3380,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z989,Z4561,Z989,Z989⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5492,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2521 113),Z7112,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z175,Z3616,Z175,Z175⟩,⟨Z1101,Z4921,Z1101,Z1101⟩,⟨(R u102 Z1972 102),Z5974,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2681,(R Z7336 u16 16),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z440 65),Z3826,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1223 u23 23),(R Z5082 u78 78),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z2155,Z6526,Z2155,Z2155⟩,⟨Z2843,(R Z7513 u30 30),Z2843,Z2843⟩⟩,⟨⟨(R u109 Z657 109),(R Z4166 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u124 Z1457 124),Z5278,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 Z2317 109),Z6823,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R u124 Z3099 124) u128 128),(R Z7788 u30 30),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3434,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1005,Z4600,Z1005,Z1005⟩,⟨(R u43 Z1801 43),Z5759,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2553 113),(R Z7178 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3656,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1130,Z4951,Z1130,Z1130⟩,⟨(R u102 Z1991 102),(R Z6172 u16 16),(R u102 Z1991 102),(R u102 Z1991 102)⟩,⟨Z2743,(R Z7358 u16 16),Z2743,Z2743⟩⟩,⟨⟨(R u90 Z505 90),Z3873,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u90 Z1335 90),(R Z5152 u78 78),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u43 Z2223 43),(R Z6594 u30 30),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2873,(R Z7600 u30 30),Z2873,Z2873⟩⟩,⟨⟨Z751,Z4216,Z751,Z751⟩,⟨(R u93 Z1518 93),Z5308,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R Z6883 u64 64) u128 128),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨(R u109 Z3143 109),(R (R Z7847 u64 64) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3489,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1026,Z4688,Z1026,Z1026⟩,⟨Z1852,Z5788,Z1852,Z1852⟩,⟨(R u113 Z2604 113),(R Z7294 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u102 Z292 102),Z3721,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u87 Z1179 87),Z5023,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2043,(R Z6269 u16 16),Z2043,Z2043⟩,⟨Z2775,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨Z565,(R Z4052 u78 78),Z565,Z565⟩,⟨(R u90 Z1353 90),(R Z5179 u78 78),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u107 Z2240 107),(R Z6715 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2942,Z7667,Z2942,Z2942⟩⟩,⟨⟨(R Z826 u78 78),Z4250,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u93 Z1602 93),Z5380,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6928 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R Z3205 u128 128)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3528,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1063 u23 23) u29 29),Z4716,(R (R Z1063 u23 23) u29 29),(R (R Z1063 u23 23) u29 29)⟩,⟨Z1882,Z5849,Z1882,Z1882⟩,⟨(R Z2654 u60 60),(R Z7315 u16 16),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u8 Z359 8),Z3773,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u87 Z1195 87),Z5053,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u102 Z2077 102),Z6362,(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨Z2815,(R (R Z7452 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨Z608,Z4108,Z608,Z608⟩,⟨(R u27 Z1383 27),Z5207,(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z6767 u16 16),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u124 (R u90 Z2988 90) 124),(R Z7738 u30 30),(R u124 (R u90 Z2988 90) 124),(R u124 (R u90 Z2988 90) 124)⟩⟩,⟨⟨(R Z908 u26 26),Z4331,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1654,Z5414,Z1654,Z1654⟩,⟨(R u49 Z2502 49),(R Z7004 u30 30),(R u49 Z2502 49),(R u49 Z2502 49)⟩,(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3395,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z993,Z4566,Z993,Z993⟩,⟨Z1746,Z5497,Z1746,Z1746⟩,⟨(R u49 Z2525 49),(R Z7138 u30 30),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z182,Z3620,Z182,Z182⟩,⟨Z1108,Z4930,Z1108,Z1108⟩,⟨(R u102 Z1979 102),Z6002,(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨(R u49 Z2693 49),(R Z7341 u16 16),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z470,Z3830,Z470,Z470⟩,⟨(R u87 Z1232 87),(R Z5087 u78 78),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2178,Z6550,Z2178,Z2178⟩,⟨Z2850,(R Z7532 u30 30),Z2850,Z2850⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4172 u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1494 93),Z5284,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2325 109),(R (R Z6847 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R u124 Z3103 124) u128 128),(R (R (R Z7795 u30 30) u64 64) u128 128),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3452,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1009,Z4616,Z1009,Z1009⟩,⟨(R u107 Z1815 107),Z5770,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2557 113),(R Z7185 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3680,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1137,Z4960,Z1137,Z1137⟩,⟨(R u102 Z1995 102),Z6194,(R u102 Z1995 102),(R u102 Z1995 102)⟩,⟨(R Z2755 u38 38),(R (R Z7362 u16 16) u30 30),(R Z2755 u38 38),(R Z2755 u38 38)⟩⟩,⟨⟨(R u43 Z519 43),Z3877,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u90 Z1340 90),(R Z5158 u78 78),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u107 Z2227 107),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2885,(R Z7634 u30 30),Z2885,Z2885⟩⟩,⟨⟨Z758,Z4232,Z758,Z758⟩,⟨(R u93 (R u90 Z1550 90) 93),Z5318,(R u93 (R u90 Z1550 90) 93),(R u93 (R u90 Z1550 90) 93)⟩,⟨(R u109 (R u102 Z2363 102) 109),(R (R Z6900 u64 64) u128 128),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3498,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1030,Z4694,Z1030,Z1030⟩,⟨Z1859,Z5806,Z1859,Z1859⟩,⟨(R u113 Z2614 113),(R (R Z7298 u16 16) u30 30),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u8 Z307 8),Z3737,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨(R u87 Z1183 87),Z5036,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2049,Z6306,Z2049,Z2049⟩,⟨(R u102 Z2779 102),Z7399,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R Z588 u16 16),Z4081,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u90 Z1357 90),(R Z5185 u78 78),(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨(R u43 Z2244 43),(R Z6732 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R (R Z2968 u26 26) u60 60),Z7675,(R (R Z2968 u26 26) u60 60),(R (R Z2968 u26 26) u60 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4256,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 (R u87 Z1612 87) 93),Z5389,(R u93 (R u87 Z1612 87) 93),(R u93 (R u87 Z1612 87) 93)⟩,⟨Z2479,(R Z6937 u30 30),Z2479,Z2479⟩,Z3209⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3547,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1068 u23 23) u29 29),Z4732,(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z1886,Z5856,Z1886,Z1886⟩,⟨(R u124 Z2662 124),(R Z7320 u16 16),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u8 Z366 8),Z3795,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u87 Z1199 87),(R Z5063 u78 78),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u102 Z2086 102),(R (R Z6398 u64 64) u128 128),(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨(R u87 Z2820 87),(R Z7456 u30 30),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z612,Z4119,Z612,Z612⟩,⟨Z1413,Z5216,Z1413,Z1413⟩,⟨(R u45 Z2300 45),(R Z6773 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2999,(R Z7769 u30 30),Z2999,Z2999⟩⟩,⟨⟨(R u90 Z924 90),Z4346,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1665,Z5467,Z1665,Z1665⟩,⟨(R u113 Z2507 113),(R (R Z7035 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3403,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z997,Z4573,Z997,Z997⟩,⟨(R u102 Z1768 102),Z5502,(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u49 Z2529 49),(R Z7142 u30 30),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z189 u72 72),Z3637,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1119 u30 30),Z4935,(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨(R u102 Z1983 102),(R Z6066 u30 30),(R u102 Z1983 102),(R u102 Z1983 102)⟩,⟨(R u113 Z2713 113),(R Z7345 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z483 u26 26),Z3840,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1242,(R Z5096 u78 78),Z1242,Z1242⟩,⟨Z2204,(R Z6570 u30 30),Z2204,Z2204⟩,⟨Z2859,(R (R (R Z7538 u30 30) u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z4184 u78 78),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u93 Z1507 93),Z5297,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨Z2329,(R Z6851 u30 30),Z2329,Z2329⟩,⟨(R u45 Z3111 45),Z7833,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3458,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1018,Z4656,Z1018,Z1018⟩,⟨(R u107 Z1828 107),Z5775,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2576 49),(R Z7239 u30 30),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z244,Z3707,Z244,Z244⟩,⟨Z1143,Z4965,Z1143,Z1143⟩,⟨Z2015,Z6214,Z2015,Z2015⟩,⟨Z2764,(R (R Z7366 u16 16) u30 30),Z2764,Z2764⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z3881,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u90 Z1344 90),(R Z5163 u78 78),(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨(R u107 Z2232 107),Z6682,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z2890 u128 128),(R Z7652 u30 30),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z775,Z4238,Z775,Z775⟩,⟨(R u90 Z1563 90),Z5323,(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6918 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3506,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1034,Z4704,Z1034,Z1034⟩,⟨Z1870,Z5813,Z1870,Z1870⟩,⟨Z2628,(R Z7304 u16 16),Z2628,Z2628⟩⟩,⟨⟨(R u87 Z342 87),Z3760,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u87 Z1187 87),Z5042,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2057,Z6318,Z2057,Z2057⟩,⟨Z2789,(R (R Z7410 u64 64) u128 128),Z2789,Z2789⟩⟩,⟨⟨Z593,Z4088,Z593,Z593⟩,⟨(R u27 Z1362 27),(R Z5192 u78 78),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u43 Z2251 43),(R (R Z6747 u64 64) u128 128),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u124 Z2975 124),(R (R Z7681 u64 64) u128 128),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4288,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1625,Z5403,Z1625,Z1625⟩,⟨(R Z2485 u128 128),(R Z6973 u30 30),(R Z2485 u128 128),(R Z2485 u128 128)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u8 Z147 8),Z3559,(R u8 Z147 8),(R u8 Z147 8)⟩,⟨(R u93 Z1076 93),(R Z4911 u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1890,Z5864,Z1890,Z1890⟩,⟨(R u124 Z2668 124),(R Z7325 u16 16),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3811,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u8 Z1213 8),(R Z5068 u78 78),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R Z2100 u72 72),Z6470,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R u87 Z2828 87),Z7474,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z616,(R Z4130 u78 78),Z616,Z616⟩,⟨Z1430,Z5221,Z1430,Z1430⟩,⟨(R u45 Z2308 45),(R Z6784 u30 30),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7777 u30 30),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u90 Z929 90),Z4351,(R u90 Z929 90),(R u90 Z929 90)⟩,⟨(R Z1674 u128 128),Z5472,(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u113 Z2511 113),(R Z7055 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3417,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1001,Z4582,Z1001,Z1001⟩,⟨(R u102 Z1775 102),Z5754,(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R u113 Z2549 113),(R Z7174 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z193 u72 72),Z3651,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1125,Z4946,Z1125,Z1125⟩,⟨(R u102 Z1987 102),Z6126,(R u102 Z1987 102),(R u102 Z1987 102)⟩,⟨(R u113 Z2720 113),(R Z7351 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u90 Z495 90),Z3854,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R (R Z1279 u26 26) u29 29),(R Z5101 u78 78),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨(R u43 Z2214 43),(R Z6582 u30 30),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2867,(R Z7569 u30 30),Z2867,Z2867⟩⟩,⟨⟨(R Z747 u16 16),Z4192,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1514 93),Z5302,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u45 Z2335 45),(R (R Z6862 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 Z3134 109),(R (R Z7839 u64 64) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3464,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1022,Z4674,Z1022,Z1022⟩,⟨Z1840,Z5781,Z1840,Z1840⟩,⟨(R u49 Z2590 49),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u8 Z258 8),Z3715,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨(R u87 Z1175 87),Z5016,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2021,(R Z6234 u16 16),Z2021,Z2021⟩,⟨Z2771,(R Z7371 u16 16),Z2771,Z2771⟩⟩,⟨⟨(R u107 Z547 107),Z3885,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u90 Z1348 90),(R Z5174 u78 78),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u107 Z2236 107),Z6702,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2916,(R Z7656 u30 30),Z2916,Z2916⟩⟩,⟨⟨Z813,Z4246,Z813,Z813⟩,⟨Z1582,Z5375,Z1582,Z1582⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6922 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3189⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3521,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1038,Z4708,Z1038,Z1038⟩,⟨Z1877,Z5841,Z1877,Z1877⟩,⟨(R Z2650 u60 60),(R Z7309 u16 16),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R Z348 u72 72),Z3764,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u87 Z1191 87),Z5047,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u8 Z2067 8),Z6338,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2801,Z7429,Z2801,Z2801⟩⟩,⟨⟨Z602,Z4104,Z602,Z602⟩,⟨(R u27 Z1371 27),Z5202,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u107 Z2272 107),Z6761,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u124 Z2984 124),(R (R (R Z7704 u30 30) u64 64) u128 128),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z883,Z4310,Z883,Z883⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5408,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2492 49),(R Z6983 u30 30),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3248⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3578,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1095,(R Z4916 u78 78),Z1095,Z1095⟩,⟨(R u109 (R u102 Z1924 102) 109),Z5958,(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨(R u124 Z2672 124),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R u1 Z414 1),Z3818,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u8 Z1218 8),(R Z5073 u78 78),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6502,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u87 Z2833 87),Z7502,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u45 Z625 45),(R Z4154 u78 78),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u90 Z1453 90),Z5272,(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u45 Z2312 45),(R (R Z6805 u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u107 Z3042 107),(R Z7783 u30 30),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u87 Z968 87),Z4366,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1678,Z5479,Z1678,Z1678⟩,⟨(R u113 Z2517 113),(R Z7073 u30 30),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3359⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35306 ok35306)
