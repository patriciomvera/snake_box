import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s32731 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539285) (lf 57349) (lf 57349)) (node (lf 12550627467) (lf 1144008873553674264) (lf 12550627467) (lf 12550627467)) (node (lf 117111747289221) (lf 7600923351756606799930) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047258149) (lf 1062924286635638792) (lf 7047258149) (lf 7047258149))) (node (node (lf 40133852209159) (lf 878307490654584856) (lf 40133852209159) (lf 40133852209159)) (node (lf 1324114368224616482) (lf 12885426204) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 114912724033677) (lf 116009215295500) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718415) (lf 103363623321614) (lf 17114718415) (lf 17114718415))) (node (node (lf 918828891648401540) (lf 13087801408) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 130854635782286) (lf 7379535385880762466334) (lf 130854635782286) (lf 130854635782286)) (node (lf 1008921229322190992) (lf 116009483436068) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 17114816703) (lf 114361827065936) (lf 17114816703) (lf 17114816703))) (node (node (lf 1220629) (lf 7084261372214724771856) (lf 1220629) (lf 1220629)) (node (lf 9224227824150620029098) (lf 1008919577772163150) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2056347) (lf 130856044626030) (lf 2056347) (lf 2056347)) (node (lf 3309861) (lf 129754989428784) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335431) (lf 3195235) (lf 1335431) (lf 1335431)) (node (lf 105014166282395) (lf 7379535382582227583000) (lf 105014166282395) (lf 105014166282395)) (node (lf 1646665) (lf 9371846814931498893376) (lf 1646665) (lf 1646665)) (node (lf 7449927719) (lf 936836692819181580) (lf 7449927719) (lf 7449927719))) (node (node (lf 110510650499205) (lf 116559171977244) (lf 110510650499205) (lf 110510650499205)) (node (lf 57727112224777) (lf 918839882200645660) (lf 57727112224777) (lf 57727112224777)) (node (lf 100948774286038799349235726) (lf 116008007041038) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1990771) (lf 1071944682177413140) (lf 1990771) (lf 1990771))) (node (node (lf 10671480971) (lf 16912769148) (lf 10671480971) (lf 10671480971)) (node (lf 133603213615283) (lf 9371864810638310735902) (lf 133603213615283) (lf 133603213615283)) (node (lf 990909030104334484) (lf 950357389318963242) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3227907) (lf 747687701318516772) (lf 3227907) (lf 3227907))) (node (node (lf 117108257235091) (lf 8264952072126085890064) (lf 117108257235091) (lf 117108257235091)) (node (lf 1135012671898730668) (lf 7527136372163099492404) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 14832804045) (lf 7674485120582419595272) (lf 14832804045) (lf 14832804045)) (node (lf 3227955) (lf 103366039339058) (lf 3227955) (lf 3227955)))) (node (node (node (lf 2483200005) (lf 3449251) (lf 2483200005) (lf 2483200005)) (node (lf 123705863905425) (lf 9371954879332323426328) (lf 123705863905425) (lf 123705863905425)) (node (lf 110514207752328) (lf 8265069196502723313736) (lf 110514207752328) (lf 110514207752328)) (node (lf 16846282987) (lf 1062926485121531916) (lf 16846282987) (lf 16846282987))) (node (node (lf 5033287691) (lf 878307491057238046) (lf 5033287691) (lf 5033287691)) (node (lf 129205167038635) (lf 954876376337989660) (lf 129205167038635) (lf 129205167038635)) (node (lf 1712209) (lf 1071972719723921428) (lf 1712209) (lf 1712209)) (node (lf 8389615723) (lf 936830093333495828) (lf 8389615723) (lf 8389615723))) (node (node (lf 44531361882121) (lf 1008911880586788928) (lf 44531361882121) (lf 44531361882121)) (node (lf 12148170917) (lf 123156577386536) (lf 12148170917) (lf 12148170917)) (node (lf 1728663) (lf 14160920624) (lf 1728663) (lf 1728663)) (node (lf 3326221) (lf 801730900605157412) (lf 3326221) (lf 3326221))) (node (node (lf 10671562903) (lf 8265006115321614434320) (lf 10671562903) (lf 10671562903)) (node (lf 1144019871287689374) (lf 123157785346106) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1585320401457348688) (lf 7231862342004387381256) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3473729) (lf 1062963873886077008) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2617319431) (lf 1597475) (lf 2617319431) (lf 2617319431)) (node (lf 10773132748219717271556) (lf 918826688060915740) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 44535388872717) (lf 1004393985495842824) (lf 44535388872717) (lf 44535388872717)) (node (lf 1135037413930598604) (lf 87970460073998) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 81000833945388945089052676) (lf 123156846370912) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1062952877763674252) (lf 918828892587393054) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 6510223433) (lf 122609506451536) (lf 6510223433) (lf 6510223433)) (node (lf 1711436586065690716) (lf 91270203375654) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 114909770817673) (lf 7084234350616960499728) (lf 114909770817673) (lf 114909770817673)) (node (lf 1384601) (lf 12886310976) (lf 1384601) (lf 1384601)) (node (lf 614427) (lf 130856045215854) (lf 614427) (lf 614427)) (node (lf 3375389) (lf 1062952877293404198) (lf 3375389) (lf 3375389))) (node (node (lf 10805780629) (lf 954846689523630104) (lf 10805780629) (lf 10805780629)) (node (lf 614467) (lf 113263388508236) (lf 614467) (lf 614467)) (node (lf 1990885) (lf 882808890184990728) (lf 1990885) (lf 1990885)) (node (lf 3342667) (lf 1071971067906293840) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 155655) (lf 3391835) (lf 155655) (lf 155655)) (node (lf 1279072873654468628) (lf 9297969744653746339864) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 8412670170696942895236) (lf 7600959380553625829434) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564549) (lf 639588116121894924) (lf 7852564549) (lf 7852564549))) (node (node (lf 40134926082057) (lf 1144021517937393688) (lf 40134926082057) (lf 40134926082057)) (node (lf 15503532199) (lf 14227767324) (lf 15503532199) (lf 15503532199)) (node (lf 130306960629957) (lf 950363984375562252) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449976881) (lf 8707800029585975410702) (lf 7449976881) (lf 7449976881))) (node (node (lf 43432789794827) (lf 13690830915) (lf 43432789794827) (lf 43432789794827)) (node (lf 4362477609) (lf 9371783745845017919518) (lf 4362477609) (lf 4362477609)) (node (lf 1745107) (lf 950352991003951142) (lf 1745107) (lf 1745107)) (node (lf 17114833121) (lf 12617777268) (lf 17114833121) (lf 17114833121))) (node (node (lf 15944596496389) (lf 92368640737296) (lf 15944596496389) (lf 15944596496389)) (node (lf 9224227823600260169882) (lf 105565196386356) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510321741) (lf 630578717843881992) (lf 6510321741) (lf 6510321741)) (node (lf 3227943) (lf 107759119401008) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597579) (lf 3342697) (lf 1597579) (lf 1597579)) (node (lf 8191075032088930599054) (lf 9371783742546483036184) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 57729259970569) (lf 9371864829330008408128) (lf 57729259970569) (lf 57729259970569)) (node (lf 130857387475110) (lf 6567779557548658819084) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 110511187435657) (lf 138546786885660) (lf 110511187435657) (lf 110511187435657)) (node (lf 11342766217) (lf 1135012667535654940) (lf 11342766217) (lf 11342766217)) (node (lf 114912858300615) (lf 116009215361044) (lf 114912858300615) (lf 114912858300615)) (node (lf 137455262646450) (lf 7674584206371291693076) (lf 137455262646450) (lf 137455262646450))) (node (node (lf 113810124955783) (lf 17046683715) (lf 113810124955783) (lf 113810124955783)) (node (lf 1089973376486105250) (lf 9371900839435329765406) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 729159) (lf 116009886089258) (lf 729159) (lf 729159)) (node (lf 3318163) (lf 7674593222366639472676) (lf 3318163) (lf 3318163))) (node (node (lf 117110136283269) (lf 112159850332176) (lf 117110136283269) (lf 117110136283269)) (node (lf 69823350956091) (lf 9298023803242437673012) (lf 69823350956091) (lf 69823350956091)) (node (lf 794719) (lf 738678308946083848) (lf 794719) (lf 794719)) (node (lf 3391797) (lf 8707746006181656166450) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10000343173) (lf 3391869) (lf 10000343173) (lf 10000343173)) (node (lf 1008911880453079184) (lf 837756396002066460) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 5302231115) (lf 9298167931624653324364) (lf 5302231115) (lf 5302231115)) (node (lf 1941613) (lf 936852085981970444) (lf 1941613) (lf 1941613))) (node (node (lf 13624254603) (lf 954870333990141982) (lf 13624254603) (lf 13624254603)) (node (lf 95119232770189) (lf 1008922871206674460) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535523155985) (lf 116009886548010) (lf 44535523155985) (lf 44535523155985)) (node (lf 16980599027) (lf 90170691289124) (lf 16980599027) (lf 16980599027))) (node (node (lf 10035389090457605750796) (lf 1144021520621748288) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 12685058213) (lf 7527136365566029725736) (lf 12685058213) (lf 12685058213)) (node (lf 122059885166742) (lf 950373882530496562) (lf 122059885166742) (lf 122059885166742)) (node (lf 3375377) (lf 855774096939008036) (lf 3375377) (lf 3375377))) (node (node (lf 711652314142883974) (lf 8265042144118633463824) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 21475369022) (lf 112163071557696) (lf 21475369022) (lf 21475369022)) (node (lf 15101206689) (lf 747672308155727880) (lf 15101206689) (lf 15101206689)) (node (lf 3178821) (lf 130854501073000) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10134560903) (lf 13087408144) (lf 10134560903) (lf 10134560903)) (node (lf 99517413531813) (lf 1134999473395925020) (lf 99517413531813) (lf 99517413531813)) (node (lf 100344237589254090412032012) (lf 116011094310920) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9298226494919463764140) (lf 1071944681774759950) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9887797112474236461060) (lf 13087703092) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 11476983951) (lf 7084360459103108497438) (lf 11476983951) (lf 11476983951)) (node (lf 114912858317001) (lf 130856044986478) (lf 114912858317001) (lf 114912858317001)) (node (lf 16980598973) (lf 12617777200) (lf 16980598973) (lf 16980598973))) (node (node (lf 936836693155233932) (lf 810727101253779472) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 67623924949035) (lf 14228488276) (lf 67623924949035) (lf 67623924949035)) (node (lf 1810643) (lf 122608298033214) (lf 1810643) (lf 1810643)) (node (lf 3490077) (lf 936852087995236394) (lf 3490077) (lf 3490077))) (node (node (lf 1269787) (lf 86871619387416) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 139651667968076) (lf 1613893) (lf 1613893)) (node (lf 1990887) (lf 1071960074534895624) (lf 1990887) (lf 1990887)) (lf 3490125)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375457) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1302559) (lf 109961363914776) (lf 1302559) (lf 1302559)) (node (lf 6912860231) (lf 8265069188806141919290) (lf 6912860231) (lf 6912860231)) (node (lf 15906676901) (lf 8781289767206029213708) (lf 15906676901) (lf 15906676901))) (node (node (lf 79791760605869320014209030) (lf 286748) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 26940786663461) (lf 864793387331960860) (lf 26940786663461) (lf 26940786663461)) (node (lf 8117504253868195217548) (lf 116009215311886) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315726417) (lf 738678309751390228) (lf 7315726417) (lf 7315726417))) (node (node (lf 87420906365067) (lf 14227767331) (lf 87420906365067) (lf 87420906365067)) (node (lf 1466419) (lf 8265006123018195828766) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 950363986120392742) (lf 1744981) (lf 1744981)) (node (lf 2072801) (lf 1062963872007028816) (lf 2072801) (lf 2072801))) (node (node (lf 29139004465157) (lf 918828891647868944) (lf 29139004465157) (lf 29139004465157)) (node (lf 139100906021045) (lf 116560312827956) (lf 139100906021045) (lf 139100906021045)) (node (lf 8389369941) (lf 7674476113383164837896) (lf 8389369941) (lf 8389369941)) (node (lf 3195179) (lf 1071971067906097200) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1089541) (lf 3441009) (lf 1089541) (lf 1089541)) (node (lf 8191210140077751713934) (lf 9298023787849274884120) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 99135754527527676485877768) (lf 9371873836529263165504) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449976939) (lf 8781388846397831544844) (lf 7449976939) (lf 7449976939))) (node (node (lf 7379382255801213173892) (lf 139651063988252) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1342104577679573002) (lf 1008916274136809500) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 113813078204559) (lf 950352989795991572) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727329300533) (lf 1062930883168043028) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1187857) (lf 1135014320964337722) (lf 1187857) (lf 1187857)) (node (lf 1482805) (lf 98967321215016) (lf 1482805) (lf 1482805)) (node (lf 974931) (lf 116009886187562) (lf 974931) (lf 974931)) (node (lf 3178761) (lf 936838887815643172) (lf 3178761) (lf 3178761))) (node (node (lf 7822230218758660702340) (lf 138548129792016) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1432213954964701214) (lf 8265069185507607035956) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 1843423) (lf 103364831543304) (lf 1843423) (lf 1843423)) (node (lf 3506491) (lf 1062953978281427006) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11074117765) (lf 3506557) (lf 11074117765) (lf 11074117765)) (node (lf 319523) (lf 927828389891653660) (lf 319523) (lf 319523)) (node (lf 13893214411) (lf 9372081009808703979598) (lf 13893214411) (lf 13893214411)) (node (lf 8389501005) (lf 103363489202188) (lf 8389501005) (lf 8389501005))) (node (node (lf 11476885643) (lf 1144021518340046878) (lf 11476885643) (lf 11476885643)) (node (lf 130303739125901) (lf 1144037459110920220) (lf 130303739125901) (lf 130303739125901)) (node (lf 6510223439) (lf 122607493185586) (lf 6510223439) (lf 6510223439)) (node (lf 17114816747) (lf 936838893184614436) (lf 17114816747) (lf 17114816747))) (node (node (lf 88520417992845) (lf 1008922877850550356) (lf 88520417992845) (lf 88520417992845)) (node (lf 846776247694688404) (lf 9298023796645367906344) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 6510288969) (lf 116010423058482) (lf 6510288969) (lf 6510288969)) (node (lf 3522833) (lf 936838889426518052) (lf 3522833) (lf 3522833))) (node (node (lf 1261056275853262868) (lf 9298167898639304491024) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 12953575613) (lf 138551351017536) (lf 12953575613) (lf 12953575613)) (node (lf 942181) (lf 7674611221371986198536) (lf 942181) (lf 942181)) (node (lf 3293509) (lf 7674728344649111994430) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11208351879) (lf 107213927677976) (lf 11208351879) (lf 11208351879)) (node (lf 125906229502117) (lf 113261241024540) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912724082885) (lf 950373879711924232) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523735143) (lf 7674584203072756809742) (lf 8523735143) (lf 8523735143))) (node (node (lf 95117487743109) (lf 1135014320561684532) (lf 95117487743109) (lf 95117487743109)) (node (lf 16040419471) (lf 109961766567966) (lf 16040419471) (lf 16040419471)) (node (lf 114912858284177) (lf 1004393987374891044) (lf 114912858284177) (lf 114912858284177)) (node (lf 1139548160517701820) (lf 129753110380592) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1543675923) (lf 900799095143366672) (lf 1543675923) (lf 1543675923)) (node (lf 11585104751532957843482) (lf 900822191598796858) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1827019) (lf 1062965523690389572) (lf 1827019) (lf 1827019)) (node (lf 3440927) (lf 1062942977796407338) (lf 3440927) (lf 3440927))) (node (node (lf 3959660571) (lf 7526983234382605828120) (lf 3959660571) (lf 3959660571)) (node (lf 97926681115941660810297348) (lf 139651802185806) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925315) (lf 855758702970912776) (lf 1925315) (lf 1925315)) (lf 3440975)))) (node (node (node (node (lf 1335429) (lf 3490145) (lf 1335429) (lf 1335429)) (node (lf 10551960982613777367054) (lf 123155503644696) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 13490512007) (lf 7600959383852160712768) (lf 13490512007) (lf 13490512007)) (node (lf 7449944167) (lf 7674512144379207122956) (lf 7449944167) (lf 7449944167))) (node (node (lf 110510650499207) (lf 107215269134364) (lf 110510650499207) (lf 110510650499207)) (node (lf 57727649128487) (lf 1008908577555300380) (lf 57727649128487) (lf 57727649128487)) (node (lf 8707854109071898083468) (lf 950357387439915022) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1657385143260479568) (lf 103364831641620) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 113809185431687) (lf 15033172003) (lf 113809185431687) (lf 113809185431687)) (node (lf 11289920815357093109794) (lf 7600959365160463040542) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 102762974726248130400632852) (lf 1062965521677123622) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3162371) (lf 130852622024808) (lf 3162371) (lf 3162371))) (node (node (lf 83418980840614172431630340) (lf 98965710602256) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 139101174472877) (lf 7084387492795500675124) (lf 139101174472877) (lf 139101174472877)) (node (lf 8389369885) (lf 6124958618387998687240) (lf 8389369885) (lf 8389369885)) (node (lf 3326251) (lf 1071986461069115440) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630585349) (lf 3178869) (lf 4630585349) (lf 4630585349)) (node (lf 106113677910161) (lf 9371864807339775852568) (lf 106113677910161) (lf 106113677910161)) (node (lf 114912455614601) (lf 9298167925027583557696) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040960235) (lf 855760899175481356) (lf 16040960235) (lf 16040960235))) (node (node (lf 7379454317793767399556) (lf 10603749406) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 12550774955) (lf 954875276826345500) (lf 12550774955) (lf 12550774955)) (node (lf 8191291231262545068174) (lf 950363984912433172) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8523800679) (lf 103364025974804) (lf 8523800679) (lf 8523800679))) (node (node (lf 26939175854089) (lf 918839888039215168) (lf 26939175854089) (lf 26939175854089)) (node (lf 64324987297813) (lf 105564391079976) (lf 64324987297813) (lf 64324987297813)) (node (lf 581655) (lf 116012436029488) (lf 581655) (lf 581655)) (node (lf 3178765) (lf 846774597486788644) (lf 3178765) (lf 3178765))) (node (node (lf 1677910035) (lf 9371783738148436525072) (lf 1677910035) (lf 1677910035)) (node (lf 12819325087) (lf 109963645616186) (lf 12819325087) (lf 12819325087)) (node (lf 1843297) (lf 6125057697579801018376) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 1062957276816310340) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221798021) (lf 3408255) (lf 13221798021) (lf 13221798021)) (node (lf 1368227) (lf 1144001175226662940) (lf 1368227) (lf 1368227)) (node (lf 8634004080183119200394) (lf 9372081019704308629600) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 139104127590605) (lf 1062926485121990668) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 15944059559947) (lf 1597612) (lf 15944059559947) (lf 15944059559947)) (node (lf 130304812884109) (lf 7527028273677414498334) (lf 130304812884109) (lf 130304812884109)) (node (lf 5436448841) (lf 116011228725310) (lf 5436448841) (lf 5436448841)) (node (lf 9372081034555501134010) (lf 90170691846180) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 114909770817679) (lf 1144037463741677664) (lf 114909770817679) (lf 114909770817679)) (node (lf 1482921) (lf 12081004596) (lf 1482921) (lf 1482921)) (node (lf 1007709) (lf 114361826435152) (lf 1007709) (lf 1007709)) (node (lf 3408153) (lf 936839987327270950) (lf 3408153) (lf 3408153))) (node (node (lf 10268893333) (lf 864774695634042904) (lf 10268893333) (lf 10268893333)) (node (lf 12953559201) (lf 116561655005256) (lf 12953559201) (lf 12953559201)) (node (lf 876611) (lf 74773770403848) (lf 876611) (lf 876611)) (node (lf 3424585) (lf 1062953973449588798) (lf 3424585) (lf 3424585)))) (node (node (node (lf 7305658333200028598407) (lf 837753097467224088) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8412490009117514285188) (lf 864790088797028380) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 112713566560397) (lf 1062965519663857672) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114718443) (lf 103363622862862) (lf 17114718443) (lf 17114718443))) (node (node (lf 774698310208405636) (lf 12483584058) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16040583311) (lf 123155906297886) (lf 16040583311) (lf 16040583311)) (node (lf 123709085556881) (lf 116011094540324) (lf 123709085556881) (lf 123709085556881)) (node (lf 14093884496544365527102) (lf 936846589766008882) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12013707411) (lf 1143993478645252112) (lf 12013707411) (lf 12013707411)) (node (lf 103916399648939) (lf 1144024268058640456) (lf 103916399648939) (lf 103916399648939)) (node (lf 2056403) (lf 130856044576872) (lf 2056403) (lf 2056403)) (node (lf 3178789) (lf 104466221613104) (lf 3178789) (lf 3178789))) (node (node (lf 10671579283) (lf 92369177608216) (lf 10671579283) (lf 10671579283)) (node (lf 112713432342661) (lf 138553498501216) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876069) (lf 8781587002582412951560) (lf 1876069) (lf 1876069)) (lf 3391829))))) (node (node (node (node (node (lf 90117) (lf 3359063) (lf 90117) (lf 90117)) (node (lf 837756402512576650) (lf 98966247473176) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8412670172896167502018) (lf 7822284280641524072506) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852630117) (lf 720654015100207116) (lf 7852630117) (lf 7852630117))) (node (node (lf 22541666230281) (lf 918841536568459288) (lf 22541666230281) (lf 22541666230281)) (node (lf 10847144904496058220550) (lf 13422362652) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 130306960662733) (lf 122606285062156) (lf 130306960662733) (lf 130306960662733)) (node (lf 1144045712696983758) (lf 1062952875682791438) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1171471) (lf 13423370312) (lf 1171471) (lf 1171471)) (node (lf 130854635749518) (lf 7527109338470707314718) (lf 130854635749518) (lf 130854635749518)) (node (lf 1008921229322158224) (lf 122606553202724) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 17114718399) (lf 12617777256) (lf 17114718399) (lf 17114718399))) (node (node (lf 15944596496403) (lf 8264852992934283558928) (lf 15944596496403) (lf 15944596496403)) (node (lf 9224227824150620029082) (lf 1135020367338766414) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956932425629850) (lf 5239505895649074839560) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3326245) (lf 130854501072944) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1597575) (lf 3228003) (lf 1597575) (lf 1597575)) (node (lf 88521357582479) (lf 7527109335172172431384) (lf 88521357582479) (lf 88521357582479)) (node (lf 40136939708425) (lf 7600977398250670227520) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911047) (lf 87970326315020) (lf 16040911047) (lf 16040911047))) (node (node (lf 110511187370117) (lf 116561319460892) (lf 110511187370117) (lf 110511187370117)) (node (lf 57727649128457) (lf 927847081589604380) (lf 57727649128457) (lf 57727649128457)) (node (lf 100949364644900102929465358) (lf 1062965520066510862) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7852679219) (lf 87970863284244) (lf 7852679219) (lf 7852679219))) (node (node (lf 113810124955787) (lf 16913031292) (lf 113810124955787) (lf 113810124955787)) (node (lf 133602810945683) (lf 8265069173412979130398) (lf 133602810945683) (lf 133602810945683)) (node (lf 120960574963860) (lf 116011094589482) (lf 120960574963860) (lf 120960574963860)) (node (lf 3252619) (lf 6567788577942053109796) (lf 3252619) (lf 3252619))) (node (node (lf 117110136283283) (lf 102264245534736) (lf 117110136283283) (lf 117110136283283)) (node (lf 1135012671898681516) (lf 7600923348458071916596) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 16980353237) (lf 8781289765007005958152) (lf 16980353237) (lf 16980353237)) (node (lf 3277107) (lf 855781792715096114) (lf 3277107) (lf 3277107)))) (node (node (node (lf 4630683653) (lf 3187075) (lf 4630683653) (lf 4630683653)) (node (lf 864779649745617040) (lf 9372080980121890029592) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 114362699792520) (lf 8265096218100487585864) (lf 114362699792520) (lf 114362699792520)) (node (lf 16040943819) (lf 1071933684510490636) (lf 16040943819) (lf 16040943819))) (node (node (lf 9597722763) (lf 900827138461597726) (lf 9597722763) (lf 9597722763)) (node (lf 12550758539) (lf 1008919572671741980) (lf 12550758539) (lf 12550758539)) (node (lf 44535523156041) (lf 116008409792532) (lf 44535523156041) (lf 44535523156041)) (node (lf 8389615675) (lf 8781587009179482718228) (lf 8389615675) (lf 8389615675))) (node (node (lf 44533509398541) (lf 1008913531800387648) (lf 44533509398541) (lf 44533509398541)) (node (lf 12148170901) (lf 138549740404776) (lf 12148170901) (lf 12148170901)) (node (lf 1827015) (lf 116011094655026) (lf 1827015) (lf 1827015)) (node (lf 3162383) (lf 936852087592583204) (lf 3162383) (lf 3162383))) (node (node (lf 10268893319) (lf 9298023783451228373008) (lf 10268893319) (lf 10268893319)) (node (lf 1581121) (lf 138550948364346) (lf 1581121) (lf 1581121)) (node (lf 1585320401457315920) (lf 7674584199774221926408) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3506497) (lf 1071971073140834384) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1543626759) (lf 79167186239504) (lf 1543626759) (lf 1543626759)) (node (lf 10773348927599102173218) (lf 927833887449874460) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 59928820162573) (lf 950352988990685192) (lf 59928820162573) (lf 59928820162573)) (node (lf 1135037413930598572) (lf 103364831592462) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 9887797105876965343236) (lf 138551552737404) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8707709974640019669132) (lf 1135001674701570078) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750363153) (lf 14161281128) (lf 53331750363153) (lf 53331750363153)) (node (lf 14020088513050675347548) (lf 1062940782262845478) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 720655664502898824) (lf 711647907975233552) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 105565197238424) (lf 13423181896) (lf 105565197238424) (lf 105565197238424)) (node (lf 1007643) (lf 14161510516) (lf 1007643) (lf 1007643)) (node (lf 3391773) (lf 936839988938145830) (lf 3391773) (lf 3391773))) (node (node (lf 10268876937) (lf 1008889885857382424) (lf 10268876937) (lf 10268876937)) (node (lf 1614019) (lf 116561923440716) (lf 1614019) (lf 1614019)) (node (lf 1876163) (lf 936852085713534984) (lf 1876163) (lf 1876163)) (node (lf 3375437) (lf 114356994768976) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 548871) (lf 3490139) (lf 548871) (lf 548871)) (node (lf 1279072873654468620) (lf 9371756720948718764056) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 8412670172895966150788) (lf 8265042167208377647162) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852564517) (lf 846754804666581004) (lf 7852564517) (lf 7852564517))) (node (node (lf 79790579942186610048679940) (lf 107212987154460) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 15503515783) (lf 15033171996) (lf 15503515783) (lf 15503515783)) (node (lf 130305886822541) (lf 1004407179904008204) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449944145) (lf 8781587005880947834894) (lf 7449944145) (lf 7449944145))) (node (node (lf 43432789794823) (lf 13691805772) (lf 43432789794823) (lf 43432789794823)) (node (lf 3288670225) (lf 7527136360068471586846) (lf 3288670225) (lf 3288670225)) (node (lf 1728707) (lf 122606686961702) (lf 1728707) (lf 1728707)) (node (lf 2089185) (lf 107762877792324) (lf 2089185) (lf 2089185))) (node (node (lf 29139004497941) (lf 8264898028930557345808) (lf 29139004497941) (lf 29139004497941)) (node (lf 106115557187765) (lf 109963242962996) (lf 106115557187765) (lf 106115557187765)) (node (lf 8389402717) (lf 846753704886501384) (lf 8389402717) (lf 8389402717)) (node (lf 3309863) (lf 1062957271447273520) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335443) (lf 3285391) (lf 1335443) (lf 1335443)) (node (lf 8191210140627843104918) (lf 7527136356769936703512) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729796874249) (lf 7822347334334842257472) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047258185) (lf 7231862344203410636812) (lf 7047258185) (lf 7047258185))) (node (node (lf 110512261177481) (lf 138546787147804) (lf 110512261177481) (lf 110512261177481)) (node (lf 11342749833) (lf 1144019866924613660) (lf 11342749833) (lf 11342749833)) (node (lf 131405666967751) (lf 122606285127700) (lf 131405666967751) (lf 131405666967751)) (node (lf 68727329415253) (lf 7674611227969055965204) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 13892706439) (lf 17047249022) (lf 13892706439) (lf 13892706439)) (node (lf 1089970077883973778) (lf 9298167906335885885470) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 974937) (lf 1062965521945559082) (lf 974937) (lf 974937)) (node (lf 3350935) (lf 747687705076613156) (lf 3350935) (lf 3350935))) (node (node (lf 810731505810817156) (lf 113259361976336) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 69823350956063) (lf 9371846808334429126708) (lf 69823350956063) (lf 69823350956063)) (node (lf 778319) (lf 747685508200841224) (lf 778319) (lf 778319)) (node (lf 3522869) (lf 936846586813218866) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11074084997) (lf 3416479) (lf 11074084997) (lf 11074084997)) (node (lf 8265006124671624741008) (lf 864777994168942620) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 7181295691) (lf 9372081008709192351820) (lf 7181295691) (lf 7181295691)) (node (lf 8389501035) (lf 103363489103884) (lf 8389501035) (lf 8389501035))) (node (node (lf 10403045515) (lf 1008913529518686238) (lf 10403045515) (lf 10403045515)) (node (lf 130303739125925) (lf 1135023662652096540) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750412361) (lf 14161281072) (lf 53331750412361) (lf 53331750412361)) (node (lf 16980599019) (lf 801730904363253796) (lf 16980599019) (lf 16980599019))) (node (node (lf 10035389090457605750792) (lf 1135017070347386952) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 12685058197) (lf 7600923341861002149928) (lf 12685058197) (lf 12685058197)) (node (lf 6510288981) (lf 116010422960178) (lf 6510288981) (lf 6510288981)) (node (lf 3408145) (lf 7674728330355460833316) (lf 3408145) (lf 3408145))) (node (node (lf 1253401) (lf 7600977371862391160848) (lf 1253401) (lf 1253401)) (node (lf 175926223028272) (lf 113262583201856) (lf 175926223028272) (lf 175926223028272)) (node (lf 1013431976714698912) (lf 7674593206973476683784) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3195205) (lf 12617416808) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11208302727) (lf 107212584484888) (lf 11208302727) (lf 11208302727)) (node (lf 95119098552453) (lf 1144006672784883740) (lf 95119098552453) (lf 95119098552453)) (node (lf 100344827885064449117683724) (lf 950363984107126792) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1135037413527748780) (lf 87970460631054) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 95117487743115) (lf 878307492533633076) (lf 95117487743115) (lf 95117487743115)) (node (lf 16040419495) (lf 8264952079822667284510) (lf 16040419495) (lf 16040419495)) (node (lf 123709085573325) (lf 14161281140) (lf 123709085573325) (lf 123709085573325)) (node (lf 16980484317) (lf 107762877497392) (lf 16980484317) (lf 16980484317))) (node (node (lf 936836693155233928) (lf 9663905808) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 11584834533905444192282) (lf 15033794656) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1810635) (lf 1071972722542493758) (lf 1810635) (lf 1810635)) (node (lf 3522845) (lf 103365502369834) (lf 3522845) (lf 3522845))) (node (node (lf 2080612379) (lf 6862900447727854010392) (lf 2080612379) (lf 2080612379)) (node (lf 46734412161093) (lf 116562057658446) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892547) (lf 103363220766728) (lf 1892547) (lf 1892547)) (lf 3539277)))) (node (node (node (node (lf 1106053) (lf 3408225) (lf 1106053) (lf 1106053)) (node (lf 10551960965571011592206) (lf 112160387203096) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 5302181895) (lf 9371900854828492554298) (lf 5302181895) (lf 5302181895)) (node (lf 15369543845) (lf 720657313635139596) (lf 15369543845) (lf 15369543845))) (node (node (lf 79791760605869320014209028) (lf 1335324) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 22542605918217) (lf 900822184887795740) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707800064226900869260) (lf 950349690858405902) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315726385) (lf 765699907515662356) (lf 7315726385) (lf 7315726385))) (node (node (lf 9731956875) (lf 14228414548) (lf 9731956875) (lf 9731956875)) (node (lf 32439150206995) (lf 9298023791147809767454) (lf 32439150206995) (lf 32439150206995)) (node (lf 64327135043605) (lf 1004407181648838694) (lf 64327135043605) (lf 64327135043605)) (node (lf 2072769) (lf 1071971071261786192) (lf 2072769) (lf 2072769))) (node (node (lf 46731190509573) (lf 927836090902626320) (lf 46731190509573) (lf 46731190509573)) (node (lf 139100906021037) (lf 123157382692916) (lf 139100906021037) (lf 139100906021037)) (node (lf 6241820701) (lf 8707493781512778776584) (lf 6241820701) (lf 6241820701)) (node (lf 3244331) (lf 114356994572336) (lf 3244331) (lf 3244331)))) (node (node (node (lf 872488965) (lf 3457393) (lf 872488965) (lf 872488965)) (node (lf 88521357598865) (lf 9371810764144247308312) (lf 88521357598865) (lf 88521357598865)) (node (lf 99135754527527676485861384) (lf 8265096213702441074752) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7315742763) (lf 846767998806310924) (lf 7315742763) (lf 7315742763))) (node (node (lf 7379454313395251101828) (lf 878300893987373086) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1342130966965346338) (lf 1135017065582231580) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 131405532717199) (lf 116008409235476) (lf 131405532717199) (lf 131405532717199)) (node (lf 68727329169461) (lf 846774596413046804) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9346855575561) (lf 1144021520219095098) (lf 9346855575561) (lf 9346855575561)) (node (lf 29140480991253) (lf 7084360464600666636328) (lf 29140480991253) (lf 29140480991253)) (node (lf 679959) (lf 14161510448) (lf 679959) (lf 679959)) (node (lf 3211529) (lf 90166933192740) (lf 3211529) (lf 3211529))) (node (node (lf 954862087049461892) (lf 139647641436176) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12953575611) (lf 9371900851529957670964) (lf 12953575611) (lf 12953575611)) (node (lf 1827023) (lf 87970057879560) (lf 1827023) (lf 1827023)) (node (lf 3162431) (lf 1071961177536184382) (lf 3162431) (lf 3162431)))) (node (node (node (lf 13221601413) (lf 3539325) (lf 13221601413) (lf 13221601413)) (node (lf 352291) (lf 954849988058529820) (lf 352291) (lf 352291)) (node (lf 15772262603) (lf 9298167936022699835476) (lf 15772262603) (lf 15772262603)) (node (lf 139104127639757) (lf 8707745985290935238668) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 13624500363) (lf 11275624488) (lf 13624500363) (lf 13624500363)) (node (lf 103915460010125) (lf 1144052852273938460) (lf 103915460010125) (lf 103915460010125)) (node (lf 53331750412305) (lf 12617777235) (lf 53331750412305) (lf 53331750412305)) (node (lf 17114816699) (lf 90170691747876) (lf 17114816699) (lf 17114816699))) (node (node (lf 114908697059469) (lf 1144030866671910996) (lf 114908697059469) (lf 114908697059469)) (node (lf 12953493673) (lf 7822320299542938452008) (lf 12953493673) (lf 12953493673)) (node (lf 6510288921) (lf 116011228954686) (lf 6510288921) (lf 6510288921)) (node (lf 3277077) (lf 8781587017975575740452) (lf 3277077) (lf 3277077))) (node (node (lf 1261056275853262856) (lf 711652306021744664) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 12953575585) (lf 139650862661696) (lf 12953575585) (lf 12953575585)) (node (lf 827459) (lf 103363220209672) (lf 827459) (lf 827459)) (node (lf 3342661) (lf 882809987549134910) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13355835527) (lf 878300893584719896) (lf 13355835527) (lf 13355835527)) (node (lf 125905692565637) (lf 138550008840220) (lf 125905692565637) (lf 125905692565637)) (node (lf 130306155323595) (lf 1004417075240370184) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449927759) (lf 8781388847497343172622) (lf 7449927759) (lf 7449927759))) (node (node (lf 112709673787525) (lf 1144013269854748707) (lf 112709673787525) (lf 112709673787525)) (node (lf 12819161231) (lf 112160789856286) (lf 12819161231) (lf 12819161231)) (node (lf 123709085573265) (lf 950352990869733412) (lf 123709085573265) (lf 123709085573265)) (node (lf 2089087) (lf 130852622024752) (lf 2089087) (lf 2089087))) (node (node (lf 3422724115) (lf 918813493921284112) (lf 3422724115) (lf 3422724115)) (node (lf 11585104749883086422042) (lf 918836590108311610) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 2056415) (lf 116012436226128) (lf 2056415) (lf 2056415)) (node (lf 3473695) (lf 103366038798384) (lf 3473695) (lf 3473695))) (node (node (lf 2080595987) (lf 7600770210677578252312) (lf 2080595987) (lf 2080595987)) (node (lf 97926681115943859833552900) (lf 123159530176596) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925283) (lf 7674728314962298044424) (lf 1925283) (lf 1925283)) (lf 3457359)))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 1597573) (lf 1597573)) (node (lf 86441664369572064459407374) (lf 138548666662936) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 15503843527) (lf 7822320312737077985344) (lf 15503843527) (lf 15503843527)) (node (lf 7986815079) (lf 738678309214519308) (lf 7986815079) (lf 7986815079))) (node (node (lf 110511187370119) (lf 112155286593564) (lf 110511187370119) (lf 110511187370119)) (node (lf 57727112241161) (lf 1135009369000722460) (lf 57727112241161) (lf 57727112241161)) (node (lf 1695823) (lf 116011094360078) (lf 1695823) (lf 1695823)) (node (lf 1657385143260282928) (lf 936836693356052500) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 10671497359) (lf 15033720928) (lf 10671497359) (lf 10671497359)) (node (lf 11289920812058490978322) (lf 8265042151815214858270) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 102762974726246480931749908) (lf 1071972720931880998) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3187075) (lf 10738368616) (lf 3187075) (lf 3187075))) (node (node (lf 83418980840616371454885892) (lf 6862999522521609830416) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 139100905971885) (lf 9297996781644673400884) (lf 139100905971885) (lf 139100905971885)) (node (lf 15101305045) (lf 639585917098639368) (lf 15101305045) (lf 15101305045)) (node (lf 3211569) (lf 129750157590576) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1409392645) (lf 3277173) (lf 1409392645) (lf 1409392645)) (node (lf 123705863954577) (lf 9298086838244058185752) (lf 123705863954577) (lf 123705863954577)) (node (lf 114912455598217) (lf 9372081002112122585152) (lf 114912455598217) (lf 114912455598217)) (node (lf 16846266603) (lf 882782497342357516) (lf 16846266603) (lf 16846266603))) (node (node (lf 1006739467) (lf 13087522846) (lf 1006739467) (lf 1006739467)) (node (lf 11611234443) (lf 1008918473160097820) (lf 11611234443) (lf 11611234443)) (node (lf 8781650092566125297806) (lf 1004407180440879124) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2056315) (lf 103364026073108) (lf 2056315) (lf 2056315))) (node (node (lf 44531361898505) (lf 918839882200670272) (lf 44531361898505) (lf 44531361898505)) (node (lf 1387172460461703188) (lf 109962437656616) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 974871) (lf 14160822320) (lf 974871) (lf 974871)) (node (lf 3195149) (lf 7010564478907416199204) (lf 3195149) (lf 3195149))) (node (node (lf 2080579607) (lf 7379562399781945344016) (lf 2080579607) (lf 2080579607)) (node (lf 17114325179) (lf 112162668904506) (lf 17114325179) (lf 17114325179)) (node (lf 12986944728738600517712) (lf 738665108900970504) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3375425) (lf 1071964476071067716) (lf 3375425) (lf 3375425)))) (node (node (node (lf 7231862348606289805445) (lf 3473791) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1400995) (lf 11274616860) (lf 1400995) (lf 1400995)) (node (lf 1679437) (lf 950340894362599432) (lf 1679437) (lf 1679437)) (node (lf 139104127590573) (lf 1062926485658894348) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 15944059559941) (lf 112161730093132) (lf 15944059559941) (lf 15944059559941)) (node (lf 846771849111306380) (lf 8264898036627138740254) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6510223437) (lf 122608298491966) (lf 6510223437) (lf 6510223437)) (node (lf 2072701) (lf 91270202916902) (lf 2072701) (lf 2072701))) (node (node (lf 88520417976457) (lf 1144052856904466556) (lf 88520417976457) (lf 88520417976457)) (node (lf 1482905) (lf 837768498280611892) (lf 1482905) (lf 1482905)) (node (lf 761883) (lf 116012436914256) (lf 761883) (lf 761883)) (node (lf 3424537) (lf 91266444820518) (lf 3424537) (lf 3424537))) (node (node (lf 88520954929289) (lf 900803493189877784) (lf 88520954929289) (lf 88520954929289)) (node (lf 1581217) (lf 123158724870216) (lf 1581217) (lf 1581217)) (node (lf 106994141370981130044981282) (lf 1071931485487235080) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490121) (lf 936856482417868868) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1122313) (lf 837753098071392280) (lf 1122313) (lf 1122313)) (node (lf 8412526037914533249156) (lf 918833285130780700) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 130305886871693) (lf 1062972116733624328) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943823) (lf 855761998687109134) (lf 16040943823) (lf 16040943823))) (node (node (lf 918813498284261508) (lf 12482797626) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 104465014505614) (lf 138549069316126) (lf 104465014505614) (lf 104465014505614)) (node (lf 123709085524113) (lf 950363985986175012) (lf 123709085524113) (lf 123709085524113)) (node (lf 14093884494345342271550) (lf 97867273240626) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 12013723795) (lf 774706006990241808) (lf 12013723795) (lf 12013723795)) (node (lf 103916399648923) (lf 927853684967718988) (lf 103916399648923) (lf 103916399648923)) (node (lf 1728667) (lf 14160920680) (lf 1728667) (lf 1728667)) (node (lf 3195173) (lf 107764756545584) (lf 3195173) (lf 3195173))) (node (node (lf 10671579275) (lf 11543969816) (lf 10671579275) (lf 10671579275)) (node (lf 125908377215173) (lf 139653010145376) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315726437) (lf 936823497069035528) (lf 7315726437) (lf 7315726437)) (lf 3424597))))) (node (node (node (node (node (lf 155653) (lf 3424599) (lf 155653) (lf 155653)) (node (lf 1279038238836817932) (lf 7084360455804573614104) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 7822338331541218279556) (lf 9298023806540972556346) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693637) (lf 6051171644292049518604) (lf 7315693637) (lf 7315693637))) (node (node (lf 40133852274697) (lf 954870333587488792) (lf 40133852274697) (lf 40133852274697)) (node (lf 10847144904496058220550) (lf 13690830876) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 121510062301325) (lf 950352989259120652) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449976937) (lf 103363623419918) (lf 7449976937) (lf 7449976937))) (node (node (lf 17043571204103) (lf 13690830883) (lf 17043571204103) (lf 17043571204103)) (node (lf 1071961176328683662) (lf 7600896314765679738910) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1008921229187940496) (lf 1071972720797663268) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1148555359906676926) (lf 129754989854828) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 29139004465171) (lf 9371657637358869921808) (lf 29139004465171) (lf 29139004465171)) (node (lf 9224227824150619963546) (lf 1144030865128407124) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1810525) (lf 720652915320127496) (lf 1810525) (lf 1810525)) (node (lf 3162407) (lf 12617416752) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1204363) (lf 3309923) (lf 1204363) (lf 1204363)) (node (lf 105014166282391) (lf 7600896311467144855576) (lf 105014166282391) (lf 105014166282391)) (node (lf 57729796874309) (lf 8265060184905422045248) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911015) (lf 1062937482385784844) (lf 16040911015) (lf 16040911015))) (node (node (lf 110512261111941) (lf 123156241842204) (lf 110512261111941) (lf 110512261111941)) (node (lf 11342766245) (lf 954868679756480540) (lf 11342766245) (lf 11342766245)) (node (lf 100949364644900102929432590) (lf 1071972719321268238) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7986896947) (lf 846766899831537684) (lf 7986896947) (lf 7986896947))) (node (node (lf 13892706443) (lf 17046683683) (lf 13892706443) (lf 13892706443)) (node (lf 133603213598867) (lf 9298086841542593069086) (lf 133603213598867) (lf 133603213598867)) (node (lf 117112082825364) (lf 950367284923760682) (lf 117112082825364) (lf 117112082825364)) (node (lf 3285391) (lf 846768000416923684) (lf 3285391) (lf 3285391))) (node (node (lf 117108257235077) (lf 105562780467216) (lf 117108257235077) (lf 117108257235077)) (node (lf 1564735) (lf 7822284277342989189172) (lf 1564735) (lf 1564735)) (node (lf 16980353229) (lf 7674512142180183867400) (lf 16980353229) (lf 16980353229)) (node (lf 3309875) (lf 8707718984583891894322) (lf 3309875) (lf 3309875)))) (node (node (node (lf 4630814725) (lf 3219847) (lf 4630814725) (lf 4630814725)) (node (lf 1008894837821472912) (lf 756691601501437980) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 114362699776136) (lf 9372081006510169096264) (lf 114362699776136) (lf 114362699776136)) (node (lf 16040943787) (lf 8707664920497642422284) (lf 16040943787) (lf 16040943787))) (node (node (lf 10403029131) (lf 918841536971112478) (lf 10403029131) (lf 10403029131)) (node (lf 8633913990596238000266) (lf 1135020364117164060) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 53331750412365) (lf 116009483894820) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523833403) (lf 936830094138802196) (lf 8523833403) (lf 8523833403))) (node (node (lf 44533509398537) (lf 1135014321366990912) (lf 44533509398537) (lf 44533509398537)) (node (lf 103915996995733) (lf 139649252048936) (lf 103915996995733) (lf 103915996995733)) (node (lf 1826967) (lf 1004407182454145074) (lf 1826967) (lf 1826967)) (node (lf 3244303) (lf 103365099716644) (lf 3244303) (lf 3244303))) (node (node (lf 10671546515) (lf 9371810759746200797200) (lf 10671546515) (lf 10671546515)) (node (lf 175926223028272) (lf 139650460008506) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101305041) (lf 738665112659066888) (lf 15101305041) (lf 15101305041)) (node (lf 3522881) (lf 114361826705488) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2617368583) (lf 79169333723152) (lf 2617368583) (lf 2617368583)) (node (lf 10773348921001831055364) (lf 954855485616750620) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 59928551661581) (lf 122604673695752) (lf 59928551661581) (lf 59928551661581)) (node (lf 1067481769849749676) (lf 882793497424855054) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 9887797112474236461066) (lf 139649520484419) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 1062952877763625100) (lf 98966650126366) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5436416017) (lf 14966587496) (lf 5436416017) (lf 5436416017)) (node (lf 1711436585663037532) (lf 103365502828586) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 7674566190327676371080) (lf 756683904920027152) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1531963) (lf 13691617356) (lf 1531963) (lf 1531963)) (node (lf 104576584825608356753915930) (lf 950373883335802942) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3440925) (lf 936839989743452198) (lf 3440925) (lf 3440925))) (node (node (lf 10805780617) (lf 1134990677302804504) (lf 10805780617) (lf 10805780617)) (node (lf 1630403) (lf 123158993305676) (lf 1630403) (lf 1630403)) (node (lf 1876131) (lf 103363220668424) (lf 1876131) (lf 1876131)) (node (lf 3391821) (lf 8781713142954398154832) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 155659) (lf 3539291) (lf 155659) (lf 155659)) (node (lf 10478164980977407000588) (lf 102264782405656) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1630279) (lf 9371846811632964010042) (lf 1630279) (lf 1630279)) (node (lf 6778560549) (lf 7010402336126691033100) (lf 6778560549) (lf 6778560549))) (node (node (lf 79791760605864921497911300) (lf 13087637532) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1035920284480454790) (lf 16912449564) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 130306960629901) (lf 116007872823308) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449944113) (lf 936826795603918862) (lf 7449944113) (lf 7449944113))) (node (node (lf 9961376916589078724614) (lf 13825761358) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 4362477585) (lf 7600923336363444011038) (lf 4362477585) (lf 4362477585)) (node (lf 1990867) (lf 950357389050527782) (lf 1990867) (lf 1990867)) (node (lf 2089153) (lf 1062957274937262148) (lf 2089153) (lf 2089153))) (node (node (lf 46731190542357) (lf 9297915697060171284496) (lf 46731190542357) (lf 46731190542357)) (node (lf 106115557187757) (lf 112162266251316) (lf 106115557187757) (lf 106115557187757)) (node (lf 6510321693) (lf 7010393326728413020168) (lf 6510321693) (lf 6510321693)) (node (lf 3326247) (lf 114356189265968) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597587) (lf 3375473) (lf 1597587) (lf 1597587)) (node (lf 8191210140627843104910) (lf 7600923333064909127704) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 99135754527527676485877828) (lf 8265069192104676802624) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047028777) (lf 7674584201973245181964) (lf 7047028777) (lf 7047028777))) (node (node (lf 110512261243017) (lf 138551552344092) (lf 110512261243017) (lf 110512261243017)) (node (lf 92919873962120) (lf 918844280247222300) (lf 92919873962120) (lf 92919873962120)) (node (lf 131405666967695) (lf 950349691261059092) (lf 131405666967695) (lf 131405666967695)) (node (lf 68727329415221) (lf 103364025516052) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 13892837519) (lf 918841538850160698) (lf 13892837519) (lf 13892837519)) (node (lf 8929061900174174208146) (lf 9372080983420424912926) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 729111) (lf 1062972119015325738) (lf 729111) (lf 729111)) (node (lf 3514795) (lf 7674611236765148987428) (lf 3514795) (lf 3514795))) (node (node (lf 954846693886673028) (lf 116557896908816) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 69823216705567) (lf 7822338320538517733428) (lf 69823216705567) (lf 69823216705567)) (node (lf 1040479) (lf 87970057420808) (lf 1040479) (lf 1040479)) (node (lf 3359035) (lf 936853188714823742) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221568645) (lf 3441021) (lf 13221568645) (lf 13221568645)) (node (lf 1008911880453030032) (lf 900806791724777500) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 5302214667) (lf 8265096221399022469198) (lf 5302214667) (lf 5302214667)) (node (lf 68726792478797) (lf 1062952875548573708) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 11476787339) (lf 1134996726899245086) (lf 11476787339) (lf 11476787339)) (node (lf 103915460059277) (lf 1144030862041055260) (lf 103915460059277) (lf 103915460059277)) (node (lf 5436465225) (lf 14966587440) (lf 5436465225) (lf 5436465225)) (node (lf 16980598971) (lf 103365100175396) (lf 16980598971) (lf 16980598971))) (node (node (lf 10035389090457605734408) (lf 1135019269370642508) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 12148056213) (lf 7822284270745919422504) (lf 12148056213) (lf 12148056213)) (node (lf 5973385289) (lf 1062965522482430002) (lf 5973385289) (lf 5973385289)) (node (lf 3440913) (lf 882795693897973796) (lf 3440913) (lf 3440913))) (node (node (lf 1261021641035644936) (lf 8265060158517142978576) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 175926223028272) (lf 116561118134336) (lf 175926223028272) (lf 175926223028272)) (node (lf 843877) (lf 747672311913824264) (lf 843877) (lf 843877)) (node (lf 3227973) (lf 1071986466303623276) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13355786375) (lf 734173610880778264) (lf 13355786375) (lf 13355786375)) (node (lf 125905692598437) (lf 1409052) (lf 125905692598437) (lf 125905692598437)) (node (lf 100344827939109294114947084) (lf 1004407179635572744) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1957999) (lf 6125057700878335901710) (lf 1957999) (lf 1957999))) (node (node (lf 112709673787531) (lf 918841538447507508) (lf 112709673787531) (lf 112709673787531)) (node (lf 12819193999) (lf 102265185058846) (lf 12819193999) (lf 12819193999)) (node (lf 114912858316945) (lf 14966587508) (lf 114912858316945) (lf 114912858316945)) (node (lf 16980484285) (lf 114359947362352) (lf 16980484285) (lf 16980484285))) (node (node (lf 936836693155217544) (lf 837748699420655632) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 11585104751532957909034) (lf 16912842876) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 2056413) (lf 116011228364862) (lf 2056413) (lf 2056413)) (node (lf 3359007) (lf 8707800044979138199594) (lf 3359007) (lf 3359007))) (node (node (lf 1946378259) (lf 7084261376612771282968) (lf 1946378259) (lf 1946378259)) (node (lf 55530505183301) (lf 123159127523406) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892515) (lf 7231979435594699227144) (lf 1892515) (lf 1892515)) (lf 3359055)))) (node (node (node (node (lf 1138821) (lf 3440993) (lf 1138821) (lf 1138821)) (node (lf 10551960982613777399830) (lf 113259898847256) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 13893181639) (lf 9372080998813587701818) (lf 13893181639) (lf 13893181639)) (node (lf 129757741613220) (lf 6051198665889813790732) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 84122371432583) (lf 548892) (lf 84122371432583) (lf 84122371432583)) (node (lf 57727112241189) (lf 918836583665713180) (lf 57727112241189) (lf 57727112241189)) (node (lf 8707854109071898132620) (lf 950350790370050062) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315529777) (lf 87970862727188) (lf 7315529777) (lf 7315529777))) (node (node (lf 87420906365063) (lf 14227767363) (lf 87420906365063) (lf 87420906365063)) (node (lf 63225878454323) (lf 9371810767442782191646) (lf 63225878454323) (lf 63225878454323)) (node (lf 102762974726248130400632900) (lf 116009617653798) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1843393) (lf 114359947657296) (lf 1843393) (lf 1843393))) (node (node (lf 46732801187861) (lf 1135001673762045968) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115557138605) (lf 138550545711156) (lf 106115557138605) (lf 106115557138605)) (node (lf 8389369933) (lf 720654014831771656) (lf 8389369933) (lf 8389369933)) (node (lf 3260715) (lf 129749620686896) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1409359877) (lf 3482023) (lf 1409359877) (lf 1409359877)) (node (lf 106113677910169) (lf 9371846792941266337816) (lf 106113677910169) (lf 106113677910169)) (node (lf 114912455614661) (lf 9298113881832055013440) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449960491) (lf 8707610877302113878028) (lf 7449960491) (lf 7449960491))) (node (node (lf 7379454317793297612932) (lf 10603487262) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1342130965958639626) (lf 1144024264971190300) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 131405532684431) (lf 950357387842568212) (lf 131405532684431) (lf 131405532684431)) (node (lf 13724904574675183108148) (lf 7674647256766074994708) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 26939175854093) (lf 900827140743299136) (lf 26939175854093) (lf 26939175854093)) (node (lf 64324987412517) (lf 9371756729744811786280) (lf 64324987412517) (lf 64324987412517)) (node (lf 778263) (lf 116011227922480) (lf 778263) (lf 778263)) (node (lf 3227913) (lf 1062939679261065252) (lf 3227913) (lf 3227913))) (node (node (lf 954862087250813060) (lf 7084387473004291375120) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 106115691405471) (lf 9372080995515052818484) (lf 106115691405471) (lf 106115691405471)) (node (lf 2089183) (lf 1062937482117349384) (lf 2089183) (lf 2089183)) (node (lf 3244351) (lf 936856487249707076) (lf 3244351) (lf 3244351)))) (node (node (node (lf 11074183301) (lf 3359103) (lf 11074183301) (lf 11074183301)) (node (lf 417827) (lf 1008893184392282140) (lf 417827) (lf 417827)) (node (lf 13758980235) (lf 9371954912317672259668) (lf 13758980235) (lf 13758980235)) (node (lf 139104127639725) (lf 8781587004781436207116) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7453250302387237781643) (lf 107214464712756) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304812884133) (lf 92369580261406) (lf 130304812884133) (lf 130304812884133)) (node (lf 5436465169) (lf 14161510560) (lf 5436465169) (lf 5436465169)) (node (lf 16846315707) (lf 1062939682751217700) (lf 16846315707) (lf 16846315707))) (node (node (lf 88520417992841) (lf 1135030264486920288) (lf 88520417992841) (lf 88520417992841)) (node (lf 1581237) (lf 9371900844932887904296) (lf 1581237) (lf 1581237)) (node (lf 5973286937) (lf 122608298721342) (lf 5973286937) (lf 5973286937)) (node (lf 3293461) (lf 936838890231824420) (lf 3293461) (lf 3293461))) (node (node (lf 1261056275853246472) (lf 756688302966538264) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 12953559201) (lf 112163608428616) (lf 12953559201) (lf 12953559201)) (node (lf 876647) (lf 855758700152225800) (lf 876647) (lf 876647)) (node (lf 3375433) (lf 936853183077679166) (lf 3375433) (lf 3375433)))) (node (node (node (lf 11208417415) (lf 10939990040) (lf 11208417415) (lf 11208417415)) (node (lf 6641602578041397330052) (lf 139649520484380) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 114912724082829) (lf 116007604387848) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735119) (lf 846767998940528654) (lf 8523735119) (lf 8523735119))) (node (node (lf 112711552868493) (lf 1144013269854871604) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040583335) (lf 113260301500446) (lf 16040583335) (lf 16040583335)) (node (lf 123709085556937) (lf 122606552743972) (lf 123709085556937) (lf 123709085556937)) (node (lf 14093884496544902529118) (lf 10738368560) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10134659219) (lf 927820693310242832) (lf 10134659219) (lf 10134659219)) (node (lf 94905178124557991190806554) (lf 954865387127341114) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1826971) (lf 1062965524495695952) (lf 1826971) (lf 1826971)) (node (lf 3490079) (lf 855781789896425520) (lf 3490079) (lf 3490079))) (node (node (lf 2080595979) (lf 9297870665461944008728) (lf 2080595979) (lf 2080595979)) (node (lf 117111747322053) (lf 138552693194836) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990851) (lf 936823496263729160) (lf 1990851) (lf 1990851)) (lf 3490127)))) (node (node (node (node (lf 1138823) (lf 3539297) (lf 1138823) (lf 1138823)) (node (lf 88521357615255) (lf 139648178307096) (lf 88521357615255) (lf 88521357615255)) (node (lf 13893165191) (lf 8265042170506912530496) (lf 13893165191) (lf 13893165191)) (node (lf 7047274567) (lf 87970325856268) (lf 7047274567) (lf 7047274567))) (node (node (lf 84122371432581) (lf 112161125400604) (lf 84122371432581) (lf 84122371432581)) (node (lf 26940786647049) (lf 1144016568389681180) (lf 26940786647049) (lf 26940786647049)) (node (lf 61028197556239) (lf 950363984509779982) (lf 61028197556239) (lf 61028197556239)) (node (lf 1657385142991847472) (lf 87970863185940) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 113810124972175) (lf 15033172035) (lf 113810124972175) (lf 113810124972175)) (node (lf 92487031319405306755432466) (lf 9371846796239801221150) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 121510330671253) (lf 116009617752102) (lf 121510330671253) (lf 121510330671253)) (node (lf 3195139) (lf 1071986464424575084) (lf 3195139) (lf 3195139))) (node (node (lf 83418980840616371656237060) (lf 7084360451406527102992) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 864795044787683500) (lf 9371783757939645825076) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 15101305037) (lf 846754804398145544) (lf 15101305037) (lf 15101305037)) (node (lf 3162419) (lf 936852088532107314) (lf 3162419) (lf 3162419)))) (node (node (node (lf 2483134469) (lf 3342709) (lf 2483134469) (lf 2483134469)) (node (lf 123708011454623) (lf 8265096191712208519192) (lf 123708011454623) (lf 123708011454623)) (node (lf 114362699792580) (lf 7600977402648716738632) (lf 114362699792580) (lf 114362699792580)) (node (lf 15906726091) (lf 936825693676109836) (lf 15906726091) (lf 15906726091))) (node (node (lf 2885787659) (lf 878304192522305566) (lf 2885787659) (lf 2885787659)) (node (lf 15772000427) (lf 1135019264605519900) (lf 15772000427) (lf 15772000427)) (node (lf 8781650092566125265038) (lf 116008409694228) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8523849851) (lf 855765300040679444) (lf 8523849851) (lf 8523849851))) (node (node (lf 44533509398543) (lf 918841539252813888) (lf 44533509398543) (lf 44533509398543)) (node (lf 1387172460461588500) (lf 112161460944936) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 103367511432038938879508502) (lf 14966128688) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 3244301) (lf 7231925407792333471780) (lf 3244301) (lf 3244301))) (node (node (lf 1677910023) (lf 7527136352371890192400) (lf 1677910023) (lf 1677910023)) (node (lf 140200551866527) (lf 113262180548666) (lf 140200551866527) (lf 140200551866527)) (node (lf 12986944728738600517712) (lf 6567779555349635563528) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3408193) (lf 107764756938820) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1105927) (lf 3506559) (lf 1105927) (lf 1105927)) (node (lf 1466531) (lf 837761893560287260) (lf 1466531) (lf 1466531)) (node (lf 42336231399437) (lf 950349690455752712) (lf 42336231399437) (lf 42336231399437)) (node (lf 130307497500845) (lf 720657313769357326) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 42333143965709) (lf 112163273670732) (lf 42333143965709) (lf 42333143965709)) (node (lf 1062952877763674276) (lf 11544018974) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 53331750395921) (lf 116011631378500) (lf 53331750395921) (lf 53331750395921)) (node (lf 1711436586065756268) (lf 103365234393126) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 114908697043081) (lf 684626310076760080) (lf 114908697043081) (lf 114908697043081)) (node (lf 1581225) (lf 864790096044884020) (lf 1581225) (lf 1581225)) (node (lf 680011) (lf 14161510504) (lf 680011) (lf 680011)) (node (lf 3490073) (lf 1062940778772693030) (lf 3490073) (lf 3490073))) (node (node (lf 10805780631) (lf 918817891967795224) (lf 10805780631) (lf 10805780631)) (node (lf 1597507) (lf 138551887888456) (lf 1597507) (lf 1597507)) (node (lf 1892581) (lf 7674647250169005228040) (lf 1892581) (lf 1892581)) (node (lf 3539273) (lf 1062957271984472132) (lf 3539273) (lf 3539273)))) (node (node (node (lf 13745036271623) (lf 864774695634100248) (lf 13745036271623) (lf 13745036271623)) (node (lf 8412526040113556504708) (lf 1144013269854748700) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 121510062301381) (lf 1071972718918615048) (lf 121510062301381) (lf 121510062301381)) (node (lf 17114718439) (lf 936826793187737614) (lf 17114718439) (lf 17114718439))) (node (node (lf 918828891648401546) (lf 13087752250) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 130854635782310) (lf 139648580960286) (lf 130854635782310) (lf 130854635782310)) (node (lf 1008921229322191048) (lf 1004407181514620964) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 115457101795695841518534718) (lf 104466222415934) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12013756563) (lf 86871082516496) (lf 12013756563) (lf 12013756563)) (node (lf 138001394393267) (lf 954875282731991116) (lf 138001394393267) (lf 138001394393267)) (node (lf 2056395) (lf 1071986467847127148) (lf 2056395) (lf 2056395)) (node (lf 3227941) (lf 114361826410544) (lf 3227941) (lf 3227941))) (node (node (lf 12550660251) (lf 918828892184739864) (lf 12550660251) (lf 12550660251)) (node (lf 117111478853765) (lf 139654889193596) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852597349) (lf 1062924286098735112) (lf 7852597349) (lf 7852597349)) (lf 3473749))))) (node (node (node (node (node (lf 90119) (lf 3359067) (lf 90119) (lf 90119)) (node (lf 10478164980977407000588) (lf 7600869289869380583448) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8412634141899923931268) (lf 9371810782835944980538) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693605) (lf 6124958620587021942796) (lf 7315693605) (lf 7315693605))) (node (node (lf 40134926016521) (lf 1135014318682636312) (lf 40134926016521) (lf 40134926016521)) (node (lf 11342766215) (lf 13825064988) (lf 11342766215) (lf 11342766215)) (node (lf 130306155323533) (lf 116011094343692) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449976913) (lf 8781532962685419290638) (lf 7449976913) (lf 7449976913))) (node (node (lf 43432789811215) (lf 13691543628) (lf 43432789811215) (lf 43432789811215)) (node (lf 35737416572945) (lf 9297996769550045495326) (lf 35737416572945) (lf 35737416572945)) (node (lf 696403) (lf 116009483534372) (lf 696403) (lf 696403)) (node (lf 2089213) (lf 130854501482606) (lf 2089213) (lf 2089213))) (node (node (lf 46731190509587) (lf 6641584550441164013584) (lf 46731190509587) (lf 46731190509587)) (node (lf 9224218816401005428890) (lf 102266661453876) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510321749) (lf 6051162634893771505672) (lf 6510321749) (lf 6510321749)) (node (lf 3211559) (lf 104461389774896) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335435) (lf 3211625) (lf 1335435) (lf 1335435)) (node (lf 105014166282383) (lf 9297996766251510611992) (lf 105014166282383) (lf 105014166282383)) (node (lf 44535120437257) (lf 9298077853035035983936) (lf 44535120437257) (lf 44535120437257)) (node (lf 15503777959) (lf 6125057699778824273932) (lf 15503777959) (lf 15503777959))) (node (node (lf 92919001391241) (lf 123158389325852) (lf 92919001391241) (lf 92919001391241)) (node (lf 92919941079177) (lf 1008911876090232860) (lf 92919941079177) (lf 92919941079177)) (node (lf 100949364644899552838074382) (lf 116008007139342) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16846315699) (lf 7231862348601457147924) (lf 16846315699) (lf 16846315699))) (node (node (lf 10671480967) (lf 17046986878) (lf 10671480967) (lf 10671480967)) (node (lf 837768498751226002) (lf 9371873817837565493278) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 729171) (lf 950373881993625642) (lf 729171) (lf 729171)) (node (lf 3293443) (lf 7231871364596804927524) (lf 3293443) (lf 3293443))) (node (node (lf 117110136316053) (lf 109960827043856) (lf 117110136316053) (lf 117110136316053)) (node (lf 35738356244511) (lf 8265006135112823734324) (lf 35738356244511) (lf 35738356244511)) (node (lf 1135030266232471756) (lf 8707529810309797806088) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3326259) (lf 855781793520402482) (lf 3326259) (lf 3326259)))) (node (node (node (lf 9463472261) (lf 3375485) (lf 9463472261) (lf 9463472261)) (node (lf 1008911880453079192) (lf 10603446300) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1663051) (lf 8265069198701746569292) (lf 1663051) (lf 1663051)) (node (lf 15772246187) (lf 882808890453426188) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476770955) (lf 927831144039825438) (lf 11476770955) (lf 11476770955)) (node (lf 103915460059301) (lf 1144027563506122780) (lf 103915460059301) (lf 103915460059301)) (node (lf 5436465229) (lf 122606553661476) (lf 5436465229) (lf 5436465229)) (node (lf 17114833147) (lf 747687708834709540) (lf 17114833147) (lf 17114833147))) (node (node (lf 10035389073414974177288) (lf 1144019869408149568) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 99517816152213) (lf 9371783751342576058408) (lf 99517816152213) (lf 99517816152213)) (node (lf 1630359) (lf 950367285460631602) (lf 1630359) (lf 1630359)) (node (lf 3293455) (lf 103365099814948) (lf 3293455) (lf 3293455))) (node (node (lf 10671546503) (lf 7527172381168909221904) (lf 10671546503) (lf 10671546503)) (node (lf 175926223028272) (lf 109964048269376) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101304993) (lf 8781388844198808289288) (lf 15101304993) (lf 15101304993)) (node (lf 3547567) (lf 129754989428840) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9597689991) (lf 10939924496) (lf 9597689991) (lf 9597689991)) (node (lf 10773348927598900822020) (lf 1008898681950502940) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 100344827939109294114947140) (lf 950357387037261832) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1135037413930401964) (lf 936836692953399310) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 9887797112474035109892) (lf 12080930868) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 12819194023) (lf 6862999530218191224862) (lf 12819194023) (lf 12819194023)) (node (lf 6510223377) (lf 129756533358700) (lf 6510223377) (lf 6510223377)) (node (lf 16980599021) (lf 93469226631210) (lf 16980599021) (lf 16980599021))) (node (node (lf 936828446616682632) (lf 94567663894544) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 34638576115755) (lf 13825835086) (lf 34638576115755) (lf 34638576115755)) (node (lf 1827037) (lf 116011228266558) (lf 1827037) (lf 1827037)) (node (lf 3473693) (lf 103365501911082) (lf 3473693) (lf 3473693))) (node (node (lf 720660063086346376) (lf 1143997876691763224) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1663171) (lf 138552156323916) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 1062952875280138248) (lf 1925351) (lf 1925351)) (node (lf 3457357) (lf 1071986461069115496) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 548875) (lf 3318163) (lf 548875) (lf 548875)) (node (lf 1279072873654419468) (lf 105563317338136) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 5302198343) (lf 9371864826031473524794) (lf 5302198343) (lf 5302198343)) (node (lf 15906676933) (lf 7674485122781442850828) (lf 15906676933) (lf 15906676933))) (node (node (lf 79791760605869319544422404) (lf 107214463729692) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1384489) (lf 17046683676) (lf 1384489) (lf 1384489)) (node (lf 8707854109071898132676) (lf 950340894765252622) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449747505) (lf 1071934784022577166) (lf 7449747505) (lf 7449747505))) (node (node (lf 9961593089371192508422) (lf 13826023502) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1369129474381381648) (lf 7822284265248361283614) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 1728659) (lf 116011094556710) (lf 1728659) (lf 1728659)) (node (lf 17114603713) (lf 114359947558992) (lf 17114603713) (lf 17114603713))) (node (node (lf 46732801155093) (lf 11543904272) (lf 46732801155093) (lf 46732801155093)) (node (lf 103916399665325) (lf 113261777895476) (lf 103916399665325) (lf 103916399665325)) (node (lf 6241820749) (lf 7231754255613330292744) (lf 6241820749) (lf 6241820749)) (node (lf 3162411) (lf 1062963868517138480) (lf 3162411) (lf 3162411)))) (node (node (node (lf 7158066364012550996100) (lf 3408241) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8191210140627843072142) (lf 7822284261949826400280) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 99135164195684672269221896) (lf 9298086860234290741312) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 13282128667113555558440) (lf 738667311682322444) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 6198790635083801870468) (lf 139648916504604) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1400875) (lf 927851479636181020) (lf 1400875) (lf 1400875)) (node (lf 131405532717255) (lf 950350790772703252) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727329300565) (lf 936830091722620948) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 7600770206283894702214) (lf 1008913531397734458) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1089973376418857106) (lf 11544100904) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 680007) (lf 1071972721200316458) (lf 680007) (lf 680007)) (node (lf 3547567) (lf 103365099257892) (lf 3547567) (lf 3547567))) (node (node (lf 954862087250813074) (lf 123154966773776) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1432179870104240158) (lf 9371864822732938641460) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 778271) (lf 801728703729385480) (lf 778271) (lf 778271)) (node (lf 3391803) (lf 104466221957182) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10000375941) (lf 3473789) (lf 10000375941) (lf 10000375941)) (node (lf 303139) (lf 918821190502694940) (lf 303139) (lf 303139)) (node (lf 99740291179273090748661770) (lf 9298167932724164952142) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315693645) (lf 1071960074803331084) (lf 7315693645) (lf 7315693645))) (node (node (lf 13624270987) (lf 1135014319085289502) (lf 13624270987) (lf 13624270987)) (node (lf 130304812884139) (lf 1135030259721961500) (lf 130304812884139) (lf 130304812884139)) (node (lf 44535523123217) (lf 116010423418930) (lf 44535523123217) (lf 44535523123217)) (node (lf 17114816755) (lf 882795697656070180) (lf 17114816755) (lf 17114816755))) (node (node (lf 79724190736521) (lf 1144026468625399884) (lf 79724190736521) (lf 79724190736521)) (node (lf 103915996881045) (lf 8265006128515753967656) (lf 103915996881045) (lf 103915996881045)) (node (lf 5973385241) (lf 1071972721737187378) (lf 5973385241) (lf 5973385241)) (node (lf 3457297) (lf 8781532974780047196196) (lf 3457297) (lf 3457297))) (node (node (lf 10330573011789929414664) (lf 8265069165716397735952) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 21475369008) (lf 123158187999296) (lf 21475369008) (lf 21475369008)) (node (lf 876645) (lf 747672312719130632) (lf 876645) (lf 876645)) (node (lf 3260741) (lf 130854501122158) (lf 3260741) (lf 3260741)))) (node (node (node (lf 10134610055) (lf 94568939978776) (lf 10134610055) (lf 10134610055)) (node (lf 99517413499013) (lf 112161729380380) (lf 99517413499013) (lf 99517413499013)) (node (lf 100344827939109294114897932) (lf 950367282642059272) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8523735147) (lf 7231862345302922264590) (lf 8523735147) (lf 8523735147))) (node (node (lf 112711552835723) (lf 954870335466537012) (lf 112711552835723) (lf 112711552835723)) (node (lf 16040583339) (lf 105563719991326) (lf 16040583339) (lf 16040583339)) (node (lf 123709085573321) (lf 950350791846445092) (lf 123709085573321) (lf 123709085573321)) (node (lf 16980353213) (lf 10738270256) (lf 16980353213) (lf 16980353213))) (node (node (lf 1204243) (lf 864770297587531792) (lf 1204243) (lf 1204243)) (node (lf 11585104751532957909018) (lf 17047060606) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1810587) (lf 122608298131518) (lf 1810587) (lf 1810587)) (node (lf 3408159) (lf 936842188766707754) (lf 3408159) (lf 3408159))) (node (node (lf 1946378251) (lf 7379409281792660979736) (lf 1946378251) (lf 1946378251)) (node (lf 97926681079912863791333380) (lf 138552290541646) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990891) (lf 7674701293364533772296) (lf 1990891) (lf 1990891)) (lf 3408207)))) (node (node (node (node (lf 1204357) (lf 3473761) (lf 1204357) (lf 1204357)) (node (lf 10551960982613777399822) (lf 116558433779736) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 15503794375) (lf 7527172407557188288576) (lf 15503794375) (lf 15503794375)) (node (lf 1892455) (lf 7231790286609372577804) (lf 1892455) (lf 1892455))) (node (node (lf 92918464454791) (lf 1597468) (lf 92918464454791) (lf 92918464454791)) (node (lf 26940786663433) (lf 927843783054671900) (lf 26940786663433) (lf 26940786663433)) (node (lf 8707854107422429315212) (lf 950352989393338382) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7047094321) (lf 801728704534691860) (lf 7047094321) (lf 7047094321))) (node (node (lf 9731956871) (lf 14228676692) (lf 9731956871) (lf 9731956871)) (node (lf 11289668610479358230546) (lf 7527172388865490616350) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 102762089264516544363790356) (lf 122606687420454) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139654889996480) (lf 129753110380648) (lf 139654889996480) (lf 139654889996480))) (node (node (lf 83417800140907063963435012) (lf 1144008873016803344) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 139101174472885) (lf 139650057355316) (lf 139101174472885) (lf 139101174472885)) (node (lf 6241755165) (lf 6051171642093026263048) (lf 6241755165) (lf 6241755165)) (node (lf 3309867) (lf 130849266532400) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483101701) (lf 3506545) (lf 2483101701) (lf 2483101701)) (node (lf 123705863954585) (lf 9298077831044803428376) (lf 123705863954585) (lf 123705863954585)) (node (lf 110514274869385) (lf 9371900858127027437632) (lf 110514274869385) (lf 110514274869385)) (node (lf 7181262891) (lf 103363488645132) (lf 7181262891) (lf 7181262891))) (node (node (lf 7379454317793767399558) (lf 10940039198) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 10994736881380117200906) (lf 927853678659469340) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8781650092566125297862) (lf 116011094409236) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8523800691) (lf 936852086518841364) (lf 8523800691) (lf 8523800691))) (node (node (lf 44531361898509) (lf 918839882200645667) (lf 44531361898509) (lf 44531361898509)) (node (lf 64324987412501) (lf 102265856147496) (lf 64324987412501) (lf 64324987412501)) (node (lf 974919) (lf 116011630624816) (lf 974919) (lf 974919)) (node (lf 3293449) (lf 1071946878650023972) (lf 3293449) (lf 3293449))) (node (node (lf 1237015) (lf 7600896307069098344464) (lf 1237015) (lf 1237015)) (node (lf 12953575583) (lf 105565599039546) (lf 12953575583) (lf 12953575583)) (node (lf 1826975) (lf 1071944681372106760) (lf 1826975) (lf 1826975)) (node (lf 3309887) (lf 107764756840516) (lf 3309887) (lf 3309887)))) (node (node (node (lf 13221666949) (lf 3383707) (lf 13221666949) (lf 13221666949)) (node (lf 1351843) (lf 1134993975837704220) (lf 1351843) (lf 1351843)) (node (lf 13893197963) (lf 9372081013107238862932) (lf 13893197963) (lf 13893197963)) (node (lf 130307900154029) (lf 936825696092291084) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1155085) (lf 1409187) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 7084306415907579953182) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750395977) (lf 14966816928) (lf 53331750395977) (lf 53331750395977)) (node (lf 16846250171) (lf 1071946882005975076) (lf 16846250171) (lf 16846250171))) (node (node (lf 114908697059465) (lf 1144037461594194016) (lf 114908697059465) (lf 114908697059465)) (node (lf 12148088985) (lf 9372080988917983051816) (lf 12148088985) (lf 12148088985)) (node (lf 761931) (lf 116011631607876) (lf 761931) (lf 761931)) (node (lf 3375385) (lf 103365233475622) (lf 3375385) (lf 3375385))) (node (node (lf 88520954929301) (lf 10200776728) (lf 88520954929301) (lf 88520954929301)) (node (lf 1581245) (lf 113263120072776) (lf 1581245) (lf 1581245)) (node (lf 942187) (lf 936823494652854280) (lf 942187) (lf 942187)) (node (lf 3408201) (lf 104461390118974) (lf 3408201) (lf 3408201)))) (node (node (node (lf 13356032135) (lf 13087473688) (lf 13356032135) (lf 13356032135)) (node (lf 8412526040113757855906) (lf 12080021532) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 130305886871749) (lf 122604674154504) (lf 130305886871749) (lf 130305886871749)) (node (lf 69826438291535) (lf 7231871352502177021966) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 112711552835717) (lf 12482723875) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040386703) (lf 116558836432926) (lf 16040386703) (lf 16040386703)) (node (lf 114912724066449) (lf 950357388916310052) (lf 114912724066449) (lf 114912724066449)) (node (lf 14093884496544902398014) (lf 103366039699506) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10403094675) (lf 1134986279256293392) (lf 10403094675) (lf 10403094675)) (node (lf 105016045559987) (lf 918844286689706056) (lf 105016045559987) (lf 105016045559987)) (node (lf 1728715) (lf 129756532932712) (lf 1728715) (lf 1728715)) (node (lf 3522847) (lf 1062947375842476080) (lf 3522847) (lf 3522847))) (node (node (lf 3959676955) (lf 9371657641756916432920) (lf 3959676955) (lf 3959676955)) (node (lf 125907840344261) (lf 139652204838996) (lf 125907840344261) (lf 125907840344261)) (node (lf 8929278100447367282850) (lf 8707800026287440527368) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3539279)))) (node (node (node (node (lf 1204359) (lf 3162467) (lf 1204359) (lf 1204359)) (node (lf 88521357615247) (lf 7084387477402337886232) (lf 88521357615247) (lf 88521357615247)) (node (lf 8486430125394151096454) (lf 9298059838636526469184) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047274535) (lf 103364831576076) (lf 7047274535) (lf 7047274535))) (node (node (lf 92918464454789) (lf 112155286855708) (lf 92918464454789) (lf 92918464454789)) (node (lf 57727649128485) (lf 900825483422728220) (lf 57727649128485) (lf 57727649128485)) (node (lf 100949364644900102929465414) (lf 950373880114577422) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1657384043480219696) (lf 1062937482922655764) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 13892722831) (lf 15033983072) (lf 13892722831) (lf 13892722831)) (node (lf 102816485367955) (lf 7600977379558972555294) (lf 102816485367955) (lf 102816485367955)) (node (lf 120960574963908) (lf 116009885630506) (lf 120960574963908) (lf 120960574963908)) (node (lf 3219847) (lf 129753110446188) (lf 3219847) (lf 3219847))) (node (node (lf 99516071190675) (lf 7527082309176361648144) (lf 99516071190675) (lf 99516071190675)) (node (lf 1135012671898730676) (lf 7379562419573154644020) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 16980386013) (lf 7010402333927667777544) (lf 16980386013) (lf 16980386013)) (node (lf 3195187) (lf 103366039240754) (lf 3195187) (lf 3195187)))) (node (node (node (lf 4630618117) (lf 3252619) (lf 4630618117) (lf 4630618117)) (node (lf 106113677861009) (lf 9371900836136794882072) (lf 106113677861009) (lf 106113677861009)) (node (lf 936859236700815496) (lf 8265060189303468556360) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15906726059) (lf 76972793659404) (lf 15906726059) (lf 15906726059))) (node (node (lf 2885804043) (lf 864780749256523806) (lf 2885804043) (lf 2885804043)) (node (lf 102815948431499) (lf 1144026463994478620) (lf 102815948431499) (lf 102815948431499)) (node (lf 8781650092016033906830) (lf 1062965520469164052) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389615731) (lf 8707745989688981749780) (lf 8389615731) (lf 8389615731))) (node (node (lf 26939175837705) (lf 954870336271843392) (lf 26939175837705) (lf 26939175837705)) (node (lf 12685058227) (lf 116559507521576) (lf 12685058227) (lf 12685058227)) (node (lf 1728711) (lf 129756532932656) (lf 1728711) (lf 1728711)) (node (lf 3293453) (lf 7674647265562168016932) (lf 3293453) (lf 3293453))) (node (node (lf 10268893331) (lf 7600923328666862616592) (lf 10268893331) (lf 10268893331)) (node (lf 17114325151) (lf 116560715481146) (lf 17114325151) (lf 17114325151)) (node (lf 1585320401457348696) (lf 846766899026231304) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3440961) (lf 114361826607184) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1006706695) (lf 3539327) (lf 1006706695) (lf 1006706695)) (node (lf 1351717) (lf 864783491727163420) (lf 1351717) (lf 1351717)) (node (lf 59928551710733) (lf 1004392885984198664) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104127393965) (lf 738678309348737038) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9887580933094851559428) (lf 116561320181844) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1062944631225090188) (lf 837764099294576670) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5436448785) (lf 116012436684880) (lf 5436448785) (lf 5436448785)) (node (lf 1711436586065756252) (lf 936839992696242214) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 114909770817677) (lf 83572547584016) (lf 114909770817677) (lf 114909770817677)) (node (lf 1581209) (lf 12483657786) (lf 1581209) (lf 1581209)) (node (lf 1007691) (lf 129756533588076) (lf 1007691) (lf 1007691)) (node (lf 3522841) (lf 103365233934374) (lf 3522841) (lf 3522841))) (node (node (lf 88520954912905) (lf 927825091356753944) (lf 88520954912905) (lf 88520954912905)) (node (lf 565315) (lf 139651399532616) (lf 565315) (lf 565315)) (node (lf 1925349) (lf 8707664918298619166728) (lf 1925349) (lf 1925349)) (node (lf 3244363) (lf 1062963868517335120) (lf 3244363) (lf 3244363)))) (node (node (node (lf 22541666164743) (lf 864774695835664408) (lf 22541666164743) (lf 22541666164743)) (node (lf 1324080283297005574) (lf 12482723868) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 130306155323589) (lf 116007604486152) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040911055) (lf 936852086116188174) (lf 16040911055) (lf 16040911055))) (node (node (lf 918828891447050372) (lf 12886237248) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 130853293572238) (lf 7084387480700872769566) (lf 130853293572238) (lf 130853293572238)) (node (lf 8265082710607389065360) (lf 950373881590972452) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 17114816751) (lf 107764757299268) (lf 17114816751) (lf 17114816751))) (node (node (lf 7748434236364146507923) (lf 6862900443329807499280) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010609527555859234970) (lf 1135019267827138636) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1663131) (lf 129756532998252) (lf 1663131) (lf 1663131)) (node (lf 3260709) (lf 12617318448) (lf 3260709) (lf 3260709))) (node (node (lf 12550627475) (lf 927836091439497240) (lf 12550627475) (lf 12550627475)) (node (lf 125908377247941) (lf 7527136375461634375738) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047258181) (lf 74774576168968) (lf 7047258181) (lf 7047258181)) (lf 3490133))))))
set_option maxRecDepth 524288 in
private def p32731 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x419c1628de3059e3fba833c00b1b86093c3c787851ba20ad4003827e96bb0d940058dc3049e0acc02e483d8016370c3c28dcb049e17541404839849e0ac2395c07705190c6617b8da084ef1cac41e400b84ee0a94005400f856a003c2ed400d840207fc017400b9bc600341a0800b10720c641eb8b5c907337d483b8dd6863300341a0831907863744129827710720d941ce400d9b9609dc6fa861f06323744129828f1bba00348338790801b372c13b8df50c3e0c646e8828f001641a4006836506ce378c6f7834907a20e72006c25305660ac42eb8007001a0a0c82f831ca0d30c646e8906b20d141b612987850f1e0a0c00382b48e77211439d506b817a41aa834c3191ba2094c15a863320d9416e3c987232081414e38c8010a09f04d418748db83fe0e0a18cd04f0e3e191482d831906ca37d412b82c5002a236a5adc71d00210c6618c871f9bea375c3468df886330c646ee834100160bc438f905316b5412630886628e3f36840058dd705920ae46c88167026a266a18cc71f04ee0a946e5825100160c643518dfa8e3f09dc14782a51b9637d430f879f0e3e1e1c394440b87c6122c205504787be182428983f28f3b095c02a834f04f9122624484770b0509de13b8de28ebf210c3ce472f8e5e1d7a822c57d0929410e3d0883f0f2537de1f1840a907701dc2a447cf8f9e20ac41d42778692375c13b86111fdd1e2612b805105a609d213bcdfb20a237cc30483df04ae09dc13d82c705a60b5401880551ba236446fb8da504a602f431984650a260ad41f9878f10861f2218ac8450f35002e6fd83310016095c821827b00aa36940288d9100620c548288df307be41243048de3058e0b546e88df70f1202f423282b520c24132821c61120dd3fbe8238df4862b002c198825704ee1844821400b9bf6002c8228ddc801737d42fe82a51b96187c83c828f2092002c1988257062a0cdc6d2805504fa18443098df71be60f7c7f78dd10c6641a27f7c3311fde0154824800b06ca095c16288db818e236a822d0792092002c1b2833104ae411283ccdd71bea378c83bc2d5208d41b68368df6a0eb210c3c2504984a6374482782551bba094c8248dd080170cc4005825720de18448368276a0df37dc6eb86931be941ae6c882d31bc5414612b80590c2609ea821cdf70662095c82c82751be601448288d908f1337dc1988dd704ae18c43198df91ba2413c82c82751be601446c8849305e21194821400b8016413c835800b801637743c480551b4a0cdc6fd5051892611945b247899bea0cc46eb825720a11c8e391878891b7095c13e86131be618446fb8dd71b22124c23288daa0d3176c833882090471114334c3e500e612d4311841e80bb414c6e8400b8cd2369412b833100aa002c13e85e11fd9002e3348da502f20154147833104ae413c6e8906f054a372c6fa90690c3e3fb43c887930bea1a8436a871f0e4637ec3c388230bfa0a0c820800b00ba36842ed802f0c6a18cc1008df91bee0b5417c8384a0e71984838c63b0c7a160a837c6691b4a05e41988257064d41ae8358dd08cd319a46e89049209f0b1c6f150498662095c82485df0bc2378c1bc832d004a0b12824c33104ae09f400a801720a60cb42f782c48cd341ac6fa82a51b960a3c6eb9049066237ec2fe861f1bc6095c13e80170062014402c832b1b2237cc2f783df209e116c2328df70dda19a2835c28f20d541b616a8de2a0d70a946e58df50c3e0a043c3871f0f2241a63d182b31b2218cc16b8df690730a3c12b82a51b9637d430f82810f0e1c7c3c887a31b22014413e86111bee18cc15947a3817a0ac238dc79d0e3620e435a47258e4a1e8a833c71f0f0e0a02832d0610e71418e1f180590c26101a3aac3e300b2184c204472984a20a020ccc1990e521d52830c8430f1d417e3c388450f3d126602e828c892712642b584928e7f203c39f505d8e7a1f3641f87cca0b70d246f1505984ae01643098278a0af20fc3be50558c0e0104133505386f2378a46dc8db20a3412413e504f817a413438d87850501413639c87c901ce06541f9504b8e46208c2ed50498c22411e3498df6a08b0c9c19480170bc209f2821cd911b42059c09a89908cd7166c2e546678cce177c335504184a60194141503f90ae1db281ecf4506723ae2814c061205140ee0698582a073033c2c150378b6213ec2e550358b6240ce28485489b8b0a641488dc4a01f16c427584510971322e2d9900e991332246458548a0631904341502f870e1b5e36b86d50bed40b68008231205707ec01750298c3e0a12320c6430c82160a813c813204b212c3fc502383f60352810c7fb203f21043b2501d8ec6406e4258812a0331124234501788ae12fa3fac5b50a911cb639687f48a6b14ec29a86f6a02b16cc20a845109d212e2809c6cd05720e4c1c250118b6213bc807c4150979403620a85b109de12e2805c6cd0de140261788384a00f1db442b8756a00b1bdc801c775103621721c0c1f106dd0dfe1c0858106fd40060e281f90461194e32986590bed3ffe18684df01ba05227fec6550cb617da7fdc1fd04553fe62d4854b0b0e16fa7fbc58909ba11a27fac5a909ce154c2e14ff38aa616ea7f8c0c50192160a7f7c5f30bbe015413e4fed82f20caa7f5c24f04c9363e7f5803d006e363a7f5ce2b006637027f4c04f01f5) (ReplayFast.packedGroup 6 0x441606e8206a20711442c151018afe125a87fc76910362142802d005042943f62b6856f07051df63be83caa1f706041044095813a025401747af90961eba401c857100614f287cd08907991f163e387c4a1ef216c3f9c8350fe53fde7fb90f58ac2082a879c08503a543c618683cea1df06340e850ed81ba3892875c5b7077a3fea291c1a70a4516ee2a884e10b7543a62868582a1cf138c872c0850009438e7f8802ea1c3062c1044dcb810a073a38ec1eb0d7a0eb4104871d1b95436e2db90daa1bf07e401750dd8aa2138c2de50db876a3fea86cc5a30a45435e08f9014a10716348415099823609323b6c7bb0f86215c40d876d1032426410a50d587520dc26f9c5091be5434e84181bb103a08543bbc7c70eed43462ce84f90b95433e2c6855321060744866c815219721043ad50c99096212437050c78f761f0c42b881b0eda206410a855b0b7d1e463c882148efb1df442a50c58b6e0ee47fd50a78b5a163485350c38b6e43061dc866aa127424c3b650bf8da21b3c2fb50bd8a1a1b3c35445258a12149285dc5b50da60ef438250b98a12168429150b78a12148a85ac3f50a3d42ce2768451092142c62c585a90f76204442383cb0b821a5437050af888e125a856c5090a3d42ae40d8818a15305e419350a78aa6429684585bea14707c410450a184121d663cf87588e5707ac0dd872b0429401e80381d0a13f06ec83b40b9838e10642a440b7816e004c05c509d8eda215c84dc7bb0795426629685bea12f19e433e85f69b43141c6d050958d861b7a848c5ad2121424e42b88109b9716b46e550918b7e204442b8dcb8eda21546e54dd18b323742847c1fb022208a26eec54f0a0e3772846cff921170f24844c81910361f0a843c85710a942164088ff89ba30eac6e850838aa616fa840c6f720ff215442b907d8f760f2283dc415088541e64258848a0ef16bc1d381f7042941be42687fb0a3141b63ff881b10a21b7a835c0dd0ca238923fcc7f910961f5a813c6df1b223fe23fdc8410ff5406e283854b0a32409c7fc4fef8b5a1af43ae86f71092212c42c4ddd8a3207446ebc7f910961d626e8c5ad0d7a1d74424884b0ede21646e5c2150a761bda6e1c7f910961dba6d0c5190ff621043b282089b23406c424477590361dd25aed01d04111e7e42587628f230f243c2c76d0efb215c3dd475d8d7a1b7a395c2090e531db438ec8570ec119ae0e08ffa8ba716c43354265808a099218bc5a107ea148218ac08d0f0a210c39843138c4e1522140c2590c4e1caa0b7c2bd0bed017640d875c800b37d46eb800b1b8601746e58291001e3774189824f0c02187c14087850f0e210c42287790f3e0c54002405d801e37740058dc31bf637d419a816f107e01720b7c3131bae002c6e187930d1a37e417582f71ba205bc6d042638ebe1de202ecdd70016370c3be805d04c50c4e6eb87291bde003c6ee83671ba20c4c1758df90d1a37d2189c7291bde003c6ee83671ba2375c0058dc3049e372c14883131b420bc46fc86211fde0a02189cdd70016370c6e58291001e37743948def1bc60d9c6e88365049e040c032830304fe19143c28787108621143bc871d04c60c4c18b8d91007a02ec13285d300210c5e12d80c7059a0b12002c24f062e001413347298e52002c6e1805d1bad1ca60078ddd0016370c12787291b960b9c17a82f31ba237e46d085cd0f2620fc3be87908e53003c6ee800b1b860c543948dd10016370c13182830ef2368442182f916b91ca61778df90c421ca47f7c78510861de40078ddd0016370c3c8c263062b0cd46fd42638016370c1278fef04c50c3e31f80c705a20b12080c30f062a1dea07ec0fd002a04022e6c6351fd90a0e032824f0f220a0c2e685d504c631cc7f64791849e1e143c38843108a1de43c882630b9e3fb2833c06f0a913fb605f82b49be7166c2914c73a0c21de23e8c80f0fa131c683a8778903f11ec24685828f1f105c221471982f2013c0d544798c3e18ba18cc419005d04161ef851307e1003e6eb800b1b86003c02ec29f1be9003e12e800b1b86093c02e810506ca11e46e8906b1bc60cfc833837d1bea1c642fa86a1064a37ec638877910861e3c40f8839001e02fc18c8df898e3002c6e1824f18e231cc1318265067200c4022803d1b4a00bc6f98d911fe214740d947198016370c12e824f1fda1c646d28df900820bdc1328da10ef202fc421878f056141ae6388c7300ee1c7e03a85488e3309740058dc3049e18d41598793107e1df41318265066201047f68da482df02fc41c41059bae017412e800b1b86093c6398df50c0211e46e88de3067e0ca419386a102de05f40bd81791bf63694020833904c21de43bd8843108a1c643c7881f0f36003c6fc82f505ee37bc1188da1017e0ad441c85d900221864187810507ae2ba230cc3a715c9003e31a8619001d11e602e82eb0e3d017612e800b1b86093c6388c7300ba210c3bc8de3067e419c1328031008a010401e8df31b4a36441f18179035606cc0ec851d20d217843538ff10a9200bc20c840708f2160c1bd8326a0d309747f650678016370c7f7c60b1bf5017602e833f1bc52d766fc86210c6a41b241ec0bb026a037a02ecdcb04ba20f4193800b1b860d94127805d0f1e1e1415982b10baa001c141483d8f1e372c6eb825d004a20f45ae83290bde)) (q (ReplayFast.packedGroup 6 0x460602b8406a1c31d8410450dda0a6038a867c451097111ce2398582a18f127c2b08208a0ab19d424f505380221cf2826c415087940b60c090b8a05301240268520a04f01b42a4501b87fe42b27f6c1810a49371602a852496b719243704857898e1944233849f109707543f1484587be4132421c5ab230121062c590268e3b166438e483f8b52433a41ac5a9218d1cae2d7872a8edb16a43b6449984b21262415c5b7205920a62c3901a904b166487048218b524372132c60d04c902e62db80b8903709447f6480f852e3712406c29b20511e8e12987a28f8f093c82a42178b5e085a13fc25104fd170e2d485c28637095418d431d84aa0c7215ac25305690ac612982b0856f094c15b42b384a60aca1f7c3df07dd0fc61ef83f087e70f7c1f94267849e099a250c5ab0941146628385188a2b141c28a451b8a0e146a2e0c5a90b811bde2d686f6843716bc10d42138b5e084a10cc5af04311be62d686f88deb16b437a46fd8b5a1bf2253c5ab094d12962d584a4893f16ac24f44a38b56128a130c24f04c11eae3e387aa900b206c402476990361da23edc81b0fb5004641f80108e6b20fc39a4807908a201a3f3c84516b51f2e42287ca8ef721143bd47e5906a1f9a3a7c8350e9d14f6420853c8fbf212c3ef47e190961f923d4c84b0f511ee642b87e08f5b215c3d647218f721c82405c7b910511f4e3dc87d28e8f203c3a34737901e1cda3a9c82b0ea5202642190528f67210c3d9474390861d0a2edc8250bb5201e41085da8acb20342b24805901615923f0c8070ac91f7e40485648a7b201429e444f8fbe113a390c7e1089d00463908010a03f1b140fb901ea31f187c142c251050916ee2d485ba842b16bc10a518d8aa616f62d485bca16b168485a518b838208aa37dc5ad0df543462d890d0a153097485450478086411a2e6c2530b99405e2d9901684fb095c13e427b84ae09ea201c3e3080510261f184088d531434354417f8a1e05fa13cc25704f109d612b8274851b096414645cb8b62172a290c5090a4111661f38458880b0f8c2025189818a3fa2203c3e3080d12e62d984b8883f0f9420f42c584b60b1225dc5b3097512de2d984b6897b16cc25e44bf8b6612fa382c5b50e090cb612e832c865f0974197432b84ba0caa193c25d064d0ca612e8328845f16dc11742298b6e08a27fdc5b71ff508ae2db822a845b16dc116430f84b60c3a800c5b72001461e0df81e6a30b013424842318b6e08c28c1c4170a9146061098561094145fe20a84f1088545f6328844908cd3fce2a985a903a643347f9517b88a2125228fc5090a3d45e62d984150a9145de3d7876ea11f16dc8474d418a263502837c6b320dd45d62d8859d09ea172a89ec599214536863598da08fb31a7489e87d8a2e721443f4c81b0fd141be283859920dd45c60f58208a2df1af42cc86dea0df1b7c0ca906e8ff31fe421650838b52420a8b6c111022a00ba6d0c5991b4145ae0e090ea8b7f16a42df5161a14207325bcc4510b3a13ac24748499096212436f466b8e0e19aa5bac5af037608525b9c593031a428a5b8d0cb03a520660c090b68cd719ac3888b6a8ec71b2c36485f68cd716345b0866b165e2dc45b9915d06120f3c3de87c31096206c3b1881921463fe40c0916096e716342d48309079e1f0c40d88191ff217045ba84db0b4642d45b94b718b1a2d842d4866b165e2dc48ae916b16f12dc62c685a916e245ae184911b0b7545a62b785810de1459e42087d88a2f141c0c690a32042145a8b2d0cd03990f161e29163a242074a8b0d0d91709457e42581810ec6428a8aec3a90d8a42942959080a2b72074851876b8f8e1daa42ac8570b5a215437b50a58b1a16a41d490a48f4320fc3d051598b1a1b148abc1f1075a424684891558a5a14ac802515381ba38828a7c5b7229d454606b846ca29f0efc115514d81e600ba8a5c5070a2d19ae388866aa293062c8a3d123079d45163cf87bca28720b434e474d8fb221043a651418b26445a89fc40f086144162cb9104a27b2104418513b848240da89cc18121b119ae3358b6a879b0c241e6466b8cd62d8489c870716dd44e62c681eb0b5e0eac3b683c8a26f06541044da1832a3682393c011101e1c9a89ac58d03d6434e2d790d2a26706ec0e8513187560f22897c98f01ba2d92896c0a902da05ac06180ff00a6013c21f912b8a8e079a3a5c79f0e9544a608f900c8cd71c4433547ff90361ffa3a8c7c70ea11fb6865874c83ab215c3f641cd83aa14b40e650c18b6208dc86051278ac615641045125866e0822891c1d12243432c3df511f89a616342d48449223a1d243a78857106a1fb440b84a10a5216f285ac5092169447606e84c902910c5e2848316906720d4419466b8e0e19aa28fc3fb0a3d436628490d88cd72dbc5b08add07722dac2d6866b223e44744fd511f83fa16dc7fd9099046144760db8541219e06040c690d916d119ae0fe85b70b5a2cbc0e0866b046208cc096858d131e2d9c18384d322361702877c54f21dd148e28485a30a45446e40c881b0f860f3a88cc7c50799445e0c682088f2316bc3c851158a12148a889c3a703761e161e4878520ed444683c87bca21f16640c590e1221b1d640e8501f875a40162d690048eb71d6c80f8206a10316b4840510b8302073a884c1a9034600ba883c1f121c1) (ReplayFast.packedGroup 6 0x4c8e12090d0a603103c26584a0a53f08e494f414f808e053c9804c3d89b630f2990c4c7099a30fa61ec4d109c230f298fc6390cc14c762d190ac8247048c81151e78b4a479a28ac54d0a294c6e2a892f4a63315442e1531789a219d479086f50a5614dc2de92f9a422127a790c85b10ba1fcc855849f0a5216f204ec09d034a079a78ed08b0b7d06d62a884e103693c6678e8ef30d263c6207fc2c900a203fa6e4c32f06a1205e97c881681f3168c2d28df6804f006401380f89b7736ec14f8299054636e26ddcdbb05420a546e44dbb9e4236ea98ac01701f54c4e009801f03594c4614a82991e5d4c3e30882789c2f0104022803d1c2d44be8978a6ca61b1d4440e51b981ba05323d5c79f23710cf640087ab06793c8614d8f20a617497c883510d8aa64432107c04f03650816102855b041d4c2625185570b794c1e2c485bca60b162426d85bca607014c980c0c301f53fde40987e10f3e16347fb52ff818e03ea97ec25904ae0ab297dc05500b2148297cc8330d350ace83082b2a5ef0ae41bf92e725d54a1e9438812a5eb162c2de52038ede03742cb9202a5e7157c24f52f187d210ca977c85b0fe64152976c59b25d342b497490b6a5d742dc856817925d3015c0d552e78ada15bc1c252e585720b72971c2890c514b8620a84ad08854b7e2a381c709724b7622b802ea5b712f425d854725b315fc1184eeb9b5a10a477552d7809e014c29052d5812e4b4e08b8162a2db4aec8b652d1850e0bea8b6d16d20574aec117822d038e40aa967c113022e00ba966c09f012e00ba942c0512509499626f9264a597144c78f52c98aa616fa963c5e106514a7611c929ca58b15f424752c383fa08b2960c54708814afe27b84448233107408c84b8a57b18047f58c71050945de8bb836ea57707e40e2822aa5731acc41451bd8b0e46f2924d24907dd46860fc91a0a56f071486d52b585720b82959c1bb107d4ac64099082a21b062c2c6910ca55f07e42c1510da21a441a956c4ad0a014aae02380faa5531314953c449094543d687a846c9bbb063c6ee52a585720dfa951c1ff06554a86353832aa36b071c8da505589b211242079054a53f046c116529d876e4a6e08d822ea5330edc117527f871a49fa94bc1eb16e94a4e3289292a52b03742cb820aa5271b0c37045158b1e0fac28a4805900a21426eec5911bb9475620791d4a0db41b428c52918da21c12947d0570e794a360ba81c8a00f06ec8038b74a3ab02148ea528b8ab216fa944c58f0a314a1e3f0846ca5034a0478441b5836a16f2942c61105ae09f2941c3eb22954a0677b83351d9949fe1d9927d85720e1293dc2b905b5398615c838685830b042fb4e0383e216641054d959c06365409f8e60a4f3139c2e051718b1a45c293bc18b107d49d60f8820aa4e7432c87741b590aa20420d7c1b5002e06ba938c18d107d49be0969014a4db4844252525b8b26496c7fc526ba0f21dba934c1350d39499e02880f8889f412c22747998f320ad2932c65108d9498e35e906ea09318fc8245261a27a497e80e9082a4bb06342c9908324b7204c3cf917096bb06342c981eb16d62d748415259864217da92bc3e70b0549562c385bca4a71acc84a525183ee0eb43629090a49f014413e5207820e481c251524d820e084a900c1f72401492e3288a6ea4931f4c3c152478c1e101a3fcc1950ff149160fd81230451490e33a86bd210e481437c8103074a08ba920c1eb04291ff620f85488a2b14543fe846ea47f212c236523d8d66065475d523b8c920fa424b520fa41e084a91cc41d0256403a91bd11d0d1211b291ac513086548ce8b8901d0b7d48c685585be9ccf041c733522f8da61c12916c415096d48ae40991b18f3e41e48d852298abe11b2913c85121561702912c4490f71488e0298404a443041c10b521f881e466226bc5870a96135c1f591baa43b152c5ae85bca37b46f428c521b846248660908127005d485e8fc86f0a42b1b341c886f080f30a1c03c52138c2637da76fcf0f1dbe0a5476852118fe6205a907c539094148362629198a4170fa422052098cea12942518539240f15841095205a10e075435e86750dea14dc25252038f3e081a900c3ad16e947fe24f90f70de947560dd8107039e432c8ea4dd7831e375c8fec591031e1acc28c51fb8a72074a8fcc57d092d47de2e4824ca3eb035c24b51f388da47c63f28766a3df019c05848438376041c42151ed816247ae00f81aaa3d31fcc3b951e78ec6160a8f2c6bd0de9478e0e28548a3c3157c37a51df8ac61bda8eec2c30709476e0fe8230a3b3012405851d7804a06aa8eac7710fe2210a8e9c539085d12ce32084b308b1474622a8490900f201c41351cf809a10128e6c3bf0461472e2298582a393047c25d51c7823e05aa8e2c1bb03d6084a8e1c58d0b7e07ac408903f04254706055917ea37f452c8ded025102616fa3fec7e50ff946ee8a590252373204c2de47f98b1e0fac3fc914aa36f127c34c872d8e5a20da8dac1c5005d46ce35e86f6a363449c36f51af8236058a8d6c6510d3546ae2a985c2a353035401751a78cda469622884b6a347158425051a1838a05fa2edc7270bb5467e2cc90949baf375c0e7519d80b2184c13e519ba07e20442e151998892127a8cbc79f104946562c6918ca32742b485b81a9080d4646233855f0dc1))) (q (q (ReplayFast.packedGroup 6 0xa1c96a830f05fd14be22481d50f7214bc8cc53db86260a329dfc5dd277d37362fa85f107ce37329ecd0870df5484e02c92128fdb1fb40a551c7869a015413d437589e2471a12ac25304aa0dd213ec05504f94f5e0bc832ca7ab16cc34153d3887640a420353d1883240ca237c25704b60b6a235c46b0aae11ba9e7cbc1075a2fea9e6c117050e0bfa9e5c26905b54dce9b9884ea79309a417253c782f20d0c19553c58c1e18f433053c38c2209ea9e0c63f0cc14efe2f38660a77b0a1c15653bb820e12829dcc067015d4ede16b8666a76b17842f78660a767137c788427d8c2209f29d8c64905c14ebe20e84bea75b16cc20a9032a7570ae417e53a9825600ba9d3cbdd010a26c2403cbb9010a268a360c6c1100d4e961098103097d4e8625d84bf082a1412948d31f25221982320c5830c824e829d1c5b50da640ec1c253a18d0211629cfd133219a4b229ced02903cd407e0dd901ea69b0e9c5e248a3a69a228c584539ba2220f2a83dc4ef20f54e6677e85c91f594e5e1848b2ea72b0eac3c8856321014e4e91486e0a30f461c78252298ab248a29c8c6510db94e3e774938d8b923df28c3c5c91f8135f669f8d770d1a35f27ebc0eb01e200ba7d1c1a1230d3af67d18ebd066e3f5a944c31f27150cf619e9288a71706fc0bf532199ea0a3203cc117083201e24e7cf7b1f0a144c75648a3874e4c82450c4df09b6131c4e7458f8a0e163c3ef472d9142228c017464f912e224c01740938e5a1a72048c0910002024a1f6c4d90c9e0fb42335389824a405a45dc8b7117600ba9c3c3a71345233646688cf005d4e161dc92c2a70713bc2e55381845a15bc2e5537f87522a3a9bec11f0d0212f29bdc4c70d354de627985caa507163c94145ed8bda096412d85f30d060bf2990c3a915f937763598ddca52716549494dd78a9e375a420c6b3108133d612c8cf4a3fb1344990472187c21c826e8c1eb1ba1115e2da92208247115c09140ff818e03fa132c54f23f9093e1278264a377152c2c391baa1b7070486d5377864242f2979c67525e61be292dc19524b5424e35e83ab21211ec61b787b10f5e1dd442c9092a6eb427410b52dd897a12ec20e92dca6e720cc34f50db846a436a9b8c4cb081e127a9aad03f0b5e1b0c83b81f70a661ee2259c583019e12ca42bc4490b2a215a9a7cda10ac641ba995c1fd0b6e1b342d28582a61f112498052218a160f942a451ad8d8a4c5a836c11f09f9238e46e88e29fc31acc83648dd8ca223727efc59b21593cae1f183e70b3a13e42474d6f89ee35ba6e6c6d90b0535567ef8f8d0d123f82407cdbb1aaa203c795829d1b99424e0fb8f5b875a3cce37b8e978a7608526ecc3ad244135be1f183e5015210fa6aacdbb1bb23ccc1498f5a9a8b465480e91069a2f3a5c19a8e9099fb24f41f5893e99cb137c8d64ccd8b361482372c0dd15c10db61c782b904e20b6a1b5c36d0ac60daa36ec6dd0ab21b92641c5b10b6e0912632c5c12126085a630c77710be1be2406c80d07b6335a406c19726562d82205c0530c1e102a2b3c25d04b60e1a0cbc359032d0946128880c84c7098c18e4197a6562cbc1ad83c3199a0d6c2b381971906317c023806b015e056c6724c5f98be31920cbc1970aea15cc1a4834107060b9c1c345679906159c023805118c233f22b3ccfd07864cac68b834904f218442b34cfda6562cba666d3551999065e1e185b50b6e0f040cb4cdb8c720bfa65dc051261d065e6aa83c326960f0c2da85b707820cfc1a5834907864cac19885b10b6e33f465d8d451ade01040b9860b04ce1dfc3a98cdb269e091c1d081cb0cd6065a9a7c3c3269d35561e18d54a6cb1a8c18e4c8399060f0c9b24d55a696355239ac7350f254dbe0fb8b7499db1cec0714cd1811a331e39b87809907320c66b833106920d2c19f8cc719563344676803d26db182c133935b82e6340e351935b0ef12dde2328b7699e3182c6784c778aea15cc93e4c5f98be31dc14e8d0298bf0a7c62f533fa67e0bea9b5c2bb005d4cae1aa932aa6d318941464ce5998e0a7c672536788921af498b532ba656335c9b2c35b26a94d8e01e80bb251e099a67ac5eb051600ba632ccf518ca0a8469e536180d6019c17f534ba69616d42db935f95de2f4c9aec3ad176d4d6e3af831a98e731cc1335359a0860c6a9abc06b0519342e31982b498bf0a8c62f4cf1807a099a630cc611a1631941498cf498c33184148829718bd3186630829d19e14d562d885b7048d345e9aa935719e20a7c68b535785320a44681535599ea34f414a8d0a811704cc02f808aa6a704c41225351884213f29a7c5b10b6e0d5c1234c1b8aa2306a9a5c5b726964d361d583a915d94d2e2da85b7178a0e9c57e528fa51e037a730c5750ae616d42db8e6107814d262c39250a68f1a8c3d0831aa68b0e9c59b51578b321b0c8ab462180c218829a1c63326494d0605f82b4a6570e6c1ca932a8acf15cc2da85b10ace1bc438b533f8c4a1a0a99ec63505694cee09880faa673019413f428580ca0a12159c2b30ef14cde3bc907504fd18863108284a66b195c2fb518f80ca463a999c1eb0b1a081a998c5c10b86155c29484a0a4ab152c92a478d90161e32997c067025d4cb601e8260a65716d42d88716a65331cc15a40e1807e0fbc82e80e0a64f00f47f55325817a0ad294fc3b7253d) (ReplayFast.packedGroup 6 0x9d2a75d01d22794a6642890ab24a906ce2878509036508d60e0823525314e760d2939ca9d3070494e54e78382423c114816b03f202523d5c59501ba1eac70154e580be00cc099808ca9c717fc12883ef0f961e1aa70c4d326dd537e8848df2a7470ef40fe86d30b6a4e8a804c52d0a7210c2670c1fd0da6402485d4cdf99be33842c148558d7a0eac0f5909d079614ec42a54dd83aa421c8f054db87561af437c900316e953662c894c6a9af1e7c99354d58ec24c9e89e8ea7830237ca70bc29f264d385670b8ea71c2a010c7154ea7807600fc75354d386261ff2a68c18b0e5552fe1c992b4a78b162426e85c08aaf20b441b81d5215617042e185570a52127a9bcc177035548de056907aa3c31294251853723c142962a990a4a1ef04749bc823b0ad615bc25c854704511bf62699485102252fc9e244a78432085c29c853b0ac2158c25390f70df91fde22484c9020e165c06e81eb04261fdc3b787730fc21d3c91b422f838208dc11754cf802e004c19585e90519533630284651089532e186911b24f13fbe2958feea99316342df54c7831a1caaa53c1f7074e085a9d2c1b70a8e4e928aac12b294d1e660fb86c522aa170a390c7210f31530633a8c06a90b075481f94849beb1dcc6fa87f30a5212929e2c5c10b86155ca60536f8b1617028f4d1a3102247a2946c06f2519466e8cd936e80f302ac03c48a3a69a228a9bcc23b26f111de23b93c4a50715349414845807e2112849c58b21254b7e0e292de8ff315343fc54c58a6e1bf28d2c67f234952262c594889eb707dc843903f0d8a3d6aa61c3ab0cea1beaa5dc3ab17ed47a608384d32976170c2ad85570a52085c8f493baa98314b43fb54bf8ab617023fbc1070fee128aa5ec681296d481e08384d3297617041d288110e0a40fc0ea866d240d4c662719318a977134c2e091a3102152e633694b7877648ba74bc4d10b81212642487bc90ab21543dd46fba07e421c37c86fb0ac63a5aa49c66d292520d61d587bb0f8620d484390ab25174a2c29a54b5a19a073aa59c6bd0dc1383e707813f1cf952c6287850d065552be3409492a5e71bec29b92f2a95b1af437c54ab88aa52a616180d4a94f11449d7548189c252029cfc553273d529603d8166a347075481f81070432085c29c91a2a94706ec10c54a18aa6502aa4fc4e7293b42242e1537d89e24df2a4dc45501a9495e2859256a933139c2e153d9a7b22042a4bc4e109ce26ea010c5490042107aa4ac497092611442815493823e13b4a48c4510975523e32f86f0a91b1b0ca45c58b281652266c886e0a90f143c286832ea9070c1c59751038b66440a907c1d5207e158c2af920ea75310042905209820e4822092c1252751481ea4184d3240d52160839207290714e42525309a0961ed2874c5f70dae43a26fac773207e1fcc4089308852737d47a882931ec552062688c18a1c715040e190e2a8ff106c2a452338b1a48ca8eec00d23ba00ba0cfc1bf033e079aa3ec675154514660c68518a8f706348b8402b831a2e9200cc019005606aaa3cd2eb217951de20985da9bef183c6fb5475a1025166a2c83c8a8e701540d9547187264a92a37c76d079551b627085c2a8d706048515469881e4c6440881d52419519e91887c2a8cb0e9c1d58a9ca8c7169407a865f28514a260cf9288a8c30eac547545f85720bea9c9c1a5272551761c9927aa8b743ec85b54598f7a1e7c8935457a4a22a3a9a6c3ab269951563b683c8a8a7422c2e1545183d61e42a27c26f05b5188614b8620a89b02ac0b5537d882a4df2a25c25d04b60dfaa08c4f728215116a2290b8a893204c3cf917080e30c04038828c9f473e8c01754478c1e42b2a22c18122e11fde3fb87770425510e3288bc8a8831d64899543f84d20ae41c782dca87b43fc37050cf89da433aa1dc4e109a230227f0c5911fc1419e0399066a1a7162c869539f8b164e7aa1cc067005d50de1e59145041550d60dd8a1aa86704d4105543195962acc1f58abca51307fc944542f871e2db2911c481244550b627c85d2833305cc0cc542b877645da9ffd0b917c945de1c793fe82e305c40b99176a85311442768494a84f1804133542586122992a11c30d2735508618683ca8ba30eeca0e431d863a1744133419983321e926ecc1f71bb1507e86487bca83b0e3c952541ba5ae03eaa0cd3e708cd4e4e1fe902925ae4bec02d509da13a085290fc6510b32037426f820b0ece1dac3f288532725130e261921ea2ef45dc83b5417889247c68f88468a57f0fd405492bea82b03d424954138b224252a08c0f502d91b7e361939b0dbd4dd6186810726e9503e27585caa81b13ec2e9540b8b1616fa97cc40f09964be2255c4ab0a91410e18d9043056950261d38bc2a80f06ec10951918b2a4642905c40d2415501615c82dea80719a42a4540186120f3a8f9c0dd23e64a529ffc2b925cd4ff61d38b86a7d711249f553a3a746160a9fdc60f08054fe629d8218a7ef1c8c39e515185ba0b6c3249150a7eb44441e453a38da64e8c1c286478c8e11629f9c4c920314fc61578370a7df19b491753ed905e1a7a9f5c4c909410c661f28318a7d31cec39953e787d23f7a9f2c4f30ba53f860c78fe0a7c71af43618c06a7c311242c753df87562fea18ac25100c20c529eec3c90f221ef42b190c8a5ab131c8cc430f822e)) (q (ReplayFast.packedGroup 6 0x3bca1cec357073a2b724c8d17515c6566c26084ef12f603f45b0899116fe0c3406e8e1c93232d8435e90ed15c22dec0e0822b061a19d41d2877c92f726444bd8993038208a4115867502060e9495387f310b61c4437c86bd1329566e8ba8ae301fa172c2b585850b3e265cacd899112f60704114914f025a264aacdc6bd16c243b457081c104560c341d2877d0cda19d49168b7aa1db2d8406e83612b29265e4ca899716fd2b8e8ba913b0b3e15bc56e90c3074243b4571439da1860e7470f55998e162dba9d9c30d1dd93bce17c8ef2a2a70eac253514f898e194435e94b30cea44a6a678846a1eb20149494ae395c63ec60e0811b04512b8e3338b6115c62b8432888a307823ec2876c1c1229d129e33a91e1020e129a835c65109be43d281bd243108d21365b1884d13f508660dd81070756478410c477d8efa1be2426d1750e2a21349c1903701fa1c4433390ed16da263c8358b64a1db2d845378a7112ce0c3453994d10e1629d2426c59f109a2db24cbc4df22a521369d991750b3e199c2cd85850b8a44a407e8b650ca243b47888e25135a11842a7956d0ff61c2c42694b3132d44a68ba8b650b8a45d42cf86670ad6194478884c722522d9a9d9d1750b3e199c2b58a7314de19442e293b312ce565e78884c7225229c2acad3971c391fde0dd87f6a9a7063c8994dcb8aaa372a394c83b29a508560f591710e520852ac9d01d252956463ac81cea3db01248f641c9804600b40e49220ab1f13dc24a558d809206c2ac5c029005a080c92b558983d63682a63c593298d561e0f581bb221d401e0f590068fdb02143f690f2a0830194820810d0e8e1e2a05fc253017e017c404558586ca0cba082c04302094d960b99364ab070134923478d8f1a18baac0d07504a13c3678b84291e1955fe21080b0a0131efc8b390cb201243caabed219105555ee0f5858d28dd529639f80e2a00b035ca5246fb87561bea299c5330a6240128f0c77710be1dcc3f981070cea478229ac8590ede1b1429a9076aaf314ac0e95577849a09240e091daaaeb164c0c683a70e5555ce8da8548a1370eac7ad909aaae307dc84e5099a13249526bcc6890d2635e2ab7c1eb213a0f2c29d87bb0f7a421c3cf91270ded55b60c6914aaad7165ca7b5569874a175aab3c3ab2269559692f90a2aac7163485153d9a7b2420aab0c1bb03d60eac802555f823645b496b902902c545ce8b986e0aabb06dc93b555b83fa160aaacc5810bad555e134927a8a33164c28c55558316555410287650f3e432c3de81cd028a0f3aaaac1430282554e1e79121a24207321f9c0d910121f241f9555183e2553e8168208803b007407d554d8b260634103554b8b9236c2aa4c3e90a494fce2cb80dd27e5551e5b983a92a8b1e7ca9f5543a21242da849c1eb212555061d494d72a7f1ef41e450ffa1fe45baa9ec7610f3e421c40986f70a5616faa9dc1fd038208cc11555398b721c5aa9bc1c10772476aa9ac66d0df154ce0f583ab04161d8481f9087248214ec8d954f5838208cc84794f5012954c60a485c0aa5f046c9c2552d87f2028421f52178b4a197c90b552b89024c0aa94c3472151206e0fe86d3077a0e122ead07520c241042ea881a852754a4794829b052554a612f82a105253a3e7478e870852368a6c7c0391b1d549e1fa9527092218e416c8662aa4f16841fa848eaa4b0efc09687050afa160425f85470461548e90c82ed257545968b285beaa43422c841551f8a0242d4281551d8c3e18cc2e7551b84ba096c1c455198a1a0cb2a8bc4672a2b1a142165513838208a2a88d39716c1543e70e81331b59543682e80e6aa17070c81353298c664ca43e35509887201b420f50e3837e438a320c5b50dfe1902a83c3a11dd154161d581eb0d7a4204a81c53b0f2154060fd8228a26f164c89b548589aa52128b5c23322d553fe2fb86d729fb0c8435441dd83ba152287ac59901ba52cc42887690fd243d2a68c67509aa1af4672882d299f07548439199292314dc37a540f8b3a503aa33c3db1dd14c1e26d85c08dc711b48b986e29b233644983526183164982918c59929a10e0636183808f6307f4a4847a7a8ce0f2a35ac52b246109de1d483c882e31b0c1d381f71ba21c742cc87b11eb605c419b94fb0d46211c3d394b304ee180c35a51cba39617daa48c3b920254d0609691df89d6524284cd4dd102120d63dd88350eda421c29591de8f331e647ad8810a0b703bc07b802e8baf08ac84c82308b9f416c40d42638b9e175c13182669f4318cc9a046a18d421f3e28981050f9e1ad276cc333066e3b62772cefd06ce3b9218ec79320ae1e8418e4f39a99e09ea38fc2810e3e0a3275dc3b328393ace00e801501653a967598ea51e8e0cdc79c4eb39f423acc19a8eba9f430ce41998fa0a9f71a8c18d4cc78072331c04654f9817e173408787470f2d4b6e09692daa9ef0eac39550f38aaa43caa7ac15729e707e411450c98ca2166435e905521921fbaa0bc5971be63f7c0c083e9282e081287bc4f321ed04560e18233022a08a28e8c0a90b420fd418b84f7272610fc0d0831901da4742a78c67529b92ae62c385890b1a2ae2663ccc7049d31262cb859918914cce2c6933329df1e7c40985c0a9db16549434c6583d63192943c449098a194494385c0a61b08ec81b4149a61a052213ad3c305c2) (q (ReplayFast.packedGroup 6 0x15bc438d17721a521aea9783e70a164cac0fe85b9046608e491086d3077a495c2d085d7036e248c00d802d0052008c438886b0e5a3774446942b111d21c646f88850a964d3c438942b10e5237e41f818d0316237ca1588eea4430f9c285932b047254e290ec0f50cbe52fa8cbd197102543d63699257077a07f42fa802d22ee0ae4869c32b071142961d68216a123163488b50778ed244f2832c5c91d8529c62cc83e307ce1e7c83c820b14e21b82733c5a307c642b2264c4c91ccd23b611981c111d93bce8a290f09d2f497c5b94dcd8b3244f43b5885321292dd636283a912ab19d43be494387523bca478d3052422130a476c3bf253523ae119929a91ab134492a881522ce204c3f085870aa2103c22483eb2a2e51a2456cfe30b923c6a444c6c30b56112487a4399847650b21a9c085120508d6389892282e308d41aa81711201080e08386c5040508d64878dcd046a0d4c4448398840713541014889803600b445381ab123e134c43b88e907c647d429288888733373448f890f1b9a08d41a984d3073223c444388a71a8a22b21ccc90f06a6134c11a83e3263a0e6443988850b0e21ac0f8819524390e66487835309a637340b888a7073223ac6a288988733134c1f1931d11124634409879f1286223c0f8954d031a441406b88d511da0e6490b494389a6006c0168029004635143274889803600b401480230e5a35144774353846a37344878353114e250c4448959116207c4268919510261e7c10483e30302063429289529293063448b49438e1a0d4c0b88949046a05c44408dcd1286226484188130f3e2554383894492ab0f8c89e8181031a149449f435382e224048328b751d2e1bcc6e6890f0be217ac3418869114e006c01680290bd6008c4aa90430c9e046c26883031a8a0a341a988e892ab006c0168029004625525bace97075a07dc5ba877710be22cc4874e97846a21da4aac3b7117523361f1801b005a00a401188c9263a2332453ce97114e16642c98950846b243c11a881120ca13444aa925520ed255611a881112a935be4818d6f121541de2c59090846b373411a891ea0cb373448f4235921e05c448084d1046a419274bc58b1d2d08d684388b30cea0eb4a6e8103003600b40148023046a22ea832c17112021c344954dcd82e21dce38a89008a674344485445784764342101c77710be1dcc3f98675075a5314252417182e2115c388892282e3115c0b89043121e0d9400d802d0052008c101864f0b321c2c36186db0b6207dc1b285ab0a163734495859d0a66112448547998d861664701913d0dc200ec05e80e320ca342a22bc91f02e2006c01680290046115c45d4785875222ca22bc1710f0a1e644958457036e41dc81f88111ff22554848c58d2b291e661d3890f09a21e623c2c6c30b161e1482183a703ee42444955043803600b4014802311751e1622b81b7003600b4014802311760e9c3c24e978b1a161caca49559d2e243a0b8c17110ee232e2db81c1244114d60e0845682e3564c0b8890e8a670ea429a85330fbd22ce36286750df105c60e588b304220e9ca839575226a05c44a885b1039105c6aba90d302e24ecc4a948b3aa0e22cc4aa8ea1119642944a84ea187c6254c98e895a86df204484387ad03e20ea41b783710df21bdc05e86350d6e410a4a8c3e312a12556aa3892a916722cc465801b005a00a4011864f07c61664ab28fed122d232e9d989169167006c01680290046193c00d81cb005a14440d686c31fc2164428385f506ca17c436d86d90b5607c45b9818d0ec21e7c84387b91026112484188b32aca1b0c2db86db06ca142c485892b0b3a0ea437c8dcd0cda4b1c10e892b0cea3a82459c8b3118a232c0cb859d2b1525464aa931d12a156561f1801b005a00a4011872d263a22b2869c1f7074e434c84f876f0f3e0f8c4538b73227a3fb44a85593ab261c2ca83818d0b265592ac9c91707c61494385818107c642b42c29565803600b40148023123e55943275507803600b401480230c9d4ece1f18fdea143428489952f38d9a495a7f0c54f1fc1495e2db81fd24ad4b1e2d89220a53315346d0520383d6480c92040018e7e1d1c071800102194a2e2fe84290209215e20783eb10ad48ae841818b245547d62c5929924a5361609a8d84a2a742ac9b75143a81614ac8d9512da58e09ea876c25b04b2046c1db82faa13319d4a67508589a219d484c4ef38aa60f243dd87bf0f86421c86590ab251607425c1c23b2a5d2dfe33a914296f71c445b64b638316554a18cc443088a0fe418c47f9881e1fe2571c7571b952b86362877c94e7442485c4a718c9247d2537d5932789265e06e93c5203a08120d3c1a70a49265618383ce93271bec8424991834e42e24bdc1c104664312426c4d522a51b9684381d50cea1354979439d8e2a2d8c4268b612b320e74372897b1322167c9c185cb0982263c8a98b66932345d44c88599225e54ca4c8d17501fa26544c893830b962e0c2609152932345d42e2899692f745d427d912c8dcb0e748ba8a6f0dca44ec27d856b0b3e29cc33386512b2d1b964b3917514de2d841d584df094e29c427793b2873b29b4571898f073a2b8c8ba8b61061a03f45b083610cd6565437281fd2a0d0e768ba8ae301fa2d84acd84c109de25ec4c8866b073a03743728b7b038208a4115830d0cea) (ReplayFast.packedGroup 6 0x421c8b384310c5a2cfc04f916d074a0efc4598bf68b1f244c48b816902ce08e4966858f179917ae11d84f9270104265b4909317ee07ac2cc8913122e1b4c1dd922f0cda1a0433e867917d6134490381090b8226b45f18813103a03d43cf87c50bd62e4441285e3142d17c605d810b821643722f5c5d106da49622f1c3610b1f0f3c29ac309167d146657b8ae5099f152c83744c98b1a48aa253c4cf23a9104e0c691bc848b070447542358b464bca0a3c1472086091411a8900848b1c5420942358826243c122892b0e22248c44b859904690f7626a84a6846b0eac33a86bd0df2216483c94b3109a453c32488691e56242a10bc1eb042d05c626a91e0828f051c48f8171276608d448785f10bd61c2c341892b10d219d400d8237005a06b426a906510ee252444b435387ba0f3a0b8c4c9046a05c4385892a82e305c447e86f310d21c4448785f10bd6430c3418923061a006c01194d1121645d405886751b6e0d4c43b44c98ee6104e0a3891e846b051c0b8890f046a132428c84130e2254bc49885338b2a453a209c51902e2051c2094519828e1462264c4c90a3308ec48f44c98a66104ea97892e87bb49cc3df4235846a09160a3870b123d08d60a3817112b22e0c4994147848a051c11a83dd121623bc0fe890f098a16242248211026216e4495870721761b4c2fa866d24ae238ca3485570b4e17042888811102607543f092a7241a119c2368413017600fc08687450f9a0fc42ff869887bb05c447e8245028e08d4485890f099225ec1dc811b10ee225c28c83dd27b113261d284c50b120f8c4bd811b10ee225c8c688130f3e146426485630d7a4244491931d122d146633688d887bb13142c4852b0a6e16f49089198846b0914485817111fa051c11a890f098a410c09883e307ca1c3438394b70cda248c1ee9469021224d4054844087bb13142c4813107c60f942e09469102220540ea90cb241a14e42948109110224d4220807b03a5042632884c50aae1a6422485890b82204c3f084670bfe4a1c01f881103aa48342088529254e042483c879f0d3651a42d583090c5e209c39d87cb01be0fc40f5858f1b42449c36e86bf0f9d08d64879043046a13142c485c110222404a61892a846b24ac48783af0469051e122814707b913262c484491e42533c37a88110a5616f21eec90f10d216e41f183e50a020f7436d84c9020e231446688d5087a230a264c3dd0a3216e42808023005204bc487886909a617c42f587070d063a2c33a88d1129e092426443dd8a3216e42808023005204bc487886909a605c42f885e30cc20f74a9c85351d12134c39691e90dfa0e949f7472d918a1944467453589a6041c46288cf118252dc186866d0aae339228cc5b90a02008c014812f121e21a42f885eb0e261c343418519020e231446883af119d14662f185f10cc2134c7448e8b0d1239f21eec5e30be219844968931117a041c3288e88828f091448783dd11de07f428c81470e26256c4a684490b124c5c35d927f16d9051e12288ef07ba243c43484d30b720f8c1f28535127a25142c4931d127e22642a580dd0b7a204c40e87e10ea24fcc67e8935088201ec0a3810307721b96abb93848a6b091428c88ef121e21a42dc801b0be200a42f5853501f6140434186e51216134c3d8872d01ba2232396c6751ca91b9600d802901f6134c2dc894f11620c3406e911f1c42040c1dc95768a6b09141ee89228a3323bc1ee890f0b720f8c1f287070a6a42ec280894d110e19b42a988f1087a252a1eec8ef0db6178c2f886610b721404487886909a60f7478888dd0a3243d438b4519871a3c021eec3dd0b7214042c5890f10d2134c00d85f1005217ac28c870d0d0603ec3728883129e463433a881129ba395409a8f908dcb162c1d7928701ba22c228cc3dd0b7209321eec6db0b7214d486d8716875f16249b34245848a21ac4344245848a243c47783af07ba24ac33a86fc87bb16e436988a7240d0ebe01180291196006c01688ba848b21dc122890f09a616e400d802d111e06b443580230162140c00d802d0052008c481864f122e02140c68da4848b154c48784d30b7223bc122872d114e16f440990251022421c435824d0e1a0f0c44783e70a164cac108817112561b9449186750aa60f7400d802d0052008c35e91e5262e1ae435b864f10c2245c1d7844b0a321abc984472d848a23bc2a9890f09a616e400d802d0052008c453888f0b7a2054865872d1292193a396c3e307ca43140db81cf00f61102122c86b0b72243c00d802d0052008c097888f048a06b4396888b1192063465581c88e5b154c26985b9114e16f4408903f07c6006c01680290046041c0dd924d1cca39740f5872d0a2639aa477c17111f921ae0b8886b11f921c6316913e90d7006c01680290046193c4358871121e23bc49583e3124608d433a931d1202264c48b48ef90d616e44538871121e17c42f586831256424c48084d10766170440892050206236618082b911b121ae435904290e321ac00d802d0052008c43888ba91bf0e3caab488f87c622162d090ac90e716842904871803600b401480230c9e21ac2da81c903d616e4453890f0e0e13442e0881310220754a5b866d07761b4c43945f585720eec36985b507ce17d4285802d10e2160a439c45b0bea00b44918d6f26e223642af82b914e2))))) (q (q (q (ReplayFast.packedGroup 6 0x182c13387890ef11e561a48c688f134184158472591821c943ca82b084fb035c2b483e90aee125c2848c79125a316a05bc0b719e609f40258d230aee1434284850f0ad2240c6928789190a34c44918349055632c49e185131a56125c2328bad066e0cac6904789816e33cc6918349016e33cc13e8d2305561e22481c0b719e6348c309890305a60d2492749038a1202dc679875504fa10ec9098d230aee15a424a82d506924672478c36120a109f605b8cf31a46347c694827d05aa240a13ecd2911e202dc6798d230692318c29f919d1a4a1104214890f04fa34c44858cb0921f349464285770ad234ac24b8b769217318c05b8cf31a460d248ce8d250852347c15185090a264a2c5a987c9054a243a478cd1f016e33cc6918349250a240a477c15527712376284850f28e51dfe21087548ea7012c284850f069a078c0d840b7816e237465840b7816e34c20cdc5c9255902de47780b703360554664419d809a37da0cdc0b7008234a4300833904ce1e043e888ef0336349408284251a4e0584664419b91de23c42bd85770a16143c026819d1a1209640358fd7235102de0208d290c020ce413380b71a4a066c684819d9a52187c14a88ef009a1de483a88f104be142468f8285192e0674204843b0d2e349a0cec5e50c1e238c16f419b91de0134154806b121602ba05bc8f1008234a4300833904ce1e043e8877f0ea61de483a88ef04be1434284850f0a26411c08289ad084202dc14782a91a12187c1428c97033a47bc0238c8501ba066c0b98d2106560cfc16d419d91de0aa412f884f199102de22d8509135a02dc75981cb033a03749558c8491bb23bc02488dc925f108405b48ef9a3e23bc69386971a5123be631892f11de34a2497cc631a520a7401b892f0f021cdc4758c970ef241d43468d2f05ee094468448ef91e2097c47782df0a1210842148d2508fe4fea497cfeb0c1634c2477c50911dd24b6289846516f9248e284850f0696078cac64039885200e2487d5811a11242e0f28cc891e334a468f8d2311e22db437689038d2634aa478c6db1a460f5c694829f165e0d641d148ef884210a42158d252446349a475c05f027202320d9c04f0365237646e8cc891c7011c285850f018650e246ec5090a1e077c0d648d991b2137c26d89c891b3271c2738c3e896316cc29f84b10b052356a4a850491a3108492348cf82f206b2466d4890b85232e1ac8328906b0eac41a47cf877a338201cc03929c51eae26e87aa808b01143e7408b8066022a209c54b082523262cc94b2894f155425348c58a9e55b2461c2cb2091230619b9364917b01ec6c748bb82a654aa082c609020922c62c68c48914f0b5c65d464781a6191a44cc5a12035223626a92088a5f16ac29745918b22494a445c55128d9221e2a9913291070eac9ae434f869e01540d5484f83ca0ab22afc597109e15842af943d2529213e2cb80dd08da47cc3f28563109e1b82440c3a72ae121ae186909d079614b4a4f486983ee162ca374861838202748b648279416063453e47cf8c1a492412747738b424ea2396c72d0ee63cc414c8f508ee70a541488f8c8e5b3d8c7ac829f1e511c6e2db85830a8208aa352cf190beb17d4344868d1e2d17d677886851ddd1576032933704c1112e82890ac84ef108420f41098b1a3192031c70717ea1c2c5f9870d179a018c5df8277135a45ac57b8109151109de3868bcd0e0e2fd43858bf30b1649e4060c81d0f8a178a031ca89000316340f880630aba26b40008af7074e49443b68bf701820f2c4088813207e1e7ca1994a68003018c2ae89ad0b1a00045fb844b17d6134c13b85c0889716340008bf70d8a0ea4a9e812d00c615744d681f1252a2f8c80a8bd9263209de40e87c504ed018e8418811207e427c57b858d10261e7c88381f10416428c0c1806317ee00063838bf50002112c0408bea8abb285c0f8858d0aba2bdc2c7c3a728a903062c680c10b8115768ae88ed17ed00065b4858b135a046c489891700022f341db823929d24a748008a17036e071c7eb816302d201ec2608ff2800326b408d8913122e00043e190ab26de502c2608553142e08cca734001935a000413b8bf68a7b1eb43cf9079093b0dc4949879880032da454483bf048a285c841881320f21c345e6858d0f3e07c410580d7103a1f1408d900102364a4c0008be30b1e115415d90228897163426985c106df20743e290f08183139c26884db135a2faca578be281031a04a924001898216342e081f110261e7c10590a320f235140c1800117d613b45f1929317ea1afc031c6c506dd0006260858d0b82204c3cf90a3030635140f8820b007613042e08811210e1e145fb881320f21cb426085c1102240fc84f8af702362e442a980d703aa1eb440a81311222245422d84f70bea2f640b180010e36020498080bb01c61cf4008806300be3fca040c49d089a3674071808120a5000620785a926e212942af855d0182112c00080e30f2e1e9439e82b500220dcc031831b0d4a14f2396cbe325261c1c5fa471b8466285c544823b17e613048ca88130f3e16348518183066241e440887ad16d20e6c5fa86c30dc2467c30186c303e204c4949879906e61a8c38d94fa8d7f1c1c5fb45f595120584a978bbf1226245ca7a8a1700f613b45f584f717b2103c27c8bf30aa213048ca8811102a) (ReplayFast.packedGroup 6 0x1b1c11b823317f226c41eac58d29950f4e36986c717850e7636986c7178616041b486c7073a0f44380822a87a306dc0e0910d14350e76363870b17f10da63638a8c8693143ca8c428586c22dec1429483069229b442a959886930d841429483165e2b740e0823721862d7c3858b6f073a2dec31684e506922d942ce85cb09d62d9c9218b7e869319449b99292856307c4444428586c22cbc5bd86db131e0904991839d16ca199c31686511e2d09f634488c884bf0ee490d419b8d8a0ea406fc3c921021ad43e1406b844e0564124401181be00446be80df1af100460cd806b002202dc167825e833701ac0cd8011016e0d6413e8b2e84c710ec8e7425f86b22cba0cdc2630692037c00880b70a7e066c12f4263869201ac06f8011016e2cbc165825f9af2357a129ccbf1afe144c6b8419ba5c60a12035c06b04be01ac14c826280d701ac0cd8d1901be1a2468d419b833601ac06f8011016e14fc3148284833701ac677829f1a2901ae03582b1033600ec06f833106d20a7c19f8d4b04a64d6c6bd43699a0a1a3468042b180d633e414f8d5c85070a0c14f829d18e90a0e62e82a31a0109f6286850f05723722035c28f00d64d5c00880b700d60a14147828318d231fc163905904fa31ba142c25b0a1a142c31f86110bed01ae03582838546098e1a48d5c80d71e542ee828f002202dc12d850b0a1e012c035936b04f1066e0cd8349196d066e656829f1979037e00880b704c6037c656819b05220a120cdc011016e098c0cd80df195a0a0c647833104c21de483a9339050b0bac657428380220bc405b40df802202dc17880de84970a648c740df84c6066c00880b701be092c198833f05d63474686936d19dd037e131819b01be097e148872481bf0cc406f825f19f2157464d425f8662097c2ae8d0084bf0cfc198825e81bf0cc430f8283067e037c12fcc931932329c9ad826081bf037c30f82850f0e1dec70b8cf704be341a141ccf919360984638828484c70d241a08011016e0cc417882eb04c5099e14c93f7231d098e6a18d63196e357464d8d0f04bf05cc14c918f20be53ea125c2eb1a1d02fe1c78b608023004419f8011049602fa129d42704a6099a125c011067e004412f82af066215ec2bc824b0f26415c9968291290e0e1417a8d0e8497004405e850d0a1e098a0cdc03d007632b206fc6010bfa341a05fc34119f1004612f8011196a350c01d80bd04961e0439f80bf107a039c06f8ccf1932116c09881430336352205fc03b017a092c3c0873f0a1214fc05f82831a92050c071845b08c635346fb93fb009a110a141c0bf199e02f41a4833105060ac431c860f263e0e6c33242b199ee4ca46a6428399ee00ec05e82af01ae116c23f82df1a9a1f1c3c083d90e7e2d8418680e2817f0d2467b803b0662351c30682670ef21e043e887371aa20f7c667803b0a12144c82380dd08c226b46a4816102b2319c64c829d017e060c0454263ab0a0ac212fc25f002202f4198803b04c60d0419f8d6119f2358c99e860b18e5098e05e8d4f1a864cf43c9905704970cc41a48cf70496354212fc011017a0cc465a8cc1267a0d043c98cad1986415c678424b8c16099a008c0bd0662098c1b3824b007a004465c8cc30c16099c3bc9061267a330417a8caf05220a0c17c8c8e8023092c01e80bd0662004499e879320ae0984133829f04a7182c6bd401182e6092c01e826306ce02f412983310c2e00446b08d6b1a360f44148932d05061de46529061264a17646748809044e018463e81e502aa090a008c36706d20d94310803d0c6a05cc12f82af01ae0f5468782db1aa633541e9801087ab00f405e8331265a1de4830817304a612649a193250bb2202403086a3193a336463583d503ca05546b391f70d2e3592351c3d105f232446518ca10e061bb438b85c90d2e327a31ac2910933126468846218c420a7c1488d148c4305cc198932d05061de43af94fb1a39185e0b9824b007a098c1b383310c42185c6b6462184960bd40b9803d0662360430bc60b1a06099a24cc2f919290c769a38792856f089c123424b817a092c15b831d0c6a4cf43c987970e7e02f4157825301ae14241a482a5196e358c01d81730932355c909905908b60b84071847f0286356a24cc6a307be1824393904b0c2e126218ec26306ce0d246a982f51ac10ade125826306ce0cc46568d070d4633ec0b980bd05ea34149ac933c8497098c1b380bd055e0c746778cf9195a33ec1e88d070e8a341499e87930f2e1c8c3a3862118ba33140f282b705fe0554125868f0b9233fa3a2c6a302e60d9c67d833126b21d1215bc211044e0adc6494745a64a17643c487871a020a648c787448f1300ec05e82530fce01943a2c2f919251c9614c8d00863b098c1b3836906ca0d2465b8d5302e60c741e98cd4863b0d24687803b017a0abc18e866d267a1e4c39186210f2a335402582ab03ca23bc17f431d9aa6095c15780d70a1a142c6b0801104e20b8431c85f71aba185c14c8703017a0f0417c8211193604d482040119ac2354c05e825316c21c0c1e082f90422326c09a8065079204343dd8745210e004437c88e4856f04d4032810c84c702f413182b7069232dc3928d62856f32b41588d070f261e844604263817a0cc412f803d04c605cc3c4426384c60c7415b4789817a0cc4656803d1986)) (q (ReplayFast.packedGroup 6 0x24d61c9893490d74184a66406397c6042c64a8bcd10d6018c5fb909317e921ae383886b135a48745b4486ba97607ac4354c9586be042a649c79f20f2082c37080d7276117464a4943f0ba2197432b9258991f03dca274c85a2a62142594c4d129b91f4632b82bd05c10fce40994c882171f441f98a1706aa2efc2dc8bf502161c5c6358b6882172a2484188130f3e2f342c58911122a154c57b9567037607ac8e1917117ee2ca410580bb0312060c36987050d022fac903810a98ff03b48a64b29874a0eec5944c7d81ea0db499a92b498f3151c8ed4c7389020b92594d135165131ae1c782b910350fce5448a170fa2163484188130f3e41e45fa8b91177e0fcc412818b0ac6081437080d70c922da4443c38d25691f465f187d1177e0e4449a8b688fa32a243898a1707e7420c40a90cb10261e7c2c685b9179a2e440c592772a42221c10481b7074a2bdc0f485d6837343c43e0874f0f7e432c186808518d643cc0e6814d0fa218ac0dc81bd03120fca0b9c1f1070216648cf913d1c0644940b9463183760eac35e91310d5a1ac43dd87bd0f7e42043c8903f0df641e4865852b0d7207cc0fa94a32966074c899863100be00d42ed4c718aa6422ca054b71879642043df853b0a562dc2637d3eb24164062635c08520120f3a634c2e505b6511c9e04c678cea1af42ca86510892533c3f1941898cb0eb44594c638aaa02244384c5d846e07040f347018b3a440a353c5b706560c9ca5886a72ab500ae0158a048c431c0431089d898b705ac023816898932ae42df4c3f83c642da5d6d36905f52dfe72d83371c892df6366838696ef15ac2b780d496a710a414d44b787ca0f9c25b814695cf0c7c46d4a718b564f8251fd2192055282e26c83eb08d527262d18520932706540c58a3e92b708fc4be4959875a531a4a7c049035525360a281391c1d252e34186a4929319f4a5b414989ce05247fa49458b3a172a49fc025262924f61bf92a1070924d636689338b4a523a498c05527ae178413d490b92162d0a496c6cd07224772491c4f70cbe124a485c90b15a9243e2c5929309b6489a485c90b14b62d0459b91570e1a2d12485cb410b162cdc2c78b389207101c29248ef89be19443ca40f38afe15bc07984ed023a1244026816491cb1b4c1c4407f840a08240e6803303de07b4041807f21b923062cc84df01ba19443ca929490d316348ad8ff88cb3196424b458f83ee163a424c599236120867ef91811be520260ca91370fcf408494147d18aaa459c86591fb085d0c5630082a11fd50a6e14d83148f8f169424a431580660c523d0c5a122051e7630882d50f391e5e2c694ef04091e562b0856322e611b23c4c1f1243d1d7e27991c88e8b3b9477b473f84b2096c17e46a38e1a0662332c01323d518d607a8494899f139c267460b89b6364494944cf8b321704285881283331c2c35186350c1619940f881990d762f3c2678bcd0b32142c40985c10b76136c5e390b517911c9628592b08e0306540c58a2e8d6b00548eb46a383322e22332c1990e1a1b4c5db463583321c345404621831e2a92305c70d0c1518662c692b10f3e441c5e14617a03a0da2305c1990d8e2f422ecc1f10b2e14bc3b0910687a3163498543698b1a20820ccc6c706d22e540cc83d10b021c048c5823704660da44cc8b9306de162c93c41998da60da40cc87010da60da436383c3073e1bfc7d985d90c162b9436986bb170e2e4c43490b10d1e1a2481f88cd0a5a4902305c36914ed176636983690d8e0f0c1cf86ff1f661aec9cc8a770b321a1c347939b0dc10f4638586d306d22e1c5c98a771406420c0f888130f3e42442858b90833318649fe8ae682e705cc01d819929f50da636386d307860e7c1b483d088c702540f343d38c46107a1b4c36908c61aec1e985d90e16185c2cc86210ed6214c2c8860a8c4307c489b9107142d17661e9836908c61aec38586170c16118c35d836907a61c2c30b81950bb1185e54588411511182e0008bf28bb3018c2c892b910a241dc54543d38d8e1b4c1e1839f06d21b3c19483a508c60f4c2c0856d216e1c2c30b86210bb207040f0822a8bb30e94305856d215a0f8c85b85d90c26078494046218ada42dc1e1858125d227a40ba85d68c2f15b438590b707860da42c081cb25d205d42eb8a4724c22be2305c893116e246c040824503e22434433850b102653822ecc6cf0afa291c57c90970b3207c428588130b8216ec26084d115e248b457a455d838208dc1154499909243c2231c6d306d20e941e98aed08c6283435d84991fc22efa24cc70b0ada0f0c1b4846325d242dc0ba955888c71b4c2c086bb0ada07041158237178221045df83d983c242da1e9c6d3074e29fc0f5836907b228342318bb925322efc24c83d28a1716642b6879f28b512662b685512816204c3cf881922e1118e36983a711f223f436786d10d7615e42b68463178221045df93930a3e425c2fb84170fea18a40e181bf05124c849a2938928022ef43e184d122a5118e0f58599074e1b4c2b6913b270e43c43de879f226e082440c8bbe87b31b4c1d38a7f2b0e154c1e9c70b17810da636386d307a650241b443d38da61b1c1e1839f07a31bfc3808faf1f661a347bc43698d8e0da457d439d8c220ab21b4c3bf073a0da4363858107a60f643858bf9078616e41e885d687b3) (ReplayFast.packedGroup 6 0x28642c994cb12bd0c6e071831b089a145c841925d10261e7c6724517978255d457c444da96e1a04336844d2106497440e87c521e225f2226c18d0b262be40f58bed135e104ea4290e086370c6c5b9879f1026420c3de90f1135d0c6e1e1824d077e4aec040870704221bcc18d86d30826113218dc3bf0e0e0f0c12685b50a221c1418d85d1089b06342c98bc31782420c409879f20f2449c370865117750c6e1e1824d077e4aec04087070422063437985110636104e22d844d08422f0c5e0841309ce13444db4413831a164c5e0841323761e5c357803f07de1f244d187b307623262226c503089a06341e1824d0a223a6c0d68049100e0012226d43b181650ec2668c1086370efc3828081028e4aec38383c303fa4b0ca8d82f12432206c4728031067e06bc1d18e9301ee3a8c70987a306c61e4c74e828f04d6415c2fe8feb1d21038e38585190a2e186c30487070102286c2a585930b7e204c83c879f10221eb42d481310a0e4d3c07181870326283450a81f1121e49d43cc86c328260dcc3dc86ab063611343d240e38a96164c2df881320f240943cf881103aa04c441490a32296081410491270d561abc43c887b144a0fa406b803f0ac207bc37086490ca2192c51180e309261cf427b904b16562882304d0bb077a1b4c0fe951b0e0e0f0c08d80811292175c33c9001028e071c30481950d822824a7e85f716da200e7eb836c8d8318240ca80810a96164c2df8813142a280c2688aeb164a284a304c081217619b43838a1b1052152c2c985bf102640948a5860920f21e7c40881d502624ae4893820504121b8406b803f0ac207bc324865101c61cf43e683ef26e227fc4018a068c37146428b8a188ba307f47fd822d0a8212ca208c8570892131c32885ab0a0e1d843b3876b03aa1f944198853093e119c34d869927221b8429484110bfe0c2430d86ab0d81145e2e885172106204c3cf8b7318921c1c5e14c498826164c8418813204a231430483e9031a1e7c5b988f711f641e440881d502621aac8939091040a1b842b081ef01ae00fc32486510c962eec07184930e7a13b427b904b177a2ee4595c67326e1145e28b870717f1145e2c985070102145c5e082b117d9145e2a7934f0b2602045e08b9317ca2fb45b985170d861d943b583e922ce214c3708b6b0c9203d424984c109ee2f6c63189eb86b22d022e8c5d1077a07f41e185d7036e49c22e8c70717f227ac2e847f1823a433a2e8c6d3077a42ec2a7934f0cda07f4a8d818d0786164c040814717ca33040a38b9317da2f6c266840f165608242b0849f0ba21fc2595c4cd0eca17468b38c63168217445b549eb8e0e2fe438383bd0a9e14449a78b9313d6150422d85a701024e8c1c78b6a93d707f41e185d68c3b133463144b38b4e12ca28cc7070e16187428c89e913d6286492d8a0293d707ac0988a190a96532440888130f5a1e7c83c8a1b14262bac4f58a0c95d721d443b894913f64ddc1c78c7c93d70e9c361849c8c5f551410445198e162c1c0c6854f0a2227ac317908310261e7c893851915f527ae0c6859315f2420c409879f20f22dcc5768afb224e081437080d715ba1924401c38f256918be595934f15d5187638389eb0c3a1c2c57c461d93d6312230dc62f0c3618744014ce596e62bb2624cb070e162862583c1eb0b26153c0c690a093d727ac288845b0a96312440a90cb1022075458384c519ca33a4a5c920d0a7243ba674c51108b6152c62488130f3e27d43288b2519e53396288845b0a963124409879f28f6286c288845b0a963124409879f22e22c9683c87e10ca22c92583c4db160d2c966779390960f144422d854b1892204c3cf94b70d022c1c4f98cf716492c1e288845b0a963124409879f28f628524f5c51108b6152c62488130f3e20442c98ce5098a11244f58b7319d24d5450d49eb8a22116c2a58c4910261e7c67889eb160e33de0c6865119e7449c4664cf18a22116c2a58c4910261e7c0f590910a22116c2a58c49102641e43f0879f144e19449c8917119df144c8c84ce58a22116c2a58c4910261e7c2c98ce516e6163c674c90f13e93396288845b0a963124409879f19ca2894a3d8b0499cb144422d854b1892204c812937d19c3164c5068bb907d62312094d245025200ba66cc0a102cd333e1de86e499933a542e48eae998b04b496c900c998313dc0fe85d70216151ca9691b4997b2efc0008bf2997731345e641738f5e05ca65cc4e5037132d697f82dc989b0d7c626437581520dd200ec0130039313638a8c4d151132b69d08500989b1c4c5fa8cb5189a07f46568be3253e26b42afc65109be157a626ca1717e6420c409879f06aa2bdc0f58bf5104a2e42621c4d9098e310c9be8c4c996b2efc50b8bf3195a32d43898bf4996b154c3058be28407080c6ec4cad8e2a32b2658c57d0afe49fa657c68b1efd1d2e102874b029932b622d8bf300c62a22655c0a92821329e1d48c70993b163493c406380c632740004ca58ada15f42484ca3a2b230da64ec35f1939328680e85ba993b327400080628f4b52943d24c9d80c60d5464e4c9f9022204c3d6879f02e741e40b9400180022f3264eca1707a22e42031c0631511326618690f924f1018e0318bbe992b1ec4335410b81da115410081132951018e0858c9500c62bdc5e6897b07aa26b264bc7b116d1))) (q (q (ReplayFast.packedGroup 6 0xa1603e89b700fe281c142835b21820c3442a86bd0b262b943598498850b164c14290c112fa0eac4248998850b43045118309050a2622511c85512f90a16142838f057209a416d80d72a6625f2503c07d136e01fc07189b30762430457e81eb172e562443c92990a5a1dbc3de8bdf249a50045f8923716890ec61ad807d80fa286c03f807d136e26c40c6830d0a2206f45a18359035e2e541a9d555199106f6041912121e101f64db807f00fa0ec4186885520d614440de89e914260d4c4fd8a07035e280c0ca8cc8940f0e3c9c749d181de03dc8da921a86a7139426a8a1124de28520dec30d10aa1af40c68fe1037a0d4c460cae50f6b0d6456a435386a60c340c681bd0d7a3f8483587b5171a1ede1ac8b3c86a70c3442a835315b91ed635e8fe1031a0c3428887b5035e332427284d5171649bc5c747b587720634186838f283a0d0c3da8e990b923ae43458eb685c716741718497092a13d43aa4353861a0ee41a987b5036e19d48ed812d16cd0ec635e859312be0634a7b8fe112fa26644c7838f134215f446089a907621eda460c651229e52cc4d58851025a1ffc8069283134d1ede2c9818d29ee25f41dc87270f6b0f3c1a987bb0a76421c8f247278cda19d44d584eb25b50ec61848359131101f64db807f01c6164c4d9830d13a201f41e587bd0f3e409483c88c110f22e5c50e8b6f17d20e3c0c688c50b3a449c10283e90dc2035c32484970afa268203ec9d104220c341b280e30b2628744948925076206342a787b50f6e415c03e8a07037b020caa9407d8e5e1dac104820503de07b406d8727037a01f40e74a078a9e4d3c5cb830d0b2620044628b4516de093c1c782691e5d21e60ca887893eb0ea45c349a183fa0ee493e498d825a54da413c195104d1fe63de94208f33263457e407f81c601fc3cc89b7134209041e189f5264643dc3fc8bc303e21b145f78be7164a1e123fcc35b03820d8487b82412646312c6288b57176a131c08d82290ade44ec622862d0ff12686071807f0f3226dc4d08241078627d61e088a31dfa0d6c1cf49a193ea164c87b8a2307522124991835b134127d612090f72646164c28383c313ea07c45f4888917e127d61ad839f173a1acc7844799940e1e6403f8aeb160e289c0f883a9146e27d47ad907c946f1b1487b823b147643443c28b25146d2c1e503954700fe1e645038bc315d72bac5834b2594e22162583c5932a0a27a487b823b21a2284c8a78a1495d704c45048593031a53dc512caed144743dc11d8bbd21a2453c5dd4a0781c62ff403f8a070f31288627c9414940f038c50e80e30b26141c5838afd21ee08ec8688be905632f141588bf08f3301fc503879917f23fe4409879f14362dcc5e1449d8d7a07c41d4849c94131af450447998d7a04c45108a191ff2204440987ad0f3e41e44648a0d0ca21e640f890d494431af40988c49178228265b983a90ec21dac29e827da10e214c13e86f8940f038c03f8bfd143a31245fd49a1971a453c5c748498b261acc7f7926280ff01fc07189b717fa21249918be704822e0c57d81eb06b62e5489b88090ec22f74a61837517dd212607189b700fe2ff450d818d0b262e0ca7b8afa80ff26dc0718b8300fe0654359934f109214ac2a687bd10b2268435e8dd10dea2bc433a940115ea470456a49a18d664d3c2a78a1d26462bf40f5913717d21dac429939080ff26dc4d0950500fe2e0c1ad8ae480ff164c03f83ab10aa54cca63830901ae280c4fc88df13f501fe5c18ae51706164c45a89e9117206341ac8ad506120f3c56e87bd0f7e0e3c3cf902521963ba410288c500fe11849c649a1936e038c5038b9713420e3c14249a184820d5c4d08ee8940f2e0c4e8c0e315fa038c5838a1c936f038c48e4803857207f408d897b0772246480082fb070a0c040e388030c4a1b5a4d0c309168926364c6925d143926369ef94c7148124761e18716923307f41dc85d690f7517c9cb48798d66212242bc65d266901c603893aa905313ac8bd48078c1e11123fec3c32a223ba23d9c3bf01024aec0a38a3e8f530efc18046c1877a07f41c4460988ea12142c145bf803e06fc3fe40e38e16038a208c681028e425a18dc593299506664be925b1331038e0cc841101c6182418d433b83e244dc4cc431b8e0e152c2c985bf103a1f141b094cb280226349a7898683331044071860903320c6c383833a863726bca5b86810cda2be40f58b9306362fb20ccc70703320cee5fc8bc1172606543598dcc83330f0c0cc83bf0e0a020438385b503fa1b94178838906c21ecc18881030cda0704a588549081a0f3c3dd87bd03aa1ea419d89d1100e313a19dc6c106762ec4403c4d509490cee0ca86b306751b064c586c113411ece1b0830d0612262a3d2c57b04511e4e2b782288c374b545f245d1a26e2e4a208c5d10b2610442a5911b0b7d10462e880e30c361c1c0988bf90822146e5e083a70a7910460f5891d1232164ca5b866d0d022fb41ad8b93032a4d3c3599137253214b43b28bdb08221fec0548be50a3613dc1f484448a7b1b0c0f883cb0f7614f43de46c1832a1acca0088490f79186e4768af88ba31744071460986b6038a2e8c707061223b41ad85d106c22d0492d8b308ba32be428ccae515f6145e0ca92b881c71c2c071444d861a257a18dd137290a1d82071c31b01c6) (ReplayFast.packedGroup 6 0x8b608d85a1077e40042db83c30bae08b40e392e90b42142444c866307860e84a578147217206a4437857d0da21b3c37f827890df1684284858308aa21bc88448c180fa230447083458b42046c1df9001140e16040fd92e9077e1c1444c850901ea52bc0a3811b0b6e42e44c489b7110a096c0e390970a921aa40368345068e059c23f82e4940f52bc0a383bf02360f0c2eb81c7140e1c1439f83010d460aec5394a07877e0f0c2eb81c70236168428490010b6e1bfc2c1845525d226dea5781472172262412d910891c301f442448c1909223042c6908310261e7c47081e92a9d238608d88c12106204c3cf858d0b42226428483c307420efc80094af028e16dc2eb822d0cc6071c47085a10a1252bc0a386ff0b06115497490b90302442485188f8918323042d0811b077e40042c081fb0e0a19e416292e9131314241df94af130f046c85c81a9216a0bec0a385b704b246d439448c18b42226428483c30742046c1df9001295e051c2db85d7045a198c0e388c111c31c142be86d10d9e1a8c85c81a904f31cfc1818c7f0bee1254144816104f24e5c7978f7f1ba60a8459748c18b42142437f858325d2115485c88e1221121261e18cbc8fe301f43f84663a0e2198a413c06314791fc61e187f10e2d20260318c548fe30f0c48c85470fe2051c0e281c70772042c0fe845b0da6546c01787fd1007018c5f947fd88022212390c3e90e411e4e3c985ca8fcf421c8d947a7871e19c23ccc147259d1d362d592248e43111c24746dfaaba2462357c1992a6d19c608b92cf1fae09bc93d45d1a126559c50d428581ba0a1224cc3a917810ec60f887af27e2324a094c1c10b6e4914094874d005d0cee2bd8230863713742698be083330ee41c789a128961aec90c86e10c920662142c7e70409095659e81bd1351066615c838f04de0b72071c3b9283a0e3c12e880281b303d490b407f8c4640c203ec07d0e22066406c80e304aa01fc18d82850b263264451859319320ea41d28ff910261e7c0e08593170e065489b912703d215841189317025a2ef218dc285061a2f040f883a90ba20f2a142cbfb1ff2204c3cf872080ff09540cc80d900fa038c03f831b050a3fe4409879f0676164c64c83a50756404c57281e9226d0cee2c98c9907562b72142c30d05090c6e1e18361192901fe03f86de84ab0d6c0ccc07d0e2209540cc80d901c6164ca65830d0f320a1657c84991725095606c831b00fa03640cc828502620f0c126830d218a1ec40db82550a9627ec8a48b5884ab28642a7914917250666071807d01b2066412a859311463264071807d01b206641428255861a1e6419d8ff910261e7c2a585930f4e0e941d589e9212207a4809825486771e6450c8593031a53dc57c419980fa036409883c3049a066418d828581c619c4357419987221ec41ac87fc81b301f438880d901c606641d888091ff2204c3cf82850676268a142c0e31012209c7fc88130f3e0a14390cbc503e244dc5cb4285850a1c82413c245074a4232404c9af1012164c5e08bfb0e423d6c5c98761032a428a404c1c1048a08cc08d83a5045207a41e485d18f7a1e7c2e847a58752268a142c3ab21190666071807d01b20a141d887a5033226ba3d2c0e30dbe1c841d5908d03d62e4c24c913706121d845a08b6b298648745f68be5238220245ed472195f23fe440e87c528020d8456a46df95fa2e5c92d8bfa87630d6c06c428592f654dc081812d076226ca06cc07d0e22036403e80e3050a1abe2c98a19141a066c50e4285850a26bc74b89a2850b038c0c68593050a19c47fc88130f3e40945b9912704120814462856101ae0fa498b8bbd0d562eec67084f120991aae2d290b28ce3038c142954717810a165fd8e971789036603e80e301b109565ae8adc81b31c4406c825505090ec64d7908513550a1614283b10b2627a41d58a19106a0f2a227c3ab2add0ec62c9818d29ee153c2c98af91ff21e9c40983a50f3e42440f4831da0262b72142c7b113f60f0c48c81b70f62153c8a4866b06b22d6212ac30904aa0f0c1238285063a27a492d8a18863b27e41ac8a02850b164c288818d29ee230419881af15ba0e4c74c425587861ec448c81b713f649c45b540d98f3201fe3d88b6e80fb01fc03e825501c6164c28389b1061a2f0c0f88bfd0b5a0ea43628ae1286e0f2c337867501ba03643dd87ad0f721c841b8425580fa26dc142831d04aa0c3442a906b07620f865768bbb038208dc2ce940f0b962ef426092430f760f3a12ad06b061a1af42d685930a0e07c41d48ae10dbe50dc1e5866f0ce219d435586af01b21eec3d687b904aa0f8422743b18d7a28340c681bd1fc22cdc1ac8b86863b0c74142807d00fe0ec44d1474d8f4a542a1d8c3a9109214f4184835b06c2261a13ec6bd0ec21dac13e431d850a01f403f89a31412257a142c28500fa26dc07183b1061a164c45183cb0f761ef43d6879f20f221e45e281f10d861b7c1c08371214649d4370818701b20c7468543b187860ec411b836106b60e7c5e287890e9a065459a8baf22ea3c0c3168baa8e9b37343598b9687630f0c1d8839f104e14440d7830d1d590ec61ac8b45143a06340de428580fe038c4d9407d850a01f44db807f01c626c45fe83b121820c3457d8b9509330eac0ca956e87d7137c2a680870c5a0fac8dc874d0865)) (q (ReplayFast.packedGroup 6 0x2f92512c24d08be2f92511c1a1034a4862413c58d0b82204440981d511de1282262c4c5104e4aa2503ce212606030c07d804f0a4923be2848561088e142c2c1488fa062188c2a44861a20651fc36b471ba9c2134c93646bf87fa149222fc3bd1ff607f4369951b111e117a335c9cb09a249b42e0445f8b421c6c22a87fd23690ac635f828b935a2fd45f9859900c6038e06e88ef243d032606480e30e22115c5c1828b0476503487b821105610a2e03e80c901c6115c87b871105150ac61588bc317de2f9c5ee83a925de22ca158c5992a822892145cbe30b2e2fd48a78bea81c7032403e82b101c6117c33590d9263a06041f18057051616344fa8a07038208cc0d0908f11f2218401783a5022a0f248a28986940f43640c0828b13ea117c506428b940e436498e805707c614242db8a1903820d8411981a120a2423c48d8b41012a00bc407828b0e3d281e86c818108be148c50c8a0d13eb0ea42c686c52a7a428a335c2b108be19ac4fa858d140e28260cd8bc2940f16340e08233013a1af40b988fd11f245b406fc3a501bd27d65fc82330b3212641e487bd1f6224b63cf89868cd7286c1588a1908be05cc506449d941a286c0b9c6bd0b1a0ea464f953d228605cc42c445f8786254c22f90d9263a015c0fe86cd046a07041b08233022a0684847802f0ace0e4c335445f92a6436498e80570786168c11a86cd03fa046c1dc89192002546c0e3892d25d1038e03e80c901c60ac422f849d136f420c409879f0b1a261c0e583c3136e55a485349b7a1b206040db883e893b117c24e8993a106204c3cf858d136e062c10490a703d2264a4dbcb87194e2e524c9c1cb07860e944fa955d0bad127622f813106b2420c40e87c5102641e43cf88110f5a50045a1849d166d261e2b781e928b5117e158845f21b2060424c898888bf0ac4162cbf9093216b42cc86bd178207c41e487af21021eec3de81810a621ee43cf9079217249d4464845f17c9038e03e80c901c6072c15883c3130e264c2d182c521b1264e4c39083102641e40e583c302360ee448c9001036e071c93b8b9511ce23a4464864916b20ae47eb830105f60b7c1529368817308d41c880b8930f420c40e87c5102a432c2a982b106b20f0c0e58919036e0ee40e883cf030242dc8bb939681c701f406480e30562072c4c34989a8b21eba4c3c11b077240044a985a325d1254e379891c817307f428485b70d9a02e42d1931d0912402a071c91f0786038c5b542b187860ac465e47afa1020f2429d852b22451b7e3d7953e85630ac419f81fd045a285a19fc1cb07862fcc36f8b9085630f0c48b80e316d108b61198fb081930f0c11680c90e2243dc11d870b17d22e0c19f839f19a62ff42cb82b0867f08b4064870b067e22c611d859b281a43dc8c985dd0bbe511c341823b0d4918be284944720e50cfe064827980fa034e3858bf6819308b403e80c9067e1b6c7508bfb17ee43640c080d3046616347d8824503d20e9431740d381a643640c082791439034e86c85a307860b1405cc6cd03fa0e442b385b70b4607f428486cd0b06436498e8057072248540d19247017200bc069834316f9209e90885c08cc706849c5433f845a22c4064807d067e2fec4588be90cc61fc22ecc4db0bb217023f8ca1d17fa420c26d85d990261e7c3f0907907450cfe4048c5718aa136c32885c1102620743cf90790f8a1b84893833f1766264ca00836116a90cfe4048c55170a243c60989530786038a064c707019208b419f87f111da0efc0408827130e1764841855310261e7c3f0907910de186630c8b948bb31a8c3828bf90cda2e4c5f68bc1098e1b0c2ec498797ca2e341e88bba8fe323b43f88827943222c450984db0b82204c3cf87e120f20e8c50d47f181021fc44139083103a1f1440990790fc21e7c2a9886f118350041ac8b42904f420c40e87c528021eda3f8cbe517f222c43f887bd280227aa3f8c79f0fc241e41d19293098e3042064c33f045a1fc406443a38ca2209c37040c9a2d60f0c48c80c907460d8a40bc4b9028d0e8e36981fd077a546c85d8081028e071c08d9001102e0bac40d86c107460cac7eb93b516ee0b7c13591b4902f046c80082fb05720b0c96691b5055a46746e247f19162205c3f8486f89b619444668827a322449c1f48fec902f42ec336916b18d60d6441389fd16da194426d9397102e1702413d083103a1f14a008b2e8fe342ec3368c6b01022f941ac86d196da19449cb83cf0f8220cc9bd8b8087f70fec292433f845a238419f85a70786032685d86d3077a45ac0fe85b70236020433e8919200215042c186412746191c06483a30d820cac17d93b50e3e0a9416f433f878607f436985a722d616dc04089190a82160c9d18647067e1b02116c45704591b3e12c825b05f508b603e822d0cc623b422d8809046643640c082451f620e940f48bfb0b1a18ba331c3c3068b23b438b422d80fa08b41a2845b0e0e202486c90b50302198c5208a29146a163465090a28cc706045fd82798b1a420c409879f04f10d162d2845b0b6e0f0c38381fd0d9a202428490d9263a122490a82c5a5d205d448c422d8fe208b450e87f1045a01f422d880917f6163484188130f3e40b413cd0a3178908b622d807d1182209c1a2811b0b420efc80094af045a16040fd87050cf20b149748509130d) (q (ReplayFast.packedGroup 6 0x219c1dc825f24324b0c8da81491352453c4d585c925bd052616183b910ce07f422a80d513a2263a06fd0c1135a034c06f8be320d62fd206fcbf5135a052493780df035e285c1868b9103160d4a06fc1470b32244c5b480df06b2214c59f87c528010ac6275845103330ee40968c79097105264d6845b142e244448a8cb917b1034e86080d30e162872069c0d30332052438582b1176a0c340c583cf16c61ef4042879f188a081485a80dd18950ac638582b10b32038c5f442b18e1642d422d82b1061a554c0428bde8563062c47a88f319722eaa0ccc1490e1628746f98181037a0d645a241738b36147c1dc93b30a1207f438585b71be64ba497581750712331444786d7082e0c4c31441498e1626ca06fc38f03fa0ee44d082b9283a1aec2be831f0dc2274432482e28173032403e81490172037c0b98199109243640c089f5134643640c0899713ea16345dd831b074a32620ccc173109243640c089f5136e28320b9c6db12a226bc0b98849123643640d081a5178212640c086c503e20c3457083cb0cda19d43dd87bd17da1eb43cf8371252a08141578be501ae048c8aa802e82e7212486c81810932262450c40df81720524064807d033216345048849058a0ac40e581730d7a163418380df0637168447e88f90382163485b90b5034206945dc921b06d240744c342c58562072c16242b18562264c24e42b190920ac40e581a713220fa4162830711c22f9a183c66b02e62eea162c9a302e626c2158c8490786093415882c5178607c44fa8a6f030242e45f342c58b1a19ac0cd88f9141a23f45dd8c7121720e940d481a3147d0ac64d8895f0f4a31c211ac18b1311066605c807d029221240cc835b07860e7c24c8bc117f21b142cc8b6b076254fa0ccc2c5143102e603e81990d9a02e40e08c97046a43640d081a507a902e61e18c97046a436498e80b900321ad402b87508333032403e814903320ac419f831b136226342c68bef09a6170440e87c5079e0c1c1efc36116850c6e2c683b9131a54dc08183df09960c6c4868907098a19b439f431baa6e26340a38a2306364dbc40e87c5079e0c1c29283e911c20d8459e44cbaa6e040c4c684cb09ba2432265c98d028e54dc51190b887bf54dc081898d024e0ee40e0858d0a1216dc43383df135626a4262866d131e0d849ed93aa87bf1684a9b8103131a051c0e0850903fa16dc51189ab062e15244d3840d0996209a158c14900fa032419f819907be0f0c1268a1b124226c448c81b7056213fe93b8b9487bf03241e1814900fa0cfc1dc8919036e0f7c12e887524ee239c1fed41d11ad0f7e064807d0292066419f83c3049a24640db83df270a04b40a3810307724aec09081fd236a00c415883fd24ee285426ec4d329c2481440843fd8d7a280c5c785532106134c4668811102607543f0907916b245bc15c860325d215b42d08389171a0cac98793f30d42265a158d385025a051c08181270242163415883592212520c85c831b225e54c21efd385025a051c433895f24ee2664158898e867f066419f891b2a6e040c4c68147135e288c5f6836116820c1c1e787c10e9e44749ff43d583fa0ee451d433f83320f0c12689af123e2fe448d8a190b320cfc5c9818b2aaa26241d286e51ff64aec0968121020606dc8da83d516c61fb403d8bdb07fa4b021eac3c3049a0c1c5a08bed020628645c9818b25d216845f280dd040a281c3b0876709fe07543f280a518dd0cfe1e1824d1236247c5b582b187724e14090812722ee550a0ccc9ad03322fcc2c6806301ba13749e28811102607543f0907905622384537899707be010c2b081ef03da11b4302806317ea24445c8916f0c9a2634a9b86ad17d6040c95493eb0cee51da158c9ad03322fcc03193c5102641e42c6928916d2245c3578bf4833326b41e1824d17e6163403193c5102641e448b8a1717ea31c419f8b69074a4e1495d81988293032403e814905620f5438387fd263a0fa44d988e10c2e2f123fec70717f50f564d687071012315460981f114dd0ac60a480c905620f543fe89b312ae07c4537861797d2163485c90b503022f7c30b90a292af052415883d51789238606e8ff727891ff60a482b117f60f5606488e10b1a0f541ad86a329960efc382835b134626c4433890f148226a21eac3c3049a0f544d189b110ce243c3d987fd1351238606488e112ae0d6c35183bf0e0a246c51b8be5148342e444c90a9147b42f42084957878609344ab839f144b0c34774495792361ecc51b81a927fd238606489ae856323840a4c0c900fa0ac40a490d9144a07040d089570b1a1c1c3668235263a436402b89b303fa32641d28a3baa36486a4abd0d9144a06840e0931d00ae08d438381fd12ae097a512d31d21b2015c05c82350786006435a8751a36a24620a4c07d01920524158466b89ba03742c693c5132e204c0c0879f0fc24a542b0954908d105260a4891c88bf142444c85a10dae472a0a4c3c3199e040c51281490b1a136c2e08813103a1e7c3f090790ea20e8c7ff89b0829328942c690bb0cda0f0c66781030a1216dc0a481c10a92103425a8669216a532c33541498786333c08190bb049a117c87592ad1352284c0db830d09ce49dc0a48f01171a0e3c8974a25944a28de2cb89af01c62fe2512d0bb0786333c28485b7144a07042a48669216a) (ReplayFast.packedGroup 6 0xff6409881d0f3e1f148b89401030242e459e43f386c2060a010c3c30e2e008457d43e1834a1dca1d8c37f25460e121d1d089111500862c6802106c2242ca0087c32156170444584db09a20e8ca57937d162d0e8e58c8af3118e4742010c5b50a120eec4a494b70cda1a041b0871f067e2bcc95f90b903b200840a3858d030206840d283a3259e21ec1e787bd0f861e7c83c90ab224e1b8434885c0874706940d08147259e21ec1d1940115a90e8e3e087c3106642ac34e888b09a22c648e88b1e842b006410a8af906d32fe4a828bfa842b006405c818315f20da40c1801917f204c410a836112150da65fc94b70d0207ac2cc8bed06c22d04a0087bd0f3e1f8483c8209030242e45f284c70745060e1e181830e2d0d4e1a983690ba2290a1b4d567037649dc5da4353a1262874849831b837649dc5cb4189943206ec0c48c5903930eaca28418997264f7c91841838032060c05c831b06a607240c48a1b037644d493b83a71735062605c818300fa006418d8353039206240dd913524ee4ff20e4c1c9143606ec27f41c986d2072219fc58d0bb107262c685b503922524a5b868110ea285426885c110261e7c3f09079130e0e8c19f8a1286d3154c0dd908324ee204c3cf87e120f245c4437818121722e321a9c31b15f60d4c4f48aed24c22b921a9d4b70d0225242da81c90b1a0d4c43689f309a21704409879f0fc241e44c383a3067e27c21a9c949077616d40e4858d0d46154c84188130f3e1f8483c886f130e546c579833f8b6a1684a3c845e86372be40e88bf9037a2be2183c5552b0d06f60f58a19037652dc340866d17262fb4412910f0ec214a42aa81d517b642d430d418386b606f405c80190306097c13c8a1b05c7559c5fe4279a1262874849858d2106204c3f8879f288a2fa212fc9e92106207412ac7c528021ed20c1c019037a02e403e825504be060ca0491351435060e09881830313062485a8a13121e28320c4ca0d14220e9c64f888a830707ac2c685530376420c89a87252386204c1d283a711ee23ec3cf87e120f21c14340886f22e2082c5de8189030617c212fc25d14360974841881d0f8a230212ec25d296e1a04336835910ea28544fc817309a2155c18488990d361944509425d8aa6420c409881d0f3e1f8483c87c522e221bca00818121721eda12ac25515f627a42a9908310261e7c3f0907910de420c409879f0b1a2bb4aa88af284ab2bec1dd8949032e07249bb86d306b227a42c685532106204c40e879f0fc241e43e2898710de5004a8d845f15b106f605c801901be0d6c0de42158612146a0dec3c3048e1c5c0de81d19432444c5e041bd832e142448d8949296e05cc336868111320d6438f8be516821b44184838f04e23b6c9888eee82e74ddc0a4c411296d037e00c8af881a745c410a879f0a5a0fca064caf70192285a05cc07d01720064060cbf300c62fd42cc8af70192285c26d80c10b8103260dd9277172102e600c807d078632f41ad8a1707861c5c4018247019202e477684db188503261e18717296e19b426080b9079e1f043e1883321561a6c841865118a502e61ac8534803302e438880b9019201f4069823700320d6c1e1839f01be28944d840df82920064385821101be05cc12e830d20d60f820b9c1d10e162f120a4cbf5135a0064385823717ee2efc1d4878920fe2f8c459940f17d5034e03e80c90172006406981730e1626c45fe93b31786286c1d48149046a2e520a4cdf3034606a41d48149124248641868ae10cda19d48ef8bee82e702e4069807d019200640b9870b003206f450e825d141906f6385801907860954186906b04ba06f41cf8b872aaa4e3a0decbbb217206040de425d8752535c3fc41bd837a0d6459b41d1a9ae074212acdf303022f14779913c83a31ef4878417381721c2c06480df9d4e26cc4d187a5227a09f429e40d380fa2fd406f812d00fa03244d680b90032034c35e855f177e2f8c1d4830d23be19b43be40df80fa03244d680b90032034c35e8bbf17d60ea4186895481a709e405c4019a182037c00c80d31362286c0b98be7172a03740c58ef3040905ce5ca90b5061a4e9c5b140d3a766286c6f981a3035206047ef80d3029337cc0c089b117ce037426f830d0e96505c03d93a720f62fba069c3f503fa26c44908bdd274e486412f830d09ca1d2c8da80d72955006606980df003207440a4887520d6284c2db81fd0a12166c9d98899216a0ee46f992e902ea400481a886113f619a439493aa8033037c75380d301be052483581d10032241c484890516ca32e415c817317a900661dc8899061a4ecc2cd850903fa16dc6f992e9216a00640ba9001206a2184081840d21e2554c3dd87bd010a07544778bd709aa12820e8c149276637cc0d481a303a207f41dc887520d6486490d8a1313f646d415c89d1293507460a48df3030241ac2cd81fd0b6e07443178255287e2d920e8cdf3034606a49d981810772097490c90b503a1097612e83fc83a30ee40de938523b6071c05885c903a20b1627290e483a30d6459d4149829216644af8999031626241d281d11352453c4d5812d058907464af89990316166c0fe85b7216a1c9c4d38555058a040c09689ab099a103c0e842c58b360b0e80092e883a31af425294dd0fde1d5c47781d10a7647fa0a4c599276607f46f981a90346)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32c41d9838d25ce0dfc4f4823d256e1a9a227d2630b2214ac3f38846889b0064507441380322f4a200c1c503f2175a1fecdd3026639e21f9c4350a91027604e8fa287bf19d459443d98b26165c5f142c185820e121eac10327090e8e25b92dc8723169432c436981ea248a1a9c5410e3d0cfe36986c0863b0d1c4984315806e0c5218dc6d529f90c1e2c988c485c7313455242938b42549a145c54521c509f603d829284f3096ca91425f9b2a543c09c8d8484bb3fc4a0d4255a83a0e3c15c831f0ce20c0211ad1b507a9086615c93cb091650fa0ebc11b0d9e557a0e8c1a90ee507368018c64812719d40499054839346840dc41bda5ae4bec16f41b9838208cc8478462831342fc38240c9861a426a03ed0b9120500862e48fbe80330084064801900fa06240dc870b0e222ff40de8ea7089d06f618483de83731c2c2cc81eb0b3614240dc81bd061a038c42a892b124e2fa40e49375079650dc5f887bd01ae13ac22894d70a1612445e28401032d07262cc80e30e160c3442a8be91132249c49581eb0b3614242d8934d03922fc42289239039a1dcc0cb800d0dae142c430867f0ede4e920e6d40f1132166c28485b1034a075c006886083931c2c08384d50b32038c186885517d207ac6f98fdf216a06041f48bdf0412103c3b087650ed640fc907948522ce214c92686e10a5a54520ded505136506e6385859b048244eca828bdf03720c243168eee83730d845a24197a4720034380418983121c4457d41898b361c2c57e818912fa16640718af3032e0f642e94197a16a2bc42728df303022bf42758af50cea103c87887bb0f7a07543cf90c6831309040c485d2830709049f2407d8042032400c807d03061c443858197286a07245fe4197832e0f0c6f98fdf03020fa40e682430372174a0cbc59903d637cc85a81810412065c5cb8a1d060e2f7a0c1c0c90042006403e8fdf07d237cc0c0871107861c2c0c185d3048606f40e68bfd143655ac5f341cd83d6166410487670f3e1dac0cb87e50f7a214c5f494010ca22d148c884c709b207420decdf3030242d40de8bfd14362f741d58555200d06f685a8df3030207ac2cc82090eca065c8658a1d17be155489941839be60604388870b0982060c0dc943517fa286c4d883ab0432480c5f784eb17cd06e60f5859904121d948658197143a26cc0dd80e31b962fa427a8bde832f0eac13e8854830717246f981a9030501f60108711003206f4064802100fa1c2c0dc819711462bf44f4823515c9065e1e185d304861c2c0cb8afb116e27a457286bd03161ebc56e83a5039a2bcc9d9859b1be64ba40ba817704a907362cc8651229e232457a8851023e1da402e8205200a073212ac59b0a1216c444c90b510c21ca444793aa837313040cb8afb117222d44f48599031225f407181b915e642d4578418989e613ec27c8188837b006401080c90e162bf457d89e9037a2bcc32888c904aa214a0decdf3037a060485a8af106b22b540449552837b0c243da41978e162bf20c4caf115ea432457941839fbe13cc27d84f91042491c2ee85df1295032601087110042006403e8af70e162fd4a828bf680430064010807d030603240cb870721b24c7402b8189037a43640c0825d0756034a12ec58d0e0e43640c091710f3e1ef44099401193a17044458b45136613440e8cbdf23822fc20dec70721b206040de8afd13ea2bb20ded0d9263a015c0c08add126a0e4c15c8af309b61e5c06b836104ea49ea0c4c18126f206f40e883ab0311074618d8a1c837b2bf44fa89e92a422bb41d2831c832f1c1c86c818115f24f7c5fd818983d6540ca3a40c983061c1c5f9858d15ee07aca5d80c90eda178a0c1c1830e0e06241ac819721b2060429181bd07561634ab388350a460f344fc41bda56628720cbc523032e27a456a9083061243e20cbc52321b206040d181a91cce16340cb83a511461b341c888b713d22b548ee855322ca20fc04481b727a22bc20c4c70703062bdca5d835b226a285a0c1c70717e62be49ef90d903022fecab7830913d5037e0c189ac81831e7ca22402180fa006401080df03120f0c12480c104ba06f448e858d29961a8c2c681cb078626c419f89a903a21c14a5b83a5073e268cabd8f07193e1a3c2e041d18b1a1a0485c90b50302512422f41bd8032008412e836901be0064010807d018209741e1824917f216644d78a37061a2f940de94b7073e3ba20dec1eb0cda1a0485c8bed0302104a0c4c0c104ba06f43798188837b09740de858d299607ac4af89b1133206ec2a9910e837b09745fc81d1037a2fea12ecaf90b1a532c4be418394de018a06fc95306b6008403e80df0516060c12e827904be0b8c5214279a86a07aca049135089a427212fc58d0da652dc34089b1240e2fba12ec28b030609e412e858d0b1e532c4d141839236060c0e88173113228dc5f240df8032097c06f4071857201c210ac1bb0f2106261a9818883074f7c0f5950317f22fec50c86bd2ac100861e180210e2d02e60c085512465008600c80b903060854010858d07e60e8c5a194010b1e1f145e1881d296e170434084d117dd0e8e2c6833f07464df41fe94010f7a1f0c3cf90ab22e217040c084d1062e2f821fec8d323a22cf21d1c58d07fa242ca00858f07462ee21fec33f0b1a52dc34083fd08bf170444584d117ad) (ReplayFast.packedGroup 6 0x468a2edd0c114ad032600c80c912ed0fb61dd88e483eb1c4444641f389aa53c20e9c3ab0376006445588a9272a1e441e4852b0d6e1ae42ad85610ac607cc0fa87bb0f7a1efc3d7903f29861bec3f090cb29462b14336866f03a6040c02f80352022477c2ed8ab307da2af246bc0191509059608d8164910306ec4404565831a16640f582090eca1dac3fd885316b61592469c7650ed61fec2b248cd83024282464c019148d231e00c896a918b006454748c1803229b245cc01913ad22de09e81431b0522d60a08e08914b2c4c80f8c04911f0d2c62e488d80322a32441c01910f743044eb48758756291a191c1bb07560f2c3df90cb2af24e520bfc32302fd21be25d856b0b9521b601b82a10856334418a486785964162424c1bb0aa6470a3f3c7e71091009e7fe802690c3068c86c4817902e229242cc17b064d21267df8de308523ed241fc7630d523ff2357cc3d0d5d1ed641f87b510912156025827a902f00644a043e7838a53ca1f2c3e507ce205a41fc83f1c15212673c81371ef920fe71b813d1c9120ce00b83268f6b050c09a8e7e8ca71ed46994027804e194c07e47738ee63cbc6e982a11efd1e961238f048edb0a843b643fd8f4a0ff2413c15b2555208606382c924cd03a60748ee890131084282480780d2409a401d38b01291ffe4e18087183d1ff667687328067018401947f98ada41123f8c56d23f11fb627288d88fcf1f9c7db842b1bc11f9e21284271bc906c60ba81d903610ff61fe8e368f6f076c2a447978b6e55ca118d1b5046103a63cb8e6281cb014402c84968007039400180e8806700cc04647b58022321a3d2c7a51b1604d46ce47a5827204fc7054797827236c23b9c7731b7e0a8c7a24773853e0a746f2476d88520112203c421080d09fe14b827e8ea30794126474b806e4a3c18a472589ce1c9239fc007011917562ea8779049d1c9e01f950d07dd1c9626d872481c3109423085ff01c11c9627089c68e430c2453046e5900e1982368c54f29a518c6318875d222244c2360d47d15551ad6540937f14fd1abe8fe8c4109b2311a350d09b158d1a76a328a91075a2aaa33bc30d12d519c6949926b213d19662ca94b28c9b2c2c3288b128c3718a461d43a78c3630a41d38c0e8c530eb41d58c048c370eac1d68bfe8c2f492c5bd46058032165c2cc8c268c07112433a84c70b1d08be600822f0bc7131ca6745d9a5263d6c423453d810a15548b390cb0a79159628383070e4215922e8c18d0a0e07c42cc9293108e21443dc87690ffe083422e83068b23141c2cc87610eca1dac3dc87fb10a6111c183923b0dc1163e2d687df0fde2164a48849e8abb006457f89b5180a30040f5817088c7006459c430589ca2f1a0cbcf5b136902c6058846316d502c605883050e2a2e4a058c0b1060a1c543898bf8816302c40cb83050e2a072c2629231189a0e949e7844f871a4bda182c0b1032e00642098bcf060a00641ffc71117a10c162d881cb03d600642cc86bd171223fc48084c5246220945e683a511061d843b585090b360ae481f8853238a1b84081865125d242dc7ef8bc902ea07fc1ff886107ea223c3948304847b0aec5d68300832f08f41af8197143108f611e81978e22065a101cc03040630aa12ec50904b9065e0588715032e142a1f0cf5b1805065e00c8bd1082611340cb83e10032220c22789a52646060c5e4851b1795065e00c819711062edc22784b79eb653521f0c019089a065c5e881eb0032166435e89a526462f2432886e110a21da400c8209226e06046f98bcc832f07ac00c88ff12022f442cc80e3179205c45e58197179a1acc87f9136832f48e4275859d0b6214241f08899032e003443086d70a8e46920b8c1710cea4934446853b0fe6216c8f240b181621c4c25b80b08aaf18b46d9422fa9823002058c0b10e2a08bc5c942c18dae0b021f1c181031a42e4626422f81621c545fc822f01621c5457c8bfb0aae26bc35e8fe1189a0edc11c92bb03960f8c0d5804f009246ba1f1c239253e15bc0eb83e30a41155e1eb835d07b63ba41858b408a7b474c6e54535831a0a12058c22f047a02c422f451f82ea4ba2058c0b10a1700645c440b1816200645e884130d7a3f8427fc019179902c624c84130b36006405884ff0a164c344d2450b8032142c4dd8c1721ee306428dc4c718cd142e00c850b21ee2692285c019179600648648bc889ff00641cc89a48163166400c80b109bb038c5e440b1882602c41cf90b500322f1c098818b0396021427284dd1be647b4aa544dd9d6e47b46f140b1a16a0ac400c8bc7031600645e584e5010a07f409881cb0cea02c42e49385218a040c0db920515c502c62cd85090b6213740029029111e071c05844dd9d8647b46fc44cb89d6469a262c54f269d08be117871114320d7c11784b78e2208f2257c4af0a91127600c8bb6845f08bc5b5822f08c7006438a8b60845f08bc11e835f143108f600c8bce845f1c5411e8019089a117c0e0823708261264231849d074a08bc2ae812d0ade172c2608b89003212dc5e68bcb206e164225bc019180630043599243108e45ba24ec0191712113e00c8bb7089e2f3224cc01917a1118e11b85d3098207042cd939d0a1216c400c8bb729aa240447f9243179604b492285490452107486f423d847a1c54860845f80322bba11ec2b9089a)) (q (ReplayFast.packedGroup 6 0x25ac3ecc01913491dde4dd801912e11d7e336875e87ff30dc35e8c3717c60ffc6154775943e28cc518877513d90ffe33a91290df50e060f5884710a240fc3b49297041206040c68df3070230da117c22f1791065e60283ff12b2065c3954659962a2c4c32c8afe830f287c0c387759eb628ac42386fa817f1c5405f47598eb242d4182c3051fbe0fa45e8913d178e14f43b2475997a21e245e4461ba2ea503c5e681f10b26063410487610eca432c5e98bd1178e2f2c6e581b724850f765558a910d3a3d6c1ee884715461beca078aa0832707ac61d861b180a0f747ad8c2f0ec2503c0c9455d896e25644d6434b8c5a1f6430e42038db6157c1f09175281e080c2ae8c06840707ac1a581bb0e3a080c6f984b7030230842538c308407080c61b471d8a9e063437ad59122791ade0f58afe8c53395c6fd813f1f25178e76c8efb06723b2a2c8c2831a6914ee6d68eef05423b221ffcc3b0c522c4a1c0cb0f075a300a02ec05d0dea238202ec05d06e316e4162c70b0161064e94a8c2680bb01740c942178e2a0ffa0cbcea71869064e38887150dea2f4202ec715032e017437a870b058a4c8c1b88a0e830f4c8c09885990b3a116c36d83a1143e03d47ad84b7108e28bca5981870c9220a4516418790fe21f450f871d075a3d6c6328193030e1d8442e8e030eea17c410b437188ae13e42cc859d0a760dc42ab81eb07022f1c5e68555119a42e22abc45715dd0dc685a80bf06e114ee2cc8b1503d60e0461b90b9216a060461082090aaa51021c0c1bb0b5e15940c690ef0eb2449a1b8c6bd0b5a13e42ce86db0742435c1b88565180630ac0e6c1cd24010dc635e85ad15fe038c58742c58dea0b141ad8a0e86970214610817118310b160cb805d0dea0b145b086f5071e26948ba8599176e07c41a58bc7010a45840c083591be6155c5a6434b831a16640f89161010a2f1a162c6f516c2065c02e86f5134a1c2c37a8bd30dea1c2c1c793e30b920d2c1628bc686970e3c2ce90b5179a16b45db80e383e216640c6913d01c60b642c8421b95561af4548869d24021ddc42f8c650df2524c55141978dea2a02071c8d3222d01761a586f50e2a1c2c5e4805d1502038c1ad8a3281c71bec423903f0f5a421c0718b6102620cc41c78bb700131af40f583ad18ca0e048d986f906e214ec35b821b29f21734004935881c71bec423859916c20e3c071819680bb01745e443e198520e9c5ff94c7096e2f8a02ec5950ca22a0405f81eb03764f8c370884710a21da402e820921de06046f983e1186d0d2e1a586f50e2a1c2c2f1888f06b627b2447c88f21ee28cc51585331459178e38a86f511c216642f18b0b01c626022f1c599111e28ac071896086971bd438a870b11f6178c1a58aee8cb32c2c37d88510ed21af42d685d1264e2c3a1a5cb83179208bc1a58df2845f4f8c87b85990ca21b844238659045e301a32cd0f70b3207c432c8c31186e141c44446598b5a174427f45e394962a8455590f70ca2196435e8aa30d82178c42348fb8e2a1bd4470859909bb13744d248e18e2a2a0244ac0191505224600c8a7690cb293c9498a488deb07d400c870b10ca1bd454784572646006447089d7042b006453b8a47112a224410a48f98cea277a470c45709f24c8c00c88f90db600641e183a101ea059c08f89d7115700645238a7f11c22a1a37ac6f500321c2c54746f583ea219437a8677803219dc43dc8750d7a006447d877d0796291c33687bb23be40fc843810327f246ca43ac01910e91bd61e181f50db622ac1cf886505630064158887b0d7a0064473896b14ee2a1c3dd87bf1fc219d484390cb15121bd485a853b21e62a0a455c70b118a23cc45548fd80320c344b348ab83ea1c2c43288ab003219dc00c8a47213629fa47dc6bd00321df433a8a8691ef0064184830d12c922ae47986bd00320f0c437c6b5003225ac186877d0cda19d49a08a8690cb1c2c0fa86db00320f0c432886f073e2e0c47b8a8e8f2341e43c888aa91ef235c00c86fb10a61f148988a4690df23dc4628019150a1af400c86fb0a66211c84388fb13ae291c5438241075613cc08f953510dd23ee00c8a470ce229fc47cc38f14d923de00c90f7047623d455f8ac70892131c5c180190ca2165454e929310a21fa423680d7235d23d646b90f7003214cc54348658e16006454788650e1607d447788f3871e2302477c01907861ad44b5801928421ae63de86b9150921960fa870b11ae219445588530f8a239a432c1f50e16235c43287bd11cf0064878896a9157006437d939114fa1acc566489f80325182432c01920f21e4437d84df12f11e4632893e70f21218e00c89e712ba1bec1d594228c6300641e181cb0486226c2ca865110ca06ec47386311156218c6ee8acc90c7194447385950c6243c43dd81d511560c340dd80190b36174c260886327062b1c44f84490a524eea432c01914b2258c37d911121e1218e3288595003206ec4738631061a22ac44f8555156918c600c897910ca218c31848e7803229f44558968913f451c1e781810f7a22a4666489b80322afc44f889b149e085453d48e183ee236633a94da91571af418683ab03764274a10855b283d22a61f487918fc241e48c842158756085237dc6510cb11ae632886b88db3179c2f486d88d7341e432c42158c62156c10a466f89aa) (ReplayFast.packedGroup 6 0x3ce22884ed0232440c0fd81f901e600ba0fac39703ea0e6c460439783ea0e5c1cd8b6087570eac1ee4499a2b22f0a1d4c3a9179d10ce52c801916290f362a583cc87c3085c10143959622006452a42c58ade44020fac2c504060b1410b8395058a07d21eec7bb106a40fc843855b0ab23cca162c2c507ba126454643dd858a0e545b643cd831a0f1a1c5c79f28f50b161e682c5072a0e2c5af43cd858a0d7c1ca8a6d072a27ec2a983c70c160f8c5b243c7a9d6502a162c009058a1c5a1d0ca6d22b22b72162c3a104360b121d4c01915150e861ad82c500322a3400c89d70aa6502c40e87c528020d6452d43819d623e2c2898f9a860b152c60d42c586b61c3400482c5179d075e2b781d6858b283c5e88a81058a0ac62a9940b10261e7c89e82b1030242e42a9860b17910b165b0838f176d0ac62a9908310261e7c305806303e24242117c2890559086e00c8202842f00640048bce842b1654444420380122a2a0fac00916d5074e36181f10f71065e0c090d90c41064e1d486c5031e1eba0c3c1f71521060e5628019185d0536589801914ad038e451935e81930ea457040bfa67e0c02049c67f25c50176034806d20690026388870b012602fc004805d019200645698a5721ee115c5628abd01c62e0c54d40e3898e19d400c83a90d8a1e14a67885b0f761fcc82a8ab301560f3453440c9817e032400c8a8f08ae23d2064c0bf00320024523409381261c2c3888715073e02fc00480c900322a3400c80e3151e00644b582b111ae239c3a487bc81c7006452c86770c61024e388870b017e23cc05f888d0e2a024c00480bf01c6231435e801910de23ba071c01914ae296442e824314920c341d4874f281e2192064c093117202fe10b88e10b720b1405f80e30192002438586db0e2a053432c88b1045d053638a855681fb19d489f87d50fae459c0f9879f106249a470140e381921c2c38a859909ba038c38a8bd281c71c5400486db07422bbc9f180fd0b92038c5db414b8a9e06340e740e38b5a167438a86db01c626945e68df303021d6207ec59d0db645d42e584c1176e269430d8df303020c12064c09303050026385800901fa053407e81bb0012032400c821100ba01ec0a58a7d1bae2b340c9889b0ca216540c34193803206ec85a9461156a0f242aa9162830f51849ee414d8e2200640e98ad28297084410a40c98012032407e814d029623cc00c8a7f0ce22a120a6c1f50011052e00488f300120064547800900ba13e42ce85cb02aa006410888ab14fe477c0fb866d29b503f604988b90011032600480190422024c38a82430e22061c0a580fd15a60324a178a9a81fb024c00480190e2a0844121814d071e199c30b80fd225e38920a6c0190d3a0534a10830d0f7a220483c8a9d0df62a520a6c01910be19c44b9414b8e22084438a80930486002400c940f02962b4c4bb884d1589052e004805d00f61c54049801904221c4412181870b3a45d4a0785cb0982052c1c788fd10f629d20a5c0190d3a052c0a68ad301922a6a0a6c019032605340fb8a92829700644ba830d029505362aa80190326156c2b181f7029a25b20c9c01926ea23644bc4187803227944f3895d10c621344ee940f13bd060e38a8a0e80131c443e080bf01261c540c1800913b2127c548896f0e162aac10d85d880131c5404981830e161c54108809300ba01ec0048c3b1466301c2cc81bb07024a4c38e83e1186e42d46f98c210302155437a40098e2a024c0c9839f0662061c0cb8a311456287c37d8847207e1eb48438008832f1814108819704220f841c086fa830f1c54108809300ba01ec0c38a31180a06ec45289591eb614ac61a8757221637ca0c3c4f90b3a16bc0498715030e4f8c2b28bcd096e2eda0c9c85f138627142ae89608307084409882430306127c38583dc8307084409882430e16060c09882111876080c519418383d604c410886f3032605c41018a2d281e1dd2049c7110125052e00c86a1152d024e1ad8715073e233402e807b0296029c054870b264600643378ad3157a176c5348ab307560c2426c862d078e024c3df8ac522ce060c56594310a9a10ca337d32300322e0c37c866f148a293435c8a4e8df3006455f8a6b156a1ae6328830909b218b43c893ec8cdf090499186bd075619bc27981830b9615ac2c286b90df6211c843875f0df11ae600c8a7b14c22f8c18486b3078e44443ae466f8d7a006433785330df6298c4298309223119be00c8ab714c219d4184877c82970d6c38a839f119a052c385866f0d71176e00c85da8d73072c44188c88cdf00644b58019151a1ae43de80190e9219bc55f474989be1e4235cc30d113e0f2a337c30d00320eac35c83ca82971c2c02e81e50e2a16741ad839f119a006402e807b281e172c26090c10cde295c4bb814b158919be337885d061a006443d8a588cdf006403d896b042216742e584c1281e00640a58677158d052e186810702961d2444f866e919b0d6c3e0c71506e22a023a7c01914b229245ba8a50893f1c44554414d881e0c341e587bb0f7a1efc3e081d520f2459c3a786e1085e44fc0a6864907d21a1406b90af093d08f6367823d005d227638a88c116c1219684d83cb222221922ecc5d91541223e00c8a7e90ff24e400c889c90fb2c3c00c8a5290bf26d400c896c90bb260400c89629053))) (q (q (ReplayFast.packedGroup 6 0x496c1af8c4d03de0d547fc88130716280a106c00115c907be3898355189a000428c40f383ea2b9a06fc00115f5036e576800181be07bc09880010382036c2db85b901e606d43838ccf217640cc081866d081a19a425a90b50032139c64e881103aa1294617855f184503ce0da80810032036c0f781b50e0e03cc031855f186903ce06f83bd03fa006406d85b903de04c4667810309ce32745b082b911ca20440ea8001045a42ec3368707038216dc07984a5081a52c42a440f3803203ca0dac20d036909960438870845b07d43e7420d81be036c00c844c83e7065426b41ef81be000406d801912f62692079cba30a2e30ba06fc01901b62edc07981f10b1a07cc0f7820d0e0e08b406f818104121e7c11cc8131939037e10681ef03e2036c00c822d14de08e406f8317179108e606d81ef041a08b41b2839f000207042db80190472139c1b08b33061634cc4e783f31ef908b606d81f10002070400c899d138608e406f90b5275a26f429389be841b07bc0f880db0b1a0064a4b85c110261e7c38390fb01b600043ec836103e229bc2c68019292e1704409879f04120d941cf881522ce41e42dc820d045a467c60f8c2716a21544439862d0ffe4bc2116d0b90a4a2e84282906306723d0a106c58d0b82204c3cf81f1041220548b3907900320c1406f819517522e7c59990950c5a021c91a41f381e607c406d858d003207bc0da822d041a436485a818103e60822116c58d0032525c2e088130f3e0834a3590d8841b07c400c8b890472037a0f9c79f102626949e28bc883df0d6c00041ed996a0b920dac0db2a7103ce00088ed01b6006447f81ed0032163400080db045a07e40f781c10466423c04a836117a62ce40798bc70b6e45fc5e591ad088e11245e484f708860c64222853f082e07e41fb91e681e7036c00c8bd30d8a000411981f10b1a16a42a885bb09c218b44088813102a421c3cf9167048a08b41d2856f0af616040fc81b5116606e429b85311796060421687df01e6083422e8bc883df006448041ed8002036c2dc834483d30c2c1eb946682331a147c840db86be000608c81ed01b607a400c80010e0e26945e884c5179a420c40a818b0032157c5e48885216a0fa42278bc683db006400080db023216e45b083d1176e1ec438b41198032000450740db879a000638687130232420c06d826503fa0edc408800116da0e3415c8bfd127a4004081812d07be2fba06dc26503fa0edc08c9083102641e43cf881103d200042c685b907ba0e5c0c584c9098a20941028997224e1b8435886ad189a15840f781ed01ae036c32484e70c9614f416181d5020604b428581f30946128449489250ce651da29ec56d0b4249fc897450baa3e2f845b387f9071a26821cbc2650232420c408800103fa0edc5ac838d057224f48008103025a0e5a1eec1192106204c83c879f03d216341ee818b040a449c37080d70c92221c4c7426582320004132861887bb07a4000899884cb0464132850b03160f442628997189a0edc08c908310261e7c40881e9000216342dc8bbb2172168485a92e920020f74318450b8232154c000850b078e2e1a285c265023200042a98b870f560f8c5c64265823207a400082652106204c83c855313360f1c94983e3133d138e15f893c889f138c29e426587a2268a08cc00102321a8c13281fd24fe27ea209c5090f4104663898a1b0826142c28b8c4d04ca0ed40008c9d0abe204408c8a39140216841c682b925d60dfa08cc55f076a113c4fe81190b420b0a32ccc850df509963868a0d0e2609940f8850b14de284c2d08a1b216a28442a88819078d142e0f4895e84cb104c626854b04ca28a49318713144d09962098239832a21a20f4c50b03d2000413286a30b1a006411c818b21060f44408881303aa1e7c83c8bb703fa1c1c85d8bd10cda13144129127179a158437085090ca22f242d090b522062f1c9b88bca8a1700040f4850a8a4f0854293860a882700045014265847207a400c8413079a0f441328bb717a211363d88b60879b00042854265a106062c4099079204a1e7c2c68019104a099435e86fb0ac22f3410294b317924c5c06b86490b4250a45e54239889a07a638982392a5e07a21cbcb9707be2e3a0f4c39700024a7c0f4908310261e7c2c683cd220e20945e143cd91d22e1c5ca81d7079a3132318cb97220e2f121cbc2392a5e000411c90ed076e046c1cb84c11436283443b8a0323ea075c62640018c3600043d8861b000231ac2dc83550e2d0ac60fa93c88003186c1aa8019056218c45db81f50e0e000486c858d2106457c409400183e2420c40990250f3e20442c685a90032000420985072a9a0c1c36287b901ae0fa422e921717910ac61aa849d0c620d5400c8bd106aa0064158463186aa113230dc01906aa2d820ebc239076e075c94f418985120bac0c441d38b32074a30bc4c721310086004802084c74f4c13145f18012461a2edc3e525bd176609887ec8b7f07d405845af83ea4f2a2b2c1f5191d158e626887c86a715141a9435183ea0d421cfc1f5073d157636486a88ab707d44064107820e17c21f5c30b07d5155e28785be89bb156c3ca438f80124e6210cc38f043112de004938e893f00249c643dd8206049c09681f323b2140c8738c08873704b40a39218872f0f9462d916c8233040c09681f313fd) (ReplayFast.packedGroup 6 0xd7a1b4c36906bd1d768a8835e8eb3485c1af4757a97e0d7a3a7d3ab06bd1d2695a835e8e4b4b941af471da4f60d7a38ad47106bd19be337835e86db0db41af470f9cc20d7a386cc7706bd186630c835e8caf195c1af46558caa0d7a16ac2d506bd0b5e16b835e84d709ac1af426f84de0d7a16cc2d906bd0b4e169835e87270e4c1af42c985920d7a166c2cd06bd0b46168835e81ef03dc1af42cf859e0d7a165c2cb06bd0b1e163835e857b0af41af42bb85760d7a077c0ef06bd09a6134835e85bf0b7c1af465d8cba0d7a32dc65b06bd09b6136835e84e709cc1af427184e20d7a16dc2db06bd03ae075835e81e303c41af42bf857e0d7a37dc93306bd197e32f835e8df331a41af40f581ea0d7a0b7c16f06bd1bd63d8835e8de754040174235931600044b2401b803608d20f4c01b03d10c1600d830482df006c0b74125803604920e4c01b03911b5e00d905a8313006c0c4423d803608f2368c01b107d009e00d80268d93006c3cb4231803608c2160c01b0581027600d809c84ab006c12a41b9803606e2094c01b02511ae600d8a228d63006cabe46ad8036215a350c01b2a851a7600d92cc8d0f006c8da4279803609e2145c01b051519de00d94fe8ce7006ca6f4671803643a2337c01b1fad19ae00d91e6801b006c0064667803640aa32cc01b0ec5025600d80948c9f006c884464b803642fa318c01b0dad189600d882a8c37006c817461980363ff22fbc01b0bed00be00d802e8bb3006c0f188028b530024376871685cb0b941af42b985720d7a2c7d44317a115865858019149d01be00d85450a8201bc0069039005d14f6a408c1d099a30b229dc01b0a921e5c111902288c700a42318a5a8a6f00a438b453183ea29da293cd371a8232ca1ebc3d706c5146617481628a17228428584d109aa2732285c8a11396139c62344e3a3420e6a26bc5531e39133e7fc90cd0da10dbe1b79498898b131401488fe8993006445744c58032224a237c46f06bd0b7616e835e875724d41af42e18ada4b1206dc6bd18c100b62128df08037006c014c0db06bd008e170835e8037006c01680290046240400c864e87170eac898435f913a2dac536801916c20d7c2628a6d00322d843898b6d00020e2a262c61b14d90e2e5ac8add071627ea25ac6bd1081128e3dd87c303aa42ac9984413882610b2250cc2500322aea24cc019156d117607684550f8d113e56b80191489113608c8f8d1f2a1a1c7cb411982321a443458f98823304647c7442d9aaa1a3c34a8fe688271a3434b8fe487cb05840aa83e525990fce1da8300871707ac1c543e38aa615444ed43dd801216fc54543db89b62a521e6c6750b1d0ed608f879883af075c94b438d8bb20e321d7c973000227321c1d2fb25ae0b921aec9d7000228621aac6911efd0c1618281e98dae00340178383064a0b020ebc1bb0ee2432c0a540db8e2a1c4c06d41cf906644b206dc355039e075c38680db0161075e1aa835d03d20ebc53b835f151a1b0c4eb8fe1189a225c0eb43af86ba1c345468a8b148e162ca2b435d839e29fa0f4c35503d20ed41d7870f03d31c4c0f481cf076a0d7406d8b40876b07a41ae8a5a83d31c4c0f443b3800202c21d7c5b9016107a638a83af03d226ba1d7c1cf07ae036c4b5830b28cd0e862bf856f09220b5c24742b18a760ac46d482a31da5073e38981ce828f047c0a387a6872f0d3485b438d8e4a26ba0e7c715039d0dd6a58830105f6189438f434588fe31ca182c201004a138a0f7c01f0655073e0e783b503fa0e341aa82b9127a0f6c95b41cf8e1a073c54583550161073e1c683b305720dfc973830503de073c1af92ea860b2a341aa835f0e1a0d745478a470d7a162c1c683b305724b9c4eb8a7703764e7c9648ddd0302522462685210c92414497242c3853236aa158c53b053e0a746d9423f89a2139c4ba420da5d6236c97441cf87663aec8bb8343216d037e2a981bb296a4b2206dc70d01be2f0c0e780df06aa036c0f780010b1a08345818b090cd61af432883af12fe1b84582823f10a242ac1ba85bb160108361068c0f045b136c328936f10261e7c11c9170841b08345dd40db81b607ac1164239830222a4292420d89b6196206fc20d060a037c106c1cf041a45644878be8841b073c10681f114de0004579420d839e00041aa820d07a208e44ad81f100020ac459089850a4e182c593855106ea2c72158c00115e625f41d7860b15ea15441ba8af08473000448789f0839f1c3411c8bc304720e5c0e781ef178a07ac2c68c9d099e05c44098bbd125a104a11cc23905860e5a11cc1cf03de08e43cf902d2279073e38681ce845b2e1c1c58a0c839f0d7c116834503de0f340f583a1182a26e451480f50aa606ec841838b238620545ce8103219642d444283e3181a073c03d808902ce2d1c23f82b087432ff40f790b5074228d42a883c7a05a0f1a1e6c00116122cb41d089f6845b0d141cb822d22b2268c11f8cab03de16345dc90b9030251242dd422d872e12641cb835503d645645c3838b04590e5e06d835f072d0ede31c8682872f00041cb8afa8743154c1f183c6872f07bc00090b9216a06041e385510aa627ba1a2cb6f068a45645af438ba32e420a1a2c00115be00041d0416f85ca0b84138816e860b45645fe42c3a2b21c345fe422da2b228320f7c1ef189a)) (q (ReplayFast.packedGroup 6 0x4f521a5d3b503ea0cac012906929620ddc1bd834b001216a491794bd263e190427e83fb0b4d0d2e004826103f63a6c19c8f14833306647aa8f3f066e3aa20ccc1991f560ccc76241659df20cd478a41238dda0b3c014812306960e7c1dc8164869707f41cf416591ca16a2091c6ed0b6e07d40048029073e0ee49da832b080226340918164864b1bb4115c029073d066619a83391d6905969df855682470e7c00483b92a76430c4c685010ea21b9431c922f0b5103262bc94b10711006e01486ed073e006ca5b85a88037130416c80290cda006c0b2822b0332048c1c9865f09ce0a4c4b9811f0192059a149c01900022ffc61491590ac1032627083db155a2a8455f80c901561c82091c1990456059426082cf05b207d4262800900520e7c27384e10526047c0b4816703ca091c1dc812320020f941b14293801200a43bb832510ba086c4b789bd08ba19742288292864b49bc1d74199845600a400d8165098207d419280b100120e7c2508aa708a2086c0cc8394864b0024014865f094108ae00d84db07b9059600d816504550c7600c8a86845700a4115831989b6134424c83e28457002425085bf098e2b0a0b2c01b0012197c29b401b8c72130416782d9098a00a42da86810dda1c0c37f835f08224c7c226822b003605941c5424580122b6c10d8b4e82cb1bb40fa84c5073e042c3548325085a0c6200dc4c1098a00240b28245023610041cf836919b2006a115c029045508fe11f8c2d09aa270211fc4e709a226fa115c45b0a1a1bb42608009073e1aa41bd848906d2111421e87510a8e08ac22b83c3047e11741a584d506391176130925b00c508fe11f8aa688af002400c821b047e29521b4c53d00320da20ecc1af03b20d840f1854910460dd2226c1f50b4242dc85690b50d5205e423b86a707150d7e26081f5001219741af86af0a1610b605580a907ad0f8e26d84d118450f0e58884d116190e2e004853d043600241c5834b099a2c6a1c5c4e109a22c621afc65d0cb61b94357434b80122c8c10d8c2c863b00244c189c10437086c383835e8437086c1b2831c8437223c10d801906962a341af800907860ea4a5e8a8709a24dbc40e87c528020d8452d435f80120f0c1af83a886970e4c447421b86960064544821b0032098426789d68697223c10d834b06bf0e2c462434b91720d2ca5088130fc2162c9cf8181003252f454390b90a4a134454283e922f90d2e1c9888c863b0f0c1cf41a1834200ba139c01913cd08e626d865104710986014827304c10c0e2a9919a84e70064298426183ea2e220fdc2471da106e601b8260836b253470781331c79059608887bc81db03642db811b077e19f407681b902ca0b2c17d867d04ae1ab4286871e82cb036433e80ed037203d41df811b04ae1d2401182bb02ca016430982310822192c2b7857f2b1e1d54354831d00f9059606c867d01da03d401182bb077e046c12b816501ea036433e80ed0e920efc08d900104ae09bc13981b482cb08c42b7857f02c906e606c83bf0236400433e825704da09a43258771036b0c9c51e416581b20efc08d825701ca123c24b815f0ccd03b60fa80d9077e046c2f588ed04ae03d416382d505f61ef4076856f0afe039424b86870c4a4b4482840ed8236095c2db85d704621504135871e812b0f9c04a40d9805203b4028804b01b208ec27c816481b30d7c0fd80ed00b24c7402886ab00aa005c2d28257037203640fa86ed0766124c24b84c1088e06d41a583e313c609ac18143e387660f8a0dac1b5154e2a8c54f86c125f2495206cc1fb01da016406c43e3885a0f3a1a5c309069609ac533434b80b20144355834b0b4a0c2432f826b092e29945358757088e161c8d68a5c86972a8c184826b14c50c0e1b48ac31562299c181834a86d30da456184cd15610da627084d1155d0d7e0fd80ed00b20da2181cad10cea2b0a076c1fb01da13dc2d282570b6e197c3af835f08ba15dc2298687230608a6341841283f7115c38b40ed83f6095c2d2931d0606197c07a875f01da125c24987f1088e15fc22a86f107260ecc22682570982046c1d98687046208a41d2823307921eec3e1908721560f8c54c8ad10f0a2b0a226c1b515222a9c5558aa30b0e46b21f1c3e30b8510b61f1949c81db16940fa86f122d20b843f8815302be03b41e9c687045106d617181b518650c0e32f87a083f70c0c076811103f60e6615d949a86071d5418190b90b42184c8e3801f04d20d84974430384ae1a1c3aa83990e2e42e42d085090c2616dc350802f03f206840bc865f0ebe157433590330bee0f4c313830308e2104e22684130d2610b2181c3990e2e03d432f85a1092a130408d8303074a0ecc5408a8b07c6514a335c5e708a619aa3dfc06d20651ef607681fb29351ee600083a88f6300640008c388f570d341a091a08f4f36d471282a51e2e3c3414d8ee28c6b01cc017435f8c6a0d7a1c1c38306bd07a60f4835e860b0c141af47a194420d7a1d0c3a106bd1e66952835e8daf1b5c1af41ed83da0d7a1a2c34506bd08f611e835e8da31b441af4797a8ba0d7a160c2c106bd01c6038835e8f2b517c1af479191be0d7a3bad40506bd06f60de835e84ab09541af421984320d7a2d7c5af06bd1ab6356835e81b303641af477193420d7a0a3c14706bd1d8e3e8835e8acb15941af475fa8c6) (q (ReplayFast.packedGroup 6 0x2bba20ec4490cea131c91f9198805700640cb802a8803001c663434b86120c2c4d2432d84ae096c16e42a7854e4d5a12acaa1098e2a8a0a3ca2d098e28aa079c3bb03ea512c36980f3129216d415c8799070a0c842bd8255082209c419681470e3a0bec33782870e3d0cb60fa86d30ee200a4196425580520eec0fa944b04aa1b4c3b8832d8e160922092c125275e00ba129c24903670d2c5a740399f8e00e47dc41059ef6374c7bf80391ead03fe322863905b90356033802e816f25f410d89a48087231c01489a4806300c42849213008607d416985770ad2006c24a843b016e4142021c0310a12035421d82ab20a21d4c0218d3b1ae6004434a8c8d081635da021c50900620aac21d90510ea6010c07f86930d2e35d207fcd390d2234fa06ac03100521424909853f088613dc27a80b720a20d6c20e40b7806200a428492130a7e110c27a84f708fe0d84129404388160352018c031069a010c01881f51ac5010e01881f51aae06cc01881f5084232dc08287c920c2010c05b803103ea095c29f82d71abe3e8464d88e30881010e02180fe836700c406ac1f50ca500c612b81b3065a012c29f843d08020b1c22680b70036002401488dd0af615dc2878541085a026c01780d5006201ac35882488063002400d8030889b15ec2bb850f0132055c06a802e885b00a4126803088030cb4025840105564f0a200c1b3065a012c12b850f0046100404d82bb005d1006014853f065a10f466a816123ed0cb629f8440836b509417140319902339c66e8465006106ce0d980290a7e110415581b484a709346738ccb0d26338a0dac53f087a05741698d33250a0b4c6ae81b5250a1424a58869311ee353465f8253066e2e920dac6931afd010e02188dd0aee15a42168497036a0b2c05b840109ea116c018c509190233746758ca9017a00c2021c029080213d427b84210a7e0d6c0218440836b00a420084f509ee14fc19681b508810cb620084f7005213d412485770ad210b424b850d0036197c2bc85090a1e113422b83c30ee20cb465b8d63066e350a22bc019000230e45d3923d18651136014835b049910b612b850f0a7e1b5c216809b088110b61698029080213d427b841d849a3352021c24d19ba116c12b85090a1e012c0d68ce3195217fc02183ef0f92418420e82d71042238c67380b71f42324220ec5770ad2125c00d8cd4880315dc2b4848f05ae12421f8cc4d145e00644f043e5854e0bfa1f1c8f913cd0f761a193d6871b13042858c8b071904ae20e812b09710f6e40380ae87af142c66f43c3912229e21d7cc4d17490e7e44880b114f10e764488b88872b1624983438b959243645674265899a099213ac27505b50c960fa83d685ab00a438742c18cb61b4209dd44b058104de09d800b064a04dc6cd41838276001409b82d51b3504ee09d818286f7197c249434b8002297a19ec00d070d0c9616a894d00150b6669d8d3d0b050b564a688b6859f2f3c0008a80848b006482741fb9ace35a42a441d98052283a05ac421016906d60ef824c83333d3c2148dc6827b0a3c40781e306c504de09e81371b1104ee09d81b48307383c0a288b482934a3c7f540e78bc6345c7514031807e00a482385130fa61d04073801900c630ca00dc0310cbe00a40c180290062197c32e801b029216a20b2c5b30955052626285b5082219f4325850d02fa0e7c1bd8a3c80b70d840d7401b803600c432e865f03ea1314014839f0b521a8c35481488037006c018865d0cbe0b3c01485a9073e0df41bb837b03ea13142da94b702921434244888503b1006e0148031098a19742d485b508b6006c16782d505b2098412286ff082219f43408a3d0a1a048c244817d00b60c941b2816480b70bdc38f949b05520a1c02d8445005e05ec394417d890611ca0b2ce150e5a05f40b286011fd61de483081990672395c3d18f6e83333aac70c80bd107105f67168f2d1d523d447aa8f4b017a1e8c2fe9061108905967f183391d81048e0fa837b02fa0c9a018c0290b5200c41a5812300360b541308009005206640b281fb03c23b420b2c2d500360d2c018826103320cf40f08164867b098416a801b069600c40fa86ed03324ed416784c500520e7c0d7814907da15bca234031806209163768029030716a4a5b839e80631bb49df834b0246006c16782d505b207d42628261001200a43368639263e17e4307839d02060bdc17c8395095a4ab40ac835f0226045c0ab84210d0604c41c592c10b6a110437f83d7081a14fc89581cb013a06041cf84b3001a00c41d78183066a3fac3c087830e6e202c0488dff08f2373a0c1c2451b52024439987cb03063c9c7a6829b1c55060e13083ef07e249542a58811067a075435984a503050ebe1d78feb1c523c8c7a08dbd16a63cf21d7c7810e6e02446d7439d8dda4c7c30793bf02460b3c16c800900520e7434084fd0a021c0c17d83af02c611041408361048d0ebe0559356873b00a42d44395a0da1412199c3331e920cdc79d433386720ccc7d3434b83ea0d2c19486ed27690d7e3968157101d0d2e09182cf03ea0024014839306f60ddc1be93b50696091c0f094b10656007c1af438b85fa0e7498f434b87264ed41be837706f6048c00d82cf05aa07d40048029296241a4195801f06960d7e9df836100e20a3431c931f05f6183c29284b30b6a) (ReplayFast.packedGroup 6 0x7043d883b3000243ac8b583bd1382333c081922f0abe19b42508063186606549a786b310f214a42a687ef183a023c8bc92e103be330a047cc2d047e1292031c509216a500a01ac00f00121c5c015800900322f3c015800f06c200640fa86a3006a02dc004822b04c216340319207297a2f2a031c4e70b6a09240a6844f0abe145c2b080630b42142422594bd12921c7ca8f8ede806b003c015801917a200ac047800f0456006400485990e2e0d8410b8091012a13442e088130f3e45c404e8239006a03045a4409d84c2496c27f40358012003c38b81f5006a08aa04ac26124b600640fa8c2b169600d40048369216a0c62048d4bd0455023e22f802a806b16d428484c50776252438f879506be045c089905103421492015ca8108ca080c0e0800f003608ac0fa84c5005600d4a9b8121131a1ae40478091002e025418b80fb0eea0d840fa83fb04f50256007822b131a0ee4a9b8509038216dc39490330cd21d3a048c1270b6e13141cd832b0d7e17a420f9032811f0ae41dc953703fa198c1c4839b0ada06f201ac1fd038213141198115211e54ec04e83770bb100ae007822b2a6e040c15c898d12f62a04130802b067e010c22684d3094626541b08a6914ca12d4535402b801e08ac0fe83b903ea0ae406495370206430c093898d12f607042db801b150200241be836103ca07749ed840d0e9e19b4259802b101e0b4c8288493098250043e184a321564954560402b846a298c38d8a68801f00ac3898a8108ca00d438984830e261c1c01583930d6a003c16684c501da024201ac03500561c4c38383930d6a003c16382af1502223c1f0808f0dbe0daa047c26106220ccc547894313ad00d601587130e0e0e4c35a800f058e1bb400482ef05ce00d40478325049a0ab40b08412811f213c0f281e1101e43640d940358726003c16382ed059a07d4262826107ce0c9c01a80950086097c0f180e6806b1c4c00782c700561c1c17382bb098a0c9454080d30d3a0ab2015c70700320e4c389802b04c1003e007808f07261c4c1308707005700d40c0819521b200aa047c7131502003e007808f0e0e034e004871300860ea400c871307261ad4069408f80320e4c38980f50e0e1ad41f083c90f8642ac1ca8a84801f1c4c1f08707011e003c1c987130246006435a888f151e1b143d789d6824700641c98713098a1ad423280ed81a6025402140d380320c3464c83cb0ab21eec3e190872156526429586f7151d02560e0811b0466423c04a816281231c4c1f0408f801e1c1c04783930e2600d60fa80b10766038c069400f8e2609840078035032d023e3898a80806b09840048019043600d40c781a4806b060400c90d9151100ae0fa800905c6300c61983b308e5003e0c090d907261c4c0078a89001232f2007c36104c20654389870707261ad40fa818121b2003c37682df0dd21bbc2629051039e00d41e084ab0b6e072401580430442089c0d9834b0a4e07942a4858303060a04254807f05fd00d60c08ebd0d263e1c19b8f74805707d482887070dda1bbc26280090b6e07048d081c903ce012c13d81290bba177c341841311aa54240188548801f060437682df07261c4c0fa8261001e00ac86c870706c241440e78035259612ba01ac18104c207d40e7842d036a00641d980b108f2300a015c0350e2606041c9826103ea1c1c86c81970056086c52c85631492064c4e94035801e1bb416f80350e26060486c8261032e0e4c38981f5064e0f841b783e70077046c02140358e2609840cb818121b21bb4216830d011e010c15591ae801f060437682df07261c4c13081f50012003c01a8247049a1c1c86c81970056036435a83e1211a2ae426b83f0806b0604376826116fe10b40f2835d027e010c376826107261c4c11980350e0e038c7d283371fb100d611983930e261172007c6ed05be003c01d839303ea00d201dc1810e261bbc0048247049a00ec27e852080771bb413081810e2600243108019079e1f0c85586db0e0e0364909838107e22f8c1c585532609003e37682df072607d4007803586c2073a007c1810dda0b7c01a803b001e27243898009048e0934047809106f603b406c81590f51024637682df054a0e4c0fa87130012091c42c85b706921ba437783270652048c01285e90bde160c3838459092a125a047c71304c2188400c81b50612063c4ea400f8dda1ba437784fd03ea4144155828f07260d240e590d90eaa484c0918421001e34b47b8858308e21a5c7b6400f88b602f40478c7b0b0611c400786971bf9023e09f87fd012100d60fa839303021c4c3768e5b1cb2073c14782ab054a364c71a803500c209443c3878b0f961cdc2678e5309fa072c86c877f011d13f63898009048e093438390d901b2484a267d28b1b260794155836286df0dbc2a9854b142d12c67788e25027e36d2257cfdd1d7e0cdc7d4435d9c02369c19b8dde834b0d744e94187830e07c435b4187830e292a0d0c1a5034112ae0e083c0892f16cc2a484b105fd125634185b3095e160a067c0cf05f5120e00482ce88f311cc5258aab26920b8a239c26103e211cc5878ff9203a44da239c26124b6328a232c0190436291a22ec707078106ce0048a67036642345324457a34208c431a86c8889b0c74551442d9f363ac419b8f76819b033406182de81a3034481d40d381a6))))) (q (q (q (ReplayFast.packedGroup 6 0x117433c85208adb00bc006866f2951159e05483ac81db03b42acc445075907de0fb90a48a7302b41d6452da2ea0eb2109c1eb0b1a37d4109852d0a7249b42de44278f3e06348938a7083af4a5c0eb876f084e40941834215842a131c1fd4557a45a0eb229ec62d01a914ee2e480048a6319241be42cf80520b3a295c26f01a5022e014808a8a4f033c09185218c221982285c651001d0eb644a850a81b748041d680da8a1700a45e3424d80520932282c02917a113fe11c81c9084e0e1a1f6c01b04a60a7c1f644fd829e0aa417f4327864e11e226bc719085909861a5834906720982269c029150107be0f7828c899f00a45e443a9838620ea04ac029075100260048094812300240484035801200d203ec00900f90cb6004832c820b002408240ff801203fa19ec009067912d60048770896700243ac44b180121bea237c00908dd0e0e004838283d300240f4430580120c120b7c00902dd12be0048798841b002410641ed801207b21a2c009068912b600487b4895700243b943fd80120ff2074c00901d112a600489ce8277002409d43b180120ec2252c00916f9128e0048762893b002437c4275801209d224bc0090e891256004875c8907002440d447980123a92239c00920151196004874888bf0024392445d80121c7222cc0092895113e004856685ab002416a444d80121c32216c009250110ae00490fc883f002481e441b8012186a1fdc0091ab10fc60048e3287db002479243e18012392a1e7c0091ab90f2e0048f5e877b00247a243b3801239421cdc0091f890e4e0048fae871700247de43898012391a1c3c0091ef50e160048efe870300247db437f80123ed21bec0090de10de60048e7e86ef00247dd436f80123f0a1b5c0091f050da60048de886bf00247e7435d80123f221aac0091c9d0d3e0048f0686970024766434980123a6219fc0091f3d0cde0048eac866700247ce4325801234ca18bc0091ef10bb60048fac85cb002475b42e38012335a16ec00907090b6e0048f7285a700247bf42cd80123f2a163c0091f090ace0048dea852300247a3426180123c22129c0091ead08fe0048f2e847300247be423580123922119c0091b1508ae0048e1e844f00247a1422380123ae210dc0091ce9085e0048edc842300247744203801236c20fac0091c6d07260048dd2838f002474241bd80123a020dac0091c1506ce0048386834b00241bf419780123da20c9c0091ed5063e0048f66829b00246ce41498012398a094c0091cf1048e00482da824300247df4115801207f41dc8384821b002478040c980120b6c24382dc8127106c049408b893a29fa01cc00919a900ce004865f05b9008e0048de4803700249888f7f05223d12007c0290036003c414401b80123e0400d8e830272379c782808b0219006e00480331f9a0bc4004801b001e00cc7e6808b255a008c24082f71ec2030c7c082f9095a140c22d8029065a3f1c01c82991bce0324997830d038a07e495d85d7015a094a045c08b003700247e0801b1f8d0436014800f0ea100ce004866d0065022e26085f080cb002416e400f801200cc0048fc700ca3d8409082eb0046057c0078fc080cb002478280091f8e01946f38f8102c204a2032c0091f02048c741824b0f161d1c39b829900ca04c403d8f05029239340b382e5017653945a9808b021a10847dc81cb0422418c27c8114829300240af81298d2e3f02091c00902460024090815100463f047c082f10d1e3f32091c1591e0904860048f04822b002401487a481db00243f340d98012356a06ac0091e05034e00482e4819f002401140cd891237da064c04701860352060c2ab10a902de01e8148813b091c06c824c812b17a42f086590df502467be8caf1f0501f62f285f30cc20cb2031c0e30f721ad2016c02d1bde3f442148fd4805b00b46f6842b1fa500b6213802c80830a547ae4035806a1a541aa40359f7e1a4c7be40339f023f1c3468fcc8057484c8ba875480371a44007c6971f0100260148009005600d41238041058e0b4c031826b04da006c15582a5001e09840488033084201f404a86931dd5025674e8ee71c463c2c05e886b268500ce02082c705a6018c15582a5051e02547778ee71c463b846d9813f26861cd401940958082018c15580950d2636b204ac5fb0082018c15280950d263b6a04ac063051e094430f878c812309ac1368e2509623c5c7718db50f4e0a6c047c42100fb01f4204400f808200ac0078179069d003e031804104da1e7400784c500121a9451e87168083010400d802b001e08ac004808f0e2d0106007822b0572024400d826100823a7c19c8f1e8083003c1158365012a181c3498e9d1dce18cc020409584c23a5419c8ef48083018c147804105663faa048c01b1d923b4c3498ed4811f023c0278774811f07d415c877526f21c641f6406380560c9201ac063006a00240078717098a08ac1de90bb23b640040e3866f011e4da43ca408f877a476c2a385412586006c2db84c505720b7c13586870a760a940674063806a002400787170012333c1154035801e00ac0fa84c504c200d411181c50456006c1b18063129e0aac07380cd06f21a1c02382de80c700240078717006a088c11590bb05ee13143d9826b055900d6004800f00562464115402b801e07d413080090056006411580350b6e) (ReplayFast.packedGroup 6 0x110c2a483ad0af60a0c31682d8808f17bc2f985e7008e007407f812302a60bfc0ae804f0be619bc03b8075050e118c29b85b109f60eb43168549050634ea027c0650bde17cc2f3801f002e143c30c804f001a030c1079070818701942f985e70bde186406185c50a6d030e09180650be6007c24685e70bde186400e80ff01860bfc14685370b8e13f40b540c38246019431d804f003e005c2f9800d0c4e0b72027c0650246179c2f985ef0c32007400b802501fe013c2b781ad01860f04071830102a614dc2cd840b0059030e00b801f038a046c29b404f8a1e019431d863d009e0f042db92ae809f019409185e70be617bc30c801d01fe0c040a981510b9614da013c01d00ca18ec07f85ef0be6179c091804f004e007c012850f02ee05e419e80c3035a05d48388619041f16c429b41ad8be6181c0ad830107a60f020bac5f30bde01942f38123004e18640d680c3003e013c31d8179067a05d400e80ff0a6e046c1e080e30602054c016411b823608ec1f340c380ca18ec07f8705003a179c2f985ef00ca048c01381770a1e18ec2da881f0c3218f42c1801f009e05e419e83a5077e030c0a8811f0e160c64107851281870efc1d280650246009c0bb863b0a1e18f42da8583003a179c2f985ef103e186400f804f02f20cf407f82ff051a030c260815f041f05e438583610b4e068c216811591220c0a061c5e7003e0a340bb863b0a1e18f42da858302ea009407f85f30976030c08a41ad8a3a102a08ac5b50e16091ca2687288187029c0d0816b0482169a013c5f301fe048c027801d076a0bfc013866f00ee01d42da804f206606b41ad820e808f1864032402780ca17bc2f985e70c32009c07f8123009e17cc00e83b505fe019431e85ef0bce177c2b6807700ea14dc2d893c7083615ec2a440278246013c00e80ff0be60fcc1e0853701fe17cc00e83b50246019411d80470cde0c3c2558462803b019431d85ef02460e34319893f003a0454197870b04ba009c02780c3035a462411b9512804f16e41a88479073d00760918633003a01942f380ff004e181c17f84fd05190cae00c84330c6a1fdc35b40278d2a01940918633004e048c319801d0bce0d6414685be804f24fc2f985ef0bce009c021832b085a0f0c448861b0abe1aba34ac1230c6600742f382430b7e194e1b0828c84bb16c42cd825c8c67195c032438d80ca195c03281230be617bc2f380270c7603fc29b8705071a189e30382f30b7d0e3603281230be617bc2f380270a6e18ec07f8705077e092431e8cad071a187e7768f130d1a3c3a303c657029d030e02785ef0be6179c06183b50d5a3fa22fdca47003217aa2e7c0d301ea057403280c7104e043403280d3018e03d441385cf1de21a5c78b45cf8d221a54777402d805a15622c3c587237d0c0e31386070bf60c0c2ec42338466003a0c4c2e703110e9e1d38560888311041d643198632128426383ed8ca60064561436b80320762129c4c10b9212dc082c13f045503ee1b585bf00a20b2416b800f07da0b4c129818f0c3e18cc2e78129018622ec08280fa87db0dac2df82d7001e1a4c06a85c908c60d84126410588b604121b5c15302be144c1b582ac870b1b1c1be43778d26003a1b5c2c905ae003c1b582d304a6063ca8e812886d71a4c06a423386ee0dac349835c828b080c06a84290709050e0e483ed05a505060a18145047205040fa4145828a04fc11a4143839200140a1823287631b341d841339baa38e40998e7a8def1c1429b425fa5a6010a0b1c16304bd146628c82e904bf097c02142958c3e0a5495e46f38a7e1424205843c8a27118c289815b0de6003c0af80348de7229c255451388c6084428988a70d11144e108800f0a26080c0ae86950219144e108846305460352111c2230702144c16643cf879e1a4c19243ed88520e1a00dc01b07da0f2a023c0eb02ba011c34387928d130d2c14f80d48d0b04341c2842501a90dde344868505a50da61b4837708520d721f3c3e70de5174e2e9802a8a631aec29846f181a64f040914415882a0eb2377c0d70f211bb613880648c1b0bc40914245826a093c306877b016e1e6c122442ba522511c307842b06861492374c9dd00321902031c2f1019d00a60148062813b00a404e439f80520e7a1cec0290739061e014818684ab00a412a41478052051a1e1c029078504f6014813c8ac300a42b0431980520c62149c0290525163e014858e8dcb00a440b44a180521282219c02908651b0601486c081c700a407143ff80520ffa36fc02910fd0ade01482b68c9b00a432646058052181235ac0290d690e9e01483a680d700a403546d180524f8a362c0292695092601482488d7f00a445f42478052091a1b1c02906c5090e01482428d7300a45e946b7805230a2358c02918451abe0148ba08d5700a458546a9805224ea34ec029126d19e60148aa28cd700a45d14669805228b2333c0291619198e0148bca8ca700a4616464b805230da322c029145d19060148a2a8c6b00a4519462780522e62310c029154d186e0148ba88c0f00a45d345fd80522e222fdc029140917c601489468bd700a457745e580522c3a2f1c029162917660148ae88baf00a44f643c180520f022e1c029179d16fe40782ad08c516f6190833c85630ac423145a9865a122c23740318a1200c43aa445da96e)) (q (ReplayFast.packedGroup 6 0x114409581308993079412141e183c2090a25dc62304ed1296116839e8933139406c4497a0ce04ba246c61108fe01e498f447388fe101a082c211020a080a1a1c54707190b0e032848b02450a6612c8807073d0a5e0f78462818f031c99d4217900e02d20f7c21100a21a220bcc17903c60d0c4a7405180a207bc10b82cb0919085e0f780510d4a0bd4175847283df085c108405184220a3c1a081ef052e012c9e1805083df0d040f78f3880a30d041478051019e0ae40e74051851e0d04108805104f6177414c81ef052f0a5c15182c283df17842ee81ee852f3b8414b8db2853308441479357042f085c14c80d4891b11cc10880d505ea120e346834e88e7125c0d2808a88bb1054179838488b30e34054839e889702b42e5440588a210121bdc0f506f511162cd8085063a42b2221cff1267510ee08f843a887f021c272853a887b0c7498e443b882a0bcc25e44398226045c3274437847600ec0788162886b0454215c3f5128910860ad810c88371b740b5441984b21522138c27104e6185220bc22d0719010e0b380430076091a1f9c3f3023e059a204c415073d101620a84b8826304c4abf40b3826202ca201c13110110f4e09883d2815f04c405743f982621402097c131025d0936098892e849304c41244243826209320b6c1310485010e0b6804282d305a402143038606010a179c2f3008502860508042815702ac02140998132010a1fbc567008503d607a804287eb13e402143f389da010a1edc4f30085054e0a9804282b30564021415f82be010a0abc157008505860b0804282bb0574021409f813e010a08fc11f008508ee11d8042812f025c0214117822e010a08ec11d00850446088804281d703ac02140f181e2010a0adc15b0085044e089804282ab0554021407f8a8601fa1ebc54b0b0d02ce21080b287a7108428143b58842100a1d6c42108110ea62108404873f110c1d6438d887a0eb21c2c43f07590cee27483ac865f10ec1d6431d87ea0eb2187c3f907590c0e27b83ac85e713c41d640a181420eb216cc43907590b5621b83ac856310d41d640ab81560eb2052c0a5075909ce1fb83ac813302641d6409b81360eb2051c0a30759096620c83ac845b105c1d6421391ae133a106c8b903b10686334801913bd064635b8019157d06261398634830b231435c4173899217c207ec4d501f905be36185d0827f0cb40b7410b84b20622083c2b90365030e00c84ce8173006409f80b9263a43640c083ab00f2133c26d933301ae1e5a05cc13f01861b4c1dd87070e0a05aca5e866d02e6042c1168107216a42e405c83ac820f07ac2dc858d00320c6434e86a90d62170410988130f3e45c41058191030a041a085d4bd02d60eec36985b50b1a0064335920709a2084c021810302161abca7682b101ae1172085c4590a12168408590b9041a06841d48794856353b406b846482e70eec22c870702e62264215827108bd04fe2dc813e853b16342dd829ba16a0eb20f6c3ad09f6010a09fc019059e17ea053c0a7008504e62d2865f070902b627a83ac80f302a412b80590c2600c4909906301f202b41cb905121b201e4a94855d03da07ea099c133053604e409f8e0c8537363409a8d9e83db0a941cb90d92a521c440f682b1230507ee32c829c83db10842a285430ae616cc36282d508860df42808d1318da07ec16b81310536322203cd21300b2184c07c839720a2095c38890d920c602a423982cb03da15142a185710aea16cc22184a50a0205e403c83b50ad907b602c861301f2484c239839721b202b483180a903da10d41589032853b18641be4035806a003a0f6c2570f1e0b041a392ea826f04dc0b3c167008502b6909852300b2184c07c8361089502a602680d10152184c909906301f2148c056844a81530344054829d033902a6068804d05b202a40f642d981a2473c14ec5a3187d0346068829d009a173c0f640d1853a013432d819d2b0603e4284843b05b2156c068835907b5034605584630e22034412c86df0dca136c39640d181324364430855b0a1219bc32786e701a2048a16cd583086e10ec026865b01f2067485b836301560b6428f903285b316c42b885730aea16cc64183d68563147c85b429d809a184c07c9213072e0302143c6f3075a15ec2bc8d371a72109416c40cd80b200340664283888a13fc1d6425d85d216fa107c21d041d090628c85be841f087c110862483d3150419d41c589321ac20d6c67909a218820bac07b02c505ae54680190a09054680683ac823713bc1d641158482010a073c3bf2a6e120c178922e803b0af400e40c38b7214da03ac31d0cc5013e7178e050496389a023c5f70c6216f2013c45903d1007609185ef01fe00740138047009e0c043d483bb00ea05740af84c1074a1c2c158836106b2232c073811480eb011c07f801d0bce17cc2f7806502461ab431e91c900ea056c38583190c3d01d6027801d02d603fc032863d2392011c3d482ff0bce17cc2f7812301d603c435685b500ea0c641238005018600bc14383a908c634e414e8cfe8187007c32940758e16011a027c065008e18ec07f81230c0e16fc1798704808f007407f85f30246013c02393cd0cdd011e02385ef0be6179c03286190a6d011e2d88463003a011c02780650c7618f407f85f3024619bc08b936105fe05ac2e3828100ea) (q (ReplayFast.packedGroup 6 0x52c23781f703720fa40d4849283ef10e4149414b8032175c0c4814b200607da0dcc0010372158c0c6830710021dac388913d02d506e60e691c51b8606e20ebc12b00020fd42ac82730b5203d425184a50ced04ae00083f5025600d20dcc0190c6a0c1c325412b8cbe05ac2cc86570cba192407a815108de026405081550002008408a80710b6204ac46181a9001a011ca4d822d005e143c18f81b3034a1aec1d286e1108e40fc2a481b7248217ea0d4c65f02d6166432480010032022c0c386c30dc2211c42890870ed244f40c082930e16052c8a0864b039a17920a5c0190bae31940c4412b8cbe05ac2cc864901ea01c400c8123055e0ae404581870d861b8442388510f5a1da41b9913d062206041a840218002054408a820d0002054408a807100320654010859b00ea0f6c0a586bf03521aac0dc80eb0e221a840b58fdf025611dc28541b98b361c441cb849c8353047c1ed859b080a03d491c81670d4213b4113414b80020f6c0a5808b1be606a40d18fdf0e22166c08f82b90372075c2d4807c83af0e8c33d867f0ced06e6a2386ec82970004388816b0b3237cc0c0807106ca038c395402180ea0654000801907b6047c0f9802102ce03d420480890371008608f800107b605440ad80210142101420a838d242637dc069402182a2056c237828f0002047c1ed811500e218b4113814b016a007c09583a30afa15fc321867f0432075c010421988de0db408383210bed052e316855500f601c400c826f02460ae404581d7043206ec13184bd081a10c43ea87dd1eb61cbc0a5864a84c70bac39642278b3a48e422891850169086600080190bc6158c35585ad02de04ea0ebc01909b21aac5f183a703ad06e600284d9099d040600c822709fe04040dc41d38a16084a0c5c0710bf505d600080190cd24324385863482a30d6414b412d81560a5a07ec215011501c603880fd02a2000401d832d02590546000807107ea084c00080fd0a1604ea07ec071000203f41fa823b0e2218140b5870b07b6006433184c10c9200ec9c2815101161b440f886e107fe211c283874d042505462cd94471fbe07b41fa840704c610da07ec00101fa04ee388816a81fb01c436d80fd000200ec03e812d847605a43c980eb01e21a1a084c23b0b9615ac08e84b90a8e1e4a07ec001047610aa038c071042604b407e816b0f12022c0c58109096a1b549e381d2821337cc00040fd825a000400c80fd030237cc65d40fd81fa137c000810907d23f7c096818a821303742cb800100321bd404581f1220a1d9c3f293f308d20424331412d80e2084c14680dd09be164c283800101fa01c400c812d011607c43c4954d02d61d843b3859f0fca04ec331811b082a116209dc4490e9a14c4236412d8dea157c0b54109888e04b40a840fd81fa01c40ba818b02120a141094109803206341ac864107d6118a07ec0710002166c85b8fdf035200042cd8109080d01c60ba80fd027613941ac807083a70ee425740718002118c12680708277000414d80ad02ea16c40c5813b07d209cc0e984b50daa08620e9c01903a61d943fd830703b1074e04581f1003245040ec413b841605ac000870b0536062c28380190276022c36881f103a6450414641d380021674056859900321d843b588530dc219245bc848f0cc6111c2d581d2827707f400080ad082e1674138865d06360ee409d427185c2123c227845304e219da14dc31d1fbd0a4e18e8ccc843307f41dc84b5027615e420b822d05320c3c10c80af073d0a360ba836a84171c4400040fd80021c44000894509d601d40ca80010b3a112c0b5817506d603f4104c62d03e70d6423140fd830a13942078555010a10c43ea80fd240a0f5404541958e16000204dc09b005d05d6000823706ae0a5a084d4470c26019406380d281730ae40454071810e14ea000c071000205ac05c80190bfa145c2e140df86c2118a058c1c123990006383800100e30d6c06f40138ad615f41be40018172006400081950bf90006058820b0412037c05c80011ff20f5c124881110260fa43cf9563011605d410984db03e60fdc1b08071074a11740848103002608b4220401388ba0ae414982ff051a01dc009838502be09d2149c6830bbe03fc32a827b01e21d5a084c001003204242f183df0ccd01c615c844d0e2a0ec41ba85e90bde047c3418070841700642fe420981be0d8414b40df81be08320e1c1c30831081637a808a817302e427441758cbe03d43ab40b9803205d405c418b803232ea0bac01919760d940ba816b0e0e43640c095630f3e204c14e8395052505d61b2858d02ea062c3cf8813111617041ca8c9d06320a4c340843a831744f40c0852502ea1b0c36d858d0316003ca4586e10c1e1544428931f2156170464e843b0631062e36d80190b1d02e604580b9197505d605c808b078e154414d40df839613a40008247052e13a484188130f3e00042c6801901be022c0c383d10412082c06b8175031609a42fe418b8aa6034c324948d227205aa0bac4e90002420c409879f0032037c0c391411975037e27481cb0002091c84188130f3e02e406f818d0692081437781ae81bf13a405c80010aa600642f281eb2466062c274908310261e7c0e58001048e00641ac85d9075e0634aa680d70b1a212406f810302e913b615d85ae89d300642e144d1880a) (ReplayFast.packedGroup 6 0x21c0e4406f80f601a4134806f08c612d40b6820301060832037c26900d2093403d84b500de05b4296406fa6a6118c185821080d301bc07a807b04d2156c02c86130062095c034830308fa11c41fa80af075a160c0fe800d222a091c12f406981ea01a40b3406f80f6156c02c803104ae03342b781ff001a01bc0398548815f058414b4069815e156c02c8257019a003403487be819b03d42ad803100f6122423240af81ea01ec2ad80590c2600c412b83ad01320334232407b84d2156c02c86130062095c35d85810da618c409e831d045a02bc07a83030ff20b2c09f852d086a118c2a4839f053206dc03d81552936403c017831f034a0e940808151013a1df40c4809b0a9e0f120a8c46302970c2404e4101820203f418483c516e2153c04d413f8d9a1b4c29b40af8c26095c318813d045a09a42ad8059006204fc14c839f06b602ba0a3c4e709aa0fb209fc13d0d9a1b4c0568536827b184c02c83ad04d204e68e390b8800300049b14117800206b205bc001016d04560008254820300041f140fd80021b02079c0010e950396000872681c3000407040dd80021ad2068c0011079000e00080028187000454440a180022b0204ec00109a5026e0008acc81270244090868d06dd016e3fa85368067060c0b34013819e104c17881368023090c08640098012197c01a4009802600cc00482c920a212ca004c0010022197c01983c300b6118c21e84b10ae615e426280090b4a11e4069834501ee18540d881fb062604f202dc03308c6197c316805b01ea12cc82880d280b7028423140338e2200040098011078600cc21e809300b611e2049c303059212cc1b0832f00e3090c08240338cbe04e4009803301ea034c1b0809d0556058c1788232806700041e18011006611e41a2931d00b500ce2d2826d098a002404940138b4a131401980710012004c136809b0e221314049c1fb01260f4a009c5a50cbe00cc00980e500e209ec828839101ea118c05ac62d01430c2c169409b8cbe03d40674071800202b419d83030cbe04e425880130d96026c1b0824300e2084204dc5a50cbe00cc072827b0bba1a0c1194071861a134a02ec3ed23560682008c4c500120eac194400180220dc400040478146026a00cc54703b60e7a008c01100320d6c0ec402180ba04c2008c0110032008402385351976062c0238011004203742cb800103d606ec6f981810eb6372a023c011004203742cb845b00e2072c0b680010032011c331870b0e2211240b5832b24ca1af430b87e2808f046c26f810c8043004403881cb02da000400c80210186503c331818b00020044388816b0e1600640f584a702e206040c68df30c95008603880010022072c0b6852d0425004608082130002011c01080110142146c09d401182a201c400c80f3030e000400881ed0e1205ac010815101e603f2050c021098e11242cb8047000200440f6810102a20454038843302e607ac050816b1be63f7c0c0843907d203440b380d723e2081a050c1eb0042131c05084490b2e0004023859b02021b6c3288df303023f7c1f484670fc61fac81f876b252e44f410383a50116035c2578347093902860008151022a0daa023c0010e2205ac3858101004201c400c80470bc614cc355404780e200040a8811500420404385801103da1c440b58047016a02841ec85ab093600640f581170322192ca6c842702de0e943b7808b280e0ae40818167017e0c0416b80fe822f1af42678cbb0a0e180a05ac3d9093600642eb86410c8a06240a381eb022d0286000870b0e2205ac08083d90042126c0a8811500e2006405a81eb014219043228189028e045e22485070d7a0f3205ac0190c9a003a050c047000200440f68101073e1034385871102d60f6401080190142142c0c840a1839a022c15c80cf0b1e133c06b841c808f000400881ed0202008424d815102b6011c06980cf24261c2c20b82bd0451011e000871100e205440008115004204040b5819d02b6004404c80a102aa07b400c870b082e011c0458187042a02d2023c46f05720db40238123054e336a05ac0190d561ba45f183a7298d00460f9862d0032008408084cd0022192424d800102a20454385871102d6052c30e916710621a6433a86b88023065400081510b92171c09f8101041605ac0f9828f0042126c08a85b1099a045c0a580890c3a00143eb815b016a1e7c06793130572022c4038e0300220c920a5c01902ea190209fc0f10a5504ae90983a901e2034a08bc3831fbe101c2ee85df0451041e1dd808a8203000438580210256103c00084cd01ea16741fa810101160ae43c8836d0aca118c3168107027e0eb2083c0f50572033c32481230aca128c2378ca509220e8410c844708aa041c8db831f0cda00bc67a811705fd04fe00088850b52074409580f502a2045409f88850b5200046f980f507ea052a080c001025603d41fa8151022a11bc08081d11be604fc0a5c43902cd04fe02e867309da02d2080c0f50002008409f85ab025613340a583f502020eb40268166827f17742f0865d027d052e0f88365000216741fa801906f61244249816b088e19242cc86d10dc20fec402410180e205440008115004204ac26683f50662040c0aa814b000a06e404483e908c609a4080412b81ea00041fa802102a20454038812b032a075c04581670206)))) (q (q (ReplayFast.packedGroup 6 0x1a341b4406980d2118a03cc15b025901660ad80788077116c07a803b0cbe010c02c808b00fe002c16580ed0096021429b87030d02023c1bf8121032e0bb411a85ff06ce02f400180e506661cf431687cd08c622141cd9047014e233c172408f822e023c16983090556118a047c697070e07d40c780bd01c1021607a803b00b201fc00580ed05960e8402b8ca50946167438585cb04761c040aa83c1017d01fe021846f0c1a048c0b3816905760bbc175801b08c6079404b809f005e4004123870b01ba023a02cc04301ea0ae409180f500760b2c00583a100b2015c652846f0cbe0b740d982f90776059c02585370b621674380807f100e15240bd802e80f30a5c34280aa80ef0ee40fe86cf04610166089949a80af15a42bb8490807703d401d849280a702ec122404d900e04c2018c327073900a600680428027048c1748032801b00a4006801300f207b2014c0130e22003400981ed015a002c30785b10de2014c205933b018a166c3174013801a0cbc005804d04ba002c0268013001a0cbc01882ad0052042c307807880530134006832f001600c415682e70572004c03c802905a204ca026c013001a0cbc005804d00b20fe42d9867f00624bf40328123010a183c02b80530a1203e403b40318062118a042c0650816048a02cc00b009a004c00682b10246014c02c933b202e0fe202cc00b00b101de32c844280b322ec09140578c1e4c7a026c47f09020b7a018c00b001a0cbc255401f86b60e72009c01f08c6004c0f7401f86b20034197800b055a004c1ce801504c20e7421683610e31005628c81228027002c0af80d3001a0c0c00f86eb0dce0bcc091864708de0564158832f05721c1c2df82e70026118c1b0828906b2091c16090010d4d004e62f80dd0026091c2c881dc802707a42a4821d0b0500360058015001a0d140af80d30062015c009400d80160d140068402802b002c00a804d00a6048a026c03100c900961ac80848027034c307801321b20ed200ac015002e00c400580d300f20092015c06903e50056005801500a60134120401584b6005402c800d001600c401783450056034c09588bb02ba16fc85b807705d615ac25f9350810b09841ce4015802a021202cc05900ae0216018800b010a03ac0694085806201e202cc05700620164005845e80b3015c018805900f3002c1a2802a80b3015c018800b00b212040ae83a9080e0cb42f083dd00f24ef414b40798c9e10b41ce405980ae00c401dc00b01a500c63078472801b1c44006402b81a6019402980c6804b05742df82eb0d49008617585be803f057c069860f0de100360b5800d03a6002c3078013880e014c378400d868a002e1f4861300b2020c01d800b0982003420383ad08fe12041fa84eb00260c341fa825300420722009c1d90cc61554042840f085e1f5481f81d5108617ac067802107fa14ec13c400d8016130401d802b00f202b408d81ed24261c2c0b5800d061a12da006c6b9099e146c331400b8c26016401d85b1010600ac03c80310ba6171c006816d01264bb401281f900160c7499d90730182004a005c03b010600ac04992ed003e00342e980590c26101c09884e5001611140ec830d093d024e02c802b0106003430983ad0076174c0b685c70b621c2c82880590062095c155839f08120a64107809180fe010e04980910d2e1a3c1ae400d8c2600ac060861300b20034204840701ea0fca006c03b0ba608ec3098059010600341cf8407075a03d409b9035251a37ca006c03b0ba6171c385823b0056184c02c85b100f200c412b804300e204dc17c9067082611dc03a83c1001a41c4338822d099a024a021c03b0ba608ec01590510c260164018804300e204da021c5b120ce1c2c12b82a50086038c047c38f062e1a5c1c94043860a188c3a7403b8106036c01d8043007601c616b8034808701c4021403b810600ac82882a501d200ac06d808320a20a3c07d80710076020c06d802b20a20a3c07d807100f214dc0b5805901fa08cc00787030ca240040d5808f0606084a047c0590c26023a07ec2cb091a1ea2074c24701aa0844349868d001e12341a740db8056184c06040cd8b9203ec17b80e8813309242db820f0b05020e01588f080f3002403c402b86b609a4231808300560b3c034402b810609a423180af010609a42318069005601e40b5861300b2484c20380830426194404c82b1005609a490980590062095c364839701d604445bb8867001d026613484630612156c12b82390632105408e85db2065020e01592130b360e5a034c24703dd00ae041861300b209a409c83ad015a00ac8e3835b00d2156c01887110e160a6404c834104ae05b43d5820f09c600bc36b83988133022c04c846302d6033418485fb213622040c440cd83b217ac35c80cd01b6105426540cd83b217ac07e80db0d7102661fa823b0ba5020e02c82690106184c066408384ae00c402c835b010604043098269238e0d040a882470f560c0c07a855b02ce026409f813c82a3091c15b821f0222115a09fc225047904f602c80310a92085c16a410184d20a5a041c269052e01ee1ad824280df02bc231406980de095c02c92890062156c03d8101005e09a4034808304ae0164017855b0062201a041c0830385040610080ef057e122406740cd82720eb2057c24303dd020e23180738616) (ReplayFast.packedGroup 6 0x34020408182b2118c28c82ac808312ac0e48143070e100405b40018c02010405d8001016e0cc4147862d07ee0d8a020c0270252055c11c40278d2e0104040863f004e01d41c3402781020b4416586970d16130401380171c863cdc6ed80f3000e21b2040c691001d010601380810d221a5c2ff8425000639041648f35098204641f485590156118c175804081030b4434b85ff084a07d4001c02708c200fc1f7905d000501fe20a838c80eb01d4307804680fb1cfc05b407b8ca2008a029c30d00a6009c25b405380f6090c0f2809509ce01ec124824300a601dc23181c10b6e001404384630ab20e7c041853f04b24f6c13e405380a601ee186821080ef002403b800d082a1102004c009080501de00483f880eb0024054407380121bc2038c0090a4d01be004852080cf002403e406580120452031c0090941015e00493be80a300249da404d80124eda025c009029d0126004931e808f0024330403980121ba201ac009038900ce00484ce806300240c8402d80121582013c4df0047002410940198012234200bc2d100dd004e140935708810026004801700c6167401989450026006401a82570016019c1d084930922156420b84550096077c29c86ad008e05fc13a401380c600244a280170046009c016843f08c6004c156402d80c6002401981e51289009e0318009128a16742d8802d002e008c00580670742329402b84912206115424b8137009600c401383e5016500ce016807300c500c603185b1100d00b600b802d0052002c3068009095a008a016c0310012005c0168537194a0efc37b867d0102015c2db8023028e00440e08549007209dc093806d006500e60048023005a00c429b8081028e00442ac853908c60c2c11c402d805a00d600b8009004612b400b80090c1a010a016c70b0012005c4a2823700ae16dc011802d0282012c026402d802e00242ce849108a215fc02b809100e9009e25d87b70099005e0048017091600d200bc0630e16005c028846300e2012407780f70012197403b8065045e00b49de8039004d01de00480230a7e12641c6406580a2118c03b807101fe018c2d880f70046201c032807b082a0d84026407b80e2018c2ce80090b9601dc07b8023201e0e3417b807b0261019603182d1009216c403b80ef004617b434180bf0dae188c8f1849680a301dc031859d001216c407b8023051e0c2c141801708f60a1c40380b3071a105c20a83b6809301dc17a82f905de018c2ce80ef01ee0024011807100ca16fc161807f0b96079403980510442012426883b68093018c2d88077006200240118623071a139402480d9103d01fe381807680e3002403840638012008c03f801100c60c2c06f407f806214dc03b80230d02051a03dc1e50b7d01de004804280e716740048073004501d6004838c80e705b42e5406f85e200ca033c00900160b2c2494063801208e2018c65f002f00d4004c0090062118a004c017090e003c0048361015a16c414780f700460f3c119804d0199016e12c84408013008c004805386c2090a004c023002e0024243805307a614dc34086a480a7014c0118017090e0cec108830d0bea170c33186fd0bd5014e00b80f7090e0cb4029800986b20022028c077011501261b286d880770cf40454027804e022a01cc36501b900c6018803b0012008c01c835b015d00ee0188023002e00e4057830b090e0cb407b8475090a03bc00681c906b6021c29b86a3088216d4145853f04b21824017809902ee079a01cc02300e602b2018c023006202b4275803b03dd00c6018816b004602bc1ad80088063008c05a80170db6121c19680ef004602b416c80af008e143c0df805a802f00c400b865d00c619741194031802e197406980390b92003400b865d058a008c1218249016200c201dc5c907a500e600b826d00a2118a00bc00d0966012400b802300de04140f7846300ea019c17180390a6e01ec0978681007501ee15d80cb0b5e033c351817c80eb01240118149042204d4115406f88de012400b802300ea005403d83d300de014a03dc0810a6d01be05180a500dd01d6024801708de07bc231826b00a71ecc29b4049802e008c1218249038216dc0068031077e02041e98049098a1a8c0738705082214342a482d906c228f42318281039e203a024c01700f6008a018c4b30a6d005e2e48017020a008a00bc07f0062005c1b085b1100e192427580ad0b3a130401184630c5a0c2c34f88370fb601d4132854d016640a406140318b9200e200bc0ad0046093400b850f06b2253c0608030802f008c056824d0b62013400b8049009600c60298359006101fe056807f0b9214f4231407f8556034a029c2b90191008e0118052802b00542df403b81aa120c108402381ea0a3c011803b06060354108822b0c561a4c007847f028a055c0a480bb016e0aac1a5405388c607bc011c07f00a600ec18180230c5a118c1fa8269001214da03fc05300760c0c011862d08c605840ac800d010a0b2c03f8703054a0bea042c3770285008e029803b001a057c0ac81610606130422d814300460f840de83810846000c05d805f0e7a1ce439190610e86021406781930c92173408782b50c6e46da042c05f059608cc175827f0795014e01d800d02b205840af83030b7e0324175807f028612ac1f081bd077a014c1c0407f8286)) (q (ReplayFast.packedGroup 6 0xc242544003800a0004308804900160b2c003805702d600340018cbb238e0024254400d80660004037863b00160b2c308825700a205ac7ef85c30a4a01541a691c706c219940ec93c70076154c30540098016095c28886b300060e7423191c704de0d0418580090c5a088a004c1ed0056004c27182fe800b00043088008800300040038051000a0ef41ac839d083e0cd49e3833e800b118c02b801b26ae12aa001ccbb06b21acc1ce4001800a0e74001866d06b200a4231862d00ae004c010868b000200740914005800e000c3468051047e0ce419a82db278e0cda001c0070c9205ac00282d100e617e4307800d002a0084000801700220e7400c800309c213340318035003e0d64385803908c600c4084830901120c8c01640038ab202ac23183091c7e000c7c4401989b215640558463061238fc2308f88802f00cc01e8120802b05ac00280210982192400080118d32008c4179079252602e2006c2d10c921acc00684c10022000434c882d106e0754855801507c20b4c1de835d06120bc400b81bc802b13040198cbb1fbe170c98d92f505e614a48cc86628023014c65d8fdf0a4a006403b400d8d660b440068001004e014c65d8fdf0a4a00440f081e30029003620f80ed077a05e419a833e800b048c002809d00a60034012805901d900960af815d0956118c1b080250662135a00cc17903c6090c216400d801a183c004c04900850016091839d000a006401b8009005e03b40298420805f014c0af815d028900ae1ac835b00d1002601b8123073a001402980eb01e200240af815d02a607b4033844100b6151c01783e7033e00aa00cc123073a001401b84c100121364011400980a601e42ac400580ae05ac01980190092183c0048005098200f626c807f00c9001601985950066048c1ac835b08c6076400e935706a60a04220803d011218b4331800518ea059200ec5bf02ba1cb2004c0190092183c019812301ae192426f8009007e1f8400e403f8066137c0b58595092a1124331841506b20d6c231838d023602ba00cc16b0066165409180d70c92006426f8009007e1f8424a84470892198c20a8557097e046c0258076807f00cc26f801d905e1a6c18581f2801300cc26f80090fc220bc1048698801300cc26f8a0b08d632ec1f481a71fbe0024008401980ce05ac00e80330b2a00f433184d9024603c4075811f06020e9400c87e30fc2421c40994ad26361ae438585c2803300cc26c80190246035c3248a0b092a32ec22381250346149201ec4d90892130c4258494803b05ac019859500ae00743318065089200a424a87e303aa4a9c081835900260bfa00ec01d082a0bcc23b838c803b0bcc2ab4007808a001c26f801d007a3c6c45684c8807b3f8c4568076803b011400e803f02461924020803d05e2071c09a83b2807b19b400384df1f261a6c41b8ef52156172401e403f800e137c01f8463003a184415582a505960124314810505fe0bf42e4806a808b0074166800100e218e4020c2c70d1a0d7a01fc14b058d00f602983950b8500760b5803d0b2a007401f8813009a035c32482c70dba0a4429b884710a21fa4166868d053e1a5c1af846309ba48a41b0852f0d02017201ec01d007e204c026816b0066018c16382910b1600f418485bb008a0e2a00ec04d003a001c01e82c705220b341c586970eda0e6c0ae82b2803b00fc3f7816b003a13641cd80d70c92136428a859505a200347ef8cbb00a60f6c0a980a10986112482a866d0dc6026c18086c3020d00760b58595009a0b4406b80570c920074023860f008213040f6811b00a6198c22486e30d7a1c2c35c4041803a16c42ac8343071a012c29f841500da0104385868327b60bfa020c28f01560aa426f8f651eaa3dbc74685d51fb500fe83c8649083500f602680378c1e0074023402180a60272003c05300650006010860100020a7c00380170d1a0b440138355046a00341c4824f0ef241d412582eb07e1005e05d80b6800f00043468017006e055c0b08e69002e00dc0ab800100420a7c30082d1036a00f405b800705d60a5410d4037802e00340008021053e1a34168803f008200dc0278429062a1de483a82eb04a239da027c017007e053201bc2d100021a34010829f002e003401f80410c020bac01b8d831b3200f405b8007052900de3008315006e1e0439b807d011a018470340419b463a1c7478e11080203ca01fc00100420a7c16882cb0101005e01f8017008500fe013804f06f1008631f802100ea000434682d10596009c0208f531c5a3d2c1758f2900be00fc738405f804e0104010804f82aa0432020c02100021a3416581611dae00840b0863f00ea0b2c76782eb0042058400082d105960104763803f1c350106165802102c2055c72f402180021a341658041009e00340108198809f000434682cb004e013a020c0010d1a0b2c0138041009f005c7a9404180021a3416882cb001a010402f82eb1b76013c6cb8dc11b0e36e401fc03f04ce0342027c8bd009e38147368b531cdd013e47587310e6641d439d80d1009d017e3468f4f1b8e39cc718803f054623ac9f480d080830b2c0ac85bf05ee3b5a000c2cb047e0b4400080271c7a01046c481611c39010600082d1004e38f40068e3b08520a84663805f1c12056470e40018002010414180170051010600086010596) (q (ReplayFast.packedGroup 2 0x272004c5890045001e1e4809c8007000c09d4005872a008a001c6db000300040b5807b001d00060b5864900a2001c00082570c220b2c037800b009218ec0018005001201541a691c706c219940d793c700763f7c3618537215a1c142c283a527ea1b82004c00b0a4a030a002c00b0d660e74134834d08c6) (ReplayFast.packedGroup 1 0x180950002003c002881d0f8a0024102800d000d0026004800a801f06143838000801b21d404e400b8336)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32731 : (runProg 6 (evenMask 217) (s32731,get4 s32731 0) p32731).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4481 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h22 h27 h30 h56 h64 h78 h87 h88 h91 h92 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u123 := (R u128 (R u124 (R u92 Z3085 92) 124) 128)
  have u122 := (R u128 (R u124 (R u92 Z3091 92) 124) 128)
  have u116 := (R u128 (R u124 (R u92 Z3096 92) 124) 128)
  have u108 := (R u128 (R u124 (R u92 Z3097 92) 124) 128)
  have good : Claims4 f s32731 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3715,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u109 Z664 109),(R Z4965 u22 22),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1775,Z5710,Z1775,Z1775⟩,⟨(R u49 Z2526 49),(R Z6879 u122 122),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z150,Z4084,Z150,Z150⟩,⟨(R (R Z958 u23 23) u27 27),(R (R (R Z5128 u27 27) u78 78) u91 91),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1982,(R Z6038 u16 16),Z1982,Z1982⟩,⟨(R u87 Z2833 87),(R (R Z7140 u30 30) u116 116),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4476 u27 27) u91 91),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R (R u87 Z1198 87) u88 88),Z5259,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R Z2099 u120 120),(R Z6330 u116 116),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u128 Z3241 128),(R (R Z7364 u16 16) u30 30),(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩,⟨⟨Z459,Z4774,Z459,Z459⟩,⟨Z1514,(R Z5489 u22 22),Z1514,Z1514⟩,⟨(R u109 Z2327 109),(R Z6702 u122 122),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3495,(R (R Z7656 u30 30) u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3767,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z753,Z5003,Z753,Z753⟩,⟨Z1837,Z5760,Z1837,Z1837⟩,⟨(R u49 Z2588 49),(R Z6926 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z180,(R Z4166 u78 78),Z180,Z180⟩,⟨Z1005,(R Z5149 u78 78),Z1005,Z1005⟩,⟨Z2018,(R Z6150 u116 116),Z2018,Z2018⟩,⟨Z2893,(R Z7185 u16 16),Z2893,Z2893⟩⟩,⟨⟨(R u87 Z340 87),(R (R Z4506 u27 27) u91 91),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1287,Z5291,Z1287,Z1287⟩,⟨(R Z2203 u108 108),Z6406,(R Z2203 u108 108),(R Z2203 u108 108)⟩,⟨Z3321,(R Z7399 u88 88),Z3321,Z3321⟩⟩,⟨⟨Z489,Z4833,Z489,Z489⟩,⟨(R Z1569 u78 78),Z5609,(R Z1569 u78 78),(R Z1569 u78 78)⟩,⟨(R u109 Z2360 109),Z6742,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3557,(R (R Z7703 u30 30) u122 122),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3861,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z821,Z5050,Z821,Z821⟩,⟨(R (R Z1887 u108 108) u116 116),Z5797,(R (R Z1887 u108 108) u116 116),(R (R Z1887 u108 108) u116 116)⟩,⟨(R u113 Z2718 113),(R Z6978 u88 88),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u1 Z207 1),Z4216,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1077,(R Z5172 u78 78),Z1077,Z1077⟩,⟨Z2049,Z6222,Z2049,Z2049⟩,⟨(R u45 Z3113 45),(R Z7278 u116 116),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z366,Z4570,Z366,Z366⟩,⟨(R u92 Z1335 92),(R (R Z5358 u27 27) u91 91),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u107 Z2234 107),(R (R Z6486 u88 88) u122 122),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3380,(R Z7439 u116 116),Z3380,Z3380⟩⟩,⟨⟨(R u107 Z545 107),Z4863,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1621 u91 91),(R (R Z5658 u27 27) u91 91),(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6786,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3617,(R Z7783 u30 30),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z3926 u27 27) u91 91),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z904 u22 22),(R Z5080 u78 78),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1956,Z5976,Z1956,Z1956⟩,⟨(R Z2781 u120 120),(R (R Z7056 u16 16) u88 88),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z269,(R Z4350 u22 22),Z269,Z269⟩,⟨(R Z1145 u88 88),(R Z5214 u22 22),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u56 Z2066 56),(R Z6272 u16 16),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R Z7315 u16 16) u116 116),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z397,Z4741,Z397,Z397⟩,⟨(R u124 (R u92 Z1459 92) 124),(R (R (R Z5444 u22 22) u27 27) u91 91),(R u124 (R u92 Z1459 92) 124),(R u124 (R u92 Z1459 92) 124)⟩,⟨(R u45 Z2310 45),(R Z6590 u30 30),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3451,(R Z7535 u30 30),Z3451,Z3451⟩⟩,⟨⟨(R u92 Z603 92),(R Z4915 u78 78),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5680 u27 27) u91 91),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2508 113),(R Z6849 u30 30),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3670,(R Z7834 u116 116),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3735,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z694 u16 16) u30 30),Z4989,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1781,Z5718,Z1781,Z1781⟩,⟨(R u49 Z2530 49),(R Z6889 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z161,Z4120,Z161,Z161⟩,⟨(R u87 Z969 87),(R (R (R Z5132 u27 27) u78 78) u91 91),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1986,Z6070,Z1986,Z1986⟩,⟨(R u56 Z2844 56),Z7159,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z315,(R (R Z4483 u27 27) u91 91),Z315,Z315⟩,⟨(R u56 Z1219 56),Z5267,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6350,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u128 Z3293 128),(R (R (R Z7368 u16 16) u30 30) u122 122),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨Z470,(R (R Z4787 u27 27) u91 91),Z470,Z470⟩,⟨Z1518,(R (R Z5588 u27 27) u91 91),Z1518,Z1518⟩,⟨(R u45 Z2331 45),(R Z6719 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3501,(R (R Z7668 u88 88) u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3800,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z772,Z5011,Z772,Z772⟩,⟨Z1853,Z5767,Z1853,Z1853⟩,⟨(R (R Z2626 u116 116) u123 123),Z6935,(R (R Z2626 u116 116) u123 123),(R (R Z2626 u116 116) u123 123)⟩⟩,⟨⟨Z185,(R Z4181 u78 78),Z185,Z185⟩,⟨(R u92 Z1023 92),(R Z5155 u78 78),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z2023,(R Z6170 u16 16),Z2023,Z2023⟩,⟨(R (R Z2942 u122 122) u123 123),Z7196,(R (R Z2942 u122 122) u123 123),(R (R Z2942 u122 122) u123 123)⟩⟩,⟨⟨Z344,(R (R Z4511 u27 27) u91 91),Z344,Z344⟩,⟨(R Z1302 u91 91),Z5302,(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨(R u43 Z2212 43),(R Z6430 u116 116),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3326,Z7405,Z3326,Z3326⟩⟩,⟨⟨Z505,(R (R Z4841 u27 27) u91 91),Z505,Z505⟩,⟨Z1576,Z5615,Z1576,Z1576⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6764 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3564,Z7714,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3874,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z827 u78 78),(R Z5062 u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u45 Z1892 45),Z5830,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2734,(R Z7003 u30 30),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z227 65),Z4232,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1127,(R Z5178 u78 78),Z1127,Z1127⟩,⟨Z2053,(R Z6242 u16 16),Z2053,Z2053⟩,⟨(R u109 Z3137 109),(R (R Z7295 u16 16) u88 88),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z377 u16 16),Z4588,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u92 Z1344 92),Z5374,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R (R (R u107 Z2241 107) u108 108) u123 123),Z6510,(R (R (R u107 Z2241 107) u108 108) u123 123),(R (R (R u107 Z2241 107) u108 108) u123 123)⟩,⟨Z3392,(R Z7466 u122 122),Z3392,Z3392⟩⟩,⟨⟨(R Z559 u91 91),Z4871,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R Z5664 u27 27) u91 91),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u128 Z2481 128),(R Z6794 u88 88),(R u128 Z2481 128),(R u128 Z2481 128)⟩,⟨Z3632,(R (R Z7788 u30 30) u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4004 u27 27) u91 91),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z920,(R Z5086 u78 78),Z920,Z920⟩,⟨Z1965,(R Z5994 u30 30),Z1965,Z1965⟩,⟨Z2785,(R Z7065 u16 16),Z2785,Z2785⟩⟩,⟨⟨(R Z273 u22 22),(R (R Z4424 u27 27) u91 91),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R u87 Z1186 87),Z5237,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2076,(R Z6282 u16 16),Z2076,Z2076⟩,⟨(R u128 Z3188 128),(R (R (R Z7334 u16 16) u30 30) u88 88),(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4755 u78 78),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1484,(R (R (R Z5448 u22 22) u27 27) u91 91),Z1484,Z1484⟩,⟨(R u109 Z2314 109),(R Z6612 u116 116),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3456,(R Z7599 u30 30),Z3456,Z3456⟩⟩,⟨⟨Z618,(R (R Z4925 u27 27) u91 91),Z618,Z618⟩,⟨Z1731,(R (R Z5686 u27 27) u91 91),Z1731,Z1731⟩,⟨(R u113 Z2512 113),(R Z6853 u30 30),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3758,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z724,(R (R Z4993 u27 27) u91 91),Z724,Z724⟩,⟨(R u43 Z1801 43),Z5733,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2555 113),Z6898,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z166,(R (R (R Z4141 u27 27) u78 78) u91 91),Z166,Z166⟩,⟨Z990,(R Z5138 u78 78),Z990,Z990⟩,⟨Z1991,(R Z6106 u16 16),Z1991,Z1991⟩,⟨(R u56 Z2852 56),(R Z7173 u16 16),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z328,(R (R Z4489 u27 27) u91 91),Z328,Z328⟩,⟨Z1254,Z5272,Z1254,Z1254⟩,⟨Z2155,Z6370,Z2155,Z2155⟩,⟨(R u128 (R u124 Z3302 124) 128),(R Z7384 u16 16),(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩,⟨⟨Z476,(R Z4805 u22 22),Z476,Z476⟩,⟨Z1552,(R (R Z5592 u27 27) u91 91),Z1552,Z1552⟩,⟨(R u45 Z2335 45),Z6725,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3519,(R Z7675 u88 88),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z35,Z3828,Z35,Z35⟩,⟨Z776,Z5019,Z776,Z776⟩,⟨Z1862,Z5773,Z1862,Z1862⟩,⟨(R u49 Z2682 49),Z6943,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z189,(R Z4188 u78 78),Z189,Z189⟩,⟨(R (R Z1063 u22 22) u23 23),(R Z5160 u78 78),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z2035,Z6182,Z2035,Z2035⟩,⟨Z2964,(R Z7234 u88 88),Z2964,Z2964⟩⟩,⟨⟨Z353,Z4548,Z353,Z353⟩,⟨Z1307,(R (R Z5340 u27 27) u91 91),Z1307,Z1307⟩,⟨(R u43 Z2217 43),(R Z6442 u122 122),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z3351,(R Z7428 u88 88),Z3351,Z3351⟩⟩,⟨⟨Z509,(R (R Z4847 u27 27) u91 91),Z509,Z509⟩,⟨(R (R Z1598 u23 23) u27 27),Z5633,(R (R Z1598 u23 23) u27 27),(R (R Z1598 u23 23) u27 27)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6770 u16 16) u30 30),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3595,(R Z7772 u30 30),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3878,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5066 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u109 Z1918 109),Z5852,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u56 Z2748 56),(R (R Z7007 u30 30) u122 122),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u65 Z237 65),Z4252,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1131,(R Z5186 u78 78),Z1131,Z1131⟩,⟨(R u56 Z2057 56),(R Z6252 u16 16),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u109 Z3145 109),(R Z7301 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z381,Z4676,Z381,Z381⟩,⟨(R Z1358 u122 122),Z5380,(R Z1358 u122 122),(R Z1358 u122 122)⟩,⟨(R u43 Z2247 43),(R Z6526 u122 122),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3399,(R Z7474 u116 116),Z3399,Z3399⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4896,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u92 Z1652 92),(R (R Z5670 u27 27) u91 91),(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨(R u49 Z2492 49),Z6812,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3639,Z7797,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4064 u22 22),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z927,(R (R Z5095 u22 22) u78 78),Z927,Z927⟩,⟨Z1970,Z6006,Z1970,Z1970⟩,⟨(R u56 Z2792 56),Z7076,(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z285,Z4464,Z285,Z285⟩,⟨(R u87 Z1190 87),(R (R Z5249 u27 27) u91 91),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2082,Z6296,Z2082,Z2082⟩,⟨(R Z3209 u122 122),(R (R Z7339 u16 16) u88 88),(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4759 u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1490 u30 30),(R Z5455 u22 22),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2319 109),Z6638,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3463,(R Z7623 u116 116),Z3463,Z3463⟩⟩,⟨⟨(R u45 Z628 45),Z4929,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1755,(R (R Z5692 u27 27) u91 91),Z1755,Z1755⟩,⟨(R u113 Z2516 113),(R Z6858 u116 116),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3762,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z749 u16 16),(R (R Z4997 u27 27) u91 91),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u107 Z1819 107),Z5754,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2576 49),Z6911,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z174,(R Z4152 u78 78),Z174,Z174⟩,⟨Z996,(R Z5143 u78 78),Z996,Z996⟩,⟨Z1995,Z6126,Z1995,Z1995⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R Z7179 u16 16) u30 30),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z333,(R (R Z4493 u27 27) u91 91),Z333,Z333⟩,⟨(R Z1276 u27 27),Z5278,(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨Z2178,Z6386,Z2178,Z2178⟩,⟨Z3317,(R (R Z7389 u16 16) u116 116),Z3317,Z3317⟩⟩,⟨⟨Z483,(R (R Z4826 u27 27) u91 91),Z483,Z483⟩,⟨Z1560,Z5598,Z1560,Z1560⟩,⟨(R u45 Z2339 45),Z6734,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3525,(R Z7682 u88 88),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3842,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z811,Z5035,Z811,Z811⟩,⟨Z1870,Z5781,Z1870,Z1870⟩,⟨(R u113 Z2708 113),(R Z6974 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z193,(R (R Z4207 u27 27) u91 91),Z193,Z193⟩,⟨(R u87 Z1070 87),(R Z5166 u78 78),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2044,Z6202,Z2044,Z2044⟩,⟨(R u43 Z3016 43),(R (R Z7260 u30 30) u116 116),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z359,Z4558,Z359,Z359⟩,⟨Z1327,(R (R Z5353 u27 27) u91 91),Z1327,Z1327⟩,⟨(R u43 Z2223 43),(R Z6470 u88 88),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3372,(R Z7435 u30 30),Z3372,Z3372⟩⟩,⟨⟨(R u43 Z516 43),Z4858,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u87 Z1612 87),(R (R Z5654 u27 27) u91 91),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨Z2435,Z6779,Z2435,Z2435⟩,⟨Z3613,(R Z7778 u30 30),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3882,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5072 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1939,Z5868,Z1939,Z1939⟩,⟨Z2777,(R Z7027 u116 116),Z2777,Z2777⟩⟩,⟨⟨Z249,(R (R (R Z4324 u22 22) u27 27) u91 91),Z249,Z249⟩,⟨Z1141,Z5200,Z1141,Z1141⟩,⟨(R u56 Z2061 56),(R Z6262 u16 16),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨Z3153,(R (R Z7305 u16 16) u122 122),Z3153,Z3153⟩⟩,⟨⟨Z388,Z4708,Z388,Z388⟩,⟨(R u124 (R u92 Z1454 92) 124),(R (R (R Z5431 u22 22) u27 27) u91 91),(R u124 (R u92 Z1454 92) 124),(R u124 (R u92 Z1454 92) 124)⟩,⟨(R u45 Z2300 45),(R Z6577 u30 30),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3433,(R Z7506 u88 88),Z3433,Z3433⟩⟩,⟨⟨(R u92 Z594 92),(R Z4911 u78 78),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u128 Z1667 128),(R (R Z5674 u27 27) u91 91),(R u128 Z1667 128),(R u128 Z1667 128)⟩,⟨(R u49 Z2500 49),(R (R Z6824 u88 88) u116 116),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3654,(R Z7813 u122 122),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z139,Z4077,Z139,Z139⟩,⟨Z932,(R Z5117 u78 78),Z932,Z932⟩,⟨Z1976,Z6014,Z1976,Z1976⟩,⟨(R u87 Z2828 87),(R (R Z7109 u30 30) u88 88),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4470 u27 27) u91 91),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u87 Z1194 87),(R (R Z5253 u27 27) u91 91),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2090,(R Z6314 u30 30),Z2090,Z2090⟩,⟨(R Z3235 u64 64),(R Z7347 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4767 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1497,(R Z5480 u22 22),Z1497,Z1497⟩,⟨(R u109 Z2323 109),(R Z6678 u116 116),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3488,(R (R Z7652 u30 30) u88 88),Z3488,Z3488⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4940 u27 27) u91 91),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1770,(R (R Z5700 u27 27) u91 91),Z1770,Z1770⟩,⟨Z2522,Z6871,Z2522,Z2522⟩,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3716,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z665 u78 78),(R (R Z4979 u27 27) u91 91),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1778,Z5711,Z1778,Z1778⟩,⟨(R u49 Z2527 49),(R Z6885 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z158,Z4092,Z158,Z158⟩,⟨(R Z959 u23 23),(R (R (R Z5129 u27 27) u78 78) u91 91),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1983,(R Z6040 u16 16),Z1983,Z1983⟩,⟨(R Z2834 u120 120),(R Z7141 u30 30),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z300,(R (R Z4480 u27 27) u91 91),Z300,Z300⟩,⟨(R (R u87 Z1199 87) u88 88),Z5260,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R Z2100 u120 120),(R Z6332 u116 116),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u128 Z3246 128),(R (R (R Z7365 u16 16) u30 30) u116 116),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z460,Z4779,Z460,Z460⟩,⟨Z1515,(R Z5492 u22 22),Z1515,Z1515⟩,⟨(R u109 Z2328 109),Z6713,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3496,(R (R Z7657 u30 30) u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3769,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z755,Z5004,Z755,Z755⟩,⟨Z1841,Z5761,Z1841,Z1841⟩,⟨(R u113 Z2613 113),(R (R Z6927 u16 16) u116 116),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z182,(R Z4168 u78 78),Z182,Z182⟩,⟨Z1008,(R Z5150 u78 78),Z1008,Z1008⟩,⟨Z2020,Z6154,Z2020,Z2020⟩,⟨(R u49 Z2902 49),(R (R Z7186 u16 16) u122 122),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z341,(R (R Z4508 u27 27) u91 91),Z341,Z341⟩,⟨Z1290,Z5293,Z1290,Z1290⟩,⟨(R (R Z2204 u108 108) u122 122),(R Z6414 u30 30),(R (R Z2204 u108 108) u122 122),(R (R Z2204 u108 108) u122 122)⟩,⟨Z3322,Z7400,Z3322,Z3322⟩⟩,⟨⟨Z495,(R (R Z4838 u27 27) u91 91),Z495,Z495⟩,⟨(R Z1571 u78 78),Z5610,(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u109 Z2361 109),Z6745,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3559,(R Z7707 u116 116),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3866,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z824 u78 78),Z5056,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R (R Z1888 u108 108) u116 116),Z5802,(R (R Z1888 u108 108) u116 116),(R (R Z1888 u108 108) u116 116)⟩,⟨(R u113 Z2719 113),(R Z6979 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4220,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1082 87),(R Z5173 u78 78),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2050,(R Z6226 u122 122),Z2050,Z2050⟩,⟨(R u45 Z3115 45),Z7280,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z369,Z4572,Z369,Z369⟩,⟨(R u92 Z1336 92),(R (R Z5361 u27 27) u91 91),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u107 Z2235 107),(R Z6498 u30 30),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3382,(R Z7455 u30 30),Z3382,Z3382⟩⟩,⟨⟨(R u107 Z547 107),Z4866,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1625,(R (R Z5661 u27 27) u91 91),Z1625,Z1625⟩,⟨(R (R Z2460 u16 16) u64 64),Z6787,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3618,(R Z7784 u30 30),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3977 u78 78),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z905 u22 22),(R Z5081 u78 78),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1959,Z5978,Z1959,Z1959⟩,⟨(R Z2782 u120 120),(R (R Z7059 u16 16) u30 30),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z270 u22 22),(R Z4364 u22 22),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1146,(R Z5220 u22 22),Z1146,Z1146⟩,⟨Z2067,(R (R Z6274 u16 16) u116 116),Z2067,Z2067⟩,⟨(R Z3183 u30 30),(R Z7316 u16 16),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4751 u78 78),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u92 (R Z1460 u91 91) 92),(R (R (R Z5445 u22 22) u27 27) u91 91),(R u92 (R Z1460 u91 91) 92),(R u92 (R Z1460 u91 91) 92)⟩,⟨(R u45 Z2311 45),(R (R Z6594 u30 30) u122 122),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3452,(R Z7552 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u92 Z605 92),(R Z4916 u78 78),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5681 u27 27) u91 91),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2509 113),(R Z6850 u30 30),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3671,(R (R Z7835 u116 116) u122 122),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3739,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z695 u16 16) u30 30),Z4990,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1782,Z5720,Z1782,Z1782⟩,⟨(R u49 Z2531 49),(R Z6892 u30 30),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z162,(R Z4124 u78 78),Z162,Z162⟩,⟨(R u87 Z981 87),(R (R (R Z5133 u27 27) u78 78) u91 91),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1988,Z6072,Z1988,Z1988⟩,⟨(R u56 Z2846 56),Z7160,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z318,(R (R Z4484 u27 27) u91 91),Z318,Z318⟩,⟨(R u56 Z1220 56),Z5269,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6356 u88 88),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u128 (R u124 Z3296 124) 128),(R (R Z7378 u16 16) u116 116),(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩,⟨⟨Z471,Z4794,Z471,Z471⟩,⟨Z1546,(R (R Z5589 u27 27) u91 91),Z1546,Z1546⟩,⟨(R u45 Z2332 45),(R Z6722 u30 30),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3505,(R Z7669 u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3823,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z773,Z5013,Z773,Z773⟩,⟨Z1856,Z5768,Z1856,Z1856⟩,⟨(R u56 Z2640 56),Z6939,(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨Z186,(R Z4183 u78 78),Z186,Z186⟩,⟨(R u92 Z1029 92),(R Z5156 u78 78),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z2028,(R Z6172 u16 16),Z2028,Z2028⟩,⟨Z2952,Z7221,Z2952,Z2952⟩⟩,⟨⟨(R u87 Z345 87),(R (R Z4512 u27 27) u91 91),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R Z1304 u91 91),Z5305,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u43 Z2213 43),Z6434,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3328,(R Z7406 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4842 u27 27) u91 91),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1582,Z5624,Z1582,Z1582⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6765 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3570,(R Z7721 u122 122),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3875,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z828,(R Z5063 u78 78),Z828,Z828⟩,⟨(R u45 Z1904 45),Z5837,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u56 Z2736 56),(R (R Z7004 u30 30) u116 116),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u65 Z231 65),Z4236,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1128,(R Z5181 u78 78),Z1128,Z1128⟩,⟨Z2054,(R (R Z6246 u16 16) u88 88),Z2054,Z2054⟩,⟨(R u109 Z3139 109),(R Z7296 u16 16),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R Z378 u16 16),Z4616,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u92 Z1345 92),Z5375,(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u43 Z2243 43),(R Z6514 u116 116),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3393,Z7468,Z3393,Z3393⟩⟩,⟨⟨Z565,Z4876,Z565,Z565⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5665 u27 27) u91 91),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R Z2483 u108 108),Z6800,(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3633,(R (R (R Z7789 u30 30) u116 116) u122 122),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4052 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z921,(R Z5087 u78 78),Z921,Z921⟩,⟨Z1966,Z5998,Z1966,Z1966⟩,⟨(R Z2786 u120 120),(R (R Z7066 u16 16) u122 122),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z276,Z4432,Z276,Z276⟩,⟨(R u87 Z1187 87),Z5242,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2077,(R (R Z6286 u16 16) u122 122),Z2077,Z2077⟩,⟨(R u128 Z3198 128),(R (R Z7336 u16 16) u88 88),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R Z404 u88 88),(R (R (R Z4756 u27 27) u78 78) u91 91),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R Z1487 u30 30),(R (R (R Z5449 u22 22) u27 27) u91 91),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u109 Z2315 109),Z6618,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3458,(R (R Z7600 u30 30) u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u45 Z622 45),Z4926,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1742,(R (R Z5687 u27 27) u91 91),Z1742,Z1742⟩,⟨(R u113 Z2513 113),(R (R Z6854 u30 30) u122 122),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3759,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z746 u16 16),(R (R Z4994 u27 27) u91 91),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u43 Z1802 43),Z5742,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2558 113),(R Z6901 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z167,(R (R (R Z4142 u27 27) u78 78) u91 91),Z167,Z167⟩,⟨Z992,(R Z5139 u78 78),Z992,Z992⟩,⟨Z1992,Z6110,Z1992,Z1992⟩,⟨(R u56 Z2853 56),(R Z7175 u16 16),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u87 Z329 87),(R (R Z4490 u27 27) u91 91),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1260,Z5275,Z1260,Z1260⟩,⟨Z2175,Z6372,Z2175,Z2175⟩,⟨(R u128 (R u124 Z3303 124) 128),(R Z7385 u16 16),(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩,⟨⟨Z477,(R Z4806 u22 22),Z477,Z477⟩,⟨Z1554,(R (R Z5593 u27 27) u91 91),Z1554,Z1554⟩,⟨(R u45 Z2336 45),Z6727,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3521,(R (R Z7676 u88 88) u122 122),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3829,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z808,Z5020,Z808,Z808⟩,⟨Z1863,Z5774,Z1863,Z1863⟩,⟨(R u49 Z2688 49),(R Z6950 u30 30),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z190,Z4204,Z190,Z190⟩,⟨(R (R Z1064 u22 22) u23 23),(R Z5163 u78 78),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z2038,(R Z6186 u88 88),Z2038,Z2038⟩,⟨Z2965,(R Z7239 u30 30),Z2965,Z2965⟩⟩,⟨⟨Z354,Z4552,Z354,Z354⟩,⟨Z1315,Z5342,Z1315,Z1315⟩,⟨(R u43 Z2218 43),(R (R Z6458 u30 30) u88 88),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z3352,(R (R Z7429 u88 88) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4848 u27 27) u91 91),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u87 Z1600 87),Z5642,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6774 u16 16) u116 116),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3606,(R Z7773 u30 30),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3879,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z5067 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u109 Z1924 109),Z5855,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2768,Z7018,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4266 u27 27) u91 91),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1138,(R Z5192 u78 78),Z1138,Z1138⟩,⟨Z2058,(R (R Z6257 u16 16) u30 30),Z2058,Z2058⟩,⟨(R u109 Z3147 109),(R (R Z7302 u16 16) u116 116),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z383,Z4692,Z383,Z383⟩,⟨(R u92 Z1450 92),Z5384,(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨(R u43 Z2249 43),(R Z6570 u30 30),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3417,Z7476,Z3417,Z3417⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4904 u78 78),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u92 Z1657 92),(R (R Z5671 u27 27) u91 91),(R u92 Z1657 92),(R u92 Z1657 92)⟩,⟨(R u49 Z2493 49),(R (R Z6820 u30 30) u88 88),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3641,(R Z7798 u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4072,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z928,(R (R Z5100 u22 22) u78 78),Z928,Z928⟩,⟨Z1972,Z6008,Z1972,Z1972⟩,⟨(R u56 Z2793 56),Z7079,(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨Z286,Z4465,Z286,Z286⟩,⟨(R u87 Z1191 87),(R (R Z5250 u27 27) u91 91),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2084,Z6298,Z2084,Z2084⟩,⟨Z3211,(R (R Z7340 u16 16) u88 88),Z3211,Z3211⟩⟩,⟨⟨(R u1 Z414 1),(R Z4760 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1491 u30 30),(R Z5456 u22 22),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u109 Z2320 109),(R Z6654 u116 116),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3464,(R (R Z7634 u30 30) u88 88),Z3464,Z3464⟩⟩,⟨⟨(R u45 Z631 45),Z4930,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1756,(R (R Z5693 u27 27) u91 91),Z1756,Z1756⟩,⟨(R u113 Z2517 113),Z6863,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z750,(R (R Z5000 u27 27) u91 91),Z750,Z750⟩,⟨(R u107 Z1827 107),Z5755,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2577 49),(R Z6917 u16 16),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z176,(R Z4157 u78 78),Z176,Z176⟩,⟨Z999,(R Z5146 u78 78),Z999,Z999⟩,⟨Z1996,(R Z6134 u30 30),Z1996,Z1996⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z7182 u16 16),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u87 Z334 87),(R (R Z4494 u27 27) u91 91),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R Z1278 u27 27),Z5280,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2180,Z6390,Z2180,Z2180⟩,⟨Z3318,(R (R (R Z7390 u16 16) u116 116) u122 122),Z3318,Z3318⟩⟩,⟨⟨Z484,Z4827,Z484,Z484⟩,⟨Z1563,Z5606,Z1563,Z1563⟩,⟨(R u109 Z2356 109),(R Z6736 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3546,(R (R Z7683 u88 88) u122 122),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3847,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z812,Z5040,Z812,Z812⟩,⟨Z1876,Z5788,Z1876,Z1876⟩,⟨(R u113 Z2712 113),(R Z6975 u88 88),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4208 u27 27) u91 91),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1071 87),(R Z5167 u78 78),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2046,Z6204,Z2046,Z2046⟩,⟨Z3105,(R (R Z7263 u30 30) u122 122),Z3105,Z3105⟩⟩,⟨⟨Z360,Z4559,Z360,Z360⟩,⟨(R (R Z1330 u28 28) u30 30),(R (R Z5354 u27 27) u91 91),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨(R u43 Z2224 43),(R (R Z6474 u88 88) u116 116),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3373,Z7436,Z3373,Z3373⟩⟩,⟨⟨(R u43 Z519 43),Z4859,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u87 Z1613 87),(R (R Z5655 u27 27) u91 91),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R Z2456 u64 64),(R Z6781 u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3614,(R Z7779 u30 30),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z87,Z3884,Z87,Z87⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5076 u27 27) u78 78) u91 91),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1943,Z5962,Z1943,Z1943⟩,⟨Z2778,(R Z7032 u122 122),Z2778,Z2778⟩⟩,⟨⟨Z258,(R Z4338 u22 22),Z258,Z258⟩,⟨(R Z1142 u88 88),Z5203,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u56 Z2063 56),(R Z6264 u16 16),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨Z3158,(R (R Z7308 u16 16) u88 88),Z3158,Z3158⟩⟩,⟨⟨Z390,Z4732,Z390,Z390⟩,⟨(R u124 (R u92 Z1455 92) 124),(R Z5432 u22 22),(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R u45 Z2301 45),(R Z6578 u30 30),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3434,(R (R Z7507 u88 88) u116 116),Z3434,Z3434⟩⟩,⟨⟨Z596,(R Z4912 u78 78),Z596,Z596⟩,⟨(R u128 (R u92 Z1670 92) 128),(R (R Z5675 u27 27) u91 91),(R u128 (R u92 Z1670 92) 128),(R u128 (R u92 Z1670 92) 128)⟩,⟨(R u49 Z2505 49),(R Z6826 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3658,(R Z7821 u122 122),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z141,Z4079,Z141,Z141⟩,⟨Z933,(R Z5119 u78 78),Z933,Z933⟩,⟨Z1979,Z6016,Z1979,Z1979⟩,⟨(R u87 Z2829 87),(R Z7110 u88 88),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4471 u27 27) u91 91),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R u87 Z1195 87) u88 88),(R (R Z5256 u27 27) u91 91),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2093,Z6318,Z2093,Z2093⟩,⟨(R Z3236 u64 64),(R (R Z7351 u16 16) u122 122),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4769 u22 22),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1498,(R Z5481 u22 22),Z1498,Z1498⟩,⟨(R u109 Z2324 109),(R (R Z6682 u116 116) u122 122),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3489,(R (R Z7653 u30 30) u88 88),Z3489,Z3489⟩⟩,⟨⟨(R u109 Z659 109),(R (R (R Z4954 u22 22) u27 27) u91 91),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1771,(R (R Z5701 u27 27) u91 91),Z1771,Z1771⟩,⟨(R u49 Z2523 49),(R Z6872 u122 122),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3719,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z692 u16 16) u30 30),Z4981,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1779,Z5715,Z1779,Z1779⟩,⟨(R u49 Z2528 49),Z6886,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z159,Z4100,Z159,Z159⟩,⟨(R Z960 u27 27),(R (R (R Z5130 u27 27) u78 78) u91 91),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1984,Z6050,Z1984,Z1984⟩,⟨(R u56 Z2841 56),(R (R Z7143 u30 30) u122 122),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z305,(R (R Z4481 u27 27) u91 91),Z305,Z305⟩,⟨(R u87 Z1200 87),Z5261,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R Z2101 u120 120),Z6338,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R Z3263 u123 123),(R (R Z7366 u16 16) u30 30),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨Z465,Z4783,Z465,Z465⟩,⟨Z1516,(R Z5498 u22 22),Z1516,Z1516⟩,⟨Z2329,(R Z6715 u16 16),Z2329,Z2329⟩,⟨Z3498,(R (R (R Z7658 u30 30) u88 88) u122 122),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3773,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z756,Z5005,Z756,Z756⟩,⟨Z1849,Z5763,Z1849,Z1849⟩,⟨(R u113 Z2614 113),(R Z6928 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z183,(R Z4170 u78 78),Z183,Z183⟩,⟨(R u92 Z1017 92),(R Z5151 u78 78),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z2021,Z6158,Z2021,Z2021⟩,⟨(R u49 Z2908 49),(R Z7193 u30 30),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u87 Z342 87),(R (R Z4509 u27 27) u91 91),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1299,Z5296,Z1299,Z1299⟩,⟨(R (R Z2205 u108 108) u122 122),Z6422,(R (R Z2205 u108 108) u122 122),(R (R Z2205 u108 108) u122 122)⟩,⟨Z3324,(R Z7402 u30 30),Z3324,Z3324⟩⟩,⟨⟨Z500,(R (R Z4839 u27 27) u91 91),Z500,Z500⟩,⟨Z1572,Z5611,Z1572,Z1572⟩,⟨(R u109 Z2363 109),Z6758,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3560,Z7708,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3868,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z825 u78 78),(R Z5057 u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R (R Z1889 u108 108) u116 116),Z5816,(R (R Z1889 u108 108) u116 116),(R (R Z1889 u108 108) u116 116)⟩,⟨(R u113 Z2720 113),Z6988,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z225 65),Z4224,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1093,(R Z5176 u78 78),Z1093,Z1093⟩,⟨Z2051,(R Z6234 u16 16),Z2051,Z2051⟩,⟨(R u45 Z3121 45),(R Z7281 u122 122),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z372,Z4584,Z372,Z372⟩,⟨Z1339,(R (R Z5362 u27 27) u91 91),Z1339,Z1339⟩,⟨(R u107 Z2237 107),Z6504,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3385,(R (R Z7456 u30 30) u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u107 Z551 107),Z4867,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R Z5662 u27 27) u91 91),(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R u128 Z2475 128),(R Z6788 u116 116),(R u128 Z2475 128),(R u128 Z2475 128)⟩,⟨Z3619,(R (R Z7785 u30 30) u122 122),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3979 u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z906 u22 22),(R Z5082 u78 78),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1962,(R Z5984 u88 88),Z1962,Z1962⟩,⟨(R Z2783 u120 120),(R Z7061 u16 16),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z271 u22 22),(R Z4367 u22 22),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R Z1147 u88 88),(R (R Z5235 u27 27) u91 91),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u56 Z2068 56),(R (R Z6276 u16 16) u116 116),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R Z7323 u16 16) u30 30),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨Z401,(R Z4752 u78 78),Z401,Z401⟩,⟨Z1466,(R (R (R Z5446 u22 22) u27 27) u91 91),Z1466,Z1466⟩,⟨(R u45 Z2312 45),Z6606,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3454,(R Z7555 u122 122),Z3454,Z3454⟩⟩,⟨⟨(R u92 Z608 92),(R Z4919 u78 78),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5682 u27 27) u91 91),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2510 113),(R (R Z6851 u30 30) u116 116),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3672,Z7837,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3741,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z696 u30 30),(R (R Z4991 u27 27) u91 91),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1784,Z5724,Z1784,Z1784⟩,⟨(R u49 Z2532 49),Z6893,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z164,(R (R Z4132 u22 22) u78 78),Z164,Z164⟩,⟨(R Z986 u91 91),(R (R (R Z5136 u27 27) u78 78) u91 91),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1989,(R Z6082 u116 116),Z1989,Z1989⟩,⟨(R u56 Z2847 56),(R Z7161 u122 122),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R Z321 u23 23),(R (R Z4486 u27 27) u91 91),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u56 Z1221 56),Z5270,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6358,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u128 (R u124 Z3297 124) 128),(R Z7379 u16 16),(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩,⟨⟨Z472,Z4797,Z472,Z472⟩,⟨Z1547,(R (R Z5590 u27 27) u91 91),Z1547,Z1547⟩,⟨(R u45 Z2333 45),Z6723,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3506,(R (R Z7673 u88 88) u116 116),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3826,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z774,Z5014,Z774,Z774⟩,⟨Z1858,Z5769,Z1858,Z1858⟩,⟨(R u56 Z2647 56),Z6940,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z187,(R Z4184 u78 78),Z187,Z187⟩,⟨(R (R Z1038 u88 88) u116 116),(R Z5157 u78 78),(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨Z2032,Z6174,Z2032,Z2032⟩,⟨Z2953,(R (R Z7229 u30 30) u88 88),Z2953,Z2953⟩⟩,⟨⟨(R u87 Z346 87),Z4524,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1305,Z5312,Z1305,Z1305⟩,⟨(R u43 Z2214 43),Z6436,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3337,Z7417,Z3337,Z3337⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4843 u27 27) u91 91),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1588,Z5626,Z1588,Z1588⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z6767 u16 16) u88 88),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3589,(R Z7770 u30 30),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3876,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z829 u78 78),(R Z5064 u78 78),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u45 Z1905 45),Z5838,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2742,(R Z7005 u30 30),Z2742,Z2742⟩⟩,⟨⟨(R u65 Z232 65),Z4246,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1129,(R Z5182 u78 78),Z1129,Z1129⟩,⟨(R u56 Z2055 56),(R (R Z6248 u16 16) u88 88),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u109 Z3141 109),(R (R Z7298 u16 16) u30 30),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R Z379 u16 16),Z4644,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u92 Z1347 92),Z5376,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u43 Z2244 43),Z6518,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3394,(R Z7469 u116 116),Z3394,Z3394⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4878,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R Z5666 u27 27) u91 91),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2490 49),(R Z6801 u116 116),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3635,(R Z7791 u30 30),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4054,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z922,(R (R (R (R Z5090 u22 22) u27 27) u78 78) u91 91),Z922,Z922⟩,⟨Z1967,Z6000,Z1967,Z1967⟩,⟨Z2787,Z7068,Z2787,Z2787⟩⟩,⟨⟨Z277,Z4440,Z277,Z277⟩,⟨(R u87 Z1188 87),(R (R Z5247 u27 27) u91 91),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2079,(R (R Z6288 u16 16) u122 122),Z2079,Z2079⟩,⟨(R u128 Z3199 128),(R (R Z7337 u16 16) u88 88),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4757 u78 78),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R Z1488 u30 30),(R (R (R Z5452 u22 22) u27 27) u91 91),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u109 Z2316 109),(R Z6622 u122 122),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3460,Z7619,Z3460,Z3460⟩⟩,⟨⟨(R u45 Z625 45),Z4927,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1743,(R (R Z5688 u27 27) u91 91),Z1743,Z1743⟩,⟨(R u113 Z2514 113),Z6856,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3760,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z747 u16 16),(R (R Z4995 u27 27) u91 91),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u107 Z1815 107),Z5752,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R (R Z2574 u116 116) u122 122),Z6902,(R (R Z2574 u116 116) u122 122),(R (R Z2574 u116 116) u122 122)⟩⟩,⟨⟨Z172,(R (R (R Z4143 u27 27) u78 78) u91 91),Z172,Z172⟩,⟨Z993,(R Z5140 u78 78),Z993,Z993⟩,⟨Z1993,Z6114,Z1993,Z1993⟩,⟨(R u56 Z2856 56),(R (R Z7176 u16 16) u88 88),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z331,(R (R Z4491 u27 27) u91 91),Z331,Z331⟩,⟨Z1261,Z5276,Z1261,Z1261⟩,⟨Z2176,(R Z6382 u116 116),Z2176,Z2176⟩,⟨(R u128 (R u124 Z3309 124) 128),(R (R Z7386 u16 16) u122 122),(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩,⟨⟨Z478,(R Z4811 u22 22),Z478,Z478⟩,⟨Z1556,(R (R Z5596 u27 27) u91 91),Z1556,Z1556⟩,⟨(R u45 Z2337 45),(R Z6732 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3522,(R (R Z7678 u88 88) u116 116),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3830,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z809,Z5028,Z809,Z809⟩,⟨Z1864,Z5777,Z1864,Z1864⟩,⟨(R u49 Z2694 49),Z6955,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z191,(R (R Z4205 u27 27) u91 91),Z191,Z191⟩,⟨(R (R Z1065 u22 22) u23 23),(R Z5164 u78 78),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2041,Z6190,Z2041,Z2041⟩,⟨(R Z2970 u60 60),Z7242,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z356,Z4556,Z356,Z356⟩,⟨Z1316,Z5351,Z1316,Z1316⟩,⟨(R u43 Z2221 43),(R Z6462 u88 88),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z3353,(R Z7430 u88 88),Z3353,Z3353⟩⟩,⟨⟨(R Z511 u78 78),Z4849,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1601,Z5652,Z1601,Z1601⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6775 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3609,(R Z7776 u30 30),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3880,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z5068 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u109 Z1925 109),Z5856,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2769,Z7024,Z2769,Z2769⟩⟩,⟨⟨Z244,(R Z4320 u22 22),Z244,Z244⟩,⟨Z1139,(R (R Z5196 u27 27) u91 91),Z1139,Z1139⟩,⟨(R u56 Z2059 56),(R (R Z6258 u16 16) u30 30),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u109 Z3150 109),(R Z7303 u16 16),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z384,Z4704,Z384,Z384⟩,⟨(R u124 (R u92 Z1452 92) 124),Z5407,(R u124 (R u92 Z1452 92) 124),(R u124 (R u92 Z1452 92) 124)⟩,⟨(R u43 Z2251 43),(R Z6572 u30 30),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3418,(R Z7477 u122 122),Z3418,Z3418⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4905 u78 78),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u92 Z1663 92),(R (R Z5672 u27 27) u91 91),(R u92 Z1663 92),(R u92 Z1663 92)⟩,⟨(R u49 Z2495 49),(R Z6821 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3652,(R Z7803 u116 116),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4074 u27 27) u91 91),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z930,(R (R Z5101 u22 22) u78 78),Z930,Z930⟩,⟨Z1973,(R Z6010 u116 116),Z1973,Z1973⟩,⟨(R u56 Z2795 56),(R Z7086 u30 30),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z289,Z4467,Z289,Z289⟩,⟨(R u87 Z1192 87),(R (R Z5251 u27 27) u91 91),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2086,(R Z6304 u88 88),Z2086,Z2086⟩,⟨(R Z3232 u64 64),(R (R (R Z7341 u16 16) u88 88) u122 122),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4761 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1492,(R Z5458 u22 22),Z1492,Z1492⟩,⟨(R u109 Z2321 109),Z6658,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3465,(R Z7635 u88 88),Z3465,Z3465⟩⟩,⟨⟨(R u45 Z633 45),Z4935,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1768,(R (R Z5696 u27 27) u91 91),Z1768,Z1768⟩,⟨(R u113 Z2518 113),(R Z6869 u116 116),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3764,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z751,(R (R Z5001 u27 27) u91 91),Z751,Z751⟩,⟨(R u107 Z1828 107),Z5756,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2578 49),(R (R Z6920 u16 16) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z178,(R Z4158 u78 78),Z178,Z178⟩,⟨Z1001,(R Z5147 u78 78),Z1001,Z1001⟩,⟨Z2012,Z6138,Z2012,Z2012⟩,⟨(R (R u56 Z2865 56) u64 64),(R (R Z7183 u16 16) u116 116),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z335,(R (R Z4495 u27 27) u91 91),Z335,Z335⟩,⟨Z1279,Z5284,Z1279,Z1279⟩,⟨Z2199,(R Z6394 u122 122),Z2199,Z2199⟩,⟨Z3319,(R Z7392 u16 16),Z3319,Z3319⟩⟩,⟨⟨Z485,Z4828,Z485,Z485⟩,⟨(R Z1566 u78 78),Z5607,(R Z1566 u78 78),(R Z1566 u78 78)⟩,⟨(R u109 Z2357 109),(R Z6739 u30 30),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3553,(R Z7699 u30 30),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3849,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z813,Z5042,Z813,Z813⟩,⟨(R (R Z1884 u108 108) u116 116),Z5789,(R (R Z1884 u108 108) u116 116),(R (R Z1884 u108 108) u116 116)⟩,⟨(R u113 Z2713 113),(R Z6976 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4212,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1072 87),(R Z5170 u78 78),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2047,(R Z6214 u116 116),Z2047,Z2047⟩,⟨(R u45 Z3108 45),(R Z7267 u116 116),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z363,Z4560,Z363,Z363⟩,⟨(R (R Z1333 u28 28) u30 30),(R (R Z5355 u27 27) u91 91),(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨(R u43 Z2225 43),(R (R Z6476 u88 88) u116 116),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3375,Z7437,Z3375,Z3375⟩⟩,⟨⟨(R u43 Z521 43),Z4860,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1614,(R (R Z5656 u27 27) u91 91),Z1614,Z1614⟩,⟨(R Z2457 u16 16),Z6782,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3615,(R (R Z7780 u30 30) u122 122),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z88,Z3885,Z88,Z88⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5077 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1950,Z5970,Z1950,Z1950⟩,⟨Z2779,(R Z7037 u16 16),Z2779,Z2779⟩⟩,⟨⟨Z262,(R Z4340 u22 22),Z262,Z262⟩,⟨(R Z1143 u88 88),(R (R (R Z5210 u22 22) u27 27) u91 91),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2064,(R Z6266 u16 16),Z2064,Z2064⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7311 u16 16) u30 30),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z392,(R Z4733 u78 78),Z392,Z392⟩,⟨(R u124 (R u92 Z1457 92) 124),(R Z5433 u22 22),(R u124 (R u92 Z1457 92) 124),(R u124 (R u92 Z1457 92) 124)⟩,⟨(R u45 Z2306 45),(R (R Z6582 u30 30) u116 116),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3437,(R Z7508 u88 88),Z3437,Z3437⟩⟩,⟨⟨(R u92 Z597 92),(R Z4913 u78 78),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨Z1678,(R (R Z5678 u27 27) u91 91),Z1678,Z1678⟩,⟨(R u113 Z2506 113),Z6833,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3660,(R Z7828 u122 122),Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z146,Z4081,Z146,Z146⟩,⟨Z934,(R Z5126 u78 78),Z934,Z934⟩,⟨Z1980,Z6018,Z1980,Z1980⟩,⟨(R u87 Z2831 87),(R Z7112 u88 88),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4472 u27 27) u91 91),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R (R u87 Z1196 87) u88 88),(R (R Z5257 u27 27) u91 91),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R Z2096 u120 120),Z6320,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z3237,(R (R Z7362 u16 16) u30 30),Z3237,Z3237⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4772 u27 27) u91 91),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1499,(R Z5482 u22 22),Z1499,Z1499⟩,⟨(R u109 Z2325 109),Z6690,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3491,(R (R Z7654 u30 30) u88 88),Z3491,Z3491⟩⟩,⟨⟨(R u109 Z660 109),(R Z4958 u22 22),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1772,(R (R Z5707 u27 27) u91 91),Z1772,Z1772⟩,⟨(R u49 Z2524 49),(R Z6874 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3733,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z693 u16 16),Z4984,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1780,Z5716,Z1780,Z1780⟩,⟨(R u49 Z2529 49),Z6887,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z160,Z4116,Z160,Z160⟩,⟨(R u87 Z968 87),(R (R (R Z5131 u27 27) u78 78) u91 91),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1985,(R Z6066 u30 30),Z1985,Z1985⟩,⟨(R u56 Z2843 56),Z7155,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z309,(R (R Z4482 u27 27) u91 91),Z309,Z309⟩,⟨Z1218,Z5266,Z1218,Z1218⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6342 u122 122),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u128 (R u124 Z3291 124) 128),(R (R Z7367 u16 16) u30 30),(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩,⟨⟨Z466,Z4786,Z466,Z466⟩,⟨Z1517,(R (R Z5587 u27 27) u91 91),Z1517,Z1517⟩,⟨(R u45 Z2330 45),Z6716,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3500,(R (R Z7665 u88 88) u122 122),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3794,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z758,Z5010,Z758,Z758⟩,⟨Z1850,Z5766,Z1850,Z1850⟩,⟨(R u113 Z2617 113),Z6932,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z184,(R Z4172 u78 78),Z184,Z184⟩,⟨Z1018,(R Z5152 u78 78),Z1018,Z1018⟩,⟨Z2022,(R Z6162 u122 122),Z2022,Z2022⟩,⟨(R u113 Z2937 113),Z7195,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u87 Z343 87),(R (R Z4510 u27 27) u91 91),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R Z1301 u91 91),Z5297,(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨(R u43 Z2210 43),Z6426,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3325,Z7404,Z3325,Z3325⟩⟩,⟨⟨Z501,(R (R Z4840 u27 27) u91 91),Z501,Z501⟩,⟨Z1575,Z5612,Z1575,Z1575⟩,⟨(R Z2381 u78 78),Z6760,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3561,(R Z7710 u122 122),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3873,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z826 u78 78),(R (R (R Z5061 u27 27) u78 78) u91 91),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1890,Z5818,Z1890,Z1890⟩,⟨(R u113 Z2726 113),(R Z7002 u30 30),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4226,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1126,(R Z5177 u78 78),Z1126,Z1126⟩,⟨(R u56 Z2052 56),(R Z6236 u16 16),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u109 Z3134 109),(R Z7293 u16 16),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R Z375 u16 16),Z4586,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1341,Z5372,Z1341,Z1341⟩,⟨(R u107 Z2239 107),Z6506,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3388,(R (R Z7459 u30 30) u122 122),Z3388,Z3388⟩⟩,⟨⟨(R u107 Z556 107),Z4868,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R Z5663 u27 27) u91 91),(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R u128 Z2477 128),Z6790,(R u128 Z2477 128),(R u128 Z2477 128)⟩,⟨Z3620,(R (R Z7787 u30 30) u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4002 u27 27) u91 91),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z908 u22 22),(R Z5083 u78 78),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1964,Z5986,Z1964,Z1964⟩,⟨(R Z2784 u120 120),(R Z7062 u16 16),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z272 u22 22),(R (R Z4422 u27 27) u91 91),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u87 Z1185 87),Z5236,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u56 Z2069 56),(R Z6278 u16 16),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u128 Z3186 128),(R (R Z7327 u16 16) u116 116),(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4753 u22 22) u78 78),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1477,(R (R (R Z5447 u22 22) u27 27) u91 91),Z1477,Z1477⟩,⟨(R u109 Z2313 109),(R Z6610 u116 116),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3455,(R (R Z7569 u30 30) u88 88),Z3455,Z3455⟩⟩,⟨⟨(R Z613 u108 108),(R Z4920 u78 78),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5685 u27 27) u91 91),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2511 113),(R Z6852 u30 30),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3675,(R Z7843 u116 116),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3756,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z697 u16 16) u30 30),(R (R Z4992 u27 27) u91 91),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u43 Z1789 43),Z5731,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2554 113),Z6895,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z165,(R Z4140 u78 78),Z165,Z165⟩,⟨Z989,(R (R (R Z5137 u27 27) u78 78) u91 91),Z989,Z989⟩,⟨Z1990,Z6102,Z1990,Z1990⟩,⟨(R u56 Z2850 56),(R Z7164 u116 116),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R Z323 u23 23),(R (R Z4488 u27 27) u91 91),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R (R Z1222 u22 22) u23 23),Z5271,(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6366 u30 30),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u128 Z3300 128),(R (R Z7383 u16 16) u116 116),(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩,⟨⟨Z475,(R (R (R Z4801 u22 22) u27 27) u91 91),Z475,Z475⟩,⟨Z1550,(R (R Z5591 u27 27) u91 91),Z1550,Z1550⟩,⟨(R u45 Z2334 45),Z6724,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3517,(R Z7674 u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3827,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z775,Z5015,Z775,Z775⟩,⟨Z1859,Z5772,Z1859,Z1859⟩,⟨(R Z2652 u60 60),(R Z6941 u116 116),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z188,(R Z4186 u78 78),Z188,Z188⟩,⟨Z1042,(R Z5158 u78 78),Z1042,Z1042⟩,⟨Z2034,Z6178,Z2034,Z2034⟩,⟨Z2963,(R Z7232 u88 88),Z2963,Z2963⟩⟩,⟨⟨Z348,Z4536,Z348,Z348⟩,⟨(R Z1306 u91 91),(R (R (R Z5315 u22 22) u27 27) u91 91),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u43 Z2216 43),Z6438,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3339,(R (R Z7425 u30 30) u88 88),Z3339,Z3339⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4844 u27 27) u91 91),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R (R Z1593 u23 23) u27 27),Z5631,(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6768 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3591,(R (R Z7771 u30 30) u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3877,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5065 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1913,Z5845,Z1913,Z1913⟩,⟨(R u56 Z2746 56),(R Z7006 u30 30),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨(R u65 Z233 65),Z4248,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1130,(R Z5185 u78 78),Z1130,Z1130⟩,⟨Z2056,(R Z6250 u16 16),Z2056,Z2056⟩,⟨(R u109 Z3143 109),(R Z7300 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z380,Z4648,Z380,Z380⟩,⟨Z1350,Z5377,Z1350,Z1350⟩,⟨(R u43 Z2246 43),Z6522,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3395,Z7471,Z3395,Z3395⟩⟩,⟨⟨(R Z587 u16 16),Z4884,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R Z5667 u27 27) u91 91),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u49 Z2491 49),(R Z6804 u122 122),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3637,(R (R Z7794 u30 30) u122 122),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4062 u22 22),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z926,(R (R Z5094 u22 22) u78 78),Z926,Z926⟩,⟨Z1969,Z6002,Z1969,Z1969⟩,⟨(R u56 Z2789 56),Z7075,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z283,Z4448,Z283,Z283⟩,⟨(R u87 Z1189 87),(R (R Z5248 u27 27) u91 91),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2080,Z6294,Z2080,Z2080⟩,⟨(R u128 Z3200 128),(R (R (R Z7338 u16 16) u88 88) u116 116),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨Z406,(R Z4758 u78 78),Z406,Z406⟩,⟨(R Z1489 u30 30),(R (R (R Z5453 u22 22) u27 27) u91 91),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2317 109),(R Z6624 u122 122),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3462,(R Z7621 u122 122),Z3462,Z3462⟩⟩,⟨⟨(R u45 Z627 45),Z4928,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1754,(R (R Z5691 u27 27) u91 91),Z1754,Z1754⟩,⟨(R u113 Z2515 113),Z6857,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3761,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z748 u16 16),(R (R Z4996 u27 27) u91 91),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u107 Z1818 107),Z5753,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2575,Z6910,Z2575,Z2575⟩⟩,⟨⟨Z173,(R (R (R Z4144 u27 27) u78 78) u91 91),Z173,Z173⟩,⟨Z995,(R Z5141 u78 78),Z995,Z995⟩,⟨Z1994,Z6118,Z1994,Z1994⟩,⟨(R u56 Z2859 56),(R Z7177 u16 16),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u87 Z332 87),(R (R Z4492 u27 27) u91 91),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R Z1275 u27 27),Z5277,(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨Z2177,(R Z6384 u116 116),Z2177,Z2177⟩,⟨(R u128 (R Z3314 u120 120) 128),(R (R Z7388 u16 16) u116 116),(R u128 (R Z3314 u120 120) 128),(R u128 (R Z3314 u120 120) 128)⟩⟩,⟨⟨Z480,(R Z4812 u22 22),Z480,Z480⟩,⟨Z1558,(R (R Z5597 u27 27) u91 91),Z1558,Z1558⟩,⟨(R u45 Z2338 45),Z6733,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3524,(R (R Z7679 u88 88) u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3831,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z810,Z5034,Z810,Z810⟩,⟨Z1867,Z5778,Z1867,Z1867⟩,⟨(R u49 Z2700 49),(R (R Z6973 u30 30) u88 88),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z192,(R (R Z4206 u27 27) u91 91),Z192,Z192⟩,⟨(R Z1067 u22 22),(R Z5165 u78 78),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z2043,(R Z6198 u30 30),Z2043,Z2043⟩,⟨(R u43 Z3011 43),(R Z7259 u30 30),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z357,Z4557,Z357,Z357⟩,⟨Z1317,(R (R Z5352 u27 27) u91 91),Z1317,Z1317⟩,⟨(R u43 Z2222 43),(R Z6466 u88 88),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3357,(R Z7431 u88 88),Z3357,Z3357⟩⟩,⟨⟨Z512,Z4852,Z512,Z512⟩,⟨(R u87 Z1606 87),(R (R Z5653 u27 27) u91 91),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6776 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3611,(R (R Z7777 u30 30) u116 116),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3881,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5071 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u109 Z1931 109),Z5862,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2770,(R Z7025 u122 122),Z2770,Z2770⟩⟩,⟨⟨Z247,(R (R (R Z4322 u22 22) u27 27) u91 91),Z247,Z247⟩,⟨Z1140,Z5198,Z1140,Z1140⟩,⟨Z2060,(R (R Z6260 u16 16) u30 30),Z2060,Z2060⟩,⟨(R u109 Z3151 109),(R Z7304 u16 16),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z386,Z4706,Z386,Z386⟩,⟨(R u92 Z1453 92),Z5417,(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨(R u45 Z2299 45),(R Z6574 u30 30),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3432,(R (R Z7503 u30 30) u88 88),Z3432,Z3432⟩⟩,⟨⟨Z592,(R (R (R Z4909 u27 27) u78 78) u91 91),Z592,Z592⟩,⟨(R u128 (R u92 Z1664 92) 128),(R (R Z5673 u27 27) u91 91),(R u128 (R u92 Z1664 92) 128),(R u128 (R u92 Z1664 92) 128)⟩,⟨(R u49 Z2499 49),(R Z6823 u88 88),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3653,(R (R Z7810 u116 116) u122 122),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4076 u27 27) u91 91),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z931,(R (R (R Z5115 u27 27) u78 78) u91 91),Z931,Z931⟩,⟨Z1975,(R Z6012 u116 116),Z1975,Z1975⟩,⟨Z2804,Z7088,Z2804,Z2804⟩⟩,⟨⟨Z292,(R (R Z4469 u27 27) u91 91),Z292,Z292⟩,⟨(R u87 Z1193 87),(R (R Z5252 u27 27) u91 91),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2088,Z6306,Z2088,Z2088⟩,⟨(R Z3234 u64 64),(R (R Z7344 u16 16) u30 30),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4766 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1493,(R Z5473 u22 22),Z1493,Z1493⟩,⟨(R u109 Z2322 109),(R Z6674 u116 116),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3467,(R Z7639 u88 88),Z3467,Z3467⟩⟩,⟨⟨(R u45 Z634 45),Z4936,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1769,(R (R Z5697 u27 27) u91 91),Z1769,Z1769⟩,⟨(R u113 Z2521 113),Z6870,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3765,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z752,Z5002,Z752,Z752⟩,⟨Z1833,Z5759,Z1833,Z1833⟩,⟨(R u49 Z2579 49),(R (R Z6923 u16 16) u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z179,(R Z4159 u78 78),Z179,Z179⟩,⟨Z1002,(R Z5148 u78 78),Z1002,Z1002⟩,⟨Z2017,Z6146,Z2017,Z2017⟩,⟨(R (R u56 Z2866 56) u64 64),(R Z7184 u16 16),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R u87 Z336 87),(R (R Z4496 u27 27) u91 91),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1286,Z5285,Z1286,Z1286⟩,⟨(R (R Z2202 u108 108) u122 122),(R Z6402 u88 88),(R (R Z2202 u108 108) u122 122),(R (R Z2202 u108 108) u122 122)⟩,⟨Z3320,(R (R Z7393 u16 16) u122 122),Z3320,Z3320⟩⟩,⟨⟨Z488,Z4830,Z488,Z488⟩,⟨(R Z1568 u78 78),Z5608,(R Z1568 u78 78),(R Z1568 u78 78)⟩,⟨(R u109 Z2358 109),Z6740,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3555,(R (R Z7700 u30 30) u116 116),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3854,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z820,Z5046,Z820,Z820⟩,⟨(R Z1885 u108 108),Z5791,(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨(R u113 Z2714 113),(R (R Z6977 u88 88) u116 116),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z206 1),Z4214,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1076,(R Z5171 u78 78),Z1076,Z1076⟩,⟨Z2048,Z6218,Z2048,Z2048⟩,⟨(R u45 Z3111 45),Z7274,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z365,Z4568,Z365,Z365⟩,⟨(R u92 Z1334 92),(R (R Z5357 u27 27) u91 91),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨(R u107 Z2232 107),(R Z6478 u88 88),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3378,Z7438,Z3378,Z3378⟩⟩,⟨⟨(R u107 Z542 107),Z4861,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u87 Z1618 87),(R (R Z5657 u27 27) u91 91),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6784 u30 30),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3616,(R (R Z7782 u30 30) u116 116),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3886,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z883,(R Z5078 u78 78),Z883,Z883⟩,⟨Z1953,Z5972,Z1953,Z1953⟩,⟨Z2780,(R Z7053 u16 16),Z2780,Z2780⟩⟩,⟨⟨(R Z268 u22 22),(R Z4348 u22 22),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1144 u88 88),(R Z5211 u22 22),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u56 Z2065 56),(R Z6270 u16 16),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7314 u16 16),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z394,(R (R Z4739 u27 27) u91 91),Z394,Z394⟩,⟨(R u124 (R u92 Z1458 92) 124),(R (R (R Z5443 u22 22) u27 27) u91 91),(R u124 (R u92 Z1458 92) 124),(R u124 (R u92 Z1458 92) 124)⟩,⟨(R u45 Z2309 45),(R Z6586 u30 30),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3439,(R (R Z7534 u30 30) u116 116),Z3439,Z3439⟩⟩,⟨⟨Z602,(R Z4914 u78 78),Z602,Z602⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5679 u27 27) u91 91),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2507 113),Z6835,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3665,(R Z7833 u116 116),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z149,Z4083,Z149,Z149⟩,⟨(R (R Z957 u23 23) u27 27),(R (R (R Z5127 u27 27) u78 78) u91 91),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1981,(R Z6022 u122 122),Z1981,Z1981⟩,⟨(R u87 Z2832 87),(R Z7139 u30 30),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4474 u27 27) u91 91),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R u87 Z1197 87) u88 88),Z5258,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2097,Z6326,Z2097,Z2097⟩,⟨(R u128 Z3239 128),(R (R Z7363 u16 16) u30 30),(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩,⟨⟨Z455,Z4773,Z455,Z455⟩,⟨Z1513,(R Z5486 u22 22),Z1513,Z1513⟩,⟨(R u109 Z2326 109),(R Z6694 u122 122),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3493,(R (R (R Z7655 u30 30) u88 88) u116 116),Z3493,Z3493⟩⟩,⟨⟨(R u109 Z663 109),(R Z4959 u22 22),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1774,Z5709,Z1774,Z1774⟩,⟨(R u49 Z2525 49),(R (R Z6876 u116 116) u122 122),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3713⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32731 ok32731)
