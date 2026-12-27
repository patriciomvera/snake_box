import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s29794 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424585) (lf 57349) (lf 57349)) (node (lf 1008894837821472912) (lf 9150296712871999160344) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 103916399665325) (lf 950357387037261832) (lf 103916399665325) (lf 103916399665325)) (node (lf 1925351) (lf 87970326315020) (lf 1925351) (lf 1925351))) (node (node (lf 79791760605869320014209030) (lf 3408255) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 92919873962120) (lf 109956263641116) (lf 92919873962120) (lf 92919873962120)) (node (lf 99135754527527676485877828) (lf 116009483894820) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1648378493627318350) (lf 8707709957593427836942) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 113810124972175) (lf 11275624488) (lf 113810124972175) (lf 113810124972175)) (node (lf 104465014505614) (lf 900812289551695912) (lf 104465014505614) (lf 104465014505614)) (node (lf 1745107) (lf 1071972721200316458) (lf 1745107) (lf 1745107)) (node (lf 991349) (lf 936856485370658884) (lf 991349) (lf 991349))) (node (node (lf 2080579607) (lf 16644333688) (lf 2080579607) (lf 2080579607)) (node (lf 1499191) (lf 9371873829932193398836) (lf 1499191) (lf 1499191)) (node (lf 761931) (lf 720654014831771656) (lf 761931) (lf 761931)) (node (lf 3391773) (lf 134148204068912) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1204363) (lf 3408215) (lf 1204363) (lf 1204363)) (node (lf 99517413531813) (lf 98966247473176) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564831) (lf 950349690724188172) (lf 1564831) (lf 1564831)) (node (lf 7852630117) (lf 765688905688498188) (lf 7852630117) (lf 7852630117))) (node (node (lf 7379454317793297612932) (lf 13087408144) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 129205167022219) (lf 7822176178857304195102) (lf 129205167022219) (lf 129205167022219)) (node (lf 44535388921925) (lf 950350791846445092) (lf 44535388921925) (lf 44535388921925)) (node (lf 15973843152) (lf 6567806583544469602324) (lf 15973843152) (lf 15973843152))) (node (node (lf 44533509398537) (lf 1116999922052169780) (lf 44533509398537) (lf 44533509398537)) (node (lf 92487031319406406334308386) (lf 9371900844932887904296) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 9002984002601856041108) (lf 950363986925699122) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1144052310303654074) (lf 1098968476816900132) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 1677893641) (lf 6198817656675055681552) (lf 1677893641) (lf 1677893641)) (node (lf 9076653868811560468630) (lf 116560447045686) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056395) (lf 738665112659066888) (lf 2056395) (lf 2056395)) (lf 3326245))) (node (node (node (lf 4630814725) (lf 3195235) (lf 4630814725) (lf 4630814725)) (node (lf 88859811120682653817520134) (lf 9150593950447406153752) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1556640) (lf 1062972117002059788) (lf 1556640) (lf 1556640)) (node (lf 6912794663) (lf 1071933684510490636) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476885643) (lf 107212987154460) (lf 11476885643) (lf 11476885643)) (node (lf 33538393350157) (lf 102265185058846) (lf 33538393350157) (lf 33538393350157)) (node (lf 100949364644900102929432590) (lf 1062965521542905892) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 112434528969722038816768052) (lf 9003074038853966594068) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 936836693155233932) (lf 900827140340645946) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 3557187621) (lf 837764093791649836) (lf 3557187621) (lf 3557187621)) (node (lf 1777815) (lf 1071972722408276028) (lf 1777815) (lf 1777815)) (node (lf 3162371) (lf 846767996390572070) (lf 3162371) (lf 3162371))) (node (node (lf 10671579275) (lf 6715389541134645952528) (lf 10671579275) (lf 10671579275)) (node (lf 34638710399019) (lf 113263120072776) (lf 34638710399019) (lf 34638710399019)) (node (lf 1040479) (lf 846751503716155400) (lf 1040479) (lf 1040479)) (lf 3260721))) (node (node (node (lf 2617434119) (lf 3285391) (lf 2617434119) (lf 2617434119)) (node (lf 57727649128487) (lf 819749693805658140) (lf 57727649128487) (lf 57727649128487)) (node (lf 8412670170696942895236) (lf 1071979316391034894) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040960235) (lf 8707745985290935238668) (lf 16040960235) (lf 16040960235))) (node (node (lf 79174300680324) (lf 810737553727979550) (lf 79174300680324) (lf 79174300680324)) (node (lf 130304812884109) (lf 7600869298665473605672) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535388905489) (lf 1071972720931880998) (lf 44535388905489) (lf 44535388905489)) (node (lf 2023543) (lf 93469226631210) (lf 2023543) (lf 2023543))) (node (node (lf 83417800140907063963435012) (lf 116561319460940) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 64325524299797) (lf 136350985551916) (lf 64325524299797) (lf 64325524299797)) (node (lf 8120967257) (lf 130856849883240) (lf 8120967257) (lf 8120967257)) (node (lf 3195149) (lf 8707709972986590625834) (lf 3195149) (lf 3195149))) (node (node (lf 10551960982613777367054) (lf 1143993478645645328) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 7010609527555859234970) (lf 123159530176596) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 843877) (lf 6272559594774731063308) (lf 843877) (lf 843877)) (lf 3178813)))) (node (node (node (node (lf 548875) (lf 3457357) (lf 548875) (lf 548875)) (node (lf 417827) (lf 7379454317788934766616) (lf 417827) (lf 417827)) (node (lf 34638576148511) (lf 1004407179635572744) (lf 34638576148511) (lf 34638576148511)) (node (lf 1990891) (lf 6272631652368769122316) (lf 1990891) (lf 1990891))) (node (node (lf 92919001325703) (lf 3244417) (lf 92919001325703) (lf 92919001325703)) (node (lf 10994520700901422022666) (lf 622620) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 972891882211819716) (lf 122606956314666) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 16040943823) (lf 87970862727188) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892837519) (lf 1116987273641484332) (lf 13892837519) (lf 13892837519)) (node (lf 130854635749518) (lf 109962437656616) (lf 130854635749518) (lf 130854635749518)) (node (lf 1744981) (lf 116011093688368) (lf 1744981) (lf 1744981)) (node (lf 16712122612) (lf 747687705076613156) (lf 16712122612) (lf 16712122612))) (node (node (lf 3691241495) (lf 17047249022) (lf 3691241495) (lf 3691241495)) (node (lf 7986405415) (lf 123157382692916) (lf 7986405415) (lf 7986405415)) (node (lf 614427) (lf 6272559592575707807752) (lf 614427) (lf 614427)) (node (lf 3522845) (lf 9003074055346641010738) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597587) (lf 3391835) (lf 1597587) (lf 1597587)) (node (lf 125906229469349) (lf 9150422813661565763608) (lf 125906229469349) (lf 125906229469349)) (node (lf 105015911309471) (lf 1004396184787566604) (lf 105015911309471) (lf 105015911309471)) (node (lf 7852564517) (lf 7231889365801174908940) (lf 7852564517) (lf 7852564517))) (node (node (lf 1006739467) (lf 878300893584719896) (lf 1006739467) (lf 1006739467)) (node (lf 33538393350187) (lf 6862963501421172195358) (lf 33538393350187) (lf 33538393350187)) (node (lf 59928551661581) (lf 116009482977316) (lf 59928551661581) (lf 59928551661581)) (node (lf 1949904) (lf 846758097833033748) (lf 1949904) (lf 1949904))) (node (node (lf 79724190736521) (lf 1144021519816441908) (lf 79724190736521) (lf 79724190736521)) (node (lf 100617462112403) (lf 139649252048936) (lf 100617462112403) (lf 100617462112403)) (node (lf 974937) (lf 122607492726834) (lf 974937) (lf 974937)) (node (lf 8523735103) (lf 8707709969688055742500) (lf 8523735103) (lf 8523735103))) (node (node (lf 720660063086346376) (lf 86871082516496) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3691323417) (lf 136351656640566) (lf 3691323417) (lf 3691323417)) (node (lf 1810525) (lf 747672311913824264) (lf 1810525) (lf 1810525)) (lf 3260711))) (node (node (node (lf 13221568645) (lf 3211625) (lf 13221568645) (lf 13221568645)) (node (lf 15503532199) (lf 9372062965723380514840) (lf 15503532199) (lf 15503532199)) (node (lf 1630403) (lf 950350790370050062) (lf 1630403) (lf 1630403)) (node (lf 1108016365720617126) (lf 9002812825677532119052) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 15944059559941) (lf 107214597963804) (lf 15944059559941) (lf 15944059559941)) (node (lf 59927477723173) (lf 10603823134) (lf 59927477723173) (lf 59927477723173)) (node (lf 8191291231262545068174) (lf 1098994318561935396) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 136905641320629) (lf 846766900637040676) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 82814444134824463330082835) (lf 12483584058) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 33538661834773) (lf 7600959372857044434988) (lf 33538661834773) (lf 33538661834773)) (node (lf 1827015) (lf 1062965523287736382) (lf 1827015) (lf 1827015)) (node (lf 3227907) (lf 846770192460939306) (lf 3227907) (lf 3227907))) (node (node (lf 837756402512576650) (lf 810727102864588816) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 94905178124558541550665754) (lf 136352864600136) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2089183) (lf 7674701293364533772296) (lf 2089183) (lf 2089183)) (lf 3195187))) (node (node (node (lf 11208302727) (lf 3195253) (lf 11208302727) (lf 11208302727)) (node (lf 3288670245) (lf 954857684640038940) (lf 3288670245) (lf 3288670245)) (node (lf 4899528711) (lf 1004396185324437524) (lf 4899528711) (lf 4899528711)) (node (lf 16846282987) (lf 765699907113009166) (lf 16846282987) (lf 16846282987))) (node (node (lf 94567664820356) (lf 900827138461597726) (lf 94567664820356) (lf 94567664820356)) (node (lf 1062952877763674252) (lf 6863008542915004121128) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14027448521) (lf 950357389318963242) (lf 14027448521) (lf 14027448521)) (node (lf 16712130803) (lf 97867272699952) (lf 16712130803) (lf 16712130803))) (node (node (lf 117110136283283) (lf 13826023502) (lf 117110136283283) (lf 117110136283283)) (node (lf 99517816152213) (lf 8264961099116549947444) (lf 99517816152213) (lf 99517816152213)) (node (lf 8120901657) (lf 1099008065611399276) (lf 8120901657) (lf 8120901657)) (node (lf 3375377) (lf 9003074050948594499626) (lf 3375377) (lf 3375377))) (node (node (lf 8191210140627843104910) (lf 9371954874934276915216) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 9224218816401005428890) (lf 9372063005305799114848) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 827427) (lf 7010429357724455305228) (lf 827427) (lf 827427)) (lf 3326269)))) (node (node (node (node (lf 1138821) (lf 3457359) (lf 1138821) (lf 1138821)) (node (lf 1466531) (lf 7600833261072361553944) (lf 1466531) (lf 1466531)) (node (lf 1432213954964701238) (lf 116007604387848) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 1990819) (lf 7010501415318493364236) (lf 1990819) (lf 1990819))) (node (node (lf 110511187370117) (lf 878288798419763216) (lf 110511187370117) (lf 110511187370117)) (node (lf 10994736881380117200906) (lf 15033171996) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1663051) (lf 122607493185586) (lf 1663051) (lf 1663051)) (node (lf 1958119) (lf 936836693356052500) (lf 1958119) (lf 1958119))) (node (node (lf 26939175854093) (lf 878304193998700596) (lf 26939175854093) (lf 26939175854093)) (node (lf 1369121227708629008) (lf 11274911784) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 102762974726248130400632852) (lf 122608700391472) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712106200) (lf 7010528450110397169700) (lf 16712106200) (lf 16712106200))) (node (node (lf 12282175639) (lf 7379382255796850196496) (lf 12282175639) (lf 12282175639)) (node (lf 105015642841239) (lf 9150422830154240180278) (lf 105015642841239) (lf 105015642841239)) (node (lf 2056413) (lf 87970057420808) (lf 2056413) (lf 2056413)) (node (lf 3473695) (lf 1062952873401057340) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1409359877) (lf 3318163) (lf 1409359877) (lf 1409359877)) (node (lf 8412526040113757855906) (lf 109961363914776) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12819292319) (lf 950362884863918092) (lf 12819292319) (lf 12819292319)) (node (lf 15906676901) (lf 9002776796880513089548) (lf 15906676901) (lf 15906676901))) (node (node (lf 5033517067) (lf 107212584878104) (lf 5033517067) (lf 5033517067)) (node (lf 24741897609229) (lf 7600869293167915466782) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 1004406082002976804) (lf 1695823) (lf 1695823)) (node (lf 16846332147) (lf 8707664924895688933396) (lf 16846332147) (lf 16846332147))) (node (node (lf 114908697059465) (lf 954870335600754742) (lf 114908697059465) (lf 114908697059465)) (node (lf 133603213631667) (lf 7600869300864496861228) (lf 133603213631667) (lf 133603213631667)) (node (lf 778311) (lf 1098994319501459506) (lf 778311) (lf 778311)) (node (lf 1148555360443678942) (lf 1098968476817358884) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 972865490711134344) (lf 756683907336044560) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 8120606761) (lf 1144016568389828666) (lf 8120606761) (lf 8120606761)) (node (lf 6241820749) (lf 7674611221371986198536) (lf 6241820749) (lf 6241820749)) (lf 3195179))) (node (node (node (lf 11074183301) (lf 3342697) (lf 11074183301) (lf 11074183301)) (node (lf 15503646887) (lf 86866519113756) (lf 15503646887) (lf 15503646887)) (node (lf 46734143692805) (lf 950357387439915022) (lf 46734143692805) (lf 46734143692805)) (node (lf 108807751456828358694338600) (lf 8707709956493916209164) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 42334217805837) (lf 116559171977244) (lf 42334217805837) (lf 42334217805837)) (node (lf 95119232770189) (lf 123155906297886) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712209) (lf 950357389050527782) (lf 1712209) (lf 1712209)) (node (lf 136905641074869) (lf 765703206855852070) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 15944596496403) (lf 954873083104755784) (lf 15944596496403) (lf 15944596496403)) (node (lf 4094074917) (lf 11543347244) (lf 4094074917) (lf 4094074917)) (node (lf 1630359) (lf 116011630919748) (lf 1630359) (lf 1630359)) (node (lf 3318163) (lf 1062942977795948586) (lf 3318163) (lf 3318163))) (node (node (lf 10478164998020038606868) (lf 100065222246416) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 105016045559979) (lf 15033172044) (lf 105016045559979) (lf 105016045559979)) (node (lf 123709890961569) (lf 8781587002582412951560) (lf 123709890961569) (lf 123709890961569)) (lf 3424567))) (node (node (node (lf 1122313) (lf 3342709) (lf 1122313) (lf 1122313)) (node (lf 57727112224777) (lf 12080021532) (lf 57727112224777) (lf 57727112224777)) (node (lf 8486430125394151096454) (lf 950363984912433172) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9224444023324234301610) (lf 6936723447322287325198) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 43431850270727) (lf 1116982328389730334) (lf 43431850270727) (lf 43431850270727)) (node (lf 16040419495) (lf 8264961092519480180776) (lf 16040419495) (lf 16040419495)) (node (lf 14027448465) (lf 950367284923760682) (lf 14027448465) (lf 14027448465)) (node (lf 17114783987) (lf 114359947362352) (lf 17114783987) (lf 17114783987))) (node (node (lf 117110136283269) (lf 14228676692) (lf 117110136283269) (lf 117110136283269)) (node (lf 134702859460773) (lf 7600896326860307644468) (lf 134702859460773) (lf 134702859460773)) (node (lf 14564368537) (lf 720652915320127496) (lf 14564368537) (lf 14564368537)) (node (lf 3424531) (lf 882808885621522480) (lf 3424531) (lf 3424531))) (node (node (lf 123705863954585) (lf 774702701744455704) (lf 123705863954585) (lf 123705863954585)) (node (lf 33539064504349) (lf 950340894362599432) (lf 33539064504349) (lf 33539064504349)) (node (lf 876611) (lf 9002677717688710758412) (lf 876611) (lf 876611)) (lf 3178821)))) (node (node (node (node (lf 1138823) (lf 3424597) (lf 1138823) (lf 1138823)) (node (lf 88255274414894044227608610) (lf 7379508360984463310872) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 17114325179) (lf 1098994316682887176) (lf 17114325179) (lf 17114325179)) (node (lf 7315726437) (lf 9002749775282748817420) (lf 7315726437) (lf 7315726437))) (node (node (lf 110512261243017) (lf 900827137522073616) (lf 110512261243017) (lf 110512261243017)) (node (lf 102815948431499) (lf 6715371534432717832222) (lf 102815948431499) (lf 102815948431499)) (node (lf 99740291179273090748661770) (lf 116012436684880) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 140203773485263) (lf 6936714443421567451156) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 44533509398543) (lf 954870335466537012) (lf 44533509398543) (lf 44533509398543)) (node (lf 32439284441139) (lf 113260972589096) (lf 32439284441139) (lf 32439284441139)) (node (lf 134704470204565) (lf 130856849883184) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114816747) (lf 846766893926055972) (lf 17114816747) (lf 17114816747))) (node (node (lf 12282224791) (lf 819734300642738192) (lf 12282224791) (lf 12282224791)) (node (lf 1107989974220161190) (lf 109963377180726) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1826971) (lf 6272631650169745866760) (lf 1826971) (lf 1826971)) (lf 3195173))) (node (node (node (lf 2483134469) (lf 3473761) (lf 2483134469) (lf 2483134469)) (node (lf 1368103) (lf 9371873814539030609944) (lf 1368103) (lf 1368103)) (node (lf 12752224416) (lf 950363984375562252) (lf 12752224416) (lf 12752224416)) (node (lf 1892455) (lf 882782497342357516) (lf 1892455) (lf 1892455))) (node (node (lf 13624254603) (lf 10939990040) (lf 13624254603) (lf 13624254603)) (node (lf 59926403964941) (lf 100066161770526) (lf 59926403964941) (lf 59926403964941)) (node (lf 61028197556295) (lf 950373881590972452) (lf 61028197556295) (lf 61028197556295)) (node (lf 66528306159701) (lf 7674728321559367811092) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 114909770817677) (lf 1116992771199623222) (lf 114909770817677) (lf 114909770817677)) (node (lf 8929061900174174208146) (lf 7822239236948668891180) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1777875) (lf 116011094048828) (lf 1777875) (lf 1777875)) (node (lf 9408965512754617893054) (lf 846767993437683750) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 3959660571) (lf 9150341744470226436112) (lf 3959660571) (lf 3959660571)) (node (lf 1405189058061565992) (lf 123157785346106) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 15034196180) (lf 74773770403848) (lf 15034196180) (lf 15034196180)) (lf 3326251))) (node (node (node (lf 1105927) (lf 3309933) (lf 1105927) (lf 1105927)) (node (lf 26940786663461) (lf 819747494782369820) (lf 26940786663461) (lf 26940786663461)) (node (lf 117111478853765) (lf 1004417075643023374) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449976939) (lf 7674701295563557027852) (lf 7449976939) (lf 7449976939))) (node (node (lf 81000834017453136398098436) (lf 1335324) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 130303739125901) (lf 7822194198753371848744) (lf 130303739125901) (lf 130303739125901)) (node (lf 53331750412361) (lf 116009617653798) (lf 53331750412361) (lf 53331750412361)) (node (lf 1117027414004367540) (lf 801734202898137130) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 46731190542357) (lf 13423370312) (lf 46731190542357) (lf 46731190542357)) (node (lf 7852171301) (lf 8265096202707324796972) (lf 7852171301) (lf 7852171301)) (node (lf 5973385289) (lf 1098994321514725456) (lf 5973385289) (lf 5973385289)) (node (lf 3227913) (lf 9002812842170206535722) (lf 3227913) (lf 3227913))) (node (node (lf 1302559) (lf 109960827043856) (lf 1302559) (lf 1302559)) (node (lf 138001394393259) (lf 123159127523406) (lf 138001394393259) (lf 138001394393259)) (node (lf 8302034753247350751392) (lf 6936615359831718608908) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3359035))) (node (node (node (lf 40134926082057) (lf 3219847) (lf 40134926082057) (lf 40134926082057)) (node (lf 7046766601) (lf 12214255644) (lf 7046766601) (lf 7046766601)) (node (lf 57729796874309) (lf 122605479460884) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726061) (lf 936826793187737614) (lf 15906726061) (lf 15906726061))) (node (node (lf 9731956875) (lf 878301994170105896) (lf 9731956875) (lf 9731956875)) (node (lf 12819161231) (lf 7600896320263237877800) (lf 12819161231) (lf 12819161231)) (node (lf 15101206673) (lf 116009886089258) (lf 15101206673) (lf 15101206673)) (node (lf 16577781943) (lf 134151156957232) (lf 16577781943) (lf 16577781943))) (node (node (lf 7822230218758660702340) (lf 15033172035) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1098981675319574692) (lf 954862082686812212) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 16711885001) (lf 6567671468958578475016) (lf 16711885001) (lf 16711885001)) (node (lf 3375385) (lf 1071960072789655600) (lf 3375385) (lf 3375385))) (node (node (lf 10805780625) (lf 1143997876691763224) (lf 10805780625) (lf 10805780625)) (node (lf 1423171021246464044) (lf 950350789967396872) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1925349) (lf 801728703997820940) (lf 1925349) (lf 1925349)) (lf 3293509))))) (node (node (node (node (node (lf 90117) (lf 3342667) (lf 90117) (lf 90117)) (node (lf 303139) (lf 86871619387416) (lf 303139) (lf 303139)) (node (lf 12685058221) (lf 1004400582565707784) (lf 12685058221) (lf 12685058221)) (node (lf 1990887) (lf 1062937482385784844) (lf 1990887) (lf 1990887))) (node (node (lf 79791760605869320014209028) (lf 3506559) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 11342758024) (lf 13422362652) (lf 11342758024) (lf 11342758024)) (node (lf 99135164195684672269221896) (lf 122606553661476) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1648386740300103758) (lf 8781496933888400261134) (lf 1648386740300103758) (lf 1648386740300103758))) (node (node (lf 13892722831) (lf 13087604776) (lf 13892722831) (lf 13892722831)) (node (lf 130854635782310) (lf 7600959370658021179432) (lf 130854635782310) (lf 130854635782310)) (node (lf 1728707) (lf 1098994318964588586) (lf 1728707) (lf 1728707)) (node (lf 8121131113) (lf 6272640672762163413028) (lf 8121131113) (lf 8121131113))) (node (node (lf 3691192343) (lf 16643981379) (lf 3691192343) (lf 3691192343)) (node (lf 4228309043) (lf 9150539922645040398388) (lf 4228309043) (lf 4228309043)) (node (lf 761883) (lf 639585917098639368) (lf 761883) (lf 761883)) (node (lf 3440925) (lf 1099008059235991600) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1335435) (lf 3424599) (lf 1335435) (lf 1335435)) (node (lf 95119098552453) (lf 7379517368183718068248) (lf 95119098552453) (lf 95119098552453)) (node (lf 2089151) (lf 1004392886252634124) (lf 2089151) (lf 2089151)) (node (lf 7315693637) (lf 6567806579146423091212) (lf 7315693637) (lf 7315693637))) (node (node (lf 7379454317793767399558) (lf 1144021517400522768) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 8633913990596238000266) (lf 8264898036627138740254) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 42336231399437) (lf 1004393987374891044) (lf 42336231399437) (lf 42336231399437)) (node (lf 1949932) (lf 8707628896098669903892) (lf 1949932) (lf 1949932))) (node (node (lf 10035389073414974177288) (lf 12080021539) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 92487031301390908245950482) (lf 123156577386536) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9003002017000365523092) (lf 950367285460631602) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2089087) (lf 8707664933691781955620) (lf 2089087) (lf 2089087))) (node (node (lf 10330573011789929414664) (lf 6346391609265000529936) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 3691421737) (lf 9150593966940080570422) (lf 3691421737) (lf 3691421737)) (node (lf 1663131) (lf 747672308155727880) (lf 1663131) (lf 1663131)) (lf 3162407))) (node (node (node (lf 9463472261) (lf 3228003) (lf 9463472261) (lf 9463472261)) (node (lf 10847144912192639614982) (lf 123155503644696) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1540256) (lf 1071979316256817164) (lf 1540256) (lf 1540256)) (node (lf 16040911015) (lf 1098955282677366796) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624500363) (lf 98966985670684) (lf 13624500363) (lf 13624500363)) (node (lf 59927477755949) (lf 9150485867354883948574) (lf 59927477755949) (lf 59927477755949)) (node (lf 131405666967755) (lf 1062972118612672548) (lf 131405666967755) (lf 131405666967755)) (node (lf 13724904574675183108148) (lf 765702107344224292) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 936836693155233928) (lf 107214866579514) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 3557187605) (lf 7600896322462261133356) (lf 3557187605) (lf 3557187605)) (node (lf 1728711) (lf 1098994320172548156) (lf 1728711) (lf 1728711)) (node (lf 3187075) (lf 8707709970787567370278) (lf 3187075) (lf 3187075))) (node (node (lf 12550660251) (lf 6862963493724590800912) (lf 12550660251) (lf 12550660251)) (node (lf 33539064487979) (lf 9371873840927309676616) (lf 33539064487979) (lf 33539064487979)) (node (lf 778271) (lf 8707709954294892953608) (lf 778271) (lf 778271)) (lf 3309873))) (node (node (node (lf 4765048839) (lf 3342703) (lf 4765048839) (lf 4765048839)) (node (lf 2751782921) (lf 900814488306286620) (lf 2751782921) (lf 2751782921)) (node (lf 1026937276495052932) (lf 950349691261059092) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16846266603) (lf 1098955282677825548) (lf 16846266603) (lf 16846266603))) (node (node (lf 774698310208405636) (lf 878300893987373086) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 846771849111306380) (lf 8264952085320225423400) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 53331750395921) (lf 1098994318696153126) (lf 53331750395921) (lf 53331750395921)) (node (lf 8523817079) (lf 1062942981286101034) (lf 8523817079) (lf 8523817079))) (node (node (lf 83418980840614172431630340) (lf 1335372) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103915996995749) (lf 139649520484396) (lf 103915996995749) (lf 103915996995749)) (node (lf 6510288921) (lf 134154579509352) (lf 6510288921) (lf 6510288921)) (node (lf 3244301) (lf 8781496949281563050026) (lf 3244301) (lf 3244301))) (node (node (lf 86441664369572064459407374) (lf 113259361976336) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 9224227824150620029098) (lf 136353669906516) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 876645) (lf 666609713886167052) (lf 876645) (lf 876645)) (lf 3195197)))) (node (node (node (node (lf 548883) (lf 3359055) (lf 548883) (lf 548883)) (node (lf 1351843) (lf 8264898033328603856920) (lf 1351843) (lf 1351843)) (node (lf 69823216705591) (lf 950367282642059272) (lf 69823216705591) (lf 69823216705591)) (node (lf 1925315) (lf 738667307924226060) (lf 1925315) (lf 1925315))) (node (node (lf 84122371432581) (lf 3277185) (lf 84122371432581) (lf 84122371432581)) (node (lf 10994736881380184383522) (lf 13825064988) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 7969930299079227113608) (lf 10738098224) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1958123) (lf 801728704534691860) (lf 1958123) (lf 1958123))) (node (node (lf 7600770206283894702214) (lf 11544059948) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 26941055115281) (lf 927833887450169384) (lf 26941055115281) (lf 26941055115281)) (node (lf 64327135043605) (lf 122608163455024) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905708437720) (lf 765702099828031524) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10268893331) (lf 5829855753602429288464) (lf 10268893331) (lf 10268893331)) (node (lf 34638307680295) (lf 136351522422836) (lf 34638307680295) (lf 34638307680295)) (node (lf 104576584825608356753915930) (lf 7674512142180183867400) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3359007) (lf 882808888037507132) (lf 3359007) (lf 3359007)))) (node (node (node (lf 7158066364012550996100) (lf 3440987) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 99517413499013) (lf 102264782405656) (lf 99517413499013) (lf 99517413499013)) (node (lf 140200551866551) (lf 122604942131212) (lf 140200551866551) (lf 140200551866551)) (node (lf 6778560549) (lf 765688909446594572) (lf 6778560549) (lf 6778560549))) (node (node (lf 2885787659) (lf 878301993096364056) (lf 2885787659) (lf 2885787659)) (node (lf 26941055131661) (lf 7379472335485979164702) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344827939109294114947140) (lf 122606552743972) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1933520) (lf 81370840170516) (lf 1933520) (lf 1933520))) (node (node (lf 88520417992845) (lf 878304194132918326) (lf 88520417992845) (lf 88520417992845)) (node (lf 133602945179827) (lf 6715425585324827770924) (lf 133602945179827) (lf 133602945179827)) (node (lf 729111) (lf 1062965522482430002) (lf 729111) (lf 729111)) (node (lf 115457101795695841518534718) (lf 8781496945983028166692) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 7969714099905612644488) (lf 6641584550441164013584) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8120623145) (lf 139650191573046) (lf 8120623145) (lf 8120623145)) (node (lf 6510321749) (lf 765686706665242632) (lf 6510321749) (lf 6510321749)) (lf 3309863))) (node (node (node (lf 10000375941) (lf 3228009) (lf 10000375941) (lf 10000375941)) (node (lf 100616656707719) (lf 139648178307096) (lf 100616656707719) (lf 100616656707719)) (node (lf 1663171) (lf 950352989393338382) (lf 1663171) (lf 1663171)) (node (lf 13282196222757368004680) (lf 7231970430594467725324) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 24740957921293) (lf 107214866432028) (lf 24740957921293) (lf 24740957921293)) (node (lf 59926403915789) (lf 1144001175227039774) (lf 59926403915789) (lf 59926403915789)) (node (lf 8781650092566125297806) (lf 950352991003951142) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 134706483601589) (lf 855774099891798052) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10403094675) (lf 13087752250) (lf 10403094675) (lf 10403094675)) (node (lf 29140480991253) (lf 109962706092076) (lf 29140480991253) (lf 29140480991253)) (node (lf 2023647) (lf 1062972120357503038) (lf 2023647) (lf 2023647)) (node (lf 3252619) (lf 855777391849898026) (lf 3252619) (lf 3252619))) (node (node (lf 33537050976269) (lf 98965710602256) (lf 33537050976269) (lf 33537050976269)) (node (lf 94905178124558541550600218) (lf 139651399532616) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1826975) (lf 7674728314962298044424) (lf 1826975) (lf 1826975)) (lf 3227955))) (node (node (node (lf 11208351879) (lf 3228021) (lf 11208351879) (lf 11208351879)) (node (lf 57727649128485) (lf 1116987273641295900) (lf 57727649128485) (lf 57727649128485)) (node (lf 6912860231) (lf 122605479002132) (lf 6912860231) (lf 6912860231)) (node (lf 16040943819) (lf 87970460073998) (lf 16040943819) (lf 16040943819))) (node (node (lf 1171471) (lf 107212987531294) (lf 1171471) (lf 1171471)) (node (lf 1062952877763625100) (lf 819747496258879528) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 114912858284177) (lf 1004400584847409194) (lf 114912858284177) (lf 114912858284177)) (node (lf 17114800375) (lf 103364830920752) (lf 17114800375) (lf 17114800375))) (node (node (lf 99516071190661) (lf 14227767331) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702322573477) (lf 100067638165556) (lf 134702322573477) (lf 134702322573477)) (node (lf 15101272277) (lf 1099009165123027054) (lf 15101272277) (lf 15101272277)) (node (lf 3408145) (lf 846774590507466800) (lf 3408145) (lf 3408145))) (node (node (lf 8191210140627843072142) (lf 136349106503696) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9224227823600260169882) (lf 139653010145376) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876647) (lf 7674512144379207122956) (lf 876647) (lf 876647)) (lf 3162431)))) (node (node (node (node (lf 1204357) (lf 3539279) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 7822194189957278826520) (lf 1351717) (lf 1351717)) (node (lf 12819325111) (lf 122604674154504) (lf 12819325111) (lf 12819325111)) (node (lf 1597603) (lf 738667311682322444) (lf 1597603) (lf 1597603))) (node (node (lf 92919001391241) (lf 756683904920084496) (lf 92919001391241) (lf 92919001391241)) (node (lf 12550774955) (lf 16643981340) (lf 12550774955) (lf 12550774955)) (node (lf 5302231115) (lf 122608164274236) (lf 5302231115) (lf 5302231115)) (node (lf 17114718415) (lf 6272631656766815633428) (lf 17114718415) (lf 17114718415))) (node (node (lf 44531361898509) (lf 900827139937992756) (lf 44531361898509) (lf 44531361898509)) (node (lf 167129056083984) (lf 1144006672785178664) (lf 167129056083984) (lf 167129056083984)) (node (lf 134704738771141) (lf 122609505796144) (lf 134704738771141) (lf 134704738771141)) (node (lf 2056315) (lf 8707628904894762926116) (lf 2056315) (lf 2056315))) (node (node (lf 10671546515) (lf 83572547584016) (lf 10671546515) (lf 10671546515)) (node (lf 135802505322675) (lf 102266795671606) (lf 135802505322675) (lf 135802505322675)) (node (lf 1810587) (lf 846764700003172360) (lf 1810587) (lf 1810587)) (node (lf 3490079) (lf 1071960072790016060) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483101701) (lf 3375457) (lf 2483101701) (lf 2483101701)) (node (lf 8412490009117514285188) (lf 10201169944) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114325175) (lf 846753702135431180) (lf 17114325175) (lf 17114325175)) (node (lf 16443547845) (lf 801717702841729036) (lf 16443547845) (lf 16443547845))) (node (node (lf 9597722763) (lf 954870333587488792) (lf 9597722763) (lf 9597722763)) (node (lf 59926403964965) (lf 98966650126366) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535523139655) (lf 950363985986175012) (lf 44535523139655) (lf 44535523139655)) (node (lf 16443662515) (lf 9002812830075578630164) (lf 16443662515) (lf 16443662515))) (node (node (lf 114909770817679) (lf 1008906383028650038) (lf 114909770817679) (lf 114909770817679)) (node (lf 6863008549520194945170) (lf 7822230229749414133804) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 581655) (lf 950363987596787772) (lf 581655) (lf 581655)) (node (lf 1148555360443547838) (lf 9003074047650059616292) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 972865490711117960) (lf 7600815242275805528080) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 8120606745) (lf 113262180548666) (lf 8120606745) (lf 8120606745)) (node (lf 6241820701) (lf 801715503818473480) (lf 6241820701) (lf 6241820701)) (lf 3244331))) (node (node (node (lf 13221666949) (lf 3178861) (lf 13221666949) (lf 13221666949)) (node (lf 127005875298439) (lf 1116979577059786780) (lf 127005875298439) (lf 127005875298439)) (node (lf 97926681079912863791333380) (lf 950362884998135822) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282196222757367775272) (lf 8781496932788888633356) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 80999653353768227677749252) (lf 116561319460892) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130303739125925) (lf 136350046027806) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535523156041) (lf 950362886608748582) (lf 44535523156041) (lf 44535523156041)) (node (lf 134705544077493) (lf 91270202916902) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 46731190509587) (lf 954873085252239432) (lf 46731190509587) (lf 46731190509587)) (node (lf 4094074901) (lf 1144008871808434220) (lf 4094074901) (lf 4094074901)) (node (lf 2023575) (lf 1071972722945146948) (lf 2023575) (lf 2023575)) (node (lf 3326211) (lf 1098971775351783466) (lf 3326211) (lf 3326211))) (node (node (lf 10478164998020038606860) (lf 9371765723749927010320) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 103916399648939) (lf 16643981388) (lf 103916399648939) (lf 103916399648939)) (node (lf 123709890896033) (lf 9002947931467330224136) (lf 123709890896033) (lf 123709890896033)) (lf 3178809))) (node (node (node (lf 22541666230281) (lf 3252619) (lf 22541666230281) (lf 22541666230281)) (node (lf 3288670217) (lf 100060658843676) (lf 3288670217) (lf 3288670217)) (node (lf 1646665) (lf 950367283447365652) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 7010510423617259749390) (lf 1941613) (lf 1941613))) (node (node (lf 43432789811215) (lf 10940039198) (lf 43432789811215) (lf 43432789811215)) (node (lf 12819193999) (lf 100066832859176) (lf 12819193999) (lf 12819193999)) (node (lf 15101206729) (lf 1004410480452206634) (lf 15101206729) (lf 15101206729)) (node (lf 16577880247) (lf 10738270256) (lf 16577880247) (lf 16577880247))) (node (node (lf 810731505810817156) (lf 1117015863829921888) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702859460757) (lf 102266661453876) (lf 134702859460757) (lf 134702859460757)) (node (lf 15101272265) (lf 6051162634893771505672) (lf 15101272265) (lf 15101272265)) (node (lf 3178773) (lf 936852081955274800) (lf 3178773) (lf 3178773))) (node (node (lf 10805829777) (lf 810731499300290584) (lf 10805829777) (lf 10805829777)) (node (lf 33539064438813) (lf 1004384089891045384) (lf 33539064438813) (lf 33539064438813)) (node (lf 942147) (lf 738678309214519308) (lf 942147) (lf 942147)) (lf 3195205)))) (node (node (node (node (lf 1204359) (lf 3473749) (lf 1204359) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 810731500911099928) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564855) (lf 1004380791624548364) (lf 1564855) (lf 1564855)) (node (lf 7852597349) (lf 6272640659568023879692) (lf 7852597349) (lf 7852597349))) (node (node (lf 6198790635083801870468) (lf 107212048007184) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 129205167038635) (lf 6862945487022662680606) (lf 129205167038635) (lf 129205167038635)) (node (lf 15772278987) (lf 14161281128) (lf 15772278987) (lf 15772278987)) (node (lf 17114718443) (lf 8707601874500905631764) (lf 17114718443) (lf 17114718443))) (node (node (lf 26939175837705) (lf 1008905283517022260) (lf 26939175837705) (lf 26939175837705)) (node (lf 32439150206995) (lf 9371873823335123632168) (lf 32439150206995) (lf 32439150206995)) (node (lf 9003002018649834406084) (lf 134155384815664) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114816699) (lf 855774093315014692) (lf 17114816699) (lf 17114816699))) (node (node (lf 12282159239) (lf 1116971880478375952) (lf 12282159239) (lf 12282159239)) (node (lf 1107989974220161174) (lf 12214435894) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1728715) (lf 738665108900970504) (lf 1728715) (lf 1728715)) (lf 3227941))) (node (node (node (lf 4630618117) (lf 3514795) (lf 4630618117) (lf 4630618117)) (node (lf 10846928731713944436742) (lf 8265096191712208519192) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1556668) (lf 1004407179904008204) (lf 1556668) (lf 1556668)) (node (lf 7449944167) (lf 936825693676109836) (lf 7449944167) (lf 7449944167))) (node (node (lf 10403045515) (lf 10201096216) (lf 10403045515) (lf 10403045515)) (node (lf 33538393350181) (lf 9371765731446508404766) (lf 33538393350181) (lf 33538393350181)) (node (lf 100949364644900102929465414) (lf 1004417077119418404) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 66528306045013) (lf 8707745989688981749780) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 114909770817673) (lf 12215148598) (lf 114909770817673) (lf 114909770817673)) (node (lf 8929061901273685835922) (lf 9150404810258172526636) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1827033) (lf 122608163815484) (lf 1827033) (lf 1827033)) (node (lf 8523817057) (lf 91266444820518) (lf 8523817057) (lf 8523817057))) (node (node (lf 3959676955) (lf 92368640737296) (lf 3959676955) (lf 3959676955)) (node (lf 1405189057927249944) (lf 136351925076026) (lf 1405189057927249944) (lf 1405189057927249944)) (node (lf 1826911) (lf 7674647250169005228040) (lf 1826911) (lf 1826911)) (lf 3178801))) (node (node (node (lf 1006706695) (lf 3342701) (lf 1006706695) (lf 1006706695)) (node (lf 2751782949) (lf 1116985074618007580) (lf 2751782949) (lf 2751782949)) (node (lf 1026937276696404162) (lf 122605076807694) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7315742763) (lf 8707718963693170966540) (lf 7315742763) (lf 7315742763))) (node (node (lf 95117487743115) (lf 1597468) (lf 95117487743115) (lf 95117487743115)) (node (lf 103915460010125) (lf 9150359772062875484200) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535523123217) (lf 122606687420454) (lf 44535523123217) (lf 44535523123217)) (node (lf 9150688575524852891828) (lf 846770199171924010) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 46732801155093) (lf 1144024267454660680) (lf 46732801155093) (lf 46732801155093)) (node (lf 7852171285) (lf 9150539918246993887276) (lf 7852171285) (lf 7852171285)) (node (lf 8120901717) (lf 129756532932712) (lf 8120901717) (lf 8120901717)) (node (lf 3293449) (lf 7231970447087142141994) (lf 3293449) (lf 3293449))) (node (node (lf 10551960965571011592206) (lf 9371846788543219826704) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 105015911276715) (lf 136353267253326) (lf 105015911276715) (lf 105015911276715)) (node (lf 1013431976714764448) (lf 7674485122781442850828) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3391803))) (node (node (node (lf 79790579942186610048679940) (lf 3416479) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 92919941079177) (lf 1144014369366392860) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535120437257) (lf 1062965520469164052) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676909) (lf 7231970431693979353102) (lf 15906676909) (lf 15906676909))) (node (node (lf 113809185431691) (lf 878304193193394216) (lf 113809185431691) (lf 113809185431691)) (node (lf 16040583335) (lf 8264979106917989695528) (lf 16040583335) (lf 16040583335)) (node (lf 1008921229322158224) (lf 122606955855914) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2039929) (lf 846774597218435122) (lf 2039929) (lf 2039929))) (node (node (lf 954862087049461892) (lf 15033983072) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1098981675319574676) (lf 1116991671688069172) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 14564270233) (lf 6936606350433440595976) (lf 14564270233) (lf 14564270233)) (node (lf 3408153) (lf 1098981670956531760) (lf 3408153) (lf 3408153))) (node (node (lf 123705863905425) (lf 6346391613663047041048) (lf 123705863905425) (lf 123705863905425)) (node (lf 1423171020843745308) (lf 950352988990685192) (lf 1423171020843745308) (lf 1423171020843745308)) (node (lf 1990885) (lf 846764700271607820) (lf 1990885) (lf 1990885)) (lf 3342661))))) (node (node (node (node (node (lf 90119) (lf 3375437) (lf 90119) (lf 90119)) (node (lf 319523) (lf 9371657641756916432920) (lf 319523) (lf 319523)) (node (lf 103916332548268) (lf 950362884595482632) (lf 103916332548268) (lf 103916332548268)) (node (lf 1892547) (lf 1071944681640542220) (lf 1892547) (lf 1892547))) (node (node (lf 84122371432583) (lf 3539327) (lf 84122371432583) (lf 84122371432583)) (node (lf 11342741640) (lf 113254932774940) (lf 11342741640) (lf 11342741640)) (node (lf 99135754527527676485877768) (lf 116009618112550) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1648386740300070990) (lf 738678309751390228) (lf 1648386740300070990) (lf 1648386740300070990))) (node (node (lf 10671480971) (lf 1144021519011135528) (lf 10671480971) (lf 10671480971)) (node (lf 130853293572238) (lf 7822320299542938452008) (lf 130853293572238) (lf 130853293572238)) (node (lf 1990867) (lf 1099000916034355242) (lf 1990867) (lf 1990867)) (node (lf 991337) (lf 747687701318516772) (lf 991337) (lf 991337))) (node (node (lf 3691175955) (lf 16644595832) (lf 3691175955) (lf 3691175955)) (node (lf 3691405351) (lf 116560312827956) (lf 3691405351) (lf 3691405351)) (node (lf 680011) (lf 6936615357632695353352) (lf 680011) (lf 680011)) (node (lf 3473693) (lf 8707746006181656166450) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1597579) (lf 3473751) (lf 1597579) (lf 1597579)) (node (lf 125905692598437) (lf 7600878297068635340824) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325151) (lf 1004393985764278284) (lf 17114325151) (lf 17114325151)) (node (lf 7315693605) (lf 6936741460621285212172) (lf 7315693605) (lf 7315693605))) (node (node (lf 7379454317793767399556) (lf 107212584484888) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1417261) (lf 92369580261406) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 950352990869733412) (lf 44535388872717) (lf 44535388872717)) (node (lf 15973843152) (lf 9002776801278559600660) (lf 15973843152) (lf 15973843152))) (node (node (lf 10035389090457605750792) (lf 12080930868) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 92487031319405306755432466) (lf 9371954888128416448552) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 729171) (lf 950373882530496562) (lf 729171) (lf 729171)) (node (lf 8523833455) (lf 9002812838871671652388) (lf 8523833455) (lf 8523833455))) (node (node (lf 88520954929289) (lf 6641539514444890226704) (lf 88520954929289) (lf 88520954929289)) (node (lf 3691421721) (lf 123157516910646) (lf 3691421721) (lf 3691421721)) (node (lf 2056347) (lf 6936723444023752441864) (lf 2056347) (lf 2056347)) (lf 3211559))) (node (node (node (lf 10000343173) (lf 3309923) (lf 10000343173) (lf 10000343173)) (node (lf 12282306727) (lf 9371954879332323426328) (lf 12282306727) (lf 12282306727)) (node (lf 565315) (lf 950349690858405902) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 6936777489418304241676) (lf 16577781927) (lf 16577781927))) (node (node (lf 7453250302387237781643) (lf 107214463729692) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926672416781) (lf 109961766567966) (lf 59926672416781) (lf 59926672416781)) (node (lf 131405532717199) (lf 1071972720797663268) (lf 131405532717199) (lf 131405532717199)) (node (lf 13724918087123332661300) (lf 90170691289124) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 936836693155217544) (lf 954870335869190202) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 7852171315) (lf 7822257251347178405932) (lf 7852171315) (lf 7852171315)) (node (lf 2023635) (lf 116011228266558) (lf 2023635) (lf 2023635)) (node (lf 3195139) (lf 8781496947082539794470) (lf 3195139) (lf 3195139))) (node (node (lf 12550627475) (lf 774698305845559312) (lf 12550627475) (lf 12550627475)) (node (lf 34638576115755) (lf 116561655005256) (lf 34638576115755) (lf 34638576115755)) (node (lf 1843423) (lf 8781496930589865377800) (lf 1843423) (lf 1843423)) (lf 3326257))) (node (node (node (lf 9597689991) (lf 3482023) (lf 9597689991) (lf 9597689991)) (node (lf 7046766631) (lf 94563100622876) (lf 7046766631) (lf 7046766631)) (node (lf 1630279) (lf 950350790772703252) (lf 1630279) (lf 1630279)) (node (lf 15906726091) (lf 9003074034455920082956) (lf 15906726091) (lf 15906726091))) (node (node (lf 94567664820362) (lf 819744752982736926) (lf 94567664820362) (lf 94567664820362)) (node (lf 1062952877763674276) (lf 9150395800859894513704) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 53331750363153) (lf 116009885630506) (lf 53331750363153) (lf 53331750363153)) (node (lf 8121147447) (lf 1071950180540858410) (lf 8121147447) (lf 8121147447))) (node (node (lf 83418980840616371454885892) (lf 1597516) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 103915996995733) (lf 819754093328646196) (lf 103915996995733) (lf 103915996995733)) (node (lf 8120901705) (lf 1071986467847127148) (lf 8120901705) (lf 8120901705)) (node (lf 3293453) (lf 9002857878166480322602) (lf 3293453) (lf 3293453))) (node (node (lf 8191075032088930599054) (lf 116557896908816) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 9224227824150620029082) (lf 139652204838996) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 942181) (lf 6567707499954620760076) (lf 942181) (lf 942181)) (lf 3244349)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408207) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368227) (lf 92369177608216) (lf 1368227) (lf 1368227)) (node (lf 69823216705567) (lf 950373879711924232) (lf 69823216705567) (lf 69823216705567)) (node (lf 1925283) (lf 6567779557548658819084) (lf 1925283) (lf 1925283))) (node (node (lf 92918464454789) (lf 878285499884830736) (lf 92918464454789) (lf 92918464454789)) (node (lf 10994736873683535806474) (lf 1117009263874179100) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 972888033719779464) (lf 14966587440) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 17114718439) (lf 846764700808478740) (lf 17114718439) (lf 17114718439))) (node (node (lf 1187857) (lf 13087637548) (lf 1187857) (lf 1187857)) (node (lf 1369121227708629008) (lf 1008898681950797864) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 102762974726248130400632900) (lf 122608297689136) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136905708437720) (lf 6567806592340562624548) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10671562903) (lf 6346364587667236257808) (lf 10671562903) (lf 10671562903)) (node (lf 93696104730988573316399126) (lf 139650057355316) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1827037) (lf 8707529810309797806088) (lf 1827037) (lf 1827037)) (node (lf 3408159) (lf 8707746011679214305340) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1089541) (lf 3490139) (lf 1089541) (lf 1089541)) (node (lf 125906229502117) (lf 7600959361861928157208) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819325087) (lf 1004400582834143244) (lf 12819325087) (lf 12819325087)) (node (lf 16443613413) (lf 8707628891700623392780) (lf 16443613413) (lf 16443613413))) (node (node (lf 5033271307) (lf 878304192119652376) (lf 5033271307) (lf 5033271307)) (node (lf 59926672416811) (lf 774706002426953758) (lf 59926672416811) (lf 59926672416811)) (node (lf 100344237589254090412032012) (lf 950357388916310052) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1990771) (lf 1062930883168043028) (lf 1990771) (lf 1990771))) (node (node (lf 114908697059469) (lf 900827140072210486) (lf 114908697059469) (lf 114908697059469)) (node (lf 133602810945683) (lf 6862999537914772619308) (lf 133602810945683) (lf 133602810945683)) (node (lf 680007) (lf 1062972119552196658) (lf 680007) (lf 680007)) (node (lf 140204578889967) (lf 9002857874867945439268) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 972865490711134356) (lf 6715371526736136437776) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 8120623129) (lf 109963645616186) (lf 8120623129) (lf 8120623129)) (node (lf 6510321741) (lf 6567806576947399835656) (lf 6510321741) (lf 6510321741)) (lf 3326247))) (node (node (node (lf 11074117765) (lf 3260777) (lf 11074117765) (lf 11074117765)) (node (lf 127005875314855) (lf 756691601501437980) (lf 127005875314855) (lf 127005875314855)) (node (lf 1613893) (lf 1004396184921784334) (lf 1613893) (lf 1613893)) (node (lf 13282196222757368004648) (lf 7674692288364302270476) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 42333143965709) (lf 109964249595932) (lf 42333143965709) (lf 42333143965709)) (node (lf 59927477723149) (lf 113260301500446) (lf 59927477723149) (lf 59927477723149)) (node (lf 8781650092566125265038) (lf 1004396186532397094) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 136905641205973) (lf 90170691747876) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12013707411) (lf 109964249628744) (lf 12013707411) (lf 12013707411)) (node (lf 64324987412517) (lf 954857684640301100) (lf 64324987412517) (lf 64324987412517)) (node (lf 1826967) (lf 1071972722542493758) (lf 1826967) (lf 1826967)) (node (lf 3285391) (lf 882798990016774186) (lf 3285391) (lf 3285391))) (node (node (lf 10478020865789331144716) (lf 6863008529720864587792) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 94905178124557991190806554) (lf 13825065036) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1843297) (lf 936823496263729160) (lf 1843297) (lf 1843297)) (lf 3277107))) (node (node (node (lf 13356032135) (lf 3277173) (lf 13356032135) (lf 13356032135)) (node (lf 2751766537) (lf 11543085084) (lf 2751766537) (lf 2751766537)) (node (lf 13893181639) (lf 950357387842568212) (lf 13893181639) (lf 13893181639)) (node (lf 16040943787) (lf 738668407435853838) (lf 16040943787) (lf 16040943787))) (node (node (lf 17043571204107) (lf 954870333990141982) (lf 17043571204107) (lf 17043571204107)) (node (lf 12819194023) (lf 7600878305864728363048) (lf 12819194023) (lf 12819194023)) (node (lf 15101206735) (lf 950362886877184042) (lf 15101206735) (lf 15101206735)) (node (lf 16712130791) (lf 104464342564912) (lf 16712130791) (lf 16712130791))) (node (node (lf 117108257235077) (lf 14228414548) (lf 117108257235077) (lf 117108257235077)) (node (lf 134702322573461) (lf 9371765743541136310324) (lf 134702322573461) (lf 134702322573461)) (node (lf 14564368585) (lf 5239505895649074839560) (lf 14564368585) (lf 14564368585)) (node (lf 3457297) (lf 1062947375842476080) (lf 3457297) (lf 3457297))) (node (node (lf 8191210140077751713934) (lf 139647641436176) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1548349) (lf 139654620758136) (lf 1548349) (lf 1548349)) (node (lf 942183) (lf 8707529812508821061644) (lf 942183) (lf 942183)) (lf 3350935)))) (node (node (node (node (lf 1335429) (lf 3375445) (lf 1335429) (lf 1335429)) (node (lf 29140078370853) (lf 8264916047727113371672) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564859) (lf 1062965519663857672) (lf 1564859) (lf 1564859)) (node (lf 8929278100447367282850) (lf 8707601870102859120652) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 110511187435657) (lf 878301992559493136) (lf 110511187435657) (lf 110511187435657)) (node (lf 11611234443) (lf 17046683676) (lf 11611234443) (lf 11611234443)) (node (lf 5167996939) (lf 104464342736958) (lf 5167996939) (lf 5167996939)) (node (lf 2089199) (lf 738671705970737172) (lf 2089199) (lf 2089199))) (node (node (lf 26939175854089) (lf 107214463926324) (lf 26939175854089) (lf 26939175854089)) (node (lf 1369121227708629008) (lf 8265069178910537269288) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 134705007206597) (lf 14966128688) (lf 134705007206597) (lf 134705007206597)) (node (lf 8523833403) (lf 9002776810074652622884) (lf 8523833403) (lf 8523833403))) (node (node (lf 12282159251) (lf 9371630615761105649680) (lf 12282159251) (lf 12282159251)) (node (lf 100617327796375) (lf 9371783759039157452854) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827019) (lf 882793497022201864) (lf 1827019) (lf 1827019)) (node (lf 3522847) (lf 9003074060844199149628) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630585349) (lf 3408225) (lf 4630585349) (lf 4630585349)) (node (lf 8412526037914533249156) (lf 1143997876692156440) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17114325151) (lf 1004406080392364044) (lf 17114325151) (lf 17114325151)) (node (lf 16443547813) (lf 846753699786522636) (lf 16443547813) (lf 16443547813))) (node (node (lf 10403029131) (lf 1008913529116033048) (lf 10403029131) (lf 10403029131)) (node (lf 33538124898317) (lf 9371756724247253647390) (lf 33538124898317) (lf 33538124898317)) (node (lf 44535523139599) (lf 1004407181514620964) (lf 44535523139599) (lf 44535523139599)) (node (lf 9224480056519836713138) (lf 8707709960891962720276) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 88520417976457) (lf 1008913531129298998) (lf 88520417976457) (lf 88520417976457)) (node (lf 8929061901273753084066) (lf 98967589650476) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 974871) (lf 950367286131720252) (lf 974871) (lf 974871)) (node (lf 1148555359906676926) (lf 765703199339659302) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1269787) (lf 7822176171160722800656) (lf 1269787) (lf 1269787)) (node (lf 8120508441) (lf 116560715481146) (lf 8120508441) (lf 8120508441)) (node (lf 6241755165) (lf 846751500763267080) (lf 6241755165) (lf 6241755165)) (lf 3260715))) (node (node (node (lf 13221798021) (lf 3195245) (lf 13221798021) (lf 13221798021)) (node (lf 8486322021408760414342) (lf 10603446300) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 97926681115941660810297348) (lf 950363984509779982) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13282196222757233557544) (lf 9002857861673805905932) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 81000834017446539126980612) (lf 123158389325852) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915460059277) (lf 139648580960286) (lf 103915460059277) (lf 103915460059277)) (node (lf 53331750412365) (lf 950363986120392742) (lf 53331750412365) (lf 53331750412365)) (node (lf 1117027414004498644) (lf 846768000148668454) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 15944596496389) (lf 1008916280780783688) (lf 15944596496389) (lf 15944596496389)) (node (lf 7852236853) (lf 7822347323339725979692) (lf 7852236853) (lf 7852236853)) (node (lf 9076798002143725928598) (lf 1098994320709419076) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3350935) (lf 6936777505910978658346) (lf 3350935) (lf 3350935))) (node (node (lf 85837127663780156267462668) (lf 102264245534736) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 103916399648923) (lf 17046683724) (lf 103916399648923) (lf 103916399648923)) (node (lf 123709622460577) (lf 720654015100207116) (lf 123709622460577) (lf 123709622460577)) (lf 3277113))) (node (node (node (lf 40133852274697) (lf 3449251) (lf 40133852274697) (lf 40133852274697)) (node (lf 7046832169) (lf 1008906378532012060) (lf 7046832169) (lf 7046832169)) (node (lf 44535120453701) (lf 950373880517230612) (lf 44535120453701) (lf 44535120453701)) (node (lf 1639370194860933164) (lf 6936741461720796839950) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 43432789794823) (lf 13087522846) (lf 43432789794823) (lf 43432789794823)) (node (lf 16040583339) (lf 9371765736944066543656) (lf 16040583339) (lf 16040583339)) (node (lf 123709085524113) (lf 950373881993625642) (lf 123709085524113) (lf 123709085524113)) (node (lf 17114783975) (lf 129753110380592) (lf 17114783975) (lf 17114783975))) (node (node (lf 954846693886673028) (lf 15033172003) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 134702322458773) (lf 109963242962996) (lf 134702322458773) (lf 134702322458773)) (node (lf 16711950553) (lf 6272523563778688778248) (lf 16711950553) (lf 16711950553)) (node (lf 3227925) (lf 103361072824368) (lf 3227925) (lf 3227925))) (node (node (lf 123705863954577) (lf 83567984214040) (lf 123705863954577) (lf 123705863954577)) (node (lf 33538661785629) (lf 950349690455752712) (lf 33538661785629) (lf 33538661785629)) (node (lf 106994141370981130044981282) (lf 765699906978791436) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3227973)))) (node (node (node (node (lf 1335431) (lf 3539285) (lf 1335431) (lf 1335431)) (node (lf 88255274414891845003001860) (lf 7600869289869380583448) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819292319) (lf 1004384090159480844) (lf 12819292319) (lf 12819292319)) (node (lf 7047258181) (lf 747674507178983436) (lf 7047258181) (lf 7047258181))) (node (node (lf 7379382255801213173892) (lf 1008913528579162128) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12550758539) (lf 756691603917439006) (lf 12550758539) (lf 12550758539)) (node (lf 13893197963) (lf 129757338665068) (lf 13893197963) (lf 13893197963)) (node (lf 17114718415) (lf 9002749779680795328532) (lf 17114718415) (lf 17114718415))) (node (node (lf 44531361882121) (lf 1008913530995081268) (lf 44531361882121) (lf 44531361882121)) (node (lf 32439284424723) (lf 9150539916047970631720) (lf 32439284424723) (lf 32439284424723)) (node (lf 8117540287063797563540) (lf 950362887414054962) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16846315707) (lf 90166933192740) (lf 16846315707) (lf 16846315707))) (node (node (lf 6715326495144419672198) (lf 9663905808) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1107986125593821334) (lf 1144014369366573110) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2056403) (lf 6936714436824497684488) (lf 2056403) (lf 2056403)) (lf 3260709))) (node (node (node (lf 2483200005) (lf 3539297) (lf 2483200005) (lf 2483200005)) (node (lf 10847144912192706764834) (lf 9150539907251877609496) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 12752224416) (lf 1004417075508805644) (lf 12752224416) (lf 12752224416)) (node (lf 7047274535) (lf 76972793659404) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476787339) (lf 13087473688) (lf 11476787339) (lf 11476787339)) (node (lf 26941055082509) (lf 7822257243650597011486) (lf 26941055082509) (lf 26941055082509)) (node (lf 100948774286038799349235726) (lf 116009483436068) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 66528305913909) (lf 9002893894868871446548) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 720655664502898824) (lf 13087719478) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1482805) (lf 100067101294636) (lf 1482805) (lf 1482805)) (node (lf 1777863) (lf 1062965523153518652) (lf 1777863) (lf 1777863)) (node (lf 25770836088) (lf 7231970444888118886438) (lf 25770836088) (lf 25770836088))) (node (node (lf 3959644179) (lf 9371702673355143708688) (lf 3959644179) (lf 3959644179)) (node (lf 1531963) (lf 139650460008506) (lf 1531963) (lf 1531963)) (node (lf 794719) (lf 8707664918298619166728) (lf 794719) (lf 794719)) (lf 3211569))) (node (node (node (lf 2617319431) (lf 3162479) (lf 2617319431) (lf 2617319431)) (node (lf 3288670247) (lf 11274616860) (lf 3288670247) (lf 3288670247)) (node (lf 954873085387358340) (lf 1062965520066510862) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7449960491) (lf 9002866868873060663308) (lf 7449960491) (lf 7449960491))) (node (node (lf 95117487743109) (lf 139651063988252) (lf 95117487743109) (lf 95117487743109)) (node (lf 130304812884133) (lf 94569274638376) (lf 130304812884133) (lf 130304812884133)) (node (lf 53331750412305) (lf 1062965521677123622) (lf 53331750412305) (lf 53331750412305)) (node (lf 1103514964915290292) (lf 882798996190953514) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 46731190509573) (lf 1144024269602144328) (lf 46731190509573) (lf 46731190509573)) (node (lf 33538661720085) (lf 116559775957036) (lf 33538661720085) (lf 33538661720085)) (node (lf 5973385241) (lf 129757338239080) (lf 5973385241) (lf 5973385241)) (node (lf 3326217) (lf 7674692304856976687146) (lf 3326217) (lf 3326217))) (node (node (lf 10551960982613777399830) (lf 1116971880478769168) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 102816351084699) (lf 139651802185806) (lf 102816351084699) (lf 102816351084699)) (node (lf 1013431976714698912) (lf 720657313635139596) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3440955))) (node (node (node (lf 79791760605864921497911300) (lf 3359103) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 92919873962120) (lf 1116994970222805020) (lf 92919873962120) (lf 92919873962120)) (node (lf 57729259970569) (lf 1071972719723921428) (lf 57729259970569) (lf 57729259970569)) (node (lf 130307833233580) (lf 7674692289463813898254) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 9731956871) (lf 900827139132686376) (lf 9731956871) (lf 9731956871)) (node (lf 16040386703) (lf 102265856147496) (lf 16040386703) (lf 16040386703)) (node (lf 696403) (lf 1062965521945559082) (lf 696403) (lf 696403)) (node (lf 8121147497) (lf 103364831281212) (lf 8121147497) (lf 8121147497))) (node (node (lf 954862087250813060) (lf 1144037463741677664) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1098977826827436180) (lf 12080218164) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16711884953) (lf 7010393326728413020168) (lf 16711884953) (lf 16711884953)) (node (lf 3424537) (lf 1062953972912341040) (lf 3424537) (lf 3424537))) (node (node (lf 15100813465) (lf 6641539518842936737816) (lf 15100813465) (lf 15100813465)) (node (lf 12685107381) (lf 1004396184519131144) (lf 12685107381) (lf 12685107381)) (node (lf 1876163) (lf 882793497290637324) (lf 1876163) (lf 1876163)) (lf 3375433))))) (node (node (node (node (node (lf 155655) (lf 3391821) (lf 155655) (lf 155655)) (node (lf 352291) (lf 6641584554839210524696) (lf 352291) (lf 352291)) (node (lf 1564735) (lf 950363984107126792) (lf 1564735) (lf 1564735)) (node (lf 1892515) (lf 1098966279404814348) (lf 1892515) (lf 1892515))) (node (node (lf 92918464454791) (lf 3178881) (lf 92918464454791) (lf 92918464454791)) (node (lf 1400875) (lf 136347495530524) (lf 1400875) (lf 1400875)) (node (lf 114912455598217) (lf 116009886548010) (lf 114912455598217) (lf 114912455598217)) (node (lf 17114718443) (lf 765699907515662356) (lf 17114718443) (lf 17114718443))) (node (node (lf 10671480967) (lf 1008913530458210348) (lf 10671480967) (lf 10671480967)) (node (lf 130854635782286) (lf 8265042157312772997160) (lf 130854635782286) (lf 130854635782286)) (node (lf 1728659) (lf 122607492284464) (lf 1728659) (lf 1728659)) (node (lf 136905708437720) (lf 6936723459416915230756) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 2080563207) (lf 17046986878) (lf 2080563207) (lf 2080563207)) (node (lf 4228309031) (lf 9150593965840568942644) (lf 4228309031) (lf 4228309031)) (node (lf 679963) (lf 7674485120582419595272) (lf 679963) (lf 679963)) (node (lf 3490077) (lf 1062947375842918450) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335443) (lf 3359067) (lf 1335443) (lf 1335443)) (node (lf 99517145063557) (lf 100065759117336) (lf 99517145063557) (lf 99517145063557)) (node (lf 12819325111) (lf 950352989259120652) (lf 12819325111) (lf 12819325111)) (node (lf 7852564549) (lf 7010528436916257636364) (lf 7852564549) (lf 7852564549))) (node (node (lf 1138699) (lf 878288798956634136) (lf 1138699) (lf 1138699)) (node (lf 26941055131685) (lf 6715389548831227346974) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928820162573) (lf 1004396186398179364) (lf 59928820162573) (lf 59928820162573)) (node (lf 15973843152) (lf 801722100888240148) (lf 15973843152) (lf 15973843152))) (node (node (lf 10035389090457605734408) (lf 13087703092) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 102816619602099) (lf 136350717116456) (lf 102816619602099) (lf 102816619602099)) (node (lf 729159) (lf 116010422960178) (lf 729159) (lf 729159)) (node (lf 8523800639) (lf 846766896878944292) (lf 8523800639) (lf 8523800639))) (node (node (lf 88520954912905) (lf 7379409277394614468624) (lf 88520954912905) (lf 88520954912905)) (node (lf 8120623157) (lf 9371954895824997842998) (lf 8120623157) (lf 8120623157)) (node (lf 9224371956932425629850) (lf 7674593206973476683784) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3227943))) (node (node (node (lf 11074084997) (lf 3178857) (lf 11074084997) (lf 11074084997)) (node (lf 11342766215) (lf 136349643374616) (lf 11342766215) (lf 11342766215)) (node (lf 1614019) (lf 1004392886386851854) (lf 1614019) (lf 1614019)) (node (lf 15503777959) (lf 8707664920497642422284) (lf 15503777959) (lf 15503777959))) (node (node (lf 1155085) (lf 100066497314844) (lf 1155085) (lf 1155085)) (node (lf 33538124849165) (lf 9371846796239801221150) (lf 33538124849165) (lf 33538124849165)) (node (lf 8781650092566125297862) (lf 1071979317867429924) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 136905641320661) (lf 801730904363253796) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 3422724115) (lf 1008913531397734458) (lf 3422724115) (lf 3422724115)) (node (lf 33538661834789) (lf 102266124582956) (lf 33538661834789) (lf 33538661834789)) (node (lf 1728663) (lf 122608298033214) (lf 1728663) (lf 1728663)) (node (lf 3219847) (lf 801734195516145706) (lf 3219847) (lf 3219847))) (node (node (lf 12550627467) (lf 94567664025616) (lf 12550627467) (lf 12550627467)) (node (lf 32439015923739) (lf 123158724870216) (lf 32439015923739) (lf 32439015923739)) (node (lf 1827023) (lf 7231979435594699227144) (lf 1827023) (lf 1827023)) (lf 3162419))) (node (node (node (lf 10134560903) (lf 3178869) (lf 10134560903) (lf 10134560903)) (node (lf 57727112241161) (lf 927836086473162780) (lf 57727112241161) (lf 57727112241161)) (node (lf 5302198343) (lf 950352989795991572) (lf 5302198343) (lf 5302198343)) (node (lf 15906726059) (lf 8707529813608332689422) (lf 15906726059) (lf 15906726059))) (node (node (lf 94567463469188) (lf 878301993499017246) (lf 94567463469188) (lf 94567463469188)) (node (lf 1062944631225090188) (lf 98967321215016) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 123709085573321) (lf 122606955397162) (lf 123709085573321) (lf 123709085573321)) (node (lf 8523800631) (lf 1098971778305130538) (lf 8523800631) (lf 8523800631))) (node (node (lf 117108257235091) (lf 139651063988300) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702859460787) (lf 7600878312461798129716) (lf 134702859460787) (lf 134702859460787)) (node (lf 5973286937) (lf 1071986468652433516) (lf 5973286937) (lf 5973286937)) (node (lf 3293455) (lf 1062942977796407338) (lf 3293455) (lf 3293455))) (node (node (lf 8191210140627843104918) (lf 123154966773776) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9224227824150619963546) (lf 136354475212896) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 827459) (lf 6936642381429482881036) (lf 827459) (lf 827459)) (lf 3277117)))) (node (node (node (node (lf 1106053) (lf 3440975) (lf 1106053) (lf 1106053)) (node (lf 1400995) (lf 6715389545532692463640) (lf 1400995) (lf 1400995)) (node (lf 69823216672799) (lf 1004417075240370184) (lf 69823216672799) (lf 69823216672799)) (node (lf 1990851) (lf 6936714439023520940044) (lf 1990851) (lf 1990851))) (node (node (lf 110510650499205) (lf 107212047613968) (lf 110510650499205) (lf 110510650499205)) (node (lf 90068884532266470469812234) (lf 14227767324) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 972891882211819656) (lf 116010423418930) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16040911055) (lf 882793497827508244) (lf 16040911055) (lf 16040911055))) (node (node (lf 9346855575561) (lf 878301994975412276) (lf 9346855575561) (lf 9346855575561)) (node (lf 167129056116776) (lf 1116985074618302504) (lf 167129056116776) (lf 167129056116776)) (node (lf 102762089264516544363790356) (lf 116011630624816) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16712122584) (lf 6936741473815424745508) (lf 16712122584) (lf 16712122584))) (node (node (lf 10268893319) (lf 6862873421732043227152) (lf 10268893319) (lf 10268893319)) (node (lf 105015642841255) (lf 8264979114614571089974) (lf 105015642841255) (lf 105015642841255)) (node (lf 1810635) (lf 765699906710355976) (lf 1810635) (lf 1810635)) (node (lf 3440927) (lf 8781532987974186729532) (lf 3440927) (lf 3440927)))) (node (node (node (lf 872488965) (lf 3539291) (lf 872488965) (lf 872488965)) (node (lf 6641602578041397330052) (lf 7822320290746845429784) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 140200551866527) (lf 846753701330124812) (lf 140200551866527) (lf 140200551866527)) (node (lf 15906676933) (lf 8781415867995595816972) (lf 15906676933) (lf 15906676933))) (node (node (lf 2885804043) (lf 900827138058944536) (lf 2885804043) (lf 2885804043)) (node (lf 33538124898341) (lf 94568603549726) (lf 33538124898341) (lf 33538124898341)) (node (lf 100344827939109294114947084) (lf 950362886474530852) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7852679219) (lf 1098959680723877908) (lf 7852679219) (lf 7852679219))) (node (node (lf 88520417992841) (lf 107214598144054) (lf 88520417992841) (lf 88520417992841)) (node (lf 102816619585683) (lf 810742496027377708) (lf 102816619585683) (lf 102816619585683)) (node (lf 679959) (lf 1071972721737187378) (lf 679959) (lf 679959)) (node (lf 140204578889919) (lf 8707718976887310499876) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 972861642219094152) (lf 6862945479326081286160) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 3557105689) (lf 12482871354) (lf 3557105689) (lf 3557105689)) (node (lf 6510321693) (lf 6936741458422261956616) (lf 6510321693) (lf 6510321693)) (lf 3162411))) (node (node (node (lf 13221601413) (lf 3309929) (lf 13221601413) (lf 13221601413)) (node (lf 12282290311) (lf 774706000279355420) (lf 12282290311) (lf 12282290311)) (node (lf 46734412161093) (lf 122605076348942) (lf 46734412161093) (lf 46734412161093)) (node (lf 13282128667113555558440) (lf 846753702739410956) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 42334217707533) (lf 13086851100) (lf 42334217707533) (lf 42334217707533)) (node (lf 103915460059301) (lf 116558836432926) (lf 103915460059301) (lf 103915460059301)) (node (lf 8781650092016033906830) (lf 122606686961702) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 136905641205941) (lf 1062939682751217700) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1220629) (lf 927851487487967304) (lf 1220629) (lf 1220629)) (node (lf 64324987412501) (lf 1116987273641558060) (lf 64324987412501) (lf 64324987412501)) (node (lf 2023623) (lf 950373883738456132) (lf 2023623) (lf 2023623)) (node (lf 3293443) (lf 93465468076074) (lf 3293443) (lf 3293443))) (node (node (lf 10478164980977407000588) (lf 7379517363785671557136) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 105016045559987) (lf 14227767372) (lf 105016045559987) (lf 105016045559987)) (node (lf 12986944728738600517712) (lf 8707800026287440527368) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3359031))) (node (node (node (lf 7305658333200028598407) (lf 3309941) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7046766629) (lf 819754091852234780) (lf 7046766629) (lf 7046766629)) (node (lf 15503794375) (lf 950362885400789012) (lf 15503794375) (lf 15503794375)) (node (lf 15772246187) (lf 6936714440123032567822) (lf 15772246187) (lf 15772246187))) (node (node (lf 17043571204103) (lf 1008913529518686238) (lf 17043571204103) (lf 17043571204103)) (node (lf 11476983951) (lf 7822239234749645635624) (lf 11476983951) (lf 11476983951)) (node (lf 123709085573265) (lf 950363986388828202) (lf 123709085573265) (lf 123709085573265)) (node (lf 16712130743) (lf 107762877497392) (lf 16712130743) (lf 16712130743))) (node (node (lf 117110136316053) (lf 14227767363) (lf 117110136316053) (lf 117110136316053)) (node (lf 103915996881045) (lf 837768491838160948) (lf 103915996881045) (lf 103915996881045)) (node (lf 16711885013) (lf 5460866824533992112136) (lf 16711885013) (lf 16711885013)) (node (lf 3522833) (lf 1098976173398310960) (lf 3522833) (lf 3522833))) (node (node (lf 10805829785) (lf 756688302966538264) (lf 10805829785) (lf 10805829785)) (node (lf 33539064504365) (lf 1004379691844468744) (lf 33539064504365) (lf 33539064504365)) (node (lf 942187) (lf 8781316788803793485836) (lf 942187) (lf 942187)) (lf 3547567)))) (node (node (node (node (lf 1597573) (lf 3391829) (lf 1597573) (lf 1597573)) (node (lf 88253503491431971867082756) (lf 94568200896536) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819325087) (lf 1062972116733624328) (lf 12819325087) (lf 12819325087)) (node (lf 1876069) (lf 8781388846397831544844) (lf 1876069) (lf 1876069))) (node (node (lf 110512261177481) (lf 878304191582781456) (lf 110512261177481) (lf 110512261177481)) (node (lf 15772000427) (lf 6641584558137745408030) (lf 15772000427) (lf 15772000427)) (node (lf 7181295691) (lf 114359947386960) (lf 7181295691) (lf 7181295691)) (node (lf 1958095) (lf 6567779561946705330196) (lf 1958095) (lf 1958095))) (node (node (lf 44531361898505) (lf 927840490224205876) (lf 44531361898505) (lf 44531361898505)) (node (lf 1466419) (lf 9150512894450206359592) (lf 1466419) (lf 1466419)) (node (lf 134705007206549) (lf 129757338239024) (lf 134705007206549) (lf 134705007206549)) (node (lf 17114816755) (lf 801730896981262372) (lf 17114816755) (lf 17114816755))) (node (node (lf 10671546503) (lf 756683904920027152) (lf 10671546503) (lf 10671546503)) (node (lf 855784546461073558) (lf 7600959378354602573878) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 2056415) (lf 936836692550746120) (lf 2056415) (lf 2056415)) (lf 3178789))) (node (node (node (lf 1409392645) (lf 3440993) (lf 1409392645) (lf 1409392645)) (node (lf 8412526040113556504708) (lf 113259898847256) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819341473) (lf 855760900584882188) (lf 12819341473) (lf 12819341473)) (node (lf 15369543845) (lf 855760899175481356) (lf 15369543845) (lf 15369543845))) (node (node (lf 11476770955) (lf 10200834072) (lf 11476770955) (lf 11476770955)) (node (lf 59927477723179) (lf 7600878300367170224158) (lf 59927477723179) (lf 59927477723179)) (node (lf 61028331806791) (lf 950367284521107492) (lf 61028331806791) (lf 61028331806791)) (node (lf 2007157) (lf 9002857866071852417044) (lf 2007157) (lf 2007157))) (node (node (lf 114908697043081) (lf 1116992774085738550) (lf 114908697043081) (lf 114908697043081)) (node (lf 8929043885775664726162) (lf 6863008545114027376684) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 103367511432038938879508502) (lf 950373883201585212) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1148553160883421374) (lf 6936741474914936373286) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 2080612379) (lf 8264898028930557345808) (lf 2080612379) (lf 2080612379)) (node (lf 1405152774043533336) (lf 9150593969139103825978) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 15101305045) (lf 936823494652854280) (lf 15101305045) (lf 15101305045)) (lf 3309867))) (node (node (node (lf 7231862348606289805445) (lf 3244397) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1384489) (lf 810740295393411100) (lf 1384489) (lf 1384489)) (node (lf 97926681115943859833552900) (lf 1004407180038225934) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925227) (lf 7231979437793722482700) (lf 1925227) (lf 1925227))) (node (node (lf 81000834017453136196747268) (lf 136350381572124) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 130304812884139) (lf 6862963506918730334248) (lf 130304812884139) (lf 130304812884139)) (node (lf 44535523155985) (lf 950367284655325222) (lf 44535523155985) (lf 44535523155985)) (node (lf 1117027414004498612) (lf 93469226172458) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 29139004497941) (lf 13423108168) (lf 29139004497941) (lf 29139004497941)) (node (lf 3557072917) (lf 113261241024556) (lf 3557072917) (lf 3557072917)) (node (lf 6510288981) (lf 116012436226128) (lf 6510288981) (lf 6510288981)) (node (lf 3178761) (lf 8707664936990316838954) (lf 3178761) (lf 3178761))) (node (node (lf 10478164998020038557708) (lf 9371783738148436525072) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 103916399583387) (lf 116562057658446) (lf 103916399583387) (lf 103916399583387)) (node (lf 1013431976714764496) (lf 639588116121894924) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3326265))) (node (node (node (lf 40134926016521) (lf 3187075) (lf 40134926016521) (lf 40134926016521)) (node (lf 57727649128457) (lf 1116992771199516700) (lf 57727649128457) (lf 57727649128457)) (node (lf 40136939708425) (lf 116008409694228) (lf 40136939708425) (lf 40136939708425)) (node (lf 13429720636300764741676) (lf 846754799298150414) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 9961593089371192508422) (lf 1144021518340046878) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16040419471) (lf 837761894768394280) (lf 16040419471) (lf 16040419471)) (node (lf 14027399313) (lf 1004417077522071594) (lf 14027399313) (lf 14027399313)) (node (lf 17114783927) (lf 130852622024752) (lf 17114783927) (lf 17114783927))) (node (node (lf 954862087250813074) (lf 15033720928) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 846776247694688404) (lf 9371846808334429126708) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 15101272217) (lf 630578717843881992) (lf 15101272217) (lf 15101272217)) (node (lf 3277077) (lf 1062952873400696880) (lf 3277077) (lf 3277077))) (node (node (lf 15100813471) (lf 10200776728) (lf 15100813471) (lf 15100813471)) (node (lf 11658617006051033448476) (lf 1004392885984198664) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 1892581) (lf 87970325856268) (lf 1892581) (lf 1892581)) (lf 3260741)))) (node (node (node (node (lf 1597575) (lf 3359063) (lf 1597575) (lf 1597575)) (node (lf 88255274414894044026257412) (lf 8264952076524132401176) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325175) (lf 122606285062156) (lf 17114325175) (lf 17114325175)) (node (lf 7047258149) (lf 6936723446222775697420) (lf 7047258149) (lf 7047258149))) (node (node (lf 7379454313395251101828) (lf 10939924496) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 15772115115) (lf 7600815249972386922526) (lf 15772115115) (lf 15772115115)) (node (lf 1053955576127045770) (lf 134155385176180) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040960209) (lf 765693303735009300) (lf 16040960209) (lf 16040960209))) (node (node (lf 44533509398541) (lf 1116991674574110772) (lf 44533509398541) (lf 44533509398541)) (node (lf 92484965266054652776169490) (lf 116559507521576) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 9003002018649834406036) (lf 855781791305809970) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16846250171) (lf 1062939679261065252) (lf 16846250171) (lf 16846250171))) (node (node (lf 1253401) (lf 1143993478645252112) (lf 1253401) (lf 1253401)) (node (lf 1107989974220062870) (lf 113261912113206) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1728667) (lf 7674584199774221926408) (lf 1728667) (lf 1728667)) (lf 3309861))) (node (node (node (lf 4630683653) (lf 3162467) (lf 4630683653) (lf 4630683653)) (node (lf 10847144904496058220550) (lf 116558433779736) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12752224416) (lf 122604942589964) (lf 12752224416) (lf 12752224416)) (node (lf 7449927719) (lf 1062926485121531916) (lf 7449927719) (lf 7449927719))) (node (node (lf 13624270987) (lf 1144021517937393688) (lf 13624270987) (lf 13624270987)) (node (lf 59926672416805) (lf 9150422816960100646942) (lf 59926672416805) (lf 59926672416805)) (node (lf 100949364644900102929465358) (lf 122606553202724) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13724918087124272316468) (lf 1062930883168501780) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 936828446616682632) (lf 1144021519950659638) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 4094074931) (lf 9371765739143089799212) (lf 4094074931) (lf 4094074931)) (node (lf 2023641) (lf 1062972120223285308) (lf 2023641) (lf 2023641)) (node (lf 25770786912) (lf 7674692302657953431590) (lf 25770786912) (lf 25770786912))) (node (node (lf 10671579283) (lf 6641602564839673528336) (lf 10671579283) (lf 10671579283)) (node (lf 34638710399027) (lf 13422395464) (lf 34638710399027) (lf 34638710399027)) (node (lf 778319) (lf 7674692286165279014920) (lf 778319) (lf 778319)) (lf 3244337))) (node (node (node (lf 2617368583) (lf 3260783) (lf 2617368583) (lf 2617368583)) (node (lf 26940786663433) (lf 1144006672784883740) (lf 26940786663433) (lf 26940786663433)) (node (lf 1026930679425286276) (lf 1071972719321268238) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7181262891) (lf 7674728317161321299980) (lf 7181262891) (lf 7181262891))) (node (node (lf 774698310208405636) (lf 756691601501478942) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130303739076749) (lf 810740297004122152) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750395977) (lf 1062972118746890278) (lf 53331750395977) (lf 53331750395977)) (node (lf 1117027413064843444) (lf 936842191719497770) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 46732801187861) (lf 113262784528460) (lf 46732801187861) (lf 46732801187861)) (node (lf 64325524299813) (lf 123156845821996) (lf 64325524299813) (lf 64325524299813)) (node (lf 6510288969) (lf 130856044576872) (lf 6510288969) (lf 6510288969)) (node (lf 3178765) (lf 846770195413827626) (lf 3178765) (lf 3178765))) (node (node (lf 10551960982613777399822) (lf 9664299024) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 138001260109995) (lf 9150593983432754987092) (lf 138001260109995) (lf 138001260109995)) (node (lf 1013431976446263456) (lf 6051198665889813790732) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3506491))) (node (node (node (lf 79791760605869319544422404) (lf 3383707) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11342758052) (lf 12482723868) (lf 11342758052) (lf 11342758052)) (node (lf 57729796874249) (lf 1098994317488193556) (lf 57729796874249) (lf 57729796874249)) (node (lf 1957999) (lf 846754802251038734) (lf 1957999) (lf 1957999))) (node (node (lf 10671497359) (lf 1008913530189774888) (lf 10671497359) (lf 10671497359)) (node (lf 16040583311) (lf 9371783751342576058408) (lf 16040583311) (lf 16040583311)) (node (lf 679955) (lf 1062972119015325738) (lf 679955) (lf 679955)) (node (lf 8121131113) (lf 1062952876890751036) (lf 8121131113) (lf 8121131113))) (node (node (lf 1237015) (lf 16643981347) (lf 1237015) (lf 1237015)) (node (lf 1098981675319459988) (lf 113261777895476) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 761939) (lf 7674476113383164837896) (lf 761939) (lf 761939)) (node (lf 3375389) (lf 1062957271447273520) (lf 3375389) (lf 3375389))) (node (node (lf 15100813457) (lf 7379409281792660979736) (lf 15100813457) (lf 15100813457)) (node (lf 12685107373) (lf 122604673695752) (lf 12685107373) (lf 12685107373)) (node (lf 1876131) (lf 936836692819181580) (lf 1876131) (lf 1876131)) (lf 3408201))))))
set_option maxRecDepth 524288 in
private def p29794 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x188c42d429b9b6218d410583ed07860ba46dd804d06d608d2129cdb10c6a082c16e8dbf04a60ef41e18dbb06d63f7c009823484a70b7c6bf82dd1b7e36c410380d705360dd4129429b85be35fc16e8dbf1b62081c31a80d7041608d402882539fee362a06bc20b067a094c7d283bd05360f7c1528751046a004c1b08dd301ae3f7c16982dd1b7636c41e18dbe86c30cf414d820b0ea208d40288d8b009a35fc01683df054a403c6e5844504a6189c1b08dbf059e0b746d88dcf0fea02ac254828d1fd23f523a8c3df0c6a374c3a88d7f05b640623a8c3df054a0a6c31887511b62373c3fa8617067a403c6e58253138b02ac254885b8cee214c3a187af05190f7e14d833d1b6e082c118822f0c6201346e7902313890a6e1298fa5077a0cf4105829b200a36ec42d8dd306b60f7a42dc20b1fad0f7e6c58051029a08dc2fd83388667082c199429b981e36ec1298fa5077a0cf4105829b1b9e0b746df835306aa362c6e9814d1fbd0a6e1ef8db1054a303c6dd829b1b7e0b6c6bf80ab0cb6094c42d4c0f84a60a941ef8fa51b620f0c6df82db1afe02ac16e8dcf1b62196c42dd00705190f7e1678dbf053640746dd43dd8eaa216a14dc29b029a408214dc2531f4a0ef419e820b181d0a6643b87a284a70cf41058207041236c46dd90011fb208941678dbf06a60d546c58dd3029a3f7c359829905360f6c1ef83dd04a53f661048dbb040e36c419e820b1fb2362c028814d046e17ec31a83392036374a800c2071b620cf410590010ea218c41698230a00308246dd82071b62082c152900d045d1d4606b89c50ea2374a7d2c33d1b6e082c8008fa5054a08c41178631009a373c811c2c51afd3e9619e900104163e943188231046a0b740288dbf20430d4c6c54fa5a002035c6e989c50ea236c46e786211f4a214c3a187af2015403e10580550c6e08d24e2c0d71ba60cf4105822f00a20d6c6c547f581ae374c6e7833d1b6e082c32c865b1ba236c43a88fdd045e372c0268d7f05ee1d9625489c48ea30b3c80c40d79b9e0cf41058635046208d4016804d00aa01446bf8dcb1b16035c32d900e81af373c31184a9088a19dc42b88590e961d443fa876508ae057c06b80ab201f403c6d85001a00236ec19f8343068a40748028dbf1b16374c6d882a504460b6c16e900b1afe373c3d7865b0e86214c81086770c3237323d3c74b0f4d401619e820b06860d146c590051ba54086254901f8cd6372a80ec33d04160cfc1a183451b7e362c6e982cf200b014431a8236a0030cf46db820b2002362c028814d200a08dc2fd86310c6a0ce46e78dd3203a3f6e15682c31fb636c280ec257061e1eec3a187af202e36c480dc3d320330d546df50178cb60a2a808c6630cca169a802d0111b62402c3d787430f760a94802500b854a402c6db5011a002362c0a6833d04160b3c6df9011181f3f7c6075011859e36fc11283db07be0f7414c829b20221acc6075015861e404e3d188770f7540466df833d04a6303e1aa8dd284a7082c7cc814d00a2303460782530896169c28b817a84a7185401582530c2a00ac37c819b073d40068008db11fb2403e16783531b7d3f66105833d1fb140360268d7f002236dc10582c1058a36fc6e78fed87a63fb2804c20b0c6a1acc11b8013066d40068049000a017400c1458d7f0cb60b7c6e75009854a0d4c6df82db05ba35fc6e780ab0cb60a3c803c7af0e861eec802c257061e36da800c35b2002374a801c0ab05560a22800c257067a36dc1058635046e01346bf80ab05560a247ffc7af0e861eec1874ffd8f4a3fee43c87b09ff30f041e28dbb06c636fa18fc147063d1f363a687cc9fef072c05582b507ee0a247facfe90fc13fce1dc87c710ee1f4a3afcfe90ebd3f4610583631fa13fc622380550c6e117a7f7c5090a16372c230c44700aa18dc2304fed8cce0a8a7f5c56f0a413fa643b87ae8f9321e43e44fe78412001c02c832307020952120c20904ca0e141204fe59f921e8c3a188470c990906120800706453f8e41887649fc321cc3fa4fdf8d660ce27eec20b00aa18dc119466f90e61e6a061c66f01860a8a7edc3d31b7d3f661a9834306b636fc6dd8dd307a63f5e31a86b30672004c11b4fd58ebe1fc406b815f08ad210e3a588430be93f4e31886a49fa30f3c199c333066a004c2fd82369f9f0dc46e68dd30c363f3631d864c938b35fc6c3813f022227127e5c5b70ad617627e4c20700be08fa7e3c87f0f153f1629b878f10ea208a7e1c05d0c7a08fa2eac5c50baa1cc42d084c69a2317142ba85da9a1f171c7d64c399a22343c2aa471f987230ec2aa471d8e3e1c7430a4fc19f4607b47dfc1c10055090631e82408cd7111c28c863308c519a633586690b4d3ef62bd81ae9f7715ec0d84fb9906a195643d88168ca719542f086529f6f16cc28781cf1f6b206443a87829f6716bc0e785cf1f631e0443d88349f5f124c256472f8b92155439785a69f5b11b42664fab8e361cd26d1cda304ca36e27d4c78b10fe1de27d3c57d0361220e3c9883b11050f8e0dc83f1079106ce33785a6835306cc2a081a881830f5c06082a287c30f8c2d283e09f4b196c33a4fa3832606fc0f64fa18386079a7cfc54f0a7e248604c848c923f248448f86149f3b06240ee40b9816a02e42d34f9b840e0f041454f99829a0cda7cbc2030435) (q (ReplayFast.packedGroup 6 0x37241e08fff20151c466db8253001237347ec8db10fc2095c3888d7f05be373c32d86190fe11c466db82531fb236c43f0825701563ffc8008fd91b62081c3f0828d0cba0bec6e841c784a600247ec8db1040e1f8412b8db705ba0b6c6e78d7f0cb602ac0e347098eaa21c2004c0090bd6178c1298dcd0fc2095c6db8333861e1efc3a5870510961932004c25320023734004863b1ba23f646d882070fc2095c6db82fd1b0e02bc0e3cfff0519035e384853f0e2100265968dbf01ae0d8c0048dba81af094c8008db70e8637247ec8db1040e1f8412b80d7048a2cac1c18dbb06660ef40e34743a0022cb46df8fd11b76082c00482f905f626fc0268fd3046d00266e68fd91b62081c3f0836f06e2362c6e986af0c363fbc3a187af107e0a3400485f49fdf094c6e687030c36095c06b884710ce194436084731fdd3f461c78fd0965b094c6e687e104ae36dc5968ff306d6374c30d8703061e19343df900f90e6212a7f9cfd91b6236ec1e182531b6e3f646d882070fc2095c0e3cfff051507160e381c500552cb61f68fd91b621f8406b8ff31b760f0c596841507c13fce7ec8db1040e1f8406b8ff31b920f0456d828aa01b12c40855007840e0f047fb500580b200aa800c28304a53fe610387a30f5e08fc7fac00505193fce20d841506651d8643c87609fd71ecc3d38fc88e831d040064fdb82220c324dfcd7f0fc2035c6db8d87027e04444df4fd984a60a0c17886a89faf08141c2832095af3f3c02f8dc915ae08fa4e4c205047a08fc1c5805f1b920bcc6c347e19b6e1f843188dcf058636fc1568db10bf20a9410582c51afe02dc15183d11b923f6c6dd83bd0c6a374c6e6825304ae035c38189c907063fca56bc63f05ea37423f0c2a50fc236fc6db82c31b9e0aa456b4fcf840a0e1c11e823b0c7e017c6e882f71b0d272610486af13920c8256cc04d01cd27261c183851b920bb46d347e1854a36dc3f082a515b235fc5978d8b009a082c11b83711ba627241b88dd306c636ec357825304ae035c33e86611ba2373430d87030d823f3c7eac86910f221227d2d0130625115e22286270a16115a597c20b00a20dbc11b4ad9854a36dc1558ad78fea36c23f1c2a50cf9094e6db820b04a60a943f18233009a35fc15582c51b621fd46e747e384a60a946db86310fc3373c16282ad1afe36c402685e9816e039a1fdc8770f8d0a6e56c87c684a70a6c1298dd315ae35fc35587e30bc617a43138dcb1fba403c1698db101560a343d787430fc20fec6c58369165d0fee6bf8dbf01ae072c1fd47e38d5618c456b8d7f053636fc1298dd301ae082c5978fa50fc608d416983691b62362c10380ab03960fec3f087e50e861d2c3d7886b051a17bc4e486c29f4b2b5c6bf829b1b7e094c6e980d700aa01446e58d8b0396142c1fd87e50e9621ac38086c4965f1aac318829b04a6082c6dd8b2f0fc608c4028837a965f0824355829b1b7e035c1698b2f1b61303e036855496df1c0435f486d8fee21844364b2f8786402c56dcff507f12b6643b87e095af01343f182df0d552726284850b1b96271622384628fe319d4187836110a91f8e10582330c621aaa14dc2531ba636dc606829b06de362c3f182db1fba372c6e6850b04ea1c0c56c8feb15b51f8e14d83631b760dbc6c582531ba6035c6bf80370fc63f746e584450c4e142c3a684570fe212a46e7885b8c621fd6333867c8fe335fc3f18fdd1b96094c6e9862705360dbc6c58037088a142c06b83631b761d3422b81470d5e36dc6d887f10e861dcc3dd886702c6059436080cd076a0c323f8c0ab05360dbc6c583631b76051c1298dd30d5e082406b8db70f5e1f1c801828d06463fe432e83851b92374417d8da68e9b051c35782090fe21fdc3a1874d0f8e1ddc43687f506451f8e14d836f1b1600dc1b18dbb028e094c6e986af0412035c16782dd045608b46d88dcf0cb602ac310828d0f5e1ecc3a1874b0ee6214c43387cb06461f8c2548dcb088e118c28487f58d820eb40b147e38cee373a14dc2531ba6035c8078dcb0c4e0a6c3188dcf0eca35fc2548b2f059e1d1c6d847658416013416d822e8e8f196c10389c48537094c6e9900f1b96189c222820b046208d416782db05ba00b40288db11afe373c6c582070156196c254850b051a115c3d788770fe1094e105863504a60a6c6df8371059e08c214dc25305360b4c1688d7f0eca1d1c14987f48e8f035c6db837506d6362c6dd81cb006e08240a383f70fc21f8c3f287430e8e1d2c3e387bd0eea0c7c18783a902c11fd66bf8dcf01ae403c6e584a916dd1d96129829b05a235fc1698dcf0c6a035c6db820b077a1d9480782351b96004c2548fdf1b760efc6e482f31b0e04fc08889c88ecb35fc6db836b1b760efc6e482f305da361c09f8da7022209741c2841b13591d463b0836190f21ef214dc2530c6a035c1058fdd046208cc1ba836b002200b40268d8b1b7635fc0e5829b1afe372c6db820b077a0efc1518dc90cce0bcc3b28dce853708240a383f70fc21f943a1874b0f8e1dd418f816107060ea46e4841515ad094e31a80d7041636c41038253046208cc1ba836b06e201346c58dbb1b7e35fc1e18ff684a736c41038db704a60d846df829b20161ebc3a187bb07bf0c3c13a8dcc86c336c41298dcf0cb6081c1b882db201e35fc6e580ab0952) (ReplayFast.packedGroup 6 0x172c7d050358abe13942e74fa1882e3e82819c67f060d3fb62808fec8f2b1fbc3ca47d190ea1f423bec8750ef940c637686e90c2921ae439886aa05f1a4c2634fcb8b9210940f385a50e651e2e7e5878aa05b1c6438b8614a057012c0b9802101cd40a62de84df0b9d147e280851e8a37140428d502383a2407e3c0877aa03b06dc0c087a303b902962e484350d2a1cda051c0a3001e029280dc6c90d9e1852801c159137f13f44df4ff5884a10f2343c6871fdf1a3430a4fcf8afa06b27e5c87f1065374e2e5841d1ba306640f347c78afa1f1a231c5c508c5373e3778dcb8af21c3a43ec87f10f9372608781ce9b7f1bbc0cc8dbb864e0e6a6dbc353034536c614f861488c715bc2db85da885710ac2314da7819a01d46b84817902e367e43d87fe8fc315f43f0481990ea20626c5c3670735220643d88809b0f205c43d877a95af1c6c37585c908321cca4e4c81710f61e324dfc5110fcb206443a878303a11f860f7818d03591f1e0c881ac8f2720ec3c947af9f6207423c0c87b0f011e8e0e8879b8f1621fc3bf474b8b8a3f2a3a2c6eb0cd71b44323c56f0e1507060e081e68437010410d464580fa1e8c43b87568bcf191c322855488c71c6c37b8732869b186c129c6ff0c9901b6106864700d903a60748dbb0012367c1018db7069a094c15282a7057e0af46d88dcf1afe199c05b83df1b1600f41a581470e96118c10e879710ee1f1c19286af2042374a231cdb70012367c12982bf1b9e0a9c6d882a50cce185c33e43df8096039a129c2531b6e00246cf8269165a118a129c0e904a636ea1c5c0b701bd0d366db80091b3e09a46db80e91b760d346bf80091b3e0af43358db70f3637240748dbb078a36c41c582ef1b0e0d346bf81110012367c15e8870869b1e6c6e480e91b760f146d8820f077a36dc0048d9f202e373c15f834d0f3221e43de83de869b36dc0048d9f04d236dc0048d9f0f3637240748dbb078a36c410783bd06990e2e3cd8dc901d236ec1e28db1041e0ef46db80091b3e080c6d3838b04b2179c6c382f71ba218fc11e87a310ee1e5c3a28d7f069b405c6e78625057e0d323a2c0091b3e0af43d745e79b6e00246cf8da704b203a46dd879b1b920e2c1df8dbf078a36c41de820301d6017c184823b0cda1e8c3d2887710f21e5c3a287e108c60c6c3f28d7f007202a410d85e700191f9610780b705aa0a8a3f0c20f0012367c15e87e1016e35fa3d7c0e91b7600246cf834104b6118a3cdc79b0e9700243a58d9e8f3703a46dd80091b3e080c3d78da705da0bec17c8db71b6237446c382a720021ecc439879b0cd50d360748dbb0012367c231834d1ba60d2c6c58203043600b4020901e8f5f03a46dd80091b3e1f941a087af1b6200246cf84630f621e5c6c3887705fe3fbc6e847e58f5e36c40048d9f054e36da3d7c0e91b7600246cf820f05ea36dc6e8863f13921e8c43b87970f5e0af415d82bf1afe36fc6e783d1202d1ebe0748dbb0012367c335c34108c700246cf8203042e08640168041007a18a46e58d8b0cd6374a074c0091b3e080c6db826901d2406c4df84630f2e21dc3d190031b4e1ebc6e487e51b620bcc56b8d868f5f400c6d380e9203626fc231879710ee1ebc3d180091b3e36dc1348203070e3f3c11e823b1b6217ac7fa49bf9b6e00246cf82bb137e36fa801cdb701d2406c0048d9f04d2084410187e51b620bbc6c390031afe405c6e78625057e0c3c1b08218a00703a480d80091b3e36dc1349002a02f199c05b82d905451f966db80e9203600246cf8269054e1f92801c2bd0222118c438c36106191f96596846286c30d843cc40e98012367c6db83bd10e236c41e98dbf06a20aec074879b10e61f941fc48719b6e00246cf8269054e21c46df8b2d01d121c66db80091b3e0a9c1de8269040621c423187970f3221dc43c87af0f7a400c80b830d1afe373c08682e101c921c66db80091b3e0a9c1348203067a0d5c1ac8d8b1ba621c480e821b0f2e21dc3d79003202e0a2c6bf8dcf0cae0b84810c62d0cf9407600490231b3d118e0748dbf0012367c6db8269203a4082074c0091b3e36dc134835108c50396072801101d1409e0ba819f077540962be81aea04718ac0e38dcaa04300246cf82030432085c31488711ba540760048d9f04060d9c1b28dd31b1618a401e821ca03700246cf835706b2362c7fc8dd2a03312a433b4ff984223fe2805c6330dad3fbe32e8feea00319747f944638012367c10184628f63017c10187b1047e17842f582191fa63fca3d8c2030f461e9443b88790f2e1ec410c85e31fe5118e10c835f042e18946e984631b9d175629e853f0ba91f9e43087e69ff305341b68fde9fe702bc1464fef8c7e3fe27f6c5b70a3d3f662bc870c9fa73fa43cb47f990621fe27e8c2990f2d3e6e222850b08a9373632e8f9a965b1e641b0830e9657072c3f849bf842200246cf82a5057a0a9c15f8d7f1b62373c05b8fec90e300246cf802d008200f46e58d8b0a3205340bd44638c5a00246cf802d008200f46e58d8b088e1464231435f840618a41af82189097196433a47f18152044406947e18012367c15282a7054636c23aac56d0aa91d2e1348db68e87014c28c817a8e2319e430a425380120d046cf406d80da09520e3c0530cd500266db825304ae1f847ec8db1040e00240e38dbf0e22))) (q (q (ReplayFast.packedGroup 6 0x153c26750cf819a433a874c40d1001439e35b8510a1cb013c22f50e3830203cc0d1877d2181438605980e2a1bf154c0f3448588ce03cc24290c09b0f361c28844858fde121286ec5730bb5436e24187ef218142ae85587d6a1b31d3c3e1487b830203cc43d50d5885e435286bc09d003605ca86ac71b0e65434e4088790a0d31adc83450d19fee1232867c5b50f02201c0e785890959433602580dea11f10c484746898c2a126e24d8689098d432e32c86190c9e19dc4108848a193070c0f650c7804205ca862c6030da9430e3b890c18f1e203c43d50bf8086038c00c809c898b19a4262849ea17b119c25e48278c9a209c42450bb8092117243fc19b10fd42e60c081b703b542de4198fc703b542d63cd81daa1670dc414250b1889e143c25590af9012206a240c5b1089e120428750ad8f4242ae417864ca15318cc22f46df8caa420428846d98dbe17ec36c50a78aea177a438c8711f2d42962c484bc902f205c24150a38a463fc41bf50a18dee1cca84fc5730bad361e6c381a2a11f09141cf503b8b6e15ac2eb50358e021442817c0550c6e08da25dc493097540762d7909aa0070c9c1cb4ff78a9e1c3a7f9c05308bd3f9e36880d68fa71d043e94fc3848a0e5a7e0c6730d453ede23684889f6716dc2ed49bf808a012428e488b80a2148243fc195005521ee2df908e90f315f483e48778b6626fa43ac5c3203921ce2d990028e9b0d143a64869841a3f9a432c2071fed218e2e58fc090c313f47db485d8b7a3eca3a3c2b90e8d2156274902e90a3171c81d48458b7a40d210dc62b043521061028ff2863f082418f483b84ce3f0a0efc5c303bd08ee102823a86470824191432184120c82192c209064908fe102823e84870814121423d840a08f2146c20705190a261038288851f081c147428b840e0a2a148c2070521114e222845288ab111422a42198406086210fc203043d12f62df84bc8a2313f4288450d89fa14320f1c5c303c5076e2e181da83c3170c0f0472b8b821caa260c5bf098112ee2df84ba897f16fc25f421d8406087210bc203042d208e41d88228f0f20ec3c3474990e61d223bac8730ee91d664398758904f21e4413483f90f221a23f9c8790fe51e6643c8798904321e442a480990ca20223b6c8650ed91dc643a8770829321d40a4480390f6200a403c87b100d1fb643f88208fb321fc3ec44998fda1262418c7ed10c520be3f688508ff71fb43fd476790621d9a3adc8310eb520b6430888a8fab21843ea477790c21dda2fac8770be91d0643b8740905721dc42e47eb90ee1faa2fac83f0be920a642285f4904f21042fa458b905e162a412c82b0b15208e416858a9043209c2c548039052162a29bc8250a6d1dc641185368ea7208429b4499900612620a4c771029100363a9800c8e931d24006509d831207762e181dca137158c2e7c5bd0b9d42660108338a12f06340f350958afa41ea440c4e9110107062e581c0a09307fc8244457807e115a800c20720013f7e1088fdea0130dac8044fab8b923eaa11bc20b046d08d6105823488b7111c22d46b58a0a1ad2060c20f018108c610582308467082c119422f841608ba12ac20d04a917762e285dc8bb717142ed45d98b8a17622ebc5c50bad148e28085228a3b140428e45218a02148224fc44b093d1176223845c88bf111c22f44c98b8e13222efc5c50bbd11c622484708547083c15144cb8b8e132a263c5c7098d13362e384cc899f171c26747398b921ce2398c5c90e611cd62e487348673084419c433b84220cea19bc211066d0cd610883349f3308447cc4fa783223e9a0f5c5cb03d507962e581e483cf172c0f341e98b9607a2399c5c90e651cde2e48736a0b310a482c5017841e405a061c20f01853e8e2e58fa28357062c0d5468d8e321a34849d01b01ad07b62e581eca123101c400508f83b6162425e4179803605e2846c0430135422e2db9040a113171c2368554a10f35ec70f82671c9d4216823878ca1071bac05250818d6e035a6cfc4671f5e120c6cf8806a0ff06440d7507d8dd61c3a240c81709013eb60f881ac9003170c0c081dc8fdf21d440047898fde1e22440c6971f591f2e43987ca8fb722043ed507b8dde1c3a83cc715081640f283bc0cd1bfd40fe2e281f5207d41d640587fc9f5b172c0848fac8a1f13f42875073819a074a755ceab1c7a072c7ba507188ce121282ac5b520a926fe0af89bea0df1bac385506d82be07423a7c00d10621d3a835c09509ee050a7cec5c3081e3e72215c5c9085541a627e814f0a21419e04a81a8a05f11b481750658af602540a281430166039c027804b091615440d5476b8f021daa3b7c7ef0edd202e43f880aa08717140f89042a0c31724830506389fa156c0af86bd0b661442830c6950e69417e302802a9b473cec13c8da2a0bb05640e8505b82e205a401550598b9606640e181eca0af06e41f8815703a1415606681cea0a71dfc0e9439982be16cc35e89be872f0e5c2a98398a0a306442b881aca09f16442c983e4a09b17148214dd18b2616346e8504b812a3eea824c5c5207d411e43d87daa08b13f4227850c8f9f21fc3e750438aee176a34dc69b0de1207e43f881f0a6d1bc637886f50c2941062e284f30ae6175a408c865102140fe27c85dca07b0c641f1503b89e2133281cc6ef0e1540de03a81a29f43) (ReplayFast.packedGroup 6 0xe628e6c2b105563c5a8e5ce231e8e0af478651c98c6208c20ebc5b501a207520e6c1cd0b06075a8e3c4bf0b0316042e746f58dea40b28e2c0b301c1470e0288522a383014402a851c8b0b1e44408878f0b8603cc23387710b0a12f2876d0ed0f1946fe3c680cd0b6a43b28dec62d0dad46ee0e182009f7f092432446f18d2a1cdc39a853f0dea164428e851f0c6640b2266c0cd09c2048a0f4c4cd099615442d181ec832f012c027851c81fb064c0f581e9032e3efa07cc6f10e6d023607c80fd0055021e04680870055461e02691868d371ccc34d87349df713a434986a886bb193c1a5c82f0f410d262a0855109190d1e1ae834706960d24764435d9d163bec1ae8ec6837f42141e44193837e064c0f351b9880e10fa89bd13708a546de27b8144a36b105c0f4485d81a221728d9c5570b5e1e347e387810caa20cc0e7850f094a173a8d8c64f00fa46be3ad884ea35b0a4c1f0511f8ae6447a8d5c5a10e6903fe07f81e8945f156c2b28a2ea353108407f81eaa34f469c2ed853f0a823f2a8d3c5930b22109486f84250e6546961f88b92a34715cc27a85de9d1b06dc40043479d1a0d1c74250e388ce438a8d0ce4305623d4a8cfc66f0ec546765de873b1771466e205840f157d46568ca919d23363d241638e20a33b0a9c15e82bb1c49466e15782b11c6946568ca8f191c160ad47855195a32a38241608f0ea3330a9c15f82bb1ec1465e15782b31eed465615582a91c1d464e15382bd1c6146467bd8e43056a3d4a0bcc00f02f1463e0288b958c6a08da51dc56114752e3e5c7873b1729463602989c4a317040c0a150e380ea438a51dc55b0ad228ea8c4d18909912f7e51e856317bd462617f84c6a30f18c416f8236a30b2fb42078ad2a307113c28751818d7a272a6c0c0f31b0145fe4f6873b13cd177627685dca2fb105414983e6a2bb1af451f50e79ff61ef26c0cdd51b02046c735447588ea2d72841cdcb01ae153c367848f22ca122223ac475142d413e20983fd064e413a4d1c78103a511d623a81f703fe268c53650238e562aae33f86a29387408c0d149a39386268c4e08aaf0aba439c0db81590b66271c5b086bd166a2aac400878d0f0245740e74aab881a45a45a349c18aea41ea4d1c5c10aba05642d984fd210615d406b86b70a2220544e08aa71346060c3738d87103e01c403a8465223e2aaa4e0c1590b66157428888151f8e372489889c0a2bb03345a849c393862d8c5acc6f7083e2aa634a873693872aa45b0857513862d8a0bec78b22a105de0be801302ed285627180cd10b91b7e7e3913088eb29b45ac8a17142a2d7c23a8b3d22ba2d7c0ac85b30dde372c5a586df138e07cc8be46df8dbe21128becaaf2102439a23acb5f0b821b9c8ae818302b216cc23a81a300e20e941d48b3515ba035c14286b706e21444873843b103a19545578789106a07cc20b85cf138e2d1c08e81b9039d11d627e87790ef61df440f8655106e119428785cf089a134423a8b4b22f715e42445179882e10ea5accb59142d1a3637587330d1a1cda5acca1514da16cc5ac8b5f16c616f437b842b083e1ccc39b8b470e261a4c0dc8b5722f2173c26a8b50a2f316cc27e88330fda124c5a84b5996b2420e5548b6096b32d7c5368a1516b208048418b62a2ef0ff421d4b59821a07cc5ac8aaf02b216cc5b18b3d15ae1bac5a390f50f1a1e3c7e386550efa20cc6e5850f0346173c23d8b4aa1cf06dc0ac85b30a2221cc40a83ed1f8e4246848843a86630cc419386dca16315d481c4dc9830206dc2ae81590b66361c2888815103a3f1c3c48dc903b52d0e2ac90b0939307744e48510938715740ac85b315ae1bac4e190e70e152aa61d68b3c938720547e389c3155e43d459e49c395522cdc4e181b70302076c0798b42a2eb02f40155173882610ea8b8c109099d45be1f6843aa2db102443a516b89da1a5c354516987fa45528b3c41b087536de0d18db706860f2236fc6df1069459602489c4a2c7112c2d3515fa2be2d7a8b0c6350da9457e5b1915d8e762d828adc4190d2a3eaa8acc4e316a1455e203843aa2ab105421d51538dd6372a8a8c5ab0b9d453e34984c6968743d45a1914d88461a7439b514b9f8e43d28a4c55303d936ee2a0853f082636ea8a3c04d046d4516122827ea28708a413f51419f8e43a289fc62d0cc2185289ec245050520a641487f908a543ce07990f3097d44ee0798122a27303cc0ed50e9837643a25acc183030227040f98aa6942b2854509856316b128562ae8557142944de3fd87a0a26b18bc22f5133889e057c43051258e621ccc33f8407224a1302898c1b71f3944be0db81dc88e311c42aa512d81e642f2895c5b11f5e42bc2865129819a113c6fe51278fda2012892c8130f2a077a891c77f1f8e202c87cd0f903b54486319845aa23f13cc247511d88da131a88dc1b703a1446624987eca22f013c22e51158aa606b2889c0f303bd444623384ba820f15f43874105820a041c015510f8f16173a886c0930351442e37587308933024c0d8400d89320032884c6371389441e04c8fbca20b138c2e751038aa606c241cc811107144060c681b0a1fb43f428850ff8a1e43f632a90fb906a173a87cc533097943de113802aa1eb10240dd909ca1e716240ed4fb38ad63eca878c06904fd43be2b984f30bbd43b63c081cea1d7)) (q (ReplayFast.packedGroup 6 0x14057823f189e0bf4667435f840615242a5854d0a76086c10b835f187200f468d81c718d51c7e80a823c8ceb18fc11f40a78cea029c38f8c228ceb029c0cf8cbf054a0cf433a8caa8e3f320c2e285cb0e3e080409a82848ceb1c1433a83ba8e3f32fc2e385490b8a172c29d8c83040204e409a8cbb091e2fdc23f8b07160613545804675861e1f543e043a18c7e017c80a823e817b0bb421d40a7844223ec1528221014e0b4464482d3188202f44da85490a96153429d840d0e3e0bcc17682f518363094621805f0c7e08fc32c87ad202620c40798680817b029c11085c5017a0a4c57d40bd814e3224168867504420a9414980bc86571cec5508b26817b237c05e832b017a2fbc1d0810d0266306c02d889305da0bd46128c430c7e404a449c5c915fe172c54d854b0a9a30ec207839b15d10e862e48aff0b962a6c2a5854d135e045460d82ef05e60e8461d840f15d102f62e385cb027626bc4498c1b017a327246fc5c715f226c461e40f1836e16bc0e740a7814e100c61a80f1185219d415285490a9617142a685cb0a76237c100810d025e30ac60d80af23f60c342f5865d0f7e1eec62187a71fd23f241448c2507820bec38f48df844219d405381f911be30f42e3854b0b8a13ec6e58c3f0e0a2c9a46fc5c71926237c26e84e31615237e2e385c5162a135c58640f18806029c61482210b32165c61a80f106d20fa461683c315f903c65f7854d0a7603c2195cbef0a9a14ec1b480f1932e3072053c675044216642cb85c505b6029c0788d0b0656237c4d683e91a0e0f0c57d48df8b96171455185c7162a04d44db80f3189e02cc64e432b81e20b6c05386750442171c2e5832b136626b409a8aa511be26ea4d9cd0b0b8e16642cb83e91a0e0f0c4498af9135e04e468989b189aa2bda4d6cbff0a9a14ec4d64997835e265a195c0f1065619d24d6c369035e31ac4cbc1a114190cae62780b3025608ac07040f590661e2a078c2db0cea088407880f50656265c8b389ac9343106c1cf4997932e26842e385490a76062420781e10f223f1c4088833136226cc5858135027204ac62c84df091e2c0a4d8c9bd1362324c2d684930b9e149c25e49bd8a9214ec09a81390256316426c84d5091e2c024cbc5c70b922c6c4de81390256265c58949a18b8e172c54f89a1027204ac4cb8a9c935b171c4d68aed027204ac575899789aa3162195c221149903d607882db05be088407a832b132e23ea550c54b0a761c3a526c5c51645265e0dd840d03be1e54442871522ce2bcc373902291f71724594478b8aae4542195c2db0442171c2cc85970b9217142c6853b06562c9458d8aff09ba0fa41f3832706d20dac2038af50a3e06243c58b20865708842e28b2305b60b7c110822d041616642cb85950a9615344cb8407081e0f9c47d8ae907360e7c19582510c2a19c63458670932f2bf42e385990b2e163429d83e9064e0da41b5851f16322bcc58f84dd03121e2e2ab91510f16078207ac221136903c60538675044203d409a80f1132e26d62e58aa4932f171c46fc0f31631224e2e385cb153603cc57c40f185b60b7c07840f5814e02bc16d82df054a03d408691fb061a17ac32d865d0f7e1eec69f8d670f4e3fa47e4828919be0f0417d8d4a81eb029c05782db05be088415280f1022a305c32d8fff051903c605782a50b32165c8fd830d22fa17ac32d865d0f7e26bc69f87a707823f2460f8d4a814f19d41108c8d1922029c5fe80f1189a04540fc89ba81e3171c2a5854d0b9614ec09580b3021601ac66681af06d233ac1ce838515e5029e648822104560a940d3813501c247ac00c80a7189a027c0788cf70232324a078c5cb18d2152c2c6853b23fe372c679851d19f6111401f88df01e226844cb8893062a26d407a90d891bf171c3828b1681e303cc07888df149a2a8418790d982a64362905c64f193f20bc3d64c9d80ca042a649c5c70b8a26dc4d984d51361324611085c70b8a172c100813919ee2c8c58c84d5162132366738c8985a230aa60fcd6705f6337a33ac2a5183e0b4416f82db191232746498c8d0cb60c3c3dd87bd1fd2208414583c319220dac64f86210ce9482601c8216a40f0d4c1ab8f2c9a2b481c68a826f1955481e1348275197d02862bc857d014147f605591fca40b00e47cb52039fe2117c900c049050947fe2438ff0a3fb19748fdc31121ce0a328fcc05f0c7a404e1889013047d17862f085eb0ced47de3fd875ca3eb02ac14640ff884203fa8f9c46709b212f28f8c57703fa06b207fc1f301fd47be0849058a3db1acc19b51eb808604a48e251e986ae0d0c78b51e786ae0d0c791513b8afa40e20a5c4d7227502ee0a580bb0055479629385330b9e1e2c0ee51e39c6a3c641658f769faf1abc7eb4ad985a22b628f0cf21058e390a709ce131e4e393c15e8f749c27478471e82bb1c25478616382c11e39477e1bf814d0675477637f850b1639476e008802102e94766012801701cd475e0d3809aa3ab18c411950fd8aae43f28e9c1ef03cd05f62ab817ca3a30fc443b4127819a049a118c6350461268e4d1878ca1f73ec40e94f338f0243ea792ce191e660b147904eb39d663c947b682a71e453c9615682b31e2d3c36010817a9d673d5c7a382bf1e193a5e7598f2506b63a5a759c35906ae3aca8e6d1cd1c1a0a9c71951cf8ab6) (ReplayFast.packedGroup 6 0x28ba60dc1f32351305e2ba906e90ab172442a421b8406086a609c15b0ac616ac28888151f8e2002604c5570b5643fa3aac18d0ea929d62b58a7497ff07dc8d34bfd86ea463a5fbc19123e107161938229044e07125f7c1fd1f651d560f78fa0898b14043aa40bf8b4e02fc2624b9186fe0ddc35986d4971f124c8f94b3f8a0611242be86eb0aa92cae29f839c9643249c35e8970963715ac2db851a9633100c2214b1781a2226a58ac4470c1e17f42b8851d0a3605bc36b4b138e42169a586ce9706823a72583c4f7160d0d261a48fba9617450440a49218af6111c2248920939316cc4e4495f881a444a4a7c95f09aa137c4a7495f92be13644a64b07888e112404a857b09152c0e2788aff889611248a74afb888e11248bd4af98b5643ec3c54aed837605f2575c1b910e52b6e2b7851c95b315f428184490dde06442aa4aa787e206e40e84aa1a03a3ec482b417d82fa07724e4c15f036e272254ec22105092a6e2be906e893b105421f41c5872e092c12681c50e3a0f9207dc0fb093a132253ec4e91f6d29d62db851c94a70914213839e90e715744394a498aea41f24ebcb3f13ae2a9a514c40f13af103459b404f809e274e31789c4936b1a443458614936702dc56c49af93ae10244e949ad935a2ca24cbc2fb050520ee102883a912701a404d47e9841e0a8c305802a8ebf005407346b5809a4752352c6a518520acc62046a585620b2c67f46719846329c15c8cc28b773f4c90445998d5e0c922cbc1bb1001163602382328a77129c53243f9855647f21e0c64304a9090e01b8b2a8007152c29d870f0006090c68a428ba2ce0952121c28b04860b7c169800308062bac1528275078233ec8ab8a9d187e351c63c82f905f6072c01b8c5b136a1fc43af90008783000c145827504860b4c2018aa115d60da41e083ab0b2e1664201917d0b92171467d8d2907862e3a1e0c36900060a2c13a824305a6100c5508aeb0b2e16648be83c1172233ec1e18d2887830da4001828b04e609d412182d308062bac2cb859922fa17242e583a90782101c1c1919b0872300c0d38a488783165c2cc840322fa33ec69483c300060ea4514816f0b750a2e12182df05a6000c2018aeb054a0cf46738c2b01560a2c1b488928517090c16f8c2b05a6339c001840315422bac2cb859922fa0cf4635886503960f041e18d07132e0dac68d87010b7629da121c00308062a8457585970b3245f4152833d0b921714121836b06ea0fe468b8d0718d60a2c6738c8d039616341d58a750e7629ea2c6c5cb14a629dc53e8409070a34341768cce8517196c1e18adb05150fe6121800307f2163435a86710fd2190c4d791ff0d491fa6223822d0456082c30a86cb13891ad61fc840301791636001822d1542090c1ba83f90a76163428e82570d6a01a486282548d6b26bc00143f9953a000a121c00308062a84116820b0b1a14ec4d989970a3e05bc0b4824308762a7412b82ed05d22a6c4d742438a76163428d84470a96165c35a851f0a12100c0018aeb0b3245f4152833d1a36345c68386210d5e2bb43618d0d10ce1c2414c87e907f20f0c6738297052a0bb430a905b199e18e402c8385048526ce2018aa10876101c4d980030b2e1664201917d0b752bde8ce8bba95eb1cec56945bb8b8e16ec2e485c50b960eac5dd8bed15a62f9c5ed8be321ea1c5437381bb031216ac2ab84fd0f1a1e3c401877109664792576c5c90b962bb45c98bbd081e2b02576c5c90b962bb45d5840915a92bb6206840b15712bae68582751a752a862019166953f262439d897a8ce3165c2ca8670953b097413a8cda9537010c034809b04aa036c82f47478c461d1a526c65b051926f65498a950e762a424dbd17f13d526d613a8d60936717242e289b197522e9439d8baa935f09cc13a8c12935b2c9c39d8b2291f7016c03e436182761aa203dc10f00b601ea195c8830e55000e2018003018e0d8417182210655224e68383c315b60a22314c1cb14b90d8600182a5067a0a5447d832b0442224c17982ed05ea0d846558c4f199e18a468c48939a1a171c2e58cb524121e643de8fdb061a315c086811b02160194604436185e60bb417a836111260c3c65187bf0cde48221b0ccc718c248241b08fda91270c3c3df866f0f4e48244498c46865717242e28b2306562ca24cbc58d0a760da41b5851e91f7101c46fc40308751ec608682008c5348247e8889287bb0bb4171435f80ba19d2190c3c507060c82053c3870479000e20182a5014e0d7c1ee833d00060c3a30bc65d05190d7630f863b06ba086228cc63b0c9d000e10182a50f7e1eec3378fe90436085c10c8003007a185c2f1861f0c5218946ae82d9051a33cc6348d050a3246321eec35f014e0a941ee861f187d0f7619e8b2d04310d7e1ee80a7054a0cf46858d0d11be339c1af879705323fa447d8d1905f60bfc66787b1189d23ee32e9001051a313c00282f90cea333a46fc3dd1a1a30ac05382a5067a0b6468b862504321e5c14c82f305da0bd46278ccf1a32224e02f8674909701a4015454980be08ea1eec549014e0a9419e8c2b05b2345c31282190f2e0a641ee8ccf070e08f411d863f00be346417b8c4e87bb0a9419e82d91a2e189410c87a107ba0bc468c82a51095152605382a5067a342c67383c106be1e5c14c8fe91b9a346414582890bd6)))) (q (q (q (ReplayFast.packedGroup 6 0x493636e8adb0dad31a61b182cf07a648ec19c802118d1492e01b81cb01a5492605480d4a48f017c11f4ecd9d8a09d476651e3a48e478c15d82bd1ca1478e9238e3f058e478a923c2c905960afc71a4e0fa48e383c70582cd23c5383e1618e0ea48f3c7c70a82c11e51179e134826f1de511c62f38470a48b26d4351524382ae21d2920c18d03de3eea91fc5bf0b5a44622d1c5010a0a1b7225cc52d0972200a080c1010b4607d42c78593099215440f2523d8b0e078a0f0c83303c148ee009801107a60b3c1518609067148e60af83f51bcd47460dc91d0a43b13e48534c4183f231028b0d16106f5160e0ac887483c307840ef852b0b05471e4058fc72439149e3c891c71022149c26050f381e63f1c4058533080e1cdc33f90f28b4707d42d150618846418261ec5591879071610581c4a10715e4841458589b61612899c5592265361e2ae8d869b3f134c6cf50eb8dd6400a4afd0eb0e6d065612281948b0310340dd80f309ba257c8f28580a463157c27280f3246148de345901aa46b0dac919c6b30db93fde29e8ff681eb137491780f4a36f03cc8db84bea463119c2c0522f89ba14ca0adc15b185148b634a910aa45718d436e4e0f858a383a914c6ed0e1d489e0288236a44b0f3c1cf4e798c5a1b726edcddb023639e2852c5070a0a0cda646c6ef191a1c32299c80b1f8e03cc275c1e103be14cc85240fb89d603ea168c04d05a11f163e28310a2c7140c8b15223834e0a0a8b0d16106ed32461088c9080df091c03752218e76292a184c24904fd09461288308a43f1fcc424521d81e643ce8798533098116063c88fc7102220cc2c084bca43713742d685cf10663f1c40590f8a20b16b488245838b06173a90ccb93242f1bdc20f8736a1f3124c07990f8a42b01d409151c78f223f1c4088833238d484e2598802a29f13c48a7521182721aaa907c46d10a148361fa81d6a40f06dc84e48839106078a900c3ed09fd47f618b838ca20714fc881451182b2144209ec0c7027947e61f9918c8a47147c291856d1fe147d62fd8338a3e701440bd51f185963bd2418c8310f59477e028822e827b04f40a280eb09a212f2200c3270801097e12f835e90a3040c34b8850a3af119c2698482a3ab0c0c183806b80d609528e9c62f0c5a146a8dbc8130f2a076a8d6c41f08811436250850c8183199c0605085a10a0f2a8d4c0650055122e27b848aa34f06040c48a26a3372a3c541844f1511428e5d690a3175d465e4f289d9089e277a8c7c5f510cd46362da80d103a5462e04280db0281460e30f821ea2ff06ec4af49ef93e208844f7517d8f0245ee06581d28803109c20091aca0e7113c8399110a2a3065c07045d58baa1a4c276858f0b22131c2a78730a223134c888474b89ea1d2a805c51d2016147a86cc44d21b1450627b86aaa24703cc249912303a541ce839850ca25b113c286c55b0b62143288ac0f309264452168c2d10715116e317845a89971a5c27684caa23713b481d511583c2434c87f511389ae3eba878c07121e143fe26b84bca1fb1384249912c9fdb15ac7f650f18ae611b4273848a824b1da40924c83848a320a86cc14f14e943162b581971a7d42a63178488a147113c5da45dd848a09f22eac69309da17742ea85d68867091421950a18b86124c07984d71912076c29688030f19191641d805d0c891eae3a787aaa0e7204440d44bb8926202c3f6852d097541be0268cf6a0bf179c12a4b138c1e182c2258b1296d30eac5b4501385da09fa801c42315513f5e04a91b69fa3121c1428fb780aa44227d0c45d1fe248026e6c7711049359e02882349ac3025c1414d5d80a233ea6a5d1df06f1351e0a683389a7f15ac7f690a914e9117e24389bf08bd34a633382a29a37082c10782e29a3308841714d178c6208d268ac53f0a820e6a689c6b10e4127362fc86090dad26be4d7840d081e2732571c0650135287e20f90a085370a6c1fb4a0b95c6287c1d88a0a832b0e5c1cf81950671343e0c091389a1b479c74d839386823ac21c8c39307221552682c2450601328e3598ca299ff18b4317852299f718c411b4cf78c6a08d2571c3b3076a2b8a679c6970206132a675c5c708da1312673c4e108ce322266fc4191f55331e663828499b7457451045d989d21762667c41f0875333654e8221198f43c404e4cbf883210f265dc41f087932d620c843a81f711b407d4ca780d2027a651c6350dad324e28f856d214532461058376991b14fc2a08a529913124c07981db21a612f2641c427200510ce34a8433061131e678f8c1f1ea131ae3818f6898d30a8c2fc823698c31124281855481b7036c06e802a835715c40b381aa98b7390c2858de298b314e42a381ac98af14fc88a406f831e01ba627c4f1231531366f68ddf057e378a623c5450a0a0ce41ce4b2b83222cac0d84c439ee23dec2858ea891a313f42d8880281072344469802a81032324463802a8003020400080829883064424c48e786fe0ddc359833a91cb2394473802a987f23cc47a802a8bb31a5c68745a389de176429e85410992168c0f24c3d8b62460a1aec26b06b930ee13091f8987316d483944818ab2120261ac2ab23e930b602291d698570d147eb4c298b5643f2612c35b240d307e153919697bf28ec5ef44ff8b5e446a0a4c4ff02912cfe2e48b3e983b06348e94a2f8ad2) (ReplayFast.packedGroup 6 0x15401692770c620a946fe8d710a82381c1b882310cfa095c30489cd0dba1bec284921f1c01150693d829112e61ddc0b280471ae201546fe82a524ee18c45978ddd0d6e142c3fb91c904ae15044f281211bfe1a7c7028e010c761bfc7d34541a3921adc3188b2f00aa004c8e185210b22164c202853f0a8219f43048b791bf2294c19b4b79862e10541f5497392e637d41538df292e70af41558ec28eef1ddc16082ab1db51dde6fd82a91be9059615292770c6208cc12b8cfb067a49ec93a836302ca381c6fc86af0fee3fc488484730a12380430d87030eee194a3fbce0706c637e435782090c620a94597867d1c0e37f43138ddd0a1611143308e050cae0cf470087010c7625ca0b2d277054a33ec3188b2f24ea08cc14882ab1dce3a1c3b986611dca0594284850b24e51dce15285f58c6219f20b2c29105560d8c76c92770c620a945978e871dce0cf40a386af041200dc31882a50cfa195c3fb8ff11dba1114313874d08ae03440b287730bea18ec77047f784ae11cc770861b0c761c0c3bb864e852349ec93b82a51dae37dc15a82b11dd63b143188b2f1d1200dc33e86611dee49fc77c82911fe23f7402a910908e6095c67d85091de60cf41b1861b0c763ba432786af0e061dde424883f0d810a4615282b51dd60ac47628631165e3a2401b867d24fe3be432b8eef0a160a444f280cb019e115c3fb877725020d6c5bc5281867a0d8c0b281471dd10a4677c8eef0c4e0ac476282b51dd60a943188b2f1d12142c01b80ab0a4215bc1488cfb06c63ba43a68457019e0344380899a8523189c3188b2f1d12142c0238d9105220d8c774874d25010a460238d910c4e18c45978e89080a0ef414887b31fc24a067cd847d1de549fe3048371046249d44e686dd04ae015402386fb0a123bbc6c88ef3243f187423e8455243e194a93ec6090cf9144e597837124ea1b749268513238149ee15280e4a4f3403c3d95277854a49c4072926ea4eb0dc45ca5273a2123b72938d271058a0ae476b52719dc60aac77a526f9bee380c1568df490c70414431526d9fba148265fc1fd197d49ae0fe844089d720343c684eaa1a315e48685265a4ca30f28e1c055238504f62338493027a3eba934c4230881078e0c486e7081e078a933c1590a1d499640a91ab901644424afc1ff1a2114462d985108ed31a748d5895e8297033423787690295498e021809d00320382930c5b302b2073a92fc57503ee177a889c5b5019a444a92dc1fb118d3c06239844f09c237fc88b8f00a24706dc06684d72245495e237877e997f0ff465f5091836e4242920c579091d1b2e31a86caa47b084410683968c0f18fc32e860690830a647f48fc90bd62102910c4df0f1510e62098438a36b043c0d1518f86823e2287cd0f91565460637281890812159407981bb03c716140f141bf863206fa590cb21130943e656986bd159d42d66fb810f1b2136fe6df8ec4a13f0ae47854dbf9dae0ac46fb466993d646044f244c3841a083c182449f8cd2130c24f4429885236fa836c6ef0cd53ca60668d9e907344442af85ad1071307e7949199183e3d22794cf191e520ab4787506b8aba06049218feb86aa27224d1d1310196268a7ebc14d1f32104c19c4fbb8b6641b27d3c0310c3611f42858455243e19423f7c1f723691bf62b284db0fde1bf48384b2b8dde0e6a4e2c7c71f4e01140bd41eb884610ea05dc42503de063460e80bb03d526fe92b81ea907320e42e74973a31e1b0249bc5c3101e204c3b88795247924ce17f86a8923f151c29c81ae923716dc4df8d3e9053111441448f1882a0a8a470cfeb1081235e375873690db189c43648c78aee177a436c50b1f3621b436241e58a163e6c43686c0816b037c05a81e4918748845234163828e058a3b3c6af064503de057900101ee1d9c3db47b980220a5411947ad84b608723a5c7ad0f72181e11f8005051915462d281ec89eb13d484f44ef8b5a138c84d448b83fa4132237c80b1f8e06dc87c410189de04020b0c14702c10d1e237848c835707e422040db835607e458383470316063c06d8fd6868f07e482541ab835607e42ff8015138a02542bd8fbb0aa2122a0d5c1f9012a06ac108820d1fae41ac06380eb0e963eec0d49241165605fc0a7816f068e181c47990b5074e231a303c8e1216a230a1a3c6110c1a082c30385ff042224dc48f88f111ae06dc0c485af03b642d43c6814f0f020d1c1f681d28e9707e404a81ab0e9625cc106821103522cac0b78933074e246a0d5cb070355232646588c9081223020d5c1f9012a06ac92d80db031e412a92ec5b517a142d60db90b501e1496e0fc8fd6a0cf0ffc2214ecd83f2419a2f3c5e71d9947de30e847d000247dc229525985123ff411e4fcb9a2e0ba411740bb9f9614fc05d52578afa02ee0d881ad00ca011405d525583de1102929c5070a0205ea928c73b1719478e3808d62a29307bc6b34e0f98ae0e6a19ac6b30669359e20e844096171a5c18346cb86ea359a1f0c05b005e043c03e42a1a0c6057c40e8789039909368f18e0e817f02fc8a4424b8aba16cc3808b0b0a21071620981c5064e0f841cb837706f20934125905b0da61b2c1508614838b104c0e240a784ba029a576c18915d9493e268817c94fb107421e449b8a7e153c37486ed169629f427480d7088e126c319890b0c29)) (q (ReplayFast.packedGroup 6 0x16b436f8fcf088611041b9841508091b7e0f7884514da2abc36f8832838f154c7cf8099038e3ef23bcc6ab227e1aa203cc58316be285c8af8dff16c62cd403c8aaf105637d203cc079167a1de4221882b9fce11d23bcc40f07da29b43288fe716b901e62b186ef1b9e19ac5a58b5d08ea16ac53e8079155e20ac3bc407980e201e456e80d72166110a53ec6ef0cd611d420e819914fa362c59947798302361c0d186b70ef240e47e38dbb21d22d1a700d01f034537fe2c18b5f22be285c2b180d70d6e29b41d28b3d0dde1c3c2b78b5d08ea47442208413168d37d6210844096671bbc20e8647166536c66d883069b23107421d4d8f83e6110264fc04521ad2dbe2069242950f07e4221458396be160c543482b82b229b22c1c5091b1e11d42c1882b155d160e2c189c716b22dbc59e45838a12363c23a8a170b56327c2218407084a0fb4557858314d9363e5ac8b3d1216243405d8aaf16de271c6b8c1f924d12dbe5b78189081206ec8ac817c993f11040d58474966711d42204a8796b22d74485890d167a2ccc55780bb193e2a1c50b4c9f966a2cf4485890d01760e9450b4b33a4d229b45af8b3d031216bc5ae890b121a2ccc64f874502de2d842b081f9138e35c44198fc7225e101c3784d71a2b2173a64fcb5d167a2ccc2b88b3520fa0e9c5b04b3396662dbe8ad8b4696672d7c50b8a6d0b5e2d7487a878d0f02415c59a8a878e8a0eb45b0449983f21262504c6d102e5281e00f8029033a31824eec56f0e1d23ee0ed88330a56173a437c1f9235911762278d9e80a7014c22e41fb83f6487241fd0ef208216dc23a482b884a418405285a521bd1fce3c990f48ebb009401481c922c51b06274911c8c6f055c31b46518b66160a325c5b5224518de0ac8b328c4313b45ab454189a21aa223fd0a90d5511562d685ce80ab016c23e807d235e194a018cc9f00620ab402a8ec485231c14329407f8c7a09947f2405580fe00c41568eef08aa00c415682a50c6e01547ee8b2f046e49d419e83631df23a2477486210d5e0a447788ef3028e1abc31082570e0611fc6c8827b1da618f41c2864d06461f24424447f8e0611fc0d08653109a1f541dd429180aa0a9431b8237067a3f7412b8ff1221247fc1488ef308e614246c8810d0e061b040d080010eb621ba1cac83f16dd01fe03f8031055a3bca1a4c82b0d0104a609b80e480ff01fc23c847d00620ae415686731bee36446b88ef080ff115401882b9055a327c152807f1d8a37dc026876524ea0cf41b78ef91d121c0c1a4407f88aa00c464f807f005a00d412b862305720ab41528ec51b2249d413d81291df23b4c381863d13ba3f2203fc45500620ae41568c9f054a15042f6863d1d8a37dc769804d04f649d46c88ef900fe0cf41ad8345228e3a2477485fb029a3e641ca817b02e615c40d8454184ae1154311803105720ab464f82a50a823b146fb8129009a364493a8ef90e063e9c3288e8910920dbc504454184ae192c0188fc90a82213c3ad825700620ab464f8ec51da60a4413d810d11f636422a0c2570a81192e311920a82530a947628df71cd6011c09445418c46193a22ac031055a0adc7754349807e188c3fd81e50ff217b4427864a80ff1c0c31182790d7e3f54329403180623b74311875d08e6327c7618673054a11542a08ee71bea01fc1178051008e3a1c6c783491dc20d6c13c81a1140d15061528a870c6a01fc119804d0a8111566fa8c9f1d8600c476e86230eba11cc03f82570ce60a94938926f009a49d47738ee10e06194c42487f30ff63a1c22a8d8f012e49da3fdc03f1f3501fe3fd836f007e3a1a018c75d08e6327c76182a50c6e01547ee823704ae0cf40188d8f04f63b8476b8ed10c3218f4161864f1db6211c93a836305320fec7738ed90d5e0902018cc9f1d86015415280311dce49d46fa4031993e3b0c02a82a50c6e3f7412b875d08e619cc9388ed71dc249bc16187031db6194c597884f1d0e1d6c01881a100fd37d676d82c31dad219e14c886694131fcc22a47fb86de0dc47438ee71f360dc4773850b06c61d3476c475d9bea363c64f8ec30ce60a949388ed724de0b0c0268edb0eba3f741178ee11dba0dbc23e82771d0e06a40d08a088ebb0a9464f8ec30ce649c4937804d1dae0b0c76d92751dce18846fa8d8f04ae1d74597836f0c6e3b8476e847d08aa1fe442787030ca5115601a847d08aa14240bd802107bd1d7664f8ec31bea363c743875d1fe23b723aec03104ae0a9464f8ec30ce649c4937804d1c021fec3ae81a11bfe01fa700c031054a327c761867324e249bc0268ed705863b6c93a8ee70c423e6c6ffc47d1dc137d664f8ec30ce60a940238ee10c3249c476b926f05863b6c93a8ee71bea095c13d8ed10c7a1c0c32688470532491c7348129825243826fac2a5008e49d4773927124de3b847ee822f1dba0cf41b1836f1db23a1c357803f0e06079423c8edf1ae304dc93b4c9f857e0acc76b4b7987020cea2ccc1470b3101fe03f800100b604348708e68950f0a9431a914724e249ba2a0c5411bf637d415b8e0294a7012489a49dd993e19423fbc9cd0cf91dde3fb80cb019e2a1a2a0c5411dc60ad477f4541859a0ae476d4165a4f60a443bb897302ca011c2a082ab1b1e046c4ce899b81a2277a3fbc9dd01a2266a2a0d27b052225cc3bb8165008e) (ReplayFast.packedGroup 6 0x13448db88a0969707fc90e4b498aea17143758a1f140d2d160c090a0968734440ff88a0966b07fc44d4b338e2a262257dc96909b2134457d8958926324c444a8753125d2cc62798afa961b259422ac4d508a92abe27b8afa897b01d425e4a09888e005c0148a7514122c6a533c6ef14cd29f62b786ef18c114863688520887307f400b802917ee10e40bd45218ae21482536ce9706862c32533c5c50aea3182531c1f31acd293e0fe844294531bbc2e5819918c1285e0db91bf225d284e50982bd05623d2a509ce37054e389a4fdc3f322f51a1620180788d071a0c2f5868493e316bc55049c781a2032c4f0498d8272039243dc70110f61c1479882bd1cc521ee3828f808e2319ec388483f8c5a18523b5c12b01c9049e3b58126902f01441b7822e8ff7186c23e87fa902718d491a481185e610ea406c65b186912f6233844f0926475c83a84bc8ea706e42b3844f019a0564430413d8b7e134c23384fd0b62113c3a9881f0a6e201c3fe8811027914860b785208fff15d4387414b89ae052a3bdc805095d10e61fe8438890313b42ef4079890201e45a5883f090b07f4877448180f21204242877b033e2d5c88d84748ef7121403c81fd142d1216536848516a201e47d98473142e1dec4068053021a03342c3c0e51bf912165a8807914da12045ab8fb309da12144e381010882110c20383ed155e19445ae4485821a03942709076890701d42b281810e0a1212240c4670b0e159440b8481131a136c03a84830ffa1ffc7e3880b100e21ec4098df5149e444c5564813902601e209ed1d700e204f24c6c48100f229b44e381ff1f662d445ae84d30b6a124c0ac9265168619fc7e044818902285c406c07903fa231c27c89c68dff13e492d448196a212040a786ff102e161c2b28079091607f42d481a914da01c479446ff821a2d440728493102e119c2c3856500f227c42da80cd2226367c4028071101643f487f8813022a42d2240c079101a12047d986ff03ee27ea37fcbef00f112065a888170b0e15942408079091616a45368b5d0a1e42bc889448189b62d4440b84670b0e159450989f10902033437f912a901b205c4c68b5121fa20344038655222630f4534498d80f216dc26d881716a243f4245880d219e27c240bc079089a1dec7d985b7207629d4268814f16a207fc2458813102e27c4599898c902f01e43bd8fb30b0e204c0ff844d14ea053c81d84d10aca438c4e3481383ee2aba3bdcb5d089e2d4231bc1590b66159431b870520e118de3ff8655206918ce2d98567102e499a310cd7f2176397a2c3c58716c201e40fa863700f2429c2688fb314222d445368b4b138e2d7431080d7019a18ca31bc0790c6e07c450b41f583ea487231bc637033e11d46fa463780f207dc7d946338d6e113c2ac912a8bb70664377908e8b0f2d84557858716a1078e07981e28b0f161c03c85db0c6618dc0fd89c68c6f11d490e898c8c67176c03c819f08ea48744e345db80f22d8c7d9458794fa170403c88130302176c31985b72076134431b80f32082298c2b38467222a322486087270b0e1dc231bc079207613b453346338bb6204c0c0819f00f211d453490a71b1615742688a6701e613cc531807508ce113c86d45db9026067c03c85db09a236ea2edca7d1026060429680cd036e2cd43c6877b21d244c40ed912f14fa101c0c0819f00f2176c0a78c0f0c6611d40bb843d07fa0dcc8588a288c6701e481d85b7208213b45a445db821a03940cf80790aea176c6ee8deb0ba611d453a8fed0c66117c6b781151bc5176e03c857502ae176c81d8fed0da213b459845db82b2067c03c84750c6e2d1459c904f0bb52cd606687811872415493083ed029e055c03c8b5d166a16dc3688c928a5b16d40db85c10926135c6449139236e14b43c687251005204e03c8a1110252cce0db925720a928462ba904109e6372c2db80d70a9e2cca409cb4b021a204c0728a6d019a2842310c0790c42429a508c079142207f45f790a700a637f4276844f16a9284603c8a1109da36ee81d8475214d362e03c8d8789da429a409d0fd10261e544068781101e03cc2338d87036e30e40ef83ed22ad361e03c8a7d0b8227c45f7909514d2298427e85591a7f1b9c0c48770981f159c81b4b6383fe271a5afc1fd24d1014e02990bb03512d1e0668dd4967b0834105827e898716cc82e401d803a008c08584c294fb29f45b14b3389124904319916494fb292403c4471981e11c24d0c1b710e51f6e014801702e634fa36fc1b709fe1e6c0ee45e79f6230e2078c1b7019a44c43c6878101e20d4c61c45838dce1c5483c87db0e5506ce0d983ea80f301e45af449b882a11020e3c41b088101e62c1807922be15f45b181c709362d2c91485e7020e42542a98b3d04aa01a40d881f914da271c2d786de8bcf2d2c53e89c70bce29b42d786df167a064437789a08bcf035c2218add1216179a0f0c0f3246248bc0f04a7d95ba07e422180d7121607e42f3490b86e208c2415c6ed0dd21de224dc90b121a160c8af8dcb0dda1ba406b87790b06457c06b80791b96154c5b18dcf167a11cc24d8b5709a213dc4e38b5110563f3c5fe81c70bce2b72415c5ad03de29b455781b70312103c8f28c88838f160c8af8079020e035c0e38b4b00f2160c8af857d020e154c24c89c701ae1bbc59e8b6316a2))) (q (q (ReplayFast.packedGroup 6 0x23945508721131223d449380790393109446f419d91b607240ce89691ae20e442d78561160e174439d88f712ba24fc87a84d9221d17460fc81c6872306740c68c1a839302044bd419d810225ec1de896911422cfc0e48391033a2d644644391839213742b085af0b9e20cc1c888f5081243cc37b893c87231cec4c441c989ba158446d85af0b9e20cc29988f4833b1cec46e4141884a3072040c017004a02040fe88c709f203844b2848b0b2607f44b48025003e2d5c0858b4711e902064b48017005202040ff91a309f23ecc0ba88bd12ca25c44ac844709a6113c75c815911b5020604089690b7e07ec0a088a5114e22c4457888d037216d45ff81f7092622fc7d98715116613f422787ae828307ec00b802501c202041de8969028207240fb88c1112223a43a9819d11d9072600b801f013a111c01480251f6605d40e488cd0106223c22780751b2907260e489e51b4e254a0e4c44702b23a3c6ee844f019a22620a0c8cf11d6253444d81f700ea136c7d9863712c102062e28125077a25a40ec814103fe07ec0ce808103921d742d488bd12ca06040dd8391118a23321c8d16f224622820e4c8bd0e2607244b281bb0b7e124c1c888d10f1a2d6444a41c9915607245a8839191a627944a9807502950726467896704962582040c437080e07fc0fd83bd03b206745178017005205d401281c90376171430785030892007c0408ccf162616a42e8839122c22c8439788010f1a1e0432a87db119a233c89680828fb7144482b89188103183c5178017005205d41de833b22c22c84040872f914a22cc8e888a88103005c0148025003e0eb4040893112590676012802903921714223844b0a06112400f856b14ea2c6c2db87db06e62c4c21d841f033a1cba462cce7111d0506462801700523ecc0ba90ef03b225a42238025003e0504085809d1b02223c446889b1132279422788ef82b23a3a0a0c8c509f205044998440918b005c0148fb302ea04941de860f0bfa476436a844307da0b6c20183390882078420388c51152194448c48ab969222c244ad0f511561c8444a47b194ea2ff458d47afa24e444a0fdc447089215cc2798488837f01d403988fc824b06fc09281fb12d21ebc5b088ef00f2100c221843b08421ec2477c4dd117a236c472c1b90b5e407406583f321f5238e45e807512b11ebe0fd897b12d207ec09281bf09ba249c45e8b5d1542236a390c1bb1a1d06fe0df90eb13110f262128d8e83c329b41a28e9683a320cc22a41bf8e420f240f081bf03f625a45ae80170052009400f87af03a2108420d88e483a3005c0148025003e363c50388c111ca1bbc6e7843b11d20fb426c901d154220d447187810cd607440ac88ec8f5f2254448888f083606646e785cb037210ec53e889907da279426c81590f5e1e2a390c1bf07920784450872106322302390c1fb12d21c542b186e708162d740c185bf03722bec84d8833106a21f439584b9103e2fdc0f9854d884232521e4c1e103f62274477831983e637d20f0c1bf03f62d748748fc7106625ec57d909a837f22f4092cb3f024a06fc0fd890512d222845ae81e117ee0624503897b09ba47946448964837f07ac87580d707da0ef450381fb16ba0494482896903c22ccc18c83c916322fdc87a81bf124d0f26307860b0e42009401481c9088e101429083731f9e15342dc91628633183c1de8b3303c20fb40148a0707020cec2df843711f2100c49383190792347c3ef88230f26124c87a88ea91f30ef400b860b004a0a8c06f927500f218165098f1b1e220aac70841e18812102c47b4125824a24140fd8969002e00a4012801f212a24d444a84dd10f2248459f893f125a239420681e0824b24142be83bd002e183c014801f125e2cfc09281910dde373c81c839b013e0ce41b681ae824b181400f88f904aa049259fc1ef1be9049644a81fb126a25a400b8029004a007c08588e5024a1034875893e824b03cc26e8e73245e098c12e8124925f24140fd8969002e00a4012801f080e106c49a889509ba24bc2a9818d1b9623940f0892c925f241420d889503f624d42038969002e00a4012801f167e24fc38a892f09d6108447244eb8b5a124c26e85bf037603cc275921b0a4a200a482c90503f2071c49e4b63a21e44ba482c1f90882111c5b18c93093224142908970920b24142118928920b108c1d189049927324c5838958992707ec5ae8b6111b625a42af84d908422fdc887913098c30dcc06b4bf7802e00a4012801f187d2d8e28481f9002e00a408380d70886315c1b9817a96c307ec4bd44998afa041c2a9849896bb25ec2d788da940f06ec0dc88c083f7259450381fb12d2281c0fe848b0b262d5c00b8029004a007c070810b187e2d1e46d88a101e62d1a5abc4211839281e5048971140e005c0148025003e30fc4b48a070aea25945ab80170052111c012801f17fe28a45ae808111ba102c0fa8b31111e0274466844f00ea10846e34b5d97fe2ccc2d884fd092616fc0dc8159104a206461e8b3112b12d5e4538b5583ee37d2503c969140e25925a8c493037616fc2d888d1168a1e3487488a29693124c0dd85bf1166223445f88d10f1a45fa503c8bd169600a401281d9077a072424981bb0b8a140c5038b33162616a45a288a0940f06040dd81d90aea17143758b49140e164490b85d70cfe) (ReplayFast.packedGroup 6 0x5d40d38c8691fb011492948f98a02115c28584a513ca04ec67a48eb8a02141c02288ea805b00b412d850111f91eb612d82390a0215142a3839f11f623e43d287990f5a23f6315862519e233f40278c2724120af467247ad91f21e943cc85450a8e08e41cf88fb005b1eb40168033007a2fec63388ed91da321a47dc33d0682429467448f999de0e1c47bc25b047a18f467c48ef8086140c28380b3235123b6280850711d7069c0ba48e998e2068460348e390621a0246ec2a91ca1235615282c3055a38945978de091a7234c46a8e21056e38d246ac2cd05723d22469ce3f1ea20ad47bb48cf919e0af416282ab1e25233e4668e15054e38b2466c2ad057e3822465c2bd058a330228dcff10d96146a464c6cd0e3923161ac918e918318b42d148bf91660f3c0f048b58ab24112459c8b3184a3a641ac8eb6916730941a883551d39160e254858291631974055835f1ffa0a32457c14d02e922b662d8e38915725cc6df486d807e21b2298c5b320d512e629884b88ebb00d48fb458380821d7203dc02f00f514762b3851c8113102c2c1406f811201ba454c55d24cd225e2b5891a8b33141c44b40af855a02ba1a7c34f0b3114462ae8510914f0d8c91d48a58b5e4972060c2d701811ad616f86b491472bfc040489d9606020225dc5bf0975226e26b8c8891333f447d048978a8e311a44ac5b7218922461b7805102e5223e3cd8c388c0717dc30186ed13ba1b72446c5af16c520e60c486de9003010c87047ef81d60a1c81947af849a0bac03c475d8c5644dc10d40af815e293236bc2bf058a37ca319c6331b4609d41398da88c67097413282631b71149e293825b04ba099478e45278a4e09a41378f3a8a4f3c1413a8f0888c7199c81044399d2a377c74d82c500f110066f883451bc907ee1f68442839f024c812415d8afa07bc88040c98b6603240ae81ce81070ff400b860f0bfa413c1938b150daa0de46418401046502060418081153e456c3ae415182a21d22040c60f0bfa020c37d80810dae45a43ae408183f6111c58d8971088e2c6c46d875d12d2020c0408463087216fc27e855b12b2119c49e86e50312207c3b888150f1e418c8988927197e2622231c95912ca111c58d8017005205d42238971089e118c45e81ff11dd147626d90e28657032c58b4081865602044bd4463917a228446d897112ca256447184d708ce113c319432b96aa23d20e8c51b06ea1472040c0811296020c39d915b1311020e0418bf706561d740e8898512d22b5c46e81b70a4e2cc44b3846312ba119c6448b4b1145149e0bf818914ce24fa195c75d0656149c0e885d322aa182c2fe83ff0cfa1aaa293c49b0eb912f60ff91a288c715d4223844909a2429c0ff848908c62cd426d894c88c7135c2698898865726140e8896912be122c504832b13ca22cc0c088d30a5a2582195c98503a215d42eb84d10916257c4b4832b114a223c2ae80f3119e2cc425e88cc865707444c28b43036e07444c2848b0aea175c268896912ca11bc066877f24c222f20fac1b703bd067620786e7065644c2041c1f5130a0674598808112d2005c0148025003e07dc92f846309a21ebc44788cb119e233404185270eaa156407584bd11491ebe0fb8463002e00940708b310102111c0df8943112e25048948944837f07dc24d419d837e02044a384170fb606fc46a8081128e105c3aa81f5113a005c012890701be032c3d790c90aa606fc44e898512d2372c4aa84db03391ebe0df81f5113a235448380cb002e009406f8081128e26143aa88b5082e00a42fe87af22ee24740b9823702ae378c6f7830b05fa09fc47f47af91aa2b5c4be88b5002e00a48bb891d02e6055c3d741f5930a07d40e8c97b037f02044a581bf0b5a07423d7c7291bd116b620b8d8e83a32fdc4b48081130a06fc557894f03a22abc3d7894d0b5a25023d7c55f0f5e250c22a8833106a3f1c4058781171e03ac40088ad1196060430580250fde44bc488840708760c1c20182a2900306ac20d84071256481c46547af8abe1ebc22a883310162e3c075860b0bfa105418382930cfa1a8a3d7c55f111916b62d6880083a32abc4a7808112d219fc0e887af11d620e447447af955e1ebc4a6855f129e22362e68415035645dc5ae88cf116224542e78833106a3f1c3c087ee8f5f2abc4a787af12d1200620a81ab22ee22bc489909b106620d47e38781119a1fbe0ab920121211ebe33f8839155e25620e8c9431282157c888880b03a106fe0408969004a007c45081bf02161fbc33f89690f5e2fda3f7c8f5129625942d68415060e45dc1498927121a236c1fa9122837f26144b2875d0eaa22f420b8969114213742d6909b1066202c0df893d22ee0e9449344298af212320dfc5cb12d2228426e85cd002e183c2fe801f145210a482c8ad90ade15e436e80eb09f6027464680e9037e22c45c788ae8fb70ffc21d47af824a236a3aec08112951cbe203912e8c6f104c220452783861fba092c5af036e13740798527238e23ea040c125010226121c8c1ff1f65067644e88b5002e007c04e84fb12aa01d46bf4081810225ec0ce896911b60e4445e8561161a16bc0dc8833106a3f1c3c090570e76249c4c4863707da100c03c918d12c918de667893d21ea23d40f98ff48723228446d819d12d21cec2d7856109ba173c4198fc7117a)) (q (ReplayFast.packedGroup 6 0xfc613803b19f218741ae829106de0d8c6338ce90a161d3447c8c8686bb00b4652821d0672340c67c870319ca09d429c85450e1a00fc613876b19e218c467e82c509522c3c1128b4e852300b4652821d00b60ce46818cf90e0614e42a2870d007e309c3b58cf1008e08dc11a82dd04f633f414884a919d20d145bd43398a0a14042a285390c6a0dc41ae41e5805a329428285010a8a14e419c81e51a0618d41aec70f0db507963b58cf100b6321c4758c670a161adc19c8cf90a02151429c870d03c90ce602d821d19ca00fc6138c8711d6319c3b58cf1007633e430e802d194a14042a2853906e20d8c681870d19d2142c13a87030e9a2c7422b8221019e2d6a01fc02d194a087416d8339007e04340724339805a329402d8047043a0b6c93a8d030ed633c467c85010a8a14e42c18c670e1a142c0f2c35b0e062e0a01fc02d194a016c023821d05b649d46818cf90ed633c430e8501067a0dbc1b18c6719d21c0c285803f0d5e27940f2813708f233d202dcbfb043a00b465285470a720ce463381af034233e41ba83e9184e013416d835d00b649d450c835b1a050fa60168ca50a023edc6728bfb02360dd467c802d194a087419c8c67034214e42a381af04e6150c678848d0eba11f42548a1919fa0d6c4608d0286eb33e45fd802d194a087419c8c67034214e42a381af0a0215141b88d030e1a1c0c51e850b1f6e33c219cc5010a0e01441b7817a8523141428385450a8e0ce49128336843b00b4652821d07d20a4411083750c4a33e21bac3e9005a3294230804d11d90a461ba802d194a0fa46768ce50d6a33f4161829086eb095c0168ca5043a11841ba8d0306d233a435783e9009a0cf4280850719f2186c38186bf0e121f5c813462597f633940168ca504ee016c1ae8b0888c3319c0168ca507d2087428085470a7218941b58d0308c21dac678850b0c4e1eb435a86c5035e28fa362c25707d2087419e802d194a082c477827b189633e466587030432219c36247ad98ce00b4652821d0c4a0dac68184610ed633c428583e919da3394105859b0a0a140c28085430a8e14e467e82c3147e01e40d78c5903de07e411688ef159e279462580f317ae26d4267476b805a329438fc5011f6d118668183e919ca00b4652820b0a02151429c81a117f6321c477813518961c7c6788461090e33e43868cf50e0604644f5471f990e0fa40d08bfb026a067c681802d194a013410e8ced19ca1404285871f19fa0b0c03c822101362c7c034825d19951c7e0168ca507d206845fd8c87026a067c10e833d05be42fc67c84730e0621b214dc383077e0a6c18f4625843a141428085450a721c3c8b043e9805a32941f480470a02141c47f8ce519f209d43128c2719da151429c8c6703961c3c3828a5a852333941488adc8c4b0fa46728ced184e0b0410e802d194a151429c822104f633e43128c6703961c7c1b58d030e1a1c0c535471f999615142a38ce9073a0e14530462599f2332c0168ca50a8a151c29c837506d2340c3868ce9073a1c0c1c28b3a87d333946768c27058208740168ca507d21666110807887d3309c5fd8ce5023633b4160821d005a329428085070a8a14e41f4822b04e616641ba8d0319f21c343818c87137207e40ba459997f633941398ced184e0b0410e802d194a151c29c8c67035e072c0d089ee87d333941398adc87cf04bc5714351825e0312148c27519f1087628385050b3a167c10e83e9066e104c1f3421d8a0a141c19c829106a2309c6748ced005a32942a28547067e0e7410e8bfb008e09ec7e5435199d233b41a8833f0b310a462828507067233a4676833f0a0a141c19c8ce90522309c1a8859997f600b46528cf900b62dd41aec5010a8614e47db848c86a33394676802d194a461c67e82c3009a33e419f827506a209ec665863d070a1c7a1a8cce519f209d40168ca519ee1662148c5050a0e0ce46748ced005a3294063829117f6011c7e5827b19960e1419f8ced11fa319c0e58a6e85231414283833919d233b419f821d80e233b40168ca50a8e14e410e8c67035e072c0d089f2843b140428391f2843318f4923407d8092274a02dc5010439010628584a9169900b60168ced19ca0aec13480410f321ef41878ce480833394134802d19da0aec1a88217043201043128cfc80831404020803919e2013c613403d85c601e2016cc8719ca23ec02d813524f623ac633803d04d20d4410b87a1105e00b467c8269052100b64758c67007a0d4413482170f3a1f540168ccb00d2010c09a8473013a067c3d6405b91f6339413483510a022fec03e8cf900b60876239847d222e33c202dc03306a209a410b879f0eb600b4665835d00b6340417e8c4a80fb00cc28082a5057e33f402782e119e233d4315847b043a1e7c3ad805b0ed6312a02dc05b022a01f2170c2e1131923ee6728c2700720d4413482bd11ef2cb410b47ad99f21d0e38283ba8b3333e42a285391a061c343818ae485cf0b9c03c4351867a0d5c1ac834118ce340c6748cf904de160c61385070e862414678835117f5160e025925286a3230467e8cf908fa0b2c2c1402d84721eb4016833d06a20d0447d859919da0f3c674402d84b600b43d688f7070a33a428283810a0e0cec1e78ced0f321ef467282bb061d23de0168797053223da482c5010a0e01141b6817a91ff) (ReplayFast.packedGroup 6 0x31c69582e90a7503160038c6d001602441558287018e1a7c01f4091855600dc0558091195a089c3cf8fe30a02150c29c80c5043e349408f80d5094e34ac024c9d308b601242474227867a085a10fc287055602440b1c0c702c5031614380ab055602446568037018e0cf4691862b043e1e7c7f180c501aa047c69281638d3e0b9a062c4a5095234ac34f8d24812314042a2853906e234c438f8d230a161c3469382750e062c741108b5a8017001c15580ab0016024406283631a5e334430b863f0f661e9c0538d21086e323a062c00b000e0aac05580c51a5e334430b8fe90f76097418740c58122058c19e85050a0e089c63e90071a9a0314432422780160aac05586171fd21eec19c8cd9055602440b180ab0c2e3fa43dd83390f661e9c19e85050a0e18fc12e823d07020cec1de886518ed058e1b582ab0156350c0b18d38818b0ef420d833a8123002c00382ab050e031c19e80c5012200f2062c2ab015634bc6688cad0c2e09642dd4091855602ac19e85050a0e02446628ca10c2e097431f87b30f4e029c11e8cb307020f3c19d4091855602443cb821681230aac05585050a0e0a647f4861719c209a461a82890bd60ef45bc823c8017001c0058091055602ac19e80c5040e08ec1b38d6b044e332211dc2ab0156350465782278c2e3f4c10b420786d60d8c6a140c5800e002c04880c5040e0d8c69c4207800e002c06282ab0156357c30b87b30cde0aac19e82171979031604882ab01560cf40b18363018a331413a82170f2e1e847f4882f069a17ac14640c58c3603120b1c61b1a82031630b927900dd024615580ab067a34bc68e86170f6619bc8078217195a0dc46988d270c76186c1ba406f8c760dd2005c007067a002c03783bd10c901be0e5833d200e00dc15580ab00de34bc69086170f6e3f8c3f882f918a101be19e9007055602ac282850706760e3c6a686171fd21eec19c8d44801702ac1558090800f0aac05580070786002c037809198fa185c7f487bb067231da037c0070786031c1f68287062e002c648837b055602ac03786390c8631dc6328275070a4962037c059007f0ba403c400b867a2192003c0070426002c1e28317055602ac19e85050a02151429c8269042e0df43cb879905323fa43de8617007e293403782fb1aca18b438786d480df08346a68d490c8601662828503227d00fe05582ab0c2e0a342f5834f19c2335401f811105fe312201fc2ab0621001e19e800718c6051c01f8ca1070a089c3e683230bde17b461a8ffd069d00fe0038c63006e0c5c1be800b078a32cc15580ab067a140417d8cc50c2e1ecc3db87590eea3f8c01f8bf5023609cc0d0800101aa058c239844f224232da01fc037055602ac30b87b71fc6320410686b7078a32cc1e38287018e167c2cd85030a02141c03482f9018a311401581110fe2012406a8cb7094a32e409d89e5232e21cc0488992800f002c1e28325000e00fc69982fb1a8100fe192800700160f1418b833d0a8a151c1b8806f047600fc15580ab050e081c063828f00b201a417d8c71180e23a401b814704e601ec3ab8fe906421d0211dc2ab0156140463e8d6b0d5e08ec14687b310d63edc6a986270a161b0a11dc65b08c23592037c325000e002c1e2806f05fa0be46a6406f878a317c17d8c54800f0c5c2a28547073a0c9419e848d04ba0e142c1806f044e1f343b38007028e08ec63d87a51ff62032113c7a90f6a0d3c2f58c3480df160c1c2825d0416002c1e283c705560a1c063833d0b3e166c28185010a0e150c2f285f106e234cc1748a6115ba2ce4439822705fe283c062806f005517c61c28c7f1ad2051c40687b30f961e9c19185ed069d160e1c2820b062e0aac19e85050a0618c42c185e50cc2185431c834f0f4a1f247fd8c350bde0c8c0a38c6f06e231fa2f2cd4106e235aa2c1c6b706f60b7435b85450a721c3459d870323c512361558cd3091a14042c14325855602ac28086170f661e9c19283e919a6118466e85838e8e3edc66b43e984ba0e141f3c63f04790d3e12e838504790c961a783e701560aac30b87b70f6619742808fb706490f9e05582ab0c2e3fa43dd8338864b02ac103833d18ee34e46a88037028e0dc41928d62869f088413d891f055602ac30b8fe90f76140423a833919350c9635787cb088a189c3a788430c7221a2190c5f105190c7e1168078851f08342cf859b0a06141c32182fd04aa031487b400b855602ac1438207018e0cf42cf859b0a06141c00583e90f2e085c1908037028e0f9c1a78325063e17cc2f78381070a0e0c14787b30e9201641ae820d0c860bf412a80c505f600ac1138cb2891b3374230c2dd00f10c8619e82ab0156002c1f48797042e31bc631837107ce31fc357833d18560c8463282fb18e10fa67f482888017002c15580ab067a31f46a0814707d2331410b87971fd20fec14785ef06490fa615580ab06e235ac1a783e78f9a1ed4144437584ea094a10bc03904d2085a1aeccd319c60dc4650400b855602ac30b8fe90f760ce43d987cb0cde1974103833d001631dc69c8d63006e051c1b88325197a17941348f96867309d4187400b8d5e0d3c1928c77001609d431d861b0e06209a148c501182a01045f8421d855601e20f2c38515d1016e0cf83e6807f0bec1cd402d805a329410e805b0672340c0f2876b19e2))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd1c176847d07ca2c14285820680b700ac0378add045a1bec02085050a021b5402d8c770e0631fa02dc6fb0a02141436a862900b501be020822100de01ec03c40a78fe21d44188407b85820b1469e406f844201040058007005a150c2a285470a720314324827b035e140403782c10e0a34e2037c4750885016e69c87031a850106003802d06e20104037807b00b6356a03dc2cf10b501be29c83710a8a1c340158b2700820dc42828007005a31a4015800b067a029c6ad8c7b1aca34ac6b486af0c3601bc423884f05320fec3ad824119ba0bbc13d8c5d182a068403d40a78a8a001c016800b0a8602467df80c480b71c0c6b440418a023edc16286730a720dc42a2870d0a0a001c0168c69059e0fb4015800b0082016c2548d531aa2348c6aa86590c76186410486af0e062424413405b95ba14e42a2870d042614045a68b4f00b635ac6b18d551a62196431d8619219619dc23e885318320a6413d83e906b9016e38180a8808314e42a2870d18ee024463f8703169d00ae12e802b000e00b40538041058a337433387728083029c2808fb70056034c66e80a70426319401b800b19c2095c19e8cd70c4612a4020885710b23f843ba8fe308ae0d7467181cb06d61fc406c8a6519a2312408d822b02c22fe402d8c8481a7029c003802d05a601e2053c02b04d23282020c659203100ae015804080bf32bc1358d38808309a413a8cbc8057017c12b8007005a083c280802b018a029c0a3806901a60bb412a82950f723f7431a81631a7a350c69a82c50081058e28285450a8e31a41cd4147814e001c016802b018a095c0a38273180a305460c82cf058a3f741488c0a828f0dc41398c04814f001c016802b00be095c107833d0582072c13980a706d618d43dc80d318020a6c1768c06814f072c160820f0a0a140c18f86150f72034c60c8297014d034e2818507008e212a062c20f0a0a140c33386310c2900ae139802a8153142c6a8402b805609d460840a78a023f74534850b181500ae12b8007005a17dc02382330a06141c1078069052a00aa02fc007005a017c0058257014e09cc5f840a7841e167c2ce85030a0e15142a3804700d200ac17782ed053a0a543dc873903da31c47ee863118f602441628b41155a10345a9405f98c609ac63b403d84c20862005c007005a0bd4003802d041e002c2828503007a18d44da403d800e00b4005803d058a031412e843b05ee141463480a70a8a14e4385854704720e7c1028d4918ba31ec6b48d2b070e1524054805f006e1c040a389390f55029e10785050a06029a062c20f0a0a140c1788cdd014f18c44da403d8016001c016803d00b30b3c03c403d800e00b4178800b000e00b4336820f0a0a140c01e8615045208b402c8adc807b00f403c8007052600b201ec007005a0bd4003802d05ee18e42fb800b041e167c28285030a0e15142a3839f03da0cec01e82210d0e029c6688cd319aa0e0c1df8b36814f1414283833b014e0e1c4eb40a79a4234cc63883850396298201ec5050a0e15142a3839f06760dec35b8059000e00b419e8add0456029c56e820f0a06141c01e82952009029e28285070a8a151c1cf833b19a2334c66a8383077e2ba202cc25d04ea336201ec5470b3e07b4280823f0f4a1ea414c87610faa1eec01e8387061a296457783b71b922a6201ecd3318e2090c62a400b800e00b410780c70a0e00f415280c506fe0bac02c86390c8609fc29380a70016239a053c377000e00b419e83bd064e0f6c0538217195e318c6508cb303960e1c52c40a78f2e1e7414c87e702c6029c69980d318e1058e6698c6501a7072c1fb400b8a8a151c00540c5880600f2048cc7b095231ca01ec007005a083c048803d06fa0bc406280d3119500f61e9803c81a71414281862d13690246003802d05e2031401fc2bd058232ba01ec5050a0e15142a3833b00170bc417a839e800f031c003803d00160a1c01f821c800f00f400380910015031613f852715b902461b182ab050e058a01fc69f05d100f600382ab050e031c01e8363007e0b9a024c039006e318a01fc007007a0d9c1b1821105560a1c19e85010a8a14e4386803f006e02446ab8cb91ab209ac8c187030f3e1fe464c80c501a601246a740d388ae142c0668a8c818b355c063859f0b36140c28085070092353c28587fb13ca2c746068351010d012628085430a720122048c2ab015614042a18539023e024465e82170f3e3f8c06a84a500923542048c275023e0aac05591fb0bd6178c18a87bf201e21c41298cc8807f31d46318c77023e00e430f826b10e100f601e803f18ea0aac14380c70a02150c29c8091094a0124639409198ea31dc28085430a7201e417182211f6e31cc244827508f22c0201fc0c705560a1c01f403d85560a1c063803f000e0aac14385450a72024469b8d57039600f41b5870d1ab209d43818a6b0442296a01ec0c700790246003800b018e0aac143811f0122072c01e82111a72198428285030c62081c30a861b0e0618e413a864d105e1f12048c0ab006e047c15580d31fc61f0c06380790422198414385050a060b8c11686150c86024466c825d0619024613a8314800f002c00382ab01560a1c06385050a0631b40488d1d03960314692811f24963f8c3e1821f0cc201e4171822d041618543218d2719a20984188421f9a4a) (ReplayFast.packedGroup 6 0x11ae7a98e31058a3da2230c46105560ae475644619bc60ab46f64457a28e0efc8fa42a38546229c11b438b881a1942159c04307150a3614682b30596427a159ce0b0566388222ace1905563c521fbc347055a3a6a1f2c3e507ee308a1c9c2bf23ce0e4a1fdc2bf0682391a1fbc3f7057e0d0469643f78682341a1f2c3e519860b1465543e586820b2c69643df81320a121e3c26904e635ca1e2c3c506ae0d0475343c5a3d23a521dfc0210026037a1dbd18d1f6211521d0cdcb01450c961928e36873b00447864399816e0f7a0b9c1a7008a05ca1a8c287054e0d421c7c19116550a8e2fc85fb21320a8a1c3c1bb210a43d21bac635228d0d7622784df18110d461ab8e9f069f0acc75643479d463a7c15f8e928673048408a8dda864b396c15f8e1086470ffc03c4321852601e218fc1810ac6223214dc29b15cd0c4637580370e65022e0fc808b03510c2613682731e390bf6447913085bb07bc0c689bf212d0b3e20181ea8537297457e8aa515e60e940168a0d0e2a21e45944295898e132433f80eb11061caa148c18911190a3e2778181216d0a364678f1f1ea20ac471f428982ee22bc1bc40bf8a8a02fa130c2611ede0d04790426186b20d1478b42599c660d14721425381ae20ac387424396363fcc7f642419f6a30f211ec61f04e23e5a017c267005e191211dc56f0aa908b631882dd165d08a61568115015e439c18842278da6147a10ecbdf1476155c2ae8a4084270e9c5004163841a083c18140a98e2e1c64054406f8022431a01bcb5900de058c4fb8037032b0e9453c416380de21e401b8b5915260e9c53c406f8b4a06540a0806f006e1a540ca8591242e122c43c81f080df108c01b8163032a1a5446b8ad300de08161d38ab883cf474c351406f91ae2b4c2b0871b158206e41f887170b221bdc0c8839b1a8e01bc1cc8ace82c7065434a8037242e108c46b85af0e3616840f3877f0f023f1c41a82050b9e134439b854f098e058c22a871b0e262e6c0168bae840b14ac2b0912f177610245d441e791ae1c5c38d859103ce0fc45dd83a71725079e0db84ff1f76053c0378be3074e2e820cac21d03ce081434a8037044e235c38b871b07660ebc1098b270dee0652113c5af02ae1c6c203841f043e21d41d291a4843f0e9455c421d806e081434a821d074a485c5d2421d8d2a00dc1028a49242e0ecc109c3a51751079e1028bff006e1a540f384250425085e61c8bd08427235c5f3921704130eb45d241e78e3616bc0f3878120ae0e9490c41e7906a0e9480e84d10b4a168421292170e6e154c2a781e7098e07cc5cf84dd13a1081634a803716b2289c1028a03084a235c103c3a7148d081638d8a2b0e26485c513802d881200b481e41f197ce0e9c5d241ed8ac2155c5f1416397b60e9c5cf40a78d3a2f5a052d23d127500de38d85a50e2617245b9892314e206e42118037156630745ff8a21171216bc05389cb014a1bdc0cc81ed01d6058c33f81f116ea454c5c5820516fe137480e8833106a202c25d87810caa130425f846508d6125c2628b850192144445486b90d7620a2102ca71084600dc55980a7014a169460e8a2117fe2e244e5819903da07c45ba85a110a907c6075807501b220f43b784cd16f9058e90b80a58b4a30745108b6b014a235c07cc3ad1715029639680a4814f169401b80ff156500de2118a710e362dcc2d080a716ea03e40b18a210302159c01b8b6b081205fc5c4888d09b22dfc8a786930a9e1cda0bfc1ff0881058e6b880f9814e2dd4538871b16e616444e580f909162e2406c84e510663f1c87a8b6b0dee45348798b7e82c3004c04f40f983b2108c07c81478402110207cc0a716ea28842b389cb00ea060438d8b730baa2dfc26d846701e61c8486085850dfa29245c540a78e362dcc53881b90e261644053857309ea122c5be85d7139628842da8b4509ce2dfa069c1f90322412a053c71b16e6029c2048b5916d5029e5c481eb14e216bc2118925124e1c5c2c883ed01a6272c0d58a210302158c3288875111a2e140a784d10ada402c05388d681a71c6c5b981b90b3a034c2cb90f503ea07745108b6b01e605fc2bd86f721122dfa06cc5af1089034e3c68781018b30e45be40a99fde03e2053c7170b221a1c67f86aa81231b347f6406f8ae2402a02dc18d03e2079a024c2e3232a01e2020c2e5183e01e201fc22501c20b8a01bc6f7155100b63f987de805736d41338f74801711c41cf4007807e0cf40158037009223dc01f800b000e00b403c804105ae1a8a020c03f006e002c63180490056001c0168caf0396016c622806f00820bbc650407b890e42ea037c2ef04fd016e08880a6808333142ce85450e62297c39483a119660bcc622403f800e00b401b88cb057a318c152802b007e010465b8cbd0a02151429c846319921c1c8ee40418cce18bc33e403f806e001c01688cb007e0104333820f0a0a140c184883f06f90106282850707a6451419d40378016001c01685430a8a010401b805b012201ea02dc599006f002c015804100b6001c016803715ba0b4c35140378a86151415282c100f63f746378d390c62031469a80370466192402382ef180a314c08d805480b70104015800b000e00b42cf859d0a02150c2a2853900de016c15282c100f63f746378d390c62031469a82330c9200440238d29180a)) (q (ReplayFast.packedGroup 6 0x1e6c8c641bf814e19240bd417fa12a19b20bdc0bf014e2f840fe849a828310540d540a7976a02fc05381ef028206fc0bf81ed0fc205740228ba1088631840bd41ed82fe02fc05381410c8905fe05f80a703de2d5c2c9817e837f02fc05381410b96107491e81bf0c8a2b6416e41bf83de10746e8817fa09a2f820a0c141084a169439a8693010225b405d40a7976a02fc5e780a703fa43bc46384f909da27940bf8acf17ca2f145eb90fd21a645fa0bfcb5f017d029e10e8bcf0b6a02fc0bf89e5014e1afc5678be517c2170c20684e309d62f5c0df8ba10dae06240ce8795111a19fc292855f0b162f1424886c0837f425432240a782fe279410e8bcf0b6a2f8487584e3159e07b490d85cf014e20cc90b8fc70dad05fe05f81f902fe1afc5678be10c8a071c0df8ba0856313c467941bf805a0ac45c2417f9ae202fa076c1f9163102fe54780bf01da06fc0bf446f8cf61aaa0bfc17f22d602fa0bfc17f13ca03b420a8bd708762f3c1f6864b159d07ee1ff915482ff03b420a817f017d054606685b5092611bc3bd414b89ce177a076cbcf017e03b40fb8a3f176a43bc5e280ff13ca138403a814b09da2f5c5ff86bf03722f940fb85b502a21dfc0fd8c3881ff40fc2c980fe82a317040fb84930b5a1fb4394854c829741dc9318d9681db2f3c2da80bf0b9a08744b5896f147e2ed4567818102961bec5a5873f13ca222406686b917ae17542768be521d210343c88a170eda055c5c29083178a138403a812301de03b40a846b98302124c5a284d7236e1c4c35f867f2215052e0c085b517c615a435c89e502962f5c2ea84ed17ca1afc874840d0dc61e54442872b0cfe1aa20a5c1810962052c44d870700e2119488f46b983fe412427c91a30b1e16442ef8bc50a7a1ae45eb85d517ca1b8c38546b98b86124c23384d3192e41845f286bf0dc6373231cc6eb229916b626b84ba843b06dc0dc8abc8393040c0618306817f2a3c51f81c9179e16e45f0821d082e02fc2d689e5019a138c277883d0ede18e45d083a522ee2e1231cc64520b2373c0759215178908765f081c9043a19245678ba10d7618e48bb8407063d08765f0856303922f3c209866d1b9e45dc567843b178a2e140db83ff09be055c42e807883932a3c5da8a3f17c2087435c81c90e5a1c620e4c56303722f3c38f81c91742060c31c901d106620d43e787810e2e01e42018b1911be07cc20389e5142a0ea45f2814f163e1b9c110827f06ee08e48fe46398e422f3a0e4cbcf039201e438b8781106a407426884df1146420c4a886388e3f10746e788df1b1e2f1403c89e509be239235ccbe1043a1c7c35c872d979e2e146e789f109be2f1238fcbcf0e3e2e845678409063e1c8626884df21062f1238fcbcf159e373c5e284df203a0c7c41a84070f02237c38b8078843b2a3c10e8bb48e331aec5d0421d843a2f8c51f83ad1741087610e8bcf17c21c64322871b806e287a38cc6450372107c90b88df014e01e41f983b68e2f06e48fc4707978a1c1c5eb470b83761c5420682948e1303cc23384db22491c1e2178be28e07055c607469b81d642e2054c0a90d351bf620d8b2a8db700dc83042b1a1ea1e343c08409037216bc2218b1907da01e41c381d305620aac762837101ad05ee35f814f0b5e2e140bd8aa703261dfc20387d920791b5e5d090f5159d1b160dc89fa8d87080422146bf8e2a2f9235dc3a517091ae65c28ba1074a28fa346c037221519de26780808cdb10ac3224659883206aa324d15b0c8905566e5882b01ad05460aa81508c8b2f9439d8be28c731094346462ba062372a314c0cb0399147606583f503a502fe38d80be8a37106c935448382ae1472217c4db090502fe0e185cb085e435405f8faa83a3146c7f881d08c4b05b4045451ba382146c67b8522885b461c216813f008e3f2a216c20b230e021c09f41e9885a1a5c0f446238c46189415d82bd1ca918968f08f7a8c473cb479082c11c3117e62af888c8be717c42f782bf118917c61a083451e4917be7068f17058a3c8a1a8c3511d6517b68e691ca86a30d0c1a845eb84c20d041a2845484333e9410c40e7801e0064073405d80ba18f48d845e5826a110a157cdb5055e36aa2f1cdb503423aa22ebcde3034235da02ac03500a917267b88e39056a3d322ddcdaf1ec6168612f8f368b3f35ec729825f1c3d16762a28302898f112422584c701010b2609c8442856f307c16482b705520b0c78942b79e3e0adc78542c9983e46641648c788a0f141c03c45998d460bc413f458585ea10ea2c1c4c100f115b60c08511102a10ec7e3872e8aab16c445a45499e063c141548f068a8f151c79b82a71e71151e15d82af1e69151634b80811369150e011875e8a771e343c092608a73137c446451fa322147c72a82ab1ec9147e16082a91c610d4e28f835306863daa28fcea9067e3a9a283c8d30a0e147c15588dc8a3f141c7b082c11c59141e16182c5055a3892282c0210026039a1a8c34706a20fde1fb8e948a0713c426444f589ee4192262c01b001e05ea07ec10501f900c601884f5098a3bd227ac0311dc513161538ece8983130436b8ecf057a380a260cec523e237da05ac043100202d2146c8cf051912fe0238b9501ad129e15584979d4e0d14757448f858a3d1a246c48d1d4a0d0c7ac448d86b60d147504489868a) (ReplayFast.packedGroup 6 0x26ec20a8421060a03ac5918005120624045528afd162216940dd8107051e283213ec0e5009109e631680d684531d747ba82791b69001600286a302730bec21d413785f210ea057cdb51cee3dc47ba870500a901067b8847d1ee900160028f431e72010412b80af05d21ebc70f82c51e82186440887051ce23f6c3df87bd201e2084329864d08e60a042f040af800a3d0c020825702721aac351813704fe0b4421d82ff1e723cdc1568e711ffe02ba09cc0051b4a3d0c79c804104ae09f4221843b095204e409586a71ce208a417a8f368953010402680051e863ce412b82d11e6e08a48e28e70850312a47f88f3c822b0bd435140058d4600142c282e8806b045438c4005806a1794020803504fe095c00240358082095c3558281136614e40869141025a3fc401a83130eae1efc3dd87a71fd220ec3ad45399366013407280e1054a02cc32d425f8abe14e2002c0e5136647ac1528004847f18f402ec61d0c9900f67d28d7b04be394a002c05d061e1efc3dd87a71fd200f44208e811cfe293431e8005047d00f67af803d1ce9196e02687a10cb61f143ab465b9eee196c31e8f748f4336d418787bb1fd247143ad40418d4601043d045f9880e106c5528b2315e62c240c485f880ff011c67b405d9eee3ce47ba8e771e92186403f40359eee36d47ba8f710c3211f401a805c8f8b405441d47c1821a1344221843b03e6101c18987c1105a2a9418f873e8f431e8421d8b2716461cec2118b288f873ce43dcc2731b491ede5be815714651ed639d8bd48f431e8479c87a384ea3d023d0c25d0f4500ae12e802a84b7096c3d08f3884b7096c12e8f1884cf3b5477e82671b250e8608383a080ff1c1403f47b3a00239ba3d8cf93200239fa267c4cf1b891eb66ec8e711cfe0d2c7374033869618f40198d7a84df1eb476a426d84da3c9c13c8d9c84db09b41378dc08f5b37ec764834b8c7a187c326834b240900ce30f8271215a00ca267cdaf2002361211dc501047510a6267842909f5196e02689b301ca03847a482a50166196c4708e768f5715ac0e847a99eea10ec13282fb1e711e966e584e9010240c238cc7191c691e8e1328f748f3310ec38282fb00fe3ce2348c7a301c11a2e36386468083010434b80810d161a4421d82f505d21e6406b477b820e0802283c77b0a0d010602085850d451e8e021827c8f433c1c1358f408c2f082c30b479f8d9e035a301c60301ad1e767c58e7b18763cf23ccc20b203641ba3cbc99708751dee090811b1c990ee612b833d06d60eec1dc8f6b03420e146da827b1e711dd602388928ed71dac21d476f95a61cec56a41a580ce026c0d28442800f001c618476b884626f2283cd7b023e002208ac1151af604446c242e985d2141a08ac115023637623b3c11b1b89181e6d78dc51b4a0c3c3df87bb0f4e3fa4303475fa02a097a3aec27504e637023adcdaf1b8602bc6c247579ebe37047c882291cfd18fe31d863f1e810cce31d83328eab04ac221435f8c7e238c1af46178c6a1512094c2df0251118e12f883108c50fa614c83e8815702ac30b46418c5e4392031c64100c608fa09ec5590279052e2b9814a8ea32b142278ace8a472f545d7840d15910fde065899a869f0dc41b78522868f0fdc1a382a7069d1d3e2bb818d1f591d3628b90108d730a94202422f84621ae411747478bf649f23a0d15d148d1ce61a08e328e6f1e8c85c40b98a0202e239ac51703651cbe0ac84708e5b0ffc8b947218d7a2fb238fc87f19d51c7611580568e3336d40878e768e0f1c147274681844209fa2cdc5b30e0d13ae0ac84ea8997124407584ca8287462c0a14197993e225a037c56b0b6e065c070806f1129127e0db889a88c718fc34043998b36127a0f4c10903d10ca616288cc85ab1124194423d85aa0e62019c03304790b5e16b84628df30dac65146f38b6622a2289c5091e01127e2c7849e85d718d428942db85b60392172c62d0fed02de2db856b05d60b9405b91508d131be434440b981724542378c3ad175509462a282510dad1a262a786f30d1110d60a78aa6843b40bc3d84105886a1a54378810504391c36248858a865317f4307832882d3138c472410582e205a408246778892112c33b44ab8ce612aa0d9c71d03661852383c5b5179d1bb62be86d102de315c38646d78a8a36c2360c56f20f51afe59e854505f6450a218c4311fbd1aee10a8e0a8993132404046b9a05e222a34ec20d041e0c02275c5b309d51a1e2df877e8cdb033489945bf8b7e4462278c4f106f119260db81b9157d191684a8b6a852b13b414a45ad83221bbc213839a8b4b1bb437487108aa3448406b454d82b20902238c0cd048110c623881091f450ca62a2844b22e20202000c653235e0002120c2410399093e176827c836310c41cd839f0652093c4314085831e02140d844f1a0d20dda275c7e518790df637385c1226206247e242e789c6033457c42dd8556074a10ec7370e6a154c2a841ed952e26ac56f8ae102a3135c0a841bf851a0b9a0bfc8350f022a9a0bac0372459009e1088015004e082c0ba837c82f71a740408686824f40b4885405ba086164c02d40bf8e2e138409340a7951e05ec05f80a70eaa2b3a0bdc17b017e029c5e7817f037e2b5c5d081ed13ca45a45c280f117c907b60bf8ba1036e07e4221844107da0ffc2038079213a))) (q (q (ReplayFast.packedGroup 6 0xa1417686a900a20b7c8c3867d0da21994027842880a31aa414280d704ae00d4028807900fa2264368902e80a300d4354828504f2095c37d82a50cf2088c3d29135015e017418687bf0f76403c7f4806500a1025e05e804880c3018401980968073101c20a8038813b180433e4061813a018421d844308421aa426884f7027608a42fc8a5c813b018401580050c861a7c09f8069051501860198061012f0b24354406180c200cc04b800480fb01f4057409788860d8403c8257021a04fc27b82851fe218c4057867d0cce01f605583130f7e403c02e870500cb1874329864d08fa18ec6e2405d80ba392a030c03300c21aa409d844280c30014019806105be0a12030c2a5050a0b4c03040638f7e1eec3378fe900c6086c7c78e7b20023d6a031cf2b0f663c3a030c257021a012409f84f71fe202bc18a87bf0f76403c3ac8fe90252133c028805d0c3a11f428c83e11d0501767c783f91eb501463d88f5e806704e4015c02b0d2a00ca01ec2d9056500e6032829a806700ac002869f013e0a9402e825700661bec141827f05be0b4c031810d0072358401e8a5300a20c543ce87bf0f761ef4807876100c239fc73e84790ca5018e002843b0d3e0bfc002843b167a110c04e85a508421dea01cc443025e0a0a019c02b00c6017412b8005013e0a94015869f00fa00cc4db803d027e025c529803905a6014418a879d0f7e1eec3de900f0ec2018473f8e711cfa18f430e84790c9d018601d9249094a3d744208f3e80a339dc7ba8f491ee218743cc403980720c543ce87bf0cde086c7838f27043239ba019c03300a2018203ec05d000a027c16f827e80bb00ac02e806385fe10ea02ec005013e19ec015869f013a017416f82d3016608d40088013008e10b4031807c8167017401580b301ae1b2430b40b3805626b412e87a880bb001404f82a500561a7c12d89ad0df602cc08882e300ba26ec8b382f5052610fc0f9829a80bb096c3d6805d00650446002825b013e02cc4d682d922ce0c042108415053502ce002809f0056096c48089ad0cf6035c3648544807b38d470f803d1c9d027e002802b013e0014015866104b619f413f862d01ae26b2055cf5f0556393a04fc6610be90276224844b099100ce0198dd8805707ac015407d806a26ea030ce7702263dca02ec11100b900ce71a81191c9900ae015800500660b4c42d405d84b63ce478c834b1ee900ce13f825b0d5200ac00289ad0df6017415282d900662a1c030813b04de3bf2030c25b141a001401582d9054a26b437d8061135a1bec3e08a5c8067001402e802b05b20a9412d89ad0df626ec019820f10220e8433b85a48067096c030812d0066046c3af8e1e806736746d280331b81018612d8f391e3200cc7ba405d84b626b4002802b0cce12a201ec2191bb100e678c803d1cee3dc401c821b233e4922028c11f022239f2017c1071b960272015c0b3000a00ac023802f0c62082c354805104ae110c06b843b1fee04ec02e82a505be19e411091ff0f4a13ec2e3806100ce041c84a85a5005247b409880ab1e723dac1a98385121d019e210820080c3488c04e801f00ce05e42d2823a80bb00ac0598005005e1aa402880d70df601e425f8bfd0da2018403e836b04ae04c402e8f391eea3dc4754863d0c3a42ac1dc405d8556017479b8f63013e3d52098ce351ca6387c2c28e45013f0fa44234051808e18c41058233088604ec1d085a5003e0204274809e8057001405982830d6a04c40868a8700a20a9401580631e723d247bc8db5116238d2032c66b141a297405386511549014614186b50c6201e4119805100c6283403285e282630014059802f0506018c4dd828105061ad401a80630c6201e41198fdd001e004421d8421021612c41af867d00ba04b432b88470c7e0d22050c0470c62082c11980a100831694387403d9ee212947b94007800e3422015c02b008200f2015c02b0f7104b63b38e528253394c71290011bb100be147802e80c304a4354402f8166018408683050d5204b4098813309ee3fc41338257007a00bc0328041862a181c3df87a7047e3d1441d8f92805f3ce46da8f75008200ba133c267135909966f38e4b0a16395211fc3f90b41019618987bf0f4e167c15585ba80c700ac3e14061816614e403282570d5209940318061054a47fc19980ab861e1efc3dd900f1fd202ac7a28f931f1e1c1411f40ab871202ac14c8f5a87133d7c32e8c348667394c7258e4f053318741994061816614e403282570d520994182806301d626dc0598047000a18c411b833d00f201c435484d123fe0174423884d05321f5441680610556033c7af870517a5018e79c8f491ef23dd432e863f0e0a018c3a5882f23fe193430e8f7080c738d44db80cb137901866198e531c3e30bc0918e4f0cea018c1f3876d0e0a1d0c03083890e7e158c29b405d8b0a0aac7b18f5b00ba3d7a2c2ce531c96393c02ec63f0e0a0172132c28300cb14e418289ad136e161403289bd088630b4132825d84ba1e8a132cf3904ca3aaa2c2c02b210e369408d8f3886bf3ce47a48f791b6a19741af45078a0e36d471a811d1ee514e600280b305be01348708304807b38d401e8e1e816714e4059428f88460c0a059c28f00920c140598690851f0a3c29cc0490eaa0c12254c2790cf90a3e12d8303084626b413e82818606) (ReplayFast.packedGroup 6 0x17402989df0b6a170427e8509015643bc4ec80af0cd244b440c812f0aee120402d89e31352124c83981b70e4a2092097c9cb0766264a057c50921de465c4ec855b13be0fb41fe840313aa01e40dc80d100be264c2bb88c70902134409789e28157017402981fd0156264a02fc44f02b21bcc7da81d680bb2a4c029899d00be1bfc02e405f9526014c02f83fd133a295454a8a8914fe02bc37f89f6815f0e4454784bd15061b8c0ff818109f241242ef858f027a14f43858a8a80bf014c07f899c80a70fb40298bef1f6607dc21b805f027202bc09883ff0297291c5698bed17a62e2c5dd85b516dd04c681d85b70ad60434072821d00f21ddc098810d148e2b4c5e98b8b230a192c1d78ba917b62c9c27381970bb9050e2768b808273017c05780531f6607dc81d8bef07da04e40a1864b09da2dfc1d98a3682872acc1d98a02827328cc08fc3b316f902be08680531f66100c07285b7069e0ff402f843703ee15ac81d8bef07da01e406581310a4616d426884f309da02bc09c864b023e10345ee41398b6a2b345608ad5026606e438a8729097504c6302832523a61fd202fca9300a6017c5f7805c80bf014c7d9843703ee16dc1fe8403069e2a2408680e514aa2a5453f8079081a033c19286050e020b5c72e405380a62a4c02f8bd303fa15dc1f6805b15a6192c2408bda80bf014c54980a70b360fb402f80a70b36291c5e98b8b02b2157406681cd08e21e0c5e48819074a14442878ba9089a04c487c81f7083a374486e413182b211c45e4864b00d243c45ed405f89fa0fb41fe8403148e2fb45e98063177601e438b81f70e2a06e43a9877f179216fc0a58bda80a704c41f6805300be029c09c81fd0aee177c0a1805b8842016a0a1c0cd09a2156c87784ed0286192c1508b7e828743e43a8912b1599014e02f80a7026204e4029840300f2043407281fd0aee177c1f684ed02f22f743258ad480a7017c09880a7027212140fe8053080601e408680e507fa033405385770bbe122c2d484ed028505e63a7837306de21ea0a1c4fd1bfa113c8518bc10e2a06e43438716827307f42bb85df09a2156c245859317aa04e45be906309da20545e68b57023a2b2209cc1fd0aee177c245859307fa2ebc0dc90ef09da2efc5e68b571592146c0f18b9a8263017c0fe85770bbe1344053848b0b522a240988a710d7a43bc2768a8323362a2c896849320e6206c33f880909561a8a098ca8903fa15dc2ef84d1014e156c2018079019e43bc276919b151604be380912a80bf04bc09c80cd014e0fb402f8131027f029c1508a208263033409f405f80be050c525405f880601e409c83fd014e13f409780cd0b360fb40a18a2b0e2a06e402f90ef1462113c0988a3709da144a02fca2b03721c542e081f7231a280c02f877f0c963f1c3f68a37099607d20a1c139025e0334053813f87da05640e6878310321c042884139952a029c097805d0ab6170408683fd080627dc53f80e500f21c54067813721de13cc0fb843714aa43a420681bb0f1a396446886550e02143209bca83233601d427080330c4213b4545412f97aa2a245e783ed025e06dc8e78a3316fa0e2c1fe8bae825f2a241f68a33159207dc09781b51ba60eb45cd4133819a1dfc40281cd21b2444a098c5bf100a444a097c0a70e0221ca096c5c303121b947e290f482531c044d0411f975a2eec2178bb2823b471c3948532822308742ee40fda07241b435b80bd9342029a059ca31146e280c515807909b646043628a270efe1bdc87940af949628ac5188a3700f2280c02f81b909b6032c299905280d306dc0c080688157029c1f681f713da02ac1fe86690766268455940ab93520e2c4ea40a187662dd204fc36304fd027638a83ca812f26a45678ac515922b342ad80cf006502362ae81591c02073203ec55d02b2068a034c55d098605647004065811a050a031cbbb148e0e2c56940278bfe184436a802680c32b4c5d4916d1775017e515840d1405017653883b313ed013e07d871e8087064c07e403d86ca0e6a019c5b108b900be03a8a828057046408f8d6c800f04746eb4003805604dc00140058bee0272001c033005e01840158005009e01a400186b50086423465381a5027215ec01e83070846106c4d6805d00be417a001c02b009e00cc0308005012e01a43188775008e163465381a51a2e15ec58c800322ce30b4003905e809f00cc0178005009e1ad413689ad0d2a456c2119017060d013e019804e80bf017c68440518c620b7c33e403380560924030820d000a014413d843b05f60bb402486a901ca19dc12b82a50cf61c443568033090e480a028c02f00c200140f589b7050a00d416f80e4807314fc0f3403380c60c3c7bc8f751e323dc47a4863b0406187c38284450cba209a017c061005600bc019806900a2423401c405180d242542be922904a900e6002802b006601a40178061007219dc05080490cce083402880a280bb34ec685826b1961014613c862a807301a417883c1212a42343ba804880670184002805100660b640724033805e018400280510d6a09b401991670cee00ac1068307084209f42d2810700710146017804f80c200d411489ba805f00140158061009e09ec123820d088610ec17d82ed0cee1aa40248043005e16944c6404f8056018410680050f2e09e406b8ff70876)) (q (ReplayFast.packedGroup 6 0x14c019805d89f21a54354405380662924019805d0baa014c0fe8a9315162674541842f13ed009e82085910066422c27985730baa02040fe8437004e1ccc054854f08fd0176820859120c200ca029ca5517fe00ce029806f243a0174019806f014202445ea8fb3014e03340db89ed0cda2e32066cb5500662b52048c05300de487401989ed00ba01bc7d980a7014203cc2278473019a0242079c40307fa028402e806f1f66166c053803316aa2b2c4f0812f17622d4c51a86c50a361dfc8a58b9c814300cc05084bd179501be02e803316aa014c1f681ff01e603f44f681fd17aa03fc06681b70c9604440378a392236029a088c0cd0b6a06dc0e987830efa192c0c0872f181e029c0ab8143207503fe0fe8575140a2ad41d2907b157503f607981ff03fa01740198b5500a60fb42018fe708ea029c4e380fd048205644ca8a05036e04ca07ec0f303fe07f402e8033146a04bc4f040f383fe028602e803316aa014c1f680f30aea28444ae8ac712b6276c3258bc309da094a02eca9500670fb4050813100a603fc7d980a7022201740a281b701fa00cc90e8993139642540af89d1187a205440e87d90f1241e4906832313a9017602980ff0066017490e89d88223014c09c80ff814204dc0db80ff03fe07f407e81310b6a00cc1f689931396159c0c08b6f248605140ab89c313aa103c05383af00e20ffc4e88111137504de0ff813681ff07fc019805d13b103f6050803302620ff420180531fce029c27e813d036e017407e813f089e2d2c6c380fe828b06dc27540ff8b6a278c4ea807907ee1c5407f413f9696276209ec05301fa04e690e813796aa00cc4d440fd80a63f9c053805d0aa2100c1fe8131006602845aa857507da07f40ff843701ca11d40688137036e46343bf8fc7226203f4227805f1cae10344c740fd932203f44e74137934e15344c541318066014c5a589de80df44cc5104033821a028402e805307da04c4066813700de3ecc6c380a7089e1cbc01981b70c960bf4899809116ce425450e403387da0284098813700a601bc7d980a70e5e113c2ac8d87019a043402e8b5508e2053c0af809113fa2ac40d48071006502467d98053080615442c3406f826e028409880530aea0fb40fe806f036e192c17e80910266029c81d84ed20f62892099cc390f06206484085548123028403781b702620fb461c877f1f8e1e0c3be82fd0c9610dc0fe813700a61cbc0c090b921d2029c60780eb207628247f3814f02ae13b47f68091122e2d9c5b886c704a101be0fe8b55140610dc0fe8137014204c4066810d00ba2d54029857507da01d439780a720763f9c0cb806f09da35f4394870f0dde04cc55883a5156d04ce8d58132826f04c4050805d00a60fb409b8fb31b0e04e409e81b70c960bf45169095172d04e605380cd027104de09880a100ba2d54029857507da07f409b89ff036e0bf483d8a22826f014c2ba8131014201741f6813d036e192c17e8c390f06206409b80a7207613b483d8b96827b01745aa8ac4827305640e68783103204de840851082630284079805302623ecc053812f0ab204dc0db8d87179a28cc0f19095173504de5aa8ac8826307f4519805301e604c4053903b09da3f9c0508b55179a2b242418b7c826307f40508a33025f2d541f6807500d22b22079c05d177d028602980a116962672050c0a100a604bc7d980a7214e134402e8b5501e6361c27e85c1150627dc52a8a8b0ab2425423390fd14f234fc40740f39b0e27d45408a51150a42542ac80f308ce29cc3738189081e078c49b85892179028609b80530aea2d542e0805d025e429c2688fb3014e13f42ae8d8702622a0c8cd8a8b00ea028209bcb5514a904c65408a51150a0604079870f08ce1b84861412f80ba014c0978575026229c438786ef032904c60298a830ace2a2408684031fce039403c80a7019e04da097c1fd13ed047e3948c36823b06dc39b410197360e945be40af8d8a1e6c89840ab881e1942050c11d0ffa475a02eca1100a5016e38a8a7e80a7014c02d86ff148e017402986ff072202bc0bb81ff09f2177c29e90490b1e02ac05384bd00b605645e480a1187a20547e38bdb0202140c34d8ad2815f014c37f80ab00ba0e4405384bd00b60fb41fe840300f2291c5e4805f03722eea055c05b17a5014e02d805313d50286269844f0a12499475c867f08b61a8202dc05b0dfe028402e805b0722029c25e8bd51796292c05583b3171902ae1f683fd08062ef403c81b900bd028602d86ff00ba016c1c880a703fe12f41f680ab015e1b640bb80a11442336c09f8a3102be031c27c844f028a42ec75e40a180ba016c0558391014e056425e80af014205dc0ff84f92092163c08f82b107662dfa08fc4d31d2102be1c880a709fa166c25e83ed07fa100c03c80d1015e28ac51881b90e2a4124227858f01fe0ac451b40ff89a616fc4028fae815f03440ac80af089e017c61e8589036e06e440d8ac11012040425684d3176502be0ac84fd175a06e438a824b03ae2b143bf81010b7e2f02055ca3301562ebc1fe811e81570e44053824b01fe2b2202dc05313da014c02e86e313be016c4f2903b1f662fbc27984ed03ee10dc4c989d913c626a42b4849308ce060405583b3139502ae0db89df0b6a17041fe840313aa01e40728715081a034461b8dcc80b7) (ReplayFast.packedGroup 6 0xfb4206873b136e02bc3628ba90efe106c7e387d9245e07d404e812d17b500f60468103080601e401e83fd07da15f405d8fe7014e028453f899d14aa29e420681bb031205f42718a88814316ac09281b7014227544d18b92814316ac2ab840d01420624057888d1142227c2688252814306dc0504125958226a40dc82e71591040e01e8033003a04444de803d011a04440fc840300f20ff457a81b70e7611045dd841b02662ea2046cb3f0079015e0d48047024900f6019801d00ae26f402b83fd01fa00f4201810300ae023403c81b902621cec56981339f3a1e343c0871717a504c639d8ba8811b100c03c83fd0066007418c808d01fb1cec5dd408d8e7626dc47284e509ba2f244408bda80af040c1fe803d00ae29e402d8a7f0dce060c205808d14aa06ec7ce8795110a1cac33f80d70da21aa492780a6811b236c46c840300f210846fa83a914ba035c3cf86c906e209fc2a282490d521a8c80d82e10cce181202bc40300f20ff401e83ed011a03f45608b93036e3e7402b878c81fb03f4081412f84be2e6a046c103080601e41fe803d07da0c6407e8b9313aa060c06583a915fa035c3688371014e0a14038808c8207100c03c83fd007a28ac51389f70372040c5018f9d0f1a1e0438b8a3282070ff4515803d144e102c20189f70b5e1cec52381b9117a22e403c83ed063210846fa89930d8a1dfc3c087d9106a027442282871462372c06b882b06e2263430240578f0246345d7403d807a00cc00e83fd15ee00cc00e89bd07fa040c02b8563080601e420d801d07da06e40a380f30e762f4c1db8bda82070ff4019801d15ee00cc00e8057137a0074201831900f200cc1f685af03720fdc0e98781106a1cec4db84ef17a5015e39d8a46807b0fb41fe8dcf20da029c01e805714fe2b045158bad028a2eba02bc3fd0836100c00e81c7007a0804079906d014e373c02b80fd15062a2c52a84d9037610340c0817c80af0ff420d8403003a071c01e820101e641b4053855700f20fb450189f7146e06ec1db8a32807b41b420d923d0806373c37783190332176c16a86fd007a028c0d883630aa2039402b40c394aa0564501406d989e0ac442881030d2e024c061806d060904a608385a5025104460fc8110825b03ac1438b0a817702ec0e341298afa48a406b92370d45049615288ab1a521302088c10701ae0dcc62b410583220dbc1b18e0e80a707e46208053221902d60c680b5219a06a207fc397073e0d9462b40fd87da02ce05980d681e71a5c0e482b0819f0c740a440cd9d9a2f2a05dc43722760d9c1c740b38d6e1b4457580a6806743ac01940619d5a3dfc2858f8280bf19fc0924031886e00c2019c40300f200cc02f8981130a018405d8ad280c3017c5ac8ba915260ff45dd81b907da43d43c68781231a2f4a02fc03307fa017c53f80611ae22672030c8d911b602ec52a8b5914f2102400e8a9121ea3f1c419805d014e16ac07a884515163bec541405f80660ff40308b591ae216bc1f6805f016627545c98ac1019606240db81d30efe1e047e38835227221145d98efb175902ce02f85610b5e02cc4d486c50f0220d42e784e3159102ce1f681b90b5e017405380a121ea1e343c0918d0d8a277a050c9d105ce2e6a030c03307fa00744bb897b01762b440308d7113cd018600e897b12ee2ee45ac8ba521ea1e343c086c50b6600e4053405f884a495202ed06100de164458a4033806627dc5498b59075a29e2019c03307fa0174523805f0792280a02fca2b003a290c21181b90ac216bc2de88bd16b24184037805f144e469c38980a7146e102487a84fd111a1e34909812c80bb00cc1fe83ed00ba22742d783c916b201bc053815900c204a404bc3ad1571017600e805d17cd01be34a842302c600e202fc1030ed100e634a906108462aa405485910071014e1b28d148067100c03c8053148e014c01985b507fa00745218993145615842718f330e2d014e01983fd003a014c4f58be702d22eea029c0330b6a0ff400e83ed0ad2014c4f389d503721c5c1db878113c620d484d84df1df62762029c0d107fa0fb402e84e309de239441a894b12921e0461c81cd036e05640298ac080bb00745ac82088067100c03c8a3313be00cc1fe8baf11ca13745e684e51df62efa029c105014d00ce5e8801d8066007436d4027836e3eec3cd81f4803b1a1401986db006629240298027003a017405080330baa0fb452386ff17b6192c4f5402780de01740198bff15a5007602e8053003a029c050803307da017c4d081450d6e305c0138bc880bf00cc524805d00a6007405383fd00662ffc05083ed0c92009c02f8ac280bb014c00e80a707fa028401983ed0df6009c04b8b5f17fe175402e85b5054a02cc4c940978b6a056404b8145023a0ed41d680eb161210cc5cc409797fe17540ac8097209213e40ff85910bbe14fc398867f159a499456240978a12067c37d8096804f009c877401d80662ffc2ea80810ad616dc1c8869520c2400c0f3801d0de9028601985d50102014c1f68bff1592258c0378bd316be033451980a11f661b4c21b80a8819b00cc5ff8ac9054a014c1f68b5f1466028481d8fb30b6e0d3c4c6887a8143166c0538159023a0ed41d680eb162210cc5cd4097940626a45628ad300ea025a029c05324d200ca048c0cf133901be524803280a7)))) (q (q (q (ReplayFast.packedGroup 6 0x2b22061c0a70066002c47989a9150e030c06b86b70d921b3c61485450a8107260199166838b0fd403c40d580162acc056c21f140500ee20687150372155c27e85af0b7a05648748181063e1e343c791b30f021954401877d24c21bcc05681a3007611ec06a87631fc214443138452838707e40c889c50f8e053437e41b182be06c20e0c15f06b906f63e983ba836b179c88241ad82de02fa0cbc16f0da214847f8811080172cfc0054131963204c20b5c0331632000c03c83f313a905a62e68af6801705a436d800a8263010c03c410989a21de2021c143008503160988baa8017002c084816b02ae031420b8197074a1f6c03c81b10f0220d42778b9a832f002c084816b063203f61d289d0801704240b58157018a0c64005819723de03f441a8781036201e41ff8d9081fb16bc84d80d909ba03f40d4c73b17b5065e0848157082e373c2ed87db00f206c43c08835075e0364584400b8b9a26dc00585cd136e373c4ec80a706ba277a0b5c0c5082e042418c81690b5e272c0bc8925035a407441a8781100e195406b87db22aa1adc03c83ed0a22032c05381d3024a1b342c48b7d0a8a3f04257400b8a0215bc00540c582120c640b480c5036a065c0b581a9074a2e4a0dac5cd136e0e944e885db075e26ea062c42102120c640b489cb16e606e40d6901d106a1e0421d83ed018906b627284dd16ea22045bf41a993e20e9426884e5127a24ec0aa8b98832f0ecc0ab8563177606e450a8bd282d7055c0d28dcf014e065c0b58bac832f158c0c9d08123a1048e6e58b74821305a436d8193082e0c640b485cd1186264c0d48a4b1172065c3ed85010ade002c07989931442105c0e185cb00f2032c0728125245206b412980d703621c3c3668785206202d42a2876d01d61a8c0918109202201c427d851521a106b62b7922901ae232409280790ade035c38786cd2062151414f83eb201218141ab87291c2d002e20b85cb03321bbc6e791ef001506a618c899302d228840c98417014e057c0d681a903630fd431441ad8f0220d40cb878a83531f6c03c419789a213740f48a368327064c0b486da832728ac0c9819714960c641f881b91326289c83c87df0f0e30e45194197832e05a446181a58332107428085cb0ade1bbc5958dcf073e10c432341979456064c05383190372057c2ab8993142a28ca0c9c169144106361fa800282f349445c5416b89ca4204614415389ee049438886aa819f054c06740fd81fa2f2a0b4c4210259058e2848740815f0b1405741498066352a0a3c03311cd01ee22f807a819f06f406741458b6e1eaa0a1c0330d7104fe0198d18827b00cc667413980660b9209bc595073104ce00e8442825b00cc21d41258dd21a2a08fc03306f50446019837e820b00cc1bc410380660dda07fc033080903ce30982d4819b00cc46040bf8066324205dc0330ec902d634e86d6816700cc27840af91aa0ca2050c0330389027e0198b90811b151c2a44075a326115202bc03304560dfc02582e280a700cc6c8404387e6000a01ec56709861dfc3c1877d103213f40ac86f3103e11dc0d14033803a00cc01e8beb07fa100c5dc80791522014c4f3804300ae07bc568808d003a00f4021805703de2b4421b8403152201e41fe8bb9037200cc5f583ed01762f9c371806d0efe0282036c40d0e2a3f1c3ec887d03be02743f7872a80af007401e8a9107fa2ee41f68a4300ae2e9405983ad17cd015e029801d0086080421b803d08062a4403c89e701960ff45dc81b900662fac38a805711022f645e880e5114a1c5c26b877f0b7e047c25d405780a60074021803d148610dc20189e7152201e41fe8bb9178e01d45e880bf06162c8c7e18245013d010e00e803d0806014c4f3803317d60ff45dc8a9100f225ec4bb806d1486010c5688057011b2e9445280ae80af00f400e83fd177200cc5f5897712f6100c03c805300da290c0218ad1081a279c20d819101fe3bb4122830b1645010e210818d008607040b580b500ad01b600e803d08062a4403c83fd177200cc5f58df5019a2b42029c01d007a2a441fe8bb9080601e40198beb06322b4402981f9019a290a029c03d003a0ff45dc803317d6100c18c8ad1081a2a440dc871500f217041f680f31486044427a8be7178e1b8c2b28053174a01b40c49131070e2f643c6878f08ce1e04046877080a7007401e80f314860ff45dc803317d60c64568840d08363bb40828ecb00a609a459140f3807a00741fe8bb900662fac201831915a22a4403c80cda1d21e343c080a18e2e2f42046c57f05ba322a01ec033007a023456a83fd08062ef403c8a950b5e03344f686c50efe1e047e3883521ea21145d58bcb1b9e0282066c033007a023456a8a9507fa2ef420183ed02062fb42b080f3149607e42e88bab00da06242048bdd0dbe22340a784d9019903ce019803d02062fb42b08a9507fa2ef40dc840300f20fb407981c70de103ce21b80f317ba0edc5ea4103806600f454a83fd177a0fb408880b3149503f64408bdc811b00f401983fd08062ef403c8a950b5e0c644f686c50f0220d404680a197da15848828bd4811b00cc01e8a95063227b42d783fd177a100c03c86c50f0220d44228bcb07da15e46e580b301ae154c525837303de06b201ec08d006600741fe840300f2040c01e89bd15ea03f40db85af003a) (ReplayFast.packedGroup 6 0x138c148403d830a033a00dc01b02c1009e0e28002801b00f420a80a70aae009c0af800d00160cf406180d5036e28548b791cf17a5035687c8c290ede137466f86931599030e01e8027014e155c06181b701aa4552061c03d014e009c0068557001610543ed807903621e0441a9105159100f6013833d0db6029c0068027007a057c2ab81690372474450a86bd17a500f60538557004e057c006803d036e28545d78557032500f6053802702be00342ab800b158206e450a8ac8804f003400585af007a009c0618ab3036e03d45b5915b082a2e3489891550fb61e341f6917d00f103d6215909502f1030e8b48027807a0034053800b0b5e009c5b98ab303721b6c49389250aae05e45c6840d0b022dfc01b8b7509ca05f40c48644806f13a40aa4027801a029c2ab84fd0b5e00cc01b81b7039210ec2038423004e2ef45c9837d23ca138c5d74027814e003401b803d006610ec20384230392155c2e6804300f2009c0628189111a138c3da8bd280d306a45ee4027814e0034019843b080e03d40db85af004e01a484184d109d205f40c48b9e804f155c42284e5106a05f432a8189004e24f4094406992b2255c094406597921cec5e54037807a002c01b82cf11e623d4094876e807b003408680a70aae002c2d785cd04020194091803d1442030c80e806907da1272091c065036e003405385570246058c0ac8a1516f901a60ac8069022e04720b1c123144104c603c804316e5048e01980650b9a002c006810d0402029c21e8407163206dc03c80cb008628ac29d8e8c818720dc3be88350f0220cc7e381b702b2060485c91b524c101960058ab3007b003401dc0330b9a002c08686c2806f002c2e6807900862b02006c03b006e00342e6915b136d00ee01e800d15ae00dc01d80a70aae272c0af89ed00ca425409189d080cb27b42e6800b0402264c2988063881e071c4e8403d806e002c4d44037801a029c01e803700c6030c03281f90c6e456c0db85570e42031443b818907da46e44e44065814e003401e803700c6030c0db8131085610640328ba90766289a098cbed0766230a061c15f0aae1c8c06188c303f218dc0628123881e06244e483550dbd030e298840722de1c8c39d800b0a62461406285cd00d20ebc038913d1359018e01b800d00161dbc32c803d001600dc006876f0856018c1d28212806f029c01e815f001a2b5c061803702462eac0c483a514962a1c0d583ed080e1b7a091c0c3014e00f437d80370e7a221c3f5800d15ae00ec1de83810386292c2088530806f030c0db80a7007a00342ab81230282057c2ab91a7006e04c42078fea82630fb451383550ad900de8d384ff0dbe1e0c3c0840f0efa206441a893b006e1e2a091c0a7082610ec06ac3ed210221da061c03d001a002c0618ab90282002c1d28a028187029c01e800b1b9e0702055c41320f6035c3558d150c5a0cc2032c0a722de155c43b83a502c500f6006915b007a00ec5c6403d801a00ec053803d0282288201ec72302f2002c55985bd007a2dac05583ed03a900f60c081b70826373c5ba843b07da1944393803c80c7002c55c403ba2d2003201bc4d10aae24f4513815502b21bcc5cc847b0345009e108820b0165003601386db004e003401b89d5006604f45438bbb14560eb45c94027801a05a401d800d004e275405385bd16e6057c5de806314562a1c0e181ab07da2e4c203883880c706dc0c08531081e1c9c5c991671b9e0fb401e8bac807700340b48037814e003401389d500662a1c0ea8a2a804f002c560400d806e00ec03280a70db606e42ab84fd001616bc2e685bd02f226dc0af83f123a23eec8e780030e421dfc3c187810f12260c4bf80ff0e2a103403187d9103220d42c580db07c60f2c36f80270a1e1e2c2508bc90636197c0588187096a114400640378076019400580c3006e287c06a8205156503560058ad2807700cc0f5803b00ca17344db85cd03f204c201dc0d500ca029c091803a82d708040984123806607aa01dc5cd0086230c01d8bed00661c042b640d58066019400580d502462a1c4d44123801604f456980971405035603280c380161dba032d0eb00c9022e9108fb90aa9019609180d50186029c2ab816b0326155c27e85cd0086272c4928079150e06ac1f6840700ca1c545b58189033a0df44468465096e21445bf406583f224a45b681890dbe22340a784d101163f3c0c5806482d7029c2ab913b03861adc8e889ca8247035406180a702d60c442038037143e1a3434986eb0246057c1f891a70dbd048e2038a2116fe0c7c26c812282d7029c06180d50b9a05ac00183f107e6288401d8b8c82d7155c1f6819314420e2c5c640d58186029c06a90eb00662a1c0dc855709fa16bc2e685bd212a26bc02189d100f243d40c488df13da1e34446871506fa200c2688465096612448c489e281ab43ac06a412f825e2e6206ac5cd0016030c05381c901aa17340198557025a101c02191a7225e22343c6816b039a292c0ead0810ad907360dc855709fa16bc2de871500760df440184650966214451b416b944e00ec5d540d5840205aa061c0a7018643ac06a800b0aae07340dc84fd0b5e16f456a8ab315721c540af83f120f21f743ef88190f0e208c28781d509462b220e6c1c7227607e435b91d11349035606a8dcf00162acc0e0cac50382)) (q (ReplayFast.packedGroup 6 0x2e945dc8beb20f21f7c3c99131167e2b4205bc0b703f6017453c8a9514fe016c59f840b0dce236c46c8a5521ea1e5408388850b4a408a05bc1fb00ba26f401680b71711017643c805c816f07c401680a280bb028c02e81f11711028e53c8a93074e29c204fca71001a2e2203dd03b00f605c42db9041199901ee2db856b14ea089c03d8a9c80af15d4914879f0442040c0a3832d0042004c0148615052e038409f404584420a2402b8045049d00fe1108147013e00840099013007d025603487fe80fb00745274041833210741cd8dcf034a010406b40698dd22cf42d292450d46089417d827e80bb02fc01640419fbe204c0098cc6802b0054020801b803a459a00ac01b012a29744dd8af3008200740fe81f708762834552840703060eb459380151622029c0ac8a168083006c52e8b23004707ec01640159422007400a80c500d1006e00d801d22ce025400d81f7003a010421d840700460174053807d07522ae203ec1811d1a0ea43c789d10efa01cc03e405d8036007421d81fb012a034c0fe85c50ad616dc82081d1014602dc33d86790486344c31980b907b9008e00d801d087607ec04a81f701a6101c0fe85cd008228ac5138a03132622ec45b8a4b037243d40c485c30e2a1b9c3c6878f0f221e543c0876d00ba029c27e85b3004600f4064858b148e1cfc5088889146628c424a8077099a03bc3a4405da07613b4519852d146d006e020809500360804005805d083a237c521809d875e2e2202ec041012a006c100800b1486017421088de80bb02745d2404f87fe45e200dc041012a03c4396805d039200b402784370035017602080f10e5a034c04a81c9005a2fac5f386e303de2b4402e81b9136e00ec027843700db01b43bf821681e3034c04a81ef008207ec0168bb912ee2e944bd8beb15a243d43c6904720f22e2409481fb008200b45d283ab17cd037606b863300fe149a069c2cf0db50106020801d22ce025402081fd01a503162ba9229141204943884041818a0254020803307fe10dc53880cf0036036e1d789f681a727dc1d48a78819f29c41d18a788083459c21d809500ce0314067843b080e005446d809503de15f420a8a9514aa29fc53c805b0dce43d43ca88850e5619fc02086a2819f025406281eb006610dc18840c5812a030c4de801d03fa459c4fb83b5075229da061c1eb00661b6a05fc3ff1969006e2be8191071e44ec6e7801a814327dc0ca8a70813b0e945c440958266025422183ff011d025609981c7012a110c01983ff005a2e941d18b88812b29e458c83a314e1023e591802d14b902261d88b6881072b440068a5480df00b40274069828a02da011d1310f2a1e340ce85c109fa16cc2ad837d0b16119425c8491052a28da00ac023002a038468d405f974a2e241d28a4280bb46745db404f800600ee5dc83f1171100de01b816f017e15c4193904f010641fc08182270142163201bc16f0ae21b440cb8037220e154c7ec40378222047c1b4926c805b002c016802715a623d4479800d0e7600e456a402d804e0034016803b006e013c39d805d17560e9c5c64037807600dc0dc871b00be158439d8b8d17aa0fc403481b513d901a601d871b006e16bc02f873b17aa15840168027001a033c069878100ca20d4814405f80761c6c01b81b9004e17345e98b8b17da0fc4206805f136e30e43bf87811f8e20d4897852b2209017e013803b17162f4c0168037001a16bc06981f9179241442af84df029e05fc2e7403b805a00dc013800d0b9a00cc0e48043150e01e446f84070076158439d805d018a2f5406189ec807700b42e68037008601e446f840700662a1c0e481b9004e16bc2de8bd3175227ac87a818909c61e5412f888d23ca2f242928529093e2f6c77d84e908da2fb438587150e1900b601b8027005a1b6c005817911860fc41d9814a805b00dc00585cd02d600ec0e491a7005a15840198027001a10ec203825f111a135402f889d00dd017e032920f00d100ee016873b001a258c4b2803917a900b601b802717a6291c2b18181005a2ea4204825f111a00ec5e484d513d6483c5ed402d804e291c5e98033006e002c2e6802d040227ac65d84e317da103418f402d804e291c0c0856317a626044c28037001a173409e8bed081a010c12f888d00f2019426884d508de2f6c344802c809f00dc0dc802717a62ea45c5840921ea06241f8825f0f1a2f243c08717187201e406d89ea806f009c5dd89491296003439d8039177900b667580fb009e066c82d808f08b2037438e4027801a009c3a28174804f0034005802715822ef45d7812317260624207825f175a3f9c5b980f1074a275451581f9012a440c6e5401b9ff23f7c00d81ae804f00342b785cd0372048c0448fe7004e48a40168bd5130e26245c68bab07e2102487a81890f1a097c3c08bcb1872054c4f6402d801a15bc91482a5024a1c540af83f1005a24f449d8711013a00dc0a986a3173e017c4e8409d97361c5420681b90b5e04bc5cc852b0a5e14d40c384df0b9e20cc41a8fc70fb221f491f878103be02743958c3901ed057e492892716d61c44555819c82633f9c0064089824600342b7800b0b9a2b5447988f515723f9c0929229004e2acc3888aab0111048e360800c81eb060438140d586863b1a013c0ff004e04c2067c1f910de414421a8b8c8187) (ReplayFast.packedGroup 6 0x1bb461f8989066e249c0c4840f1bf20fd41a186de80d3361c040406583de020431c81fd007602042e38ad900ca111c290897b001a236a032c5fd002a182c33e8079002e08dc032843711b60cac192893d1312005c0148025003e103c61f4065849a01e201dc017004a038201bc2d90bd1009e56b802680471a94338401b807600b421585cd003601b401b8023136d00de01d802d001a005400d8037085601b40bc800b0ede06dc2d78079019614743c08835108a01a40328099227901a608681790ae2005403c85cd045e01a44d6406da12a006a034c21506160394705401b807600b4209842b001a10ec019801b0d82017a017c02f03a5017e2e681791186015e1d789ac8037173401d800b005a104c21d803307da10ac2d7800d08820804360876f02f2230c0ab811d076603ac4c2801b1a0900ee00a85cd007601a4036843b088200cc07f871b137a1bbc083805f00ae0802036c5cd083e26f46e7907b01ae2a0c2b786b7014e022c54440698836173403489f7087600cc38d80b680d329741d7812d14e100ee2e68d6703e6267401d8dcf150613940f789f7083a10ec83d80d7006615bc35b8a7102b6029a02fd07b01ae15bc4098d1480af104c220907b0ade0a1409d80aa805f03443db84fe804707e431b401ba47a3f0c14e832f010e44f200ac01b025a106c011801500d2006c02b812d00662a1c5218ba5075200bc5914057803600cc8b3802300d2005400d8be7174a03b41d68a4280772d644de4023803604b401184150059008e00d803322ce006c00a8023025a00cc54389f714f200bc1d48a5c8037015c0348b8900ae01a400d806d15a1006e02b80691522006c02f807701ae01ec83d872d0d6e290c2b7803b017901de02f805700d200545f383b30ba2290a02fc05700d2006c5d2807700be01ee24c801480ef015c03483a717cd015e03b806900ae29c404f8a21005a0ffc65a8b8d00f61cb45b5407b80162acc49289270e76103c5c5831f01ae180c092810880af01dc0fd802d14fe034c54a807b00ae27dc52a81bb081a1cec54980d720f61adc2b78c13014d01ee0fd802d00ee06544fb4077802a01dc016801b03f2024c881810700d226f46b8801480ef01dc00a401b80d201ec5c4807b00d22c8c00d807b00d20ebc521401b8036005403d806903f215f40e39229010a2c8c12a80dc80f707ec016807b0107297406d8a7080f700540fd802d03f2071c0678a5c803701a4011801b14162f9a036c3190029006e0118069002a07e422090670836006c0474023804601b203bc3ff150d01b603480d3137901a600a805d83fe04ca02bca630029014e0db90ed1d19013e03b8a18808b1c147ba4041948a002c4fc403f933e00344f4402f81ae088436486bf167a09fc35182f9049219e433b9092803702245c383a31745005601f80151382005401f80410035005601f801b002a00bc46f87ff00d200f68b58080805f00bc036801a805f00fc37d802f002a006c110833d04ae067c1ef857d032e029c00684fd0b6601f45d28bc713ce25d44bc81fb0ab22ee40dc8b1911be1e7c91481ef080e020c2e1909d0f1a1e3c3c090470caa00f406480b3062e01145f5871506fa200c1e68469016206f2022c97b12ee1bac54d902d0e12049c80d869917b100fe00d803322ce013c00d803f03ee2c6201fc1fb00a6013c01780150036088401988df00f6029c01f804506da1adc02b89eb15a6372452340578b6600cc2ad80b3102a3f1c02b856d012d015e5158a0321ea289a029c01b00a6013e02781c90035013e00d806d005e005400d82211632237c0f7840703f600b45dc8be7174a2b44372818921ea1e343c786550fa2015c0b7804f0205015e3728221014e16cc2ad80b3009f0c5c1c682390d0100be00d801511b207ec017805d009e053c4e08056809f00bc02e813303fa27dc0fb8a5503f629fc00d88df080e165c3c7877d03022674607804e80bb00bc00d805d00834254020405d952200bc0fd899d0036005453c805d00db2c6403388de80bb29fc11083df032e2a0c05384e51632237c0f7840715da2952017c01b0066459c5498a79005e016e1d689f6805f01f4017405383fa2c62020cb1900a60802017c01b00661daa00dc015005e007400d843b0082249c04a4041805e006c4e0802f026607dc0fe80ad005e007421d8407026607f402d81b7234e01740ee878d0082055c50b81008083411c017801b026607f402d81fb144e28ac83c8a491495006e017801b0082016c017806d144203e45b5406d80da007422181f715720e9c569406d803a469c02e843b080e01b40ab8a1707662f4a036c207144d017607e899280b700bc538807d13ee016c1d289c114f1016e017801d22ce028a027ca111505010603e802f802a013c02e806d014200bc5488b8913ce2ee45f58a430082373c5e3805b0bb62b4202dd0e91f5203d2020c02f171201b452183b317cd00be050806d00ba013c00a802d133a2a545388a7f13ee016c05c86ef005e010452a402f8ac610340dd90e903021e343c790470efa373c0178db68173017401680a1137901b602e804f014202e44f39095152200ec8a48ad1177206e45f58be70dc6106c03640b9805a02de84a89bc81431c6c027405d8e5a013e02e804f00be00b4050404f87fe013c361405d80ba07ec05b802d1712))) (q (q (ReplayFast.packedGroup 6 0x47c02380930b4603ac0a9922b0d62000404480551b1a2fcc0608156811301e47564055800200cc0a9922b102600e437d809301f2095c07e804701e6047c01780db050601e404580891d763afc08d82ef00aa399a000c0db01f200cc07980930072054c409922b005e0d0c07d815503421bec12b811f00f2022c7c38f85023600020aac0791ed903ee0a9881301fa011c07d8db282a700e401980f301b62b6c2c981530ade024c07e8047023e03e4017828320f6033c0aa808881f703ac01986350b46024c07e8047023e204c9158dbd180635e435882ab1b5a030606081530b4d03ae2c780fb00f203aa0abcd89055635ba090c02b06720022075c58f0c6a036c01980f301d6024c07e8047023e03e4017808902aa0a0a01cc0930066047c07c80fd01b61be436c89cd01ee0044017801d041602240768fc30072022c09083a71361048609086250eed0486017801d0241022e0458dec8127055c31a867301b600bc019811f0126033c37c86c12465055e07e804701f20a0c339815482430484036415585e21a8a09bc6ab026e1a8a0a9c153029d00ae19c802a82a700742c88143086e03dc16b85b907d61b04067414f8936050a0a5c01d2376050a090c3a5136102b60568120828f0af405641458d9601fc0d7400188fa0002090ce0d068a386208cc2751b41044e08c81131aed045e08b8144800f376c090800681d71acc92640d984ee0c2203dc6670fc500be00e802f00662e22017c06522b6006c0198b6b00662e340a78147029606dc2d78015006601ec05c83ed22621e343c0802e80f700cc538807b0066272c0a78147036e16bc0c4801500660fb406581d30efe1e047e388352262076c89c80d901d62e042ec8b7680f7006c03d414f8066002c538414b806629c20a3c0331565051619c8ddb021e38ea0a0c46b1f060ae4721413f87e62ee2014c2a50051025e152809680f30a943a34015802a01e2002c2a5000904f6152858c82730a948ef412f854a489a096c2a5219904a6152821c824f0a942824123854a150a073c2a501cd047e1528374823b0a9422b4109854a12fa081c2a5077d0406152881681ff0a944c640fd854a49d207dc2a505d503e6152890a81ef0a9409c40f5854a4082079c2a5205d03c6152823081df0a948a340ed854a23c2072c2a51729038e1528cfa81c30a946ae40df854a438206ec2a52391036e1528bfc81ab0a9481540d3854a2cba067c2a5201102c61528236813b0a941194043877a010a042c0851c660aa4711408585820ad47a3407780ee018603082c1055235d203bc08505820ad403b40858bae0aa40d08de080ef068474f40759c7a0ad47a740619aee0ad46d5405f80be018416082c31cc239942858dec80c3018416688ac80bf310c13282c51d6a3e342858f948063017c00a80790062005403c805f00ee0a3202fc3d100be027403a8077a422110203ac3d307a200cc00a807900ee01d404282cb057e2dac19283831c65021600a8079006601dc0408085070601ea042c0851cb501ee0198b6a80ef17bc1a180771c2a3cbc1c1807a80ef01dc5b5409d8036034a041c6c70d9a02d2036c8c31485017e00a8079017200cc067859900be020a034c9f7075e297202fc3ed003a00cc00a80790172033c8ad8599013a02c40f9805f22822294006856f245248440348ab309fe1e0441a806d09a21aaa036d01d0b9e157c50c406987a60f5c1e88033002a01e4036806880bf02e402f40b18172005403c80330162033a069c5990139033e146902b068d027604e805d16450276019805d0172290c02e809c802f005c0aa4039802e00e205ac0170169033600b81b28193005c12940a9802e02a2062c0170ef102fe00b8614817b2f5402e873b17a102e60fc801500f205040a18442816f0f441e7835081670aa46cc40b187a21102057c0150cf902ae055835701a902ae74583411d09029601980cd0e9a39e2050c48d06b602aa014c02700520d6c1ac8f99014a028474a40ad86820d6472440a38bda0f141a08343014502ae2538400814b3e6419b8ea500260d6467d8e9281473a4c050c2ab1bbd027e04c82ad05720962049c09301320d0c0578e9e8133123c711409388c20ab415c83431c65022604983430111025e01982a2810f021c1ad83431f11025604983451f0639941558f6881273db472382ab1ead022e1a18e468113118475140879d820d147584085857a3df2040c5ef1eda0af4723407b94de03445b2407787063c6c162832480d3005c012801500f201a41f285ef068617c421c8177024a1b3439a407587a601b6036823d00ea01dc165873880ef0d047b64075857a0fea036c393078901a665488cb1841019600a80fe807b17cc130403b802a01e40f0902b005317ac2f6402780ea46847904025924a2cf401283a31201009601280a5002a24ec20980fe804b005403c860d041e082c2ff867d056d007e00b820f22e9005e01e80150c1e009c2fe8081002e112c30580290c261124012801f130a2a7c8a7817b01c619f466f87e90075009e224808110a2005400b802501be01e401380810c1617f434b80f3098e13b4100816511e204b433e82370b0500ee00a8079002e17f4174828d006608da013c06500d2005403c8065007602042e38ad9002e183c0148025003e236c4bd88a1127a003400580270196) (ReplayFast.packedGroup 6 0xec0218437002200840ff80250c6202a44de4043806e00ec027802103fe02e40248631015e19840214021807602e40088025009e00dc00a800500f2001c010803500d2014606b82850276031201ac00101ad00860ff80b9002a01240048109000601dc4fb4011801e013c01d8037002a00cc0248011004202e40ff803500a2000c4fb86a90276035c06d807680a300d401d800f002200840ff80b9008726f490b8a9300b629e201ac03b006e013c0078015006600840ff80d1006a00540218bd3175e32d405e40358066012400a800305820ad40e58e9f01b6035a010c0450029004601b804f0066012431880110029003e00a8051001e004633087e2801f008400a8051002200cc05880470026003c0008079045a00bc0278037006a44f419b40358142100400cc3431c9100468b38015006e013c029803b0042003c12b843b00aa00d43548019002218ec02f8061008e47fc09d80e300ae0cf430e864d109a1f541dd819f00cd017e00a807100be021419f806d0a3e036c03b83bb0fae20bc329847308fa3fc402b406d867e186c1a686af072a212202fc015019e147c1a68355109a001c3ea836900ee0eea01ac6a90056173402a8037009e0054029800f04ae008427980111fe218ec02b861d0069015e2e482a91c51014e0298e2e806b00d43264055806e013c00a800f04ae008472980030b9a00ac35484f300223fc4725861d1f9a00d6426882d0e7d004671580351c9d003e028801500421f8c32b809d0022003c06e8005027a013c01d803700aa38bc7108d7504e6072412a8303060a386c210841508c6017c0474055806e00ec0278021002a014404e813d000a037401987e30cae004c008800f00f20a2c00a805306060c14210841b082a0cec02a80571c6a35ec001846300bf07fc806405780c2021413183c303c9015670e82a91c3d014e72082a91ca5009e1e386ba804300dc01d804f00a2012400a800500f21f8c01380c1004200cc36e856f0cc2012421b80418e1e1bbc8ea4021809200cc36e856f0df619840128437015200543028143005e0074064828520f61c3c09d854b016a014c05191ed0042010470583571bc5010600a80411c5e0a9c70b40418e5201040f78c9d09621a0c42f882d0e7901061008041074a2e9c0058a7a80a7069c0a580a4804f014400a803b006e013c02487e30cc200cc01284370152181403c8143005e007401380ad00520d6438083d5003630846118e1720221ca42dc86c117d1014631686310bf6013c01d8037002a0124013801d006600bc0a1835b015a00a41ac827908560cbc7058ddf02e6014a022c04507ee2a22027c051002a00ec0fe86670fc618b43178b1b0c62007421d804f23b6022a028c667006e00540288055005e0b5c0a183d30fc618c413c887b0eee02b202ac667002a1dcc00a866701ea10ec20d8015006e000c3118355000e04141ed80790291014633380af00a2199c13c80ae80a300ec01b862d0c62005402a81430876108c176805080ab455400a802f07a609840a3915b00a20bc4354813b00a70a1406c89ac80a309fc29389ac8077110c0a78014806f005401b927b026a00ec2214037802a00ec01b80510cc2110c07f86a8809702f45e94037802a49ec05c81230076039c063805d000a01e401b8443050a10ec00181f3080e01548b38255011a098c5068a5d034222940298aa4806f199c01b80bf009618b4027405580aa0aec0598d9a807700cc8c38015005e050c93d80b901aa00ec1e982d703c100ee019801524f602e406a8127028601e48c3802f00be00ec45f8337088204ac682801524f601e40a1802f006602e406a918700be22fc220812b000a015c13c80b480af00540a18079024e00cc93d80b9005e461c02f803b066e10ac00e805700d9017e00a8079028649ec01980b901aa461c01780930c5a198c33080e90c8249342c9805f07d610dc055405f802a01e493d862d028600141e78441025602d2027c1111166001a022c3f7012100ae09981ff002a49ec00e8019005607fc00a927b008a18c4316887a808b00ac03d80148033011400c82c10e0a01d2022c0450e0e0aac3828f5e803300643828035855238f2015c01d087607fc00a927b022a0ba200cc7051c55001e075809700de0054076810d005e07f40fb927b000e1ebc024867322d60bcc00c8035005613cc1428073009e295a00cc08b00220064809809a8057025c01780ed021a005493d800700920bcc015400781da0434037801524f6025c0fb81fd005e04a40bb805f01c6003c00880470116001c08584ed0a0e01dc5104007812e00bc076806f00be005407180110116011c33981fd025205dc086927b03ee001c01a84ed00ee28744fe8a1b02a227ca045c6670115017e0fe8015025205dc05380f3021a49ec174805f0c6a03941798011008e001c04585d30c124932027c01501da0434065804f03d901ce709830b00e6382c1388d7680e70b1c736810f1b35013e00a80ed061635dc039804e81db272c02e806f805e29c48aa806e81d700bc22140e989ee1aa2070c4271a09036606c8118812f00bc21d4059812e0162060c0f70029024e07a8014811703b400a4089835a009202ac2af1b35002617480e12329001e00380090242044c6c1402b800e03a4089802b1b05001e08b80068003036c31a803301fa)) (q (ReplayFast.packedGroup 5 0xcc8c39210800f001c019800d0afa00a406b8191028a019400a83d3001f02e4007400d8172035c0148033000e47b40098cf7066a0f4c00a8103001300140df40078172019401f857d2452035c01480330b5a1054003825500d6063c0d780830989001e03284150b5a00cc06b8029002a03c401f815d10f215f491480250012063c0d780070d8e1b342ce829f017d002603285ad007e21e4004803301ae00a400a80f1007600ba004c4150066035c014801501e205742be9229004a001c36386cd02ce05b405a801f0b39001e00a802f00660e740968009000e29741858215006a366a004c0a7002a00bc00e800d001206c4065877f004e3f1c5518b2522622bc201fc0650066035c014807f005e010400a803ba4f6001401b4009801200fa014c0d7007615f40178033020e41ec2a986e9039e005400080291cf216640df834702060d0c19b8eb28077019401d8041834e126a01dc0d7050a036c00a403584c63c12015c035010d002e000802f002200ac0054019812a027c00c8345058a050201ac035055a1232015c3d300b1008e01783e507a6008a008c08700220b1401a400b800200bc005802a806f00dc1e240118022100201bc0371a1a17bc1628343189900de15f8341010100d624b835b06863dba015c14106b6118474f4019812a09641568489013100461ad801880170004017800b00221184156835b1cc90046000800b005e11ac1ad8de0801700bc15582c5067a3da41ad8ea3025e17ec7b38c6b068a3d5c7cc814d112244ec05c8776800f267c391800b000e00444db400b8012264a003c00b000e00ac0fb80ea8057001c00589cb13523f9c4ce89e502b215740db8015008a21845089196800f002c4ce80070262279a005c02b001600ac00e89a903ee110a005c99d1352002c4f3402b8056002400a8035133a22941fa8063248500d619e801d1f6627940bb927b133a011491c402b80120764100801d002a459c002927b003a0cf400a843b0f5e101c09483a513ca14c44cc400f800a49ec0df40098012003c014c1250112035c366854500430014351400f80122fbc0074011805627aa007c723136d0026004807d13cd0026006899c800b003c00a80450022003c027803b006e005405c81ff0042034400280490c6202c402380150012000c0c680771435001600780150042034401d8011004a10dc0028631006a02a40254005802a00ec03c8005086e0044012804f0052024c0608e790cc201442b780408053005401b804f007601e4017800f004203440ff80110052006c5e84021807607fc008804f006e00540108079237a001c021814300a600a421589bc80a7) (ReplayFast.packedGroup 4 0x402e800b0026001408a80068003000c000915480070004001800d001229fa006c001000600541f983ef14e22a4446c801b14f2002c06189bd01ae1b443648a8f001a20cc3c584d1002e1aa40628a830d1e1364545400d952a1b9c38a840710fa1cac33f80208017000421d4009802a00b409f400785d20006002801500120004003802f001e002c0158033001203bc2fd804d0176001c006811d01be040c0708336801b00240068065079e1102007c0330012003c16d80b901a9003e004800101a617ec0808033000e00bc00c814d1f323f5c22081732279002600a80650012001c00740098022002401980d48023001401780b70882002400e802903e649ea004c009000f007c00280310002009c008800700660094017806507a60f441eb8023006e05dc28081250a2e15bc3669229019900c606b8010804f009c1e88064805300c410040278882484493d401180ca00bc01983d307ae0f6400886d900721404013803707ca145c2d3829d026d009e0088039006249ea008c027006600541e983d1005e1104014801102721a8c35582f7006a00ec1789222807700744488fa3040100d609d82f1050500a600682d0804f0f4c01781e1047a00f200fc32100c9004e93d8014801b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29794 : (runProg 6 (evenMask 217) (s29794,get4 s29794 0) p29794).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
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
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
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
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 30] [40] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 30] [40] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  intro h16 h28 h62 h64 h78 h87 h88 h92 h96 h102 h116 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s29794 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3654,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z825 u78 78),Z4934,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1550,Z5986,Z1550,Z1550⟩,⟨(R u113 Z2511 113),(R (R Z6927 u16 16) u116 116),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z166,Z3882,Z166,Z166⟩,⟨(R (R Z1038 u88 88) u116 116),(R (R Z5157 u78 78) u102 102),(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨Z1858,(R Z6234 u16 16),Z1858,Z1858⟩,⟨(R (R Z2810 u23 23) u56 56),Z7141,(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨Z335,(R (R Z4306 u62 62) u126 126),Z335,Z335⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z5382 u102 102),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6438,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u64 (R u28 Z3065 28) 64),(R Z7377 u16 16),(R u64 (R u28 Z3065 28) 64),(R u64 (R u28 Z3065 28) 64)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4722 u62 62) u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1360,Z5637,Z1360,Z1360⟩,⟨(R u45 Z2299 45),(R Z6732 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3452,(R (R Z7680 u88 88) u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3718,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z920,(R (R Z4989 u62 62) u126 126),Z920,Z920⟩,⟨(R u96 (R u87 Z1606 87) 96),Z6042,(R u96 (R u87 Z1606 87) 96),(R u96 (R u87 Z1606 87) 96)⟩,⟨(R u49 Z2527 49),(R Z6959 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z191,(R (R Z4044 u62 62) u126 126),Z191,Z191⟩,⟨Z1088,Z5202,Z1088,Z1088⟩,⟨Z1944,Z6294,Z1944,Z1944⟩,⟨(R (R u120 (R Z2887 u116 116) 120) u128 128),Z7216,(R (R u120 (R Z2887 u116 116) 120) u128 128),(R (R u120 (R Z2887 u116 116) 120) u128 128)⟩⟩,⟨⟨Z372,Z4460,Z372,Z372⟩,⟨Z1276,Z5407,Z1276,Z1276⟩,⟨Z2205,Z6502,Z2205,Z2205⟩,⟨(R Z3153 u126 126),(R Z7432 u88 88),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R u28 Z579 28),Z4768,(R u28 Z579 28),(R u28 Z579 28)⟩,⟨Z1412,(R (R Z5696 u62 62) u126 126),Z1412,Z1412⟩,⟨(R u109 Z2325 109),(R Z6788 u116 116),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3767,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z960,Z5048,Z960,Z960⟩,⟨(R (R u96 (R (R Z1676 u88 88) u92 92) 96) u128 128),Z6088,(R (R u96 (R (R Z1676 u88 88) u92 92) 96) u128 128),(R (R u96 (R (R Z1676 u88 88) u92 92) 96) u128 128)⟩,⟨(R u49 Z2591 49),(R Z6979 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4124 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1109,(R (R Z5266 u62 62) u126 126),Z1109,Z1109⟩,⟨Z2021,Z6334,Z2021,Z2021⟩,⟨Z2970,Z7288,Z2970,Z2970⟩⟩,⟨⟨(R Z403 u88 88),Z4520,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u28 Z1309 28),(R Z5456 u102 102),(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨(R u107 Z2230 107),Z6590,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3317,(R Z7534 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u109 Z659 109),Z4801,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1468,(R (R Z5800 u62 62) u126 126),Z1468,Z1468⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6851 u116 116),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3548⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3823,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z996,(R Z5090 u78 78),Z996,Z996⟩,⟨Z1781,Z6160,Z1781,Z1781⟩,⟨(R u113 Z2708 113),Z7018,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4202,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1141,Z5345,Z1141,Z1141⟩,⟨Z2062,Z6390,Z2062,Z2062⟩,⟨Z2999,(R (R Z7327 u16 16) u116 116),Z2999,Z2999⟩⟩,⟨⟨Z480,(R Z4628 u102 102),Z480,Z480⟩,⟨Z1326,(R (R Z5506 u62 62) u126 126),Z1326,Z1326⟩,⟨(R u43 Z2248 43),(R Z6680 u116 116),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3373,Z7601,Z3373,Z3373⟩⟩,⟨⟨(R Z749 u16 16),(R Z4882 u102 102),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1513,(R (R Z5855 u62 62) u126 126),Z1513,Z1513⟩,⟨(R u49 Z2490 49),Z6904,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3675,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4943,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1584,Z6000,Z1584,Z1584⟩,⟨(R u113 Z2515 113),Z6933,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z175,Z3889,Z175,Z175⟩,⟨(R Z1063 u23 23),(R (R (R (R Z5170 u62 62) u78 78) u102 102) u126 126),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R Z1884 u116 116),(R Z6244 u16 16),(R Z1884 u116 116),(R Z1884 u116 116)⟩,⟨(R u120 Z2816 120),(R (R Z7176 u16 16) u88 88),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u87 Z346 87),Z4359,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R (R u87 Z1199 87) u88 88),(R (R Z5388 u62 62) u126 126),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2155,(R Z6458 u88 88),Z2155,Z2155⟩,⟨(R (R (R Z3100 u92 92) u116 116) u128 128),(R Z7406 u116 116),(R (R (R Z3100 u92 92) u116 116) u128 128),(R (R (R Z3100 u92 92) u116 116) u128 128)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4732 u62 62) u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u28 Z1369 28),(R (R Z5645 u62 62) u126 126),(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R u45 Z2310 45),Z6751,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3458,Z7728,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3735,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z924,Z5009,Z924,Z924⟩,⟨Z1610,Z6052,Z1610,Z1610⟩,⟨(R u49 Z2531 49),Z6964,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4072,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1097,Z5211,Z1097,Z1097⟩,⟨Z1962,(R Z6302 u88 88),Z1962,Z1962⟩,⟨(R (R u120 (R (R Z2891 u88 88) u116 116) 120) u128 128),(R Z7229 u88 88),(R (R u120 (R (R Z2891 u88 88) u116 116) 120) u128 128),(R (R u120 (R (R Z2891 u88 88) u116 116) 120) u128 128)⟩⟩,⟨⟨Z380,Z4468,Z380,Z380⟩,⟨Z1283,(R (R Z5417 u62 62) u126 126),Z1283,Z1283⟩,⟨(R u43 Z2213 43),(R Z6516 u116 116),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u64 Z3220 64),Z7457,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R Z612 u92 92),(R (R Z4782 u62 62) u126 126),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u28 Z1421 28),(R (R Z5705 u62 62) u126 126),(R u28 Z1421 28),(R u28 Z1421 28)⟩,⟨Z2329,(R Z6801 u116 116),Z2329,Z2329⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3794,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z969 87),Z5055,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6114,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2626 u116 116),Z6990,(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨Z258,(R Z4144 u78 78),Z258,Z258⟩,⟨Z1113,(R (R (R Z5290 u62 62) u102 102) u126 126),Z1113,Z1113⟩,⟨Z2044,Z6342,Z2044,Z2044⟩,⟨Z2976,(R Z7298 u16 16),Z2976,Z2976⟩⟩,⟨⟨Z429,(R (R Z4546 u62 62) u126 126),Z429,Z429⟩,⟨Z1313,Z5474,Z1313,Z1313⟩,⟨(R u107 Z2235 107),Z6614,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3321,(R Z7569 u88 88),Z3321,Z3321⟩⟩,⟨⟨(R Z665 u78 78),(R Z4830 u102 102),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1489,(R (R Z5814 u62 62) u126 126),Z1489,Z1489⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6857,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3843,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u28 Z1000 28),(R Z5096 u78 78),(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨(R u43 Z1793 43),Z6184,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2718 113),(R Z7055 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z4220,(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨(R Z1145 u88 88),Z5352,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u120 Z2081 120),Z6406,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u107 Z3028 107),(R (R Z7332 u16 16) u88 88),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z495,(R (R Z4668 u62 62) u126 126),Z495,Z495⟩,⟨Z1341,Z5593,Z1341,Z1341⟩,⟨(R u43 Z2252 43),Z6694,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3392,Z7628,Z3392,Z3392⟩⟩,⟨⟨Z774,Z4897,Z774,Z774⟩,⟨Z1517,Z5867,Z1517,Z1517⟩,⟨(R u49 Z2494 49),Z6909,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3684,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4959,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1594 u23 23) u32 32),(R Z6010 u116 116),(R (R Z1594 u23 23) u32 32),(R (R Z1594 u23 23) u32 32)⟩,⟨(R u113 Z2519 113),Z6938,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z182,Z3984,Z182,Z182⟩,⟨(R Z1068 u23 23),(R (R (R Z5185 u62 62) u78 78) u126 126),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1890,(R Z6252 u16 16),Z1890,Z1890⟩,⟨(R u120 (R u87 Z2820 87) 120),(R Z7182 u16 16),(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩⟩,⟨⟨Z356,Z4428,Z356,Z356⟩,⟨(R (R Z1224 u23 23) u56 56),(R (R (R Z5395 u62 62) u102 102) u126 126),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨Z2178,(R Z6468 u88 88),Z2178,Z2178⟩,⟨(R (R (R Z3104 u92 92) u116 116) u128 128),Z7415,(R (R (R Z3104 u92 92) u116 116) u128 128),(R (R (R Z3104 u92 92) u116 116) u128 128)⟩⟩,⟨⟨(R u107 Z548 107),Z4742,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1398,Z5660,Z1398,Z1398⟩,⟨(R u109 Z2316 109),(R (R Z6767 u16 16) u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3464,(R Z7787 u116 116),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3756,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z931,(R (R Z5027 u62 62) u126 126),Z931,Z931⟩,⟨(R u87 Z1615 87),Z6066,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2555 113),Z6969,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4092 u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1101,Z5240,Z1101,Z1101⟩,⟨Z1996,Z6316,Z1996,Z1996⟩,⟨(R u113 Z2924 113),Z7244,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z386,Z4492,Z386,Z386⟩,⟨Z1293,Z5436,Z1293,Z1293⟩,⟨(R u43 Z2219 43),Z6526,(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R Z3258 u128 128),(R Z7481 u116 116),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z616 u92 92),(R Z4791 u102 102),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u28 Z1428 28),(R Z5731 u102 102),(R u28 Z1428 28),(R u28 Z1428 28)⟩,⟨(R u45 Z2334 45),Z6812,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3800,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z980 87),(R (R Z5065 u78 78) u102 102),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1746,Z6126,Z1746,Z1746⟩,⟨Z2652,Z7005,Z2652,Z2652⟩⟩,⟨⟨Z267,(R Z4166 u78 78),Z267,Z267⟩,⟨Z1127,(R (R Z5305 u62 62) u126 126),Z1127,Z1127⟩,⟨Z2049,Z6358,Z2049,Z2049⟩,⟨Z2988,(R Z7307 u16 16),Z2988,Z2988⟩⟩,⟨⟨Z460,Z4598,Z460,Z460⟩,⟨(R u28 Z1318 28),(R (R (R Z5486 u62 62) u102 102) u126 126),(R u28 Z1318 28),(R u28 Z1318 28)⟩,⟨(R u107 Z2239 107),(R Z6634 u116 116),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3326,(R Z7574 u88 88),Z3326,Z3326⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4847 u62 62) u126 126),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1494,(R (R (R Z5830 u62 62) u102 102) u126 126),Z1494,Z1494⟩,⟨Z2474,Z6871,Z2474,Z2474⟩,Z3575⟩⟩,⟨⟨⟨Z141,Z3849,Z141,Z141⟩,⟨Z1005,(R (R (R Z5125 u62 62) u78 78) u126 126),Z1005,Z1005⟩,⟨Z1833,Z6202,Z1833,Z1833⟩,⟨Z2731,Z7086,Z2731,Z2731⟩⟩,⟨⟨Z307,Z4242,Z307,Z307⟩,⟨(R u87 Z1187 87),Z5358,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u120 Z2085 120),Z6422,(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R u107 Z3037 107),(R (R Z7337 u16 16) u88 88),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z505,(R (R Z4688 u62 62) u126 126),Z505,Z505⟩,⟨Z1351,Z5601,Z1351,Z1351⟩,⟨(R u107 Z2272 107),(R Z6715 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3405,(R Z7653 u88 88),Z3405,Z3405⟩⟩,⟨⟨Z810,(R Z4906 u78 78),Z810,Z810⟩,⟨Z1525,Z5962,Z1525,Z1525⟩,⟨(R u49 Z2500 49),Z6915,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3710,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z905,Z4982,Z905,Z905⟩,⟨(R u96 Z1602 96),Z6022,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u49 Z2523 49),Z6944,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z187,Z4016,Z187,Z187⟩,⟨Z1076,Z5196,Z1076,Z1076⟩,⟨Z1913,(R Z6270 u16 16),Z1913,Z1913⟩,⟨Z2827,Z7193,Z2827,Z2827⟩⟩,⟨⟨Z363,Z4448,Z363,Z363⟩,⟨Z1255,(R (R Z5401 u62 62) u126 126),Z1255,Z1255⟩,⟨Z2201,(R Z6484 u88 88),Z2201,Z2201⟩,⟨(R u109 Z3145 109),(R Z7425 u88 88),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4756 u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1408 u92 92),(R (R Z5678 u62 62) u126 126),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2321 109),Z6780,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3761,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z936,Z5041,Z936,Z936⟩,⟨(R u96 (R (R Z1672 u88 88) u92 92) 96),Z6070,(R u96 (R (R Z1672 u88 88) u92 92) 96),(R u96 (R (R Z1672 u88 88) u92 92) 96)⟩,⟨Z2575,(R Z6975 u88 88),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4114 u62 62) u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1105,(R (R Z5256 u62 62) u126 126),Z1105,Z1105⟩,⟨Z2008,Z6326,Z2008,Z2008⟩,⟨Z2949,Z7272,Z2949,Z2949⟩⟩,⟨⟨Z394,Z4503,Z394,Z394⟩,⟨Z1305,Z5448,Z1305,Z1305⟩,⟨(R u107 Z2226 107),(R Z6582 u116 116),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3263,(R Z7503 u88 88),Z3263,Z3263⟩⟩,⟨⟨(R u45 Z628 45),Z4796,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R u28 Z1435 28) u32 32),(R (R Z5745 u62 62) u126 126),(R (R u28 Z1435 28) u32 32),(R (R u28 Z1435 28) u32 32)⟩,⟨(R (R (R Z2381 u78 78) u102 102) u126 126),(R (R Z6824 u88 88) u116 116),(R (R (R Z2381 u78 78) u102 102) u126 126),(R (R (R Z2381 u78 78) u102 102) u126 126)⟩,Z3525⟩⟩,⟨⟨⟨Z88,Z3816,Z88,Z88⟩,⟨Z990,(R Z5076 u78 78),Z990,Z990⟩,⟨Z1772,Z6148,Z1772,Z1772⟩,⟨(R u49 Z2682 49),Z7010,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z273,(R (R (R Z4182 u62 62) u78 78) u126 126),Z273,Z273⟩,⟨Z1131,Z5321,Z1131,Z1131⟩,⟨Z2054,(R Z6382 u116 116),Z2054,Z2054⟩,⟨(R Z2995 u126 126),(R Z7321 u16 16),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨Z472,(R (R Z4616 u62 62) u126 126),Z472,Z472⟩,⟨(R u28 Z1322 28),Z5494,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u43 Z2244 43),Z6666,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3353,Z7586,Z3353,Z3353⟩⟩,⟨⟨Z724,(R (R Z4874 u62 62) u126 126),Z724,Z724⟩,⟨Z1501,(R (R Z5845 u62 62) u126 126),Z1501,Z1501⟩,⟨Z2483,Z6892,Z2483,Z2483⟩,Z3589⟩⟩,⟨⟨⟨Z161,Z3868,Z161,Z161⟩,⟨(R u28 Z1009 28),(R (R (R Z5136 u62 62) u78 78) u126 126),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1849,(R Z6216 u116 116),Z1849,Z1849⟩,⟨(R u120 Z2764 120),(R Z7112 u88 88),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u87 Z329 87),Z4268,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1191 87),Z5366,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u120 Z2095 120),(R Z6430 u116 116),(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨(R u107 Z3045 107),(R (R Z7341 u16 16) u88 88),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z509,(R (R Z4703 u62 62) u126 126),Z509,Z509⟩,⟨(R Z1355 u92 92),(R Z5626 u102 102),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u107 Z2276 107),Z6720,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3432,(R Z7657 u88 88),Z3432,Z3432⟩⟩,⟨⟨(R u96 Z820 96),(R Z4920 u78 78),(R u96 Z820 96),(R u96 Z820 96)⟩,⟨(R (R Z1541 u32 32) u62 62),Z5974,(R (R Z1541 u32 32) u62 62),(R (R Z1541 u32 32) u62 62)⟩,⟨(R u113 Z2507 113),(R Z6921 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3670,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4935 u62 62) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1556 96),Z5988,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u113 Z2512 113),(R Z6928 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z167,Z3885,Z167,Z167⟩,⟨(R (R (R Z1040 u88 88) u92 92) u116 116),(R (R (R Z5163 u62 62) u78 78) u126 126),(R (R (R Z1040 u88 88) u92 92) u116 116),(R (R (R Z1040 u88 88) u92 92) u116 116)⟩,⟨Z1859,(R Z6236 u16 16),Z1859,Z1859⟩,⟨(R (R Z2811 u23 23) u56 56),Z7142,(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩⟩,⟨⟨(R u87 Z336 87),(R (R Z4308 u62 62) u126 126),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R (R u87 Z1196 87) u88 88),Z5383,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6442,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u28 Z3067 28),Z7398,(R u28 Z3067 28),(R u28 Z3067 28)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4723 u62 62) u126 126),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u28 Z1361 28),Z5640,(R u28 Z1361 28),(R u28 Z1361 28)⟩,⟨(R u45 Z2301 45),(R Z6736 u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3454,(R Z7683 u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3719,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z921,Z4993,Z921,Z921⟩,⟨(R u96 (R u87 Z1607 87) 96),Z6044,(R u96 (R u87 Z1607 87) 96),(R u96 (R u87 Z1607 87) 96)⟩,⟨(R u49 Z2528 49),Z6960,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z192,Z4048,Z192,Z192⟩,⟨Z1093,Z5203,Z1093,Z1093⟩,⟨Z1950,Z6296,Z1950,Z1950⟩,⟨(R (R u120 (R (R Z2888 u88 88) u116 116) 120) u128 128),Z7223,(R (R u120 (R (R Z2888 u88 88) u116 116) 120) u128 128),(R (R u120 (R (R Z2888 u88 88) u116 116) 120) u128 128)⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4461 u62 62) u126 126),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1278,(R (R Z5410 u62 62) u126 126),Z1278,Z1278⟩,⟨Z2206,Z6506,Z2206,Z2206⟩,⟨Z3211,Z7440,Z3211,Z3211⟩⟩,⟨⟨(R Z587 u16 16),Z4769,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u28 Z1415 28),Z5699,(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨(R u109 Z2326 109),(R Z6794 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3769,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z962 u23 23),(R (R Z5049 u62 62) u126 126),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R (R u96 (R (R Z1677 u88 88) u92 92) 96) u128 128),Z6092,(R (R u96 (R (R Z1677 u88 88) u92 92) 96) u128 128),(R (R u96 (R (R Z1677 u88 88) u92 92) 96) u128 128)⟩,⟨(R u113 Z2614 113),(R Z6980 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4138 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1110,Z5282,Z1110,Z1110⟩,⟨Z2025,Z6336,Z2025,Z2025⟩,⟨(R Z2971 u62 62),(R Z7294 u16 16),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4524 u102 102),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u28 Z1310 28),Z5457,(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨(R u107 Z2232 107),Z6594,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3318,Z7535,Z3318,Z3318⟩⟩,⟨⟨(R u109 Z660 109),Z4802,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1471,Z5801,Z1471,Z1471⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6852,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3825,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u28 Z997 28),(R Z5093 u78 78),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨(R Z1782 u102 102),Z6174,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2712 113),(R Z7029 u116 116),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z296 u102 102),Z4204,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1142 u88 88),Z5347,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2064,Z6394,Z2064,Z2064⟩,⟨(R u43 Z3005 43),(R Z7328 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z483,(R (R (R Z4642 u62 62) u102 102) u126 126),Z483,Z483⟩,⟨Z1338,(R (R Z5508 u62 62) u126 126),Z1338,Z1338⟩,⟨(R u43 Z2249 43),(R Z6682 u116 116),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3375,Z7602,Z3375,Z3375⟩⟩,⟨⟨Z750,(R (R Z4887 u62 62) u126 126),Z750,Z750⟩,⟨Z1514,(R (R Z5860 u62 62) u126 126),Z1514,Z1514⟩,⟨(R u49 Z2491 49),(R Z6905 u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3599⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3680,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4947,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1585,Z6002,Z1585,Z1585⟩,⟨(R u113 Z2516 113),(R Z6934 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z178,Z3890,Z178,Z178⟩,⟨(R Z1064 u23 23),(R (R (R Z5176 u62 62) u78 78) u126 126),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1885,(R (R Z6245 u16 16) u88 88),Z1885,Z1885⟩,⟨(R u120 (R u87 Z2817 87) 120),(R Z7177 u16 16),(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩⟩,⟨⟨Z348,(R (R Z4362 u62 62) u126 126),Z348,Z348⟩,⟨Z1213,(R Z5390 u102 102),Z1213,Z1213⟩,⟨Z2175,(R Z6460 u88 88),Z2175,Z2175⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z7411 u88 88),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R u107 Z542 107),Z4734,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1371,(R (R Z5650 u62 62) u126 126),Z1371,Z1371⟩,⟨(R u45 Z2312 45),Z6758,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3460,(R Z7777 u116 116),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3737,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z926,(R (R Z5010 u62 62) u126 126),Z926,Z926⟩,⟨Z1611,(R Z6056 u88 88),Z1611,Z1611⟩,⟨(R u49 Z2532 49),(R Z6966 u116 116),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z200 1),Z4076,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1098,Z5213,Z1098,Z1098⟩,⟨Z1964,(R Z6304 u88 88),Z1964,Z1964⟩,⟨(R (R u120 (R (R Z2892 u88 88) u116 116) 120) u128 128),(R (R Z7233 u88 88) u116 116),(R (R u120 (R (R Z2892 u88 88) u116 116) 120) u128 128),(R (R u120 (R (R Z2892 u88 88) u116 116) 120) u128 128)⟩⟩,⟨⟨Z381,Z4472,Z381,Z381⟩,⟨Z1284,Z5431,Z1284,Z1284⟩,⟨(R u43 Z2214 43),Z6518,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3237,Z7458,Z3237,Z3237⟩⟩,⟨⟨Z613,Z4786,Z613,Z613⟩,⟨(R u28 Z1422 28),(R (R Z5707 u62 62) u126 126),(R u28 Z1422 28),(R u28 Z1422 28)⟩,⟨(R u45 Z2330 45),(R Z6806 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3795,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z970,(R (R Z5056 u62 62) u126 126),Z970,Z970⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6118,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2649 u56 56),Z7002,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z261,(R Z4148 u78 78),Z261,Z261⟩,⟨Z1114,(R Z5291 u102 102),Z1114,Z1114⟩,⟨Z2046,Z6350,Z2046,Z2046⟩,⟨Z2982,(R Z7299 u16 16),Z2982,Z2982⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4548 u62 62) u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1315,(R (R Z5479 u62 62) u126 126),Z1315,Z1315⟩,⟨(R u107 Z2236 107),Z6616,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3322,(R Z7570 u88 88),Z3322,Z3322⟩⟩,⟨⟨Z688,(R (R Z4836 u62 62) u126 126),Z688,Z688⟩,⟨Z1490,(R (R Z5816 u62 62) u126 126),Z1490,Z1490⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6863,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3845,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1002,(R Z5099 u78 78),Z1002,Z1002⟩,⟨(R u43 Z1801 43),(R Z6188 u88 88),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2719 113),(R (R Z7056 u16 16) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z300,(R Z4224 u102 102),Z300,Z300⟩,⟨(R Z1147 u88 88),(R Z5355 u102 102),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2082,Z6408,Z2082,Z2082⟩,⟨(R u107 Z3031 107),(R (R Z7334 u16 16) u88 88),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z499,(R (R Z4685 u62 62) u126 126),Z499,Z499⟩,⟨Z1342,(R (R Z5596 u62 62) u126 126),Z1342,Z1342⟩,⟨(R u107 Z2269 107),Z6702,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3393,(R Z7634 u88 88),Z3393,Z3393⟩⟩,⟨⟨Z775,(R (R Z4901 u62 62) u126 126),Z775,Z775⟩,⟨Z1518,(R (R Z5868 u62 62) u126 126),Z1518,Z1518⟩,⟨(R u49 Z2495 49),Z6911,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3688,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z883,Z4960,Z883,Z883⟩,⟨(R u96 Z1599 96),(R Z6012 u116 116),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u113 Z2520 113),(R Z6941 u116 116),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z184,Z3985,Z184,Z184⟩,⟨(R u87 Z1070 87),(R (R (R Z5190 u62 62) u78 78) u126 126),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u45 Z1892 45),(R Z6260 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u120 Z2821 120),Z7189,(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z357,Z4436,Z357,Z357⟩,⟨(R (R (R Z1226 u23 23) u32 32) u56 56),(R Z5396 u102 102),(R (R (R Z1226 u23 23) u32 32) u56 56),(R (R (R Z1226 u23 23) u32 32) u56 56)⟩,⟨Z2195,(R Z6472 u88 88),Z2195,Z2195⟩,⟨Z3105,Z7419,Z3105,Z3105⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4749 u62 62) u126 126),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1399,(R (R Z5661 u62 62) u126 126),Z1399,Z1399⟩,⟨(R u109 Z2317 109),(R Z6770 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3465,(R Z7788 u116 116),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3758,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z932,(R (R (R Z5034 u62 62) u102 102) u126 126),Z932,Z932⟩,⟨(R u87 Z1616 87),Z6067,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u113 Z2556 113),(R Z6971 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4100,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1102,(R (R Z5245 u62 62) u126 126),Z1102,Z1102⟩,⟨Z1997,Z6318,Z1997,Z1997⟩,⟨(R u113 Z2928 113),Z7246,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z388,Z4494,Z388,Z388⟩,⟨Z1301,Z5437,Z1301,Z1301⟩,⟨(R u43 Z2223 43),Z6570,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z3260 u128 128),Z7484,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z617 u92 92),Z4792,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u28 Z1429 28),(R (R Z5736 u62 62) u126 126),(R u28 Z1429 28),(R u28 Z1429 28)⟩,⟨(R u45 Z2336 45),(R Z6818 u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3810,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z982,(R Z5070 u78 78),Z982,Z982⟩,⟨Z1754,Z6134,Z1754,Z1754⟩,⟨(R Z2653 u56 56),Z7006,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z268,(R Z4168 u78 78),Z268,Z268⟩,⟨Z1128,(R (R Z5310 u62 62) u126 126),Z1128,Z1128⟩,⟨Z2050,Z6366,Z2050,Z2050⟩,⟨Z2992,(R (R Z7308 u16 16) u88 88),Z2992,Z2992⟩⟩,⟨⟨Z466,Z4600,Z466,Z466⟩,⟨(R u28 Z1319 28),(R Z5487 u102 102),(R u28 Z1319 28),(R u28 Z1319 28)⟩,⟨(R u107 Z2240 107),Z6642,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3327,(R Z7576 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R Z695 u16 16),Z4848,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1497,(R (R (R Z5835 u62 62) u102 102) u126 126),Z1497,Z1497⟩,⟨Z2476,Z6872,Z2476,Z2476⟩,Z3581⟩⟩,⟨⟨⟨Z158,Z3854,Z158,Z158⟩,⟨(R u28 Z1006 28),(R (R Z5130 u78 78) u102 102),(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨Z1837,Z6206,Z1837,Z1837⟩,⟨Z2734,Z7087,Z2734,Z2734⟩⟩,⟨⟨Z309,(R (R Z4246 u62 62) u126 126),Z309,Z309⟩,⟨(R u87 Z1188 87),(R (R Z5361 u62 62) u126 126),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u120 Z2092 120),Z6424,(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u107 Z3041 107),(R (R (R Z7338 u16 16) u88 88) u116 116),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z506 u78 78),Z4698,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1352,(R (R Z5606 u62 62) u126 126),Z1352,Z1352⟩,⟨(R u107 Z2273 107),Z6716,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3412,(R Z7654 u88 88),Z3412,Z3412⟩⟩,⟨⟨(R u96 Z811 96),(R Z4908 u78 78),(R u96 Z811 96),(R u96 Z811 96)⟩,⟨Z1527,Z5964,Z1527,Z1527⟩,⟨(R u49 Z2502 49),(R Z6917 u16 16),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3712,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z906,(R Z4983 u102 102),Z906,Z906⟩,⟨(R u96 (R u87 Z1603 87) 96),Z6032,(R u96 (R u87 Z1603 87) 96),(R u96 (R u87 Z1603 87) 96)⟩,⟨(R u49 Z2524 49),Z6946,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z188,(R Z4020 u102 102),Z188,Z188⟩,⟨Z1077,Z5197,Z1077,Z1077⟩,⟨(R u109 Z1930 109),(R (R Z6274 u16 16) u116 116),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u87 Z2828 87),Z7198,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z365,Z4450,Z365,Z365⟩,⟨Z1260,Z5402,Z1260,Z1260⟩,⟨Z2202,(R Z6488 u88 88),Z2202,Z2202⟩,⟨(R u109 Z3147 109),(R Z7426 u88 88),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4765 u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1409 u92 92),(R (R (R Z5685 u62 62) u102 102) u126 126),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2322 109),(R Z6781 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3763,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z957 u23 23),Z5042,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R (R u96 (R (R Z1673 u88 88) u92 92) 96) u128 128),Z6072,(R (R u96 (R (R Z1673 u88 88) u92 92) 96) u128 128),(R (R u96 (R (R Z1673 u88 88) u92 92) 96) u128 128)⟩,⟨(R u49 Z2576 49),(R Z6976 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z4115 u62 62) u126 126),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1106,Z5257,Z1106,Z1106⟩,⟨Z2017,Z6328,Z2017,Z2017⟩,⟨Z2960,Z7274,Z2960,Z2960⟩⟩,⟨⟨Z397,(R (R Z4506 u62 62) u126 126),Z397,Z397⟩,⟨Z1306,Z5451,Z1306,Z1306⟩,⟨(R u107 Z2227 107),(R Z6584 u116 116),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u64 Z3270 64),(R (R Z7507 u88 88) u116 116),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4797 u62 62) u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R u28 Z1439 28) u32 32),(R (R Z5750 u62 62) u126 126),(R (R u28 Z1439 28) u32 32),(R (R u28 Z1439 28) u32 32)⟩,⟨Z2382,Z6833,Z2382,Z2382⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3817,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u28 Z991 28),(R Z5085 u78 78),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R Z1778 u102 102),(R Z6152 u116 116),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u49 Z2688 49),Z7012,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z276,(R (R (R Z4184 u62 62) u78 78) u126 126),Z276,Z276⟩,⟨Z1138,Z5324,Z1138,Z1138⟩,⟨Z2056,(R Z6384 u116 116),Z2056,Z2056⟩,⟨Z2996,(R Z7323 u16 16),Z2996,Z2996⟩⟩,⟨⟨Z475,Z4618,Z475,Z475⟩,⟨(R u28 Z1323 28),Z5496,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u43 Z2245 43),(R Z6674 u116 116),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3357,Z7598,Z3357,Z3357⟩⟩,⟨⟨(R Z746 u16 16),Z4875,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1503,(R (R Z5850 u62 62) u126 126),Z1503,Z1503⟩,⟨(R Z2484 u128 128),Z6895,(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3591⟩⟩,⟨⟨⟨Z162,Z3875,Z162,Z162⟩,⟨Z1018,(R Z5137 u78 78),Z1018,Z1018⟩,⟨Z1850,Z6218,Z1850,Z1850⟩,⟨(R u120 Z2773 120),Z7138,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z330,Z4272,Z330,Z330⟩,⟨(R u87 Z1192 87),Z5368,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R Z2097 u102 102),(R Z6432 u116 116),(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨Z3052,(R Z7344 u16 16),Z3052,Z3052⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4704 u62 62) u126 126),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1356 u92 92),(R Z5629 u102 102),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u107 Z2277 107),Z6722,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3433,(R Z7658 u88 88),Z3433,Z3433⟩⟩,⟨⟨Z821,Z4922,Z821,Z821⟩,⟨(R (R Z1545 u32 32) u62 62),Z5978,(R (R Z1545 u32 32) u62 62),(R (R Z1545 u32 32) u62 62)⟩,⟨(R u113 Z2508 113),(R Z6923 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3671,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4936,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1570 u78 78) u126 126),Z5994,(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,⟨(R u113 Z2513 113),(R Z6929 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z172,Z3886,Z172,Z172⟩,⟨(R (R (R Z1041 u88 88) u92 92) u116 116),(R (R Z5165 u78 78) u102 102),(R (R (R Z1041 u88 88) u92 92) u116 116),(R (R (R Z1041 u88 88) u92 92) u116 116)⟩,⟨Z1862,(R Z6238 u16 16),Z1862,Z1862⟩,⟨(R (R Z2812 u23 23) u56 56),(R Z7173 u16 16),(R (R Z2812 u23 23) u56 56),(R (R Z2812 u23 23) u56 56)⟩⟩,⟨⟨(R u87 Z340 87),Z4312,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R u87 Z1197 87) u88 88),Z5384,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6444,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u64 (R u28 Z3070 28) 64),(R Z7399 u88 88),(R u64 (R u28 Z3070 28) 64),(R u64 (R u28 Z3070 28) 64)⟩⟩,⟨⟨(R u43 Z528 43),(R (R Z4724 u62 62) u126 126),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R u28 Z1362 28),(R (R Z5641 u62 62) u126 126),(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨(R u45 Z2306 45),Z6739,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3455,Z7714,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3721,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z922,Z4995,Z922,Z922⟩,⟨(R u96 Z1608 96),Z6048,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u49 Z2529 49),Z6962,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z193,(R Z4052 u78 78),Z193,Z193⟩,⟨Z1095,(R (R Z5206 u62 62) u126 126),Z1095,Z1095⟩,⟨Z1956,Z6298,Z1956,Z1956⟩,⟨(R u120 (R (R Z2889 u88 88) u116 116) 120),Z7225,(R u120 (R (R Z2889 u88 88) u116 116) 120),(R u120 (R (R Z2889 u88 88) u116 116) 120)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4462 u62 62) u126 126),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1279,Z5411,Z1279,Z1279⟩,⟨(R u43 Z2210 43),Z6510,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u64 Z3213 64),Z7442,(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩,⟨⟨Z596,Z4771,Z596,Z596⟩,⟨(R u28 Z1416 28),(R (R Z5700 u62 62) u126 126),(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R u109 Z2327 109),Z6797,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3773,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z967 87),Z5050,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6110,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2616 113),Z6983,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z244,(R Z4140 u78 78),Z244,Z244⟩,⟨Z1111,(R (R Z5283 u62 62) u126 126),Z1111,Z1111⟩,⟨Z2038,Z6338,Z2038,Z2038⟩,⟨(R Z2972 u62 62),(R (R Z7295 u16 16) u88 88),(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩,⟨⟨(R Z405 u88 88),Z4532,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u28 Z1311 28),Z5458,(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨(R u107 Z2233 107),(R Z6610 u116 116),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3319,Z7536,Z3319,Z3319⟩⟩,⟨⟨(R u109 Z663 109),(R Z4805 u102 102),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1477,(R (R Z5805 u62 62) u126 126),Z1477,Z1477⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6853,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3830,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u28 Z998 28),(R (R Z5094 u78 78) u102 102),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1784,Z6178,Z1784,Z1784⟩,⟨(R u113 Z2713 113),Z7032,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z4206,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R Z1143 u88 88),Z5349,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2067,(R Z6402 u88 88),Z2067,Z2067⟩,⟨(R u43 Z3009 43),(R Z7329 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z484,(R (R (R Z4644 u62 62) u102 102) u126 126),Z484,Z484⟩,⟨Z1339,(R Z5590 u102 102),Z1339,Z1339⟩,⟨(R u43 Z2250 43),Z6690,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3378,Z7603,Z3378,Z3378⟩⟩,⟨⟨Z772,(R (R Z4892 u62 62) u126 126),Z772,Z772⟩,⟨Z1515,(R (R Z5862 u62 62) u126 126),Z1515,Z1515⟩,⟨(R u49 Z2492 49),Z6906,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3682,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4950 u62 62) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1588,Z6006,Z1588,Z1588⟩,⟨(R u113 Z2517 113),Z6935,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z179,Z3976,Z179,Z179⟩,⟨(R Z1065 u23 23),(R Z5180 u78 78),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R Z1887 u116 116),(R (R Z6248 u16 16) u88 88),(R Z1887 u116 116),(R Z1887 u116 116)⟩,⟨(R u120 Z2818 120),(R Z7179 u16 16),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z353,(R (R Z4364 u62 62) u126 126),Z353,Z353⟩,⟨(R (R Z1222 u23 23) u32 32),(R Z5392 u102 102),(R (R Z1222 u23 23) u32 32),(R (R Z1222 u23 23) u32 32)⟩,⟨Z2176,(R Z6464 u88 88),Z2176,Z2176⟩,⟨(R (R Z3102 u92 92) u116 116),Z7412,(R (R Z3102 u92 92) u116 116),(R (R Z3102 u92 92) u116 116)⟩⟩,⟨⟨(R u107 Z545 107),Z4736,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1386,(R (R Z5652 u62 62) u126 126),Z1386,Z1386⟩,⟨(R u109 Z2313 109),Z6760,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3462,Z7778,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z35,Z3739,Z35,Z35⟩,⟨Z927,Z5022,Z927,Z927⟩,⟨(R u87 Z1612 87),Z6060,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2553 113),Z6967,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z201 1),Z4080,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1099,(R Z5214 u102 102),Z1099,Z1099⟩,⟨Z1965,Z6306,Z1965,Z1965⟩,⟨Z2893,(R Z7234 u88 88),Z2893,Z2893⟩⟩,⟨⟨Z383,Z4480,Z383,Z383⟩,⟨Z1290,Z5432,Z1290,Z1290⟩,⟨(R u43 Z2216 43),Z6520,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3248,Z7459,Z3248,Z3248⟩⟩,⟨⟨(R Z614 u92 92),Z4787,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u28 Z1423 28),(R (R Z5723 u62 62) u126 126),(R u28 Z1423 28),(R u28 Z1423 28)⟩,⟨(R u45 Z2331 45),Z6807,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3797,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z971,(R Z5057 u78 78),Z971,Z971⟩,⟨Z1731,Z6120,Z1731,Z1731⟩,⟨(R Z2650 u56 56),Z7003,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z262,(R Z4156 u78 78),Z262,Z262⟩,⟨Z1115,(R (R Z5296 u62 62) u126 126),Z1115,Z1115⟩,⟨Z2047,Z6352,Z2047,Z2047⟩,⟨Z2986,(R (R Z7302 u16 16) u116 116),Z2986,Z2986⟩⟩,⟨⟨(R u65 Z440 65),(R Z4592 u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1316,(R Z5482 u102 102),Z1316,Z1316⟩,⟨(R u107 Z2237 107),Z6618,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3324,(R Z7571 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R Z692 u16 16),Z4838,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1492,(R (R (R Z5821 u62 62) u102 102) u126 126),Z1492,Z1492⟩,⟨Z2435,(R Z6869 u116 116),Z2435,Z2435⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3847,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u28 Z1003 28),(R (R (R Z5100 u62 62) u78 78) u126 126),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R u107 Z1815 107),Z6190,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2720 113),(R Z7070 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z302,Z4232,Z302,Z302⟩,⟨(R u87 Z1185 87),Z5356,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u120 Z2083 120),Z6414,(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u107 Z3033 107),(R (R Z7335 u16 16) u88 88),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z500,(R (R Z4686 u62 62) u126 126),Z500,Z500⟩,⟨Z1343,Z5597,Z1343,Z1343⟩,⟨(R u107 Z2270 107),Z6713,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3395,(R Z7639 u88 88),Z3395,Z3395⟩⟩,⟨⟨Z776,(R (R Z4903 u62 62) u126 126),Z776,Z776⟩,⟨Z1519,(R (R Z5872 u62 62) u126 126),Z1519,Z1519⟩,⟨(R u49 Z2496 49),Z6913,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3707,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z894,Z4961,Z894,Z894⟩,⟨(R u96 (R u87 Z1600 87) 96),Z6014,(R u96 (R u87 Z1600 87) 96),(R u96 (R u87 Z1600 87) 96)⟩,⟨(R u113 Z2521 113),Z6942,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z185,Z4004,Z185,Z185⟩,⟨(R u87 Z1071 87),(R (R (R Z5192 u62 62) u78 78) u126 126),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u45 Z1899 45),(R Z6261 u16 16),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u120 (R u87 Z2822 87) 120),(R Z7190 u88 88),(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩⟩,⟨⟨Z359,(R Z4440 u102 102),Z359,Z359⟩,⟨(R (R Z1227 u32 32) u56 56),Z5398,(R (R Z1227 u32 32) u56 56),(R (R Z1227 u32 32) u56 56)⟩,⟨Z2198,(R (R Z6476 u88 88) u116 116),Z2198,Z2198⟩,⟨(R u45 Z3121 45),Z7421,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u107 Z554 107),Z4750,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1400,Z5662,Z1400,Z1400⟩,⟨(R u109 Z2319 109),(R Z6772 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3467,Z7792,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3759,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z933,(R Z5035 u102 102),Z933,Z933⟩,⟨(R u87 Z1618 87),Z6068,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2557 113),(R Z6973 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z225 65),Z4104,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1103,Z5246,Z1103,Z1103⟩,⟨Z2000,Z6320,Z2000,Z2000⟩,⟨Z2942,Z7261,Z2942,Z2942⟩⟩,⟨⟨Z390,Z4496,Z390,Z390⟩,⟨Z1302,(R (R Z5441 u62 62) u126 126),Z1302,Z1302⟩,⟨(R u43 Z2224 43),Z6574,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z3261 u128 128),(R Z7489 u88 88),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z618,Z4793,Z618,Z618⟩,⟨(R u28 Z1433 28),(R (R Z5741 u62 62) u126 126),(R u28 Z1433 28),(R u28 Z1433 28)⟩,⟨(R u45 Z2338 45),(R Z6820 u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3811,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z986,(R (R (R Z5071 u62 62) u78 78) u126 126),Z986,Z986⟩,⟨Z1755,Z6138,Z1755,Z1755⟩,⟨(R Z2654 u56 56),Z7007,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z270,(R Z4172 u78 78),Z270,Z270⟩,⟨Z1129,(R (R Z5312 u62 62) u126 126),Z1129,Z1129⟩,⟨Z2051,Z6370,Z2051,Z2051⟩,⟨(R Z2993 u126 126),(R Z7311 u16 16),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z470,Z4604,Z470,Z470⟩,⟨(R u28 Z1320 28),Z5488,(R u28 Z1320 28),(R u28 Z1320 28)⟩,⟨(R u107 Z2241 107),Z6646,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3328,Z7579,Z3328,Z3328⟩⟩,⟨⟨Z696,(R (R Z4857 u62 62) u126 126),Z696,Z696⟩,⟨Z1498,(R (R (R Z5837 u62 62) u102 102) u126 126),Z1498,Z1498⟩,⟨Z2479,(R Z6885 u16 16),Z2479,Z2479⟩,Z3585⟩⟩,⟨⟨⟨Z159,Z3861,Z159,Z159⟩,⟨(R u28 Z1007 28),(R Z5133 u78 78),(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨Z1838,Z6210,Z1838,Z1838⟩,⟨(R (R Z2756 u56 56) u62 62),Z7098,(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z318,(R (R Z4248 u62 62) u126 126),Z318,Z318⟩,⟨(R u87 Z1189 87),Z5362,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2093,Z6426,Z2093,Z2093⟩,⟨(R u107 Z3042 107),(R (R Z7339 u16 16) u88 88),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4701 u62 62) u126 126),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1353,(R (R Z5623 u62 62) u126 126),Z1353,Z1353⟩,⟨(R u107 Z2274 107),Z6718,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3415,(R (R Z7655 u88 88) u116 116),Z3415,Z3415⟩⟩,⟨⟨Z812,(R (R Z4913 u78 78) u102 102),Z812,Z812⟩,⟨Z1536,Z5970,Z1536,Z1536⟩,⟨(R u49 Z2505 49),(R Z6919 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3715,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z907,Z4984,Z907,Z907⟩,⟨(R u96 Z1604 96),Z6036,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u49 Z2525 49),(R Z6947 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z189,Z4032,Z189,Z189⟩,⟨(R u87 Z1082 87),(R Z5200 u102 102),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u109 Z1931 109),(R Z6280 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u87 Z2833 87),Z7200,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z366,Z4452,Z366,Z366⟩,⟨Z1266,Z5405,Z1266,Z1266⟩,⟨Z2203,Z6498,Z2203,Z2203⟩,⟨(R u109 Z3150 109),(R (R Z7429 u88 88) u116 116),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z559,(R (R (R Z4766 u62 62) u78 78) u126 126),Z559,Z559⟩,⟨(R Z1410 u92 92),(R Z5686 u102 102),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2323 109),Z6784,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3764,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z958 u23 23),Z5044,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R (R u96 (R Z1674 u92 92) 96) u128 128),Z6080,(R (R u96 (R Z1674 u92 92) 96) u128 128),(R (R u96 (R Z1674 u92 92) 96) u128 128)⟩,⟨(R u49 Z2579 49),(R (R Z6977 u88 88) u116 116),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4116 u62 62) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1107,Z5262,Z1107,Z1107⟩,⟨Z2018,(R Z6330 u116 116),Z2018,Z2018⟩,⟨Z2962,Z7276,Z2962,Z2962⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4508 u62 62) u126 126),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1307,(R (R Z5452 u62 62) u126 126),Z1307,Z1307⟩,⟨(R u107 Z2228 107),Z6586,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u64 (R (R (R Z3286 u32 32) u56 56) u62 62) 64),Z7532,(R u64 (R (R (R Z3286 u32 32) u56 56) u62 62) 64),(R u64 (R (R (R Z3286 u32 32) u56 56) u62 62) 64)⟩⟩,⟨⟨(R u45 Z637 45),Z4798,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1466,(R (R Z5752 u62 62) u126 126),Z1466,Z1466⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6835,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3818,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u28 Z994 28),(R (R (R Z5086 u62 62) u78 78) u126 126),(R u28 Z994 28),(R u28 Z994 28)⟩,⟨(R Z1779 u102 102),Z6154,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u49 Z2694 49),Z7014,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z285,(R Z4188 u78 78),Z285,Z285⟩,⟨Z1139,(R (R Z5325 u62 62) u126 126),Z1139,Z1139⟩,⟨Z2058,Z6386,Z2058,Z2058⟩,⟨(R Z2997 u126 126),(R Z7325 u16 16),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z477,Z4620,Z477,Z477⟩,⟨Z1324,(R (R Z5497 u62 62) u126 126),Z1324,Z1324⟩,⟨(R u43 Z2246 43),(R Z6676 u116 116),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3359,Z7599,Z3359,Z3359⟩⟩,⟨⟨(R Z747 u16 16),(R Z4880 u102 102),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1509,(R (R Z5852 u62 62) u126 126),Z1509,Z1509⟩,⟨(R Z2485 u128 128),(R Z6901 u16 16),(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3593⟩⟩,⟨⟨⟨Z164,Z3880,Z164,Z164⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z5145 u78 78),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1853,Z6222,Z1853,Z1853⟩,⟨(R (R Z2785 u102 102) u126 126),Z7139,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R u87 Z332 87),Z4280,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1193 87),(R (R Z5371 u62 62) u126 126),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6434,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u28 Z3061 28),(R (R Z7365 u16 16) u116 116),(R u28 Z3061 28),(R u28 Z3061 28)⟩⟩,⟨⟨(R Z511 u78 78),Z4708,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1357 u92 92),(R (R (R Z5630 u62 62) u102 102) u126 126),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u107 Z2278 107),Z6723,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3434,(R Z7663 u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u96 Z822 96),Z4924,(R u96 Z822 96),(R u96 Z822 96)⟩,⟨(R u96 Z1546 96),Z5980,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u113 Z2509 113),(R Z6925 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3672,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4939,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1572,Z5998,Z1572,Z1572⟩,⟨(R u113 Z2514 113),(R Z6930 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z173,Z3887,Z173,Z173⟩,⟨Z1042,(R (R Z5169 u78 78) u102 102),Z1042,Z1042⟩,⟨Z1876,(R Z6242 u16 16),Z1876,Z1876⟩,⟨(R u120 Z2815 120),(R Z7175 u16 16),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u87 Z343 87),Z4352,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R u87 Z1198 87) u88 88),Z5385,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6452 u88 88),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R Z3099 u116 116) u128 128),Z7402,(R (R Z3099 u116 116) u128 128),(R (R Z3099 u116 116) u128 128)⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4730 u62 62) u126 126),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u28 Z1365 28),Z5644,(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨(R u45 Z2308 45),Z6742,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3456,(R Z7723 u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3733,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z923,(R (R Z5000 u62 62) u126 126),Z923,Z923⟩,⟨(R u87 Z1609 87),Z6050,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u49 Z2530 49),Z6963,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z194,Z4056,Z194,Z194⟩,⟨Z1096,Z5210,Z1096,Z1096⟩,⟨Z1959,Z6300,Z1959,Z1959⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),(R Z7227 u88 88),(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4464 u62 62) u126 126),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1281,(R (R Z5415 u62 62) u126 126),Z1281,Z1281⟩,⟨(R u43 Z2212 43),(R Z6514 u116 116),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u64 Z3218 64),(R Z7456 u116 116),(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨Z602,Z4775,Z602,Z602⟩,⟨(R u28 Z1417 28),Z5701,(R u28 Z1417 28),(R u28 Z1417 28)⟩,⟨(R u109 Z2328 109),Z6800,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3793,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z968 87),(R (R Z5054 u62 62) u126 126),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6112,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2617 113),Z6988,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z247,(R Z4142 u78 78),Z247,Z247⟩,⟨Z1112,Z5284,Z1112,Z1112⟩,⟨Z2043,Z6340,Z2043,Z2043⟩,⟨Z2975,(R Z7296 u16 16),Z2975,Z2975⟩⟩,⟨⟨(R u1 Z414 1),Z4536,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1312,(R (R Z5462 u62 62) u126 126),Z1312,Z1312⟩,⟨(R u107 Z2234 107),(R Z6612 u116 116),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3320,(R Z7567 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4811 u62 62) u126 126),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1483,(R (R Z5809 u62 62) u126 126),Z1483,Z1483⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6856,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3842,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z999,(R Z5095 u78 78),Z999,Z999⟩,⟨(R u43 Z1789 43),Z6182,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2714 113),Z7049,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4208,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R Z1144 u88 88),(R (R Z5350 u62 62) u126 126),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2080,(R Z6404 u88 88),Z2080,Z2080⟩,⟨(R u43 Z3018 43),(R Z7330 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z489,(R Z4648 u102 102),Z489,Z489⟩,⟨Z1340,Z5591,Z1340,Z1340⟩,⟨(R u43 Z2251 43),Z6692,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3388,(R Z7623 u116 116),Z3388,Z3388⟩⟩,⟨⟨Z773,(R (R Z4896 u62 62) u126 126),Z773,Z773⟩,⟨Z1516,(R (R Z5866 u62 62) u126 126),Z1516,Z1516⟩,⟨(R u49 Z2493 49),Z6908,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3683,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4954,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1591,Z6008,Z1591,Z1591⟩,⟨(R u113 Z2518 113),Z6937,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z180,(R Z3980 u78 78),Z180,Z180⟩,⟨Z1067,(R (R (R Z5181 u62 62) u78 78) u126 126),Z1067,Z1067⟩,⟨(R Z1888 u116 116),(R Z6250 u16 16),(R Z1888 u116 116),(R Z1888 u116 116)⟩,⟨(R u120 Z2819 120),(R Z7181 u16 16),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z354,Z4424,Z354,Z354⟩,⟨(R (R (R Z1223 u23 23) u32 32) u56 56),(R Z5394 u102 102),(R (R (R Z1223 u23 23) u32 32) u56 56),(R (R (R Z1223 u23 23) u32 32) u56 56)⟩,⟨Z2177,(R Z6466 u88 88),Z2177,Z2177⟩,⟨(R (R (R Z3103 u92 92) u116 116) u128 128),Z7414,(R (R (R Z3103 u92 92) u116 116) u128 128),(R (R (R Z3103 u92 92) u116 116) u128 128)⟩⟩,⟨⟨(R u107 Z547 107),Z4740,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1397,Z5658,Z1397,Z1397⟩,⟨(R u109 Z2315 109),(R Z6766 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3463,Z7779,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3741,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z930,Z5023,Z930,Z930⟩,⟨Z1614,Z6065,Z1614,Z1614⟩,⟨(R u113 Z2554 113),Z6968,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z206 1),Z4088,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1100,(R (R Z5220 u62 62) u126 126),Z1100,Z1100⟩,⟨Z1967,Z6314,Z1967,Z1967⟩,⟨(R u49 Z2902 49),(R Z7236 u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z384,(R Z4484 u102 102),Z384,Z384⟩,⟨Z1292,(R Z5435 u102 102),Z1292,Z1292⟩,⟨(R u43 Z2218 43),Z6522,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z3250,Z7464,Z3250,Z3250⟩⟩,⟨⟨(R Z615 u92 92),Z4788,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u28 Z1427 28),(R (R (R Z5730 u62 62) u102 102) u126 126),(R u28 Z1427 28),(R u28 Z1427 28)⟩,⟨(R u45 Z2333 45),Z6809,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3799,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u87 Z979 87),(R Z5058 u78 78),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1742,(R Z6124 u88 88),Z1742,Z1742⟩,⟨(R Z2651 u56 56),(R Z7004 u116 116),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z263,(R (R Z4160 u78 78) u102 102),Z263,Z263⟩,⟨Z1126,(R (R Z5301 u62 62) u126 126),Z1126,Z1126⟩,⟨Z2048,(R Z6356 u88 88),Z2048,Z2048⟩,⟨Z2987,(R Z7303 u16 16),Z2987,Z2987⟩⟩,⟨⟨Z459,Z4596,Z459,Z459⟩,⟨Z1317,(R Z5485 u102 102),Z1317,Z1317⟩,⟨(R u107 Z2238 107),Z6630,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3325,(R (R Z7573 u88 88) u116 116),Z3325,Z3325⟩⟩,⟨⟨(R Z693 u16 16),Z4840,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1493,(R (R (R Z5826 u62 62) u102 102) u126 126),Z1493,Z1493⟩,⟨(R Z2457 u16 16),Z6870,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3572⟩⟩,⟨⟨⟨Z139,Z3848,Z139,Z139⟩,⟨(R u28 Z1004 28),(R Z5115 u78 78),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨(R u107 Z1818 107),Z6198,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2726 113),Z7073,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z305,Z4236,Z305,Z305⟩,⟨(R u87 Z1186 87),Z5357,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2084,Z6418,Z2084,Z2084⟩,⟨(R u107 Z3035 107),(R (R Z7336 u16 16) u88 88),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z501,(R (R Z4687 u62 62) u126 126),Z501,Z501⟩,⟨Z1350,(R Z5600 u102 102),Z1350,Z1350⟩,⟨(R u107 Z2271 107),Z6714,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3399,(R Z7641 u88 88),Z3399,Z3399⟩⟩,⟨⟨(R u96 Z809 96),(R Z4905 u78 78),(R u96 Z809 96),(R u96 Z809 96)⟩,⟨Z1524,Z5956,Z1524,Z1524⟩,⟨(R u49 Z2499 49),Z6914,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3708,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z904,(R (R Z4964 u62 62) u126 126),Z904,Z904⟩,⟨(R u96 Z1601 96),Z6016,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2522,Z6943,Z2522,Z2522⟩⟩,⟨⟨Z186,Z4008,Z186,Z186⟩,⟨(R u87 Z1072 87),Z5195,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u45 Z1904 45),(R Z6269 u16 16),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u120 (R u87 Z2823 87) 120),Z7191,(R u120 (R u87 Z2823 87) 120),(R u120 (R u87 Z2823 87) 120)⟩⟩,⟨⟨Z360,Z4442,Z360,Z360⟩,⟨Z1254,Z5400,Z1254,Z1254⟩,⟨Z2200,(R Z6480 u88 88),Z2200,Z2200⟩,⟨(R u109 Z3143 109),(R Z7423 u88 88),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4752 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1407 u92 92),Z5673,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2320 109),(R Z6773 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3760,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z934,(R (R Z5040 u62 62) u126 126),Z934,Z934⟩,⟨(R u96 Z1654 96),Z6069,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2558 113),(R Z6974 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4113 u62 62) u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1104,Z5251,Z1104,Z1104⟩,⟨Z2002,Z6322,Z2002,Z2002⟩,⟨Z2946,Z7263,Z2946,Z2946⟩⟩,⟨⟨Z392,Z4502,Z392,Z392⟩,⟨Z1304,Z5443,Z1304,Z1304⟩,⟨(R u43 Z2225 43),Z6578,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z3262 u128 128),Z7492,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R u45 Z622 45),Z4794,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R u28 Z1434 28) u32 32),Z5744,(R (R u28 Z1434 28) u32 32),(R (R u28 Z1434 28) u32 32)⟩,⟨(R u109 Z2356 109),(R Z6823 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3524⟩⟩,⟨⟨⟨Z87,Z3813,Z87,Z87⟩,⟨Z989,(R Z5075 u78 78),Z989,Z989⟩,⟨Z1756,Z6140,Z1756,Z1756⟩,⟨Z2681,Z7009,Z2681,Z2681⟩⟩,⟨⟨Z272,(R Z4178 u78 78),Z272,Z272⟩,⟨Z1130,Z5316,Z1130,Z1130⟩,⟨Z2053,Z6374,Z2053,Z2053⟩,⟨(R Z2994 u126 126),(R (R Z7320 u16 16) u88 88),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨Z471,(R (R Z4614 u62 62) u126 126),Z471,Z471⟩,⟨(R u28 Z1321 28),(R (R Z5492 u62 62) u126 126),(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u43 Z2243 43),(R Z6654 u116 116),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3351,Z7584,Z3351,Z3351⟩⟩,⟨⟨(R Z697 u16 16),Z4858,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1500,(R (R Z5841 u62 62) u126 126),Z1500,Z1500⟩,⟨(R Z2482 u128 128),(R Z6889 u88 88),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3587⟩⟩,⟨⟨⟨Z160,Z3866,Z160,Z160⟩,⟨Z1008,(R Z5135 u78 78),Z1008,Z1008⟩,⟨Z1841,(R Z6214 u116 116),Z1841,Z1841⟩,⟨(R Z2757 u56 56),(R Z7109 u88 88),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z323 u23 23),Z4252,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1190 87),(R Z5365 u102 102),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u120 Z2094 120),Z6428,(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R u107 Z3044 107),(R (R Z7340 u16 16) u88 88),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4702 u62 62) u126 126),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1354 u92 92),Z5624,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u107 Z2275 107),(R Z6719 u88 88),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3417,(R Z7656 u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u96 Z813 96),(R (R (R Z4919 u62 62) u78 78) u126 126),(R u96 Z813 96),(R u96 Z813 96)⟩,⟨(R Z1540 u32 32),Z5972,(R Z1540 u32 32),(R Z1540 u32 32)⟩,⟨(R u113 Z2506 113),(R (R Z6920 u16 16) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3716,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z908,Z4986,Z908,Z908⟩,⟨(R u96 Z1605 96),(R Z6040 u16 16),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u49 Z2526 49),Z6950,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z190,(R (R Z4042 u62 62) u126 126),Z190,Z190⟩,⟨(R u87 Z1083 87),Z5201,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R Z1939 u102 102),(R Z6288 u16 16),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u120 Z2869 120),(R Z7215 u88 88),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z369,Z4458,Z369,Z369⟩,⟨Z1275,(R (R Z5406 u62 62) u126 126),Z1275,Z1275⟩,⟨Z2204,Z6501,Z2204,Z2204⟩,⟨(R u109 Z3151 109),(R Z7430 u88 88),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z565,(R Z4767 u78 78),Z565,Z565⟩,⟨(R Z1411 u92 92),(R (R Z5691 u62 62) u126 126),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2324 109),Z6787,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3765,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z959 u23 23),(R (R Z5045 u62 62) u126 126),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R (R u96 (R Z1675 u88 88) 96) u128 128),(R Z6084 u116 116),(R (R u96 (R Z1675 u88 88) 96) u128 128),(R (R u96 (R Z1675 u88 88) 96) u128 128)⟩,⟨(R u49 Z2588 49),(R Z6978 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4120,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1108,Z5265,Z1108,Z1108⟩,⟨Z2020,(R Z6332 u116 116),Z2020,Z2020⟩,⟨(R Z2968 u62 62),(R Z7283 u116 116),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨(R Z402 u88 88),Z4512,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u28 Z1308 28),Z5453,(R u28 Z1308 28),(R u28 Z1308 28)⟩,⟨(R u107 Z2229 107),Z6588,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u64 (R (R (R Z3290 u32 32) u56 56) u62 62) 64),Z7533,(R u64 (R (R (R Z3290 u32 32) u56 56) u62 62) 64),(R u64 (R (R (R Z3290 u32 32) u56 56) u62 62) 64)⟩⟩,⟨⟨(R u109 Z657 109),Z4800,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1467,(R (R (R Z5794 u62 62) u102 102) u126 126),Z1467,Z1467⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6850,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3822,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z995,(R Z5087 u78 78),Z995,Z995⟩,⟨(R Z1780 u102 102),Z6158,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u49 Z2700 49),Z7016,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R Z294 u78 78),Z4189,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1140,(R Z5344 u102 102),Z1140,Z1140⟩,⟨Z2060,Z6388,Z2060,Z2060⟩,⟨(R Z2998 u126 126),(R Z7326 u16 16),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨Z478,(R Z4624 u102 102),Z478,Z478⟩,⟨Z1325,(R (R Z5501 u62 62) u126 126),Z1325,Z1325⟩,⟨(R u43 Z2247 43),(R Z6678 u116 116),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3372,(R Z7600 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R Z748 u16 16),(R (R (R Z4881 u62 62) u102 102) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1510,Z5854,Z1510,Z1510⟩,⟨(R Z2486 u128 128),Z6902,(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3595⟩⟩,⟨⟨⟨Z165,Z3881,Z165,Z165⟩,⟨(R (R (R Z1037 u88 88) u92 92) u116 116),(R (R (R Z5146 u62 62) u78 78) u126 126),(R (R (R Z1037 u88 88) u92 92) u116 116),(R (R (R Z1037 u88 88) u92 92) u116 116)⟩,⟨Z1856,Z6226,Z1856,Z1856⟩,⟨Z2787,(R Z7140 u116 116),Z2787,Z2787⟩⟩,⟨⟨(R u87 Z334 87),Z4296,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1194 87),Z5372,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6436,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u64 Z3063 64),(R Z7366 u16 16),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z512,(R (R Z4721 u62 62) u126 126),Z512,Z512⟩,⟨(R Z1359 u92 92),(R (R Z5636 u62 62) u126 126),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 Z2298 45),Z6725,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3451,(R Z7669 u88 88),Z3451,Z3451⟩⟩,⟨⟨(R u96 Z823 96),Z4928,(R u96 Z823 96),(R u96 Z823 96)⟩,⟨(R u96 Z1547 96),(R Z5984 u88 88),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u113 Z2510 113),(R Z6926 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3653⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29794 ok29794)
