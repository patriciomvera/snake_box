import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s37113 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2056315) (lf 101167015591986) (lf 57349)) (node (lf 8412490009117514285188) (lf 16644333688) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630403) (lf 92363272028188) (lf 1630403) (lf 1630403)) (node (lf 123709890896033) (lf 1044938476770623496) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 110512261177481) (lf 3211535) (lf 110512261177481) (lf 110512261177481)) (node (lf 12684992683) (lf 1117002671837872200) (lf 12684992683) (lf 12684992683)) (node (lf 15772262603) (lf 8855211861385427648542) (lf 15772262603) (lf 15772262603)) (node (lf 62129454227529) (lf 7674611224670521081870) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 711647915559436422) (lf 3260741) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 103916265447603) (lf 9372062961325334003728) (lf 103916265447603) (lf 103916265447603)) (node (lf 132505178595473) (lf 113263388508224) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507057627309) (lf 11007164452) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12282159251) (lf 3473785) (lf 12282159251) (lf 12282159251)) (node (lf 35737953542185) (lf 139650057355316) (lf 35737953542185) (lf 35737953542185)) (node (lf 1777753) (lf 747687703667327012) (lf 1777753) (lf 1777753)) (node (lf 68727597867093) (lf 8560118002699601379364) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 1597587) (lf 1711436586065690716) (lf 107764488110136) (lf 1597587)) (node (lf 1035927981061849222) (lf 13691543580) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8412634141899923931268) (lf 112162400288796) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990887) (lf 7231790286609372577804) (lf 1990887) (lf 1990887))) (node (node (lf 13624254603) (lf 3490077) (lf 13624254603) (lf 13624254603)) (node (lf 8707709974640019669132) (lf 1135030264486920288) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306960629901) (lf 9371954882630858309662) (lf 130306960629901) (lf 130306960629901)) (node (lf 128108608430249) (lf 7674701296663068655630) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 88520417992841) (lf 3424597) (lf 88520417992841) (lf 88520417992841)) (node (lf 103915996881045) (lf 92369580261406) (lf 103915996881045) (lf 103915996881045)) (node (lf 696403) (lf 1135030259721961536) (lf 696403) (lf 696403)) (node (lf 8523735147) (lf 828760198708920370) (lf 8523735147) (lf 8523735147))) (node (node (lf 1279072873654468620) (lf 3473791) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 4228276267) (lf 16643981376) (lf 4228276267) (lf 4228276267)) (node (lf 761883) (lf 129757338894444) (lf 761883) (lf 761883)) (node (lf 136905641205973) (lf 8781695104366632828964) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 13221568645) (lf 14093884496544902398014) (lf 1098992670905106512) (lf 13221568645)) (node (lf 12416524455) (lf 927831144039825438) (lf 12416524455) (lf 12416524455)) (node (lf 44535120437257) (lf 954873077803057180) (lf 44535120437257) (lf 44535120437257)) (node (lf 6778560549) (lf 97865930522636) (lf 6778560549) (lf 6778560549))) (node (node (lf 9887652997285959254020) (lf 3326247) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 16174620817) (lf 123154966773776) (lf 16174620817) (lf 16174620817)) (node (lf 131405666967695) (lf 9150485875051465343020) (lf 131405666967695) (lf 131405666967695)) (node (lf 7315742795) (lf 6789140490831622602772) (lf 7315742795) (lf 7315742795))) (node (node (lf 1204243) (lf 3490145) (lf 1204243) (lf 1204243)) (node (lf 30239992635415) (lf 100066832859176) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510330671253) (lf 8855392031758801862734) (lf 121510330671253) (lf 121510330671253)) (node (lf 1974385) (lf 130854501482606) (lf 1974385) (lf 1974385))) (node (node (lf 8191210140627843104918) (lf 13087604776) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4362592311) (lf 16913105020) (lf 4362592311) (lf 4362592311)) (node (lf 2056395) (lf 7010393326728413020168) (lf 2056395) (lf 2056395)) (node (lf 8523800691) (lf 107763280150566) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 10134610055) (lf 3285391) (lf 8781695118660283990078) (lf 10134610055)) (node (lf 368683) (lf 954863182198259747) (lf 368683) (lf 368683)) (node (lf 119310502109321) (lf 1135023662652096540) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040927463) (lf 127552744914956) (lf 16040927463) (lf 16040927463))) (node (node (lf 2080514063) (lf 3359035) (lf 2080514063) (lf 2080514063)) (node (lf 8929043885775664726162) (lf 9371720687753653223440) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62127843434513) (lf 7822320306140008218676) (lf 62127843434513) (lf 62127843434513)) (node (lf 68727060930661) (lf 855787293226024980) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10182981059645083369476) (lf 3342701) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 100617327796375) (lf 116559775957036) (lf 100617327796375) (lf 100617327796375)) (node (lf 974871) (lf 116011094360078) (lf 974871) (lf 974871)) (node (lf 16175194321) (lf 15839002732) (lf 16175194321) (lf 16175194321))) (node (node (lf 1368227) (lf 13423370312) (lf 1368227) (lf 1368227)) (node (lf 140200551833759) (lf 139653010145376) (lf 140200551833759) (lf 140200551833759)) (node (lf 16980353229) (lf 8781388844198808289288) (lf 16980353229) (lf 16980353229)) (node (lf 13872496543863466164280) (lf 1071960076816597034) (lf 13872496543863466164280) (lf 13872496543863466164280))))) (node (node (node (node (lf 1138821) (lf 1040507) (lf 12617924658) (lf 1138821)) (node (lf 3691323431) (lf 16912769148) (lf 3691323431) (lf 3691323431)) (node (lf 11953940559313576148996) (lf 1008898681950502940) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1013431976714764448) (lf 7674701293364533772296) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 900812293645844612) (lf 3457297) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 95119232770189) (lf 131955087138928) (lf 95119232770189) (lf 95119232770189)) (node (lf 8634004080183119200394) (lf 819741997895434270) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129453998121) (lf 7674647253467540111374) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1187857) (lf 3457353) (lf 1187857) (lf 1187857)) (node (lf 103915996995749) (lf 12080021532) (lf 103915996995749) (lf 103915996995749)) (node (lf 132506252353741) (lf 954876376337989696) (lf 132506252353741) (lf 132506252353741)) (node (lf 139104127393965) (lf 1044926383753330726) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 819742003734659206) (lf 3219847) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11511308765289750364200) (lf 116560447045686) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 6510288969) (lf 855775194236043302) (lf 6510288969) (lf 6510288969)) (node (lf 68727329300565) (lf 855787294299766820) (lf 68727329300565) (lf 68727329300565)))) (node (node (node (lf 1409359877) (lf 139105067180221) (lf 134152767569976) (lf 1409359877)) (node (lf 57727112241189) (lf 123156241842204) (lf 57727112241189) (lf 57727112241189)) (node (lf 5302198343) (lf 1144014369366392860) (lf 5302198343) (lf 5302198343)) (node (lf 1925315) (lf 103364831576076) (lf 1925315) (lf 1925315))) (node (node (lf 11476885643) (lf 3440927) (lf 11476885643) (lf 11476885643)) (node (lf 4228210703) (lf 1135043458626453624) (lf 4228210703) (lf 4228210703)) (node (lf 8707854109071898132620) (lf 900812289283194920) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136905372803273) (lf 114358739402766) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 114909770817679) (lf 3359063) (lf 114909770817679) (lf 114909770817679)) (node (lf 6936804533563976614036) (lf 10603724830) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1728707) (lf 1144046255204073536) (lf 1728707) (lf 1728707)) (node (lf 132507192090831) (lf 11946688562) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10551960965571011592206) (lf 10939924496) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1414197357364723738) (lf 113263120072776) (lf 1414197357364723738) (lf 1414197357364723738)) (node (lf 104576584825608356753915930) (lf 1540191) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104664461493) (lf 134151425392676) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 11074183301) (lf 140204578889967) (lf 1099005865044639848) (lf 11074183301)) (node (lf 12416524453) (lf 1135014319756378152) (lf 12416524453) (lf 12416524453)) (node (lf 99135754527527676485877828) (lf 113263388508188) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638241445) (lf 101164465455116) (lf 15638241445) (lf 15638241445))) (node (node (lf 95117487743109) (lf 3522863) (lf 95117487743109) (lf 95117487743109)) (node (lf 16107536528) (lf 139647641436176) (lf 16107536528) (lf 16107536528)) (node (lf 131405532684431) (lf 8265096202707324796972) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040960235) (lf 90169885884436) (lf 16040960235) (lf 16040960235))) (node (node (lf 10403094675) (lf 3228003) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407855638) (lf 116559507521576) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8117540287063797563540) (lf 9298239993616737894484) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129722695761) (lf 1062953976402378814) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 123705863954577) (lf 13087703092) (lf 123705863954577) (lf 123705863954577)) (node (lf 8523358271) (lf 131955220676686) (lf 8523358271) (lf 8523358271)) (node (lf 1810525) (lf 7010402333927667777544) (lf 1810525) (lf 1810525)) (node (lf 16712130803) (lf 8781695105466144456742) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 13356032135) (lf 3350935) (lf 130855037943876) (lf 13356032135)) (node (lf 94569476931722) (lf 1144021519950659638) (lf 94569476931722) (lf 94569476931722)) (node (lf 128107132035209) (lf 1144037459110920220) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577847527) (lf 720657313769357326) (lf 16577847527) (lf 16577847527))) (node (node (lf 5301723147) (lf 3522875) (lf 5301723147) (lf 5301723147)) (node (lf 31339638579237) (lf 900799095143661584) (lf 31339638579237) (lf 31339638579237)) (node (lf 62128917192721) (lf 1135007169977516086) (lf 62128917192721) (lf 62128917192721)) (node (lf 13429788191944845590572) (lf 12617678868) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 116558232961156) (lf 3375473) (lf 116558232961156) (lf 116558232961156)) (node (lf 9076653869361651925158) (lf 138550008840236) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777863) (lf 14161182740) (lf 1777863) (lf 1777863)) (node (lf 16175145169) (lf 846768000416923684) (lf 16175145169) (lf 16175145169))) (node (node (lf 29140078370853) (lf 13826023502) (lf 29140078370853) (lf 29140078370853)) (node (lf 17047216286) (lf 138555109113976) (lf 17047216286) (lf 17047216286)) (node (lf 1040479) (lf 846767998537875464) (lf 1040479) (lf 1040479)) (node (lf 136905775554793) (lf 104465013653546) (lf 136905775554793) (lf 136905775554793))))) (node (node (node (node (lf 1138823) (lf 16980599027) (lf 855787295641944120) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 17046986878) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125907840344261) (lf 900814488306286620) (lf 125907840344261) (lf 125907840344261)) (node (lf 942183) (lf 114358336749576) (lf 942183) (lf 942183))) (node (node (lf 1006739467) (lf 3227925) (lf 1006739467) (lf 1006739467)) (node (lf 15906218149) (lf 1080980466318344227) (lf 15906218149) (lf 15906218149)) (node (lf 130305886871693) (lf 927828389891932190) (lf 130305886871693) (lf 130305886871693)) (node (lf 108807751456828358694338600) (lf 855787292823371790) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 44531361882121) (lf 3359055) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702322573477) (lf 1671196) (lf 134702322573477) (lf 134702322573477)) (node (lf 123709085524113) (lf 1144027563506122816) (lf 123709085524113) (lf 123709085524113)) (node (lf 9298240007368015970476) (lf 828755800662409258) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 237595) (lf 3441021) (lf 237595) (lf 237595)) (node (lf 136901614297269) (lf 138550679928886) (lf 136901614297269) (lf 136901614297269)) (node (lf 14564368585) (lf 116011094655026) (lf 14564368585) (lf 14564368585)) (node (lf 139104933028083) (lf 1062952877159186468) (lf 139104933028083) (lf 139104933028083)))) (node (node (node (lf 2483134469) (lf 1139548161054703836) (lf 12752224318) (lf 2483134469)) (node (lf 31338833158153) (lf 136352529055772) (lf 31338833158153) (lf 31338833158153)) (node (lf 15503794375) (lf 116553870213148) (lf 15503794375) (lf 15503794375)) (node (lf 7315726437) (lf 10738565132) (lf 7315726437) (lf 7315726437))) (node (node (lf 15944059559947) (lf 3178789) (lf 15944059559947) (lf 15944059559947)) (node (lf 7449403407) (lf 94567664025616) (lf 7449403407) (lf 7449403407)) (node (lf 44535523139599) (lf 1080956277062369320) (lf 44535523139599) (lf 44535523139599)) (node (lf 9150666052579048063176) (lf 738678309751390228) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 114908697043081) (lf 3359067) (lf 114908697043081) (lf 114908697043081)) (node (lf 9002857884217955877012) (lf 116558836432926) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327403610133) (lf 7822347338732888768584) (lf 64327403610133) (lf 64327403610133)) (node (lf 140203773485263) (lf 1044936279357980728) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 88521357615247) (lf 774708755769425936) (lf 88521357615247) (lf 88521357615247)) (node (lf 12685050028) (lf 136352864600136) (lf 12685050028) (lf 12685050028)) (node (lf 1810587) (lf 14966833214) (lf 1810587) (lf 1810587)) (node (lf 9298276040563618513076) (lf 846777896155938854) (lf 9298276040563618513076) (lf 9298276040563618513076)))) (node (node (node (lf 1105927) (lf 1148555360443547838) (lf 15973449838) (lf 1105927)) (node (lf 128105521160357) (lf 1080958479508570156) (lf 128105521160357) (lf 128105521160357)) (node (lf 128106595147973) (lf 138552156323868) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443547845) (lf 1044938477039058956) (lf 16443547845) (lf 16443547845))) (node (node (lf 774698310208405636) (lf 3375413) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3691421747) (lf 1080943082922541072) (lf 3691421747) (lf 3691421747)) (node (lf 8781650092566125265038) (lf 819754092523339828) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846282987) (lf 93468420816916) (lf 16846282987) (lf 16846282987))) (node (node (lf 7748434236364146507923) (lf 3211625) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957911) (lf 138549740404776) (lf 101717107957911) (lf 101717107957911)) (node (lf 729171) (lf 9298240000213807661152) (lf 729171) (lf 729171)) (node (lf 1657386792662171728) (lf 1044949473497514064) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 123156108132496) (lf 13087719478) (lf 123156108132496) (lf 123156108132496)) (node (lf 8523341879) (lf 123159530176596) (lf 8523341879) (lf 8523341879)) (node (lf 8389369941) (lf 103364831543304) (lf 8389369941) (lf 8389369941)) (node (lf 17114783987) (lf 6789203553321033809962) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 9740061023700435124228) (lf 3227913) (lf 130855843250256) (lf 9740061023700435124228)) (node (lf 128654337392778) (lf 131948912074816) (lf 128654337392778) (lf 128654337392778)) (node (lf 8560226109437932765320) (lf 1144050653250650140) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15503777959) (lf 1062937482520002574) (lf 15503777959) (lf 15503777959))) (node (node (lf 81605370651179753903570950) (lf 3440961) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 64324987412517) (lf 1080943082922835984) (lf 64324987412517) (lf 64324987412517)) (node (lf 123709085573325) (lf 9372080996614564446262) (lf 123709085573325) (lf 123709085573325)) (node (lf 139104127639757) (lf 134150351650836) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 116560313360516) (lf 3506545) (lf 116560313360516) (lf 116560313360516)) (node (lf 9076653868811560468630) (lf 109963242962996) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2023635) (lf 116010826072120) (lf 2023635) (lf 2023635)) (node (lf 16846332147) (lf 91270471270436) (lf 16846332147) (lf 16846332147))) (node (node (lf 88255274414891845003001860) (lf 15033720928) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 175926223028280) (lf 819741997224149020) (lf 175926223028280) (lf 175926223028280)) (node (lf 2089183) (lf 846770197561163784) (lf 2089183) (lf 2089183)) (node (lf 136905641107641) (lf 127554758180906) (lf 136905641107641) (lf 136905641107641))))) (node (node (node (node (lf 1204363) (lf 1144052860663513322) (lf 1098981675520393272) (lf 1204363)) (node (lf 819747502366670982) (lf 100066497314844) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 125908377247941) (lf 98960341893148) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990885) (lf 846754804666581004) (lf 1990885) (lf 1990885))) (node (node (lf 5033517067) (lf 3375389) (lf 5033517067) (lf 5033517067)) (node (lf 103915460010125) (lf 1135023667417153620) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323533) (lf 1144001175226941470) (lf 130306155323533) (lf 130306155323533)) (node (lf 132506789404873) (lf 1062952875682791438) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1225023080250834952) (lf 3539279) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 134702859493557) (lf 16107044892) (lf 134702859493557) (lf 134702859493557)) (node (lf 8855378520966094717072) (lf 1135023662652096576) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 7584211047) (lf 1044928582776586282) (lf 7584211047) (lf 7584211047))) (node (node (lf 86871821664394) (lf 3359103) (lf 86871821664394) (lf 86871821664394)) (node (lf 1116994424628740264) (lf 13825065024) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 16711885001) (lf 14966784056) (lf 16711885001) (lf 16711885001)) (node (lf 139104664576181) (lf 7674701308757696561188) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 4630814725) (lf 9335178535360133824700) (lf 13154877508) (lf 4630814725)) (node (lf 11342766245) (lf 756694358199435294) (lf 11342766245) (lf 11342766245)) (node (lf 8486430125394151096454) (lf 138546787123228) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693637) (lf 846767998806310924) (lf 7315693637) (lf 7315693637))) (node (node (lf 80999653353768227677749252) (lf 3309861) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1360147564766478350) (lf 109960827043856) (lf 1360147564766478350) (lf 1360147564766478350)) (node (lf 100949364644900102929465358) (lf 7822320299542938452008) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9150666052579047833768) (lf 103364831641620) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 114909770817673) (lf 3375457) (lf 114909770817673) (lf 114909770817673)) (node (lf 31339772796951) (lf 138549069316126) (lf 31339772796951) (lf 31339772796951)) (node (lf 102762974726248130400632852) (lf 1080977173957705806) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1080995317913796814) (lf 107764757299268) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 105014166282383) (lf 1597468) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362592311) (lf 14228750420) (lf 4362592311) (lf 4362592311)) (node (lf 1826971) (lf 15839420524) (lf 1826971) (lf 1826971)) (node (lf 9298276040562678857908) (lf 855787294433984550) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 9597689991) (lf 3162371) (lf 8560226103384309628990) (lf 9597689991)) (node (lf 15637749897) (lf 1116999922052169780) (lf 15637749897) (lf 15637749897)) (node (lf 119311039013061) (lf 1117005965339246620) (lf 119311039013061) (lf 119311039013061)) (node (lf 1892455) (lf 12617613324) (lf 1892455) (lf 1892455))) (node (node (lf 918828891447050372) (lf 3408183) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 92487031301390908245950482) (lf 8855148803294062952464) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 62127843434569) (lf 1008905279020466228) (lf 62127843434569) (lf 62127843434569)) (node (lf 15772246187) (lf 97866467393556) (lf 15772246187) (lf 15772246187))) (node (node (lf 46732801122323) (lf 3178861) (lf 46732801122323) (lf 46732801122323)) (node (lf 135802102669479) (lf 11543248940) (lf 135802102669479) (lf 135802102669479)) (node (lf 974943) (lf 950357387305697292) (lf 974943) (lf 974943)) (node (lf 132507192107217) (lf 13959954512) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 319523) (lf 1597504) (lf 319523) (lf 319523)) (node (lf 4228309023) (lf 139652204838996) (lf 4228309023) (lf 4228309023)) (node (lf 15101305037) (lf 6789140484234552836104) (lf 15101305037) (lf 15101305037)) (node (lf 16577781943) (lf 882808892466692138) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 110510650499207) (lf 3244301) (lf 130857722298476) (lf 110510650499207)) (node (lf 59926403964941) (lf 112163609403464) (lf 59926403964941) (lf 59926403964941)) (node (lf 1663051) (lf 7379472335485979164702) (lf 1663051) (lf 1663051)) (node (lf 62129454243881) (lf 90169483231246) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 113809185431687) (lf 3547567) (lf 113809185431687) (lf 113809185431687)) (node (lf 64325255864341) (lf 918844284810625040) (lf 64325255864341) (lf 64325255864341)) (node (lf 132505178595529) (lf 1008916274136809536) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507057823949) (lf 828752502127525924) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 2080563207) (lf 3375481) (lf 2080563207) (lf 2080563207)) (node (lf 66524279136309) (lf 123157382692916) (lf 66524279136309) (lf 66524279136309)) (node (lf 2023623) (lf 122609506451536) (lf 2023623) (lf 2023623)) (node (lf 2007157) (lf 846774597486788644) (lf 2007157) (lf 2007157))) (node (node (lf 99517145063557) (lf 16107462768) (lf 99517145063557) (lf 99517145063557)) (node (lf 1597507) (lf 954849988058529820) (lf 1597507) (lf 1597507)) (node (lf 12986944728738600517712) (lf 8781478916191355863048) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1121531563521802424) (lf 846777896961245234) (lf 1121531563521802424) (lf 1121531563521802424)))))) (node (node (node (node (node (lf 90117) (lf 8523849851) (lf 855787295239290930) (lf 90117)) (node (lf 8412526037914533249156) (lf 16643981379) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1663171) (lf 900812289282998300) (lf 1663171) (lf 1663171)) (node (lf 123709622460577) (lf 1071960074534895624) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 756683911430455428) (lf 3375377) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11611234445) (lf 1135017070347386952) (lf 11611234445) (lf 11611234445)) (node (lf 13758980235) (lf 9150359766565317345310) (lf 13758980235) (lf 13758980235)) (node (lf 66527500738633) (lf 93468018163726) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 927820697673220230) (lf 3293509) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 101716973740197) (lf 10603446300) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709085556937) (lf 123158993305664) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104127590605) (lf 765703206855852070) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10671546503) (lf 3506553) (lf 10671546503) (lf 10671546503)) (node (lf 66524816023605) (lf 12214337590) (lf 66524816023605) (lf 66524816023605)) (node (lf 6510288981) (lf 116011094540324) (lf 6510288981) (lf 6510288981)) (node (lf 68727597867061) (lf 8781478931584518651940) (lf 68727597867061) (lf 68727597867061)))) (node (node (node (lf 7158066364012550996100) (lf 14020088513050675347548) (lf 9002947957855609290808) (lf 7158066364012550996100)) (node (lf 1384489) (lf 13691805724) (lf 1384489) (lf 1384489)) (node (lf 8412670170696942895236) (lf 954863182198259740) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892547) (lf 81373255860236) (lf 1892547) (lf 1892547))) (node (node (lf 10403045515) (lf 3522845) (lf 10403045515) (lf 10403045515)) (node (lf 4228210727) (lf 1144037463741677664) (lf 4228210727) (lf 4228210727)) (node (lf 8707854109071898132676) (lf 9372062969021915398174) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136905372803301) (lf 107761669537806) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9731956873) (lf 3473749) (lf 9731956873) (lf 9731956873)) (node (lf 134702859460773) (lf 94568603549726) (lf 134702859460773) (lf 134702859460773)) (node (lf 680003) (lf 1144037459110920256) (lf 680003) (lf 680003)) (node (lf 8523735119) (lf 103366039699506) (lf 8523735119) (lf 8523735119))) (node (node (lf 10478164980977407000588) (lf 3506559) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1414164371210584090) (lf 16912449600) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 1007691) (lf 134154580099188) (lf 1007691) (lf 1007691)) (node (lf 136905641205941) (lf 127554355527716) (lf 136905641205941) (lf 136905641205941)))) (node (node (node (lf 10000375941) (lf 14093884496544365527102) (lf 13960183888) (lf 10000375941)) (node (lf 11342766217) (lf 954870333990141982) (lf 11342766217) (lf 11342766217)) (node (lf 57729259970569) (lf 1008916274136809500) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906709733) (lf 846777894411108364) (lf 15906709733) (lf 15906709733))) (node (node (lf 9887652997286160605188) (lf 3391789) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 11544101008) (lf 131951059927056) (lf 11544101008) (lf 11544101008)) (node (lf 131405532717255) (lf 1144026467081895980) (lf 131405532717255) (lf 131405532717255)) (node (lf 7315742763) (lf 846766899831537684) (lf 7315742763) (lf 7315742763))) (node (node (lf 3422724115) (lf 3514795) (lf 3422724115) (lf 3422724115)) (node (lf 65424633258023) (lf 11274813480) (lf 65424633258023) (lf 65424633258023)) (node (lf 134705007206549) (lf 9371900865823608832078) (lf 134705007206549) (lf 134705007206549)) (node (lf 62129856946281) (lf 1540256) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 8191210140627843104910) (lf 11544059948) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 35738356211743) (lf 17047322750) (lf 35738356211743) (lf 35738356211743)) (node (lf 1663131) (lf 7231754255613330292744) (lf 1663131) (lf 1663131)) (node (lf 8523800679) (lf 8560226090190170095654) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 11208351879) (lf 3293443) (lf 127556100358206) (lf 11208351879)) (node (lf 352267) (lf 954863182198366262) (lf 352267) (lf 352267)) (node (lf 128106595131529) (lf 1144030862041055260) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577798375) (lf 129751768203276) (lf 16577798375) (lf 16577798375))) (node (node (lf 43432789811215) (lf 3391803) (lf 43432789811215) (lf 43432789811215)) (node (lf 1089970077883973778) (lf 918833289694183440) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 62128917192777) (lf 9371954894725486215220) (lf 62128917192777) (lf 62128917192777)) (node (lf 68727060930605) (lf 936852086518841364) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 117110136283283) (lf 3211631) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015642742935) (lf 123156845821996) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038938879508502) (lf 116009215361044) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 132507057856721) (lf 15973220462) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1400995) (lf 1671331) (lf 1400995) (lf 1400995)) (node (lf 12819284126) (lf 136355548954736) (lf 12819284126) (lf 12819284126)) (node (lf 1135030266232471756) (lf 90169080578056) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 13872496543863466033208) (lf 1098981674580869162) (lf 13872496543863466033208) (lf 13872496543863466033208))))) (node (node (node (node (lf 1204357) (lf 1007731) (lf 104465550524466) (lf 1204357)) (node (lf 30239321546759) (lf 16912449603) (lf 30239321546759) (lf 30239321546759)) (node (lf 97926681115941660810297348) (lf 1080956277062172700) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1013431976714698912) (lf 8560145008904202862600) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 900812294115631238) (lf 3522835) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 130303739125901) (lf 136353133650040) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912724082885) (lf 8264961087021922041886) (lf 114912724082885) (lf 114912724082885)) (node (lf 66527500509225) (lf 846777894545326094) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 9346855575561) (lf 3244363) (lf 9346855575561) (lf 9346855575561)) (node (lf 103915996995733) (lf 12214255644) (lf 103915996995733) (lf 103915996995733)) (node (lf 123709085556881) (lf 1008919572671742016) (lf 123709085556881) (lf 123709085556881)) (node (lf 9298240007368016167116) (lf 1062940782262845478) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1269787) (lf 3375485) (lf 1269787) (lf 1269787)) (node (lf 11511308769138242404392) (lf 123157516910646) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 8120967257) (lf 11140849702) (lf 8120967257) (lf 8120967257)) (node (lf 68727329169461) (lf 882808892064038948) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 2483101701) (lf 139104664527037) (lf 936853188714823742) (lf 2483101701)) (node (lf 31338833174537) (lf 123158389325852) (lf 31338833174537) (lf 31338833174537)) (node (lf 6912811079) (lf 109955995140124) (lf 6912811079) (lf 6912811079)) (node (lf 1925283) (lf 882793497290637324) (lf 1925283) (lf 1925283))) (node (node (lf 13624500363) (lf 3473695) (lf 13624500363) (lf 13624500363)) (node (lf 7449600043) (lf 9663905808) (lf 7449600043) (lf 7449600043)) (node (lf 8707854107422429315212) (lf 112161460846632) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136905372803241) (lf 127552879132686) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 14026940559) (lf 3424599) (lf 14026940559) (lf 14026940559)) (node (lf 9002857885867424759972) (lf 109961766567966) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1990867) (lf 1135043453861691456) (lf 1990867) (lf 1990867)) (node (lf 140203907735783) (lf 103366442352696) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10551960982613777399830) (lf 13087408144) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1414197356559417370) (lf 116561655005256) (lf 1414197356559417370) (lf 1414197356559417370)) (node (lf 1810643) (lf 1827004) (lf 1810643) (lf 1810643)) (node (lf 139104664330421) (lf 846770199574429734) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 13221666949) (lf 140204578824383) (lf 15570796648) (lf 13221666949)) (node (lf 11342749833) (lf 810742501865848876) (lf 11342749833) (lf 11342749833)) (node (lf 99135754527523827993837576) (lf 116561923440668) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16443613413) (lf 855787292689154060) (lf 16443613413) (lf 16443613413))) (node (node (lf 112709673787525) (lf 3162419) (lf 112709673787525) (lf 112709673787525)) (node (lf 16107503760) (lf 711647907975233552) (lf 16107503760) (lf 16107503760)) (node (lf 8781650092566125297862) (lf 9150593961442522431532) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846266603) (lf 8560036929110215540756) (lf 16846266603) (lf 16846266603))) (node (node (lf 12013707411) (lf 3309923) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407757334) (lf 123156577386536) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9003002018649834406036) (lf 9372026969911710318676) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13577312605488510992464) (lf 12751994942) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10805821584) (lf 12214255651) (lf 10805821584) (lf 10805821584)) (node (lf 69823350956063) (lf 136353267253326) (lf 69823350956063) (lf 69823350956063)) (node (lf 6510321749) (lf 6124985639985762959368) (lf 6510321749) (lf 6510321749)) (node (lf 17114800375) (lf 127554489745446) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 7305658333200028598407) (lf 3514795) (lf 9003056057440805912656) (lf 7305658333200028598407)) (node (lf 128654404575394) (lf 109962102112320) (lf 128654404575394) (lf 128654404575394)) (node (lf 128107668906121) (lf 1117024657037197340) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040911047) (lf 846758103335731214) (lf 16040911047) (lf 16040911047))) (node (node (lf 2080497671) (lf 3350935) (lf 2080497671) (lf 2080497671)) (node (lf 31339638579221) (lf 112159850233872) (lf 31339638579221) (lf 31339638579221)) (node (lf 12396644407632502259728) (lf 1144014369366474806) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 13429788193594314358828) (lf 104463537258516) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 116560313360530) (lf 3408241) (lf 116560313360530) (lf 116560313360530)) (node (lf 9076653869361651925142) (lf 139649520484396) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2023641) (lf 122606553661476) (lf 2023641) (lf 2023641)) (node (lf 1085498367919587536) (lf 7674593222366639472676) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 88253503491431971867082756) (lf 14228414548) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139650796011678) (lf 139654620758136) (lf 139650796011678) (lf 139650796011678)) (node (lf 778271) (lf 8560036922513145774088) (lf 778271) (lf 778271)) (node (lf 136905775456441) (lf 107763548586026) (lf 136905775456441) (lf 136905775456441))))) (node (node (node (node (lf 1204359) (lf 16980599019) (lf 882808893406216248) (lf 1204359)) (node (lf 100616656707719) (lf 17046683715) (lf 100616656707719) (lf 100616656707719)) (node (lf 112713432342661) (lf 954857684640038940) (lf 112713432342661) (lf 112713432342661)) (node (lf 106994141370981130044981282) (lf 8781695088973470040072) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 2885787659) (lf 3277077) (lf 2885787659) (lf 2885787659)) (node (lf 12684992653) (lf 1080980466318344259) (lf 12684992653) (lf 12684992653)) (node (lf 121510062301381) (lf 954849988058808350) (lf 121510062301381) (lf 121510062301381)) (node (lf 108807751488355205487591464) (lf 882808890587643918) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 10035389073414974177288) (lf 3408207) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 134702322573461) (lf 13825064988) (lf 134702322573461) (lf 134702322573461)) (node (lf 132505178546321) (lf 1008922871206674496) (lf 132505178546321) (lf 132505178546321)) (node (lf 9298240007367613317292) (lf 103365502828586) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 253979) (lf 3473789) (lf 253979) (lf 253979)) (node (lf 136901614297257) (lf 139650191573046) (lf 136901614297257) (lf 136901614297257)) (node (lf 16711885013) (lf 1062965522482430002) (lf 16711885013) (lf 16711885013)) (node (lf 136905641320661) (lf 1071960076413943844) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 4630618117) (lf 1139548161054703804) (lf 936856487249707076) (lf 4630618117)) (node (lf 57728185999397) (lf 138551552344092) (lf 57728185999397) (lf 57728185999397)) (node (lf 13490512007) (lf 123151745286172) (lf 13490512007) (lf 13490512007)) (node (lf 7047258181) (lf 846766899294666764) (lf 7047258181) (lf 7047258181))) (node (node (lf 24740957888523) (lf 3195173) (lf 24740957888523) (lf 24740957888523)) (node (lf 7449600015) (lf 98965710602256) (lf 7449600015) (lf 7449600015)) (node (lf 61028331806735) (lf 1116985074618204200) (lf 61028331806735) (lf 61028331806735)) (node (lf 9150666052579048063144) (lf 765699907515662356) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 10805715085) (lf 3391835) (lf 10805715085) (lf 10805715085)) (node (lf 9002857885867424645268) (lf 123155906297886) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327135043605) (lf 8265096218100487585864) (lf 64327135043605) (lf 64327135043605)) (node (lf 140203773452495) (lf 1062950677867495480) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 105014166282395) (lf 89619861864464) (lf 105014166282395) (lf 105014166282395)) (node (lf 16912982196) (lf 138551887888456) (lf 16912982196) (lf 16912982196)) (node (lf 1827027) (lf 1062965523690389572) (lf 1827027) (lf 1827027)) (node (lf 9298276040563618382004) (lf 8560118003799113007142) (lf 9298276040563618382004) (lf 9298276040563618382004)))) (node (node (node (lf 1006706695) (lf 1148555359906676926) (lf 16376103028) (lf 1006706695)) (node (lf 128104447385737) (lf 1116999921515298860) (lf 128104447385737) (lf 128104447385737)) (node (lf 110514274869385) (lf 139651667968028) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443547813) (lf 1062952875548573708) (lf 16443547813) (lf 16443547813))) (node (node (lf 918813498284261508) (lf 3391797) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 30240126951443) (lf 1143993478645252112) (lf 30240126951443) (lf 30240126951443)) (node (lf 8781650092016033906830) (lf 9150404814656219037748) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943819) (lf 6789203541226405904404) (lf 16040943819) (lf 16040943819))) (node (node (lf 1220629) (lf 3228009) (lf 1220629) (lf 1220629)) (node (lf 105015777091751) (lf 139649252048936) (lf 105015777091751) (lf 105015777091751)) (node (lf 729159) (lf 9372081019704308629600) (lf 729159) (lf 729159)) (node (lf 1657386792662138960) (lf 1062963872007028816) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 123156108132496) (lf 524323) (lf 123156108132496) (lf 123156108132496)) (node (lf 516127) (lf 131955623329876) (lf 516127) (lf 516127)) (node (lf 6241820701) (lf 1062937482117349384) (lf 6241820701) (lf 6241820701)) (node (lf 16577880247) (lf 846774597889441834) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 79791760605864921497911300) (lf 3293449) (lf 134154378182736) (lf 79791760605864921497911300)) (node (lf 1417261) (lf 136350381572160) (lf 1417261) (lf 1417261)) (node (lf 8560262138234951729288) (lf 1144052852273938460) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9076870068535266164902) (lf 10738581518) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 87420906365067) (lf 3473729) (lf 87420906365067) (lf 87420906365067)) (node (lf 64324987412501) (lf 1116971880478670864) (lf 64324987412501) (lf 64324987412501)) (node (lf 132505178595533) (lf 112163608395840) (lf 132505178595533) (lf 132505178595533)) (node (lf 139104127639725) (lf 747687708834709540) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1237015) (lf 3539313) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 13691682868) (lf 1515577) (lf 1515577)) (node (lf 1728663) (lf 14161510560) (lf 1728663) (lf 1728663)) (node (lf 16443662515) (lf 846770199440212004) (lf 16443662515) (lf 16443662515))) (node (node (lf 88255274414894044026257412) (lf 15033172035) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 21475369022) (lf 86865713807388) (lf 21475369022) (lf 21475369022)) (node (lf 1826975) (lf 8560090965708674318344) (lf 1826975) (lf 1826975)) (node (lf 136904835801273) (lf 129753781469226) (lf 136904835801273) (lf 136904835801273))))) (node (node (node (node (lf 1335435) (lf 2072701) (lf 12617973816) (lf 1335435)) (node (lf 1035927981128999074) (lf 107214597963804) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 117111747289221) (lf 1116991671687872540) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876163) (lf 7010402336126691033100) (lf 1876163) (lf 1876163))) (node (node (lf 9597722763) (lf 3391773) (lf 9597722763) (lf 9597722763)) (node (lf 130304812884133) (lf 1144030866671910996) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306960629957) (lf 8855337962174994251806) (lf 130306960629957) (lf 130306960629957)) (node (lf 132506789404841) (lf 1071960074937548814) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 79724190736521) (lf 3178833) (lf 79724190736521) (lf 79724190736521)) (node (lf 101716973625493) (lf 16643981340) (lf 101716973625493) (lf 101716973625493)) (node (lf 8855446076609906966672) (lf 1144030862041055296) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 69826572574799) (lf 1062942981286101034) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1279038238836817932) (lf 3383707) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 136351858475188) (lf 14227767360) (lf 136351858475188) (lf 136351858475188)) (node (lf 1117015867454554312) (lf 116011631607876) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 139104933028069) (lf 104464611000356) (lf 139104933028069) (lf 139104933028069)))) (node (node (node (lf 9463472261) (lf 1139544861982818492) (lf 1044949475376562256) (lf 9463472261)) (node (lf 101716168335525) (lf 774708756708950046) (lf 101716168335525) (lf 101716168335525)) (node (lf 1646665) (lf 139646432968732) (lf 1646665) (lf 1646665)) (node (lf 7315693605) (lf 91268860657676) (lf 7315693605) (lf 7315693605))) (node (node (lf 9887580933094851559428) (lf 3326245) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11611218065) (lf 13691387920) (lf 11611218065) (lf 11611218065)) (node (lf 100949364644900102929432590) (lf 918834391084875820) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9150666052578913616040) (lf 1062937482922655764) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 14026940553) (lf 3408225) (lf 14026940553) (lf 14026940553)) (node (lf 34638441930791) (lf 139648580960286) (lf 34638441930791) (lf 34638441930791)) (node (lf 134704738771141) (lf 1080987069562355808) (lf 134704738771141) (lf 134704738771141)) (node (lf 1144046262788374734) (lf 114361827065936) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 105014032031887) (lf 10940039198) (lf 105014032031887) (lf 105014032031887)) (node (lf 532543) (lf 15034056800) (lf 532543) (lf 532543)) (node (lf 1728715) (lf 16376291444) (lf 1728715) (lf 1728715)) (node (lf 2023543) (lf 1044938478783889446) (lf 2023543) (lf 2023543)))) (node (node (node (lf 10134560903) (lf 3195139) (lf 8707800055974254477374) (lf 10134560903)) (node (lf 128105521160329) (lf 1135014320561684532) (lf 128105521160329) (lf 128105521160329)) (node (lf 128107132035269) (lf 1144027563506122780) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449944167) (lf 7674701295563557027852) (lf 7449944167) (lf 7449944167))) (node (node (lf 918828891648401540) (lf 3506487) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 133602945179827) (lf 756683906530738192) (lf 133602945179827) (lf 133602945179827)) (node (lf 44535523123217) (lf 1116991671687970868) (lf 44535523123217) (lf 44535523123217)) (node (lf 9224444023324234301610) (lf 846777894947979284) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 29139004465157) (lf 3195245) (lf 29139004465157) (lf 29139004465157)) (node (lf 105015642841255) (lf 109962706092076) (lf 105015642841255) (lf 105015642841255)) (node (lf 778263) (lf 116011094343692) (lf 778263) (lf 778263)) (node (lf 16175194349) (lf 1062977066146562152) (lf 16175194349) (lf 16175194349))) (node (node (lf 352291) (lf 13422362659) (lf 352291) (lf 352291)) (node (lf 8523341879) (lf 131956428636256) (lf 8523341879) (lf 8523341879)) (node (lf 16980386013) (lf 846766899026231304) (lf 16980386013) (lf 16980386013)) (node (lf 2039929) (lf 936852087995236394) (lf 2039929) (lf 2039929)))) (node (node (node (lf 110512261111943) (lf 3260685) (lf 134156257230956) (lf 110512261111943)) (node (lf 59926403915789) (lf 954873085252239432) (lf 59926403915789) (lf 59926403915789)) (node (lf 7181295691) (lf 918828892587130910) (lf 7181295691) (lf 7181295691)) (node (lf 66527500755017) (lf 846767998940528654) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 113810124972175) (lf 3178821) (lf 113810124972175) (lf 113810124972175)) (node (lf 64324987297813) (lf 927853683088670736) (lf 64324987297813) (lf 64324987297813)) (node (lf 114912858284177) (lf 1080973869248479296) (lf 114912858284177) (lf 114912858284177)) (node (lf 132507057823917) (lf 103365100175396) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3691241495) (lf 3408249) (lf 3691241495) (lf 3691241495)) (node (lf 35737953558569) (lf 131953475846196) (lf 35737953558569) (lf 35737953558569)) (node (lf 1630359) (lf 134155385176180) (lf 1630359) (lf 1630359)) (node (lf 68727597867123) (lf 9002812838871671652388) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 99517413499013) (lf 16107044931) (lf 99517413499013) (lf 99517413499013)) (node (lf 565315) (lf 1008893184392282140) (lf 565315) (lf 565315)) (node (lf 1585320401457348696) (lf 101164197019656) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9187586568371679461560) (lf 8560118010396182773810) (lf 9187586568371679461560) (lf 9187586568371679461560)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 8389615723) (lf 1071960077353467954) (lf 77978150488493595035746308)) (node (lf 8412526040113556504708) (lf 16644595832) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1613893) (lf 112161460650012) (lf 1613893) (lf 1613893)) (node (lf 1013431976714764496) (lf 12617580552) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 900799099506311300) (lf 3408145) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 15906218155) (lf 1144024269602144328) (lf 15906218155) (lf 15906218155)) (node (lf 15772278987) (lf 9371720695450234617886) (lf 15772278987) (lf 15772278987)) (node (lf 66528037642313) (lf 6789203537927871021070) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 927828394321764490) (lf 3342661) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 101716973740181) (lf 11274616860) (lf 101716973740181) (lf 101716973740181)) (node (lf 132505178579145) (lf 131955086458944) (lf 132505178579145) (lf 132505178579145)) (node (lf 139104127590573) (lf 828753601639153702) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12282224791) (lf 3539321) (lf 12282224791) (lf 12282224791)) (node (lf 66524279119913) (lf 109963377180726) (lf 66524279119913) (lf 66524279119913)) (node (lf 5973385289) (lf 122608164306980) (lf 5973385289) (lf 5973385289)) (node (lf 66528306044981) (lf 9002839860469435924516) (lf 66528306044981) (lf 66528306044981)))) (node (node (node (lf 1089541) (lf 139105067245805) (lf 127555697705016) (lf 1089541)) (node (lf 31338833174565) (lf 116559171977244) (lf 31338833174565) (lf 31338833174565)) (node (lf 8412670172895966150788) (lf 1008906378532012060) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892515) (lf 747685508469276684) (lf 1892515) (lf 1892515))) (node (node (lf 11476787339) (lf 3359007) (lf 11476787339) (lf 11476787339)) (node (lf 2886000655) (lf 1117024662070427760) (lf 2886000655) (lf 2886000655)) (node (lf 8117504253868195217548) (lf 918833291304796200) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136904835899561) (lf 8707800029585975410702) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 114908697059465) (lf 3490133) (lf 114908697059465) (lf 114908697059465)) (node (lf 134702859460757) (lf 98966650126366) (lf 134702859460757) (lf 134702859460757)) (node (lf 679955) (lf 1117024657037197376) (lf 679955) (lf 679955)) (node (lf 110621361578709332567834702) (lf 936846589766008882) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1279072873654419468) (lf 3539327) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1414197357364789290) (lf 17046683712) (lf 1414197357364789290) (lf 1414197357364789290)) (node (lf 614427) (lf 1540179) (lf 614427) (lf 614427)) (node (lf 136905641074869) (lf 129753378816036) (lf 136905641074869) (lf 136905641074869)))) (node (node (node (lf 11074117765) (lf 14093884494345342271550) (lf 1062977068025610344) (lf 11074117765)) (node (lf 15637749927) (lf 1008895937332641822) (lf 15637749927) (lf 15637749927)) (node (lf 57729796874249) (lf 1080973869248479260) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443580645) (lf 7010591487311040937996) (lf 16443580645) (lf 16443580645))) (node (node (lf 112709673787531) (lf 3359023) (lf 112709673787531) (lf 112709673787531)) (node (lf 16107536552) (lf 136349106503696) (lf 16107536552) (lf 16107536552)) (node (lf 113813078204559) (lf 8265069181109560524844) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449960523) (lf 7231862348601457147924) (lf 7449960523) (lf 7449960523))) (node (node (lf 82814444134824463330082835) (lf 3539297) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 93694038668630720082395158) (lf 109962437656616) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134704470204565) (lf 8855446078252865290324) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129856946257) (lf 936853186835775550) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 8191210140627843072142) (lf 13087637548) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 69823350956087) (lf 116562057658446) (lf 69823350956087) (lf 69823350956087)) (node (lf 2056347) (lf 6124958618387998687240) (lf 2056347) (lf 2056347)) (node (lf 8523800631) (lf 8781587019075087368230) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 13355835527) (lf 3318163) (lf 8781713133058793504830) (lf 13355835527)) (node (lf 876587) (lf 1135007172595253302) (lf 876587) (lf 876587)) (node (lf 128107668971721) (lf 1080987063388209180) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638257863) (lf 130851279847436) (lf 15638257863) (lf 15638257863))) (node (node (lf 5301739535) (lf 3440955) (lf 5301739535) (lf 5301739535)) (node (lf 1089971177395601554) (lf 7600869285471334072336) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 53331750363153) (lf 1008906378532094006) (lf 53331750363153) (lf 53331750363153)) (node (lf 110016824881924623630630956) (lf 1062952876085444628) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 117110136283269) (lf 3244399) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802505322663) (lf 131952938975276) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777875) (lf 116011094409236) (lf 1777875) (lf 1777875)) (node (lf 16175177961) (lf 16375873652) (lf 16175177961) (lf 16175177961))) (node (node (lf 1466531) (lf 1671363) (lf 1466531) (lf 1466531)) (node (lf 17047216310) (lf 138554572243056) (lf 17047216310) (lf 17047216310)) (node (lf 794719) (lf 6567788562548890320904) (lf 794719) (lf 794719)) (node (lf 13872496543862660726840) (lf 12617859114) (lf 13872496543862660726840) (lf 13872496543862660726840))))) (node (node (node (node (lf 1335429) (lf 1007723) (lf 127555295051826) (lf 1335429)) (node (lf 3691307015) (lf 16913031292) (lf 3691307015) (lf 3691307015)) (node (lf 11953940565910645915652) (lf 1116985074618007580) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1013431976446263456) (lf 104462731952136) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 900812294115631236) (lf 3178773) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 12684992677) (lf 1008919579315667022) (lf 12684992677) (lf 12684992677)) (node (lf 130305886871749) (lf 9371765731446508404766) (lf 130305886871749) (lf 130305886871749)) (node (lf 108807751488355205487820840) (lf 7674674275065304383502) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 44531361898509) (lf 3293515) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702859460787) (lf 524316) (lf 134702859460787) (lf 134702859460787)) (node (lf 132505178579089) (lf 1080977167783411776) (lf 132505178579089) (lf 132505178579089)) (node (lf 9298240007368016167084) (lf 11141382182) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 2080612379) (lf 3391869) (lf 2080612379) (lf 2080612379)) (node (lf 11511308769138242388008) (lf 131953610063926) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 8120901705) (lf 122608164356138) (lf 8120901705) (lf 8120901705)) (node (lf 112434676557187077582389300) (lf 936852087592583204) (lf 112434676557187077582389300) (lf 112434676557187077582389300)))) (node (node (node (lf 4630585349) (lf 139104664395965) (lf 1044939579771912254) (lf 4630585349)) (node (lf 57728185999399) (lf 131954482479132) (lf 57728185999399) (lf 57728185999399)) (node (lf 6912794631) (lf 13690732572) (lf 6912794631) (lf 6912794631)) (node (lf 1990851) (lf 1044923083876270092) (lf 1990851) (lf 1990851))) (node (node (lf 7453250302387237781643) (lf 3490079) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7449436175) (lf 86871082516496) (lf 7449436175) (lf 7449436175)) (node (lf 8707854109071898083468) (lf 927833887450071080) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132506789159081) (lf 129751902421006) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 88520417976457) (lf 3473751) (lf 88520417976457) (lf 88520417976457)) (node (lf 9002857885867424759956) (lf 13691502622) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1728659) (lf 1144050653250650176) (lf 1728659) (lf 1728659)) (node (lf 132507192058063) (lf 855785095008075832) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10551960982613777399822) (lf 89619861569552) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 11585104751532353863706) (lf 123158724870216) (lf 11585104751532353863706) (lf 11585104751532353863706)) (node (lf 1810635) (lf 936853181668393022) (lf 1810635) (lf 1810635)) (node (lf 134705544077493) (lf 93469628776486) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 13221798021) (lf 140204310388927) (lf 1071986466303623276) (lf 13221798021)) (node (lf 15637749925) (lf 878300894926897196) (lf 15637749925) (lf 15637749925)) (node (lf 99135754527527676485877768) (lf 123158993305628) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906676933) (lf 882808890453426188) (lf 15906676933) (lf 15906676933))) (node (node (lf 112711552868493) (lf 3309875) (lf 112711552868493) (lf 112711552868493)) (node (lf 131952939434128) (lf 79169132396560) (lf 131952939434128) (lf 131952939434128)) (node (lf 8191291231262545068174) (lf 9371954890327439704108) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15906726091) (lf 91269397528596) (lf 15906726091) (lf 15906726091))) (node (node (lf 12013723795) (lf 3342691) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091763) (lf 131952670539816) (lf 105015777091763) (lf 105015777091763)) (node (lf 9002984002601856041108) (lf 9298276022413756923988) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1657386792662171752) (lf 1062957274937262148) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 123156108132496) (lf 12215148598) (lf 123156108132496) (lf 123156108132496)) (node (lf 516151) (lf 138552290541646) (lf 516151) (lf 516151)) (node (lf 8389402717) (lf 846758102933078024) (lf 8389402717) (lf 8389402717)) (node (lf 16712130791) (lf 129753513033766) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1122313) (lf 3178761) (lf 127557308317776) (lf 1122313)) (node (lf 1053936882281627786) (lf 13691543616) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8560262142083443769540) (lf 1135039055815114780) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040911015) (lf 81373390077966) (lf 16040911015) (lf 16040911015))) (node (node (lf 5301723143) (lf 3375425) (lf 5301723143) (lf 5301723143)) (node (lf 64325255864371) (lf 927820693310537744) (lf 64325255864371) (lf 64325255864371)) (node (lf 12396716465226540187664) (lf 7822347328837284118582) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 139104396091627) (lf 107762072190996) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 954862087049461892) (lf 3457393) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9076626847213796245654) (lf 100067638165556) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777815) (lf 116010423418930) (lf 1777815) (lf 1777815)) (node (lf 1990771) (lf 8560036937906308562980) (lf 1990771) (lf 1990771))) (node (node (lf 88255274414894044227608610) (lf 14228676692) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 175926223028280) (lf 139654889193596) (lf 175926223028280) (lf 175926223028280)) (node (lf 1843423) (lf 8781397851398063046664) (lf 1843423) (lf 1843423)) (node (lf 136905641238745) (lf 8781587021274110623786) (lf 136905641238745) (lf 136905641238745))))) (node (node (node (node (lf 1335431) (lf 17114816755) (lf 1044938479991849016) (lf 1335431)) (node (lf 127005875314855) (lf 17047249022) (lf 127005875314855) (lf 127005875314855)) (node (lf 125908377215173) (lf 1080958476085461020) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892581) (lf 127552476479496) (lf 1892581) (lf 1892581))) (node (node (lf 5033271307) (lf 3293461) (lf 5033271307) (lf 5033271307)) (node (lf 15906349229) (lf 1080980471888609364) (lf 15906349229) (lf 15906349229)) (node (lf 130306155323589) (lf 1008893184392560670) (lf 130306155323589) (lf 130306155323589)) (node (lf 108807751488355205353373736) (lf 936852086116188174) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1225023080250851340) (lf 3457359) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 103916265447589) (lf 14227767324) (lf 103916265447589) (lf 103916265447589)) (node (lf 132506252353681) (lf 1080980466318344256) (lf 132506252353681) (lf 132506252353681)) (node (lf 1957999) (lf 882798996190953514) (lf 1957999) (lf 1957999))) (node (node (lf 10671579283) (lf 3506557) (lf 10671579283) (lf 10671579283)) (node (lf 136901614280873) (lf 13422362688) (lf 136901614280873) (lf 136901614280873)) (node (lf 15101272265) (lf 116011094704184) (lf 15101272265) (lf 15101272265)) (node (lf 136905641320629) (lf 1098981674178215972) (lf 136905641320629) (lf 136905641320629)))) (node (node (node (lf 2483200005) (lf 1139548161054572732) (lf 1044942878306795588) (lf 2483200005)) (node (lf 57727112224777) (lf 139648916504604) (lf 57727112224777) (lf 57727112224777)) (node (lf 15503843527) (lf 131948912050204) (lf 15503843527) (lf 15503843527)) (node (lf 7047258149) (lf 7231862344203410636812) (lf 7047258149) (lf 7047258149))) (node (node (lf 24740957921293) (lf 3227941) (lf 24740957921293) (lf 24740957921293)) (node (lf 1360147564766511142) (lf 100065222246416) (lf 1360147564766511142) (lf 1360147564766511142)) (node (lf 100949364644900102929465414) (lf 1134999473396121640) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8855486620552901755048) (lf 801728704534691860) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 14026940557) (lf 3440987) (lf 14026940557) (lf 14026940557)) (node (lf 1499191) (lf 131951999451166) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632900) (lf 8855392028460266979400) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9372026984762366017742) (lf 12349341752) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 88521357582479) (lf 107212047908880) (lf 88521357582479) (lf 88521357582479)) (node (lf 16912982188) (lf 139651399532616) (lf 16912982188) (lf 16912982188)) (node (lf 1827019) (lf 14161576004) (lf 1827019) (lf 1827019)) (node (lf 9150688575524852891828) (lf 8781478932684030279718) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 2617319431) (lf 1148553160883421374) (lf 8560172060188781084734) (lf 2617319431)) (node (lf 12416524425) (lf 1144008874291871788) (lf 12416524425) (lf 12416524425)) (node (lf 128107132035271) (lf 1008919572671741980) (lf 128107132035271) (lf 128107132035271)) (node (lf 15369543845) (lf 1071960074803331084) (lf 15369543845) (lf 15369543845))) (node (node (lf 7527046280383705464964) (lf 3522869) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3691405331) (lf 711647910256951312) (lf 3691405331) (lf 3691405331)) (node (lf 1712209) (lf 112162266153012) (lf 1712209) (lf 1712209)) (node (lf 16040943787) (lf 846774596413046804) (lf 16040943787) (lf 16040943787))) (node (node (lf 29139004465171) (lf 3309929) (lf 29139004465171) (lf 29139004465171)) (node (lf 105015777091735) (lf 98967589650476) (lf 105015777091735) (lf 105015777091735)) (node (lf 974937) (lf 116011094310920) (lf 974937) (lf 974937)) (node (lf 1657386792527921232) (lf 1071971071261786192) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 15033704592) (lf 1335360) (lf 15033704592) (lf 15033704592)) (node (lf 1040447) (lf 136353669906516) (lf 1040447) (lf 1040447)) (node (lf 8389369885) (lf 10738532360) (lf 8389369885) (lf 8389369885)) (node (lf 17114783975) (lf 101166478721066) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 9740205152082650513412) (lf 3326217) (lf 130857453863016) (lf 9740205152082650513412)) (node (lf 24741897609229) (lf 136347495456832) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560262142083443769480) (lf 756691603112132638) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1908841) (lf 846766899428884494) (lf 1908841) (lf 1908841))) (node (node (lf 113809185431691) (lf 3506497) (lf 113809185431691) (lf 113809185431691)) (node (lf 31339638464533) (lf 1134986279256588304) (lf 31339638464533) (lf 31339638464533)) (node (lf 114912858316945) (lf 927851479636181056) (lf 114912858316945) (lf 114912858316945)) (node (lf 130307900154029) (lf 765702107344224292) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 2080563219) (lf 3277173) (lf 2080563219) (lf 2080563219)) (node (lf 35737953558581) (lf 113261777895476) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827015) (lf 14966816928) (lf 1827015) (lf 1827015)) (node (lf 16846315699) (lf 93469494558756) (lf 16846315699) (lf 16846315699))) (node (node (lf 99517413531813) (lf 15033983072) (lf 99517413531813) (lf 99517413531813)) (node (lf 175926223028280) (lf 112160789479452) (lf 175926223028280) (lf 175926223028280)) (node (lf 1843297) (lf 7010591485112017682440) (lf 1843297) (lf 1843297)) (node (lf 1121531563521933528) (lf 130853293113386) (lf 1121531563521933528) (lf 1121531563521933528))))) (node (node (node (node (lf 1597579) (lf 14020088513050675347548) (lf 7674701319752812838968) (lf 1597579)) (node (lf 1035920284480454790) (lf 109962102112284) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8412670172896167502018) (lf 100059853537308) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876131) (lf 6051198665889813790732) (lf 1876131) (lf 1876131))) (node (node (lf 10403029131) (lf 3440925) (lf 10403029131) (lf 10403029131)) (node (lf 130303739076749) (lf 1080987068958376032) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793800333) (lf 8265096195010743402526) (lf 121509793800333) (lf 121509793800333)) (node (lf 136904835915977) (lf 1098981672701820942) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 88520417992845) (lf 3244369) (lf 88520417992845) (lf 88520417992845)) (node (lf 134702591025317) (lf 16912449564) (lf 134702591025317) (lf 134702591025317)) (node (lf 8855446076609906933904) (lf 1080987063388209216) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 8523751535) (lf 1098971778305130538) (lf 8523751535) (lf 8523751535))) (node (node (lf 10478164980977407000588) (lf 3408255) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 136351858475176) (lf 15033172032) (lf 136351858475176) (lf 136351858475176)) (node (lf 761931) (lf 116012436914256) (lf 761931) (lf 761931)) (node (lf 139104933028053) (lf 8560226089090658467876) (lf 139104933028053) (lf 139104933028053)))) (node (node (node (lf 10000343173) (lf 2089087) (lf 1062963873886077008) (lf 10000343173)) (node (lf 92919941079177) (lf 878296495940796446) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729259986953) (lf 112163608395804) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852564549) (lf 846770197829599244) (lf 7852564549) (lf 7852564549))) (node (node (lf 9887652990688889487364) (lf 3162407) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16174653609) (lf 113259361976336) (lf 16174653609) (lf 16174653609)) (node (lf 100949364644899552838074382) (lf 9150404810258172526636) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449976939) (lf 10738630676) (lf 7449976939) (lf 7449976939))) (node (node (lf 14027071633) (lf 3440993) (lf 14027071633) (lf 14027071633)) (node (lf 31339772698647) (lf 94569274638376) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311307415701) (lf 1135030265090900064) (lf 119311307415701) (lf 119311307415701)) (node (lf 1144046262788341966) (lf 127555966599272) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 105014031999119) (lf 13087522846) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362592287) (lf 16107798640) (lf 4362592287) (lf 4362592287)) (node (lf 2056403) (lf 720652915320127496) (lf 2056403) (lf 2056403)) (node (lf 8523817079) (lf 1071960076548161574) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 11208302727) (lf 3227907) (lf 8781587032269226901566) (lf 11208302727)) (node (lf 8560118005452542083208) (lf 900819991971561526) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 114912455598217) (lf 1080980466318344220) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047274535) (lf 104463000387596) (lf 7047274535) (lf 7047274535))) (node (node (lf 1171471) (lf 3178809) (lf 1171471) (lf 1171471)) (node (lf 819754100241744018) (lf 9150341744470226436112) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 62128917192783) (lf 1135006070465888308) (lf 62128917192783) (lf 62128917192783)) (node (lf 1941613) (lf 9002839851673342902292) (lf 1941613) (lf 1941613))) (node (node (lf 46731190509573) (lf 3244397) (lf 46731190509573) (lf 46731190509573)) (node (lf 105015642841239) (lf 13691617324) (lf 105015642841239) (lf 105015642841239)) (node (lf 974919) (lf 122608164110348) (lf 974919) (lf 974919)) (node (lf 132507192074449) (lf 1071984265401319528) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 417827) (lf 13423108168) (lf 417827) (lf 417827)) (node (lf 69823216672799) (lf 136354475212896) (lf 69823216672799) (lf 69823216672799)) (node (lf 14832804045) (lf 7231862342004387381256) (lf 14832804045) (lf 14832804045)) (node (lf 66528306077753) (lf 1044938479052324906) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 92918464454789) (lf 3293453) (lf 92918464454789) (lf 92918464454789)) (node (lf 1351104630041640972) (lf 1008916280780783688) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 12175328513094792527882) (lf 7600833264370896437278) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 57731273269289) (lf 91268994875406) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 113810124955787) (lf 3195205) (lf 113810124955787) (lf 113810124955787)) (node (lf 11363446580124630417428) (lf 1008918476381487120) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 132506252353743) (lf 1117002666804314176) (lf 132506252353743) (lf 132506252353743)) (node (lf 139104396091597) (lf 936838893184614436) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 3691175943) (lf 3424633) (lf 3691175943) (lf 3691175943)) (node (lf 66524816023607) (lf 136351522422836) (lf 66524816023607) (lf 66524816023607)) (node (lf 2023575) (lf 1728672) (lf 2023575) (lf 2023575)) (node (lf 68727329415253) (lf 97867541135396) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 6641602578041397330052) (lf 16107724912) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 614467) (lf 1116979577059786780) (lf 614467) (lf 614467)) (node (lf 1585320401457348688) (lf 882808890184990728) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1121531562716496056) (lf 8781478939281100046386) (lf 1121531562716496056) (lf 1121531562716496056)))))) (node (node (node (node (node (lf 1106053) (lf 1024123) (lf 1098981675117740082) (lf 1106053)) (node (lf 1368103) (lf 16912449571) (lf 1368103) (lf 1368103)) (node (lf 55531042054213) (lf 954855485616750620) (lf 55531042054213) (lf 55531042054213)) (node (lf 8302034753247350751392) (lf 7231979435594699227144) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 7379454313395251101828) (lf 3440913) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 103915460059301) (lf 113263389466702) (lf 103915460059301) (lf 103915460059301)) (node (lf 13893197963) (lf 8264952079822667284510) (lf 13893197963) (lf 13893197963)) (node (lf 66528037642281) (lf 846774596010393614) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 927828394321764486) (lf 3424585) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 134702591025331) (lf 11543085084) (lf 134702591025331) (lf 134702591025331)) (node (lf 114912724066449) (lf 138552156323904) (lf 114912724066449) (lf 114912724066449)) (node (lf 130307497500845) (lf 103365234393126) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12282159239) (lf 3187075) (lf 12282159239) (lf 12282159239)) (node (lf 66524816023593) (lf 13691699254) (lf 66524816023593) (lf 66524816023593)) (node (lf 8120901717) (lf 116011094556710) (lf 8120901717) (lf 8120901717)) (node (lf 66528305913909) (lf 101166076067876) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 872488965) (lf 139105067245757) (lf 129754720993336) (lf 872488965)) (node (lf 22542605918217) (lf 116561319460892) (lf 22542605918217) (lf 22542605918217)) (node (lf 1630279) (lf 1135007169977434140) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 765699906978791436) (lf 1990891) (lf 1990891))) (node (node (lf 13624270987) (lf 3408159) (lf 13624270987) (lf 13624270987)) (node (lf 7449436199) (lf 1135039060579942512) (lf 7449436199) (lf 7449436199)) (node (lf 8707800064226900869260) (lf 7822230227550390878248) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 128108474212521) (lf 9002947934765865107470) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10805715087) (lf 3539285) (lf 10805715087) (lf 10805715087)) (node (lf 134702322458773) (lf 100066161770526) (lf 134702322458773) (lf 134702322458773)) (node (lf 1745107) (lf 1135039055815114816) (lf 1745107) (lf 1745107)) (node (lf 140203907735787) (lf 1062947379332612146) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1302559) (lf 136352529055779) (lf 1302559) (lf 1302559)) (node (lf 1414197357364789274) (lf 13691846728) (lf 1414197357364789274) (lf 1414197357364789274)) (node (lf 1007643) (lf 1728700) (lf 1007643) (lf 1007643)) (node (lf 139104664461525) (lf 130852890460196) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 13221601413) (lf 115457101795695841518534718) (lf 1071984267280367720) (lf 13221601413)) (node (lf 128105521160359) (lf 1116999921246863400) (lf 128105521160359) (lf 128105521160359)) (node (lf 57730333745161) (lf 1144024264971190300) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638241477) (lf 8560117989505461846028) (lf 15638241477) (lf 15638241477))) (node (node (lf 112711552835723) (lf 3457327) (lf 112711552835723) (lf 112711552835723)) (node (lf 131952939434128) (lf 138548129792016) (lf 131952939434128) (lf 131952939434128)) (node (lf 131405532717199) (lf 9150512896649229615148) (lf 131405532717199) (lf 131405532717199)) (node (lf 7181262891) (lf 9002749779680795328532) (lf 7181262891) (lf 7181262891))) (node (node (lf 10134659219) (lf 3162467) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855654) (lf 13691584552) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9003002018649834406084) (lf 9371954912317672259668) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129856913489) (lf 1044939577892864062) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 8191210140077751713934) (lf 12080930868) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592287) (lf 123159127523406) (lf 4362592287) (lf 4362592287)) (node (lf 9224371956932425629850) (lf 846754804398145544) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 7986798647) (lf 114360350015526) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 11208417415) (lf 3326211) (lf 127556503011396) (lf 11208417415)) (node (lf 129204227498123) (lf 1135014320695902262) (lf 129204227498123) (lf 129204227498123)) (node (lf 119311039013001) (lf 1135030259721961500) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638257831) (lf 134149814779916) (lf 15638257831) (lf 15638257831))) (node (node (lf 2080497675) (lf 3506491) (lf 2080497675) (lf 2080497675)) (node (lf 1482805) (lf 918834389205827600) (lf 1482805) (lf 1482805)) (node (lf 62127843385361) (lf 1116992771199598646) (lf 62127843385361) (lf 62127843385361)) (node (lf 13429734148749317144620) (lf 1098981673104474132) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 98966046916740) (lf 3285391) (lf 98966046916740) (lf 98966046916740)) (node (lf 7010591510958326464662) (lf 136350985551916) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827033) (lf 1062965520469164052) (lf 1827033) (lf 1827033)) (node (lf 16175177937) (lf 6789149506826970382372) (lf 16175177937) (lf 16175177937))) (node (node (lf 1351717) (lf 13825761358) (lf 1351717) (lf 1351717)) (node (lf 139650796011678) (lf 139654083887216) (lf 139650796011678) (lf 139650796011678)) (node (lf 778319) (lf 6789149491433807593480) (lf 778319) (lf 778319)) (node (lf 13872496542763149099064) (lf 7674701312056231444522) (lf 13872496542763149099064) (lf 13872496542763149099064))))) (node (node (node (node (lf 1597573) (lf 17114833147) (lf 134152364916786) (lf 1597573)) (node (lf 6912663591) (lf 17046683683) (lf 6912663591) (lf 6912663591)) (node (lf 117111747322053) (lf 1144006672784883740) (lf 117111747322053) (lf 117111747322053)) (node (lf 843877) (lf 8560226073697495678984) (lf 843877) (lf 843877))) (node (node (lf 1138699) (lf 3195157) (lf 1138699) (lf 1138699)) (node (lf 11611185293) (lf 1008922877850550356) (lf 11611185293) (lf 11611185293)) (node (lf 112713566560397) (lf 112160789757982) (lf 112713566560397) (lf 112713566560397)) (node (lf 108807456308923179341512744) (lf 8560117990604973473806) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 44531361898505) (lf 3342667) (lf 44531361898505) (lf 44531361898505)) (node (lf 99517816152213) (lf 13422362652) (lf 99517816152213) (lf 99517816152213)) (node (lf 132506252353737) (lf 1117005965339246656) (lf 132506252353737) (lf 132506252353737)) (node (lf 8855504637150434525356) (lf 801734202898137130) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1946378259) (lf 3416479) (lf 1946378259) (lf 1946378259)) (node (lf 101717107974313) (lf 136351656640566) (lf 101717107974313) (lf 101717107974313)) (node (lf 15101272277) (lf 14161362986) (lf 15101272277) (lf 15101272277)) (node (lf 112434676557187076642734132) (lf 1044938478649671716) (lf 112434676557187076642734132) (lf 112434676557187076642734132)))) (node (node (node (lf 1409392645) (lf 139104127525053) (lf 1071961177536184382) (lf 1409392645)) (node (lf 57727112241161) (lf 136350381572124) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893181639) (lf 113254932676636) (lf 13893181639) (lf 13893181639)) (node (lf 8929278100447367282850) (lf 1062937482385784844) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1155085) (lf 3522847) (lf 1155085) (lf 1155085)) (node (lf 7449600039) (lf 92368640737296) (lf 7449600039) (lf 7449600039)) (node (lf 1695823) (lf 1008898681950699560) (lf 1695823) (lf 1695823)) (node (lf 136904835670185) (lf 130851414065166) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 9731940489) (lf 3490135) (lf 9731940489) (lf 9731940489)) (node (lf 9002839869819446395028) (lf 113260301500446) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1744981) (lf 1144052852273938496) (lf 1744981) (lf 1744981)) (node (lf 140203907735759) (lf 936849888300892216) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10551960982613777367054) (lf 107212047613968) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 139100905971885) (lf 131954818023496) (lf 139100905971885) (lf 139100905971885)) (node (lf 2056413) (lf 950373883335802942) (lf 2056413) (lf 2056413)) (node (lf 9298276040563618513108) (lf 8560090982201348735014) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 7231862348606289805445) (lf 1148555360443678942) (lf 15839232108) (lf 7231862348606289805445)) (node (lf 101716168319113) (lf 927836092177694764) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912455614661) (lf 131955086458908) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906676901) (lf 936852085981970444) (lf 15906676901) (lf 15906676901))) (node (node (lf 112711552835717) (lf 3326259) (lf 112711552835717) (lf 112711552835717)) (node (lf 1466419) (lf 927820693310242832) (lf 1466419) (lf 1466419)) (node (lf 8781650092566125297806) (lf 9372062976718496792620) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15906726059) (lf 846770198366470164) (lf 15906726059) (lf 15906726059))) (node (node (lf 12013756563) (lf 3178857) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957927) (lf 136350717116456) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002017000365523092) (lf 9372081013107238862932) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13577312605488510992464) (lf 13154648132) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 15033704606) (lf 12214362166) (lf 15033704606) (lf 15033704606)) (node (lf 4228309023) (lf 139651802185806) (lf 4228309023) (lf 4228309023)) (node (lf 6510321693) (lf 765699906710355976) (lf 6510321693) (lf 6510321693)) (node (lf 16712130743) (lf 134151559610406) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 40134926016521) (lf 3211529) (lf 129756331606096) (lf 40134926016521)) (node (lf 1053936882281627786) (lf 123156241842240) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 7969930299079227113608) (lf 1144046255204073500) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577781927) (lf 103364831592462) (lf 16577781927) (lf 16577781927))) (node (node (lf 5301854223) (lf 3408193) (lf 5301854223) (lf 5301854223)) (node (lf 29140480991253) (lf 1008885487811166224) (lf 29140480991253) (lf 29140480991253)) (node (lf 114912858317001) (lf 9371954895824997842998) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507057873101) (lf 127553281785876) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 954862087049461892) (lf 3482023) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9076653869361651826838) (lf 12080119860) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728711) (lf 122607493185586) (lf 1728711) (lf 1728711)) (node (lf 7852679219) (lf 8781397866791225835556) (lf 7852679219) (lf 7852679219))) (node (node (lf 88255274378863047984037892) (lf 15033172003) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 175926223028280) (lf 756691601501437980) (lf 175926223028280) (lf 175926223028280)) (node (lf 1827023) (lf 91268592222216) (lf 1827023) (lf 1827023)) (node (lf 136905641238713) (lf 114360618450986) (lf 136905641238713) (lf 136905641238713))))) (node (node (node (node (lf 1597575) (lf 17114816747) (lf 1071960077756121144) (lf 1597575)) (node (lf 127005875298439) (lf 107212987154460) (lf 127005875298439) (lf 127005875298439)) (node (lf 117111478853765) (lf 1144008871808172060) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925349) (lf 130851011411976) (lf 1925349) (lf 1925349))) (node (node (lf 2885804043) (lf 3326229) (lf 2885804043) (lf 2885804043)) (node (lf 15906218125) (lf 1117009268907638868) (lf 15906218125) (lf 15906218125)) (node (lf 114912724033677) (lf 1080950779504230430) (lf 114912724033677) (lf 114912724033677)) (node (lf 136905372803303) (lf 1044938477173276686) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1225023080250851336) (lf 3490127) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 103916265447573) (lf 15033171996) (lf 103916265447573) (lf 103916265447573)) (node (lf 8855446076609906966728) (lf 1117009263874179136) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 7584211051) (lf 936842191719497770) (lf 7584211051) (lf 7584211051))) (node (node (lf 10671579275) (lf 3539325) (lf 10671579275) (lf 10671579275)) (node (lf 101717040857256) (lf 1671232) (lf 101717040857256) (lf 101717040857256)) (node (lf 16711950553) (lf 14161477688) (lf 16711950553) (lf 16711950553)) (node (lf 139104664576213) (lf 12617809956) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 4630683653) (lf 1139548160517701820) (lf 1062957276816310340) (lf 4630683653)) (node (lf 57728185999369) (lf 139651063988252) (lf 57728185999369) (lf 57728185999369)) (node (lf 13893165191) (lf 136347495432220) (lf 13893165191) (lf 13893165191)) (node (lf 7852630117) (lf 90169349013516) (lf 7852630117) (lf 7852630117))) (node (node (lf 24740957888517) (lf 3260709) (lf 24740957888517) (lf 24740957888517)) (node (lf 1360147564766511118) (lf 9664200720) (lf 1360147564766511118) (lf 1360147564766511118)) (node (lf 100948774286038799349235726) (lf 1144006672785080360) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9150634525732254580904) (lf 828750302298963988) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10805715081) (lf 3318163) (lf 10805715081) (lf 10805715081)) (node (lf 31339772796967) (lf 136350046027806) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762089264516544363790356) (lf 1008919579919646798) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1144046262788374758) (lf 104466222415934) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 105014166282391) (lf 1335324) (lf 105014166282391) (lf 105014166282391)) (node (lf 1564735) (lf 13826097230) (lf 1564735) (lf 1564735)) (node (lf 2056415) (lf 1099008065611399276) (lf 2056415) (lf 2056415)) (node (lf 9298262528114529304756) (lf 101166210285606) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 2617368583) (lf 9408965512754617893054) (lf 107764890763326) (lf 2617368583)) (node (lf 15637881001) (lf 954870335466537012) (lf 15637881001) (lf 15637881001)) (node (lf 128106595147913) (lf 1080977167783411740) (lf 128106595147913) (lf 128106595147913)) (node (lf 9003074085041038983332) (lf 1098981672567603212) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 918828891648401546) (lf 3359031) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7717969971) (lf 7379409277394614468624) (lf 7717969971) (lf 7717969971)) (node (lf 53331750412361) (lf 954862082686713908) (lf 53331750412361) (lf 53331750412361)) (node (lf 16846250155) (lf 9002812830075578630164) (lf 16846250155) (lf 16846250155))) (node (node (lf 46731190509587) (lf 3342697) (lf 46731190509587) (lf 46731190509587)) (node (lf 101717107859607) (lf 100067101294636) (lf 101717107859607) (lf 101717107859607)) (node (lf 729111) (lf 950340894631034892) (lf 729111) (lf 729111)) (node (lf 132507192107241) (lf 1098992669026058320) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 303139) (lf 548928) (lf 303139) (lf 303139)) (node (lf 8523341855) (lf 138552693194836) (lf 8523341855) (lf 8523341855)) (node (lf 15101305045) (lf 6125057697579801018376) (lf 15101305045) (lf 15101305045)) (node (lf 17114783927) (lf 855787294702420010) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 92918464454791) (lf 3195149) (lf 134155988795496) (lf 92918464454791)) (node (lf 59926403964965) (lf 139648916504640) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560262142083443753096) (lf 9297915704756752678942) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 62129454243913) (lf 7674584203072756809742) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 87420906365063) (lf 3522881) (lf 87420906365063) (lf 87420906365063)) (node (lf 64325255864357) (lf 1143993478645547024) (lf 64325255864357) (lf 64325255864357)) (node (lf 123709085573321) (lf 954873077803057216) (lf 123709085573321) (lf 123709085573321)) (node (lf 139104396091621) (lf 801730904363253796) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 3691175955) (lf 3252619) (lf 3691175955) (lf 3691175955)) (node (lf 31339772813353) (lf 116560312827956) (lf 31339772813353) (lf 31339772813353)) (node (lf 2023647) (lf 116012436684880) (lf 2023647) (lf 2023647)) (node (lf 9224480056519836713138) (lf 6789203550022498926628) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 95119098552453) (lf 16107044899) (lf 95119098552453) (lf 95119098552453)) (node (lf 21475369016) (lf 927828389891653660) (lf 21475369016) (lf 21475369016)) (node (lf 12986944728738600517712) (lf 8560117987306438590472) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1121531563521933496) (lf 134151828045866) (lf 1121531563521933496) (lf 1121531563521933496))))) (node (node (node (node (lf 1335443) (lf 1711436586065756252) (lf 104465953177656) (lf 1335443)) (node (lf 8486322021408760414342) (lf 109964249595932) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7822338331541218279556) (lf 900819985864507420) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925351) (lf 846758103201513484) (lf 1925351) (lf 1925351))) (node (node (lf 11476770955) (lf 3473693) (lf 11476770955) (lf 11476770955)) (node (lf 130304812884109) (lf 1117015865977405536) (lf 130304812884109) (lf 130304812884109)) (node (lf 130305886822541) (lf 8855446048566051340318) (lf 130305886822541) (lf 130305886822541)) (node (lf 136904835915945) (lf 12617629710) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9731956877) (lf 3391829) (lf 9731956877) (lf 9731956877)) (node (lf 134702591025301) (lf 17046683676) (lf 134702591025301) (lf 134702591025301)) (node (lf 8855446076609772716176) (lf 1117015860944044096) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 7584211023) (lf 11409817642) (lf 7584211023) (lf 7584211023))) (node (node (lf 1279072873654468628) (lf 3441023) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 136351858458792) (lf 16107044928) (lf 136351858458792) (lf 136351858458792)) (node (lf 1007709) (lf 127557510332520) (lf 1007709) (lf 1007709)) (node (lf 139104933028021) (lf 114360215797796) (lf 139104933028021) (lf 139104933028021)))) (node (node (node (lf 11074084997) (lf 14093884496544902529118) (lf 1071971073140834384) (lf 11074084997)) (node (lf 128104447402149) (lf 900827138461597726) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729796874309) (lf 927851479636181020) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852564517) (lf 93467883945996) (lf 7852564517) (lf 7852564517))) (node (node (lf 9887652997286160605194) (lf 3309863) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 16174653585) (lf 116557896908816) (lf 16174653585) (lf 16174653585)) (node (lf 114912858267791) (lf 8265042159511796252716) (lf 114912858267791) (lf 114912858267791)) (node (lf 8255283307) (lf 6567779561946705330196) (lf 8255283307) (lf 8255283307))) (node (node (lf 7674566190327676371080) (lf 3473761) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 34638307680295) (lf 98967321215016) (lf 34638307680295) (lf 34638307680295)) (node (lf 134704738771093) (lf 1144052857508446332) (lf 134704738771093) (lf 134704738771093)) (node (lf 1144045712696983758) (lf 129754989854828) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 8191075032088930599054) (lf 11275624488) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8523358271) (lf 16644669560) (lf 8523358271) (lf 8523358271)) (node (lf 1728667) (lf 846753704886501384) (lf 1728667) (lf 1728667)) (node (lf 8121147447) (lf 12617826342) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 13355786375) (lf 3252619) (lf 114361960628286) (lf 13355786375)) (node (lf 1400875) (lf 900827140072210486) (lf 1400875) (lf 1400875)) (node (lf 128107668906181) (lf 1117009263874179100) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449927719) (lf 114358605185036) (lf 7449927719) (lf 7449927719))) (node (node (lf 43431850270727) (lf 3277113) (lf 43431850270727) (lf 43431850270727)) (node (lf 1089971177462849698) (lf 9150359758868735950864) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 53331750412305) (lf 918844287226544180) (lf 53331750412305) (lf 53331750412305)) (node (lf 68727060930667) (lf 101165002326036) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 46732801187861) (lf 3309933) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802505322675) (lf 113261241024556) (lf 135802505322675) (lf 135802505322675)) (node (lf 581655) (lf 1098994316951322636) (lf 581655) (lf 581655)) (node (lf 16175194345) (lf 15570567272) (lf 16175194345) (lf 16175194345))) (node (node (lf 1351843) (lf 13422362691) (lf 1351843) (lf 1351843)) (node (lf 8523341855) (lf 138553498501216) (lf 8523341855) (lf 8523341855)) (node (lf 16980353237) (lf 8560027915313891016712) (lf 16980353237) (lf 16980353237)) (node (lf 13872496543863466164312) (lf 1062952877561839658) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 110510650499205) (lf 3326221) (lf 110510650499205) (lf 110510650499205)) (node (lf 11611234469) (lf 1080973874818842696) (lf 11611234469) (lf 11611234469)) (node (lf 13893214411) (lf 8264916051025648255006) (lf 13893214411) (lf 13893214411)) (node (lf 66528037642341) (lf 846770197963816974) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 113810124955783) (lf 3227973) (lf 113810124955783) (lf 113810124955783)) (node (lf 11363716797751741530132) (lf 1080976070419546128) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 123709085573265) (lf 1144024264971190336) (lf 123709085573265) (lf 123709085573265)) (node (lf 139104396091565) (lf 1044925284241702948) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10671546515) (lf 3449251) (lf 10671546515) (lf 10671546515)) (node (lf 66524279136297) (lf 138550545711156) (lf 66524279136297) (lf 66524279136297)) (node (lf 9076798002143725928598) (lf 1826976) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 68727597867109) (lf 846777896021721124) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 8412526040113757855906) (lf 16643981347) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1614019) (lf 1144001175226662940) (lf 1614019) (lf 1614019)) (node (lf 1585320401457315920) (lf 936852085713534984) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1121530463204868280) (lf 9002839868166017318962) (lf 1121530463204868280) (lf 1121530463204868280)))))))
set_option maxRecDepth 524288 in
private def p37113 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c04651f98bb620d28d0c6a3234147de452899b23eb23b41f951358cc2190c89a51f38e2a1d4a8f8c5570bf547be47c8944a3db0b4480451eb8f2a1e8c31751e18f9617c43c8879b101e47828f4c5eb07a606aa8d3c521234d479e49d898f131a4796403881ea3c70b4480151e1909e477e393872b0c5d476e2f491daa3bb266c49c51ab8bd246aa8edc5fb1272266c8d5c8a5133246aa8dec5e9237946b62ea91aca3b3065c07981bea3af42148eac3f123a725044a188f4a3a3166435487fca39f24e48e6c99b1331472e2f086fd106d47262f487c5078a21028e3c5e90f8a0f7442051ad879646b28e2c841238726644cd91c191da0fc28dfc71d108546f62e6918b236226342aa898f127617ea8ddc7c5078a46c28d4c5ed235146e62178474a36f42e440f51b5931e26328d9c5eb077a064c0d54921932214e44bf89208d2b14842c185390d2a42128d8c5e91006462c420898d235f263c4ce51ad8bd2200c8c5898d131e229c4ce91ab8356158442051a98b2e465a8d3c539124225fc44e819ea34b198442751a3903e17ec85cd0b9131946863e585f10d2e18bc40b8727109d467e29387a1217e18ba8cec779103d466e3c8879b0c5d22b64a188aca333263c44d51978bb618228cac57d0ff1260e4a089431305464e1e1908923230fc4452918f933623b28c6c5f10f9621428c5c803103d46260c69089230f067c8c2c8a52307266c44c47138bda1c4a8c0c7cb22ff1e948bec5930ff107be01c81eea2f717742078548a2f3027c87646718ce219bc2bf51778daa1cda8aac7d710a144ce0f08671226543060f090c106b215fc3389154a183078410d83990f9a43028bac6270c56053c17151738c56187c02e821ca2e3190c359516f8c8a1aca8b6c6430e1d45ae08f80d0851716643fc426f8d9e027c145826ea2d319b439b51678152171a06dc64b1069035e06b800901b545962cc857e895b19b436a84ad0441458e367826aa2b707948ad51618d920a828afc667048a258286bc5690ad6435a8aec6610e6d456e0a58313129145662eb854aa2af166435787faa2ab01a410e5153814a09b28a8c04b02dd10361fd840ca29f001c0804903926e240a250c8bd1161124624884a10b8d45362188474a297052c8a4c04302cd451e141809f04d1451624e85c68dd31b0c3745143850609ba8a0c433004544fe04980c0a27b0fec299840aa27714cc0b051398b2215fa89bc04b0a8a05ba89ac7570d6944ce034821ea18319c42bf47ff809643023fbc7f70ad61ffa4a9c97712a544c6364870c90ef262443b512f8c4e1cda42cc8590009216e42d8004a25b06f4080512b8dae171a212c3ff093e1092894c3fb0c7a14cc206512783be01241908204a24b22444bb8878a24716442a55121893612342e348cb930e232a41dc5c1095120ce41985af1075447e1ff8424a23b01a42bf511b8cc21ad288cc6610d65445e480897592ce25d2430c143120221844498160a22b077c022829903f92586031821c90d321a44b048bd930e22f2889c1df009a1954101511192b21b9a4a6c61310d22532887c40100ca13243358438a21b1b2c36685c6842f18bc01182170c5e008c3ec910b830e0dba884c1df0ca61dcc102800b05c1441e3b987b0a20308e40ef91070402185430b9100a20f001c004821d0c3e09b2882c6cf04d92376465898711b9440e1ff804d0caa108244ac3ff009a1954211486582c2219444a5101843a12b6008826c894f12b42d684a6a1ff120c25450fd8dd243ee06090f992be21f649b887ca1ef21e447fc97711fd43d60ef804d0caa0802879c95d116b25dc45a50f18c7600d40f950ef8db202ac13749498ee60b8a42fc85f1292184a876c6d504d91c4e2eb858f0c0d1c4638886170e2543ae4cd88a4a1d3198435848a98c9a20c2083c563115225fc4954105820a004408350e78ee60c443da50e5870e0df45a050e386fe2e0a870c7730c8a1eba86fc0a50d9e09c286ec7bd0fca436e1fa90d992fa25fc47850d78bda180c42785c1099524264b78908a1ab17b42ca85110c0d434e5958b350d0a2cda35dc017000e194421146b98d76185435c50d18bda149c2c7857ea19f17b42cb8608a19b17b4278847f099942be2f790aea197027c14180d0a193117c228857ea18f1b5439c50c58dae09b2861d099038e11de0cb802288e311dc2b48470a1830ffc2a286510849247e070891ea17f1b4c36885c6a17b12142e386d109a5247e0728b2e8d2b24ec349c98f123d183e34a860f0d2542ee44d90b9931e24ea85bc48709a542d63e687c9102618ba48bc1df03c20972435c86b122d42ce2ca85ed09ee42b42d686048ab715842ad8840a16317bc217847f09de1332857c42f09a142b621785ed09ee1332855c5ed0a06176430250a988fe128a853c77505c51cf636a82708e771cf430f873aa14b1f5c1f450a38bd6064c40481ad2143210484fc8ad1286268a84ec191074d426e054826ea13305fc0ca81c6a12f1914358509587060fc2849c6f10e0618ba844c5eb031a4222848c6f30e0a18ba847c375077242361688348a1170b4417f508987864202843c7470e8a4112842c5e50b06172c2fd508397422e3c1ba8b7ca10305ec0d540a1813a02842e3507f82960b826eec1d703dd370e6ee80310056370a6eece35004e377283ec04301a5) (ReplayFast.packedGroup 6 0x2b7c2ca8cbea57b0234663c88707d92b7e59e8b591282331c407856b0ace213c3978851076e2b7c9748b6303224af498acb5f1646481e2f39206a57b4c641614cc1928a0234451c8f9114525065ac8b3d128249d465fcb63257a2d9a4a0cb3d16b2250465f8adf262e2d8a56fc80f257a2b7c6604cbfa62a32fc98bc5db25d9250659e8b59262e203c8aa894105862d8c98cc5db2409250656f894119814c5e59e8b59198f4ba45b38ccb16d532fe6638cbea62b2d9c2c5930da61e2daa97cc6ed0c5d25062f292511282250c47a83bb262949d62ed925e998b17ac3978cc5240f03bc9035081862e0ec2666c7990f52477a665c5e9101249d2663cccb199a1a2c2c683870f7a20241df87e512f226664cd85e91332210265ec5ed232d2b7e2f285890322331c3dd8adf070e4944345930c95bf064466387d70bca32f41dc8adf19064204452899b12724bdc98b4adf8b9e179498a88f5128625049199317247a2b7a663c5f10bca214442783b70e5e4c5c49c89411336250c45288f5262a455494e8c8325f2331a98bc5890b9e179492885f909ae331a98ad29d197a4c4e1bd9248a623162c987c5cf0bca48ac2fd530d93061f92985c9392613266c4cc930590124c12983c7cf0f3e0e443fc530587aa46fe2f491bea44b202491253038f8a49348d7d28911c746bc47153018b9e202497fc19107ae476e8ed92fd8aae155485052fb876220ca926c80907a2491a902c5ed039249323a5c74b096a1b74902411780de045a97cc0ef03594bde2f8872f109e214c3eb83e2a42717cc21784fb24254bd61bf87bf0fc94bce49d898f113606828aac5f307c24552978c6f70f5220c291ec5f30e5e03ec427857924794a2640485e925114bbe06580228a6f148429b45478a8e483420a870ea5db17b4304860525d714540e552e9870e2d9a95cc5eb07ea23b4478899b12fe22944be81ab0ac21f92443d19911dd045e95c8117120e25fc4435207a40e0fb2973c4290899152e2c9854aa3fb47f441951a78ba6469a972c37b07e94b8e3fe86650afd4b860af91a6a5bf1f2c3fc52dd82be067a96dc2f3033d4b664668863800a24dc43150ed83c643b296bd0f508e14a6e1c383c725354b562f583dd21014abe29081530a71494e2f59252910b46644424981a55e2602492c94312494b4e1c08b54a5a3384c6f082291bd924464cd8910a59f00f404152cd80760342964c5e90f7a4b22965d2c70ea544160f19104a5931c743a98845258f47344b452c58f964784961c7f5242a4682960c5a70b3e067a2a5c5270a954afe2ab855506954af61c392b2a57714842c3815f0f0e174c29c520d8a4e48328bdc52722f54ae6345858d00de10a426d844ca56f49741fb52b58bca49448e99094a567179492892b19282250c47a83f6a55f1d4c4b6c96f12d946562b69194a55b178437e8830a557171c41892350dfa1222954c7cd0d2e1fd2953c57f0fea1aa421c52a58bc220c294dc5e525354a8e20a8546a247149c2ef87ab22454a861e483f48a971e742a5529f8bc220da464c8f911914a761c383f4a537475492852999342231e4b788c6a44317ac91052978fc60da61b4898ca52b0f848185293877a17ac070920707e54a4684a927f251f46d447750a18bd242828e2c5e923894a360b2816300454a2e3c191a2a5130f54420528788fe171a914c3bb24514a163cb862ea49f17942e68803249d4a0e0af85d30f0e469a1b4c98f12f50d9e1b3857d06d14a064508943132949fe403927d8f06207a91dd23b0fbd428685081aaa4f71f5c92bc5f124ad49e60a9819ea4ef14843c08538a4eb1ef41df91c4a4e7130408252718bd21ef41df8809108249be8c783f2a4db054c046526b8f024792934c5ed2499499e349897aa4cb1ef48d851a38bca162c2e691a286930d2446cc3a711b2498e4c788e291af266c46b4929933624a42b152618fa21f5431752098786464490451c78b4e471a92fc5ed0a1e1654302525d91f223da92dc9a1122b25bc48a52598dfa14342545257901e214292ac7ab0bbe20d284fc5eb07ba427a929c3d9210142363df8379211949462c585cf0bf5493e42091cf0bf5493628a860aa4970df42f2858b0b9e17ec4a0894311ea49261dc83f0a48f0b4484e52458b1a1a143f245f78b12138c2fb524381f642c2920c6670d6948fe4088834a47b1404268523b8aba113291cc5d90a12181291bc6a3246a18ba912c5e90f8a489291ac6ed102620c28d5c64903fd460e0c6880307ae067c8c191aaa13f200c84f9080a467162427285f88a97177c2a55231933626648e451f191da23d44cd8943114a25048f881aaa45f0f2c2f4871d07e623b44cd88a5133206ac2b08844a45b1c743a951598a4e4562915c3bf245122be47c88aea45325044a188f507e5489e2ec850b0c0d48961ed8840a4471f343e4862ea13f427c8e35221a32206aa90fc8032385487640491c2a43723b447a899b128622944a081ab0b4217ea8e1c3c5238647228c7d18f133147768ee88a4a433130439c5217902e205431752158a5620543bb521381f61332908c5270bba152a907c5270a9548362078546a41713d423f84a4a41305ec8d9520791ea22b40d6520588f212aa901c0af034148062938546a3ff250c4a051fd8bc245b6364875722d947ee0a582dc811b06440cf408b8116)) (q (ReplayFast.packedGroup 6 0xf6c422519f8bb218128c1c85d10f1458e2eb8608a28700f40208548a1e3061c02f857ea1c7106490050c382a6153285ec18100451d2e2f3874aa1471a5c91b508b8f26467a2a3c5270a8d045e26d8116933748f497b498f8ba64b824c4c5d52305261e2f2921a92ff17948f8486185da21824bec5f321851a562e5869492ef17bc85e496f86ea422a4b3c3d72145256e2f2923283df19040f749578baa462a4a5c5e524a1251e0f091629287078c8b1493783c6450a49ac639081912b60f184ac92670e1c87148f983ae43c20d6c5eb035917fe2f285fe85b3077416c440987f61022205c3fb081507b60eb81ec83e7075c0f944b78bce12da29cc5210a7114d629085348bfb17942fe48418bd221020d4c5eb035106be2f581ae908717a4421483f8bd220fa423c5e9108d12f62f384bc8977179c25d44b58bce12d225cc5e7097107c60eb81f083d7075c0f5414591f20512474c8f911d1235647c88d49217250c48548a19286228242ec97710b922464bb889090e325dc438485b9312216a47ec98911f9223e4c4888e9167262445949319312256a444c96f111124364bf890c925725fc4be490f931e243a469c98f11a5230e4c788c291d7266c49548e193362382462c99b1189219e4758866925f23ac4ab490591d6241223ec93708f921ce49b887291bf259c46f489392ce224a309c9870c2521664c388588c27251c309492d9296184a2d4c9350b5124ae49885a8921f24cc2d44563925a158a486c92b0ac5242e497856288fb243423e488b921611f2433c90f08f905164458144800b219c002485d90ba00129b2c65d0423076410845f78bca17da9b1c17b035717ac0d545f98bca17e29b0c26b0c4e09a49afc01905c50d461838773029a0d44170520d8b22177490648458bd22112951c5df254546962f891a4a44f17b491351fb83ca47ea8cbc5f1232d44a601b9128a2a7078c8a9496183c225828bcc1e322f1437e0f190dea1cf194c873494983ca2522884c311221143160f190c4a16f17bc85b50a783ca429a39ec1e30e7908160ef82048407077c101441d87fe1072211c3ff08451dde2958776a137078c84d41518a5a05420ffc1df03fd08060ef820083fb077c0fe421f83c2087a110c1e1044109a60f182688c1717b430546098bda1822303c5ed0c0d18162f68604843b078410e421b83c2086a10cc1e10431153e293854e8a93149c2a4454d8a4e1532244c4030911107e1ff841e88430ffc21044cd8bde1332306c5ed0c1910e6200843884e3078c138426b83c609aa136c1e304d9133e2f784ce899717bc26544d18bde1342269c5ef09a5215e2f88856909f17c442748538be2214a171c1e505c50b960f282e485c3079417042dd83ca0b7216fc1e505bd41fe0f2907e838b17cc0e241bf8be606fa0e0c5f30381070e2f981c290a317c442848558be2215299cc59526714d76407918ca42b1f4490a426f83c609ba8afc1e122bd43be0f190eea20309fc88050ab8b2a42aa84cc5f321314d6e0208082a6b31fe43fb92a90f9248da9abc817102a1cac8d091eb0fed071e2f981c6a6ab10c42bf5353885e13ec23a5351802605b29a7c47f09514d362cc934b8d521fd29a4c03b010504e609c808aa547149c3d392a2a34b1f548d253478f4e1e5c8ef5345901e4552376c6ed24c14d0e2f7842f0afd4d0617c82fb1efd4cfe93188a6a3b317cc8ec533d830a0daa99dc479015e12a2490c78b12414ce62f685d90a06181a99bc5ed0b32143c3065335927626364c7898d266717548f245fb8baa17942fd889b9276263c44d93318baa0232992c78b26494cbe0c6909e924314842ea8920a65b24944ca52398bda48e2995c6490d69248640f815f12414ca63fc87fd0f2a4682993c0f301ee008a452c99b114a494a992c5d525c14c8e2f285faa6430634929531f8f024c7640391a2a6370f54927531788fe176427884a2a62b263c4c6881ea61f25ec3ef530d8a16072a3a7c7f5106219d436e874ea5f30c5c1cb48f791ee0b12974c4d725cd4b4e2718752a357077c8d552c58d0e4ae28f7c3bb07e533160a9920e98ff0ef4910855725712b7e2c1930e9497204c408862e928313d425148f796b22cf44a08a4b0ace15ac2c0859716c64c34407884f11ee0dcc969879f149b1d7c3fb48f796b2292c2c089410b2e2d8c986880f0ad6159c427872f231a0edc0c88c7f1282292c2c08b590b2e16645b185cf261a203c2b58567109e1cbc47b490792fe241a47bc5e516b62d5c5af924909ae23dc8f785f8949725045ac8b3d15be17c440787cb231a213c1db872f1496293435487f50ffa1e7c1cb819118ff455498a4a4d967a2d644a08adf1496203c8c683b70f9617c442792c5032229348aa9317198a31fa526cb5912822b7c59e92e91497203c3e585f1109e0dcc1c087f90f3e1e443cd8a4b149a477a962c5f515be250440787cb0be2213c397872b231a4be48aa9307039e0ec47958d7306aa0d342bf84010872005496252f992822b7c974c7cb25d21fd43fe879f072d4ba64a08adf101e1f2c2f8884f0d461d5c974879f0ff220cc41883010b561ddc4e289c323bd4ba61d88397203532fe37b92f895bf25045ac8b3d197e2b7c5b193170bb617cc302850916b932fe1bd92d3260e2d5a56fcb6b077e20249878555238925065ac8b3d1282) (q (ReplayFast.packedGroup 6 0x9b4877912a83874c9ca7d81c50386060c23b407da4c2215203bc07d00ee008aa55c0452955542604d8102aa0f24bc45d55058b82128aa81c0a50e795406328862ea8cf519c9b154ff886e03e426654c78102531aa7ec7c5249d53ee0ca817f038153e63c58694a9ef511c204537d832a4df2a7ac2df0eea1dcc41a54f38bc253c6384883685ff4aec0af82d105fd53be1688b90a9db1a3c039887312a953ae0ca85c6a9d3130428d54e782be3af2846c6ff106d236e84688db27f553962e08852a71b060c9c654d78bb2535aa71c5870b1a2eaa6a1c71f1a8553862b58850a9431764a5054df8a2202042ca8474a9bb1654288860ca9b71a147af54d98dba2082a6bc50b0c1553564038820820f10a4083508d82f64232a69c6270e1d534624485c691b722b446d54cf8f064c72846c3cf211953362e6927e9fd309847f454cb902e215aa64c8b510f1531e356851308e149fe3c1927ea98b051c0c454c38c421ed29a8c00726a1530602494bf8ca60812a5ec685259152ee004801902d952ce2c594b2a973012c88f54b78b3e4c8aa5ac17b166d52ce2c38bd088ab119422a857ea9631994331857ea95f160c2c28baca30f19148c354ada0a640241788f96924f249c2fc54ab8c9e0a7410243eb8be617c41f554a98fc6260e4c185f8a94f1ef43df8b92a94b002413654a389fa182aa50c5090c15527e2ca8608a52f110c7a7527fa52e49faa4ec1910baa0682a4dc42f09f211d2a4cc4e90bf950762e7941ca92f51c42365495919e21a43735493832206829e7d2750bb6142437e93cf2395524637e90a8924f266449c41718bc21bf4251416b82e2002c0b548d58ba6330484245398a720bfe49388d505fd523e3cf93eea91b1e043f1548b8b321aa423653578f9621449ab8854a913174c842893b23325072a43d333236a229aa42c00901090f7696a88ad13460f743e29376a6174c2c8425483808a0342a40c0a5004551fe03d8022a8fb217c44551878c8620ca496c18d230e4fea362c6c50e3224b2a3dc803124151e630988fa914b229449c54778b5a1812a3ac09f04d9471e8e38938a8e713cc267534980ba4d22a38c041223d51be20185c6a8db14d420284a4a8d7172c2fc54698e5e132aa33d1dd2109519635287f6a8c71e2c8f254618cc2485aa2fc85110aa4b7c3fe8817102a1984322862ea8bb485c427545b832651661e981aca8af064c1eb880923b551560228204a8a71ef43f154518f7a4a22a27c6c90c5d5136496890308111a9e353841108d94fe607193f90971512e35787fca8930804003821ca88f241445d54458e661cc431754438c9a1082a1cc84f10a21c541db943909754b560c692d4a88306340d5543f887215fa850c17b214150f64c5881ca877201c4755439923222bc0d6499f921a267a9fed3fd035150de07081aca86b412c3229097286718843d854318ca21072474c3a711d2265aa17c8af130942ee85d9322a85b47fc991542b8dfa1bdc210542981360342a13c3790fc550962bc8474a84710bc2655421a126507e5258830a70f46648da9386a83b06340cf541ba3fe17f2376c6f70dd95066023841ea82f170c2545415808e1944211541381f2008aa08c4230c9a12a2a07c063044142a627990a8a223184c888540d8d8223aaa05c7cb0ff94ca63e59328a813203ca03c7cb109d50163e29388a8071a94317523b920e24ac91d47b988521ee2a00c655223d4ffe48a893ea7fb157c25b53fb879e064c9b153f98b4a06a29fbc6c90e1d458e2c79162a7eb10143bc9200a7e715e426953f187c207029f7c6ab0fed4fb60238420a7d7026c06a53e98d560e543fb53e7871e3cd29f2c1850fae0f841b553e38b8212aa9f0c0af09554f7e3eb83e110ad42860c990a0a7bb016404253d38f7a4f4a9edc01302cd4f663d283950ff14f5e52585c6a55f1de4957483f900620fa9eac5610fc54f4e38d883ea7a3010401d84a6a79f170425493cd8946011c21153cb8bb618129e4c04301a14f1e240862ea78b1f4c16d8776a787169c42053c1882e11ba8e3d0eb239a471c96a4729890a1ca4265498d931a26729dfc5d924bd4ef601e8084a77700640b353b98c421eba9dbc0a521d94ed629987dea7671b743a853b190124ebe3de8840a75b1c8c4224cc58ef233129d5d0bf098e12229d4c42f09994e9e9548a4b10694e9621484b6a747010420f523b8f021a1491d53a18902171a85ec18721794e7e2cb8604a73b43349cdc5690c0920a641485c6a73324e487581a8a6a702049a95397a39e4c8a9a9c5990d5e4d4a9cac8d721194e4e25d925b10854e4615283a890d721ac4b8538f8b9e02329c6c17f00454e2e3de9389900621029c3d2c1103d1d2e38f874aa70b19442105267a4ce14d29c1c47f09951ee638f84ba8f671ee430c87b2a703165c30650a190120f3c850537f8b4a12da9bec17f02a14dee85f8738a6f3218c49653778e3a21129bac5950c094dce3238420a217084c885536fa6de1f7a9b6c5d70b1e18129b5c92b26d64db420287790a9d4dc6026865504094dbe2ae8448a6db1a143f3536b920e24ac34284490aba1f929b4c72f26cf203c42752f7a68e213a970c5930fee480490786a524654946900920f02ca108291ec7fb080a19d422452378b462082919c04b0841460e8c180bca43711fc26651f18e3a) (ReplayFast.packedGroup 6 0x58ae2b48606ac5313fc30385690ada13342e181beac4f1a1c3428b44991b0ee41df8c8cab0b09ecac255ed8d9e57b28f8c7c523e1563e17c958ea7b352cc5ea45258b264f620a2c525028911f61fe847c91170ff4445486787fa219a8d6c18d23590e9632883a4ac4b200c8e4534984864d228b8c66122e1554e2ec95529da700fc7695623814a09a2b10c59725bd4fc60c293f083df075c0f74947850a251a8a3c1e3228d587e1428942926b00cc49a55e58b1e5792a60c327298158762ed939ea5471644951561b90120efc9d755218e365484421548982be5222b03c3a711ce498c456899d2c0d58668fb81acaa23134426784372a21585e2fb84e3127e25b43aa56158faa1f4490b91df10a544e629391388987434433584c30e714eae2e380a72755584e19983290ee61ebab08d3250b4e248252dc79f1065295eb088a570f02296ab08c7870f062a62b07c58f0bae4802b06c3ff0806176428584a2ac170ffc20086230c361654288846d08de020435952d18f0241da709ce1325a208bc11a8f6e9dbb17643044ec79d7e3b741748ec6ac13092c1004fc98b8a20da7d0ca050d0a2782709ce131f92089c7d05557aaae2a727efcfdf1fb5581e0c9960587ae2104b01c561035558063bc8585131d57fe2798170950f1354a458171150e135c53c417187fe100c0b855fd8a0257ee201840128d157e637f83af106557de2898082a9170ffc200948aabeb172c979946aabe70934aec55f18b261522af7c18506dd57b6142870eabd7057c2e99188abd3401480b82e91f2524de04f8936abcf07d4195448781ea121c26655e58bae15221d2c54508450e8e1d285a707455316a628147000e059aa01c69f2805517e2cb87cb28bd578e3718750839b17b42f981ccaafb24e48e6957cabc3108c2514425808e193421254498cce08e432494489b43363413b8da0a69304bc9a455dfaa0e1a32aeec3f5231e21126d8c5f10be60fa46d84e21808a3882aedc09f04d1576632495d7808a0802aeac6670435574e33383530435574643b80bcab9f00fc10055cd917221cc03855cb80e6572643988b8ab8f187c38755c5ab6207caae1c3cf193157063b7814305b156fe336821aab7b018c10c55bb8d7a1b9aadcc05d043956de02e8218ab6b0174ad9c667043942863e290a09b630eec6d855b1a99202e28e3c5cf0b12471aad7c93921d656b607781aca3b70ef440485cd23b556ae1f4836aa5ff175440392feab530eecad3c3d307aa3262ad2c24300ba568e336821cab430154108559f82120412acec5ef0be21ceaacdc65b0d1d56662f785f10eae1ceaacbc6f50c5d06760c685cf033956563fe87f90d2e47aaa35c58328d5564e3e28583249d56463a0873a92c319b44b0558f85ea3e521a3c35b05bd0d161a38561068956362cc8088ab170cac2a28328a1ef00cc20490f7017556260158ddcab0f01a403184ccab0b18ecac09583a1e61b9a90cc6c90cda1d6490c558180623772abfc07326c7241443a4823900e0f3c2ea818d26c6229c8cc9263236a06841d48279104555f63918842aaf71dcc17055318076046ca9855798d921c2aabbcebd1e020bd479a557580b65542ab9c5930bbe1e74900472d8e5a10d426553d78bc24f5aab8c4630c8e0104211556f8c86192c3fa556d8b12135c2fc55238b12548aab5c5890bfd55a65ca9567a41a2e5a2a9c5530abe17e48ee81aa9f67173c7b6d1d52645249e2c484e3124d37ae020864708c610826efcdeb1f023db41158dde9bd73ecc11282311bd53ece6fb82271f6554962c595250bfd55964b6893eaa4b549449f55638bbe178488f556188761ac2aafc00d00360342aaec64d0ca220ca8a7cc450d0e300a605cc0b0d0a300a7d7d14f01a537ce2f08703106d37966f98235045237926f9cfaf044e37caaa8c03d01115536aa88f969fbf3e3413a8e4e9ca70ccc0a582e49c67394c7c88e3d04ee38ca7c8c2792a99394e7298f9104ea3f7aaadce4f1fb609e481e51718eae45c2aacc1b101460402aabca9f0d0a29f2a07c64f281e0802710c64f04012a3601a803900623882544ca8d14f2138c5444a8d953a29f426c8a8caaab0e847f2555389e21812aa8ce5904ea3f92aa7c65303fd553613d8f72aa9701140fe554985a24002454c5df0f4e22a490055478322263a84dc2f11de13ffe1308f1e9ef70ba47804f77a1de1b5484d85c69307260c3f24ed78daa09aa769c24b03f93afe7698ed71ef60be475f4ed785ee0bd476b4ed39ffe3b4c17d8f76a507161c94155458c9e07faaa1c04302dd503e006800f24c10696336940e8337066c2d081a4aa832aec2748bbcaa7f162c991553d84c23f9237bc5df0dee1e9c418553b897254e62ce85f8aa6f214c42a87d5242d526e356949aaa6b03fc07e8022aa67011ca98c09b01a554be024854eaa5b01240268548aa57188c3148738aa531ac4a93c6170e71471e8e39322a5ef20dc97b8834aa4b25b43a855238b9a17e2a90c5a3096954762c785d72a361dcc83f951caa2f4804a8b920eaa3f424441b551d8f6219442a4551ba41e4804a8cc14b2a2f012c0b35515800e034aa89d0992a26071c4be85c3086e1332a89c57b03061334a88c487004545ee2c8917aaa1f164423a550da88e07c2a85c61f0d614c9e02180470a91070ea7d81c2a5ef203c37692f688ef)))) (q (q (ReplayFast.packedGroup 6 0x14349478b950b1a5d5428682c124355d5e2ee974f0a9d486e0368b95080a106c22580890852016490d8b98aeab04fc06e9458aea75d442ee928f22f643540a98b9d161a162cb74893b23325072ba8d28f172d5d3e0a9941cae9b10a4077970eae97010c0b457498c9a1c32ba3c5af1f355a562bc856b0d5a5a52ba2d17b063e4832ba1c4f524355d06342868b1961494e9298b829a6b187c3864d319a62138c26b8d409a6334d426e8d30ae7f18ac386573d8a0e103c252573ba8765ce623c84a8ae6f0164011548d8b0e5232b9ac685161d5cce1f99731910e0682b97c02b03e15c7ea5b93aea8235044252528f83265c7c9479293158e535c5e0572d8ad24332b95c5c113355ca62858712ae3f4a3cb8f8bdeae4f0fa47a55725859e0e9ab8fd71f2e475b944a55721877a3ecab8fd28f1639449689280bcae3b064cb03571b8a1a129ab70d6e107e15c66495877927a93326b278cc8ae2743e4373486582862192b86c2c115814a3e94787810ba25b761de96f4a51f4a3cb6e9717162d5b76b86928f031a17547a183b52dba5c4c5e856dd8bba5b74b8bc58b2dca5ba2b6ecf430baa0634b6e81a1015e5914b818ac1178e0a54b8ac47f09ea12a2b89c3bd2ded5c4631a81f2ae1b4a3c5dd8193077a1734b7b56dda33223bcb6e486590ca2332b5dc5d124d55adeb5d89a524ba0f2c1f9528fa51e528494794d722c65c2c99c94e30ba21e04b86933903264794949898b13222ae4875892b0d0a5adab87c71f10d55c36b228ac2ae17591455f5709816a0682947d28f16215c1e99380d2a51f458c5dc8781077a4a3c99951f7a3ee06aab82d0d70e5e13f42d685af099615e44275703878e5c060779618adff162cb7452778ba249dab7ec98b132a50eca36c92508f251b2b7dc4d90ea545062078591228201e423756f98ba24792b7bc97f07e548261be9208adeb201c947881eac571764278962b27055bce0719618ade3474cb7456ef89e2181ab76c24f22295bae20c960eadd3173499154a98b1652a2435c75310d612ea4c2d2b713092af655e84e109ce2ea255ecab909b22af2b73cbaf1792136c56153d58aae4f52b70d6e124415ace3f396b2adcb251492e96dcadc74a040d0499392da264ab70c8f12d73155cb5c47e78d0a163449587e70aba4912b6fc18d25255b761de83f2adb70ecc7a156d98b0e1e1cb6256d78b0e1e1c0c6898eadab0df41c18b6c99731a1465c56d38fb24d52b68c687070e31fab67c64d083924262c68908ac9359241f7500b901e3e6e1f188509dd7402c77582ef1f355b3639987312d971ea43cc862ead931a1463f56c78706064c1de96c50aae4882b62c3bd03260e0c84a92212d7223c2b61c4fd26d95b068d286b0ad7f03bca1c536f8706332a8c8d1910359248e2ca84f70c09242629a89230d2624244bd936ead7b1a1c3f047e3a1b61f8ab5dc3cb27155ae649593d4ad6f1f7c2b091b2ad6b185439c56b391e20fda8acc58f22b15ac62ca842f09ee11ba8a0c40122815abe1c7910aad2f292cb4b549789ee10bc2ca94972c7d5ab685e87d326854fd643b886e8fcf24ac48387e727ea112286bc72f09fa528c86b8604ad57477c42756a98fae213ab53c7792c1d5a963df837d0fc55a8e32186b0ad430df40bd9220ac270ccc3259612ad3f1e0440f569d922212f2b4dc4fb215d5a66407908cad2f20dc41a879721215a56040847484270ef41eb8d22830f004c109818712920dc2b49c0452cc550ce30a9432ad233dfc7fc82ef1db523a647491e4ad1f186c31186b2ad1b186c31186b0ad17092ca095401809a5002b44c06f1c2924363ac884e8b5324342d456878636012410143ad83b607741d656858f7a4dda729ce5306555a0e04d8100ad031a1c798567f82960b8a3e9c7d90fa64242b3ec61d0c561c3ab3dd4c12206583ab3cc2190436019c33853858b1e45649c295e4815702ac1385677886644e2a69c61929a559d6342906cace7086c7e54cb98d0e32e29b9c45b26e549de2c392768e171934366870aace3185c31387b0acdf0164041566d8c2e189c3d754138ca60a3caeb418186ce0dbc0c082e286bf0a0ca09435d86be0d742bf566b8fae2152a1ec807287650f2b34c5670b8d50ee2f5943a9a67161c2c68d32accf10cc23a549b8b22526ab32c64f0409504e04f80d481eb03d4a0956638ca6080ab30c501099d597e32587aeacbb203c41b565b8bde10bc89c5659886219cab2bc0e3287152e632694b8acab10bc24354278f7e509ab29c4cf09a610bc28f565183be0ca2b27c2610751151e2c88546ac9b0da43f0564b8ea659264b688f2ac8f0e0c5b8564583264a4aaeec7bd0e3a0f24aee528fa51e0fcab21c00700120402b1fc59509ee46e286ec3cb2c7e155c86e4c7f832631fa0d4c10b035159063bc8330ac7f1ef4a3fc3cb07ea488447685a7133134662ca84f7085e11b423a804128fd33760c983bd2c31335e66e87830f02335a66eccdd0f0e34628a7c4010a5215fa605d14f0d16302a933c58724cd58f673382f11c8158ee0f281e106d958e68148edf0a664082646c3bd191958de23a846f2c6b191c88f563380b200ec0434a25944a289c0114a1b9436286401147e18fc215543f35267a4ce1f9aa1dc193287558c619983290ee60b929d4c4fb275158be2ca84f70c0d58b61df83b91851) (q (ReplayFast.packedGroup 6 0x89c7e1574d89b25d32bb7c6852c2d5db6950899c99eb137467a576987623332b64c4350afd486ea5886b2a3d3203c37b9347227748548ef474b8d0e4bd20ced76d29ae5b242cd819d16de06343a58b9d0b16173c9919301291224e449d893d174a2e6c875919912565da40cf8b9502a644ec5cf868526d60be490d87dea2770b0489d419daeda535c2cd97712eda535c0ce4ccd901e472a0ced6c90b3606745cd85870ba62e74991893d120e24ac49d9199127243ac3a589d513b25db49fd8b830fae11345cf91e9172a1a142718ccd0abe158422487df0a6650728f4c59b2eda5b240ce8b9b0b0e174c5ce9323127243ac0c683d3035a037485880ef173133362c385d3173a4c8c49c90eb0aa706348f4444d901e4c54666884e833b5db4b64859b0e965ca45ce976f0f5655a498a8b9f0d0a274c4eb85e1173a138c1e9858d0b9e4c8c49e8907125624ec8cc893921d614bc0c681ab035a154c2b0817902ea113422487df080a00b431e854f081a054c47d819d01222162bb9c00d003e059abb8d6c9173a5dbe9808ba4aedb166c5cb499b901e266abb5d51b24295da69fd8b830fae149c2c883d3035606b40b980ef26862e62bb3c0a101b15c8e40786f72c2944ee3ed913aa8a71de4a2956c98b362c32b51d20f0a9e16448815615ac2a21427f4c2691fd154a623f94fea5a7138c67952a1a4c60ea294dc4d71a1947ce326911ea2770e7c79a8f4796860e145b74ba984ee3c4a4e7c7bf06fa4a824e5d1c52eb20fc238bc04902dd166e2cd874b2d921c5c4e589cf031a48ba2cdc71725360df45c98ba90e96166c4e589cf0d0a0f1c1b981a707e623b4ba7817307d23d1c2b59097a44e2f0a4e7c3c724d25cb45f349cb8e2e0f1cb91972d17c11c5e5d4843b0e961f6c40792d30e821a1438b85db1ebe223e8d28719ad46425c41847178e2e2ea496986852d9206342cd82230b1a042494d837d07065d944e589cf0b9e252c2718939127624f487591991256241c1e38553035606b422684490ac205e40ba802d0fbe01c4436886f10b2223c048913b03391c5e5d492d30d0a1d043a5880f08761f6c3eb87170bb6182c7af884f09fe4694a944717a5a61d2c40796c917524a6c1c191f316f20f1c4f989ef0d0a203c0c6858d2e060fccb0c8bc711da23c447980dd01d6039c87588e11256241c4b681ab0abe15840ba87df0ef24f14bb387530eaa113422487190e2e0ab431b802d26f2202c1d4576793e227d440784d51776178423f84cd086a424c4184f479e8e09141b751f38fae1a144a584e3128a24fc92e896d07e60edc8f98856a5372ea496986852d9206342c6929aad0b167425a52d38e964b4c9349684aecb0df45c552d3ae464b4c5ed5723ae465b221d2c04b07495b26b6483bd163e5cb6937961aa6d7138c2c685df26d55b26969859b17520aecb64837306fa2c2c58c8b070fae1a141e3826107e623b487588e123660e8c0b982cf06da09147af56c9ad922c62b42d4d71779589e38f8752a85f138c2ff52d38582166a964c56909994a86844942f2489437634292d29ebb172c6034c0ba85a23d25a6c5e1019a1c24b8a48ad809207f22cdcba908761f6c3a58c0b24d21ae42ed859b21ba2d345a9962707962c140c696850e3a268c7ae92c9115a1cec26a81ad0c0e2d1c06e972ca1bb2ea42c6868b070e43740c6929b878e4ae286ecba9070e1a2c2cd90dd163d302e605859b25362d2c9808b52a537166c5d4868b070e4a6c86e8be0a5374a6c605d7650b362c5c58f83cb2e3e4a822cdcba908761d2c3ed859b24d21ae47af86850d162d322cdc59b031a302c1c38b4b2ec70ef4b90c5cf2ded302e2cd8ba90e960634407858d0fb63cd41ce87d710a20edcb908b4b0b1a1a2c95c459baeca2ea421d8c0b0b361d2c5d4843b0fb65d94407899b1afa203c2f88f35073a1f5c428884f06aa0d4c395857f1e1a443c21c8e7300221cf41528f1e8b371f6c2cd839f1e6a31fe1c18387167d166e3a587db175210ec2cd97650f56177c2b597631817302c63f5765870e2c12bb1c80f1062213c95687571ebe1a2c602576191de0fdabafcdd51e02089c786571f8b165c7a93cd279241d5c7e47688f5239a47fcb8f575d83ca07841b8575b8dfe0ec2bacc8ef23324b02b62d5650ea549a62ed926897535b143a585db03260f1c86a860b09fe5c045d457578f564562baad1970ad6495aba8c77922b15b16b62975103260f4cb0c80dd01de2f1cb72d0b117755a165a9968516995b16ba896e52d8a0e0cb918b08ad8b162cb908b092d8a1de43c3975516295b963a596e51296421458a87ab2eab48345885753aaba447aba8cbad2e462c3aba7d0eb23654f9e1db927aa62b203c956474ba51e1d2c5d152538b5e214290dc56123d1480e40385d126291d2eba894d7251e1d2c3c0931d17391d2eba8928f17365ca49479753172a1634ba885dd173a2c342e6818d2dd224e449d893d127e24448cc890712da480c90d8b9f0d0a138c7ac84f5173210a422484050e95486e9478b0d031a2e74ba98b950b1a5ba449c90eb24a65d449478b0d173a5d4c5ca858d2dd224ec8cc921b263a2e743bc974f2421486e9478b9d263a5d449478b0d031a2e742e69753172a1634b74893b2332480c49e8907127243ac3bc878316de5d5c90d87dd0d164f9c5a1521b8ad2) (ReplayFast.packedGroup 6 0xfcaa16c55528595f861e397e0b0fb45542e281d527e161ee2b5871526cd61e69998153059e1de41975699875e5a62c3bc37d249161d62789784b0e71f141e289cab0e34c144d2986fa4ba47bac36c069043953368d08815280d4f0e3df94cc91d3201c47453978b164e5cb0d498791da261c4bf91cd0aaa4f0aa5bc71d296d61ae41a87f70ff2198c5255869a31e4892c33d04f1f2e09dc7f252fda5fa4fe449c53cfa4c24d9a9bfc5090dfa176c41b8833279e17049bf58658fae5afac31c3cb296e47d2c30d1ff1295617e8da97b88df31be4317585d8c861fdaa26c3fb2899616e3e588548e8b18f43a25117888210223c7c2730e1d1d16299913d222e1e3a276c745096613b2c2cc27304d111563b484550d71615e2b6835722650e8679b83a11e2543061ab90c0b0ab187c35a58538e02129a899d133043e019c2bf585185f623e2c27d0f303e561360088009010d612e00880090105240601b8900b0931d14add4eed806a00e4776584788d6022ac22c14302c111963f984650d71610e3b782d883e318fc17d803503e1610631a81f08c230cdc308583f844a07c2c1ec5c5038d53760e494dcb07714449ba583980b25422c1bc195037d58a627f9628b06b064c8fb583384ee1ba2480c16112021032c18d83105ea0bbc80058319dbe0ba476c582f9d7a0bbc794582d9f2e3ba41779008b05738142219038a0ff10c42394313862641fac14c0130032040a0d2c1a50cda0414a95873b0e72455430b92169897172c2e78c4aa73306349cc85fcb04f0634a334d3d8baa34f24c1c58b130560960e490d4a33b46748ac4611917a232cad0861105b1608e9b18408b04326548ff946ab03f00fcc0ec649040520be296852702dd20a64178828b037483cc0cc77305bd4a162ef86f7250a20c2c0bc053004e042c03958158c62197422287490d1d604e12a8082b0230294138580f80b20214803c00902053e568038f9505d240626bccd771af2171abcfc939128a238492e83a707e20b3cbcf499990060f2c0c691f707e615844cc580d8b1617faba8c5d5233246d4998975123c9602e44c898b26624cccba8c1532ea14cd699a9084b013082415c58078e5e5022762c4cb099e10dc08047b18f6e57c43d84e35863a598a70ec09101792a365468ec51c3a00dc71a4ec5805e00cc7624ec19d820bcc7c2543f8ce250fac02c80f23f1600eb6a9082b0031b5c13557ff875e296abfec5df101e20c2bfdcef120520bd47d457f98292059abfbc5270a561eda9bbc3c926ed5fd61dd8fb2afe71f5c42b57f18f96433c9c085af0ec2213abf7c7d704e21b5c427562981f658a40e485ad0b6213342bd81beafdb009c31897eb88861022bf4c2dd05be004c3108220afcf04245748cf909ce3472bf2c3c524de5892bf1c3c302f65f860c691f6afbf14549c057dda5625262bedc58512415f662aa91b0a99b162ca6651dda7f64774b7f57d78b9e4c8abeac37507d95f4e1f1935cafa3478498a52fd8326202497e85feaf9f141435486fd0ed55f362e685fcad2b500c3fe50e38f42164c8715629839258a2289c5132d2934ce2c58d328e1712343855633823658ca055c6d901554a9e95492a6a55751bc955523b8b0a48ea362c3fd0d895d26ba484a4a7e74fcc42a57cb8d3a1fd2be4c715108d1b6e24086daa3cf17348f396e8af8f1e74906560586221dcc3db53f98326473487588092c09416e82e905b0e8641620d7c4d50951038e07184df035e17f41db893910ae43ac488871527f15f1612282caaad71394ab541af89be17f40d78938af871a74218846cac0703bc2d24999933223b2a5bd0eb239a210c42285a72c05261e1e588ed11ea261c8e691ff296e156abe0c80306ea470abdfc5f717295ef63e687fcaf77100c1ff84aaaf73200c41057b797ae4d745ea57b58e3e2f3aa90c8450aba5482bd9c7cb25be1fd43558396af6347fcb7457af886a13327ced0bf0e6d33d667a8f9d19f533d62718cf49a9b17342e58d4caf5b164c908541ba836268a9bfc651094506be48890eb01c606bc0d6855f26fd1e163c29378af572dbc1bc8b82af5343ac94d57a787062dcabd2c38317015e8e1ef8ba4af4340842219024acab13ecb2a579f86e60daabcec48301595e6e38084a9094e120405582a1057a444aa37c52928dd10663eb9211083215b4bae9216af331c042545797870e5af2bc6c4e90bfd2ba6bc68ae909d233eabcac66b0e715e4e25584a708fe1472bc8cf751f4a09e471b578f8c3618b43da578d89ca138c578578b8b9a462abc4c6fd0a0a128ab28c1e52ca15e1e27a978588fe133abc1c7091071509ea138b6ea17342e4410490191262402bc0c52d0a560b92bbfc8072efb1b8c410577b8dc6413abbcc47f09e612a2bbbc6ad08d951ce23f9472a50f17bc94353fd922243ac2d385a327f95dd620d8548aa7342c435853f9aa724fe2bb8c68f081254ee47e8950a7f3137c9fc53b388fe13bc9ff84a90e2a4ecaa9cc55f097551a63c087dea537064c94d53ff88fe13bca1148c784c2231a455d55d149512de45590eb122a24e4a9c84b6918f06b415b88c71155169642788510e2a0edca3481ad0b4216942fc93ff097151a645590eb122a24e4a9d545988fe13cca34529b81c2516292cc50128d13f0e2f09258914b22942fc4f9d89c64a6a707ce0f1f3a))) (q (ReplayFast.packedGroup 6 0x12401f86491d66373c78c82f9046e2cfa430c273004a194c1908201008a3cfa348cf1304460c2478a8639071210ec6de8ef50dba09cc1908025312a624411c8f1d1e32373c78187dd0cba1a42308c03722790c864308321006e3aca184cdbd1dea09cc32a83092c12373a184c61106123c42308cdbd1dea01341398655040a0c5478943099b7a3bd413990f5061208e478143099b7a3bd402682730caa081417390f504460e2421d805519be3acc014807510da184478783091e2518460a1861099bf36f477a82730caa3c5a1c4cdbd1dea1b741398ebb1b9e337c111824d0472092478c8f031e22389c78a865507123c5e8938f12871301341398655040a3c9c78e87dd0846440c75997ad1762111478b84971e7e0c24787814307113c9e173804d0caa108c29783a506223acc787802902866114308888c9c4f36f477a8cdf049a3c6411c8f030cba3aec318824904461b747898dcf088600b47888861004a3c743ee86918d2233864a888fd1da5218619083231d663c74430913c99bf3aec6e78dbd1dea1b7413990f51e2a00b466f8f190c926254aec82011e7e01241918eb31e3a21848944cdf9b7a3bd41398cdf009207f41908f1299bf3aec6e78dbd1dea09cc87a8f15088600b436e8eb31e4e3cfc71397ed11f622f47f6800b10c2553c0ff8f1d0c3214cc8848cdf05c30bcc78782e1066a0d3c78180550cba08bc1084cdf99c2337c2ee952ea2133acc78882f916e1218619188609fdb43d478a81fd31ea218678e853310c13c9e87a8f150c720114a0981fd1e3a14cc89e8f1310c30c2418a8f0f10c23c42769c02d1fd93aee6de8ef504e600fc36e8ed32c12092c32986551e3a3c5475d8f3f1c4e0c24190831532193aee0978eba9e17016c0414389866e0e2275dd84d01a138be12292409c5b095c3f7839e9c57026c8b54dbd84ee3c7a012c2732a9e530432994bf28aa088c012804d007e36f4c859895047238ac78d8ebb1e9a63f47ad8f0b03b6024c1fd865d00aa01d443688bd10b256840a1833522123c9a715c2791e2a3c6478184432fda389602a890510ea01d26dec22304e638bc7158dbd312a08e431c8e2d1c4a110c02a982300e93cfec7d8e2897532ea479f590f84aa0e7ac86ceb31e1e3c44299803310c224d2c85cdd304f2373ab04c03f2c1164260209442b20f3c7c13a8f00b20b044457c5903863a0924aa25901957602d458843a187423c8ac7fc2490fed63f67ad84431e9963ee79f82791e2563e613980d6b1ef10ec04258f5864652fac79c88723dd63c60c69436ae430634b9058ef90fa02f295bd2b7132d63b62e78191016a4bcc2fe58eb8b2a13dca3b94228ab7267445388090ab646cabcfc1912f3d63a61df8fb2a88f511c0f7552f809a54bac73d3f10b8a4f7ac72d38d0afd638e1e593f923e963863e592df101e50243c887fd106e1b24a0158df8852136c25d53938e464e4ac6ec80910854b0e3e592c2ade35bc41f958db90224f12c6cc5df0a4e152c3ce95731062012c8909442b1af073c0ce58d587aa6212c69c2cf03ea0cbaa72c7f50ff2500c1cb53f3a9ca4fcac68c7a52f59633e0ea8f42b19b00ec04298cb8022034ac64c6af31694e9626d93a4b18f064447558c58bbe171a8edc18d23b551068759440b18722648cc91cd127621042aa9322b18306341e581a1113243ac8e694410ac24e22c5fc809251262f61ea899d24c66212c5dc93b31765102a1bc3c7286d1b4e85f940289131b4c24458bb8aae5ba2c5cc5990ff962de32387f4ae7b185433087b70fe945062cc93428827104c2e185b10a0e45ecb9e81492ff203148a0928c8827170c2d885070826032c25253ad87aa4eb2c5ac59908e962ce260873aa437192490d52538f96494c86757eb83ca07841b34fed8c665faa7e2c5750ad215ec2b794b104b2115c35a4f6b84ae1ad2707cfed054a3f120f3c1e71ed608bc70741e783ce08d47074e179c2e41d422190689d533f1c1588ea89b8700b46e158b1a99a1daac57d0511fca62b61538fbe87130bb41c458ab8ba21e04932570f900649bc9d756b98e3e0ae2ae2c79f27d14e561be91c2a4ff005400d8102a4fb14ac17148e581ca5c3a1a4c8070f060e0c16887bf0692168493e927f1316155c9ca43498f7e0e9c1a496b911c9295e52b98aa814f029c0814d35888643da695c27b0c76571268bc6151a69336e66b8d2b1a2e1e2c66d572f8c7e5cbac55ca9714b21e2c55457958afe42fcbca58a98796063440191c5314f158491058a584b61ae2c51d8011dae213ac50c6632962432421185930d71459635a86b30f9e4592c4fc64d092a145c8b1841ca10f627c843903b0e8640f2c4fd03f208e1d24826589d8266047c0df532d8b26177cc3552778f024ccc9969276b137406c7cb82251f7d62663af94cca683414c3ee904aa0333b6c9a09018b12f625c17682f71ef1625e7bf82f11ff1625612691aab1270dd48c9574f831a4c9446e92dd8aae5d3c44c48dd8ba64b721c4c38911ba610a250c02b2b4212846ee5891851a3b4ac47c03d04aa6236091966ea1834304b3c588b8c7609ecac056ef8bb25bbabbec5d52ef9622612295b2b10f2384c41531b8b161ef498d56079012064c1eb9606b10b0644b2746ed8dda1d6c9b35883900e593ac40c807213946fe40191beb0ff1bfcbff4c0b9816) (q (ReplayFast.packedGroup 6 0x480c4bd51e3878a53f27c2c80f03313b1e75f8ec705d60bbc7c251cf8bda165c8a751c184a6607a5d4cba91df543ce3e790d78be606148a750b58b0a4c92803c5bd0b6e15fa7e5c58925d13f2635e863b0dca43ccac44f158b623f22755c71f1a21385614691e2999f177c9004cc38c8a459265dc2f72e5d323640d83b4990b165c3fa4c818ca6581263cc27f2c112d961278e3496bf1734c10946296bb13a4c76442b885210aca3e4b5b8b0a1a14a344b559c6a1fd2570c09b2a2a542252ac007200d26369c587811319294640493af239e54fa527c8e1310127164e283ff2ae528eeb748555271127162c98f149387178494349a5a39a466496091c8915f22bc25e81c929ae2d7225ec4bd16d226945ac89c316ce492447691cd244a23c449587bf16d62d748558b5b0b1a4914b528b650ef24c524e1c37d16cd26964d29275059126962cb89c513862c1c47b89a516c228ec1ca8b5502d6057c1d88ee894772d845838b5914762d540b5837502be3b7a51dcb590f3e4b7c1dc8b6b136349bc91249a58b2e58742ed89a514760dcc9d349a5aae60ffc3ce8b590b2e58742ed8ae1072a460497093ef2aa628ec52a8a51136226945274ae1aae6152c02583ff0f3a165cb0e85db2ee628eca2192fa947755cc3ce90e31476125434f941e947755cc3ce90e3092a1fd485a8830897b12f45ab48af915e28ec51ec109039528ee25e8b57115e072c5918b5916d22c1c84490eb11da23dc51d8b6525ee61dc5b34a3bb1262d542ed983b16b6273c5b385970f3e0e5496f90a116d526961e294eb2381166e2ed859b25d922be5b488af164606748d48b66921b49144bc91cd26ed22be5b484bd197a15ac2ed860b28e210ec8d4890d14762dac5918b57160e4b5445789a523e22d9251dc88f26ce3d7c9398a3d1ce60384558490d997a15ac2ed94a3294232ec4868cc326ce041476b98b4921b4284591471987ce32347a5459b8ad6402a25ecb690bb6642c4868b6b101e1f5cc5191552d52166c25e860b24d249ccc5a44bd96d2642c5b5880f22aa072c5708b6932162dac486859b101e4554b54871524f60edc3eb8b07031a176c71390d724ea2d7c5ad80ef0979166e5b2880f22aa5aa438c8b591476166c1644a3b96b2176c407915524f628ec34287db0876223c16282230fae628c7f881cb0212049c09981371d56398470a8097054a009c7e580bd06a608e443c90251f4622d41c181ea911f203c4474a3ba8e2072cc1d8b5a8e33176c2f6880f03322d64640871923de23cc4b68a3b18f231f6c1d81ca947728ec38a880f0d0a1d343a986dd09b220dc4188c7d2d9a0ec238cc7db0bb651c430586850e323d7a570cb6932162dac407915516452436c8d890d199e305c642818d16b24a4cc8b8ae0921b2d9c40796a90fae176c8d4961d0b2e4c1c1d89805106e1e6c486930d27ed646e9a28b6aa287165c98350f1a1e2450c04159198ef220c2c8bd61d0a162d72c6dc79931b55c76404971cb22b1ef41c189cab2271614aa3590bb21649c45ac590bb2162da2c88c71d2fd9642e5b38b0716b223dcc85987116c9643627397a8b217165cc7ec7cf0d5663ee1c987fcb16b176c3058f1f1ce60ab43b08f62afdb2024a3057a9879252f2b5ac3bb206157662e184a2ab8348a4842552faf5224e2a90c7a522b153ae8e689110e361384a905491831a4882a38cb5b26722d72a30d26f108550fe0e497dea74f1e74ab987f708b64b8297bcab116d21454b0e4fc38b2e497c28786a923a2175c3fb857925ed320e1f0966a98f71b24b5a93f68e33203c8d285db197a527c2b593670eba1c6251ecc8119061a1463c44bd947a10a425e4a3d923222bc0d68b22897b12f42ce84791f86226487581ad147628f463d937f089a0ec27e1c1a1015e3f0c5ae53858372041297bc46d316a1944a3852eba23a50fa967c00d2ee64e128c2d36d22b2583c323804b26e6116c28486b483570634a0e91850355493629694eaa48360a40df48e38f8a202492688e3108d3c262f0949086271dcc1894ef39e1208cc77951e38646553a8e9c8d7211d232e2ef85272ae61e742a587f722fa0ffc323804b2ee615dc3e687c92ff218bc52588ca8f0f177c2c9879d26b10bfe3c3837905fd22962e7818d114945ae3d597fca27b005c0108189229d442628384a89fdb1f2cc2d946110a13cfe88781c69e4f422c3fa4f1d8be256fcb3c85bd280d3c661a995be9e2f00f40b64f15aae61e742ef955d274d3c3e967803d27b5236646c834483330074010819928dd3c0e27c9422914349340c888e71142237277ad5452a9e20ca75dc50926d93ace1dc91e29c4f458c975936c9b9f0fb48e9946a9b7b177c40792f699bf143c9b64ca78f26477a652d0d70e5e16bca0348cba21a20c2430d255062e5d5a348c6430eae1c32308c2ed3085183e18082de87131b243ad870e8643191c9f643098e921f7422282370c1d00a6014807485c3076c04b805310b100961308024843f08dc5a240259e260c8478883091e2a0e246de8ef50dba09cc18a802504923c7418a8639087607f40ff80070016012401f86150c3219247598dcf1e3214cc30888fb117a232c1708f1d0d2208bc781821f066a0d3cae08f0e8d2332949068ca686430c2478a8639071210ec6de8ef50dba09cc34888611e3a3c4c19081fd03fe) (ReplayFast.packedGroup 6 0x24ec8da8199146617348f28779241a288a0ccc3ff001e00842ef81990a91038e28b89d913d2003c010801d002e172c5188a2d135e13749cb85fd146e24ec4a291b524ba49ac519880f01c661dc50d40e38fae27a42e580e3142e54ac9ef451794d228121fcc5d52662228c4cb91e48333398c900417194d228144ec817103320fe428b89f513d227f42c584dd0bfe27f449d91990c46054c9c789b88c4724f42ef83ff0a9e1eac4f089c907064daa28bc17113fa06640b8862313b2145c4d3462393b205c40cc89a714d25a344f486290c4619dc53d8a950d0a289439a8a47153528964ec819907f205c44d385e10cee2a3c6988a95145617cc53d868507fe003c2018021003a005c407946f144a062c4a585cf127646640d08a5327c128ae5478a43077a4bf454d85f11f0919de4ec8171033227a45158a7d0cee29fa515c19913b205c41fc89a7147e28ac2e58a49145a17841ff84030d0a294c52bc4ab026a128a529c6dd2c2d29262f083ff001e100c00e851d28e128ae0cc8a2a947f27640b88199147d291e38d9074947f27d44d38a31a452252a4d3ca6913d22a7c5528a970cef1374914946a87f3066453481712d1a27a41fc8a3f1512292454f89a7150235345548a9709ba548c4038b5f127629648cc91b523ca2084bbf87890efa1b7c5298a310d1219dc3a18a470c2607d445881ed2a563e9a518c3ff20ce14cc9988a30949318b430d819914d205c451f87af2d1a2924aab8aa125a22a3a524c62d0c3606644f48a6913b205c451f8a890f5e5a341ff84dd153a2a0c54c868528d6419c8369077127a14cc28e8a57120e3bbc7e5904b07fe0c5cbd0838714920aec1da4a9d93d229a44ec8171033228fc54484dd1a662a2e2e692290bf12a2653f8aa5153a2a9c54a84d728d61e0453cd203127528fe4fe8a6913d20ffc2018a3f153e2a0455484dd2a46201c2e6893b236a2084bbf8a8b0dba294c2ee97bb0946033428e4a3f87fe26e428b85dd141a27d42ea894b263a24ec3bc919924da153a28bca692d1a145c544906d0d0a29e20ccca6902e25a344ec83ff001e008451f89fd140a066429795e52c1e059c193831f064a0b9c1ff8fa11f1e405481a80390c820e1ca86840c833306644fe8a052d1a18b430d87af1f4227b49688a0caa2b5934b7c419993fa28142f6968d001e00842ed880f033245548d881692a2a0ffc7d089ed20ee3bbc2999066aa2b5e3c7d089d120960df418c9024a3630ffc00780212bca583c731c7ab02cd28fe0b889fd0c5205c4311873514d25a344f48a150e363e8483a4a1f9f4a398c13a8ff282e329a450f8171147d297e1df98aa931b281450685d507fe285450683bf0f7a26348d896a713d905c652f817113c9297e28a936d14bd4dde0e494d694bf18b430d87af07fe27945028a0d13da523c3c083b520a528fe9bb89e4943f276453489e92a2a287c53e8a810322252c49c90eb14be28fc542c3bd2b59297e53e8a810b9e4e5c542894b128a4974c3b8a5f0fae4d140c283e11506201c1dd979eaa2b27a44ec89f509ae162491485fea9ab09847ed54a38776593aa47c50d019a614aa46c08308dd0da63c0948d06d24ccaa45c1c92e5151f628a81c90e254c3e40f91b5261d51c625284a30e120342a0dc3ff080216542879776a6ef0ffc0078403003a176491c90ab0a12163ca0884a30e020342979c3e122aa0614c1e4a6994d22762763c91131bd3b0605a92f2896f10a426b84b69d7f3b1c75f82ed05e23b02452c4d711494ba6a0d92249e430bd479052d5a5aa28ac2ea85d315454b562e69470950f17144184a6987fe29a44de8193150e165c96a9377141a2744ab992e913da4c1c0b989c92366229c8cc88dd13714dde5438a69137a0cd42cb85ed227a1f2c8508a14a5ab2a1c2cb85ed14d226f40c992d513a244f43e5909f14294b561de92e902e660d2543ca8713e9430e3e5974694d32a1c53490c325a94b863c591baa5ab27d44fe941f13c929a61df83b914d21f2c4fa92e113a1430e54389e913ea165c86189ab0392489c4f250c393724bec4f685d303220fccb9988ed11de02bca7591b513ca28542ec91cf2f76283436e94d4950f430c4f489bd150e173496a956d28fa17f296ac193077a56ba543d0c3137a0ef44f483ff141a2a1cab992fd13da28542c187cb101e580a861c9e907fe430c96a8a0d2ae6502440789b913da54ac8aa85832fea27441b9837506f62724a4789c0a5ab1f2c2f985cd26ee27440c290f307c24b542cc89ed13c2522c26b893916be23844e4839106d60b3c1dd988113714dde1dc93772de1522eab6946b28fb278426a84dd291627f29bbc58313da16244f0800f004227948bd92f72419430e1ff93770b9a28541df89b9237a1de4a3e89d1244a53f44ce85810b0646644f690c3011951f6879858124565ba29bbd377141951c62e785cb275d4dde4f483ff2ae628544f68809077e2a1cabe946a950f27a426e89fd13d2135c26a8a8729162a0a8e7c7cb26ee473aa34c5db0b2e4bb2a0fc59724714a5e94b8f5e95470ffca0f4a69954629a40c292e8a83f2a84ab98a8ea75f0ffc0078021003a005c512957314654e9e1f0935ca6ef4d740db91a8a5f70ffc00780212bca583c97bc7a502cd4ba63e791cea5c3165c86b52d58b261f3c8a741718a1205c24bdd48d0f02))))) (q (q (q (ReplayFast.packedGroup 6 0xecc759901b02e6205c737981124063d0478982a71e0e08e484d91909cdf0f8c40783b3102e3f4c7a08e6f055a0ac47898f0704d609fc1ad91919df60ba47914fd387c6203c1d98fd31d3646447f095fb04720d6caf44fd387c6203c1d98815102e3f4cad68e7b054e39fcbf7826b04fe4d7cabe55ad84720d6cabece7505d23a1a7e9c3e3055a0ac48c88fab04720d6c7b982e91fa5464640b826b0576072a63bc84b206105ce759957d101e0ecc4008173232231dc0c883bb0702404480bc84b202e0eec8088f2b07da480c47695ad1d1546460c6880f23220e045a85191877a2004808919107da212c47690172b5b23848d9c2ad075105ce1cb87d72afa56b40c683731d66203c1d988010b7a17c41de919107da23b487588e1236642741d48173059e57cc42583532bf70a941568fbcabe70dc4a808f36ab5b3acc4078b38aa0356b40e74eb38b8a56bc759818507c2071ca8085f52bc3049c0ea55d386e22584b3555cdae921c42a80c3bb1d660f842e28185038e1f5cbae95af2afa203c1d98815102e16bcae690a72cfe0084770815f17be2f5c0e4858f21a215249079829086a5402ae6c80f1d660f840c287d70b7a17c41b5837117be0904ad6d0c10b2e0e7a759c80f2b5e3acc42595cd102a0b7c1d9900585a256b480255cd901e2e42759c81505be203c1d98eb317213c9e2c987cb0b8a16bc2f8866b1e4d56be40796daab5b0ee4168900303723a1c15697d50746563e47088ecaafb203c58e5557901e0eec1f083b3206155061d9953e9d230ac41538e9130223f5aa9fc8172062406c1a9884b1f7e4144c5782b104e2029474f552b846a3da293ec52d24f94f36278847f279a4d3aa87c80910c70efc1f891c5285a23d206fc09110fa02f406080df02ae218aa86c63b309e1b9aa7bc63b2b0623e2646cc8d115d04a60dc812903a136ce6b38db70a6636caa74c23b1e31531e1398ed6a91b19b410e80110e7951c6293856f0aca47ccb67804108e908f611e95b8a8df0484b37546384a26072a27c04123e550be31a82290cba1a3aa13c43b011514a63308528a83716ac2b281350266181a9f0c5270a5a0c5c78b53d3827a18129e1c13303a914a629585290c86513a9ccc75b271f1b2439c528f848656d2415c82b251d4dae2dd85270b56504420f52fd807614a4296809b2e6d4bde293852d2e954b9e2b29668a5c3089c01582f52b9a60fa276c10f09d94b462ee84a8a54f0af4b3d825ca51f192cbfb526d8c2a185c39b525b898a132a00bc017003a0402901c1b9024e072a8dfc43f208546762bc884d099545860c69618a29f16b4265511d88826412262c5ef0ade13142e35019814a0402773d0192b1e3b0c17b8ee69f2b625c7ca5117931a0742871c73722ee45820f5d7930a3d01d601581eb2b9201d2852d0a507c5435e2ec85db2af12476013811100e513b66e1844111fe2474276509b86b65fa2846c14b02d141d621f89e4a0cf0a541644fcb872a0e4c16f4fa1883a50c4c5b4f85a88a50227c0d7b11345102e221840a9ecf1d84a7449878796261a3a2c0370e893d1e2be98569a5700c46954a498b9e4e620d2c1e10349113654e844c93cb00e45244287850e2792790c5d52f71238e1e888e29dbb1f5cc514e21953a5f426e1c639222d35361bc93c29a7b04dcc094d338c7660ca206c641081932ee1188cba990b1f2c64246918d921a42307c34d0c1d34c60368dc298ff096cc234247848e574a5b2c5cf1a792d7e40d928e955300fc5b24aa7851e57ca14ec29d1c412a962ee90e2954357ec0714a9fabfa038a54ed5ff01c52a6e07192a688330ffc20c4217afd6085a54cd6a5284d2a5e55e96e6952b1784bc44a8f8ba2518a544c589285d2a0e63f8f469503176c846440d8072103253fd25b31bd29f63a9956528d529eea4393fa87d70fac1108067223929a60a9919c94b323d48ff949894a700eca144a498c8253dc0f74a4780920c6c0fe4a43808e109424f950f288528fe31d8ddc946f28cca64988a946700c408680bc945b0c340a7894894573e041178f66944f0bbc1798fa8944b1774bba4a238a323b7428e49e5862a279250dcdfb044e3e1a50bd09b1d9127a6aa08bba93cb07fc0fe86172949278631d95889393065c13449bd9cbe41bc13d8f9e935f0bbc79049a7ae52176499c95e092430f248df46298b06248230dd06d20de1d0c83841718c52186c0b8498d8bb621160e5860a8fc715ac9b345178e460f244224171ac1a05c428b41ad831a06b23d7c5d125c11cd62ec81c9219d19de33a92e68c5b0ffc00780210b26177490092f70bba57c228bc3ff0806142c2ec84a487f320249e9419982a61de41fc4171819a1c32071c51702e2276453480e3033219dc4fa81990e6a14bc316861b24ea1ebca0d83ff001e0084872839d02d258e239ac9f519be27b233bc9b91296251492e987713a106660cc83ff1372064433b85f10fae1cd4a6389f50b2a497c8a790d70b5e21440b983b7138226f41c392208e6b27d41ff800f0802005c2ca941b0a1e523233bc9f524ea2632071c51713b2038c0ccca311371038e534817101c6582c4fa40e382e229a4071819913e9188e3df837d07721f8a0ccc19913c9172e1dc9732833316541ff84010a0611b423782592d1d038e28b817113b2038c518858b144e28b44d785912f1a) (q (ReplayFast.packedGroup 6 0x8b477c47e38fc632f2b73c0593096040a754cea920e15b8e2e285b129e142de07e90b6a25f18848974f258bc25e0a77ecefd1e5e0ba479248e9832223a2b66c7cb001e2142b5ac5c11096134ab53c5dd0b2648029c9c0e52725444631b9110ad1f0ee4923958f2fa95a36931988094f71de453d48978dce21a444b567b89f61ce24a0c47f128150360e491a8900b2014a068820acd3165caa9564387022c92b1cc3f311da23d4b06d1cd23fe28eab05c3c92e1d5816b9883ec998f331cb84560386fa26143f24fa985d20bb47d4508d82d642341954a3784f628da872d5d321ca0dec5c755ff8e0612aa9a5c5990f964d2aafec38107e957ee2b890bf24454e1e2ea9386a467583c9199158a70313f49c0412580b2130409295f0ab771d0cadd55f38c7200cc20455f1814a040aae9cb4321ca2d3aae3d1d10b320e5c18c87f4ab5f18d411a8ddcab5b2c6438f8b12ab3309d46c1557d8c2a571aabcc7910eed555e2f084a8aaab047ca8455418fea1ff41ca97f6aa7f164c211512d8bba4a1a426c5930afd1ac633086c90e6e213442595990c8e1ac40de912d2c86028c2e391212ac655e2358c647219215fc358859308465b3cb2181bb224154be2ee934eaa57192412686b4a25b018489646b38c92093435951278bc2129214dc64f0536449a9ecd3d92966160c5ee5501aa2e05aaa62c3d3079a2c9a9edc1910baa5b8c999533da0625554804407d902a205c8ef807ca5c7637c5b8528ba852001ca8451ed9132155ca20437786ee0b4446c51b3800e4f6a46cc3cd041223627e9c8e11fa542d60c89282a14f3e1c1758f7ca02f5dfcc43898a9e6f1ae48254f278b12479a669c2df2011331679b8de8801f003c5b791ed101e0ecc0078cc51706405c7a14cc5a51616bc2cb91ed0f9646cc6698191001e205440b85bd0be227644ea8b83216a4cf4662862f214e053486894b125c63c9c1a6985aa16b2e6c85a9435a86a2e52662d28b0b2e16bc30290cf001e33147dcc1cb0a162e5a662c00f23da2e0c4ea89d9251616bc8678185198a3ee28f6d4c5102a0cd416f880f076647b2a62c00f16dd3ee640a88170b5e164c3e5933d0c5e16f42f88fb925c606dcc2d53bb82be2e6a992c00927754a2e669800f10024c945b78b9d25162e82992c00f16de003c9929435a1562e5a992c80f001e334c99283b317422e545cf87830d0a50d48295325a366334c0c8800f16de4c9491c800f172d4c962c0858f264a2e6a9e9c5932679005e20080e3153e005c39784d2a67b400c3d087f4a4d70a8c78651b3801e2c3280bc5c5039e07541f081852023049c0e35005b1421ad2801c6470c8a48027e9c3cd248d3ee62e285af0b2645f43fe86612115334e007880f1745256ea9788498b9e256a007c00f1092203c5bf4c778b9e296652c83f298373ef4533c2091f724c4c78388ed037223848d98e7a9093003c42483bb100216bc5848b790baa0fcc47788f5233246d48ff808d103e5ba484281530ef216049078b769093212440783b318361f6cb6a8a6698372124007880f0766200463b8cd30736420c60d83c12022064480b4c779092203c1d985af219e165ca6285af219e165c3e583bb0b7a17c48188c77036e06e47e94ee1827a072a424d557001e2c24424800f16fa003c770902e90cb050c017886530853b8659285d5236a49ac5af81cf2ea22dda748c8ef07e539be0e78f4290930eec40783b3206256bc2d78e6e801f203c1d983bb2062212440783b32b5e3a4477087cb0b7a17c4425800f039607540dc85971fa700841f5d0511d3e05ce1588fbe804319c41f5400f9096203c1d98173077656bc748800f1dc20e5c01083730f96200480483f111de46d41f181c92006207c3bc82f31fa63ba42c9816aa00717342ea900518493f4e3fa825129592126ad78ee1109206dc1f14ee18042003c40783b3077656bc7488cc506aa40c2662c3930f9616bc6628e6f87c2073c0e5859727a533162de85f106e239bca804021801e203c1d983bb102a0b7c1a69030801f203c1d983bb2b5e3a443e58815102e16f42f8800f03ca0b7c8538021029a40c41f081cf1dc2400c2cb94b10c5d003ead78e910f963314007900307c24cf2007c00f198a203c1d995af1d221f2c40a88170b7a16bc2f88fd302d65dcc2c9862f0ffa52c40c281cf298b4f4c0e5400f901e0ecc010800f02ce3f4a662c80f076656bc7488cc51fa546463e585972c4219143fe50038f96073c77086452c413f4e804901b1e830bac7744cc58f96205440b85bd0b5e17c40b597730b2633148be87a10c5e1ff4a588fed036e5312748c173101e0ecc748852f0f16400a748c3bb101e0ecc7a0880f076605cc1dd8c771fa656bc40a88170702420c5a78bd51d222c6c1f081cf21375d44817c8ef23dd400e3d990529fa7203c1d983bb07063d0680d953f07353cdea958fba9d6719ac21c4e6f8b8a06140e387d72ba53316010800f07fe059caf84a678736406a532c5d5100216bc8cc91b5033e331440f417382e63acc42483e3076e0dcc40795409093203c1d996b482e705cc4258e6e82e7203c75983bb0766406c1c1837502e6205440b8e911e6e2fa44248815102e203c77086ab048a1a9434f81810e72299453394449dc31ff42cb81ce9d2340bc7488fb904723e2417a82e91dc259fc8014e6f901e) (ReplayFast.packedGroup 6 0x5c45c48d1317ae2f4c1dc8349100e06441be87bf0baa327492488ed11de23c447988e1122246648da892b111225b4c4083a9293a0234410924505aa024c057802f02c22ee436e8bab11261764281887b269e02f425c8bc49a272e6c0b88b891a13492c5e844b98e3e138407287510972045436e933a92d71d444b4896b122246d491b84b88d4f4ffc21786a7288905c6c8b8bd517ae05c45cd8335077e586c4ce919919ef498c68d4cb9834e072c5af486bb0de265a0b8cbd717aa2f64a4a8bb902e22e6c5e98abf0baa201c0c88bd10bb22cc41f081c510d62f142f384e123de0eec4779733205636b4057890f20ce5ce2435c5d5100e06448f783bb11de5ccc8da80af1a110716c2383e1030a1f5c281860322aa320c2e28f3f200d05c65e98bb9038a21ac5dc81710a1617643eb83bb19ee489c99c856d16620f84b1493f131ce5d740e185c3019612a436487392b9a198415d8295197240b2684d4d9269d33de0e48b30993b175495b977e90d732740c283e122aa171480893f0838b34546898c930bb258a4c1281c9030a0f84c738d0919ee071438a84290d0a136406e886aa92b0cd45cd83d3292a47ba6a5d68d1339350e00398ca9a83350c391871d1a8113de27b860c9a87350c6a5577d8c4a18ac39c5653aca6146a721c0d71c854eb69828c6289e713cc784955d2f0529fe9d6872301ca29fab0ad32f17b1578e1e89392a597576c72c407d80fa58524c9c6850e364b2c1fc4885aefa264caf141198336221408c50178322175480b591d84c23f94b84ced73002501a940c5d52efa4a04b8458bd901262f4982591b8d0a239621488e4a97b139ca5e4f41a0363ba47a082f91292414ac8bc7991629593eac7964eaed30afcbb45911ab1e0e9ac85c3bb14b1611ec2393f0a92b23b4a4a88eeb20b64148cc9263236a0f544325905927626741ea8a3aa24b201c8fa88e1074e44941d449b1877226c2c76c5a3097152662e79498b18b02d4b99489787520e9c3618897308962e64a583bb307d44960c891ef04c65ccc4779199011a00bc8929844b16f16bc2e084a4aed31f5c98a8ccd2ed21b6c18c963aae631f14b984f1b84c23c6ac5ad8ef11995c9636f894c96c30644b84432dae4a0cb23ccc79916c262d4bdbc3350322173c5cd83bb23de23b447788f512fe23848cc91b523fe2cc4432894b07c25edac5acb9b13932f4c5ec89c93221625e1e9983f927224eca4ac8e12332346e8da886496c31e645dc8b611a354ad61f0807d22a948ae31b88070322620cc4083a930860994a4a4b618fae0cd42e785f513d62e6c1dd8b6127b22f5499192b5127224ec5bb88e1233246d4226886517ad2d865cd83bb13d606447108bd731462d8415f8abf03aa5b7c7a583e11661346e68d91af8b9e2e6c5ec939717a9346e68d87cf072246ba5a4c3910f9e178454e8b48a35f173c5cd8bd924564c8c2c491d11755346e5ec88090322173c5cd8b77139231dea87922b3186067c99182eb0aaa46bc84e4b49a60e636c3cf856d2c76612a4e4c3bb07aa346a3cccbb90f322e240c885cf17362f4c1e691ef18ee23d44bf8abf23fe2cc4544983f0bf91e665dc8b891692621a36dcccd075e4c543cc87a9101e17c454e86fd0bc21134b0a91df0ae2498485284810db627242e3588797aa492c5cd4b499712621cc4b98630322173c5cd8bd7079a628c5b0984f1691628ec41958f23dd625e5bb98311735621e5c481910b9e2f645cd87c52a1e5cc41bd8b6116930af45a458638f3e4c52c2bc3cd3109614e00794068df31bbc37c584f878208241bd984f25c95f761ba97dcb09f23b447a88d723fe4afc991522f8c92194c3fd4d4fa45e353ac25d0a30fed611e2e29154ae430f1cb9052ef818a4bbac1fc4dd1756490c5e254b7816a066a1efc3df296d60f61dd8864b0675b341c89356a8bf5b341c8945eb0630dd41dc8fb32492155c2aa91d311d96086403968eb03f0eec7a552eb8e3a618a432c191310217549999331293a4b6c4324de7a08a3e3c13d8e5086cb08a46f3436386c60d94975581da612262a262c5d9250d029e032856f0b8e13140535447a88e1032c09d5e5092e4db2bfdc38116094eee9dd8b0cafeb38147cb823520955fae72c904f04f23f92bddd19b10652d3e5a797baafa30dec1c08b6c969f2a0c1c08b4eaf772a0c5be53cfa2764f3a7d4cfa920023df417b900e9e833d0480450299eca0bec75e4fa99f523e1c1789028accb5994a5f8832a9db015432e94ecaf6315a42b58672af430a947b8579f8802100c26580e2af27188434b87b4a94b5294100578f8fde1adabc6c5df10221e5c41a57899fde3f1e83882a71f8d457699280190012177ca8b915d0b22510ab28c00d003e05a4b2857838b821cb4525577582d65dccbba473f8c2a185c39f57778a4e6312bbaca4b25093c6e0128f1aacc303ecb30573783225cdabb6c2692c465d2605481beae6f1ef4b98c80904c20f54bb69288ae5f11fc396515d8bbe153a853c6c90eae4572764d831214e3b22b87c5df02d55be60a5803d02cd3d6e93e8f5aade35fecaa7d54f05ee0be4764554f9dbe0bec7c352a18ca6515212fc25f25413d6e51685c69e9b3d6c7a6843f1ea54ee630a93b8a9a34c94bfc94d09e0b0c74aa74eff8f9662e2779ceff1de63c1277fd6f11e62089477f56f18452))) (q (ReplayFast.packedGroup 6 0xcbca6649ab953e26aaa66c6a3295e53347f6913b0e5e0edc167939117be2e445a88bcd17660dec26b8dcea7234e44b748a4f12714e465c5939129bb0dec5a553919696064440388d8865f0794006801f03be05a419752dd86e64b72971c58316654b768eb8b32a4a70c647a151ed831a47b2572d70315c94886ab79220a3db23748f6898ea443176c3cd8830a3a718849d55183a42e501a7d0d1ef11da23bc470919912df46d468a490b83220ee47d048d191da23bc0fa88e1233246d4485453985a225bc29c88d10aae15548e94887811a221c98949fd831a174c0cf92dd234d27e609d84a68d8b488407380eb02ea05748c1402182be53e2002c0050d8a00844fc81cb219e17645de49f9804243cc5c6819107723e845bd8bbd215627e48088be493f32e3456189fd13f2165c3e5955321562f245d78c7b0e2a213c40b881505960e54b4a4c7b81ca0ee4c6f89131232498c92e88c931020fb419b82b8804300840e59253219e0edc2ec83f311da43ac59698f115751d3eb0e84d528121c549ae83b70bb6203c2cb87cb2c421d3c1b9964892e7176ca04880f0f3e404441a8831215642cc1d78c7a804300848e7961d09aa502438a935d076e176c40785970f960fcc47688ef11e624448cc896d0e9e1e443cd879f0322237455989c7288a2dcc5ba90ab01ca4b8a010d0f312e60edc2cb87cb0be214bc1f988ed11c253740b583b31e86369c77481b9036e057c74f802116fe3efc4038191272153764b983b707e623cc4b685970ba653c433a94dd0ef25bd45e09553215657045e654dda9ba5882ae0ca972c4d25ce2cb87cb2d9a215442887150b5e181426a94f10cea1d4cc378972a9e3165c3e587fd29bb0e54165545f8cea592a879c5970f9606141f090f32eba517a362c0050d8a5704a6ccac12dbe2cca362c0050d8a160c2e992368d8b0754c2386c517153e8646e88872fa91b161dc81d50ba60fcc7a1949f05960b2447688ef051a057c4709199236a2de41ca83af1a2a2f7a23ec47d0d89217e1f1981e800b001442f940d039253742cb908f219e16bc3e5852f1f423d3ca6c85331eca3d0c1d983b50f460c643fe91a505761ad2a6ccebd02d63d0c19283172c414eae31387389b171c24952485fab82217a485c3b91a29217e00293ab0be22f6c5c5885f17be203c9ae940929b2057c5bc8bdb0e2a0ee499d88ed11e62314470896d12160ebcbff8f430dba0a4415d81370e9a3e5c5a582351c09242e0af8b790f3e1c545b18ed704c2363c78f82b51fee0e8c5dd82c5036614cc19b92a5072a4484810485f971627cc4f781090a6253623e3c0fb2f0d14c60ae81570772405c40381910ba6148499d85cb2dea23b447a85310efa1e2447083a904ca098c05e887910ba217c028817d041a19643e3842d0442362c48554d99716174ca4fc3b9235e0232a4ac0fb2e854eaeae093aaa9271a243a953ab8f9606141f0935d17be4eac0af8b7907220dac16783bb23de563cc4053ab8ba64926c79808c8bc7178c9d54bd5888a53b2002c00517aa587427f851109aa165c847880f165a1f2c0c68ba7176e10a4b5f4bd5afa6174c92481cf031a4d741db85d30a5e2f540b58ebd02be5bdc5bc4bd5831a4d741db880f0f961e7cc6d8391232a1fdcb1d91a52dee27d45dd9093254900160028597211e2cb45e08bd52fc62e1a5eac5d3078e5d3cb7a8bd516e54f562c19323128a497499dc3c107e54afe5c5989316f14adeb909291afc62e2a002c5d3000a49265998583246f48a49914005ab8206342e9852117be27cc4f783bd100e48840ab815d235e524cb8191ef22c223b404880eb11c250ec00283a90d8e219a910c3bd031a067c8d7d1991d21423e285919e97ab1de45ea50118bb65024407879f2c423214418839522692f561c89620897712ec5ea4d15b10261e499844bb89762e6c0b08d1517b22cc41e3818d2dbe2afc0ce81cf2e0a5c045e24d1596620f1cb964c9d8a125e6225dcbd51736058464e83bb09762f4468a894b171260fc9a28bd689770eecb828bc520222f5c9a2931924ea2e2455f8bab06fa039421484db07da23b45dc8911247261ec25d5011ae0a2f141dd874120222e240c283e10fae320c8aa8f4b0b5e17140e4925f038e2afc5d5910f09b6401c301905ea0230eec2ea92910322628c403987711da23bc44bc8e1233246d4a4e933126662084017877f112d3cfe79a82c1073936b62cf8b609a3715942624d15b10e2f42689c3af29e131f638f89ed81ca637a3c2d55317710bf60c683bd2e65056e1e0837d0f7e0b44b47908f05fa0d141d1880b101a05dc0be93d502b6083c13187848e97082495f874a85fb06441e082d1211e491c17e896f068a0e8c0bb817d0b3e202c406863f041e098c0d1803126f1260607b806a8b9706442e547e18d0a139c4c087e082c305845e9487b98fa527a0b0c87b173605845ea837d0f7e0f041f788f1125649145d590ab1771058643d8b9b02c227b45c44d09870657724f6cbd513da2cc49a28c9da4e22f624f6cbd51a120e0c5bb89ed25d62f624f6d8db032227b44f5880f2d525c0c5e28c9d288934261de81910bb648841f8856111da23c4875892b150a49145e289231755327640785db0f5220c43818bb890f72e6c43d8d0917a921ee5c48bd12f6e46ba0b8c779075e60120b0cbd51736) (q (ReplayFast.packedGroup 6 0x1a5c56298c516ce344c5df46978392535c5df4531900e00145c789ff140601f42e991ef293e172c4778bbf0a6202bc8da85d910421b7434b853917951a5e2ec91ef11e625b444488ed12221c7c25c8c7b0a062ec22d2c5d90a7313c49a744b796fa242c5c7447b8fae0f840c288510b8a4fc4af081c680fb0014914807c880f23745be435584ae091409c432f86020dc209cc7d707c257ba04cd3670de6498203ec52f27b2174c9918bdc80bf00ecc2680d2802f1cf4a819748800b001400b8597283e01f4b6683b700be069c97685ab065e101c1aa834d013204e2203d6cd076e0264bd9432f800a005c02f807d2d9a0edca0f962101331de48f68b7280bf507c02f90f31659017e03e832f06e6003ca03872b2d9a14bc0b5941f194a165c3e585f12f6602641cb8779287e101c60d805f0873057c5b9405f9aca3ae40db81b90afe39ac02f84390a1e3b8c08782551b99017e003801100be034c6e6810b1c3d101e2e98ab30a722ad2197c00f280e0c1e2cb875f281504e665280e30b2e1f2c2f88a9b002a4b0a03ed41f060e0e441ca832f0f461e5418c831d0fde278c2cb87cb01323c7465280e3283e01f48ef96ab076e16bc40090cf273e497c09c8b471c2606445338b86865f0c1c1c883950b2e1f2c04c8f1d287e0dcc65280e326964044045832f080e26fc4f389dd139a49fc10480e500de3712203cc85194a038cc4c432f956a2b1c4d48aaf0322201c23d92c2860f3294071941f0b2e278c9944099ae8e4bb200bc0050a5e005c08481d5013205ac00796cd280e0edc3978307034e04142d28373065e217a183c00f280e1cbc297816b021207541839847020a101a183c10914f20c1a203cb25065f057c48f8e68860f003ca03872f0a5e05ac0ea8307122e46543fb86a3065e0b740ca92408133005cb6f8098867f075479a4099802e04240ea8005096e02641b98395067e4d74a04986330fe0edc38a8406867f0e541b9810903aa494c08481d5269652bc19f8b9117be2ecc1dc84e51b9d0cfe958810901162eb45a5806f1ba9026600287cb23a252bc00b810903aa12dc3a0833f0d2e2294a7c87790f461e544e089d101322e441bd8b5093a327341bd89be93830b9c79583b506460c941398ef91d6e0a0414a8f111e661b0ca7b48a593a227044fa83c106f63eca34bc005002e04240ea833f1e860af41da44b78a5e611c34b4017800a14bc00b816b2d9a0edc25b81a7039e22942d28373069a217c0af91ed1d723ad417883b1051a3ac22d2c52f02d65b341db81a7039e003ca03872f0f964744a5785a502be47b475b8eb90ef20e041d993ef262a2d1a2d2cb7916ea2dc407784d70b4922960d381cf0a5e05aca7388a506e65b341db885e914b14bc0b581a7039e003ca03872f0f964744a5788a502be57ac75b97d11c422d02452cb7916da2dd44528b709c431f2c8e894af2d9a0edc0c693ef0ef2263c5bc946716d912de00280172d9a12dc1f08b3313762c940108b391c422cb225bc017000a12dc53cc39706e6003ca03872f01c6174c53c8ebf0ef247844e3853913993afe98a852f02d62dcc0af8ee918370af41d84a79872e0dccb6683b3076e14bc0b5885f02be3ae416081d4896f245c25b49ab949a14e60af8538922f1de43e591d1295e003ca03872f01c65b341db891723c2551c4e34917876626ac526891700420dd45c84917922e2dfa526cb7906ea2e2a4d5c52f02d63b6c0af885fa3ae2de225bc00f149a501a197c72f01c644ec0ef8ebf138d0c1e297816b039e2c9c592815f06ea3ada00bc005060e14bc42f81a7002e0cbc3ca87a30f3e1de43e5839123a252bc0c685d313564cd45048ac717664ca48ef8569280e170492c8bcd01de12dc54249ab834e005c297832f0f3e1de4b6e8bde90bf069c0e7885e91ef53745c54307800a14bc18388f70d2f005c19787790f3e26aa197c391065e1a5a00bc403002d1a5e1c887f70d2e1a8c8d09217278926ae9718b331672245e53c96e891ef0f8c1dd89bb13564b749ab4307800a0c1c3f8c7cb030a0f84bae8c8330661cbc0714307800a0c1c9ae940930c661fc1db8715067e0dcc1ca840791ee2d1c1f688ed118a098415a8209170d0cfe002879f300e038c29787f7065e6262183c407072a0dcc4d589170f461e5418383190fe23c7419f8a0917222d440c891df07760824a038fbd1002299a19fcc1b23ae40247df83b7067e273403e4c1b93e22e2c5a583bb23be064440382091835245e4d587cb2696245c5ef8a09176653341dd87f51b9e15a426b8bcd28b22f0248bd34b295e245c958d2b12dd1245e5c58ac116960f040c8931311da2384c418887857e2d8a23dc2cf11b1101e3e591d1135653e43bc87a30f2a245c2038bdf158e28245c88b511766477c99483bb06f6501c2b48dcf0b82135c92c8bcc880f26aca7c87790f461e5448b852f013259444d481dd857e0ed204cc7cb23a252bc2e9935723be4ca48d083b7280e15a49c888010b82485c32c8673043256f402884d3236e0774a5785d30a422d2c5c58bad13e62f1c443931305ae0b540c885e702ba23b447788e111d61a4c1d4809908f614d42039378922f1f2c8e889ab0d56245c8ef95c105822b1aae0d40710021f2c8e894af0ba65c348dbd1b72dd1245e00a800d122e0b0404254f98f96474429787f727de) (ReplayFast.packedGroup 6 0x2b7c17e49aba10a24e48e68583142a26ac3bc879f0d2a057c9128b6c942b48945c349ab8bc22a749568801102247244e6984b06e663a217ecbbb12160efc4d58b4916f20bf44c7c77902be20240c885d3131e02342aa94af11325f3c8e697c885fb2d245bc815f0ba60bf45a58381257926ae2e98b8b140a1de43cf89ab16f128164fa89f10bc24ab4408984b06e64872485cbc303222f842c186a5077606ba352c7790f3e2d048d341af8dfa178450a8a11255a1704408984b06e6174cb028dcf015e06ba17ec39327dd008606f8005140a242c3a08b7d0d4a344c2c196e900420bf449d4d139b8a2de2485c90b17d9281600280df1a262b7c00280df1a2628145ef82e70e820efc74882fd877e174c8cc9263236a4cc417e91e49a272fb450282e70e82174c5f088070b065ba449c893b11c246648da933123ca20840ab83bb2455281619a8a0516ce0f1419a85d3100646ecb128779238626744d183732332498c8da91ff210a23dc547c32d1a2a07d41da4a058ba64f545f049d1912a129a485cb8100422f82352c6a5140a2742352cbed17c200844e840df8d4a037c4858a8e8d4b1a9406f8a8f0b2e00142e9940d17ce344c77183c91e6628145c687cf030a2024046889923322384477909d07da0b3c1b9836d2f8a1ff2799c6a516f6344e00280df151e1a945f3940d0ba61e7c8a18b8d1a262b0a352c0df151e1a94485d61d1dc246a2352ca8f000a1a94c3885970ba62d044858b8117261f3c1dd808d233223bc1f6837307021fe43fe8b530ef21abcaa385851769242e19a890a9e270e4c3fc46a5951e037c0029871281a1a945644a8f9e2600145478adf17cd3c868f7918f25113c4e5478bda865b064440483bf065a0232547c00530e22a3a788c5e128413b8e0af8b7a8d4b1a94bff870917851a968a18b931036042425e879f0bb6165c2e98a15142206441dc8cc706e60dec3fc87f716a61f343e486a528422f0a466c19110120efc466432d82a60cb2485cb8112162e4a689c5db0212206c68983c5075e0fcc41a88ed100248c275fc71b2fd92a161d795e691a3178490540df81be2f9406f80050ba62f9c1df8a852dea5f941f988ed11de23848cc91b5011a0bf679081572455037e06f800530e22fb206fc9fd05fa001475f88d10596174c1c98191100e4a049248b6b01be2d02468c80717265a3c5c082cb072a2342208c53108213b6e1de8b3a8823129c2548411278d23460c8880707724a041f988d116d53afe17e800515913ae62ec93cc9cd3631425e4e21a55e0ca2709c4f1270537362bf867130d937161e48a849a270f1425e83f3318a23b42d39230994b52dc25e491f82be247a63dd8711aa5306e1dd96f49683057c5c04aafa65e4b8c4ff4989b0d24b922adc37b23850bf617e8aaf0ab62296c388be48ab7165c08485d3077e2a144fe8c1b16822cd4c6089890ab605740ab88a498374cbc59a8b418392489c5de42fd800a2fb40028be7155e00142cb8a13141e2d0417e8b3a9683072484b4aaf955e2d045becadf17bd2d9e5ef9085127247349128b90968327f456f8bda955f0014547c5d317c2160c91b8be0950b174c3c597d928f529e61e489c12eb20fca533c6431c5d28160af8a00940727045c64a0186ea61ca4ffcb3316762ce48f18b2693fb1c744f3c3c913bb200ca3049d197022dfc5bc83c52b25270638e89bf8792518246ac15f11a925be2f08d8b076220d248fc78b270d245e0079154919b64441f948a5900e06342f585d30a42498c8da890f31020ea48f28821012a610c13c98b490bf0ebca79482386f6464a34bd19924c625ba298c7072b2d101e3d4870325490f0ebb68f1281bf07d4298407d854638ea002c00501be2df40af800f03220f0c03e84071146265c34b8b372e9e27f45f48779300a0ec46c58bbe8d2f4d145478be881bf00145008a0507861f5c03e80df166e1a5c5f4880f0bb6636c43d8bb110462f8c97896aa90474d9c2ed880f0322280450286c51796511439987a91062424c5df46c581de10a426c94388d2f001406f8b370bd6174c03e83bb032227fc5018521100e0bf45f1970517962a144538bbf2332498c48785d90342620c23c80af193a2d9a17ec3bb0ba6405cc1a82fd22c2591436240df800a0f0c03e818507c20eec5008a0501be2f8cb8292b510be45545e586150c322b142d785c10b8a497c0e38bbf1762071437c84db095240ac149928a81bf00141e1807d268a2fa4403818507c2174c1dd82e7032227fc50187d7066a405c8f797332dea23b447780af0efa2efc46288e1233246d40e285d93102023441082cf02ae057436e837105b24d3c10388cd1796037cb5c453187763e82182c18507c21f5c09c830506e112de0e498468787001425b807d000a2e3c29888a50786166c5f443c3800a2e3c29888a5166e4224453926323320f0c0c6807d2e0a2f2c2f385d30a5e148440d91890342054c05786970a2a201cc40890f059e2efc23c82bf0bb24efc2528b67076a2254b2088228d2f072c34b48a5800a28044528be90db62efa452c00500fa217c5628bbf2e0a2f2c072881b0bb214249df94a124722ec42b584db18f61c5442788550b8206e474a83b50526327242fc1c90d2f52845df4531800a2e3c29897e3166d14c60028b8f17c601f42e9853117d2176c40783b90322)))) (q (q (ReplayFast.packedGroup 6 0x5a3cbac97d4935729642e786d30a96054c0468bc323325f1c4d54a598da62f8247bcb6712dd06be010891f035e23dc0ea8b93140a5b6a47bc91f035e23dc19a85cf155e1e945e198d1241a054c660841291ef247c5f081af804223dc0d74a4dadea1de43fa4a3b8ec2410a47bc1d530fa23dc4d28ab50f96164cb6d87a526961fd43af87690eca5e7c7ac98b109ca29724d2c5cf171a642c55a48f7b0fa075439a96db0f961e948c0852526960dcc1dc85cf1f661624c278b448e6b173c39a83b914b2331c39a85cf077229645808bbc8e6b164cc1887350f4a2aca39acadf157506be01081af30fa2e2a1bdc72f280d06be5ef85930baa0ee4b7a83f30ef223bc8cc808d02a648445dd4021800a008439a81c922c62ee2010c021000a057c0d7854b02a61d8c1bd88f70a9655cc02583ff0f3a177c2c985270be6545cbb997f91716004c0a387cf30e22f6c9a68a9b27a66364280978286f7152c0a983c506f623dc9818b7891ef152c0a98d4713622e2c3b1c3bf06f7173c40498c301190cb647689a511dd06be0d787630b9e0cb45bf819110120efc63b432d835e1d8c196837a910f0f248de476397be06441df98713146221c5ed432d866a2934bf2983116fd06be0af832d035e0dec5028b90835f1e942c985270be62e2c3e7818507222df46e681af06d90dee40185cf077e60fcc618a3b19ee2672196c7630b9e0cb4bf28b5106f6543a196c7630b9e0f143d283950322202491298c3133a02349318153065a0e9cc6983b48ec70f1419a8bdf243e1d8c47b4a4d97be293490f8b8a994b1f3c2c98527194a0daa0c5c5b1031649e26a3c593260d2df63e7839322f91d8e2ea87a5072a14943dd9389133a46643b140218042344c5be4d158f9e0e443fd4d138392458a652c371072643024d5c93b082500860108bc3004200144d58bb90da7203c2c985df0f3a152cab992df106a0ffc18b86d296cb0a947f24a4f854a3efa4d5c02116ca32945b98bc113560eec8fa96f505e6293a663cb7b30622e32652cb65000a0b9c0848bc107760644c519124993b13340714b7d804200145dc40218e6a00825b3c8130a961e742c985272a2e5dcc0a38a4b244652c43fa4b418e125ffa369d773001e45543e591fb109e164c29385f322fa1fd4a8b9215072e06543694199a2f606649064aaf955e2e4cc188b80955f354c677982119c50086002802102be152c50a8153155e2f8250ac5930a961e742f0880f25be362c84088348827173c991858917690086002841300422f845f685cf13560eec50a4a058f9e0e448bf44138be6247c5478b01001e4554209462d8bba4834a8b910f2131104e2c98adf0ef21e4c209862d17223c9c5c2462d8b9e0ee4c1896f516fd104e2ee8aa50c5a164c293917b081e2814bb9862f08264e8256fc5dd15be483a580d8d115bf054c557c5cf24912a3e5ef83bb0baa26ac50ad6f502a61de4bd64a058a0e5f0a4d5c5d52491247e002815f8f322f42010c7991a8d0016002815f0041055e2ec8c9c80430084002891f02ad263e08491af1949247e4d880048a2f072c7a14021800a638c00285170042247c59b8ac5079258a498c8bcb17d21c8c4ee491f800a0084c388be2919b29e45c648678e1214e20afc809077e057c2e9808d1132238484e919911de473442083f10aaa0bb4aa346a59c420caa0abc3bf02ad145e28b8adf0009145e0108bdc800b00140108bea85fb5b7c58041af859e233206fd2232b29008617e80df000a00841b981af0a2e51a435283cb10ce0e448eb94690ba62de40af92bc90cf26ac5c588670f3e28145dd451786e6174c28b98a928ae2f7c450d41f178106be59d8191077a2284a348be10b0606ba450cb3b17da5d3c5c08391072a1ebe5c9882316a51a96a3481cf06e614bc3528b27072205aca738b248d4b51a4599855b878a475a28bc3731672487c59383910a2e2c92010c0df05fa00142e9802128d2073c2ad86a507961ebca2b852f11422d2c48f816b16f2057c1c08eb6923f2d245dd490ba28e0092450d5c527de2eec4c78b788f5f156c35283cb28d2073c1f389ab1e5a219cae288f68d4b156c0c6946917c2160c1de81af8d4a06bc5e1455ba8d2073c59d83bf2e4d008606f890b0ab600842cb941f1f861eba2adc0df05fa228448580050ab62d9c8ed8aaf1715242e45080df000a2d04467d72117c1228606f82fd000a2cec45083bf167258e459948a1a83e2cb2433cb792bd62e2a2f4c37b16410b668ed8b9082af20240c885e90ba6148479091ef119a5fb4b9987c111da23bc3908723016223ac8cc8867011a233c0ab82d88ec7498c8da8a8e8a2f247cbb044bd87920fca21cd26f0a2d0bf62f980df000a0bf42cb941f287e10e493a961d0bb613f425e87cf228606143b18779174e644c5b944bdac3a13f407185970bb6206ca0f85d317862e1c4f18abb03220efc4508b730f3e61fc9ac84bd06e6331a3b1c0e325521fd43518763106216f45258015153510e606f82fd283e00145a0855b12163f0c1c883b30a5e05ac21c8ee89217156ca0f85970f5f1f3c50a83910ff21de45e085d3077e5bd22add41f0ab6242c3d74b41a83e2f0a50acbc116e62e9c40197da8f5f507c5e08b730f5e2e1a2adcbc1170e2d1c401855a9217507c2e993e90ef22f048dd8b8685fb037c00280211216) (q (ReplayFast.packedGroup 6 0xffc02582130f9e4c1c1a2934d28565dd2109c1cf2fa61c620d7c189004200140d7832d02be0b641094413a192401216cc41305b2152a209c54b0bd2130a109c1af02be152cbb9957307fe012c99290bd0f3a177c2c9951b082617a40a987cf04262f843b183732b5517a62a597730bd1104e2a58153193e291420985e98a9655cc02583ff0f3a177c2c985270be2502440797fd142a22a49fb86f328864574b5694d0865b00840c48005035e0cb42f4854b02a61f0439087988987054c26145e98e42152c0a987350bd242844664763831a629c4e547359916321c5008ca08e4355cc1ff854b0f3a177c2c987cb2812203cbfe93d30fea1b248d291fb2af25dcc317432d835e0cb2261c763167506be0d784c3035e1cd439087990a96054c98085cf23122e4a3ccca5d16751cd63e5880f0e42152c8bf831724a91c863cc81ae8d470ebc5428f2503ca292a209ca79194106be0d78b3317c24bac5ed41af901e2f442a59255062e46020c4c021000a06bc0c4841303a25b6a209c413098728143cc441396662814b8542d982a61f020c4c005004206bc0c4841302be1a8c39085cf031a0b64b6684c3076e25fc4e697d5138d1c86b6f8ac08987164c2f887cb30a65ecc89e84c28d47057c20981d1164e2ab43518b3b164a5f0459c46a38b2617c43e598532f6644f41a2872f0f2604148ef8e7301ca2902289c7cb30a65ecc261c345194d104e209818d2ec64a44209cb33155a2c9c2e78b352fba2c920c4c021035e00142618189107a104c0af87a50a26476c455920d1781144e41e88a08827062459887a5166220f459988f7241a2cb20c4c51302be1a8c2e78189082633c48c4815331a234fa209c7a5082648345e141898f4a164c2938db10f9644f41a292a910c2005400f818915361cbca0385af241e054c8c489cc8d472f843d285931b621f2c89e8345255227c4430451383a22cc459d87a50b26149c6d887cb269644f41a285252552022c899889b10c1130e95b81af000a057c2618735134906be010891f0e42144c0d745e999de624c67143458b261e8435187f4835f06bc2f482c10f5e173c1a291db0796261c5a895fd16fd0d163d785cf031a2e041a28b528f5f2f845bc8b4b17be0e04c5445e9835e17a45998b3b1672173c4018b212c86218a2f4c1af0bd22df43bc8b331676221c59c45e98bd20b6695f87af23b60b64c498b7e8f5f2e04c498b928bd32cec59c8b252f822c9a289c91f140a247c0108721035e22942f488ab0a261ebc5c8882316a11ebe8ed87ae8a27144c29248ab88262fb45c891c71765104e8ed8413127243ac8448b928bd32ce44b981af115617a45934973835e149428988f7965616244ff48ab964e487c59d48a58042247c39081af166622865ef818d1716427c5f041af835e2a7c3e585f10b26149c3d28a050fea4aa43518861002a007c0c48a9b0e5e0f8cc2d489b83be5d7c51c4861a42e3e6a3e0d41d233224ecbeb83c70aae06aa3a7c71f2df51c8601081af123e0084390972116721e9459a8b2d241a6344595815311362a22390c91f151e2eea261c02116650d161e3897f2bf90cb65988b8931262dda0d7c1cf2db5008600281af00420d1419683c5aae61e748d885db2c3a17cc3e79143030a43449e98721089e48ca196c54b2ae6012c0a984c30f3a46c4b0e85db0b2e17cc19688cb0e420dcc9b987f50f761d3c3e0432d8a96054c1e2832d14220f123e0cb9314b22e023a7c3bf13951c863ce8aa511ed0f162a5957300961e748d885db2c3a165c1e293730fea1fdc3e68861072a4be4455432d865a27321e2d5730a961e745528b41092a20cc41890811026488c8bf4345868a4d141e289c8868b0f14b0e84d52352165c39087cb239e4d74a04880f24420edc0dc871512e62ddc4f58b8917a60b441ba97d50e9e23b43c888d711c224447c28345248e0e8c5e282a531d91c865ec961d13622e341df97ed0e3633b42788bb8804306bc0108721114222942618bec8f0b149c8784721835e426c01044c3a5f6130c2eb925f283e4bec2cb87cb21e61c849e9800f2f664b3c3c996aa8987175c29385f30f96433c390800f2d9a213c0d981b7217e130c2e347218bae1f2c9e990cf0a4e165c2f987a50a4a32148c28625296206dc7f64021800a2f5c00281af00420f16a0f8bb8804300140108abf035e1c8487983c48e43001401081af0b2e2ee43c295530e411e1655f97e50f811c860d780050e420ecc5dc85d90b2e17cc5ec8da72db61f2c00796cd109e06dc0d997948e43001401081af0e4243cc55f83c597b2200c4e08a9315220f12390c005035e165c3c287208f83298453183c48e430014390883d10060f246a094608e4300140108abf035e2f645e98b89178a53c499d84e10e3e517a2aad829213106be0108005035e155439087c114bb152c0a987628f831e64390c72110362a8c41e85f303aa2f4429385930bbe1e742a59517264a5dcc0098195028e53ec0df83e502061f3c2bf8435014e4f4c525472193621c846a38b8a8e430efc404819123de27044768d4511c261fc6644555835e1c842e783c91e4215546054721804206bc5608bdf13e627bc1e2c3bf0baa0644c6288091e4247bc4e096f52fda1f0c3e088ef0e424444c2f432d878a0cb41f949ab879258e20d7c005035e26ac0af4a598772) (ReplayFast.packedGroup 6 0x112c00295dd000a163c053886108961a142c68b3b031a3b6c95c444b822a2cd42258be6913f2ab42258ac882330464002948b113e0e0c559490d8d0a409244fc021000a175c05381150232522c5618ab90d0a227c564888f268a0e6c812489f8f7a243208cd0ab0b1e042408c81cb197a029a2d1c10903961c4c26a81150b46112c5da86d9864e2f9a1b1c47f09864f5a08cc363014e4d1408a800502320e0cbd29647321a2dea08cc363014e4d1408a800502321b64193c4e7064d1b664cc8bb486c7045400296d500420e6c2c785d70c0a135408480a706c6203c4b79819113e406c36c83b0913f04545bd832716e11b66297827305960a341118ec91f0e511c1d2902086c70014b6a94a702320fdc47688f1239a24ac9228b85244a2ed208ccb7b26de2f9a08ac0a71036163c2eb925f2472389ca3e96c30c0a135436c8a1106e628543d5975724024944afc8647115222bc2e2990105862aec0a9819b113e22240c2858f0a4e17b408c811500da03749538363038d28560028a110b1e48e4bd34a118b1e029c91c8e270db24d1450046d98b1e48e400286d906fa2e1a36cc58f0bae029cb618cbd1c4e51f491c925f2362149c2f680211422203c37b92330f2e1eacc0c92cf073647a4b9196ab036606e493085c70db2285455a8ab305a23a147fe82ad1fa12856010839b170e2dcc5db82d101ca3a12508c58f247228064cc8bc28943089c25049ffaf3e54424f5d095000917a606285e8939f1854bc949cd8c6256ea4e5c5e12bfd13b601684ec881718cc20549c9812228da3d7c27b0f5d271e0958f66934f15cc7a349a5845e60524cccccb0009261e925800492ff00acad749738236294a48fc291320523de0168dc291d35b5c00248cd92960012010c7db004122ae397972b2cc12296a0487270e56601c071919a914304ac939442b87fa10aa44dc6153141221e3ce932c9047142c4d347e1af3e62c23d7c09114651d8ec3b800483cf01b40f3462d939e00121a4c3b90691029e05391628b4f0e0c59245a3966a0c9c59540a181425c1a2aed27100090c968bd832524190f2e1e580050f7a51fc4e583f102a623c4b8c9158814f426c053858f24722f02225c3cb000a0e0cc8a90952922054c478855722b224aca294327800a175c2c796b2835f1a142c6844a814f0014053909b24e22fb2053c0a721362f92053d09b178206bc08481cb21361574002852f014e2e443df837d30ee23bc4789199125649145d9917b081e48340a98327063e1de4192819b1efe5e5c80980b5288d029e2c781650f5a283450485d70bda1f5c1f0818521a2029c165455d800a1f6c1d98b7f07062f042ae839b2a3a53bc7fc455d96fe0e0c007858f0a4e1f6c3eb83e1030a4f7c86887150c5a19ac3bc96710fc22ecc9a18738814f06143eb838f0272442c10a897d242e556405341af835e426c5e041af835e072484d8ac6835f163c4114005800a00840d784ba85fb1eac8b185d70b1e149c2f6880f22d6601445483af0e1e4fdc88681b310a506be3b185a70042168c08481af0aba0bf41dd800510ce163c8cb880f24721ebc4304867a6da1eac8b584952c1d1ebe9b685d70a4e17b4841839b2036407c1d882cb051a06cc13982231f0e171ca23848b2041169e2d18109035e15742c785a70f5d0c2e185830d22b11576010855c8f5b1eb4b75443981ca10e22d1c5a300422b1468981ae8b47168c0108867296a5f82433c2fd00422e3a2d1c021166d0c5e18b85a282cb059451247af80422faa2d1c31922b10bf601080050976008417e855d8f5e2fa221cc723079212f421c946111da15742d1969c90c7163c84747afa05e5d440d7471983221c623ccd75113390bf60108005097606bc2c787990f5e0bf43b14861a32e208e84781ca85fb06bc84782fc8f831eacb07975702ca176c8b5887b28850bf60d780210396465c17e47af8f3200849a28bea8f331d8c3e081af0b1e48e401087af0f311f060d7858f0ec6522c2d3c3c9035e48e42ed881b00422f8c56284bd138223b42d3859f29d65ccc7348bcb015e219a3d7d2eb166d1e660108be28ec700845df47359d8e23b238cc3bb2e651bb639189ec8bd3143487f44c38bde1f64b6442fd85fa328a1ffc1912c9e0fd21a2d1ef2b1e6212196c7d726ce1cac393880f0dee36f49a391df250a4f14bad43078dda1d9c55041af877606bc2e78005004212ec8f78c0b11de16248cc8bb1011a054c8bd8bbe835f00845ee41898f960d143d2879306590086002802103120c1c0d7432d8f96003cb5543078b2e389ca348307065a1f3c1ff87f90ef2130c59843ff87fe2cc2196c3071c4e51a4598883d06590c1e7138bd90b2e389c97685af0e321f3c2f49705280e214418383b7031a0dcc9038bc48e33389c5ec859721864bb22f4ce271661130e8d68bd687ff0dccc548bd6865b0ffc5c442d98baa23a20d7c1af031200848b18ee126d906be0c48021000a06bc2cb91a90396423c5dc41af800a00840c481af1662063416c832d1a9e3522196c99917b10b66598859705b20cb4b6e8bd6865b1de4b10839102d65b341d9834d1dd22ddc1799008835f001419681ae87ff58545eb432dafc62e2216cc5c90c1218149868bb884271f2c2cb956f21ad06be0108005166106260108189035e247c2c985df0f3a152cab992352552))) (q (ReplayFast.packedGroup 6 0x4bb42b5856d0a2e636c2cd8bc30bb6203c54f93670e561c9c4f184b68b371bf42f497691db60fa47f445178b362e4a1e3c2fd0232041c15f8be7101e217c5de42fd802e046408381150bb6069c5c08b7b0b364bb42b6976916e5041e08398e3002d041e00b81a702320bf44c683c7101e063408a81070c222b8c1d785168c2313c442f8ae4820f041c3a082c88c0749b475c410782320f1c17e880f020e5aa45618017034e04643b0898c820f005c002810724122e32083c017034e04644c680a7157e49d4b82850920161eec57d80050b0e14842f58ae715f242240bd8106878f5b7c00b4171870e4b1200bc55d002d045e26c8992802f180c1e381190bb6045cc1d802102e2223c00b836b1656434c093813d279641b42b484d9165a4334597460382e2005c59a43c79676005e00281710232176c08b98252c520f1c40791550392535c3f18bbd2eaa465c2b691d909124b9c0dd8017076e008444780a702c2161c78f8f5f1ce61a141528f0d0cda1ce436488310ef2168c5c243c797860724b1481190bb66094285873b17ce2ed45e784d90e3e3d520b8c1170232176c28a9319279615ac0b8880f153e4d9c805872b0e4e0f1cc6d89bb096f5b2c65f8830878f04545924171822e046498c8b3a822f0bf408b817102324d145564171822e00140538021097604640b88587101e176c55a83bb0b461de4c029067106105c608b8119022a26a455986db1575045e08b80210232176c0b89345039621ec447836ba1a63d7a0b8c191014e008425d85d3000a161c08c880f0bb6206c08a836b02e20eec734885f170d05c60c885d3000a161c08c881b0772188c0b88e6886d70e6cb6a8b6d2036188c8339918822f046408a81172e0a038c40785db268a5aa44c6872b0e4e1d644188b2513765b2a08bc1910232029c01084bb0ba6176c40d81172d320daa08bc1191036029c002802107365b5408b88af076202d49bf8e42822f5c1408c9275022a00145b88b7501ca045c15e8b3e86d70eec73442fd83362b2408c881b115e029c01084bb016a0bf20cdc1151702066c5e18119075e029c38490ab10661ea475c873b20a25ed45f342fd8ba61c620cdc119075e029c9bf8bc282330014938811906d6066c17e818d0ba600141e38a0b140e12dc5f291ef2da25c0c8fb961911de23c45e6855f0ac205d40bc80dd01ce46644958907011a057442c886d00e206bc8598bb2835f161c34293b5035d12de17e819b031a2fb4b82970317990bf617e86110c06066c25b8b388c23180c0cd8b39033618445c8819b17ca00143df81c9033604642c396030d0a2ecc99c8bc08c2307240cd8b91000a00841be8f3e8c07066c1b58ac68b9724ac5ad45a790d65aea2d1c37d21b65a921b5d6df06d50fde241941086d7046417e819b1672168c1fb85d307c206143eb975d0e82042408a8a0d16fe47bc1dd819111da23ccb998e69122222244b680af178217640e284b9179a4d3c165838f02720dac10a82db0a610cbe19781388b470fdc00285870bda2e443df933b2c06282450688ed11e61a143438911111225b45d98b510b2a2f042ec93390a0612e45e686a7216210bc29587d1036a15fa1fbc3f717ca0f843eb81852e0a611cb3591550b5e171492f81c7221e401c3018bcd17660eec26d905e87ef04242e9800517220df41fb8be511da0eecb8281910b9624445e68e69015e03945e093bf02ae2ecc23c93a488971384c8d419b833604621e5c387130a5e5a193c6f909450bf608c8bed0337174c00287811835046605380210975045600280a7004242d425d40a78aba029c08c811508962f0c0538119022a112c59d818d141e284c00283cb2eae054c3d5881b241a2ed42c686850c5a0bf476d96d116a60aec45783f319ba4ae48fb88ed11de23c42b0817502f223848cc892b03364b043ef8091016e0e9c96c861085fb029c08c811508962cec0c6858f03962b24b778bcf1db65bca08ac0a7022a046417e8bc3014e045408c82fd000a0f2cbab81530f5646c440d858f0a4e1eb4906948b176a2b24342832706e60e1c1be8b53172606142d183bb131d168e2f683af0d4652c482543cb814e046408a83cb166a112cc718be68897219c3e043cb822a029c08c82fd0aba2f9a17ec86705f904661e5811916e50f2e1e585d710f60464225800507062802225c5d70232029c2c7934500420e6c0028383170e29641688153303640021e5c11916e60f2c2d1883d0896342400245a38796001408c8115014e163c2eb80210b46169c407888f115248cc3bc86d92d8e2caa36cc58f0bae029c30284d5000a0e0c01086850fce4094478839b27ce27aa2d3c1191785168e1e585a3000a0454053858f0bae2cd45f38baf031a203c30284d509fe2f2421488db30ca2e322d1c0050706029c2c781cb232e168c44f43cb82322dcc08c8115000a0f2c2d38bbd174e072438984d52f51169e053858f0392465c5e143cb82324b3c08a80a72362163c2eb85270796203c8cb8605115214649198797288a213c429857924c206cc0dc89768797169c0028d090795169e08c811517790f2e0028383022a2ed436c8ac8823342ac08a80a70b1e001408c886107960e0c2d397a525d62dea1e5c58f014e04644308115000a0f2c5bd95dd17010f2e2c780a710c225bc5da83cb165525be2c780a710c2) (q (ReplayFast.packedGroup 6 0x168e637871f18b5166e13a8e588abf56947df455da2ea171a28bc3d5187513ae61b8781186112de3c0964c883309147df43ff8e3a2b4a1fbc71d163d0f1e055912a878b406c7cb989b0462569470243c197361e045d043a3a44a0f446a5436b8852200caf1434584e60b22197d36d027a458a196c9110dd90bf60a5954285db34143718d06856f001405a8aea83175cdc5d04117972a045c5cc411982e2046415b818b235258740d380051f71028629380a083170ad40c681a7000a2dbc5d087bd25062e6c7138b9f07ae4fe4b8e8979031650d215bc119000a2dbc15a81a7000a2e8c15b8b9b28f61614a1a42b7800a458c7dc936c856b00145d2419b8336344213ec5d9052a0a4c29c4265836242b2106c71d0e4634320f8c79d02d506be0a3951683474c24c054179b032546a0add78d19a5046608c817102f200145b78ba5165204541e281911736237444c91cd000a056c9828b9e8337112c67f4179800a2ca40028ba116de2e943de83d52512267434992bb1736163c0bc8cbc83171634922868505da1f7a0bcc58f000a072455b8b97247242ac5cf94bd172905d60028b58823304640b8c005173904660028b6f000a2e8c5d281910baa0f5408c8ba102b62e7c982899d2332498c8da988125b6462a0adc005283e2e5a08cc783020d04560028b6f17064c0c5d241078baa4992075d0bd2cb503a60c283e10fae0cba073d4e1031502de1ce901a81671efc1be87e4814f1584a20408d8776628a03ac00907ed01c627387e68043203413283a8802f4844881400581ce005c0028021039e01d40ce8b328043001403887bd317e008400b800526222d8a038c071002e039c0464071816603ac0028075002e039c4f989ef2eca2e2c3df83b90322098480b83ef17be23b447788f1118a235c47091991186234c495874b30ae0e8c03892450b3e203440582d516f22eb405380b7178e03ecb7240b7802e00143df9245175a27bc4f9871f056a0adc10780e9016e52cc3d5920d177502de00287bf0b461f9433f9379129a02dc45d81a303e209f2053c20d014d03ae07380b3002e2f845ed801703222e2c1dc80052eca27bc4f989f107de23b447788f111ae23848cc88d31256620c0388bdf16f21b6c5dd40b380422dac0599345066a008400b8b63119a24ec8da91991272238400280eb16d102ce010801716c6261c5ab40758aba01d40598115119a251492e810707e62d741de8aac820f0454466893921d602cc010810715610456059801729b101d62ae80e700e9041e01098f1164501d60598075002e00845f08bdb16c62ccc3eb818d020e4da45e3936701de0ef438a88c6816701d400b81d5011a173c466893b233202ccc238ac88167005c0ea8021308e2d845b5408d88f62f8203ac0051462005c010800516c62b04bb28b8b07820fd447791991b5a0ffa010c55d004101c60ad80048043039c0028017032200840e78b33033a4a4c5604021804204549a280e70042001403880172eca2e2c00b80050f7e1d8c478892b248a23bc469919911da238446b83b913de27cc139815b0e962de45a583af03ea01d415d81d480eb3cac77d825504823744783805500e9008608a800500e21d0400b8021020e02340e78b331672233498e931f130e24ec596877902c260fc59391990bba06641db87d726620dacb35885102a6198420c854e811b005c08a847b00e202cc0028741002e00845ef976517161754c3b87bf11de23c44bd919912560584046924502a62eec8bd8bac822b005c0738be080e301c408381152e42203c00b802113e227d45ed8119065a5aa425d872b0e4e23a45bc96cb2bf1046600b9290822b005c4674107800a005c0d381cf16be06345ef88cd127206748759437158d01c60738071002e2f845ed8b33002e4d145c5880f13de27cc00280210ec623b447788f111ae23848cc88d31256056c5bc83af2bf249543bc93d92d4901c60028071066a041c08a894b127224ec4709199236a04640758b388233005c23d4115802e11ec599410780e20cd400b800517da2f8498f98b881d74c7cc1e40b3877602ca053c17d069501c603882e704e6029c073ca31000902ce002894b128a497449d91b5233224e447083f106fa2e4498f8864814f005c0028bdf2eca2e2c2ea8191100e61dc3df83b911da23bc4bd889680e3005c00296d525662f7c5c5834916f1005e00b807125d6039a038c00501ce1d040538021002e04642ed81070976174c084818d103617d407588af2fc660ec038880f111e045493d96a9076e3b7438a83f323ee5ccc479817502f202dc059896d02e21a144ef89db10b25c0c5d38261123613ac2858fee82e33fc413c874c822b069c5c283bd0d0a0f8c83140718232176c083983b01ce206c07588af000a029c01080170976174c2c38109031a069c76d8a0f14262ed41f9817123ee5ccc47788f10abe15840ba8179016e02cc8cc892b120e216c046886f00e206ba075c11901d60ebc0cd880f300a217c3bc800501ce041c1e582bb168d03ae00280e7002e041c08a96d105762cfa073c55d05fa029c0108005002e04642ed81070976174c0c6881b078e22bcbf184b717ce27ec4fb8b8d077a60ec76e8baf111e09841a2961923ee5ccc7f8880d101603ac0738175016e19ec3419378896f005cbf18119103622bc2ed8107034e) (ReplayFast.packedGroup 6 0x410c81c80391331106682881732096196c7cb863502b2219c58884191fca09d472c8499093e410c81c8747007210fc204890312aa0ab43478e9f14125fd220cc94710cd10368258b111c0a5fd408589f5088a60ac24a904282e7219c0b998af10ce05cc7df905121be27da0b9d05122be3a7c4a386a282b33e5c4338b1102b2412c31a81731fca10347df82290832396428dca0b2992560220cc499093e27ec821440d90ce075c70290511402090c59e823320360ab474f82ab0a3656f20ebcb1112fe22e443e890314163b4c20641739f2e0564500886720a2437c74f81d702e5103681c849f1cb1075e7cb904b0c6a09bc8828e590022002400c808f0062030443c88b51bba5c44111823305ce086480d834f02ce60b20acc1591fca62bc311905082b3219c82890df1d3e10649478172828323fc45a81d707f61904206885d03e614bc0a0815905ce3c5c774441990ce3e5c50090df1d3e41447028419044e251c7df4419967a0ac420c4a0190ce41445888273052e0a143808e591fca282c43c88b5055a62bc74f915f209618d44bf95811c0a088c454c1230595219e828904f10ce28044548fe504f239649a498ae915309cc45496092202185c7df915313ed2616116901b148e0c0c4c28ee89153413c7cb827b11523962500c86704e6414482786bd1c0a28045038fe503b609e472c8045154e412c318865b141e40e4c1589ef005a51341118237282607f480d905306061dbc8044a0fa1ea08e4c564a07a202281a506c9ef13ee011c7154a01a09e219c7cb82771fca09ec13992ca93df38144f7903890cf41448278867209627344ae88ff140228347028a0f1f7e62bc1258c7904fe194c32a8b3d20a640e411691292036291c7744a0f807e092c8808fe5055a623474f4a0d940241444e6895f10fa257447f8ed3207228347df82b1315e3a7c13f9622941b08e488090f51fca0a3c72c8093004e0302500d051162227344af887d12ba22d47cb897f1c0a28047f282ad1d3e282c72c8a093159282e018913e9413090c02c955527fe58ca500c9cd12ba22d47cb897f1c0a257c43e87430d7a28047df822931160ac472c8e9f050625ca500cf9712fe381412191732b6e24dc72c80312b0a5c4406082330122406c74f834f311e60b2433d04f20a2219c324824d1402381463c8fe52b6a62b2500d0511412093432486bd220209fc7df820123562cf487a81d90cbe012411590391dd2406c1fd8639063a0c0c8298985a01244a43b7947890cf41445048b1120a2413c4338e05251e3efc4fb825902460164af893ff011522a6097803b2195219e7cb90511402396443388a91f7d219e15882af1d3e219c81848a99f2e00ac31d8da71b56457c12286671d3e0874aea80b90122042c034806710f234ac4c288b52086622c3b4823122ca406c32288a8940341445008a099fca62bc311d15f0c4528061418a01140f3efc15889f094030a0c8af82451d3e2cf4aea823120360d4c159c2b3206127ee83a903893ef0ac474f475d92e63a7a234c4690eb927d60138091302e4fd405d49f3a1621ce24f8d6231d3d27bec158ed32a760c824f5d40124aa4dc23a2c81b049a54acc4a86b3040243d421d82e70fb61e7c024903920a61d1477449e3805656c44bf49a7826a0a5c06b498f824e3d0a4c3c6bd2b091d763ae898e8eb317d4c67451f8eb24fda28dc35320610d661ac857e88bf1d24821435f9f2e38146d38dab04465fd411382310ed23efc80d851b0a3e199c23289a7085e0d7c2bf43218e86566a184cf971c0a369c6d584d513c640e4023830904465fd411382310642117c2288fbf203658dc33389a722720d7e1ac96788613011c26a863b1c0a00ac4f088b9117621cc434892f06be261c30a86470ca2412c82984450e92269418480731f7e406c02887a90439261e0238e0527da447c21d859100e6014402980551d3e3efc8af91b92aa90d7e08484e906be261c37349e39f2e18ec702802b1b4e36ac22088f713ca240c11197f5044e08c44af88b91f7e406cc2481f30cce41444d3875f2baa08741a78069198652b24efc0930d863ba4373802f21f5276e32782912c1125e60488978937709fc9db4979821a25e24d4c11121ed266621f8408931f1984129932a930f1b0c7f24979887e25e24c2c0c321f261224bcc63321ed25de3188d3490db024c048886d1fc925be4749042929b19349f6491b826e3d0a474c13d1e85236e14897f491a705acc1648cf9c0a3e5cbfa82270c8638bc7df48cd8452412a3e0c7c120a2315c3918c6e918f3f94125824305423efca9888c3854a3a7a05cc091021602e219dc33b26c922a61a794ac913f0e543fe4897849609343f2487b99ca0824657486da1be3a7a435c4c1218d219e9018f4290c3098458340d584e6035242fd62d18760f4460e485b9f7e203615890509017039462447e787760f3460e45178776145a3f2d82b20951f7e2ed965c8fa30a1435144f78b2a13da3e0c73b20a2168e38e85a28daf1b5cc0847a98446095c12a82490482412c7028f971f7e18d4ac49507285d1d8e39190508e97067458d4719956e2e5437cc06f16851b6636c80e101de2bb236ccad501ca3242353d0511d3e1a8e1568fe48d0703840778ace8cff5cd458d467b82d64eec774462da4063a7a311c2ad1d3d1846635871b18b1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37e0ef922301be47ac181877690cf0044004808890bb440ca9788948fd71e4c8be475d89d630e23a2c6210cc219a444f973c8d6709cc13546a396aa1ff2348c64922311a3e3e7839123a1157e2f998e4895b4e340e344979dba12b2235c6610c921ada234ce751d0e0bbc735440da17a0db2061ce130ad2554a05fc045009a12aa001c0bf0006030a204c7f50f9e0e5a0fec5710b7a213a0f7d3510105075e0138072837b15a43fa41598372074a0a0cda31b3614cc6b240398c8200e4204953b285d040631d958313c102ee21d8420812f0424080408f8c8a5e3a00ec159011e1d6c364801d13b60a443278e050e1a05048258097044608bc1008fbf000e568a04bc159011e1d6c00e82910c9e1b2438681412096276c7028b11012e39644368027037a3efc02a81d7092a410c088844501764fd403941d796220564047801d0522276c3ad864f0d921c340a0904b012e39644369039305618cc87b8109059105063308744812f276c702849f154e0a7481c904b0472225c0168ed31c4a3efa00ec159011e1d6c5888da71b563e5c00e8223078a02e470295a51f7e08a482586431f8a44d48b8843b08d6118c3f590390afe025c01c864108123f94482887f0282396413a8a0a828300ec0978f0a81733e5c364875b00da089cbfa88cf1f7e19848af89f2803b3e5c0478159003a381404b8fe5017239640188275141621e445a8ddd03de18d481c904b04b2118c89a40b9ab4a3efc461829712e5025eb0f808e803b01b404b8fbf003a3f9415284651d3d007604781591622369c6d581e3050a437c137910521de3a7c72c801d01521034321866127ae1a4204bcf97005601b40ac808f162219b49cc847f012e561c10e82450482412c80d89471fca075c13a8e590d46240c45c984119760bd417490531dd2456c8044097811e056433693990eb62c4424c921909de396474f8a670819023e0ac8b11209e05048258631000239640478097044607f470295a51f7e08b480d80b92086129c3a4865521ea31e4b43827313be3f9205cc15903fa3814ad28fbf011e025c11180b888b72d9474f41fd812e088c04781590282412c11782371f7e406c4b0910129d23a7c7f281db855240c204bc08f1622056482781412096000431880971c0a5694125803f1f7e19740ed9043094e1d2432a90f518f209cc7f286c3054a1b9c74f895d024601644a9808708761a3a0edd5a51f7e092c05cc13b0ec202e474f8b6504fe0b1a05cc13b09825b9a04bcb1102b2413c0a0904b000239643188027012e3efc05c90430e9204445ea40b9812e3efc0ac808f01723a7c1528fe504fe3b5a05cc1590ec22c4482781412096000472c8027011e369c6d588a1316626ec7f2886710f223fc76982a3207240c424584930376212c2e340979622056482781412096000472c8027011e18c411c81bd12c256fc88082731d3e3f9404b810b01721b0c4bb89f510fe40e421d844510d2444c44a90430dce281434288e915b9023e0a0904b02b23e5c04797f50452157a047cb1102b2413c0a0904b00023964018827b311622e443e8a0b01823f94047873c800318c420c8fe503b61b0c0008f97008a0a3c22d8223282607f487a905320720fec2348e052b4a3efc32e898488d308bc11b8fbf203653a4181933c88b700047cb828f08323f9422d8e052b4a3efc152875c88b700047cb828f008a06f47df84191fca0a947158e9e83db015432e89a5088a253c4a88955117a23f443995a11da600a419b90391dd240241879370837b01b4336823912c2087487a8e9f00a240e4c158ed3005a241443a80730212043c51d82c6800310647f286c304ee05cc70295a51f7e08a4ad28fbf0cba10647f282770d8618c41528e9f00b2555426090430e921b9c4ac895d117a22d44a98a3f03da1a34000803526ca3ba41bc988f203505ce318897f117222ec48188691da61b9c81c8749092e410a0a0d04f02b22c443af866102e63efc42d8e5908b60504a95846902b2088c32488711fca19843af952b08761acc6d38dab004e08ac433901b10f21fac47f95f3054a40e474f82a3222643248188391037a0f8a0a0c45b044605640b98fbf10b61d7c7cb82271c0a05047f282a1054a3a7c09182c6828305cc7df845b1f2e089c7028b1102b2216c72c8031209e09ec11186610ebe431c4548e9f2162015c04886b50182191c43c81412071116e588815902e63efc42d8e590cc21d7c827885d1f2e1924126952b10e23f9422d84699c0a11a423184a688b70154013845b10f2219a438c27f0daa5292433c09304f2030222dc43b11fe21c4af9891d2072116c821485d962205640b98fbf10b63964330875f209e09ec018988b117221f450580c301823f9404890c71d3e1304a979043094e0444ab88e04828300e40a0485b88323f9446184191fca11967a19203054640c220cc6d5126d05ce0ac86610ebe2c446d38dab048a56fc10e806900ce459430b864924da1ce43eb847f2b0e373423283c516090566828886702b23efc1588e9f21be62ba0acc1732096219c0ac89db1c0a0a4411c829d21ea396481c982b10da18cc87b89a90212410c3b382c682b3219c8288b111f2e05640b9904b08323efc42d8e9f21be3f9413a8e590932127c35190432072240c3a3843f12aa50ba42dc41910b51a8e31a8499093e) (ReplayFast.packedGroup 6 0x412c8218237021e111456d8ca9057e4b5a0c7c18f1fc9076611b904a831f41447a182ab055a18b48184177a09e3f9436180011f2e09dc0bb866d2b4a086c7028101078a3c640c74177803a00147f2904f1f2e09dc5ac82a10c761b0c00081770dcd063e1a7933c82ef4144827827712ba22d41568e9f023e457c165904b0ed613e44bf8e0482e7199cad9806913f505563249164828b56343514129863a0e7a092c27304d902c6318917921964144023803b13dd000682780b1209618c47df865d03b2007400282c70446000472c8129049609547cb901b04f6622c5ac88b1116e22ec15e82a1117a25d40a287430e92414482181251d3e015c1088335066e402439e801905ba0b94173876d0ee6414c3fb934114ea5c943c64145b11622ec434827b0c621a3450787dd2b0a1bac35f91a28253000472c8fbf0162412c00e8005209e0b1c70281450492406c09487410e861d24828904302aa3f9413c82a516b23a7c15d81f5114213044e398b30a3a60a400781391dfe0b74a799009066e33946688ce7299e33a20aad04b209e1d24821874104fe23a416441298492406c702801d000a088c0948fe504fe2d6405a81ed208605cc0aa89f082e723a434841558ec22032094c01d000a09e45ac82a5057a0aec74f8691054604448188129208505160008e590162412c00e8005209e0b1c1118f9704f6622c5ac88bb054221a443c8e9f2a06273482840018162412c00e8005209e0b1c0a2812f049600ec8658f971fca09dc5ac88c7000262ba0a2cfbf028a0a3c0228e2b10b505168258fbf1f2e09740a287430e92414482184190002271c22d4145828a05547f28419050641441588e9f023e0b220aace05003a001413b86c3054a2d643d481731d3e0aeca99982a828b18c411182c1057a035c0008a0d20a102c616386c10d5e1a7c35587db1f7e076400e8005209e088c126825904ae11947cb8e052036396413d988b006201545ac88b1116e22e415d82a111be21cc43c8e9f01622914821886b14b902c60028a71141e1a4467d80b12ad621644a2838b071a063c0aa82d302ee0512360cfbf03b20074002904f1b4a36a41638223049a09647cb8e0500aa119472c827b31162d6445c82bd05760a8443986c110f23a7c522904311fa297682882af206204a60948f42948b044448e84e315dd21e6c4588b910fa09ec0158a388d83622c458827b005600145388a0f1a4a1a442e7858b022202c42fc810110b224e436086bf031e23aa232cfbf10f21d0442d811f08ca3f9414182c888cb3efc232885b90b63a7a43ccfbf058e09647028055148a3a7c08f88790eb2283a43cc09b023e0964702824d003a00148278223057a1da45ac94292792588c0238878948b3efc42dc85b1019290604f8289290528ee14794549473024408580bc9467203ca7949e1a056044472549df93c2541c4d2496f851e520a47ec66110d521e63bb887913be110447b936300511a46568800515e113b613980d088bf16c4aec42c7858e3efc72c8a3908be28ec520904f11fa3e5c084801d000a32c465784ed04e609fc7f28093054a3a7c0918e05004e1a44ae8886e89db2d6427686e3196923f600e80050062622c45c8873196232bc3488e05024604ec74f89c920851a46084805500e6138c4b7445f9472007400282c71cb23efc8278a3b14660b2c65888fd1c0a1a4409d845f209523f60138109003a00146598a4514a621bc43b88fd2be640e487a827304fe3f9452cc093017928ce51d8a39003a00141638e591f7e413c7cb988b117221cc5208109196629145198a5380aa075a522c01d000a10ecba08f3694830b2c51dca39003a00141638e59209e28ec7cb98cf057e43d4b8d8caa947709ec59e82bf319d246e48d82ca94733efc51d8a39044e08bc7cb904b0c923d0c16581271d3e0ac4828887116c928ee7df8a39045e412c3af905105623a7caf08f429473381451bc91b319d28ce48d8e048d2319243488c79315d28c65088836944b374471481111e75285688987ab2801284e2c98599112920ee2d7883a942316bc9f14a0ba7762dba4fbc0051631230e2d8941689db20cc3cf8ef4858f13b446184191f7e41444fb8283058d230e5058fbf1fca047c4614a0f9a3a00146324a0b89da0b2a503c2271c0913b650384191f7e414427689f7823e27da276c41920a2413c04f8283290603447cb8047007618ec81c8e05044e27bc8258769208613b44f84a07940e0a3c0228e2b1413116c7df4a07b15e1d7c3b0904f1f7e3f947cb904b208609dc114800120ea2cf41529039057e54cc74f4a01891e45124fdc06722c927d62cc808a93e71b4439b49df9d9e3b0c13b8ee4937719540268203057a08124acc47f2b0d225e44b8959202a08947c749a980c6555243cc879206d26664cc9035088a37f24ccc43f08823802481c90320892616097808a92ef25dc7bc82eb1d8525de17482f51da925664ac88968eef1ddc81e497395062d3c5d04959845a08a47bf468d8cba18d434695072b0122a64548cc492a73a6470c827b1ce9251ec00884e90a7600442949039f1e09dc7ee48a9915208a41178dda919f18d411a95df12fd22a67c78e01044e3eea426c527109907f60fe85f12cd621542b5967889f358cc27c9838912f3eec7b482331f6121e67c582771fb11dde7ed82771f19)) (q (ReplayFast.packedGroup 6 0x119c58d4879800a2c6a437c8090751158e40387db06260c244c591cd28a22e92196c32d30150f2e3428c1e86871e041e543418d0a139c48442b981ca1c7cc6f89131232245493188c931020ae41a083430ac50a7e251829f094921b65f990a1183921ae53680051441216e649800517f1203656a800515951f4640385210ba20c243e886dd2e76262a3e8c8070a4217443c08309287a51b44ca47ad974a2e545cc8abd13250d66a718ba3172a0f045c18b9b100e1a143df83588e9b25a43a647a9a5de129a3c6d7ab21051db640385d5174205841e085210b0e5bf4b4f4759965206745d0470f8ef260744ab430b861617544ec89d517062e5c35188070f7e1eb4342858d09ce4c3c3bc960f22b248542028153266222744838449084e10a45cc94451c2506a64038b9f09ce1634342818d0baa1f6c0b083c12d3e4f6c987898b1322158487581a9247512de25b83088dd7185ca85420d841a3aaa366c3d117051a360888e4487af0f5cae18cea87af0f5c34646c187ae2ca235fd1b5061103aeb2a80ea8d631a14ba646a3972e0c945ca468d87a23222337c71b162518b685b855e898f001458e44c18906031c0ab44b394d2067a24bc42907aa4e4a233c00514be2c5222dc00516050e2eb5b8b0286bf24ccae943598ba24c3a189c4bb18610c262e8969e859b2c7cc558b148553001455541d7ac162c7a05cc0251ba5007622295cb12fd000600080db131e0b2a000c0db058a381400e90430172412c2228e9f03ae014c06d800104e60a447cb97f512fe572423340b981b60b1400086431d3e36ac6d382851fca05cc527401d9c0a3a7c0eb80db003a001400080b911d20b3446d8ada817338140008e9f03ae036c05c905111d21f4416640b981b6381400e800500020e2c1668adb052202e41af40db81b60424c6741d78612000206dce050002036c86f8fe503ae091411c904b1f2e00ac18982c904e60a5c4bf8e59117221b4c7741d78002036c86f8fbf315e0aa48218e0500aa036c111800106b2412c222898f059209cc14b8e5910da009c05e93f503ad0d6600086c921be3f94111801d000a369c321824d0cc2429c7cb87390992131c18989b515e226cc57782c924c2485c271827310a2279435890388627007400282bb023e166c5ac42a98002036c86f8fe5003a00140958aef0b9e0aa41539050855304ac57884d501ba1b7438a84c1138e0b24576870912d62bd206dce05003a001474f845b1f7e091482582a920a2036c8218747088a12cc67d90af1a19036e154845b1f7e091482582391f2e18d4702802b1d3e088c000862d1fca0a1447480da8553116c7df8245209608e47cb86351c0a00ac120901b1d3e014c111800106b2125c7f2862d20861114039886f1166610465d82a905ea0ba482990311dd240241ad8312892f0a1424b462d844618b47024309821e042c82184f91cb1036e7028e9f00a6000406d8495207260ac184462d8056000427c8e5904ea560445c887d1471188e21d86b689f312644d34467800224740398e5900560a747cb4465901a3a7a06dc0db0e21116e74f80012c3e2d92205c64307121984a9c9398855740ac81f82ab1fb50ace4cc82b286b31b248b4435786ae0d6206bd09101ad100e0b19122880339fc13a8e7484db09b46df43c5805a102a1c6c5690af255ba108c21114510e2e36486612cf644d2184d57f1da50b4e08d9838858f053416e42b3a07637fc22190328547022cb378599008211b2136cdf104ea376a101c03f040508460028a6e83df05fcc1b41ed8802100c64e4011802252120edc46300821ad49b595751135076605a81d8828b00fc0a241d99c3e39342998e56837b132c8ce843528b9063e0de867282ef363cacc8d5a81b7594c0bb85ad0b82036a0bbc70f0d9a594a06bd55f2126035a058c64b30b902667c48fd704ea392a034c03d03dd019e38280988003000403391011f2e01a482780670162106472c800104863814111950310f23a7a058c001048a412c82790510e861af4111806702ee063c8288743003a001414180b121de047c09a8e9f2086133c2598d0c82ef088c00e800505820af4058815516b101a60008067291a01a20aac27b1cb101a6828800100ce3e5c00e8005209e055403487430e3a412c65b95b32baa0044bf74069a09e414435e801d000a32c4034876b02ee2d64141818fab0a39620bbc27304f60b0c09a8e5880d3414400e800522be56cc3b48e9f00d2410c26884b3195905560008f9700ce055480d9051003a00148278dab1b4e05dcbfa95b92b6e45cc3378357126e373472c827b16b2246c3b582bf08ce022a0bbd15f048e0acc74f4067831e019c3a0904f1b56369c000823902ee412c3a49043047223a4165418f9f2e063c7f2904f04ee00740028b590576633a0c7cfe5209e3e5c13b80670e820074002800116b20a840ec8caf031e4144ad282cb019a04d4184904283b33f9400081db20a225841e281d91d3d076e7f2904f00ce00040c7c7430c46412a0bbc64902e705ccaea4155846208cc0aa40678002019c11c8067209e3f9400e80051f2e09dc5ac82bd05761d6468e4155a09656d4702406782ee3f94000818f0cda56944b0821d04363a7c034806702aa406c0eccf1903b50556702801d000a36ac6d381ed196205540ec41ed9c0a0074002875f0ec2) (q (ReplayFast.packedGroup 6 0x1b0c0499845111a224c3098859116e1964107842d00a205f410581f3044224a45a181f51b010dfe1fe852306590d2e3df931f2dfe24ec8cc93310b9a06440d0802f263a1dfc3bd89390b16179417388e10322201c4eb89d3079a0084c4083a905aa6114131888d0c26216432c820f085a01440be892904423622073c5c501cd082e3df837f04160d2a24bced72eda15f44a34467834e635a22dc095085511362ea8ec12dfd101e1e9988287f342e4b7f43c1800a2e0a1bac00516510dae13983b486b309543fe43418c2a530a19cced710a50cb640398c6834b2c140378b0e81a303440d2432396120dd4585431782a6152c9dd430b8f9e0f92164c7690fed0ae6297800514150346068829f800a2e5a13ec0051745069658880d181a2423c2cb81a503bb2c6c0d4c00517410696068908f0b2e535c0e4850b26da06940d4800509762ca4b6b8b6e8353069406894d70392142c9b68b03161a2c54b6c8b08834b034484785970b0215aca6b81c90a164db42ec90ab034a06a40028b2913aa2e540c681dd101e495c2268407173e0f8c9b3880f13aa2764c6d94450d8a2e620eec0d10a164db48478597035212ec29094d70bb207242c081a5000a2ca42e983af191a15a45d286c110121ef40c685eb000a4db42ec90ab2762259c9fc899d01ba2264931890f219a06841d48479173202bc13a84a5096222547cf41a981a242ac2ec850b26da535c0e4908f0aca15ac2c08597034a0ebc2b685ed136e2c3c0d4880f26ce11347bb888f16321a144308ff083532c3458183bd03262c7c66596072d420dcc16795ab161506960d2800516522e8c1da81dd019a1db20d2cb03162a2c741da80cd0fa103fe22d8bf281c7349c0028c6c81a3176406885970c12181485581cb01c6071407f8b0d156e2e540c881a5101e404439083b116de2e6cb008d8a834b42ac5ca85972aa62e6421485e7283e2e7c58685d90c0a07145c183b3174606945cd85210b0a0f3415c41a5862e460207fc0d101c61f2c2ec85970c0a18240e581c509aa554ca0f90ab000a2c4c5558b0f16322c2c21483b92b5a03fc58e901116125f54072873481ff0fcc47688f3122225b425a87530b3a19d452640e381a2165caa9941f01fe09f45868b99173e2e945b7871b01c6238c5c140e381a2165caa980ff034a09f45cc8b6f21562e5455b89d5161a176430481cb01c6181426a85ed0f9e06141d881a917361614aa3829f0ef201bc7898b4283532a943ce884d0352362a14fc1910b0a551c46e8779113a1fd4483867684fb165caa9800516262c7c21c8aaa8353292c33287f4834b0ecc07fc5d901a2165c30284d52aa6507c85580ff1036450c5a088af034a001455b8b9517322e7c5d28b830e3610a436688090f8a211c4ce89a123322454b428b60834b2c345898b1f1632217c75f40ff8bb203442cb860509aa554ca0f90ab01fe00145d18ab7172a2e645cf8ba503460dac5c141a38f9e0e4438787f881ff2c345898b1d163e2c6438d89e681a3176485585ed01fe03440d180c309e211fcaa9860b26da445c2b285690ad643340dc81b124ae20a430141a381a203fc85581a3000a06a44c681cb09aa32f42b58ab7173e2e845ca8b9916520694214818d101e595a0d4c1a3000a034407f85d921562e7c5d08b950d0a06949a2880f111e2e0c0d48b6f0f1a0e6c1d882d11b1660647fd41a9875e0b220d2c0050f59068e06890ab0346135458c8aab161e2c4c33f88e48347034407f85d921562c6c58c8b0f16262a5c33f906d1326223c58f40d181fe176491c86fd0a1252842b4911703463c24bbc90cd008e03f414980d0834703fc91c858f0ad642ac0d18313161a275455b8ba1172a2e640c8928316de11345d287bd14fd068e00294a101fe142488b92390ad642ac4db8aab161e2c4c26d8439163e4d1492b844d03720e6cc0180e51d1903fe2ec90ab01fe068c0d2970509e211fc9b68313076a0a7c20281a91742174c55b8b9f172a2e8c1e08340835330ac61c8acd186e30d427585d1068106960d190ab04fa06940e59163161a2adc5d08b95174606a459441a5876609f40d180ff21560c8c0d28ab7173e2e845d1830b06b10c8e8558c2b159a30dc617844b186909f60d180ff21565284284923926da16041da84c117420ed438083130766072c5d18b0d156e1e042e8827305ce14843a08b951732066c2f384db0852064440380e51706469c3df83cd02ba09f47538ea506320c34191966d1d1a3a2473b82710672543474086c70b5109f69c2980f1c120af437c41a3834609f41da41a3800a2c6c0d18005155600148558b19161e112c58941a599064bcc0d280e883470014284936d1636001426385a71629066e64192f301d20af44b040ff8bb217b40cd80c309e2554c30585650ad2072c86680ff2ab2131485f8563225e20620cdc4672156158c0d18d2915ee066c69641a38ac6119c8558ba3100e068c5798d2519fa343c27384968347201c85587bd161a172c18981a30d220fe457641a383460cb21fcc79907f10cb667d832d1a19172e2ea969f13222e7c2e58b948ac7119c2848ba317424db42b144678bb217b42338611018613c4aa9860b0aca15a40e590cd01fe556489784c5217e2062308c467000a2c7444d880324e2001430889be9137001458f44678a124db40028b1d163e) (ReplayFast.packedGroup 6 0xebc0f98b5885af125c7ff42d58e3e4372151c47f09ea5c54a7f92ee84c700841d7940913aa27643cf82c5072a057496f87f7172e15a434f949527563c420c5c18b161907ce0d598bd161900d640498d4804300d400280211639068e2c590bb16c100d65d18021806a0084131419b99ca0014612403580420dfa017cbff000a3262010c021006a226c0cd802180421734017939710f100be0f9802193560dac01780210d9a2e0ca7e85830b12068a010cb0d066a1f3c1c8819113ae274c2e6874107aa0a8cbc597b923a22e542168589127260fc92788e10efa1f0c01091108547262cb06899481c738fc13d8f74805f038c068802f006a348463d8d5081c7038c0688035005e2f82145cc95000a2fea131c0d102e1038e01780e301a230cc4fe8a0e81c703440b8802f806a00bc0718d2f000a31ca071c02f01c600bc13e8809138230e2017c02f035727dc5cf41a38d462e6a017c02f04c60e443e781ab0346001498285cd133a268c8da91ff231617dc3bc828b161d068e0178263035628140d1930b1861068e5028391100617342f281910e1e274c0d18b9b0fee16042cc8521210a19d48f385fb172a24e449d893d0f121df429984e311d646d448384492bea201422d42638356200c4e081ab03e74c6c5d041ab806a226c0cdc035174900be0178035113600144d88b0a805f00d40cd8ba505ce06ac0178c352602325a0d5cc8926023072017c02f10d9066e01a8b9f174a201c2e6819b10be3074a0287c51346249c8ff8c2b185a0c94618946b09d207ca0cdcb8305ce00ba0becb9704c62e52017c5cd244a26748da97b907a20644931886f0d86268c8ff91990746201c2f294fd25d206840cf90850aa21374049802f308a243c448888a82f7073c7a540e98b42167ca51403581d20ff401a415d872a1e8ca3240e9806a001458e8035077617340028c0b1622160c2c48b15064a2c3a04ac1e3290225f201ac0d1006a2e72028c5cd236d00d601a8051076a02543eb8ba1161a0e440cd91d116522e544ad82bf156d02565d18051069603a45d085e5006a17344e98b0d16862e7c594819102ba2e6c2908583266a42143bc87890efa24e449d893d21d650ec8cc91b5120e11e4998949d100a14cc04a817b172a166468a86752536516c18c8ab701ba4ea45cc417b89c61a24215844882bb173419a852f0f4a05f42fb956881d300d41a580e919062584979403581a22e74275803517062c34594818d02f60f3c0d5946702a612c45cd40ed89c613740ae8b94806b00d427587cb06960ed41398ba313ae274c5c18b0d168617340768b9f2b8e2e5410482a305aa55b44248b9911562ada16ac3cd0322201c49c893b11c246d4c40802123ca208416b91108547196433e967281db2c340c88ba3100e17341a58b4317060ed401a84eb0f9610a45cd8583172e0c042cc8263127646d48f287790efa1fec1b9831525f208241e688d905aa03b2131d4990bf22adc26e815da4862e62076c599172e14840c888070b9a2d0c2f289391276231447088eb0d2646d41d4802108f2479441082630c6e03b45cc90b109de10bc90982a3237103b62c189d313ae5ae418c80ed01ca19e49bc8ab702ba033429b840515190c062908b4313a62e5434483cd060110a63d285930ff64be425844278b261fd20f9cacd09ba490c617403589d627644ea9899161a0d2c5c189d3174600d433a84eb173e07cc5cd8521172e0f341808b9506322e6423f921305950c6626e871f14f90c060c888070b9a179427185f72c2e24e449d893f0dc21b7c470832d236a25b4c4083a923ca1d3c3a9876f04c611f20f9cb9f06962e8c3e587a503e62e64ab385930f4a149c5cf8ba30b9a27544ec8b950b12138c2fb893d172e241c5528165098a446c213862c83e755a426e85cd0b1217dc214893d172e241c2624035876a09cc275834b05ce1fcc18a92f906020c644ec89d517062d0c96195d504123dc47668fcf006a18fc0f9828105260b2c45c8fad1c76042443e8a58896363445cb434b89620d2a203c193080d12c625a84b1071e0ed40fa8ba3161a2ca41e98697114e62ea25ac4b109d612d41c793e5061a0e3c3fb44b5896a0d2a291c795278912d629184eb0d5e12c41c783b503ea2e8c5868b29085a0f4c25a452386aa12c2275c051174112c60688b9d09620ed2262c593247a5a9a258cb0d00a22e8c0fa84b117420e545c18b9b079a421425ac697127512c65d087cb072a1e948ab8593057a0aec57487fb0cea06440fa842d127624fc34b8a6512da0edc42b87150ea62e7a216d6e90b122e521fec0d107590dfe0688b1680a30dfc0688051075b001458b437f80a20d2e0688b9c84170df48eb405184160144263420b974601461058051000a5c5c581420badfe251492e805101a261dc1da80e7041661f2107c0051629082eb7f894524ba001415d8b0507764a72073c0051615014658680512dfe039c98f817db12e2ca2073d1dd1651014658696ff127224ec8cc91b511c24c7c02880e7076e2192073c0510fb64c7c18985cd2dfe24ec8cc931d0ef20dac5ac8b83030a03a410582bb02fa039c0e3420b81a261f20bec961190501462f285cd2dfe24e41bf893b23324cc40c881a1005e238446b931d0efe1dec40383f9263e0dac5ac858b05ce0cd43df834b076e0eb4c4083a905aa)))) (q (q (ReplayFast.packedGroup 6 0x113601a811888271334267843522ed0fe618d96a287571654b1b4017861e005c2a64377894609bc25243179dee0bac77c42dd8f7e2d6a134c03f007a0cca074c0e923e1067e2fb84e30d125b1208acf7b1e5103b63e69354806b00d408a819f073610a407685f5067d0456076819f006a045413485f503aa00145c188d505a22e6c5cb85930e4217741d981791e45064684c82e282fb149c89640ed800a09a40cf8b8303222e8417f8b9b0f7e162c4ec89d5006a10a408a85cf1a9a2e8c2ef82dd01f6266c5cf817d01da24f45ca892b0b224a8cb4d8a99288a1de4bb542dd800a09a40cf8b8303222e8417f8b9b1a9a2e8c2ef82d10a4e00d41cd8429022a003c2f98b99062e06ac80082dd303200640ca92aa862f0014134819f170606445d082ff17361efc01a84290b9e03b426e94a90ef255a20c8c115033e09a401a800513aa27645c1831707561c841fc8ba3173e173c0028191100e0f341bb92471686239c9a991ff2f7d0eae08a831701f6067c1348035000a4eec5cd816b0b0600145c182d12c222e8ca048e6d1db20b74bf480191d9a1cf41528ed0862f00144ec89d5022a067c01a831707f20eac5cf43f98b26144a1d5c005006a067c08a83170e422e8c403826917062e6426e97cd1fa624e218bc19f04d2045401a80051736160c0b5800517364eec5c182d12c222e8ca048ee91db20ec416f86210c4e0afc39c4269800a00d45b7419f806a245c08ac19f006a04520cfc005174a00d45b7826907aa20240c885cf000a2944c618ba1062e067a134c005174a202401a8b6f066a2e8c314990481db138c3428982806b00842fa98cf006a0afc00280210bea2e7c0008b9701da04ec821423bb08e4bcc09081d48343191c209417d8bee05f201ac03508fa001401081a1199a2e5a0d0c00516b2125c5d181a1170600145d0880730ae618447341a1800a2e8c002802116b211f401a8497174206442268ab704c24c7c5cd83e10fae0614403858b0b9e4c8c2fd931d07f224e449d81530ef22e5c36e88e1233217742f483ab0342153c13482cf1f224f941b8823b21e9125e010800516b2647401ac00516b2173c5d2803511ce50b4c5f447d804217d451b800088b7203ca04883523fa1fda196c5d506590fe62e683f8841b1d0410643018602472a135c57104d511260108e52885b0084b18442b81a2406a0f6c1ed2a250c8e00283228853600c3c643f380420462190c63106410f9e010958a87af1f243f543d181a24dfa1e7c0d115010ed60109254868f00841a3433180420cc2199c02106650cae010832a8653008419443b180420ec21d9c02107650ebe24f894c87470084415437f804262421a5c0d130090ce60109114864b00846d5431985ce3d0218ac3bf13110c3601086a486032a7427942d7845e53b216ac30d1eb509ae2b2954084bf15dcafd41f38042584a0d1c0d12061062e27388e482bb015497040e9a5326022010c0d1004203a458b40a98bc243bc4a180a881d303440108170815309ac13495db015212ac30b80092eee108a073cedd07c60ce2010c0210316001407481a304be1f9c0f988790b16203c07388ed11ea23848ff815d301a4c8c3d585df0dee13542d0859f262a48d455083a710d60b3c9e740e7b0ee039a0f9c021034603a40c5800530c607cc625923704c7160c58a425f8042068c0c58005075e03449a28edd039e218478f41a38346062c01083af000a097c58d41a38042062c16a80e9075e001440d81a311da098c8e6852f0a964ebc840889b0f0e489450c42d5804203a49838581140a2d246259323128a49748f7818a84c723b447a91cd23fe421463192251845068e00283f3077e2c7a074c0210316001407487e7075e068c1f988ed11c223d48ff815d03e621e42c58c0b0b3e168443083a883e700841d7854b210246020aed085041d03a601081a3075e062c002815d10f207cc0748325162105763eb802131b60ebc0c580d10f3e4d74a048391140a4c1c8ca87f7076e1984b1d8581058a302c0ae92d51e22312a074c58b000a47bc47688f511c247fc99180e9182a2a2460841f3a3de563c2c5800523de23d48ff9085264603a460941a380420ebc0c5800507760fcc47681a3239a097c0f98a0507760fcc47691cd113620249128a0284bf00141dd83f311da23842c5971f181603a460b41f398d64c1463841a391da23d48e691ff210a4eb462e418b961a2e5c13180210316275436d418b85aa06440c585cf00420ebc5ac825f056e068444c919921d624ec59482d70346098c34781f284bf062c01080d105aa07440c88263075e2ca412f81a316b1097e01086fd075e2d643cf8b49255a0f9c1eb82d710023d24453825f00490b5e9fd8b8284c7008416a83af04c62d6216acb97004217840c580d1039e0ebc3ac8b5916524c045d285f1101e50246be8f771ffd07ce575884919e5062e0c581f3004227545d286db172d068e2e78ab703462e820c5c021075e2d640c581f3032200841d78b592e622e0c5a48b9683e700841d78b5904c607cc01083af0322173c5ac81ab174209844a5893b127e46644b681a1172e02bc2f082d7172a0b54bb78b990dba5c5216bc0ed0a0e4ecc5cc871f2a4a1b7425490ef1fdd098e55b8b5d035507ce01083af04c607cc06881d516b20b5c5d2426383e6098c5d241f38042) (q (ReplayFast.packedGroup 6 0x266601a90391e7a46fc67c49938be6493432dc1df0046214c32d498f8b8216bc022865b809a129200bc1df0f1a005c9be46338c6610fc32d9770931b390471182f31ccd151e68d96ee897f14b4c1484bf0abd05d62a3817484e709cc782498984e651d23a9c2730ea5260e13991308c3b09cc30e497f84e6552a23bc27308ed15de2bb8174882310440ba445b84e6116a4bec27327d5039e13980e692eb09ccb8440a984e602a24b5c2731a2d102e139840a92cf09cc96644c1898205d24adc2732b9d255e5198174929b09cc8b6494784e627aa456c2731159250e13993c88a3f09cc28f486184e62182298c53102e924fe542817480cf019c0ba43c384e60f0a0abc15702e924f66c58174926753cc0ba492984e65d9a493c2732cc92476139957c923709cc950491984e6520a489cb4d02e9243e13995da9213438c0ba490784e6573247ec273220923ce1398a4691d7523c0ba48e984e663d2473c27327ed23961398e2a871309cc1c448e384e6582246fc27326e12376139989491b709cca2a48d984e6600246bc273297d2356bcd8174879f0f3c0ba48c984e6250a463c27329a52316139967c8fa71f4c0ba48bb84e6512245cc273276d22de13990ec916309cca0748af84e650a2450c2732a8922761399622913309cca60489384e64d82448c27322f1223613990f4910f09cc877486f84e64312317c62f02e91bd637a81748de71bcc0ba4291852205d20fbc1f702e907ee0fd8174840b09cc1024295852a05d2146c28d02e90a6614c817485130a240ba428f851e05d2149c29302e90a5e14b8174819f033c0ba427f84fe05d2142c28502e90a0e141817485030a040ba426784ce05d2063c0c702e907d60fa817483ff09cc0ff420184e60802161c27305850b1613982c4857f0afc0ba42bd857a05d2380c70102e91c46139871081b309cc06c47078e0e05d2382c70502e91bee37d81748e1b09cc38643b184e60ec215dc2bb02e903260648174861b05d40fa830c8e131c240ba454790222094437447da6da175c2c780d10a961e74ab9978d110e1b34419804b10261254a21847d0a8d222e0c296d28a9b15340ba488781a255743d3960e819b03340ba486f8e0a11f2436c38719951fee42387fa8dab058462e8c5f0d0a310210fd04b203660ac10f43f1800a475c1f88c0711ea47fc5448c0322f63012301c6d504ed154630185508aef180c2bb454d8c061532208c603082111f6301847c90cb180ca9a40958c060252151c603054503ae30180ea81af180c06b41bd8c0606f206fc60301bd21663019536881b180c206455f8c06157a256c6030959215e3019182864f180c19343638c060d8a0c4c603031114c6301853080cf180c03348538c064bba424c6032f75211e301922284bf180c12f40778c0601da41fc6031b7920ae30198e081eb180c07a48298c065b2a40cc603271920263019898900b180c44347d38c061f4a3fcc6031a311fae30190bc8fa3180ca0147c98c064f5a0e1c60303851f0e30193568f7b180ca2247b18c06292a3d6c60326511ea630191ea8f33180c85147958c06466a3c6c60325191e26301908a842f180c10b462f8c06424213bc6030c5d008e301802281c7287cbc8827701c51e1e6ff87471c01187630e973e8eff04bc4fc477d8c061ea20b3c16702d6012c667477b85ce04623b7c2e71dce3e543b6c14b02cd1d4e87682a08e9f323c0028bf48d6b10ec35a473599ea33e468584d91a390c5e39a89af062d1cd675a8eb705d23ac2390cae92fce2bba17bcf9f05ee41ca2c5cf350b163c02387d26b1e951bfe7308fa304ea3fc22aed27d0ab91be68be816a8def19b49cc46e1888a18c416b4533851e08e4aeb44b18a66286c11584b08b37166c7cb41559f2e055482746dfb0325bc20b9c24502e51b6e36d8d390dbe137c69d46df95fe1b6e36d84dd09c22bf236dcafb09d234da366c0d123f11b1e30180ed23351b167ea902704f23922360c0251ea51a96301867f29c90c2e3e5830a8cff19fc4ea46a38dfe05d22a7c7b10a9d1a5e78f8f0104ea38c2348cfcd054e41e2347cf011e520bc47b2467f800a26da33ec005145d19e63eb81e103ca0f840c283708cef5b8c0ba46598ece0a82069c0d3054118de5138a168c5b1854a9346298b5e5412313c60303c65202309d15b2cfe1dd441c46119bda3ed41188f6e8163180c41980b10bb6165cc354609b0fe05d2301c9d9000a26e22fdc43f1c150a861508e3302e90e9e1dc82d107e223b447a88e123fe0e9c99145a1a3aa5ba22cfd82f1e01116e010879f08b505d60ba8b06874f16842cf83a68bef3a7c0dc90308bd73a2c74b87dd1d39179e68180051899174e0028c488b97031424195568b5331d40028bee8b4f4d7c13841e783ce38421c0c381070630322cec0251e99162e17b8f6488ef029423b4311820a3aba00bc311002d160e7808f6104f638c22c0c589161d038607080e517ed0f4675d83d08aef177cb4b4563a30e38ba2a8c5bd0b6e52c4525454d9496547a29bcb0b006a2e2a224d23f089114ce7db8def04623dc21e3c3c704e1144e34f97bc89e736ec6da85331ad113be03d966689d70ccc0a5832a898b521c94d44b58f4a45fc3fb87cd230903b62cc80ec896308946f144978e3a48b4963883e81d30f6c38e80e888fb1bcc84892232f95) (ReplayFast.packedGroup 6 0x13342e08887079d0ef61de9381085606e41dd81a28857131c27e83bd273e16b42d89705099e133438a857b038e0edc00289dd163d0ef60028b1b098e582cb82889a8753417c82b8e0d223a3972172c2e506610e0e26884cf0ad251da1bcc709094d0d2601a8c0083af026c0318022805b00b43194193986e00d468f408d8cc2180a038c00500e22c2c0468b0310360ecc1dd929503ad01c6002807116320234581881b07660eec403837d0f7e61dc9ca897b11ea2c7c58a91ff2dfe2c5ca3e970515562c4c7a180e50bed01c6002808d16060eec40389c123de2c7c47788f111ea2c448da91ff2d765bfc58a8b170bae163ca458aab03262c2c1be834900e22c2458797450855064e1f081a2811b0eec40380051972064c0468383035647bcb6888ed06f22c121c1c00503265c5c58b81a707525b843c083828753001465c838705762c121c1ce2716290de61de8193000a23841d4886105750bae1c1837905bf339401a8c1c85ab00141c18b1a851703440ea41db8c8e076a0f5c80f1279060611182ca80a30bac0688b9d16520af40d58b0d03021df414a819f1ebe3d84a44874317363d8c3c9879d03d603445ce87790cfe067c2e781ab16522e8ca448b9b0f421ef45cc84dd01de17f452489390aae4ff402841eb974a4bfc5d141818d5e1aac15d828b01a21a7ca95877d05261fbc14a819f03021f1c18b8efd0a8615140f54181848a0b543f787e90cfe1dcc3e88a2d0ee600841d982df030220b441387c907d1045608a8f348f9317c485f94068b670bac9dd8ebc85d700141c08b0285ab1fbc3be819f004216ac29385b30b7616f416a816b1ae235b41758d628f8f067c010816b062d1df606881ce858f0614163472388760222390c5f311151c6e764819e8e1f3e8c77782fb20ed13a67ba8ed105f63fda1a8c3510ee628b430781c085170344390838109d20a2a368c70f1e3d08864ac82208d930a9c7b8465b807a57dcaa8463786a60e5a298c6371efa14c480745f9833e168e8148f008a630bec76c44e98a6213a42728c9a8a632b5c2718ad8882713742e9841289eb1cd4002877c8827137468043f38b3e067a1e4c90b05250e061d983b1032600149498aab2e062c4c4898b10864700141c042a390360eca0cfc19f00422dba11ec0211c2a23743fb419f800a008458440df8646475a06dc8191302008a062c0db018a17d406f83b10002092c16240db81be0a3406285f503be033413f829101b607ec000813b026e048c461865b0e45036e14682bb052203142fa80df22261dfc00040cb86462c32062c0c507620a32062c017018a203c06f937712ae37cc4718000818b4ddc06f80c502460002062c0df002e4ddc5ed92f3018a56fc336823d01b503160cd80c500023efc12582091811031645883cd000a405c7df82bb10f5005e06f8017018a13d407d847f292a53fc909857b086a104c39b865b0d921b444c985b10bba06fc44a8133094d031600b80df0e75005e9bb80df0356005c00280351a4603141f99050818b1c5438d87c71a15005e06f81ab002e1c543e385a2802f005c06f81ab26ee031463485cd019613d407d978508fe5254909866b188e1cdc271819f0d9241bc60786e30575032e0d5873b18b61374838813d1ec5031600b80df03564ddc06581df018a0f2461985310e7630bc26e82a320e216242838c2a8a634ddc61981ab09ea03ecbc2847f242614c461580cd09c60dac82142a38b9a200c26e82a30bf10f2600b80df13fa06aa062c0c526ee2c5a062c5dd0356031458642a39272473428b8842818b098c7c08920802f037c0d59377019622c46338c731872005c2ee8c610e3a0f248428939239a637200bd3770196037c4588c730356077c38e87c9019a03141b5884f20a21cec93684f508fe5254a7f921312820a8c46d8569002d213e327898320a11f269bb80cb01be22c463981ab0e3a077c29887c906d641423e4cc730e3a0a3482845318e7649b489794952e2a10d44c1853081974ddc065884f051a23aa374c6390dd1032e1d880cb01be249c01f80008197032c01080df13b60002065c0210bc2077c41b88331e2a1f24c4e80c501962062427c021109d23ae38480cd1266284415d9112909f1c2406689330f9220ca00bc01711291f262e085e1104a1eac255910911291df63be8c5509b2310a3bec4e309ba30fa2ffc7552aca17fa391c819037d117e10680050b4507fe30f84810f91037e06f82be8307211c42640df81be178437e850d05822234253862928260ce441c40df8a1a0b0444680df0306627414e845e830707fc160888d0a1a5c6c4ed8765027e07240c1821f800a086601a8b9c83070dac74f9043209640e44bc8e5881bf0b04446850d03be15b42bd857d030605fc0c2877d0432193c377876313b61d943ad88a1131e11d4339802104ee381406f839d043d196e06281972f3907fe09382c10cb6213c24d86ef0e02193c2ec85af01f614340ff895b00421d943ad8722909f0afc42782c11119213e286884e9163001401a8d208cb70afc160865b00161d8c286888d109f047c25347638c9e0804380465b858203ec07980f70a1a077c01188530cb6013401f898f090223ac25388a100421d6c3b28127240a1c8e39188b1109d1c8e2388723000a1f9461f8763188d1c8e2388999185e30ac61d87231c2d))) (q (ReplayFast.packedGroup 6 0xf6c4cf9404806f173c0b78037049604bcc26896e806f05bc01b8133051605bc55381410a4e173c44a8d9b1aaa367c2218baa806f05bc14780371b720a1c012416f8b9e149c44a8037028216ec2d584ab177100de01b8da6828709341624037806e067c14d83a31b2e35a417c8dba8283369c0a081430746149c2e7889509e5050e0a0829b1b4d0506293852d028605bc29385cf112a0b8c2d581410b7a050c41b8c8085c7050c010927c85c3246c147416f80920c3c0b74143828616ac2dd85270b9e22542558279853e2c420a1d2f7051e011429385cf112a09e46d988e9028509e613c8142850f0a3c02281df2202027c49b889d0c2e238c205427981a24f0c1e44143954e00dc29385cf112a15c42b98d950282366c6c88d9f0ca65a2c2998d5506da361c2218337170900de13c828f008a239413c828f049201141008617067225fc18189891b1e23cca098aa70a4e173c44a81411b2235946cf8d610286366c01b89851aa900de1fd8037078a0b8447d427984920c6c31e85fd051a3854456819f0a5614b417182870c520bcc13c8d8e8bfb092418d863d0a4e14b42fe87170c6517f62de85ab0ca617f2319c249063618cc31ec8a105210c6e29385cf112a0b9c010831b06060c746d18d9b028236446b2863d02862402319c5ab0a4e173c44a85bb095618ca2e7cda70042173c46f828c8cdf072ca6f81ce8c07001462845cf8b9e180a319c52709e62ee2179cd571abe0bcc6ac46299ace36dc1798d928c0715bc2b2860308e611bc3b488dd049a0a346b9813d0595180e2b785652382092c1bf846d027635cc0ea850f059517f641b97f68b9f00846d3420f841e2e6a2cdc24d0ff9150e00488fc8a3719bc58f450986663b9c1af4217b1b6085a280c7490e8e4132259c52d02924482205c5730ade14b42a1440188023862203c6db1af10f462cd8fd4879f192c473438d82aa243cc33436381a2176c1b1438b8bb64b9c9e54377910e23648b3985886e310ac60c436f821213b21b1c8d9106d0d7e2158b6e86770424c7c4331805a63e2083c37b0b821cbc28092590fc20e340834077a3b207bc03b41ff8c2e07fa189c2750a35063e3e6818e859b19fc3fd41e5845a0cea0ecc4d90f71075e0f081d6811b078c04641bd83ca1dcc13b41a58bde0d8a0c6c75b0815041e0de885880e30014589402d820e0014038941f07a200b458e8b1f031a522c1df81a4831b001458e8b1f07162c6a016c107000a00b45554107805a17640ec8071283e0f445948ba517462e844018b0d031a1754166938b020e26743c09199236a12cc18942cd965201c4bd141d9a40a2ada016c02d2941069600282cd163504961588de8805b0694092802d021203441e786a6834b42ac08480d1034904962ec850926da00b409290ab00e20424068875b03b20cc40d2c2bd01160692198c48126da120c06886b3066227443a94331890604244b7986683b31d6c25484a3008e1cfc2114125a19a15a491c409986be43945d0402d805a0af4284802d0e02026409241a5830e3812092d0ab030e137204cd3d128dd00b608485d90a12034475d8377115e00b4a37809921560424457941100ea1204092818782121c6400281a4824b04941364099911a1d8c253402d8212101c1bb88af036a06c40dc8ebb0662507c1e885d90a1203442f6982902d2181485585650ad64f74a08807508ee17040818063005a5abc0c3837106de0b8c12486191fbe09b404c842302220eec0ec8e56805b03442ec85090c0a159411180710e8217b42e782a104da1d943ad91210059173e855822300e214243a080d1049a2254253875b1c0a00b606889e110be02d47278e551ca200b47264377880e06c40dc8331021229520ecc31303b21d72198c50926da101c07e850908fe1cb408485d9283e0f4406885cf001a17f448c8943008e0ddc193852b250e1dd43b8833104c23f8c7eb83bb19b517f62ec8509269e1d6c06145cf88fe176428488af21565042260c6ad049626ec2384407947a5282038c40707a213040028071163913062038005283e2c6a203d41f1742101c55b941f247214249b68b0d0976101c2b594a10bb2497cb8283d101a2173c38084c117322e545d1884509b61e0407290411d2a06e408188510d7618a22e7c4070bb2497cb82850901a22e645ca84db079e53522a1c06b0045101e2a18b0d07a2176490282bf0a862e8cb828b99165203bc20383d3267e06b22a1c2c1000a507c2a18b1a8aaf04dc04545438a124db42ec925f000a0f4458e8b15160a2c3c3c083870d16545226ec0d11c0910ae0028b08879f1764284888706ee0f3c04f804709d90f3e44385d90a1212a447e92390b2a163c03a43a987520f3c08e97050856507c2268c2c879f13f41e7442bad8604740b583130f66336c21593bb1de110ae60c841f85723bc21d4c4fd0752176442243a9823a2e5a0abc5ad2591047620f811d0752029427e85d908fe055c47e934e883f001458843bd870e2c6a08ec3a9083e04741d484fd014a0ef423f95031d89047608e80cd117258aa20fc3a9077a02947d7811d2702001426e43a98752221c27e94c7099d0ea6215842f077a13f4b8282bf050a0a0c15e85a501560eec1f484cf0e7a4db4004984d083e0ea226ec74b160510ae27e80ab09990ef627e83bd079f4f2c2b487293022) (q (ReplayFast.packedGroup 6 0x7043e7819f004203440938137039e17cc0c283b107660a5415f828d03560bc41dd83fd032208f431b826307e214c4716823684c700840b585270b2655cc3ce87f50096068211ec19f00420bac7754191830a00841a68191038e1e4422d40d38382067c01080d1047a0c5c0938137039e0ecc46582f102d60ca4b7883bb07fa3b24516877304c6034c1a38c0b09623d7218bc469047a067c010831702d6232c1d94469847a1f3c0cf802108d21be4b784469847a0c8e0cf915b2aed07060cf828b07620ecc14a828d01ee55dc1d8829507660a2c191818508d20d341a8845b038111a614583b307620a5414683f301ef1f3c010867f033e05ac99285270b2655cc3ce85df00961fd4a8d80f71062400c3f594b10f610c8e1d8828d07660a2c0cf8021064605ac2c9879d0bbe11a2237c5450a8211a6a8d868e86470a2c0cf802108d2167c78083231c5a0d3c7af82291e1908f611e828c846f067c11b8de508de0bbc1148eee88df37941778ecb046a372a234c19f01a207442d1445b8b622a1a205c36b00a10fb61f68e07088a41521f6c4410bf50f5e3cb87a704ed0e16a009339112903de07b8d6a867f09c439e94ca864716a41c08b4284670eec1ea41899bbe08cc0c442f181a20862175cca502d5070e009950903dd03de6bd82f11add03ce17581f901ee070c0dc80f28387077c09381c285d70aec01094c7001a0bac097954c85d70b0400040f7847207d4a638021141103ce1ca87cb001a17cc07b80f32a0603ec17581df03f207d406280230386116c2968195109614942f142eb872a008416082bb023e18b422d89830541086610c8b0c84d7067c068833f08d2456c2058293050211a4322833f004209ac333824522de1adcc4495b90ed20fb40098433226e11ba135c0d10042067c1d9833f08d2456c175881b052a11cc1eb826b06460e140c943d79f0e409c7ea8e490c76024c36183d720420e9423184b106250bae002844d006a064c9f2819b05d65522239c295044611cc7c390271faa392431d831288e70b540cf446987660cfc14a819f00423ea4b3f87752e1e20c2135c19f01a20c8c135440b839e045219fc19f2de2067c01080d10c8a1c6c3b989490f6a053419f840b05760754abb440b804245bc4b986b90cca198c6cc9138867f0af415f8973067d089e1138df887f70eec5ce43ed8b2205aa0bfc17f2a010b5616a8b0c87af00cc31c90fc8653008422683e126ba0eca0b6c04928c6109c0b642138652084c5bd43d587aa2e921e4c1d51e350f16b78819e82eb20cc0ba8834874724cc3848a1086b3176c2cb80d10a2602c43c8854c86ab42ac98b84f126da50521a4c3b72fe6531219cc5d124cd0cae3e791410b56248a18dc50f05f10ade15b8c2c85f3061c0b742e384260ca41af42c79ce6043471842a98f9e165c3fe42878b321fd4b2c87a884e7223425340b986560d7a012c6c1004a02e40878e7084d70d2465742379f463dc41178de2845b3e9c7fa82751cc9062611682371bad034e16381c68037027c06c400d8312034c33f800d0b2e0b2c00d82a9280e1cc439987a904e609ac1af427381a619fc3e585d727a61e4c3de426b8f96006c2cb8189001a0b2c069826b072603b433f82a9280e1cc439987a901a26064469426b8f96165c33f8189001a0b2c1549407003646443de83d72aa6034c39887330f5206f4076826b08563352135c0d102d6084e4bb969081db09242cd401b8312034c33f800d0f96165c06885f1068a0b2c17182a9280e18b48e980ed0bb646a423e961d0f3e0a6c4ab86f30a9a20ac13985190fa241fca5c835f050e1b1c7e5801a81db00342cb867f03120b2c154940723a618b48c6834501a61f2c06885f105f2072c13581b701da16ac2ec85d7042615fc3a287b71d66431c0fa8d4305410be62cb91630c1a1edc51182f3872a512a154c7cb102a205c00787d1113d09ae2cb82a901a619fc00687cb01a217c48c69407036e06cc31691d32f2a00dc13597812fee1fbc046852906524bdc15040ed8312072c00682cb01a619fc3e585970be21abc3fe83952d9a003c14381b3280e18b48e9826b0f6e03b42eb878885c709641ac42a98f960d54c7d4287850e5b3214dc0d10fbd0a1e0db81ca842700342d78213280d09ce55487ef12ae50243c8862f28021464335847281a7034c0c4c597211e09e2073c0051879034eb108c85001a095c165401b9b22360c1778d64801b00342cb801b30a60344a1f97df01a663f4073875f0eb60afc0998c85281609cc15040e781ce0afa006c00d02dd049636c80050d05006e33f800d0b2e006c0b780d38f961454a1f9747273d006e1c887ac801b006c006818901a2034c00689d50b2e04243d68395030e022c26e400d821200b43e580d12696497c8e88cdf0b5e501c3958727003604943ad800c824b0344069c67b06bd006e016970501a20494287925f266e337c2d794070e4e1cac084918d270a1f2c8e8934b000a072c8aa875b001a10ac0b58397098260644058468801b0c743d4801b001a078c0694125afe2165c002970501a204949cf85af231a501c1db87150ebe502c1b983ed11da2444b828b1313da2c3a092c7cb02121d843b4985310aa502c1c88395270a061c0458f1d1c0604946e34189805a1f2c2eb93d3246619fc0c4416f85522ada0a0c5e50f8a) (ReplayFast.packedGroup 6 0x1b7c7644033809200841d8803100a2245c01e803280fb01241d88033004201f40188051122e0ecc06586d302d63b7c01ec2bb007900c603e83b1006600840cf82d500620aec1cf4031876200cc0848031038237ec7ea8293051a39241358f870126278c812407d800a034410c80498092023c07f808f010e01f2047c005165206a4043c0d108ce00ca03ecbfd070230da034c73b08be08b202dc13d1e3500ce14583b3006638c40188dd50762016c739810b02dd016e40d828d052a3d840188dd503823c7c0198e311e02016c7b18d3312ba22d4c45822312c25d7a02dc2a71e1a457c7af82350e863f22019c1c1004203440ea803300b60a64a558f1a80b7070478f819f004203442d195770b3e1dcc1a8860f02f6059c047839a806700849928943052500c61d8829306fe00c40198e49033e008471b82f505d2388cb7c8e40807b00841cb4033807a04bc034802100661dcc3078167321d00ce01e828b00b600cc1f9406980d20a2c0cf8033007a016c2d14069807a016c019812d0bf1016e01096ec807b00cc018819f0042095401e8203155218644c6860f02ce0e7a01ec031006603dc711819f1c6e0bec73382550ee6183c72e81c11c7e00841cb834f00f900ce010990f03224f8401e80210066016c8a491b302d601440a385930f961fd42bf8457031d016e0188191033e008412a83970f9e016cb1e8e3723820514009816c80b70084b7c40338be20142018c021006201a412a80330516643c6bf805a8067021c0e0837f00d209540198031033e008406881d11e3e167c3b9860f02ce3d2c1cc808f869e49aa043c06904aa00c40108f0f00d200cc068803103aa0d441bf83f280d300c41bf819f00d20a2c08a4069806203440ea803306fe0c8a019c03300620084043825500d20e7a043c03106fe067c145858a806700c40198259058500ce018825900661d7c165403384b200c407180590066010423180868067070414a837f05021da43a080e322be09640cf802100663fcc7ba8ff51f5a3fbc7f586390d7a6124ac2895d044a23fc7ea95f3126a623c21d852f09d2273c0474033852a02bc2538fc7052a034405e869101261b0c01940bda0d20a9c7e040338c7200cc373895d12be23fc43e95f3017a030427280051a050a0612c80310595038e0e080e3251e0a8c1408ff505623eb2151c1c11d063abc1538e7c85030dfc12c803105961da43a08281055a41c2140c6c3055a3e9c31d97130f5d038e14a81c11fe641e41568eac8063038c1bf803104ea04dc780403181c600c414a81231d5a0ab483c95a5054a3f32071c03106fe02bc0e08ff3052a04dc34b403186fe02bc0e086dd01c6048c09d82bf050200c47ba8e831fde18ec4e487af10fe21a4c248ff52b4a3eb411482251fe23f5432384630cc23daa018c09306fe048c018887f10d20bbc1518d3285df39e415682a51f4e56947b8403186fe070405786dd01c604dc08480bd00623c02140c37f038202bc36e812301c604dc084828100660bbc70e80bd01263a0a177c1c1015e1b740718f1f10fe21a415186e8850307047f58ea3055a0a9483495a51f8101a64fa80688407093c101426397b600d461a41c187620a020c7c25b011105fe0e7801703a9059e01096cd00a103de0cf8e411c6e0bbc711406980420fc202dc03d0042020c045806900b659dc3e5805081a715d4335878880a3008433f80490be601442c983b107660a54465854b0f3a177c418817f1022034c3e78393084e1e6413140d38092008402885930766152c3ce816701a642641db85df07620a5441888111026200446583732ae60704002819f08121a9420a87bb07fa16048e283a71851034e02883b30a96034c010932505e241f42c9879d02ce01240c794fb2ae6012c2ef817f07620a54293867f07ca0c2c25f982901ee4d0c42e42f1804201442c983b30a961e740b38049031e53ec2ef817f2366232c29385f301f60f9418583931536098a0c7c0d12bc1034e028804907662a942ee85930a4e17cc010867f0a961e741d8817f127a204c3d88551030619c4335818e80a3012401080d1089a0704069805106e60e4c58b8b15163e156c29b405181a200840b580511d7a0754024844d033e2c5c58a86952a9e005c58840d3838201440108049089a05ac0cf80d32ff63b7a069c02101a60e5a0e0c2f10091014606880210092113458b8b15210a251492e8b1f033e12f49dd4049833e008406881cf009205ac2d9404988d20144024854b0765014606881cf033e01442a5840b0b45014606881cf1e02088c2c9852f033e00842378f4f2ae60daca234049804201240e088d700a111a606881cf0766164c0cf80210f3a177cab9951b22261a3a00ec02b0039050e0a1829084ef148c13b435981a20e4c154918706b10d8e2b5942485530e4c154434786c60d1a204c67f108e1a92197c393065d0d8e464836287e310243fb43cb881a00f412e43c5919255321a6c5d90c150d1e068953c865f144c3ca43298d9e1c3218bc34526da04f428884ff313d0bae068832f0cfe20fc1a2423d878a142211bc3cb171907c6183883283830934c7f4191804207c41d940d383220ec41d98295051a034c07b854b0b66067a069c0d307620a340e082bf076606443e7819f004217cc0c2891704c6113428b859f069a3d2a0c8c0d306e6))))) (q (q (q (ReplayFast.packedGroup 6 0x1402136c02104d9178e01089028b6700843bb45af804219da2d5c021253d16a601087e48b3f008446a459b80421d4a2c5c0210c2502c601080b08b0300843b7457980421e1a2bbc0210bed15ce01094f48ae300842f54563804215da224c0210891056e010815a85570084155455b804228922aac02112ad15360108946878700841e1431980420c622a0c0211bcd14de010978c8a670084424453180424232294c0212cb9149601089088a2f008478a451580422712289c021107d143e01088048a13008484344f38042626a274c021305913760108ccc898300846d044bf8042557225ec0211fbd12c6010918689570084a564477804238e2239c0211ed111be0108d8488d300846ae44678042356a232c0211f75115e0108834889b0084816442b80423932213c0211d2510560109038881700847ec440980423ce21ffc02110710ff6010883687e7008474a43eb804240fa1e7c0211c050f2e0109046878b008472a43bd80423a6a1d9c0211b050ec60108f72874300847c542a180420a821ccc0211df50e360108dda87030084767437f804236321b5c0211b390d9e010902a86cb0084774435b804236921aac0211ae90d4e010903a86a30084824434f80424052191c0211c9d0c6e0108e288617008473d430180423c1a17ac0211e550bc60108e9685df008473a42e980423862173c0211fc10ab60108e7e854700847d54293804238f2146c0211fc50a2e0108e5884d7008482542478042414a118c021201108a60108e9e842b008480d42079192074200fc021003e1bf4c3341fd88fe5eba0bbc02102ed07be0108daa83a3051400f41c3804255320bdc17b0fc506065868005077905560109030803f0084384895702aa00b4150883306aa42ac00f9813282a06ac066873b103601b40a481c31dda0624699895d116a060451f41c380423e943a18fa30ac61b220aac0210e120a8406698ce82970084c57414980424142036c0211fc9007e01087090542007c01080cf0e1207f4419401f80421c24150806d003e0d54419401f804207440e18149003e14b403685ed03fe00b4384829b0bea052c15080cd0e76072c0aa81190f8105560108709053600b415080cd0596033c063838f127e055441485950e41074601081c300da1c2414d82a1019a0f942aa81ca8387008438482a1019a070c036829b0296081a036c02112ae01b2089c371085600d466c406d8042052c00987090542031c06681d100da040c0ea81ee80db00842f0870905420334063814b0292074400f852d0be607fc18080210296007c0098153015e06ac1658837106620042e0877903aa07bca7d80dd2a120edc1f2800100da090c12a8259079615e43dd87d90e6e0f5c41484cb089a0dc426a95e907fe044c44191cd108231a434a8c628003008400041d180420744103c3e9074107f6731816882ab055433f87ea82ab1e7c16581ab02aa0db43ec882903fa0d9c1db8207000a29dc53594bd02dd081e51a8a1d297a26b20fec67d14e505560f082151051049623195711bd6634435c411580420f12080c7e7000a0f3416f401d8042055408a81250e8206247cb8e9f1c0a0b0c00e905102025fd4118901b04523efc12381fc82031af41618100803b008470280531f2e1d7c3b097f52096410c087801c82ab055409280211f7e5694adb805d251e07f43b5835306b6196c171415584d60084103811503123e5c74f81550ec2410c4e48e5908322d92135c26b051508a6010826b022a0a341148e7505623e4a146c0211d2e0ac4823428b80420a4a135c021022a1d7c2324115822a09ac151883d0e82062404982ad051a12bc01082071f2e4144c4d863b04521af4145988f209625944b18ee9116a24c4c2888f90dca414c173982d103619143f79106855b00845038f96851b008414642a380421d7c149c8cd1f2d09ae010812504d604941514115824a04540498293054700847df95bd00c6320cb41901905410a2e35e828a8533008470189871b7d0a56010863b311656246df429380423e5c103811500421d040c490510d7a561472c8283315d0456010812503121cbc3af876112c23e5c08a904b20863efc4ef8e05051b0b4c02c95f105410a2e32f8724850300847df426b92c23efa11ac0211f2d055601083ea824b049415e890f0042619c15e41258042055415e40b7ae0a17c409280b70042369c0168ae11cb205bc11a826b2be2016470281111e86410c15e8601036211da135c0212fd60af211ac021005a2b8472c82352dce381211ac02102220c6c82140b7804204940068e9f25e602dc0b7802d046902de0108099016d08d601082bd31f239640aa810b04963812092c0212e0a041474f86d9024a0014070880c84071d84c5941c1808e25f20d4c43b0749067e2209823302d064632281bc831f42ac061966924da43a20c4c021209d05ee01094d70bb61b3493483cf2cb905b60ea80bc82cf00846d341478042410a0a2c0212a79045601098671122055207fc0212ef503de0108f3c81c700846e840d1921e0142060c021106502e60108f95017102f60108f42812700841c6408f8042619a043c021175101f60108e0480a300840aa404980425faa01ec48114ad00ce0c48ddf00660d946ec4033846a28aa018c8d10e7100861d8828d00fa054c024819f004200c402889170066) (q (ReplayFast.packedGroup 6 0x9c0ad8047013a03ac06f888c81d7056c02380eb0c6604020adc0eb004e16e42df85b1033503ae24f86ef0eb61acc075888d0472052a075c6b30385037e16084ec804f009c0758115004e056c11c80de804f05ec46f802701d6124c079832503370ddc02441938f560302013c0eb02f619540ad874104720934471828b050201f41358189028e009c08886e082f703ac028415b82b61434161415b82b6223407582fb02f60c940b3c05102ce44820bdc35f03d208d20adc88d01d6070c07588c91075044e2a287b6820f1664a9f40eb893a127c07581070bd2044c446813310de021a0a2c1e12cf21fac6e641398af63732089c2c1020f127c016810714820f22083c49f008e0406865808e81d7127c075809301e7149c2e7889481d7127c247849d0b8e0d5419288df008e11bc86584c081b7183c25e40cb8f523452064c2c304fd0316238837a816716b42e083fc81533d7c7ac843f1e9d02463eb8185268501fe27d842f00fe1f5c075407f8b2201fc9e0404fa1560dea019c47f28460dea001c003161a00cc0018ba30152000c027800d00660dec0488ba1001a05842c285210baa201c93b87810612054c15c81ab131626544c88685124a24ac5cb84b7261e14d416e85d906e615642028b8302724f9419681c505b611e425184a52cbe07cc14e823f06a10246027858f0152000c006837b22c607240b780b32aa62e640488ba08167000c5cb40a98006013c03bc02d172d000e001800516160f841dd81548007000c01984c68007000c1be837b0f7e02a4478892b248a25ec0278077039206ac10780b70ece4db203bc00306fa1efc027897b00ed02a6c3b800280ef458c107404f86f611ec03382fb0432000c2c6868b00ee013c0cd407780660864002800306f6163403382fb070e11ec03b8c270202168203bc2190006019c17d837b0d1616341c383b921b64bd2033c07700ce06dc05e406780ce0af4160826103aa0f0a03bc47b02020552033c0010476086400187db00020dec033837d042a6294135868513ed019e3ed8005046e09ac12c86b8809f02cc86c9876806703cc019880f06f6455402786d30bbe0ed403381130ae601dc002800304d605140ad407785be098c0c982d10d0a4032027c0f30066206c03b80cb009e069c31b4077901e4554079803306f61f6c03b800501521a1411b86d517b60ee410540a98fb6019c135407781e61f6c0338033101e17c41bd82630d0a18dc2d58709015209847f84067901e12c4b60404f901e206c06580330326501c31b880f0be203142aa4033801a041c5d08067020e0d2c14d864b01e600342ed888f268a203c2f8837b04120724b14817b26ee5d548cb87e30de650c42b285690ada5df48e9873923b21ed433684890b8e06540dd803300ee0e7404c97411e6100ce8ec80db019207ec02782bb063e00cc17d4209820e03cc5cb81a7868a1552033c34b0536192c079916326da14dc33f81c905d6019a0a2c2d1046d041e079800d0006176c447837b04d61a140d540f381e619fc18340f3903603cc0658145032503ce26e810701e62ee401a93450202137431b820b1841041e33f851281e713742f340f189ce59d2048c44b0355015e03782fa800700141bd8879020e000c02b800f01221cac07980f100e2135c3b0814681e30bec00682110a8e086c1048c24812321e402b8003001a032c0028b1706f601c42e694071002616c1db84d72ada051c49d8945236a497440f877907de0dcc164405790f2003400184f501960dec1d3833510f1000e0838879001a22ac07d84af0212069c1d687310452000409795a505160a04048805701e2220443b80050cb2000a1d6c0fb27e6501c2e085c52d6a133c2bd813d037d0e9e2c48a8a820f041c43c40cb800a032c58d8335801a0eb2065c879000a032c58e8005274e2c2a065c33506f61624002856f098e0e9c1b980cb03561e7c2fe84e30fee1b7433a85fe874f203c1dc8005074e0dc43cf84570b923db22b7c005163a0516007860912ea05122a3c00f07c20e443e140c5815203140e8437b86f62e5228cc56f0b7635dc3148dae89a713c494385470ade36bc90190cc81631e7c1ca80b0860f176c183852880cf019c38487bd0a310fee16082fa84130824140437b800a2c3a17dcb05000a2d0a120c36505f6091a0f8c06f00f9056620a807d0882051a083c00d02d9003e007800d122e1802007c00f0f9619fc40487fd072e0af416082490482007406fc75b1192052a007c67f001e22940f8400f801e18f4002800d18ce003431e835f001e164c06f878b0ba20fecb7a40df801a2f42007c569001a19fc007810706f61cbc2e0985b09a6056405e400f8b2618f4322800f22aa501c8c683b7017a15dc06f8727178a039455f82bf0cb31acc0a24645801a180231ec35f0b2605ac9dd83648c774d2c39587270f5118de61680350bcd0d5609983548c6704cc05e40e7a5a6138c07344f58e6a13d40028c4518ae135c5ed40318682237c01841e383be078c0e84629a406133230cc61730a90acec7c80508043008415941f1804207c2309c0211461183e01086588c0300847374401804210022fec02114b517ee01088a885c7008417143d180420f422fcc0212ab517de0109752842700841094175804205d21d1c021074517ae01088968bcb00844a945018042) (ReplayFast.packedGroup 6 0xe940f981f103ca54ac09c84bd096607bc18b84f483df03d426741e583e607bc11c8249000207941f58445079507960d59729024e61d40f281dd001a117a0f2c68503ca15c20aec06d000e1c4420d84950c9a260c46480d702ba07ce13683cf040209342bc81aa82bb01b40038711081e0dec20d849b092a193438689830e1625ac0f488c901ae07c40f9952b02b907ce0f782050472634400097290356077409386850796119415882f083e30dec446861903df12f422286fe80db001c06b864d00da2254211841d0012012c24a849b091a23f40aec37b097a0744136844512d6241c4c186ff1ed61bac1168a6707a207bc0ae82a304ea11da0aec2a705260e04088816f02ba18fc14687ed211e00020f7c6c9076101b6003806d092a1c440a58141068904e6234837f04ea11ba036c0070272126c03641e9800e0d120f2c2b108c904e60038711029601b69ba8000800f035c3b380270eca51c4003806d2802070a003c7670eca001c135828b03de051c03e844502220dec0b783630b220b0409c847481af127c1d781e501ae1d9c3b28a4281af1c4448e88c7118a052c0a080d683cb109429383af093e011c3268575086610c4228842f089e079438888c502961ec449441e5aaaa001c10e8229028e01f4160810f02dd070620985e6837b342c0028c548337180c176406782fe019c0e7414b8bb600020a0d83b000104162f0886f07fd038e28285a906f502d694b80e2812b0c741fc40078052001c1bd826b00fa11140a3402ba6da5002014c26b00fa08bc1404007887604043a0800702120afc160888d04d608d403e802b0501001e00382c302de09ac03e8281028e0444145828f033608d44ef8188800f04043a082bd004e001c1bd910300520024023809511fa070a04ac189137a166c2a08445037900a688194430125001e08082bd004e05bc00e80290382156c90180072936164420b8105305213bc0da8095016a1d6c0a540b5854209243624007816a001c004810300ae075205ad40123e6024a036c54323e500a60b7807d028e043c114401d836e0fec00e816f04d601f41408147021e04442228055017a08a41459203013605540f288bf118221cc4978029134a0d940c48943052d00761fd80b5036e0dcc3b3876104d601f414081890292015432e801d057a09740648321054e253c4aa806d117a21ccad08029066e0d94118830f1125032621d85a9004e440a00ec1890c62197403e835b0e820b0c0648447087a07a411a801d119e3f24250837d067a32bc0a08cb683d309fc153806c81930b0c19082a712a201b4459828301920a5411a402b8c6a00ac16b40b587f602d205bc2f10886109a05ac16f005a0bec15e98f900fa0a2c08880b5016e1d9c3ad961f2f1102d6016805702de02d462482b70872314a0dec299071906de0db82808377049c05e41b78ebe05241588229017a480c1578154834f0f8c852840c833b06743a7419b85860a5a080c471020105ee389838482b7008c0fc842c82b30a44253415784e20a82090c42f06f5047644e833f04ce604208dc59506f5037e9ba837a81b30eec1e68cd0813b32440028bf681171aa49a587cb0b323c7431d87a3050e187c42b4089b04a000a03bcc4f000a341202fcc5b000a344202bc05702de036415f405780ee0dec02b875f31d5015e04e8089005a015cb61807706f6165421784fd08da525c328805e80ef10ec084805701160af4044809d0662014202bc057023a01da02bc4fd26da022404e82a109fa00b402b9419008e10bc1d54057ad620dec03e80d9057e0af402b816e81b3022404e8092811313f401680df0bae500408d837b0112036409082bd02de07c417d41218586093401040d981be16b4044811b06f600b42eb940109fa03640938121099d0366044811b06f600b406f85d7280213f406c81218ebe0082044c0df0b5a13f409084cd086e0222090c059011300fc08d824b0111046e01680df0bae50042d684fd085e1654781875f08d90406010837a81bf037c27e802d24be0dec8818101051e0cc40978020820300b492f910306f600dc06f84fd013a5c142f6810106ee17e4305811b0586092c010411bac5204dc1f495a907d90406016925f2206037c27e82bf057a0dec045802081bf13f49cf925f01be093432486b708d6199426840eba736133206fc0df24be13f4126860b0aae0be403e40df89fa049c305409d81d60274080875709fa037a080c09d0eae13f42d684cb086e176c06c98eb07064db4090811b277a094c12d81010479046e27e809d0eae0e0c06c812131d6022a080c6ab04b6094c87082e281d713f404e875701b263ac1c186430c0a15a439480eb00b204840458c7f277a1a6c129823d037a0b8a075c4fd013a1d5c06fd8eb06f600b49b696cf02b1027627e802d013a58fc1bd936d2d9e008206cc60d0c1615a48a7409d81be027401d84fd005a1bec198812d0c1a03642b4848681bf13f401680df02021bec9b6949701d504064ed875b09fa0e0c86f81c281bf13f43ad81230705027627e809d023604b430681570c15027627e936d005a525cc66405f89fa4db4016876b013a195ca4b80df054204bcc7c82bd00bd037e06f809301d70af404540df857e0b0443388b6813b13f49b6802d2746010427b90b3024254c402c82a10c4e34f427583a8804f))) (q (ReplayFast.packedGroup 6 0x1c4a02fc1d30179016e3ce82cc807b17b42da85b70b7217bc0e68406806f005c148824b00632854060402183aa3d6200fc0af2caa070200bc031003a0b0c03e8031003a005c045801f11b2008200fc01f31f2036a018c345006e00c400b803d016e17e201ec0370062016a01bc03713b6001a01bc031002e070c27c814680632364045802191920ff200bc017004200c4016834480630084064837b002e05bc26d84e709ca022c5ed86fd004e42a40de402181920dec00b816f01c603241bd801702de136c273807700ae008200bc017003a03241bd84d50356136405780212c3a001cb1481dd026e0672010c5d31a01005e00e84d5002e172c01b8021116e00c404285410a0206aa018c4d5002e172c01081050192022c01884a7007a24da010c03709aa005c064837b03a2017c1258021026616740648031018100860e8837b0116008441d803107fd017e0e8888d0efe040201bc4d5002e172c01b81d1049a2a9c1394037811621bc1fe40178e06078c00e80c909aa022c00b87b1006e04cc08f860b03fa13d201bc01709aa62dc00e820713b6035a00bc075002e170c04280c909aa449c1038031912a1eac46f401780ea078c26a80170bde270ca94847f0a5a00dc4298087224d005e00e80c900ea1bc40f184d509ea17b4b0e919f29ae0e2c02f936d0ad215ac2b681370906005c0739367123e226487380310dee0b141b6815102b6049c0354017803a032427a84d52c3a005a03ac08b08ad017ea0d8490802f03241bd801d0356136402f81dd0d0a1b7426a808b00ea039c00b809d0e3a0f7c3a640e791fa0742064c0c9003a0b140408006819309e426a834505861bf401386ad152a129c238848312cd021e4128166804b0424161808704960092024c4e100920014680408b8b5a17842ed808b09aa032400e81ab038202bc9d49213085e049c091819d058a63240ee40c98bbe17840649401011613542ed816f01c60dec161824b049a11c2071c4e50bcd032604585db0bc216b407180c901ce04cc0e190df003a06ac0e093a9015d039ec7c811481c7022c26a85db0bc216b406480e3003a06ac0e080af28464ea41c4894d024612fc23840e382de63e40e190df058d032604585db0bc216b415984d5003a06ac0e080af28464ea4b2a811f0b3502be07385e68117022c05780c900a2051c003813b04960b0a064c147000e1d9c09d8344816f04cc360408b85161784c7c80070262051a042c12f000d01f61258006805f09f458e402980520c54017403f80b200fc855808480e70d24ad4406d848208d2033c01d02d90156007808b000501262708c48808f133c4ff84850f5213aa014cbf1000a322200ec2bf000e04dc05e4007803a001c0148101026a0d1407198f8805300a41618245036e0d12014c633003b007402a806d05de01cc1d897a1003a001c0368049008e040432183b308de00a40b9404980da0074039804900fa0154177810b00ce05ba036c06d00e72324023406d80520324024807d00aa0074200810b02de09d4003840b0c8234c40cf84bd00cf04f4c834055808e437c0248029003a0d140939906809301241748029068a049c18d404980520124029c109068901260b7804900fa001c215804700520404191844106f6190c06e846708d20b140b986af08ee063415883c4808f00a403e8007003a34c40c4804700da04044de88f70882241443a80b700aa019c2f28053019201ca02ad15f058a0d1423b82230212015403940b7831223dc4828875088209ec08880b70bca457c16284730446294a05bc6390192067a036c01d005201b41a24049827a0c6a023c42b04f60e82014c01d00a2001c023401d800e00a400e80478ece1d94080401d851601f400e8029008e050c003810100920d1409580b68093193c1bd83450256141c18595ed0a3e0ab415383bc808f01f4014864f003a001c085816f008e03d4080813d00920dec283851f06020ac415282e6809301240b740f5828600a2023c8c9005300a402380008193088c16240478052001c023810101920dec2888344819300a402383450093001c080813d016900a6003804702021d840c4801d00fa00a4064841504d605246708320808f012400e8649049a0b0c438828102920ac40dd8228803b08e488082c3003a016c00388bb0201007611c8007058a22ec3b3810080371d940a14007808e006c161800701ea014411182390492007207ac01b0689019e087811105d1011e00d8047004e0d12023c01b31f1007600e82148037001c03380270582223407a80470036023a07ac06705822234003805080cf001c0d58067008e04d409980010e2605ec07a86472c6a123c41140f58312142420c85b30e92178a033c00700a2001c0c481ab0dc6019c0cd80d7800242ac431889480db04f42c14067868e0002003c0f50c9a001c033878f0272232403680d70356050402584170a960dec37581dd0d0a1bfa0a0c00703d2019c09c814b0282510a07ac1390c9a001c03388c5123a1ec42a64067800e04e40f488c900da035c3268495081e106c0e886f106f608041028249049a1eac0d5815d0a7a058c16681dd0d0a0d4c07a93cb00cd03d60ef813f02f603d427a415d86f6152cbab81dd00ce536a09cc1e9119201b400380d70c9a1c444b5870b0c3a260c3868495081e106c365837b02ba) (q (ReplayFast.packedGroup 6 0xd400185d904f100d603b821e8007087c02b8003001a06acb14816f006e00d401f837b09ce06141c887cf2c76165c03a85f30106071c02383b7245e146426180851f3a133a042c5c1090a09da041c21f0c1601d407e808301561b5c39e925a808f06ac1bd84e7030a0e443e7963b0be6071c1db851909863e741c884cf008e1704242852301961ea43e88269030e3842041c21f00ae000c0d5962902de00dc01f837b09ce1f3c2cb81850be606e415584c906d615fa01fc1850655000e01b821f2c520a7c2ec84f101061f5c33c800307c202042ca90b127fe024408e803f0e6614ac97e81770821020e10f829f03ba015c0d590ab09e258a40b7805706f6063c0784081830a1f5c33c80030b2a10bcb1f96b10122401c323852b0f7a4f7a03dc68504d501d610f85b100ea182c03bc4f104f101d610f8075000600140d983d5034501d62e185b104ca58ba01ac21f006e01d401a8185000a046400687d7268a000c0ee965b0976335c0b587b3083d01d60028b9900ab01540b88055006a1802039c67f06b10156257800500ea01540d5820d0e7601cc03b810901ca0c4203bc27900ea01540d584af000a083439d816f0a1601da03cc61100f237841158f8280f308941134077a15641c426c837a80e709e4039937702dd01ce03a81ab006e09e4855837b0896062c0ee86750d120aa417d405580ea06ac25785ed00ea09e42ec871f006e1f5c02a8185000602240e28595267205bc27080e506d60fac1f981b12f2901560028b2901de00340ee8279009200bc03a880707a61ac41bd81ad0332229c35f8160801f000c02a87cb001e1664179403780e600dc0d58075805a09e2039c03700d7019c0d5405d857a06aa01bc05d07c60174a6281a3006d017e2aa827880bb00dc1e0805d02de017c017806b215609e2035c5f5000a0dec00184e700d647c438e83db297a26840ee896d29260bec4ea80b1023101ae00182b480bf00dc3a0805f00d6000c0068161033209e2035c27900be00dc3a0800500d607740b0858f2156554c08b8ba480d700dc2cb85f50ef6017c02e816f078200141078ba513aa0d7ca9087a502ca47c40b19569134224543768b9909e221941f281ec80bf01740b7803707821d04002805f03ba00342cb806b06f609e42ec93390a062e944ea91f113422454444896d09722e6485893ff01fa03740da81b124da03a412f82fb26861abc29687f880d709e402e816f006e017c0ee852f078201ac3bc85d909ce17d4006877b000a2e941af87c523e21c7424b880313421a24442891512da0bec0fa86ed0ea20e5419984eb17321b74ba5853880d7161401b805f03ba00342ea805d02de0f040028ba523e2200c4ce89a10d2646d448a8535103a1bb420286dd262e2e6202fc78107820bfc2c387bf0fb6175402e874106be0f34999834505b20da44ca82cf06e60264492830c80bb00dc9bb829e806f087c13c83c106ea0f6401b805d02be609c0b8405d809200bc53d805d03ba012401785d52f5a054c496405d800a4c84875893912962e7202dc7790f0200bc00b81ea8093005c2aa403d8e82000201bc37507820f7415a40318a060dea011c0231b8204346e44023821e044470d401f9d42396c0858e088023013432a94012ac6004404a824922250046a00865503be143c00b82910062005c14894012206013432a956301e6004400f87ff0181007e00b82bb057a093411c81f504fe0a3c14881df003d008622f81aa803f164400b851707fa14a405985630b6e007cb69817908520f940a8831901b2407a00fc591229a10c42be867304061cec056963f0fd607541f286d0802301042fb801f0042004402d8deb003a04dc0d580c105f61e741cf81dd12e65a02010c01105f6016c01b8deb26b601748d9854b073e17aa008c017003e010401b805f057a177c008845d007a01ec2298461048609540b7805b00420a8405095310b8206ac2668049028d00862ef803d0a4e19fc055806b0ffe008401182710e7a0f1c0ca814f102601cc0e581a700ea3d12010c79702de02949af84cd042601249b6802080d7177c293845b241e4c941e34011803e00dc0208421319a004430b815680bf005c15d405b808217dc0c9801f806e37ac02080170e0a1a8ca2799092ac6164422e845300be016c00f806b0c0e27a47ac406ba6da075200fc01f10d602041ce87ab0b22005c0ba401fa24616443d583250a4e005c3518d1531b60e3c1ab81dd05f601ac03c81ab0d0e01dc317878d0e4201e469e801f1ea101de1c782fb03ba06ac34380790c4a34f403b8305033901de0d58079052e623c69e852521aa41b485781c080d7005c3c28083002a1f4a02dd44f3212164402f87ab08060c94229845d0a4e010400b87052ac61a8c37980371bd619fc1f3805b03ba01ac3e9835d2272085c0c28361003e01dc0e58f571ea21f747974077810204dc77982fa803f01d40d5813721aa007a03ac1cb0c0e27a2035c7ab0891017ec84845308ba010400b87052ac6513c37980371bd619fc035879d07ae01dc02f84290429017e2c885270e4201d402f40778f3a643a035c59100ee01ac04083f1073d01ae33f801700d61644907867f002e1a8c38286f307360e5c040803d035e060a03bc5912a363ea41af4075810225cc10a406b8fa61a8c01e913922ba1faa02fc05f0396) (ReplayFast.packedGroup 6 0x17e08c804880af005c07e4049801604ba01ac00b2c3a053c097400b802e00d4024800b0512015a005c00b00be02944088131006a027400b80730a8a01aa02fc00b026200d42f0879d2976029c05285bd0b6e0f1a005c00b000613a41b840498006017c1b88131006a002c2f0809d002e029c05285bd0b6e13a402481a91422031c1e34049809202944088131006a027400b8073010e01ae1418a108093000c098800b0f3a012402f837102d63b241c9885f07ca3baa02fc01704fe00d604e80c103a200d4b498057a226032201ac1d10ca6015c01a801703ee025404e805e80af000c0e8852700ae159c2b5856d0b1e164c1b882d500d6115403d8251022e0bd2035c00300ae04c41b8859305aa163c01a81d1013204a417d806b069d0266001859305aa163c0e8807b022e0bd4127858f0a7602d403d4057813a030400181d1013a17840a5966300f61e7401a837103ba0b5402b854913760924126890d035501ee00b80e880af000c04e85e102965fe41b8879d05aa4c948d981dd006a0744b3180570a8a01ec0d58685013228440be8249049a040c7478df70216391a04cc2e103a101ee016814e80af092c0e8403583a2027401a8057010e333c02fc2e101b100d604e80c1006a011c33f81d10ca60d043d880a4806b07442f0809d0cfe029406080b31026204432980bf0f6a598c42380ec8017178404e867f026200d405285730b162524409800b0246017c0e890e72cc6011c197405f826225240a680a5102617842b980350ee6027433f805f00e61f3c2998055200d01ce04e80b3002e1ed425f82831395017e00b809d006a017c14180d880cf19fc0a687eb2af500d605380b1026201cc04e80170cfe02942de8813303225240a6803501b2033403381ab0132130c3ca819100f6077201ac003002e02941b88131129205340058019303216dc2de80b100e619fc32880950aa200d43ce81dd05aa035c0d580990d0a03a41cf902481af17844dd83c703a102c609880730212159c2b28773014e035c4a4801902a2194c0584151813a005c3da853b01b203340a7c1170179042604e80170fda1e743cd89490026002c04a80d9019a042405ac117016901ae344806a816309c40e84073813a030401681ab006217b42f0809d0cfe01cc2c780b10f4e162c4a495e5029e0534245977703ba154403d4073806201cc328809500162522039c5e1013a0544873857301b201ccb4941518bda17840a88481102615720a8c7730b4e07420a5d52d264e0a8207ec283051e074206ac865023d027e3a081188137181c7ac84e70235008e2d685c107fd007e011801e807700ec04d82d301aa11fc3968027064d023e27281bc80fb01540454045813e03f419d8499008a045403e808e813f03f419d809f022d03463a08052813f00b42ec81ab01be139c0a34045813e03f4068804506dd034613780d08287198435a414184b20462097c12f0b82029209fc6b50cca19849c1413d8122558405080e88277000c189412583b6049209cc003030104de00187e68107020c0d541358c9a02ba06fc03101bd047e23f811e826700b40d54131813a0302097c017019a02aa096c387042904ae3288094824f011c090c1210115048e02b80870a91047e09084cc82130424c7b40998212026206ac10901a9040e0848102823b0424a13411982120b2a08bc10903a9045608482c2822304fc0b74085810a05ba066c0cd02dd043e286816e821b142c0b74105827a05ba07ec13302dd03ee093816e81f304dc0b740f5827605ba077c1c902dd03a615d816e81cf03e40b740e581f605ba071c12d02dd0376091816e803b00740b740db8bb2134a007c7f1001d03662f0861281af18ac0ff4073802e01ca065c0170651032600b83a2816f005c1bc40b18a2a11f2057c017130502ae04e9556814f005c2d740a5813a16aa050c01712d5027600b8708813310ec28e40958876108a048c43b0d71022e23a837a811311b41bd4087881e0dea042c50706f5020e354837a80ff1a841bd40778d320dea03ac69d06f501c6231837a80bf11641bd40578b220dea02ac43106f5011e2cc837a807f01c45cc403791362e9201ac1e303490016ace937a800700140018600800b00d400183e9000a569c0aa403580aa00145cc803500ae06aa01ac055000a2e6400681dd006a00bc40385d50e82000c002803f0cea00dc0b087810b0e0c24594930f13160f4c05340378006017c0e5803f001a00d401785d50e8200dc023877922b2054c99888a3132e5dfc03a819910d601fa03ac2bb0d71011e001805f039600fc33a800d03ba00d40178047006d017e0068035005e017c25d858f2dde09e202fc1dd0006001403b403f801a077401a802f0e82000c002805f00ea00fc0b080778f022ca43ac84c502dd00fe2eb87132c5e13fc1bd8685007d01d60ee88070baa072c12387810976175c8ac81532662228c4cb88210dba04ccb8a827880bf00340ee8035005e17543a08003000a1de49998995124a017c0b085870a6a2ca420284c502de13fc3ac81370201017e00681dd0006175c02f86870d0a0bec1bd842f0cde58ba02fc00d03ba00d40178003006e00fc023c67f008e01fc1bd4047a666262c87588070baa000c002858d261e15842a98b28807f072c07b4035802e017a001c055000600145cc4003843e)))) (q (q (ReplayFast.packedGroup 6 0x3a417d95a30bf5002602580592a5e03ec0fe978508fe00d40278095001201342cd801080b303ec0fe978508fe00d400e864d015e002c008c0e90021015623f85d9069a03ec075404f809e03e405e404f809e01aa029c00b02b100de31691d30cc202349c78037094d012e06680bd01c6001a024c7f3233d011e298823c806f002c1504035886e039c266402d8c8e04940388deb00321ad2015c81900a900a60518013032a025a012c02100f1004617d821d0bf5000607a8000801f0164081400b8caa0134007800b005e00440128029017600b408684f10356011c01f844b18fa077448a800d1342248401b4029804a00440188278804b004432a804d0086467c0154011801e444c0a780e88017002c008400f84f207d4026865501e61014007804300965a1c0298095070a00c401280290092017c17d402983ea0e7401883031c6a00b40d5832503be0bec51e81dd006a0614343921b041e011c01f886d09c200dc02d906a804b003c32a804d03ea010c0258053012a00c4016800d0722009402482fb008e00a4c71803680bf00b40d581dd02721a1c9e5802f00be5b441a1885a8097003c0378655009a010c02580312795012e007806f010e00b40d581f505f600bc403804b03ba04e434384b7041d017e0ee802f1736017c19c404b801e00b40d58047001a201c01b83bf00965182037c00f005a195402681f5012a01bc25a809080df003c01681ab03ea0bec344806f023a5a22037c00f005a06ac0fa82fb0d12033408682910b4a01b61a9806789b200fa024c10d01de05ea007c14f017a03ec00780bd039e05fc0fa82fb0092284c0ee81390d16019c81292f30739019e2b6856b029e07d4192801d00cd012632a804d001e025405e817f03ea0bec02980490f961f540ee81390c461a2c1a74049817a073c0a780cd0092120c0cb827f0159012605e814f019a012414881051185012602680bd039e077c40c804d01e607d4192800f0caa02542ee80bd029e033400e8291020a06ac033952f2f2a1422007c14f010a021c05e81cf02fe07d417d804d001e07749ec813905f603340ef801d052209fc07d80470356230cbce8687095a0edc1f083f511e224ac97a96bd00b60122007c14f017a073c0bf81df001e03e4000406b803a0002033c04d01e60682030c12d1739014e71a9687242100ee0218604804b0f94119803b004a093408c403b83560f94119873b06ce139c0298119051e092c124824d03ea00ec0938428804b06ac0308067004a416a033c747089901860d5905d20c2014c148874920c9000e001851a80bf000c3ae404b80060fda024c0031845011e0018b0c807737d4346901c804b014c14840198c421854005803b0f6e1774a1985930f9a006434f97f7004a06ac33f804501d2012499380c70096157c02f8047010e0222023c4e7008d017e30f86150bde07f40c1805580c2025a025c66b0a11012600c800b004a06ac02280e90c42185401d87b70bba50cc34f97f70cfe230c25384a92a5e106c043848309ce011c0698508808f000c2c987cd0cfe157cacf80e107e500ee01d84a7001600940d58045019e011c00c86151476012412a81008093000c1b88fa90eda5bc2023c0030c42006433f861f0fa201fc01d84a7004a06ac0058371005e01140ee8783019a139c839403b8006006401281ab0c42187c005867f007601fc3e8804706e200bc02281dd0f06095c07484e705ee408a023c03b049a006201dc003003200940d5861f0c2a002c01d88df06e200bc0238249049603a4166807d09ce0774342878320d5011e01781ab142607743c1814720ee1d2483d40438236163c04a403b8006002c1b8806d2a32017a00cc003004a06ac02184a722260dc417d803b00320124025870f0d120154023808b023203e42d1404b8016010c25391130542188430f86150f6e177403584a88093010c25386210c2a002c0898043094e012c01d8615020e00643e687f48033000c01d83710086129c88986150cfe01d40248019009606a40838095105e177425485b529621fac1cb85808093000c332803b0f9a0dc402184a72226188430a800b009212a42da848300da1edc3f7841b109a019c76440498c42185400585dd00e500ee005803a808700940d5800b0086011607f802e8087033401281188077000c0178371286607743c18246804b00b4b97801d004a01ec03b402586be188430a800b009201bc51d802500e6188430a800b0bba153a012c615009228ec037861f126e0074310867f0132177425185b50906010c003804500760092021c0430c2a28ec00e835f00160af417d914b014a023c08040a58a4e3ea4a19853f0f9a05142f540998c42185400587b7009201bc00e8101011e0bf405c408f811e095408e408f80aa02240628047321d01be037816b003a00b4b97808700f7008c0a3406f804e0af417d801d2e5e00b4005807b010e008c037811d1c2101ee4dd835f0c421854039c7b700d90126024876a8033129c00c848325a24542024c4a713760a841af86210016012402fc6210c2a13a408984aa80934d7c39e402389b6023a005c0230bc2002c00b80570b3d00d69be80d48047017c024803503ba06ac00585e1013a015c055934f0902008c03983410e721422039c0b701e2021a02fc00b00be015c12680ab03a21204035c48304e1) (q (ReplayFast.packedGroup 5 0xc0009317002a18543128435008600a49c186070a5a19a42af8a3c802b00bc00a852d0cfe00a200ac01b052e00bc98b81330bda031c0088003000200940148015012e0d340d88a0100421422014c5d90036033c001800110ca28f43054025805e000400d8297262e17b40148a01004a008609985d90022000c0008021004f00340ee80f101bd0096061802e804700bc09985ed00360a5c06380cf000600040f093491352018c0eb802b262e025c29681951402008c11080810042030a011c5ed0c2a010c338401b80020454008800301a20094080824b048604cc00880030002045c1808409073202a401c80f6802300040a780090036004400185d9009200b406f401d947a026a00dc2570023006c0088003000200f40a385d909ce037a00dc011004e0002008c13300060004008801b006e024c02e82fb003a0774030803509ca137c019812d173100760418035026600dc008809300ba0bec00d8001004600748af84f2806f000c0008aa7049a045402940358006051a018c0030bc2027402b80b309510026099802e8007000c0ee802f026600c427880090001000e017813309e200340019591029100be0a78000805b1d0404840278e820502012c027035500863a089f2800b1d04002401da8e606aa00dc75f0355005e3a0873680231d940d54009889600fa003c68102750006003810f021a0002003c04b009e00740d580090022001c00d8643002e009427184d9037a003401080cb00d1009600e81ab0022027401780070c86006c33a86dd0012013c025875512d225c448891ff2a4600940748037050a1ad43338021037a1c7c70781d88043001c0088643003a013c07486b50cce0bec0258009006e005c00d85d9001a0124305802101f201e2012c0cb0979005e321801d0279001e004801d0356013c033801100120074027801701d20284003939901ba090c754401783560bec34483528023013c00e80090022005c0d582fb0d1201b200bc01d035603a400b8044802300440748259000d004602584a70c8e002400e804f058a0bec04881430d6a014c00c8667064a00b4035800d00920092004c01d009e012c004801104b204fc3218647094d0046004801d009e012c00884a72a5e191c04a813f009a01440744011801200740278643002204fa004c0090202012c23f8009094a16c402a80f901ba13342bd81bf0c01002623f8035009e0024020804701d21c8a023c05901ba5e14020801d009e012c1628255008e04d4a9740478256011a02cc00b04962232008c00701d1002602580090222039402a8600801317bc02580fb00b220ec46180090caa059cbc2847f006a) (ReplayFast.packedGroup 3 0x169437a8017001a0044001800100420774009834d010204dc00a80f1023d005623f85d90022000c00084c903624b9c01180da800b00bc2ec8003000a4e7400d8003005e04cc14b80110a12003c017401382661764001801d0001003e09985d90022000c00080272b21001601781330bb2006c14b80c70022000c0008015001e567caaa8013069a01940d88019000a15941b5802389ce022a00cc00300221422009c01b052e000c00c8625002a008c01781330bb20a3c06380cf002200c4000809f001e5554015825d002601941c78395004a5ec430240258c4219a4868816927720b9200ac02f0bb2006c14b80c7019e))) (q (ReplayFast.packedGroup 2 0x10400d87070075001e00185d9001a07f43059203003600142d280110006176423f84a50016003433680130002139c142873303ce08cc00340138022000c08d8120800f006c00180050bb211fc252800b0022000400f80070992046c0454007800a0044001800109ce416472d8fe7000e3e62006c01b000a) (q (ReplayFast.packedGroup 1 0x88c003802f0bb2037c00084e7000a006c00880030c36397c8368053050a1a047cf813b1fdd001e00080bd022e003c2ec80050b4a001c001847f094a) (ReplayFast.packedGroup 0 0x9e40048001013e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37113 : (runProg 6 (evenMask 217) (s37113,get4 s37113 0) p37113).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2071 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2220 := (m.upC 42 0 [46, 58] (by decide))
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
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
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
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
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
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6293 := (m.poolC false [17, 18] [40] 0 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6369 := (m.poolC false [18, 30] [40] 0 0 (by decide))
  have Z6399 := (m.poolC false [18, 63] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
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
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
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
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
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
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h12 h16 h23 h29 h30 h38 h64 h76 h78 h87 h88 h93 h96 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s37113 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3105,(R (R Z7696 u64 64) u128 128),(R u1 Z3 1)⟩,⟨Z932,(R (R Z4110 u12 12) u76 76),Z932,Z932⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5078 u78 78) u96 96),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2476,(R Z6851 u30 30),Z2476,Z2476⟩⟩,⟨⟨Z186,Z3384,Z186,Z186⟩,⟨(R u88 Z1123 88),Z4612,(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨(R u109 Z1924 109),Z5218,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2640,Z7101,Z2640,Z2640⟩⟩,⟨⟨(R Z347 u87 87),Z3637,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1334,Z4902,Z1334,Z1334⟩,⟨Z2085,(R (R Z5761 u38 38) u96 96),Z2085,Z2085⟩,⟨Z2776,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2776,Z2776⟩⟩,⟨⟨(R u107 Z554 107),Z3862,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1424,(R (R Z4990 u12 12) u76 76),Z1424,Z1424⟩,⟨Z2242,Z6293,Z2242,Z2242⟩,⟨Z2958,Z7448,Z2958,Z2958⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3182 u30 30) u64 64),(R (R Z7753 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R Z988 u87 87),(R (R Z4158 u38 38) u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1780,(R (R Z5130 u38 38) u78 78),Z1780,Z1780⟩,⟨(R u113 Z2512 113),Z6910,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3456,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1146,Z4704,Z1146,Z1146⟩,⟨Z1989,Z5306,Z1989,Z1989⟩,⟨Z2664,Z7146,Z2664,Z2664⟩⟩,⟨⟨Z384,Z3710,Z384,Z384⟩,⟨Z1350,(R (R Z4921 u12 12) u76 76),Z1350,Z1350⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5781 u96 96),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u23 Z2802 23),(R Z7343 u16 16),(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z3884,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u29 Z1477 29),(R (R (R Z5018 u12 12) u76 76) u96 96),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2301 45),(R Z6588 u30 30),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2986,Z7480,Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3234 u64 64),(R Z7785 u30 30),(R u65 Z65 65)⟩,⟨(R u88 Z1020 88),Z4226,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1850,(R Z5159 u78 78),Z1850,Z1850⟩,⟨(R u49 Z2532 49),(R (R Z6991 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z272 u38 38),Z3506,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u88 Z1246 88),(R (R Z4746 u12 12) u76 76),(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨Z2032,Z5478,Z2032,Z2032⟩,⟨(R u49 Z2687 49),Z7192,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z406,Z3762,Z406,Z406⟩,⟨Z1374,(R (R Z4940 u12 12) u76 76),Z1374,Z1374⟩,⟨Z2199,Z5839,Z2199,Z2199⟩,⟨Z2840,(R (R Z7367 u16 16) u30 30),Z2840,Z2840⟩⟩,⟨⟨Z773,(R (R Z4060 u12 12) u76 76),Z773,Z773⟩,⟨(R u23 Z1577 23),(R (R (R Z5034 u12 12) u38 38) u76 76),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u109 Z2325 109),Z6723,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u43 Z3011 43),(R (R Z7551 u64 64) u128 128),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3324,Z7809,(R u65 Z125 65)⟩,⟨(R u29 (R u23 Z1044 23) 29),Z4489,(R u29 (R u23 Z1044 23) 29),(R u29 (R u23 Z1044 23) 29)⟩,⟨Z1878,(R Z5181 u78 78),Z1878,Z1878⟩,⟨(R u113 Z2602 113),(R (R Z7030 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u23 Z308 23),Z3589,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1304,Z4812,Z1304,Z1304⟩,⟨Z2059,Z5619,Z2059,Z2059⟩,⟨Z2745,(R Z7257 u30 30),Z2745,Z2745⟩⟩,⟨⟨(R Z483 u12 12),Z3817,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1400,(R (R Z4960 u12 12) u76 76),Z1400,Z1400⟩,⟨(R u43 Z2224 43),(R Z6134 u30 30),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u88 Z2876 88),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4088 u12 12) u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1617,(R (R Z5050 u12 12) u76 76),Z1617,Z1617⟩,⟨(R u109 Z2363 109),Z6790,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3074 u64 64),(R Z7602 u30 30),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u45 (R u29 Z3121 29) 45),(R (R (R Z7704 u30 30) u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u23 Z941 23),(R (R Z4114 u12 12) u76 76),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R Z1754 u38 38),(R Z5083 u78 78),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R Z2484 u128 128),Z6857,(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨(R Z191 u76 76),Z3395,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1127,(R Z4636 u38 38),Z1127,Z1127⟩,⟨Z1939,(R Z5248 u96 96),Z1939,Z1939⟩,⟨Z2647,Z7122,Z2647,Z2647⟩⟩,⟨⟨Z353,Z3656,Z353,Z353⟩,⟨Z1338,(R (R (R Z4908 u12 12) u76 76) u78 78),Z1338,Z1338⟩,⟨Z2089,(R Z5768 u96 96),Z2089,Z2089⟩,⟨Z2780,(R Z7315 u16 16),Z2780,Z2780⟩⟩,⟨⟨(R Z559 u76 76),Z3868,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R Z1437 u12 12),(R (R Z4996 u12 12) u76 76),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u43 Z2247 43),Z6369,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2963,(R Z7453 u30 30),Z2963,Z2963⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3193,(R (R Z7768 u64 64) u128 128),(R u1 Z37 1)⟩,⟨Z993,(R Z4170 u78 78),Z993,Z993⟩,⟨(R u43 Z1789 43),(R Z5137 u78 78),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2516 113),(R (R Z6923 u16 16) u30 30),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3463,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u23 Z1162 23),Z4724,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1993,(R Z5373 u96 96),Z1993,Z1993⟩,⟨Z2671,(R (R Z7162 u64 64) u128 128),Z2671,Z2671⟩⟩,⟨⟨Z388,Z3716,Z388,Z388⟩,⟨Z1354,(R (R (R Z4927 u12 12) u76 76) u96 96),Z1354,Z1354⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5785 u96 96),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2816,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2816,Z2816⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z3974 u12 12) u76 76),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R u29 Z1490 29) u30 30),(R (R Z5022 u12 12) u76 76),(R (R u29 Z1490 29) u30 30),(R (R u29 Z1490 29) u30 30)⟩,⟨(R u45 Z2312 45),(R (R (R Z6599 u30 30) u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2990,(R (R Z7488 u64 64) u128 128),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3248,(R Z7789 u30 30),(R u65 Z69 65)⟩,⟨(R u88 Z1026 88),Z4308,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1858,(R (R Z5165 u38 38) u78 78),Z1858,Z1858⟩,⟨(R u113 Z2552 113),(R (R Z7000 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z285,Z3543,Z285,Z285⟩,⟨(R (R u88 (R Z1251 u87 87) 88) u96 96),(R (R Z4750 u12 12) u76 76),(R (R u88 (R Z1251 u87 87) 88) u96 96),(R (R u88 (R Z1251 u87 87) 88) u96 96)⟩,⟨Z2041,Z5494,Z2041,Z2041⟩,⟨(R u113 Z2708 113),(R (R Z7201 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3769,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1383,(R (R Z4946 u12 12) u76 76),Z1383,Z1383⟩,⟨Z2203,Z5858,Z2203,Z2203⟩,⟨Z2852,(R Z7373 u16 16),Z2852,Z2852⟩⟩,⟨⟨Z812,(R (R Z4072 u12 12) u76 76),Z812,Z812⟩,⟨(R u23 Z1581 23),(R (R Z5038 u12 12) u76 76),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨Z2329,Z6740,Z2329,Z2329⟩,⟨(R u107 Z3028 107),Z7558,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3328,(R (R Z7831 u64 64) u128 128),(R u65 Z130 65)⟩,⟨(R (R Z1089 u87 87) u93 93),Z4512,(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1882,(R Z5186 u78 78),Z1882,Z1882⟩,⟨(R u113 Z2612 113),(R Z7037 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u23 Z316 23),Z3596,(R u23 Z316 23),(R u23 Z316 23)⟩,⟨Z1309,(R Z4859 u96 96),Z1309,Z1309⟩,⟨Z2069,(R Z5670 u96 96),Z2069,Z2069⟩,⟨(R Z2759 u38 38),(R (R (R Z7264 u30 30) u64 64) u128 128),(R Z2759 u38 38),(R Z2759 u38 38)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z3826,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1408,(R (R Z4964 u12 12) u76 76),Z1408,Z1408⟩,⟨(R u107 Z2228 107),(R (R Z6230 u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u88 Z2885 88),(R Z7402 u30 30),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨Z894,(R (R Z4096 u12 12) u76 76),Z894,Z894⟩,⟨(R (R (R Z1622 u87 87) u93 93) u96 96),(R (R Z5054 u12 12) u76 76),(R (R (R Z1622 u87 87) u93 93) u96 96),(R (R (R Z1622 u87 87) u93 93) u96 96)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6797 u30 30),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3080,(R (R Z7611 u64 64) u128 128),Z3080,Z3080⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u109 Z3137 109),(R Z7733 u30 30),(R u65 Z24 65)⟩,⟨Z960,(R (R Z4118 u12 12) u76 76),Z960,Z960⟩,⟨Z1769,(R Z5093 u78 78),Z1769,Z1769⟩,⟨(R u49 Z2496 49),(R (R Z6873 u64 64) u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3415,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1134 88),Z4677,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1979,(R Z5270 u96 96),Z1979,Z1979⟩,⟨Z2652,(R Z7137 u30 30),Z2652,Z2652⟩⟩,⟨⟨Z366,Z3680,Z366,Z366⟩,⟨Z1342,(R (R (R (R Z4913 u12 12) u38 38) u76 76) u78 78),Z1342,Z1342⟩,⟨Z2093,(R Z5773 u96 96),Z2093,Z2093⟩,⟨Z2784,(R Z7322 u16 16),Z2784,Z2784⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3876,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1443,(R (R Z5000 u12 12) u76 76),Z1443,Z1443⟩,⟨(R u107 Z2270 107),(R Z6498 u30 30),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2973,(R Z7457 u30 30),Z2973,Z2973⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3205 u128 128),(R (R (R Z7775 u30 30) u64 64) u128 128),(R u1 Z41 1)⟩,⟨Z1003,(R Z4180 u78 78),Z1003,Z1003⟩,⟨(R u107 Z1818 107),(R (R Z5151 u78 78) u96 96),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2523 49),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z249,Z3488,Z249,Z249⟩,⟨(R u23 Z1167 23),(R (R Z4736 u12 12) u76 76),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2000,(R Z5378 u96 96),Z2000,Z2000⟩,⟨Z2675,(R Z7173 u16 16),Z2675,Z2675⟩⟩,⟨⟨Z392,Z3733,Z392,Z392⟩,⟨Z1358,(R (R Z4931 u12 12) u76 76),Z1358,Z1358⟩,⟨Z2171,Z5796,Z2171,Z2171⟩,⟨Z2827,(R Z7357 u16 16),Z2827,Z2827⟩⟩,⟨⟨Z752,Z3990,Z752,Z752⟩,⟨(R (R (R Z1566 u78 78) u93 93) u96 96),(R (R Z5026 u12 12) u76 76),(R (R (R Z1566 u78 78) u93 93) u96 96),(R (R (R Z1566 u78 78) u93 93) u96 96)⟩,⟨(R u109 Z2317 109),(R (R Z6628 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2994,(R Z7522 u30 30),Z2994,Z2994⟩⟩⟩,⟨⟨⟨Z88,(R Z3260 u128 128),(R (R (R Z7795 u30 30) u64 64) u128 128),Z88⟩,⟨Z1030,Z4354,Z1030,Z1030⟩,⟨Z1866,(R (R Z5170 u38 38) u78 78),Z1866,Z1866⟩,⟨(R u113 Z2556 113),(R Z7004 u30 30),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3563,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u29 Z1255 29),(R Z4764 u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2047,(R Z5588 u96 96),Z2047,Z2047⟩,⟨(R u113 Z2718 113),(R (R Z7226 u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z455,Z3794,Z455,Z455⟩,⟨Z1389,(R (R Z4950 u12 12) u76 76),Z1389,Z1389⟩,⟨(R u43 Z2210 43),Z5864,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7383 u16 16),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z827 u78 78) u96 96),(R (R Z4076 u12 12) u76 76),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨(R u29 Z1585 29),(R (R Z5042 u12 12) u76 76),(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u45 Z2335 45),(R (R Z6770 u16 16) u30 30),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u107 Z3037 107),Z7578,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3353,(R (R Z7841 u64 64) u128 128),(R Z162 u12 12)⟩,⟨(R (R Z1094 u87 87) u93 93),(R Z4575 u96 96),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1886,(R Z5191 u78 78),Z1886,Z1886⟩,⟨(R u113 Z2617 113),(R Z7064 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z322,Z3616,Z322,Z322⟩,⟨Z1316,(R Z4864 u96 96),Z1316,Z1316⟩,⟨Z2077,Z5707,Z2077,Z2077⟩,⟨Z2768,(R (R Z7292 u64 64) u128 128),Z2768,Z2768⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z3831,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1412,(R (R Z4982 u12 12) u76 76),Z1412,Z1412⟩,⟨(R u107 Z2233 107),(R Z6254 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u113 Z2924 113),(R (R Z7410 u64 64) u128 128),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z907,(R (R Z4102 u12 12) u76 76),Z907,Z907⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z5061 u78 78),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6809 u30 30),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3094,(R (R Z7626 u64 64) u128 128),Z3094,Z3094⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3153 u93 93),(R Z7739 u30 30),(R u65 Z28 65)⟩,⟨(R Z983 u87 87),(R Z4142 u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1774,(R (R Z5117 u78 78) u96 96),Z1774,Z1774⟩,⟨(R u113 Z2508 113),(R Z6892 u30 30),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3451,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1138,Z4688,Z1138,Z1138⟩,⟨Z1985,(R Z5276 u96 96),Z1985,Z1985⟩,⟨Z2660,(R Z7141 u30 30),Z2660,Z2660⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3688,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1346,(R (R (R Z4917 u12 12) u76 76) u78 78),Z1346,Z1346⟩,⟨Z2098,(R Z5777 u96 96),Z2098,Z2098⟩,⟨(R u23 Z2794 23),(R Z7327 u16 16),(R u23 Z2794 23),(R u23 Z2794 23)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z3880,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R Z1461 u96 96),(R (R (R Z5014 u12 12) u76 76) u96 96),(R Z1461 u96 96),(R Z1461 u96 96)⟩,⟨(R u107 Z2276 107),(R (R Z6568 u64 64) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2979,Z7462,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3209,(R (R (R Z7781 u30 30) u64 64) u128 128),(R u1 Z45 1)⟩,⟨(R u88 Z1016 88),Z4190,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1833,(R (R Z5155 u78 78) u96 96),Z1833,Z1833⟩,⟨(R u49 Z2528 49),(R Z6950 u30 30),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z268,Z3495,Z268,Z268⟩,⟨(R (R u23 Z1173 23) u24 24),(R (R Z4742 u12 12) u76 76),(R (R u23 Z1173 23) u24 24),(R (R u23 Z1173 23) u24 24)⟩,⟨Z2020,Z5384,Z2020,Z2020⟩,⟨Z2679,(R (R Z7179 u16 16) u30 30),Z2679,Z2679⟩⟩,⟨⟨Z397,Z3758,Z397,Z397⟩,⟨Z1363,(R (R Z4935 u12 12) u76 76),Z1363,Z1363⟩,⟨Z2178,(R Z5819 u38 38),Z2178,Z2178⟩,⟨(R Z2836 u87 87),(R (R Z7363 u16 16) u30 30),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z758,(R (R (R Z4052 u12 12) u76 76) u78 78),Z758,Z758⟩,⟨(R u29 Z1573 29),(R (R (R Z5030 u12 12) u38 38) u76 76),(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u109 Z2321 109),(R (R Z6698 u64 64) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2998,(R Z7531 u30 30),Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3317,Z7803,(R u65 Z115 65)⟩,⟨(R u88 Z1034 88),Z4460,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1874,(R Z5175 u78 78),Z1874,Z1874⟩,⟨Z2575,(R (R (R Z7008 u30 30) u64 64) u128 128),Z2575,Z2575⟩⟩,⟨⟨(R Z298 u78 78),Z3574,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1278,Z4780,Z1278,Z1278⟩,⟨Z2055,(R Z5612 u96 96),Z2055,Z2055⟩,⟨(R u113 Z2726 113),(R (R Z7247 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z469,Z3810,Z469,Z469⟩,⟨Z1395,(R (R (R Z4956 u12 12) u76 76) u96 96),Z1395,Z1395⟩,⟨(R u43 Z2220 43),Z6058,(R u43 Z2220 43),(R u43 Z2220 43)⟩,⟨Z2869,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4084 u12 12) u76 76) u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u23 Z1589 23),(R (R Z5046 u12 12) u76 76),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u109 Z2357 109),Z6783,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u107 Z3045 107),(R Z7598 u30 30),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨Z174,Z3375,(R (R Z7850 u64 64) u128 128),Z174⟩,⟨Z1105,(R Z4592 u38 38),Z1105,Z1105⟩,⟨Z1890,Z5213,Z1890,Z1890⟩,⟨Z2635,(R (R Z7081 u64 64) u128 128),Z2635,Z2635⟩⟩,⟨⟨Z333,Z3620,Z333,Z333⟩,⟨Z1323,(R Z4868 u38 38),Z1323,Z1323⟩,⟨Z2081,(R Z5756 u96 96),Z2081,Z2081⟩,⟨Z2772,(R Z7297 u16 16),Z2772,Z2772⟩⟩,⟨⟨(R u43 Z530 43),Z3858,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1417,(R (R Z4986 u12 12) u76 76),Z1417,Z1417⟩,⟨(R u107 Z2238 107),(R Z6272 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2946,(R Z7435 u30 30),Z2946,Z2946⟩⟩,⟨⟨Z923,(R (R Z4106 u12 12) u76 76),Z923,Z923⟩,⟨Z1678,(R Z5067 u78 78),Z1678,Z1678⟩,⟨(R Z2457 u16 16),Z6845,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3101 u128 128),(R Z7688 u30 30),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u45 Z3108 45),(R Z7697 u30 30),(R u1 Z4 1)⟩,⟨Z933,(R (R Z4111 u12 12) u76 76),Z933,Z933⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5079 u78 78),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2479,(R Z6853 u30 30),Z2479,Z2479⟩⟩,⟨⟨(R Z188 u76 76),Z3392,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u88 Z1124 88),Z4616,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u109 Z1925 109),Z5219,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2642,(R (R Z7106 u64 64) u128 128),Z2642,Z2642⟩⟩,⟨⟨(R Z349 u87 87),Z3639,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1335,(R (R (R Z4904 u12 12) u76 76) u78 78),Z1335,Z1335⟩,⟨Z2086,(R (R Z5763 u38 38) u96 96),Z2086,Z2086⟩,⟨Z2777,(R Z7307 u16 16),Z2777,Z2777⟩⟩,⟨⟨(R u107 Z556 107),Z3863,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1426,(R (R (R Z4992 u12 12) u76 76) u96 96),Z1426,Z1426⟩,⟨(R u43 Z2243 43),(R Z6314 u30 30),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2959,Z7450,Z2959,Z2959⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3183 u30 30),Z7757,(R u65 Z34 65)⟩,⟨Z989,(R (R Z4160 u38 38) u78 78),Z989,Z989⟩,⟨Z1781,(R Z5132 u78 78),Z1781,Z1781⟩,⟨(R u113 Z2513 113),(R (R Z6916 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3458,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u23 Z1159 23),Z4708,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1990,Z5311,Z1990,Z1990⟩,⟨Z2665,(R (R Z7157 u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨(R u88 Z385 88),Z3712,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1351,(R (R Z4922 u12 12) u76 76),Z1351,Z1351⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z5782 u96 96),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R u23 Z2807 23),(R (R Z7344 u16 16) u30 30),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R Z696 u30 30),Z3885,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R (R u29 Z1487 29) u30 30),(R (R (R Z5019 u12 12) u76 76) u96 96),(R (R u29 Z1487 29) u30 30),(R (R u29 Z1487 29) u30 30)⟩,⟨(R u45 Z2309 45),(R Z6594 u30 30),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2987,(R (R Z7482 u64 64) u128 128),Z2987,Z2987⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3235 u64 64),(R (R (R Z7786 u30 30) u64 64) u128 128),(R u65 Z66 65)⟩,⟨(R u88 Z1021 88),Z4232,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1853,(R Z5160 u78 78),Z1853,Z1853⟩,⟨(R u113 Z2549 113),(R Z6992 u30 30),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3528,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R (R u88 (R Z1248 u87 87) 88) u96 96),(R (R Z4747 u12 12) u76 76),(R (R u88 (R Z1248 u87 87) 88) u96 96),(R (R u88 (R Z1248 u87 87) 88) u96 96)⟩,⟨Z2034,(R Z5487 u38 38),Z2034,Z2034⟩,⟨(R u49 Z2688 49),(R Z7193 u30 30),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3763,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1375,(R (R (R Z4942 u12 12) u76 76) u96 96),Z1375,Z1375⟩,⟨Z2200,Z5842,Z2200,Z2200⟩,⟨Z2841,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨Z774,(R (R Z4062 u12 12) u76 76),Z774,Z774⟩,⟨Z1578,(R (R (R Z5035 u12 12) u38 38) u76 76),Z1578,Z1578⟩,⟨(R u109 Z2326 109),Z6724,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u43 Z3016 43),Z7552,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3325,(R (R Z7811 u64 64) u128 128),(R u65 Z126 65)⟩,⟨(R u29 (R u23 Z1056 23) 29),Z4491,(R u29 (R u23 Z1056 23) 29),(R u29 (R u23 Z1056 23) 29)⟩,⟨Z1879,(R Z5182 u78 78),Z1879,Z1879⟩,⟨(R u113 Z2603 113),(R (R Z7033 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z309,Z3591,Z309,Z309⟩,⟨(R Z1305 u93 93),(R Z4830 u38 38),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨Z2066,Z5646,Z2066,Z2066⟩,⟨Z2749,(R Z7259 u30 30),Z2749,Z2749⟩⟩,⟨⟨Z495,Z3820,Z495,Z495⟩,⟨Z1403,(R (R Z4961 u12 12) u76 76),Z1403,Z1403⟩,⟨(R u43 Z2225 43),(R Z6170 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2878,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4090 u12 12) u38 38) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R Z1619 u87 87) u93 93) u96 96),(R (R Z5051 u12 12) u76 76),(R (R (R Z1619 u87 87) u93 93) u96 96),(R (R (R Z1619 u87 87) u93 93) u96 96)⟩,⟨(R Z2381 u78 78),(R (R Z6792 u64 64) u128 128),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R Z3075 u64 64),(R Z7603 u30 30),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u45 (R u29 Z3124 29) 45),(R (R Z7711 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z944,(R (R Z4115 u12 12) u76 76),Z944,Z944⟩,⟨Z1755,(R Z5084 u78 78),Z1755,Z1755⟩,⟨(R Z2485 u128 128),Z6858,(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨(R Z192 u76 76),Z3410,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1131,(R Z4640 u38 38),Z1131,Z1131⟩,⟨Z1970,Z5253,Z1970,Z1970⟩,⟨Z2648,(R Z7128 u30 30),Z2648,Z2648⟩⟩,⟨⟨Z354,Z3665,Z354,Z354⟩,⟨Z1339,(R (R (R Z4909 u12 12) u76 76) u78 78),Z1339,Z1339⟩,⟨Z2090,(R Z5769 u96 96),Z2090,Z2090⟩,⟨Z2781,(R Z7316 u16 16),Z2781,Z2781⟩⟩,⟨⟨Z618,Z3873,Z618,Z618⟩,⟨(R Z1438 u12 12),(R (R Z4997 u12 12) u76 76),(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u43 Z2248 43),(R (R Z6399 u64 64) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2965,(R Z7454 u30 30),Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3202,(R Z7770 u30 30),(R u1 Z38 1)⟩,⟨Z997,(R Z4172 u78 78),Z997,Z997⟩,⟨(R u43 Z1792 43),(R (R Z5148 u78 78) u96 96),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2517 113),(R Z6925 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3464,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u23 Z1163 23),(R (R (R Z4733 u12 12) u76 76) u78 78),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z1994,(R (R Z5374 u38 38) u96 96),Z1994,Z1994⟩,⟨Z2672,(R (R Z7166 u64 64) u128 128),Z2672,Z2672⟩⟩,⟨⟨(R u88 Z389 88),Z3719,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1355,(R (R Z4928 u12 12) u76 76),Z1355,Z1355⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5786 u96 96),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2818,(R (R Z7353 u16 16) u30 30),Z2818,Z2818⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z3976 u12 12) u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R u29 Z1491 29) u30 30),(R (R Z5023 u12 12) u76 76),(R (R u29 Z1491 29) u30 30),(R (R u29 Z1491 29) u30 30)⟩,⟨(R u109 Z2314 109),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2991,(R Z7492 u30 30),Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3252,(R (R (R Z7790 u30 30) u64 64) u128 128),(R u65 Z70 65)⟩,⟨(R u88 Z1027 88),Z4318,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1861,(R (R Z5166 u38 38) u78 78),Z1861,Z1861⟩,⟨(R u113 Z2553 113),(R Z7001 u30 30),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z286,Z3553,Z286,Z286⟩,⟨(R (R u88 (R Z1252 u87 87) 88) u96 96),(R Z4751 u78 78),(R (R u88 (R Z1252 u87 87) 88) u96 96),(R (R u88 (R Z1252 u87 87) 88) u96 96)⟩,⟨Z2043,Z5500,Z2043,Z2043⟩,⟨(R u113 Z2712 113),Z7210,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3773,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1385,(R (R Z4947 u12 12) u76 76),Z1385,Z1385⟩,⟨Z2204,Z5859,Z2204,Z2204⟩,⟨(R Z2861 u64 64),(R (R (R Z7376 u16 16) u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R (R (R Z824 u76 76) u78 78) u96 96),(R (R Z4073 u12 12) u76 76),(R (R (R Z824 u76 76) u78 78) u96 96),(R (R (R Z824 u76 76) u78 78) u96 96)⟩,⟨Z1582,(R (R Z5039 u12 12) u76 76),Z1582,Z1582⟩,⟨(R u45 Z2330 45),Z6750,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u107 Z3031 107),(R (R Z7560 u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨Z139,Z3337,Z7835,Z139⟩,⟨(R (R Z1090 u87 87) u93 93),(R Z4554 u96 96),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1883,(R Z5187 u78 78),Z1883,Z1883⟩,⟨(R u113 Z2613 113),(R Z7044 u30 30),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u23 Z317 23),Z3613,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨Z1310,(R (R Z4860 u38 38) u96 96),Z1310,Z1310⟩,⟨(R Z2071 u38 38),(R Z5671 u96 96),(R Z2071 u38 38),(R Z2071 u38 38)⟩,⟨(R Z2760 u38 38),(R (R Z7271 u64 64) u128 128),(R Z2760 u38 38),(R Z2760 u38 38)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z3827,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1409,(R (R Z4965 u12 12) u76 76),Z1409,Z1409⟩,⟨(R u107 Z2229 107),(R Z6236 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z2887 u128 128),Z7405,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z904,(R (R Z4098 u12 12) u76 76),Z904,Z904⟩,⟨(R (R Z1624 u87 87) u93 93),(R (R Z5055 u12 12) u76 76),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6801,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3087,(R (R Z7617 u64 64) u128 128),Z3087,Z3087⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u109 Z3139 109),(R Z7734 u30 30),(R u65 Z25 65)⟩,⟨Z970,(R (R Z4119 u12 12) u76 76),Z970,Z970⟩,⟨Z1770,(R Z5096 u78 78),Z1770,Z1770⟩,⟨(R u49 Z2505 49),Z6875,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3417,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 Z1135 88),Z4679,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1980,(R Z5271 u96 96),Z1980,Z1980⟩,⟨Z2653,(R Z7138 u30 30),Z2653,Z2653⟩⟩,⟨⟨(R Z376 u24 24),Z3682,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1343,(R (R (R Z4914 u12 12) u76 76) u78 78),Z1343,Z1343⟩,⟨Z2094,(R Z5774 u96 96),Z2094,Z2094⟩,⟨Z2786,(R (R Z7323 u16 16) u30 30),Z2786,Z2786⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3877,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1448,(R (R Z5001 u12 12) u76 76),Z1448,Z1448⟩,⟨(R u107 Z2271 107),Z6518,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2975,(R Z7458 u30 30),Z2975,Z2975⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3206 u128 128),(R Z7776 u30 30),(R u1 Z42 1)⟩,⟨Z1004,(R Z4184 u78 78),Z1004,Z1004⟩,⟨(R u107 Z1819 107),(R (R Z5152 u78 78) u96 96),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2525 49),(R Z6937 u30 30),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z255,Z3489,Z255,Z255⟩,⟨(R u23 Z1168 23),(R (R Z4738 u12 12) u76 76),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2006,(R Z5379 u96 96),Z2006,Z2006⟩,⟨Z2676,(R Z7175 u16 16),Z2676,Z2676⟩⟩,⟨⟨(R u88 Z393 88),Z3735,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1359,(R (R Z4932 u12 12) u76 76),Z1359,Z1359⟩,⟨Z2175,Z5802,Z2175,Z2175⟩,⟨Z2830,(R Z7358 u16 16),Z2830,Z2830⟩⟩,⟨⟨Z753,(R Z4010 u96 96),Z753,Z753⟩,⟨(R (R (R Z1568 u78 78) u93 93) u96 96),(R (R Z5027 u12 12) u76 76),(R (R (R Z1568 u78 78) u93 93) u96 96),(R (R (R Z1568 u78 78) u93 93) u96 96)⟩,⟨(R u109 Z2318 109),Z6638,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2995,Z7526,Z2995,Z2995⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3261 u128 128),(R (R (R Z7796 u30 30) u64 64) u128 128),(R u1 Z89 1)⟩,⟨Z1031,Z4360,Z1031,Z1031⟩,⟨Z1867,(R (R Z5171 u38 38) u78 78),Z1867,Z1867⟩,⟨(R u113 Z2557 113),(R Z7005 u30 30),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3564,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1257,(R Z4767 u78 78),Z1257,Z1257⟩,⟨Z2048,Z5595,Z2048,Z2048⟩,⟨(R u113 Z2719 113),Z7238,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z459,Z3795,Z459,Z459⟩,⟨Z1391,(R (R Z4951 u12 12) u76 76),Z1391,Z1391⟩,⟨(R u43 Z2212 43),Z5868,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7384 u16 16),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z828 u76 76) u96 96),(R (R (R Z4081 u12 12) u76 76) u96 96),(R (R Z828 u76 76) u96 96),(R (R Z828 u76 76) u96 96)⟩,⟨(R u29 (R u23 Z1586 23) 29),(R (R Z5043 u12 12) u76 76),(R u29 (R u23 Z1586 23) 29),(R u29 (R u23 Z1586 23) 29)⟩,⟨(R u45 Z2336 45),(R Z6775 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u107 Z3041 107),(R Z7579 u30 30),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨Z164,Z3357,(R (R Z7842 u64 64) u128 128),Z164⟩,⟨Z1095,(R Z4578 u96 96),Z1095,Z1095⟩,⟨Z1887,(R Z5192 u78 78),Z1887,Z1887⟩,⟨Z2626,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2626,Z2626⟩⟩,⟨⟨Z328,Z3617,Z328,Z328⟩,⟨Z1317,(R Z4865 u96 96),Z1317,Z1317⟩,⟨Z2078,(R (R Z5753 u38 38) u96 96),Z2078,Z2078⟩,⟨Z2769,(R Z7293 u16 16),Z2769,Z2769⟩⟩,⟨⟨Z512,Z3832,Z512,Z512⟩,⟨Z1413,(R (R (R Z4983 u12 12) u38 38) u76 76),Z1413,Z1413⟩,⟨(R u107 Z2234 107),(R (R Z6258 u16 16) u30 30),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u113 Z2928 113),(R Z7414 u30 30),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z908,(R (R Z4103 u12 12) u76 76),Z908,Z908⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R Z5063 u78 78) u96 96),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6834,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3098,(R (R Z7629 u64 64) u128 128),Z3098,Z3098⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3158,(R (R (R Z7740 u30 30) u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R Z984 u87 87),(R Z4144 u78 78),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1775,(R Z5124 u78 78),Z1775,Z1775⟩,⟨(R u113 Z2509 113),Z6893,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3452,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1139,Z4692,Z1139,Z1139⟩,⟨Z1986,Z5281,Z1986,Z1986⟩,⟨Z2661,(R Z7142 u30 30),Z2661,Z2661⟩⟩,⟨⟨Z380,Z3689,Z380,Z380⟩,⟨Z1347,(R (R (R Z4918 u12 12) u76 76) u78 78),Z1347,Z1347⟩,⟨Z2099,(R Z5778 u96 96),Z2099,Z2099⟩,⟨Z2795,(R Z7328 u16 16),Z2795,Z2795⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z3881,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R (R Z1462 u76 76) u96 96),(R (R (R Z5015 u12 12) u76 76) u96 96),(R (R Z1462 u76 76) u96 96),(R (R Z1462 u76 76) u96 96)⟩,⟨(R Z2294 u76 76),(R Z6574 u30 30),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z2983,(R (R Z7467 u64 64) u128 128),Z2983,Z2983⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3210 u128 128),(R Z7782 u30 30),(R u65 Z62 65)⟩,⟨Z1017,Z4194,Z1017,Z1017⟩,⟨Z1837,(R (R Z5156 u78 78) u96 96),Z1837,Z1837⟩,⟨(R u49 Z2529 49),(R (R Z6958 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z269 u38 38),Z3496,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u88 Z1239 88),(R (R (R Z4743 u12 12) u38 38) u76 76),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z2021,(R Z5446 u38 38),Z2021,Z2021⟩,⟨Z2680,(R Z7184 u16 16),Z2680,Z2680⟩⟩,⟨⟨(R u88 Z398 88),Z3759,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1365,(R (R Z4936 u12 12) u76 76),Z1365,Z1365⟩,⟨Z2195,(R Z5828 u38 38),Z2195,Z2195⟩,⟨(R Z2837 u87 87),(R (R Z7364 u16 16) u30 30),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z764,(R (R Z4054 u12 12) u76 76),Z764,Z764⟩,⟨(R u29 (R u23 Z1574 23) 29),(R (R (R Z5031 u12 12) u38 38) u76 76),(R u29 (R u23 Z1574 23) 29),(R u29 (R u23 Z1574 23) 29)⟩,⟨(R u109 Z2322 109),(R (R Z6710 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2999,(R Z7534 u30 30),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3319,Z7804,(R u65 Z116 65)⟩,⟨Z1035,Z4464,Z1035,Z1035⟩,⟨Z1875,(R Z5177 u78 78),Z1875,Z1875⟩,⟨(R u49 Z2576 49),Z7010,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3578,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1284,(R Z4789 u96 96),Z1284,Z1284⟩,⟨Z2056,(R Z5614 u96 96),Z2056,Z2056⟩,⟨Z2731,(R Z7248 u30 30),Z2731,Z2731⟩⟩,⟨⟨Z476,Z3811,Z476,Z476⟩,⟨Z1397,(R (R Z4957 u12 12) u76 76),Z1397,Z1397⟩,⟨(R u43 Z2221 43),(R Z6066 u30 30),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u88 Z2870 88),(R Z7388 u16 16),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4085 u12 12) u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u23 Z1590 23),(R (R Z5047 u12 12) u76 76),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u109 Z2358 109),(R Z6784 u30 30),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3052,(R Z7599 u30 30),Z3052,Z3052⟩⟩⟩,⟨⟨⟨Z177,Z3376,(R (R Z7851 u64 64) u128 128),Z177⟩,⟨Z1114,Z4600,Z1114,Z1114⟩,⟨(R u45 Z1904 45),(R Z5214 u38 38),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2636,(R Z7086 u30 30),Z2636,Z2636⟩⟩,⟨⟨Z335,Z3632,Z335,Z335⟩,⟨Z1327,(R Z4876 u38 38),Z1327,Z1327⟩,⟨Z2082,(R Z5757 u96 96),Z2082,Z2082⟩,⟨Z2773,(R (R Z7298 u16 16) u30 30),Z2773,Z2773⟩⟩,⟨⟨(R u43 Z531 43),Z3859,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1418,(R (R Z4987 u12 12) u76 76),Z1418,Z1418⟩,⟨(R u107 Z2239 107),(R Z6288 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2947,Z7442,Z2947,Z2947⟩⟩,⟨⟨Z926,(R (R Z4107 u12 12) u76 76),Z926,Z926⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5068 u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6847 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3102,Z7692,Z3102,Z3102⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u45 Z3113 45),(R Z7702 u30 30),(R u1 Z18 1)⟩,⟨Z934,(R (R Z4112 u12 12) u76 76),Z934,Z934⟩,⟨Z1731,(R (R Z5080 u38 38) u78 78),Z1731,Z1731⟩,⟨(R Z2482 u128 128),(R (R (R Z6855 u30 30) u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R Z189 u76 76),Z3393,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u88 Z1125 88),Z4620,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u109 Z1930 109),Z5221,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2645,Z7118,Z2645,Z2645⟩⟩,⟨⟨(R Z350 u87 87),Z3641,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1336,(R (R (R Z4905 u12 12) u76 76) u78 78),Z1336,Z1336⟩,⟨Z2087,(R (R Z5764 u38 38) u96 96),Z2087,Z2087⟩,⟨Z2778,(R Z7310 u16 16),Z2778,Z2778⟩⟩,⟨⟨(R u107 Z557 107),Z3864,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1428,(R (R Z4993 u12 12) u76 76),Z1428,Z1428⟩,⟨(R u43 Z2244 43),(R Z6316 u30 30),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2961,Z7451,Z2961,Z2961⟩⟩⟩,⟨⟨⟨Z35,Z3189,(R (R Z7762 u64 64) u128 128),Z35⟩,⟨Z991,(R Z4166 u78 78),Z991,Z991⟩,⟨Z1782,(R Z5133 u78 78),Z1782,Z1782⟩,⟨(R u113 Z2514 113),(R Z6918 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3460,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u23 Z1160 23),Z4712,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1991,(R Z5344 u38 38),Z1991,Z1991⟩,⟨Z2669,Z7159,Z2669,Z2669⟩⟩,⟨⟨Z386,Z3713,Z386,Z386⟩,⟨Z1352,(R (R Z4924 u12 12) u76 76),Z1352,Z1352⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5783 u96 96),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2808,(R Z7347 u16 16),Z2808,Z2808⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z3886,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R (R u29 Z1488 29) u30 30),(R (R (R Z5020 u12 12) u76 76) u96 96),(R (R u29 Z1488 29) u30 30),(R (R u29 Z1488 29) u30 30)⟩,⟨(R u45 Z2310 45),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2988,(R (R Z7485 u64 64) u128 128),Z2988,Z2988⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3236 u64 64),(R Z7787 u30 30),(R u65 Z67 65)⟩,⟨(R u88 Z1022 88),Z4234,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1856,(R Z5161 u78 78),Z1856,Z1856⟩,⟨(R u113 Z2550 113),Z6993,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z277,Z3536,Z277,Z277⟩,⟨(R (R u88 (R Z1249 u87 87) 88) u96 96),(R (R Z4748 u12 12) u76 76),(R (R u88 (R Z1249 u87 87) 88) u96 96),(R (R u88 (R Z1249 u87 87) 88) u96 96)⟩,⟨Z2035,Z5489,Z2035,Z2035⟩,⟨(R u49 Z2693 49),Z7195,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z429,Z3764,Z429,Z429⟩,⟨Z1381,(R (R Z4943 u12 12) u76 76),Z1381,Z1381⟩,⟨Z2201,Z5853,Z2201,Z2201⟩,⟨Z2843,(R Z7371 u16 16),Z2843,Z2843⟩⟩,⟨⟨Z775,(R (R Z4064 u12 12) u76 76),Z775,Z775⟩,⟨Z1579,(R (R Z5036 u12 12) u76 76),Z1579,Z1579⟩,⟨(R u109 Z2327 109),Z6734,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u43 Z3018 43),Z7554,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3326,Z7812,(R u65 Z127 65)⟩,⟨(R u29 (R u23 Z1057 23) 29),Z4506,(R u29 (R u23 Z1057 23) 29),(R u29 (R u23 Z1057 23) 29)⟩,⟨Z1880,(R Z5183 u78 78),Z1880,Z1880⟩,⟨(R u113 Z2604 113),(R (R Z7035 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u23 Z310 23),Z3593,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R Z1306 u93 93),Z4831,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2067,(R Z5667 u96 96),Z2067,Z2067⟩,⟨Z2756,(R Z7261 u30 30),Z2756,Z2756⟩⟩,⟨⟨Z505,Z3821,Z505,Z505⟩,⟨Z1404,(R (R Z4962 u12 12) u76 76),Z1404,Z1404⟩,⟨(R u107 Z2226 107),(R Z6198 u30 30),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u88 Z2879 88),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4092 u12 12) u38 38) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R Z1620 u87 87) u93 93) u96 96),(R (R Z5052 u12 12) u76 76),(R (R (R Z1620 u87 87) u93 93) u96 96),(R (R (R Z1620 u87 87) u93 93) u96 96)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6795,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3077 u64 64),(R (R (R Z7604 u30 30) u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u45 (R u29 Z3125 29) 45),(R (R Z7726 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u23 Z953 23),(R (R Z4116 u12 12) u76 76),(R u23 Z953 23),(R u23 Z953 23)⟩,⟨(R Z1756 u38 38),(R Z5085 u78 78),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R Z2486 u128 128),(R (R Z6862 u64 64) u128 128),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨(R Z193 u76 76),Z3412,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u88 Z1132 88),Z4656,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1975,Z5257,Z1975,Z1975⟩,⟨Z2650,Z7131,Z2650,Z2650⟩⟩,⟨⟨Z357,Z3668,Z357,Z357⟩,⟨Z1340,(R (R (R (R Z4911 u12 12) u76 76) u78 78) u96 96),Z1340,Z1340⟩,⟨Z2091,(R Z5770 u96 96),Z2091,Z2091⟩,⟨Z2782,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨(R u45 Z622 45),Z3874,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1439 u12 12),(R (R Z4998 u12 12) u76 76),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u43 Z2250 43),(R Z6416 u30 30),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2968,(R Z7455 u30 30),Z2968,Z2968⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3203,(R Z7771 u30 30),(R u1 Z39 1)⟩,⟨Z998,(R Z4176 u78 78),Z998,Z998⟩,⟨(R u43 Z1804 43),(R (R (R Z5149 u38 38) u78 78) u96 96),(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u113 Z2518 113),(R Z6927 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z244,Z3465,Z244,Z244⟩,⟨(R u23 Z1164 23),(R (R Z4734 u12 12) u76 76),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1995,(R Z5375 u96 96),Z1995,Z1995⟩,⟨Z2673,(R (R Z7169 u64 64) u128 128),Z2673,Z2673⟩⟩,⟨⟨Z390,Z3721,Z390,Z390⟩,⟨Z1356,(R (R (R Z4929 u12 12) u38 38) u76 76),Z1356,Z1356⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5787 u96 96),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2819,(R Z7354 u16 16),Z2819,Z2819⟩⟩,⟨⟨(R Z748 u16 16),(R Z3978 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1492 29),(R (R Z5024 u12 12) u76 76),(R u29 Z1492 29),(R u29 Z1492 29)⟩,⟨(R u109 Z2315 109),Z6605,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2992,(R (R Z7500 u64 64) u128 128),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3255,(R Z7791 u30 30),(R u65 Z71 65)⟩,⟨(R u88 Z1028 88),Z4320,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1862,(R (R Z5167 u38 38) u78 78),Z1862,Z1862⟩,⟨(R u113 Z2554 113),(R Z7002 u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z289,Z3560,Z289,Z289⟩,⟨(R (R u88 Z1253 88) u96 96),(R (R Z4758 u78 78) u96 96),(R (R u88 Z1253 88) u96 96),(R (R u88 Z1253 88) u96 96)⟩,⟨Z2044,Z5502,Z2044,Z2044⟩,⟨(R u113 Z2713 113),(R (R Z7214 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3774,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1387,(R (R Z4948 u12 12) u76 76),Z1387,Z1387⟩,⟨Z2205,Z5860,Z2205,Z2205⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z7379 u16 16),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z825 u76 76) u78 78),(R (R Z4074 u12 12) u76 76),(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨(R u29 (R u23 Z1583 23) 29),(R (R Z5040 u12 12) u76 76),(R u29 (R u23 Z1583 23) 29),(R u29 (R u23 Z1583 23) 29)⟩,⟨(R u45 Z2332 45),(R Z6755 u30 30),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u107 Z3033 107),(R (R Z7563 u64 64) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨Z141,Z3351,(R (R Z7836 u64 64) u128 128),Z141⟩,⟨(R Z1091 u87 87),(R (R Z4558 u38 38) u96 96),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1884,(R Z5188 u78 78),Z1884,Z1884⟩,⟨(R u113 Z2614 113),(R (R Z7052 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u23 Z319 23),Z3614,(R u23 Z319 23),(R u23 Z319 23)⟩,⟨Z1311,(R Z4861 u96 96),Z1311,Z1311⟩,⟨(R Z2072 u38 38),Z5687,(R Z2072 u38 38),(R Z2072 u38 38)⟩,⟨Z2762,(R (R Z7277 u64 64) u128 128),Z2762,Z2762⟩⟩,⟨⟨(R Z509 u76 76),Z3829,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1410,(R (R Z4979 u12 12) u76 76),Z1410,Z1410⟩,⟨(R u107 Z2230 107),(R Z6250 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2893,Z7406,Z2893,Z2893⟩⟩,⟨⟨Z905,(R (R Z4100 u12 12) u76 76),Z905,Z905⟩,⟨(R (R (R Z1646 u16 16) u24 24) u30 30),(R (R Z5056 u12 12) u76 76),(R (R (R Z1646 u16 16) u24 24) u30 30),(R (R (R Z1646 u16 16) u24 24) u30 30)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6803,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3092,Z7620,Z3092,Z3092⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u109 Z3143 109),(R Z7736 u30 30),(R u65 Z26 65)⟩,⟨Z971,(R (R Z4120 u12 12) u76 76),Z971,Z971⟩,⟨Z1771,(R Z5098 u78 78),Z1771,Z1771⟩,⟨(R u113 Z2506 113),(R (R Z6877 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3418,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 Z1136 88),Z4680,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1981,(R Z5272 u96 96),Z1981,Z1981⟩,⟨Z2654,(R Z7139 u30 30),Z2654,Z2654⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3684,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1344,(R (R (R Z4915 u12 12) u76 76) u78 78),Z1344,Z1344⟩,⟨Z2095,(R Z5775 u96 96),Z2095,Z2095⟩,⟨Z2787,(R Z7325 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R u109 Z657 109),Z3878,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1454,(R (R (R Z5012 u12 12) u76 76) u96 96),Z1454,Z1454⟩,⟨(R u107 Z2273 107),(R Z6534 u30 30),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2976,(R Z7459 u30 30),Z2976,Z2976⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3207 u128 128),(R Z7777 u30 30),(R u1 Z43 1)⟩,⟨Z1005,(R Z4186 u78 78),Z1005,Z1005⟩,⟨(R u107 Z1827 107),(R (R Z5153 u78 78) u96 96),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2526 49),Z6939,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z261,Z3491,Z261,Z261⟩,⟨(R (R u23 Z1170 23) u24 24),(R (R Z4739 u12 12) u76 76),(R (R u23 Z1170 23) u24 24),(R (R u23 Z1170 23) u24 24)⟩,⟨Z2017,(R Z5380 u96 96),Z2017,Z2017⟩,⟨Z2677,(R Z7177 u16 16),Z2677,Z2677⟩⟩,⟨⟨(R u88 Z395 88),Z3737,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1360,(R (R Z4933 u12 12) u76 76),Z1360,Z1360⟩,⟨Z2176,Z5803,Z2176,Z2176⟩,⟨Z2834,(R (R (R Z7361 u16 16) u64 64) u128 128),Z2834,Z2834⟩⟩,⟨⟨Z755,(R Z4012 u96 96),Z755,Z755⟩,⟨(R (R (R Z1569 u78 78) u93 93) u96 96),(R (R Z5028 u12 12) u76 76),(R (R (R Z1569 u78 78) u93 93) u96 96),(R (R (R Z1569 u78 78) u93 93) u96 96)⟩,⟨(R u109 Z2319 109),(R (R Z6650 u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2996,Z7528,Z2996,Z2996⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3262 u128 128),Z7798,(R u1 Z91 1)⟩,⟨(R u88 Z1032 88),Z4366,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1869,(R Z5173 u78 78),Z1869,Z1869⟩,⟨(R u113 Z2558 113),(R Z7006 u30 30),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z296,Z3570,Z296,Z296⟩,⟨(R u29 Z1266 29),(R Z4774 u96 96),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2049,(R (R Z5609 u38 38) u96 96),Z2049,Z2049⟩,⟨(R u113 Z2720 113),(R Z7239 u30 30),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z465,Z3799,Z465,Z465⟩,⟨Z1392,(R (R Z4953 u12 12) u76 76),Z1392,Z1392⟩,⟨(R u43 Z2213 43),(R Z5994 u30 30),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7385 u16 16),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R (R (R Z829 u76 76) u78 78) u96 96),(R (R (R Z4082 u12 12) u76 76) u96 96),(R (R (R Z829 u76 76) u78 78) u96 96),(R (R (R Z829 u76 76) u78 78) u96 96)⟩,⟨(R u29 (R u23 Z1587 23) 29),(R (R Z5044 u12 12) u76 76),(R u29 (R u23 Z1587 23) 29),(R u29 (R u23 Z1587 23) 29)⟩,⟨(R u45 Z2339 45),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u107 Z3042 107),(R (R Z7596 u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3359,(R (R Z7847 u64 64) u128 128),(R Z165 u12 12)⟩,⟨Z1101,(R Z4579 u96 96),Z1101,Z1101⟩,⟨Z1888,(R Z5198 u96 96),Z1888,Z1888⟩,⟨Z2628,(R Z7073 u30 30),Z2628,Z2628⟩⟩,⟨⟨Z330,Z3618,Z330,Z330⟩,⟨Z1321,(R Z4866 u96 96),Z1321,Z1321⟩,⟨Z2079,(R Z5754 u96 96),Z2079,Z2079⟩,⟨Z2770,(R Z7294 u16 16),Z2770,Z2770⟩⟩,⟨⟨(R u43 Z525 43),Z3847,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1414,(R (R Z4984 u12 12) u76 76),Z1414,Z1414⟩,⟨(R u107 Z2235 107),(R (R Z6260 u16 16) u30 30),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u113 Z2937 113),(R (R Z7422 u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z920,(R (R Z4104 u12 12) u76 76),Z920,Z920⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R Z5065 u38 38) u78 78),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨Z2435,Z6840,Z2435,Z2435⟩,⟨(R Z3099 u128 128),(R (R Z7631 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3179 u64 64),Z7742,(R u65 Z30 65)⟩,⟨(R Z985 u87 87),(R Z4154 u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1778,(R (R Z5128 u78 78) u96 96),Z1778,Z1778⟩,⟨(R u113 Z2510 113),Z6902,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3454,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1140,Z4696,Z1140,Z1140⟩,⟨Z1987,Z5298,Z1987,Z1987⟩,⟨Z2662,(R Z7143 u30 30),Z2662,Z2662⟩⟩,⟨⟨Z381,Z3691,Z381,Z381⟩,⟨Z1348,(R (R (R Z4919 u12 12) u76 76) u78 78),Z1348,Z1348⟩,⟨Z2100,(R Z5779 u96 96),Z2100,Z2100⟩,⟨(R u23 Z2796 23),(R Z7330 u16 16),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R Z693 u16 16),Z3882,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R Z1464 u76 76) u96 96),(R (R (R Z5016 u12 12) u76 76) u96 96),(R (R Z1464 u76 76) u96 96),(R (R Z1464 u76 76) u96 96)⟩,⟨(R u45 Z2299 45),(R Z6578 u30 30),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2984,Z7474,Z2984,Z2984⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3211,(R Z7783 u30 30),(R u65 Z63 65)⟩,⟨Z1018,Z4196,Z1018,Z1018⟩,⟨Z1847,(R (R Z5157 u38 38) u78 78),Z1847,Z1847⟩,⟨(R u49 Z2530 49),(R Z6962 u30 30),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z270 u38 38),Z3498,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u88 Z1240 88),(R (R Z4744 u12 12) u76 76),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z2022,Z5451,Z2022,Z2022⟩,⟨(R u49 Z2682 49),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u88 Z399 88),Z3760,(R u88 Z399 88),(R u88 Z399 88)⟩,⟨Z1368,(R (R Z4937 u12 12) u76 76),Z1368,Z1368⟩,⟨Z2196,(R Z5830 u38 38),Z2196,Z2196⟩,⟨(R Z2838 u87 87),(R (R Z7365 u16 16) u30 30),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z767,(R (R Z4056 u12 12) u76 76),Z767,Z767⟩,⟨(R u29 Z1575 29),(R (R (R Z5032 u12 12) u38 38) u76 76),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u109 Z2323 109),(R Z6715 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u43 Z3005 43),(R Z7536 u30 30),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3321,Z7805,(R u65 Z117 65)⟩,⟨Z1039,Z4478,Z1039,Z1039⟩,⟨Z1876,(R Z5179 u78 78),Z1876,Z1876⟩,⟨(R u49 Z2579 49),(R (R Z7015 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z300,Z3581,Z300,Z300⟩,⟨(R Z1301 u93 93),Z4796,(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨Z2057,(R Z5615 u96 96),Z2057,Z2057⟩,⟨Z2734,Z7255,Z2734,Z2734⟩⟩,⟨⟨Z477,Z3813,Z477,Z477⟩,⟨Z1398,(R (R (R Z4958 u12 12) u38 38) u76 76),Z1398,Z1398⟩,⟨(R u43 Z2222 43),(R Z6068 u30 30),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2872,(R Z7389 u16 16),Z2872,Z2872⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4086 u12 12) u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1591,(R (R Z5048 u12 12) u76 76),Z1591,Z1591⟩,⟨(R u109 Z2360 109),Z6786,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3067,(R Z7600 u30 30),Z3067,Z3067⟩⟩⟩,⟨⟨⟨Z179,Z3378,Z179,Z179⟩,⟨(R (R Z1116 u24 24) u30 30),Z4604,(R (R Z1116 u24 24) u30 30),(R (R Z1116 u24 24) u30 30)⟩,⟨(R Z1913 u38 38),Z5215,(R Z1913 u38 38),(R Z1913 u38 38)⟩,⟨Z2638,(R (R Z7094 u64 64) u128 128),Z2638,Z2638⟩⟩,⟨⟨Z341,Z3633,Z341,Z341⟩,⟨(R Z1328 u30 30),(R Z4878 u38 38),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨Z2083,(R Z5758 u96 96),Z2083,Z2083⟩,⟨Z2774,(R Z7301 u16 16),Z2774,Z2774⟩⟩,⟨⟨(R u43 Z532 43),Z3860,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1420,(R (R Z4988 u12 12) u76 76),Z1420,Z1420⟩,⟨(R u107 Z2240 107),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2952,(R (R Z7443 u64 64) u128 128),Z2952,Z2952⟩⟩,⟨⟨Z930,(R (R Z4108 u12 12) u76 76),Z930,Z930⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5070 u78 78),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6849 u30 30),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3103 u128 128),Z7694,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R u45 (R u29 Z3115 29) 45),(R Z7703 u30 30),(R u65 Z19 65)⟩,⟨Z936,(R (R Z4113 u12 12) u76 76),Z936,Z936⟩,⟨Z1745,(R Z5082 u78 78),Z1745,Z1745⟩,⟨Z2483,Z6856,Z2483,Z2483⟩⟩,⟨⟨Z190,Z3394,Z190,Z190⟩,⟨Z1126,(R Z4624 u38 38),Z1126,Z1126⟩,⟨(R u109 Z1931 109),Z5242,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2646,(R Z7119 u30 30),Z2646,Z2646⟩⟩,⟨⟨(R Z351 u87 87),Z3654,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1337,(R (R (R Z4906 u12 12) u76 76) u78 78),Z1337,Z1337⟩,⟨Z2088,(R (R Z5766 u38 38) u96 96),Z2088,Z2088⟩,⟨Z2779,(R (R Z7311 u16 16) u30 30),Z2779,Z2779⟩⟩,⟨⟨(R u107 Z558 107),Z3866,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1431,(R (R (R Z4994 u12 12) u38 38) u76 76),Z1431,Z1431⟩,⟨(R u43 Z2245 43),(R Z6366 u30 30),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2962,(R (R Z7452 u64 64) u128 128),Z2962,Z2962⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3191,(R (R Z7765 u64 64) u128 128),(R u1 Z36 1)⟩,⟨Z992,(R Z4168 u78 78),Z992,Z992⟩,⟨Z1784,(R Z5136 u78 78),Z1784,Z1784⟩,⟨(R u113 Z2515 113),(R Z6919 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3462,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u23 Z1161 23),Z4716,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1992,Z5346,Z1992,Z1992⟩,⟨Z2670,Z7161,Z2670,Z2670⟩⟩,⟨⟨(R u88 Z387 88),Z3715,(R u88 Z387 88),(R u88 Z387 88)⟩,⟨Z1353,(R (R Z4925 u12 12) u76 76),Z1353,Z1353⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5784 u96 96),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2815,(R Z7349 u16 16),Z2815,Z2815⟩⟩,⟨⟨Z724,Z3962,Z724,Z724⟩,⟨(R (R u29 Z1489 29) u30 30),(R (R (R Z5021 u12 12) u38 38) u76 76),(R (R u29 Z1489 29) u30 30),(R (R u29 Z1489 29) u30 30)⟩,⟨(R u45 Z2311 45),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z2989,(R (R Z7487 u64 64) u128 128),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3237,(R Z7788 u30 30),(R u65 Z68 65)⟩,⟨Z1024,Z4304,Z1024,Z1024⟩,⟨Z1857,(R Z5164 u78 78),Z1857,Z1857⟩,⟨(R u113 Z2551 113),Z6996,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z283,Z3540,Z283,Z283⟩,⟨(R u88 (R Z1250 u87 87) 88),(R (R Z4749 u12 12) u76 76),(R u88 (R Z1250 u87 87) 88),(R u88 (R Z1250 u87 87) 88)⟩,⟨Z2038,Z5491,Z2038,Z2038⟩,⟨(R u49 Z2700 49),Z7200,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3765,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1382,(R (R (R Z4944 u12 12) u38 38) u76 76),Z1382,Z1382⟩,⟨Z2202,Z5856,Z2202,Z2202⟩,⟨Z2846,(R Z7372 u16 16),Z2846,Z2846⟩⟩,⟨⟨Z776,(R (R Z4070 u12 12) u76 76),Z776,Z776⟩,⟨(R u23 Z1580 23),(R (R Z5037 u12 12) u76 76),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u109 Z2328 109),(R Z6739 u30 30),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u43 Z3019 43),(R (R Z7556 u64 64) u128 128),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3327,(R (R Z7826 u64 64) u128 128),(R u65 Z128 65)⟩,⟨Z1078,Z4508,Z1078,Z1078⟩,⟨Z1881,(R Z5185 u78 78),Z1881,Z1881⟩,⟨(R u113 Z2605 113),(R (R Z7036 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u23 Z314 23),Z3595,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨Z1307,(R Z4841 u38 38),Z1307,Z1307⟩,⟨Z2068,(R Z5669 u96 96),Z2068,Z2068⟩,⟨(R Z2757 u38 38),(R Z7263 u30 30),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3823,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1407,(R (R Z4963 u12 12) u76 76),Z1407,Z1407⟩,⟨(R u107 Z2227 107),Z6218,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u88 Z2882 88),Z7401,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨Z883,(R (R Z4094 u12 12) u76 76),Z883,Z883⟩,⟨(R (R Z1621 u93 93) u96 96),(R (R Z5053 u12 12) u76 76),(R (R Z1621 u93 93) u96 96),(R (R Z1621 u93 93) u96 96)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6796,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3078 u64 64),Z7606,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u109 Z3134 109),(R (R Z7732 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u23 Z954 23),(R (R Z4117 u12 12) u76 76),(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z1768,(R Z5087 u78 78),Z1768,Z1768⟩,⟨(R u49 Z2490 49),Z6869,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z194,Z3413,Z194,Z194⟩,⟨(R u88 Z1133 88),Z4676,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1976,(R (R Z5269 u38 38) u96 96),Z1976,Z1976⟩,⟨Z2651,Z7132,Z2651,Z2651⟩⟩,⟨⟨Z360,Z3670,Z360,Z360⟩,⟨Z1341,(R (R (R Z4912 u12 12) u76 76) u78 78),Z1341,Z1341⟩,⟨Z2092,(R Z5771 u96 96),Z2092,Z2092⟩,⟨Z2783,(R Z7321 u16 16),Z2783,Z2783⟩⟩,⟨⟨(R u45 Z625 45),Z3875,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1441,(R (R Z4999 u12 12) u76 76),Z1441,Z1441⟩,⟨(R u107 Z2269 107),(R (R Z6446 u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2972,(R Z7456 u30 30),Z2972,Z2972⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3204,(R Z7773 u30 30),(R u1 Z40 1)⟩,⟨Z999,(R Z4178 u78 78),Z999,Z999⟩,⟨(R u107 Z1815 107),(R (R Z5150 u78 78) u96 96),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2521 113),(R Z6928 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z247,Z3467,Z247,Z247⟩,⟨(R u23 Z1166 23),(R (R Z4735 u12 12) u76 76),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z1996,(R Z5377 u96 96),Z1996,Z1996⟩,⟨Z2674,(R (R Z7171 u64 64) u128 128),Z2674,Z2674⟩⟩,⟨⟨(R u88 Z391 88),Z3722,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1357,(R (R Z4930 u12 12) u76 76),Z1357,Z1357⟩,⟨Z2155,(R Z5788 u96 96),Z2155,Z2155⟩,⟨Z2821,(R Z7356 u16 16),Z2821,Z2821⟩⟩,⟨⟨(R Z749 u16 16),(R Z3980 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1563,(R (R Z5025 u12 12) u76 76),Z1563,Z1563⟩,⟨(R u109 Z2316 109),Z6606,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2993,Z7517,Z2993,Z2993⟩⟩⟩,⟨⟨⟨Z87,(R Z3258 u128 128),(R (R (R Z7793 u30 30) u64 64) u128 128),Z87⟩,⟨Z1029,Z4342,Z1029,Z1029⟩,⟨Z1864,(R (R Z5168 u38 38) u78 78),Z1864,Z1864⟩,⟨(R u113 Z2555 113),(R Z7003 u30 30),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z292,Z3561,Z292,Z292⟩,⟨Z1254,(R Z4761 u78 78),Z1254,Z1254⟩,⟨Z2046,Z5507,Z2046,Z2046⟩,⟨(R u113 Z2714 113),(R Z7218 u30 30),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3793,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1388,(R (R Z4949 u12 12) u76 76),Z1388,Z1388⟩,⟨Z2206,Z5862,Z2206,Z2206⟩,⟨(R Z2863 u24 24),(R (R (R Z7382 u16 16) u64 64) u128 128),(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨(R (R (R Z826 u76 76) u78 78) u96 96),(R (R Z4075 u12 12) u76 76),(R (R (R Z826 u76 76) u78 78) u96 96),(R (R (R Z826 u76 76) u78 78) u96 96)⟩,⟨(R u29 Z1584 29),(R (R Z5041 u12 12) u76 76),(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u45 Z2333 45),(R Z6766 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u107 Z3035 107),(R (R Z7566 u64 64) u128 128),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨Z160,Z3352,(R (R Z7839 u64 64) u128 128),Z160⟩,⟨(R Z1093 u93 93),(R Z4570 u96 96),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1885,(R Z5189 u78 78),Z1885,Z1885⟩,⟨(R u113 Z2616 113),(R (R Z7059 u16 16) u30 30),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u23 Z320 23),Z3615,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1315,(R Z4863 u96 96),Z1315,Z1315⟩,⟨Z2076,Z5701,Z2076,Z2076⟩,⟨Z2763,(R (R Z7286 u64 64) u128 128),Z2763,Z2763⟩⟩,⟨⟨(R Z510 u78 78),Z3830,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1411,(R (R (R Z4981 u12 12) u76 76) u96 96),Z1411,Z1411⟩,⟨(R u107 Z2232 107),(R Z6252 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u49 Z2902 49),Z7408,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z906,(R (R Z4101 u12 12) u76 76),Z906,Z906⟩,⟨(R (R (R Z1647 u24 24) u30 30) u64 64),(R Z5057 u78 78),(R (R (R Z1647 u24 24) u30 30) u64 64),(R (R (R Z1647 u24 24) u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6805 u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3093,(R (R Z7622 u64 64) u128 128),Z3093,Z3093⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u109 Z3145 109),(R Z7738 u30 30),(R u65 Z27 65)⟩,⟨Z982,(R Z4124 u78 78),Z982,Z982⟩,⟨Z1772,(R Z5101 u78 78),Z1772,Z1772⟩,⟨(R u113 Z2507 113),(R (R Z6882 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3420,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 Z1137 88),Z4684,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1982,(R Z5273 u96 96),Z1982,Z1982⟩,⟨Z2659,(R Z7140 u30 30),Z2659,Z2659⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3686,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1345,(R (R (R Z4916 u12 12) u76 76) u78 78),Z1345,Z1345⟩,⟨Z2096,(R Z5776 u96 96),Z2096,Z2096⟩,⟨(R u23 Z2791 23),(R Z7326 u16 16),(R u23 Z2791 23),(R u23 Z2791 23)⟩⟩,⟨⟨(R u109 Z659 109),Z3879,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R Z1460 u76 76) u96 96),(R (R (R (R Z5013 u12 12) u38 38) u76 76) u96 96),(R (R Z1460 u76 76) u96 96),(R (R Z1460 u76 76) u96 96)⟩,⟨(R u107 Z2274 107),(R (R Z6566 u64 64) u128 128),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2978,(R (R (R Z7460 u30 30) u64 64) u128 128),Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3208 u128 128),(R Z7778 u30 30),(R u1 Z44 1)⟩,⟨Z1009,(R Z4188 u78 78),Z1009,Z1009⟩,⟨(R u107 Z1828 107),(R (R Z5154 u78 78) u96 96),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2527 49),(R (R Z6945 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z264,Z3493,Z264,Z264⟩,⟨(R (R u23 Z1172 23) u24 24),(R (R (R Z4741 u12 12) u76 76) u96 96),(R (R u23 Z1172 23) u24 24),(R (R u23 Z1172 23) u24 24)⟩,⟨Z2018,(R Z5381 u96 96),Z2018,Z2018⟩,⟨Z2678,(R Z7178 u16 16),Z2678,Z2678⟩⟩,⟨⟨(R u88 Z396 88),Z3756,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1362,(R (R Z4934 u12 12) u76 76),Z1362,Z1362⟩,⟨Z2177,(R Z5818 u38 38),Z2177,Z2177⟩,⟨(R Z2835 u87 87),(R (R Z7362 u16 16) u30 30),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z756,(R (R (R Z4050 u12 12) u76 76) u78 78),Z756,Z756⟩,⟨Z1572,(R (R (R Z5029 u12 12) u38 38) u76 76),Z1572,Z1572⟩,⟨(R u109 Z2320 109),Z6694,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2997,(R (R Z7530 u64 64) u128 128),Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3263,(R (R Z7802 u64 64) u128 128),(R u1 Z100 1)⟩,⟨(R u88 Z1033 88),Z4448,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1873,(R Z5174 u78 78),Z1873,Z1873⟩,⟨Z2574,(R Z7007 u30 30),Z2574,Z2574⟩⟩,⟨⟨(R Z297 u78 78),Z3572,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u29 Z1267 29),Z4775,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2054,(R Z5611 u96 96),Z2054,Z2054⟩,⟨(R u113 Z2725 113),Z7246,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z466,Z3800,Z466,Z466⟩,⟨Z1394,(R (R Z4954 u12 12) u76 76),Z1394,Z1394⟩,⟨(R u43 Z2214 43),Z6034,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2867,(R Z7386 u16 16),Z2867,Z2867⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4083 u12 12) u76 76) u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1588 29),(R (R Z5045 u12 12) u76 76),(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u109 Z2356 109),Z6779,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u107 Z3044 107),(R Z7597 u30 30),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨Z173,Z3373,(R (R Z7848 u64 64) u128 128),Z173⟩,⟨Z1102,(R Z4586 u96 96),Z1102,Z1102⟩,⟨Z1889,Z5206,Z1889,Z1889⟩,⟨Z2634,Z7076,Z2634,Z2634⟩⟩,⟨⟨Z331,Z3619,Z331,Z331⟩,⟨Z1322,(R Z4867 u96 96),Z1322,Z1322⟩,⟨Z2080,(R Z5755 u96 96),Z2080,Z2080⟩,⟨Z2771,(R Z7296 u16 16),Z2771,Z2771⟩⟩,⟨⟨(R u43 Z528 43),Z3854,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1415,(R (R Z4985 u12 12) u76 76),Z1415,Z1415⟩,⟨(R u107 Z2236 107),(R Z6270 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2942,Z7434,Z2942,Z2942⟩⟩,⟨⟨Z921,(R (R Z4105 u12 12) u76 76),Z921,Z921⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R Z5066 u78 78),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R Z2456 u64 64),Z6843,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3100 u128 128),(R (R Z7632 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3181 u30 30) u64 64),(R (R Z7747 u64 64) u128 128),(R u65 Z31 65)⟩,⟨Z986,(R Z4156 u78 78),Z986,Z986⟩,⟨Z1779,(R Z5129 u78 78),Z1779,Z1779⟩,⟨(R u113 Z2511 113),(R Z6908 u30 30),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3455,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1141,Z4700,Z1141,Z1141⟩,⟨Z1988,Z5303,Z1988,Z1988⟩,⟨Z2663,(R (R (R Z7144 u30 30) u64 64) u128 128),Z2663,Z2663⟩⟩,⟨⟨(R u88 Z382 88),Z3708,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1349,(R (R (R Z4920 u12 12) u76 76) u78 78),Z1349,Z1349⟩,⟨Z2101,(R Z5780 u96 96),Z2101,Z2101⟩,⟨(R u23 Z2797 23),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z3883,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R (R Z1465 u76 76) u96 96),(R (R (R Z5017 u12 12) u76 76) u96 96),(R (R Z1465 u76 76) u96 96),(R (R Z1465 u76 76) u96 96)⟩,⟨(R u45 Z2300 45),(R Z6582 u30 30),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2985,(R (R Z7478 u64 64) u128 128),Z2985,Z2985⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3232 u64 64),(R Z7784 u30 30),(R u65 Z64 65)⟩,⟨Z1019,Z4220,Z1019,Z1019⟩,⟨Z1849,(R Z5158 u78 78),Z1849,Z1849⟩,⟨(R u49 Z2531 49),(R (R Z6970 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z271 u38 38),Z3505,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u88 Z1243 88),(R (R Z4745 u12 12) u76 76),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z2029,Z5476,Z2029,Z2029⟩,⟨(R u49 Z2686 49),Z7191,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z401,Z3761,Z401,Z401⟩,⟨Z1371,(R (R Z4939 u12 12) u76 76),Z1371,Z1371⟩,⟨Z2197,(R Z5837 u38 38),Z2197,Z2197⟩,⟨(R Z2839 u87 87),(R (R Z7366 u16 16) u30 30),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z772,(R (R Z4058 u12 12) u76 76),Z772,Z772⟩,⟨(R u29 Z1576 29),(R (R (R Z5033 u12 12) u38 38) u76 76),(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u109 Z2324 109),(R Z6722 u30 30),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u43 Z3009 43),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3322,(R (R Z7807 u64 64) u128 128),(R u65 Z118 65)⟩,⟨Z1042,Z4480,Z1042,Z1042⟩,⟨Z1877,(R Z5180 u78 78),Z1877,Z1877⟩,⟨(R u49 Z2588 49),(R (R Z7026 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z307,Z3585,Z307,Z307⟩,⟨(R Z1302 u93 93),Z4810,(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨Z2058,(R Z5617 u38 38),Z2058,Z2058⟩,⟨Z2736,(R (R Z7256 u64 64) u128 128),Z2736,Z2736⟩⟩,⟨⟨Z478,Z3816,Z478,Z478⟩,⟨Z1399,(R (R Z4959 u12 12) u76 76),Z1399,Z1399⟩,⟨(R u43 Z2223 43),Z6094,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u88 Z2873 88),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4087 u12 12) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u23 Z1592 23),(R (R Z5049 u12 12) u76 76),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u109 Z2361 109),Z6788,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3073 u64 64),(R Z7601 u30 30),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨Z180,Z3380,Z180,Z180⟩,⟨(R u88 Z1122 88),Z4608,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u109 Z1918 109),Z5217,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2639,(R Z7098 u30 30),Z2639,Z2639⟩⟩,⟨⟨Z344,Z3635,Z344,Z344⟩,⟨(R Z1330 u30 30),(R Z4879 u38 38),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2084,(R Z5760 u96 96),Z2084,Z2084⟩,⟨Z2775,(R Z7302 u16 16),Z2775,Z2775⟩⟩,⟨⟨(R u107 Z551 107),Z3861,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1422,(R (R Z4989 u12 12) u76 76),Z1422,Z1422⟩,⟨(R u107 Z2241 107),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2957,(R Z7444 u30 30),Z2957,Z2957⟩⟩,⟨⟨Z931,(R (R Z4109 u12 12) u76 76),Z931,Z931⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5072 u78 78),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6850 u30 30),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3104 u128 128),Z7695,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37113 ok37113)
