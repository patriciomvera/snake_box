import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s41049 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 114852675792886373586534460) (lf 9445579723841686962196) (lf 57349)) (node (lf 125906229502117) (lf 13087637600) (lf 125906229502117) (lf 125906229502117)) (node (lf 140200686117047) (lf 900825489194156062) (lf 140200686117047) (lf 140200686117047)) (node (lf 6510321749) (lf 122606553235492) (lf 6510321749) (lf 6510321749))) (node (node (lf 13490004103) (lf 3195149) (lf 9002947946860493013028) (lf 13490004103)) (node (lf 10994736874783047434250) (lf 9297870661063897497616) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 99135754527527676485877828) (lf 9298275998224501112872) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577798375) (lf 14966161464) (lf 16577798375) (lf 16577798375))) (node (node (lf 113811198713999) (lf 3260741) (lf 134148203675696) (lf 113811198713999)) (node (lf 63225610018867) (lf 1134999473395925020) (lf 63225610018867) (lf 63225610018867)) (node (lf 100949364644900102929465358) (lf 1144013269855109172) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1144045712696787118) (lf 7674584199774221926408) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 1237139) (lf 3449251) (lf 114356457701432) (lf 1237139)) (node (lf 93696104730988573316399126) (lf 116554675683356) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 729171) (lf 950336496316022792) (lf 729171) (lf 729171)) (node (lf 9298276040563618382004) (lf 1044912086343680012) (lf 9298276040563618382004) (lf 9298276040563618382004)))) (node (node (node (lf 1089541) (lf 115457138711704186097745982) (lf 747687701855387684) (lf 1089541)) (node (lf 127005875314855) (lf 113262785462350) (lf 127005875314855) (lf 127005875314855)) (node (lf 140750441922748) (lf 9150503881753393463326) (lf 140750441922748) (lf 140750441922748)) (node (lf 778319) (lf 1071979318001647654) (lf 778319) (lf 778319))) (node (node (lf 9597722763) (lf 3440927) (lf 801731996895559718) (lf 9597722763)) (node (lf 95119165653132) (lf 810727104206766096) (lf 95119165653132) (lf 95119165653132)) (node (lf 128107668971721) (lf 139650863038590) (lf 128107668971721) (lf 128107668971721)) (node (lf 108807751456828358694338600) (lf 1153024867290570812) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1140973581) (lf 3457359) (lf 114356457701424) (lf 1140973581)) (node (lf 33538930286643) (lf 105564793585692) (lf 33538930286643) (lf 33538930286643)) (node (lf 1712209) (lf 1144014369366736950) (lf 1712209) (lf 1712209)) (node (lf 8657936433) (lf 1098953083654111240) (lf 8657936433) (lf 8657936433))) (node (node (lf 14496727176) (lf 3506559) (lf 9445615774628938547260) (lf 14496727176)) (node (lf 1405189058262892584) (lf 7600815249972386922526) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 1728663) (lf 1071979315988381704) (lf 1728663) (lf 1728663)) (node (lf 17114783927) (lf 9445831921022773657612) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 13221601413) (lf 70927023841401) (lf 1071946878650023972) (lf 13221601413)) (node (lf 31339370061863) (lf 138551552344160) (lf 31339370061863) (lf 31339370061863)) (node (lf 117111747322053) (lf 9372062969021915398174) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925349) (lf 14965735472) (lf 1925349) (lf 1925349))) (node (node (lf 9887797112474035109892) (lf 3195179) (lf 8781695105466144456742) (lf 9887797112474035109892)) (node (lf 25841409253391) (lf 927820694518611984) (lf 25841409253391) (lf 25841409253391)) (node (lf 13758980235) (lf 7822239238048180518958) (lf 13758980235) (lf 13758980235)) (node (lf 7315742763) (lf 127557509677160) (lf 7315742763) (lf 7315742763))) (node (node (lf 82209907429028706310520840) (lf 3318163) (lf 1071954575231483954) (lf 82209907429028706310520840)) (node (lf 33538661720085) (lf 105565330522140) (lf 33538661720085) (lf 33538661720085)) (node (lf 53331750363153) (lf 116561118232660) (lf 53331750363153) (lf 53331750363153)) (node (lf 16443662515) (lf 9445588724443871952904) (lf 16443662515) (lf 16443662515))) (node (node (lf 1302559) (lf 12885188636) (lf 9445669822222513602628) (lf 1302559)) (node (lf 855787295240175770) (lf 1135001674701570078) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 16711885013) (lf 1004393985898496014) (lf 16711885013) (lf 16711885013)) (node (lf 141303956283609) (lf 1152999578523238414) (lf 141303956283609) (lf 141303956283609)))) (node (node (node (lf 13355835527) (lf 1157564759124410560) (lf 90167201693732) (lf 13355835527)) (node (lf 89464347826477860678582308) (lf 79171279880208) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 6912811079) (lf 900825489865244712) (lf 6912811079) (lf 6912811079)) (node (lf 7852564549) (lf 140752454680624) (lf 7852564549) (lf 7852564549))) (node (node (lf 43432789811215) (lf 3506487) (lf 1153014971686027306) (lf 43432789811215)) (node (lf 131403384971407) (lf 927828389891653660) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912724082829) (lf 1135002771931267118) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735143) (lf 5239505895649074839560) (lf 8523735143) (lf 8523735143))) (node (node (lf 12013723795) (lf 3211631) (lf 1071954575231909938) (lf 12013723795)) (node (lf 1098981675319574692) (lf 139650862661660) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1728659) (lf 927853679867445324) (lf 1728659) (lf 1728659)) (node (lf 136905641320629) (lf 666609717912698892) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 303139) (lf 878300893987373086) (lf 9445804950002544263272) (lf 303139)) (node (lf 16980091053) (lf 7527082316872943042590) (lf 16980091053) (lf 16980091053)) (node (lf 1810643) (lf 950362885400789012) (lf 1810643) (lf 1810643)) (node (lf 16980599019) (lf 1071938082557001748) (lf 16980599019) (lf 16980599019))))) (node (node (node (node (lf 548871) (lf 141304224719037) (lf 9002947938064399990804) (lf 548871)) (node (lf 1026919682362613892) (lf 107215270035502) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 12819292319) (lf 105563720253470) (lf 12819292319) (lf 12819292319)) (node (lf 6241820749) (lf 1153037514090479652) (lf 6241820749) (lf 6241820749))) (node (node (lf 11342520453) (lf 3244303) (lf 1098968476817391652) (lf 11342520453)) (node (lf 11611234443) (lf 783720902826508304) (lf 11611234443) (lf 11611234443)) (node (lf 99135754527527676485861384) (lf 819750801236213806) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040911047) (lf 140752454680632) (lf 16040911047) (lf 16040911047))) (node (node (lf 96217938911367) (lf 3408201) (lf 1044938474622779440) (lf 96217938911367)) (node (lf 11289920812058490978322) (lf 100067101294620) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 114912858300559) (lf 927847088569040950) (lf 114912858300559) (lf 114912858300559)) (node (lf 8657952877) (lf 747672308692598792) (lf 8657952877) (lf 8657952877))) (node (node (lf 10671546515) (lf 3219847) (lf 127550597431352) (lf 10671546515)) (node (lf 855784546461073558) (lf 136347495694364) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 680007) (lf 950352988990685192) (lf 680007) (lf 680007)) (node (lf 8523817079) (lf 7674692288364302270476) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1409392645) (lf 141304358985967) (lf 9002758795676143108132) (lf 1409392645)) (node (lf 127005338427527) (lf 13087801440) (lf 127005338427527) (lf 127005338427527)) (node (lf 17181450428) (lf 927828391100006430) (lf 17181450428) (lf 17181450428)) (node (lf 2089183) (lf 122606955397162) (lf 2089183) (lf 2089183))) (node (node (lf 10403045515) (lf 3178789) (lf 1044926379994841126) (lf 10403045515)) (node (lf 1433647) (lf 900825488254631952) (lf 1433647) (lf 1433647)) (node (lf 8560262142083443769540) (lf 112161729544268) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136904835899593) (lf 1071979319612260414) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 26939175854089) (lf 3391829) (lf 127550597431344) (lf 26939175854089)) (node (lf 33538661834789) (lf 95663954444316) (lf 33538661834789) (lf 33538661834789)) (node (lf 44535523155985) (lf 109964048465992) (lf 44535523155985) (lf 44535523155985)) (node (lf 8657707057) (lf 9002812823478508863496) (lf 8657707057) (lf 8657707057))) (node (node (lf 10671579283) (lf 878297594512916496) (lf 9445669817824467091516) (lf 10671579283)) (node (lf 16845889725) (lf 9297915704756752678942) (lf 16845889725) (lf 16845889725)) (node (lf 2023623) (lf 116007872364556) (lf 2023623) (lf 2023623)) (node (lf 70926621122665) (lf 8560054940210190172174) (lf 70926621122665) (lf 70926621122665)))) (node (node (node (lf 7231862348606289805445) (lf 70927023808609) (lf 6936777502612443775012) (lf 7231862348606289805445)) (node (lf 57728185999399) (lf 1144052856904466556) (lf 57728185999399) (lf 57728185999399)) (node (lf 117111478853765) (lf 94569275064360) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990887) (lf 116011630624816) (lf 1990887) (lf 1990887))) (node (node (lf 112711552835723) (lf 3457327) (lf 846770192460939306) (lf 112711552835723)) (node (lf 61027123585063) (lf 1143993478645809168) (lf 61027123585063) (lf 61027123585063)) (node (lf 8634004080183119200394) (lf 918839888777412654) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846282987) (lf 1099005866588143720) (lf 16846282987) (lf 16846282987))) (node (node (lf 114908697043081) (lf 3473761) (lf 8781496953679609561138) (lf 114908697043081)) (node (lf 93091568025198314593222676) (lf 954863182198259740) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 114912858316945) (lf 136352327729248) (lf 114912858316945) (lf 114912858316945)) (node (lf 66528306159701) (lf 8781587002582412951560) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 105014031999119) (lf 112163272884252) (lf 1071964470836559940) (lf 105014031999119)) (node (lf 1126003272882405530) (lf 864786796570329118) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 2040025) (lf 1004406080526581774) (lf 2040025) (lf 2040025)) (node (lf 1153058410315284712) (lf 7674584206371291693076) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 1122313) (lf 3187075) (lf 7674692301558441803812) (lf 1122313)) (node (lf 128104447385737) (lf 6198817656675055681552) (lf 128104447385737) (lf 128104447385737)) (node (lf 13490512007) (lf 105564391342120) (lf 13490512007) (lf 13490512007)) (node (lf 15638241477) (lf 1098994319501459506) (lf 15638241477) (lf 15638241477))) (node (node (lf 81604190059559036492267526) (lf 3277113) (lf 936846584397054000) (lf 81604190059559036492267526)) (node (lf 131404458745999) (lf 1134993975837704220) (lf 131404458745999) (lf 131404458745999)) (node (lf 121510062301325) (lf 900825490670551092) (lf 121510062301325) (lf 121510062301325)) (node (lf 69826438094895) (lf 7674476113383164837896) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 46732801187861) (lf 3441009) (lf 9445831941913494585394) (lf 46732801187861)) (node (lf 34638441930803) (lf 1117002666804314140) (lf 34638441930803) (lf 34638441930803)) (node (lf 102762089264516544363790356) (lf 1144026463994642508) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104933028069) (lf 8560027917512914272268) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1351717) (lf 107215269904414) (lf 9445831974898843418734) (lf 1351717)) (node (lf 139100905971885) (lf 9150395795362336374814) (lf 139100905971885) (lf 139100905971885)) (node (lf 1827027) (lf 1004393987374891044) (lf 1827027) (lf 1827027)) (node (lf 2089211) (lf 6936777493816350752788) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 1597573) (lf 1153060609606975676) (lf 9445777882225291624468) (lf 1597573)) (node (lf 56628540203047) (lf 1144021519413788718) (lf 56628540203047) (lf 56628540203047)) (node (lf 17114325151) (lf 7600959365160463040542) (lf 17114325151) (lf 17114325151)) (node (lf 6241755165) (lf 122606687027238) (lf 6241755165) (lf 6241755165))) (node (node (lf 13490069641) (lf 3178773) (lf 9445498668943998795814) (lf 13490069641)) (node (lf 15772016811) (lf 900814493138354192) (lf 15772016811) (lf 15772016811)) (node (lf 128107132035271) (lf 98967590010932) (lf 128107132035271) (lf 128107132035271)) (node (lf 9076870068535266164902) (lf 103361341448252) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 6420178585566483398790) (lf 3375437) (lf 936853181466918960) (lf 6420178585566483398790)) (node (lf 133602945179827) (lf 113261241024540) (lf 133602945179827) (lf 133602945179827)) (node (lf 113813078204559) (lf 1135012671428460598) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449944145) (lf 747672312182259720) (lf 7449944145) (lf 7449944145))) (node (node (lf 12282159239) (lf 3441021) (lf 134148204101688) (lf 12282159239)) (node (lf 1107989974220062870) (lf 1144052852273938460) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 103367511432038938879508502) (lf 950362884595482632) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8523800631) (lf 9445579719443640451084) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 4630683653) (lf 140204578889967) (lf 9002776810074652622884) (lf 4630683653)) (node (lf 1035923583082487942) (lf 109964249792584) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1630403) (lf 954849988864278558) (lf 1630403) (lf 1630403)) (node (lf 843877) (lf 950363986388828202) (lf 843877) (lf 843877))) (node (node (lf 13624500363) (lf 3309861) (lf 846767996659007526) (lf 13624500363)) (node (lf 61026184060971) (lf 105562780729360) (lf 61026184060971) (lf 61026184060971)) (node (lf 8560262142083443769480) (lf 138550008840288) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1117020816129425608) (lf 122608700719172) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1140957193) (lf 3539285) (lf 130849266565168) (lf 1140957193)) (node (lf 64324987412517) (lf 819754091852234780) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510223439) (lf 112163071721548) (lf 6510223439) (lf 6510223439)) (node (lf 13577380159482652917808) (lf 74774038904840) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 1269899) (lf 79171280199696) (lf 1098981670956924988) (lf 1269899)) (node (lf 16845873323) (lf 819749700785061918) (lf 16845873323) (lf 16845873323)) (node (lf 1777753) (lf 1004406080392364044) (lf 1777753) (lf 1777753)) (node (lf 113643749955258445950812216) (lf 9002812826777043746830) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 2617368583) (lf 8658067553) (lf 8560090981101837107236) (lf 2617368583)) (node (lf 57727649128485) (lf 783705503086903312) (lf 57727649128485) (lf 57727649128485)) (node (lf 125907840311429) (lf 7600842277067709333544) (lf 125907840311429) (lf 125907840311429)) (node (lf 1990851) (lf 127558314950704) (lf 1990851) (lf 1990851))) (node (node (lf 112711552835717) (lf 3244337) (lf 9445534699940041080874) (lf 112711552835717)) (node (lf 91277957943850287122169870) (lf 756691601501437980) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 59928820162573) (lf 1116998272382074926) (lf 59928820162573) (lf 59928820162573)) (node (lf 1126030764498567338) (lf 130856849883244) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 114358941237388) (lf 3195235) (lf 9445588747533616136242) (lf 114358941237388)) (node (lf 99517816152213) (lf 1144014369366392860) (lf 99517816152213) (lf 99517816152213)) (node (lf 114912791199888) (lf 1144050657679884408) (lf 114912791199888) (lf 114912791199888)) (node (lf 66528306044981) (lf 639588116121894924) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 999903581552427150) (lf 6442999836) (lf 8781695128555888640080) (lf 999903581552427150)) (node (lf 173726931255324) (lf 7822203200455068467230) (lf 173726931255324) (lf 173726931255324)) (node (lf 761883) (lf 116008007073806) (lf 761883) (lf 761883)) (node (lf 1153058410180968664) (lf 9445480644649884631060) (lf 1153058410180968664) (lf 1153058410180968664)))) (node (node (node (lf 79791760605864921497911300) (lf 3350935) (lf 9002857874867945439268) (lf 79791760605864921497911300)) (node (lf 1044928033423917192) (lf 6715326490739862650896) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8486430125394151096454) (lf 900812290893873192) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15369543845) (lf 116011093688376) (lf 15369543845) (lf 15369543845))) (node (node (lf 87420906365067) (lf 3277117) (lf 1098976173398310960) (lf 87420906365067)) (node (lf 1071961176664260750) (lf 810740295393411100) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 936861435992506508) (lf 1135012671294242868) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 131407411798191) (lf 7674485120582419595272) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 12147925139) (lf 3391859) (lf 103361341259832) (lf 12147925139)) (node (lf 34638441930775) (lf 112156629106716) (lf 34638441930775) (lf 34638441930775)) (node (lf 134704738771141) (lf 1135023662652194900) (lf 134704738771141) (lf 134704738771141)) (node (lf 136905641205941) (lf 76969572433932) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 88255274414891845003001860) (lf 954870333990141982) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 69823216672799) (lf 7379517371482252951582) (lf 69823216672799) (lf 69823216672799)) (node (lf 1728715) (lf 1004400584444756004) (lf 1728715) (lf 1728715)) (node (lf 68727732019261) (lf 936830091722686484) (lf 68727732019261) (lf 68727732019261))))) (node (node (node (node (lf 1204363) (lf 1153060609204125884) (lf 9445804903823055896596) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 918841538581725238) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 140200551768223) (lf 9298059819944828796958) (lf 140200551768223) (lf 140200551768223)) (node (lf 16980353229) (lf 1004417077253636134) (lf 16980353229) (lf 16980353229))) (node (node (lf 1138699) (lf 3391773) (lf 1044926379994775590) (lf 1138699)) (node (lf 103915460059277) (lf 6715398548333900709904) (lf 103915460059277) (lf 103915460059277)) (node (lf 128107132035269) (lf 113262583971918) (lf 128107132035269) (lf 128107132035269)) (node (lf 8121032777) (lf 1071972722408276028) (lf 8121032777) (lf 8121032777))) (node (node (lf 7600842271574581174406) (lf 3490125) (lf 107759387836464) (lf 7600842271574581174406)) (node (lf 16308953267) (lf 138550008840220) (lf 16308953267) (lf 16308953267)) (node (lf 8191291231262545068174) (lf 927841585239539766) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8657936489) (lf 846751500763267080) (lf 8657936489) (lf 8657936489))) (node (node (lf 118757323341960) (lf 3383707) (lf 855787290541670460) (lf 118757323341960)) (node (lf 66524279119913) (lf 6715371534432717832222) (lf 66524279119913) (lf 66524279119913)) (node (lf 2023641) (lf 1004417075240370184) (lf 2023641) (lf 2023641)) (node (lf 16712130743) (lf 9445669791436188024844) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 11074084997) (lf 9445881521099197104318) (lf 882795691481890852) (lf 11074084997)) (node (lf 26940786663461) (lf 113262784675918) (lf 26940786663461) (lf 26940786663461)) (node (lf 55530505183301) (lf 1116979577060327454) (lf 55530505183301) (lf 55530505183301)) (node (lf 843843) (lf 116009886122026) (lf 843843) (lf 843843))) (node (node (lf 9887580933094851559428) (lf 3227943) (lf 9445588740936546369574) (lf 9887580933094851559428)) (node (lf 34637904994319) (lf 7527172381168909221904) (lf 34637904994319) (lf 34637904994319)) (node (lf 7181295691) (lf 6715425586424339398702) (lf 7181295691) (lf 7181295691)) (node (lf 1117020816129196200) (lf 116012436258896) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 44533509398541) (lf 3473751) (lf 1153055653616320560) (lf 44533509398541)) (node (lf 64325524332597) (lf 98962489376796) (lf 64325524332597) (lf 64325524332597)) (node (lf 5436448841) (lf 113262583349326) (lf 5436448841) (lf 5436448841)) (node (lf 7852679219) (lf 846751503984590856) (lf 7852679219) (lf 7852679219))) (node (node (lf 4093878293) (lf 13087637532) (lf 9445669818923978719294) (lf 4093878293)) (node (lf 12819194011) (lf 927836091842150430) (lf 12819194011) (lf 12819194011)) (node (lf 6510288969) (lf 122604942622732) (lf 6510288969) (lf 6510288969)) (node (lf 141303956300021) (lf 1152999578522812430) (lf 141303956300021) (lf 141303956300021)))) (node (node (node (lf 11208302727) (lf 141304358969537) (lf 9445534696641506197540) (lf 11208302727)) (node (lf 31339370061833) (lf 900799095143366672) (lf 31339370061833) (lf 31339370061833)) (node (lf 8412670170696942895236) (lf 810740298346299432) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258149) (lf 130856849883184) (lf 7047258149) (lf 7047258149))) (node (node (lf 918828891447050372) (lf 3227955) (lf 9002857878166480322602) (lf 918828891447050372)) (node (lf 96218744414351) (lf 819741997224149020) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827885064449117683724) (lf 918829987938271278) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7315693645) (lf 1099009165928333422) (lf 7315693645) (lf 7315693645))) (node (node (lf 3422724115) (lf 3244397) (lf 9445669812326908952626) (lf 3422724115)) (node (lf 134702859460773) (lf 116561118134300) (lf 134702859460773) (lf 134702859460773)) (node (lf 942163) (lf 927851480844189768) (lf 942163) (lf 942163)) (node (lf 112434676557187077582389300) (lf 6124985642184786214924) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 6509813777) (lf 139651063988252) (lf 9445804936808404729936) (lf 6509813777)) (node (lf 12953559213) (lf 9371729702649489375262) (lf 12953559213) (lf 12953559213)) (node (lf 614427) (lf 950349691261059092) (lf 614427) (lf 614427)) (node (lf 8523833459) (lf 846758097833033748) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 9731907719) (lf 3227913) (lf 7674728330355460833316) (lf 9731907719)) (node (lf 1342097980609806346) (lf 7600770206279531741200) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 57729796874309) (lf 954855486422417448) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927719) (lf 122609505796152) (lf 7449927719) (lf 7449927719))) (node (node (lf 96216999387271) (lf 3547567) (lf 114354578456624) (lf 96216999387271)) (node (lf 3288719377) (lf 927833887449874460) (lf 3288719377) (lf 3288719377)) (node (lf 1695823) (lf 927840485727911988) (lf 1695823) (lf 1695823)) (node (lf 140203773255855) (lf 738665108900970504) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 14295670933) (lf 3252619) (lf 1044939574134423608) (lf 14295670933)) (node (lf 93694038668630720082395158) (lf 113256140750876) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9003002018649834406084) (lf 9372081013107238862932) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104664330421) (lf 801717703244398604) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 125905692598437) (lf 1144021518340046878) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953575599) (lf 819742000042917918) (lf 12953575599) (lf 12953575599)) (node (lf 1663131) (lf 1004406082002976804) (lf 1663131) (lf 1663131)) (node (lf 114852675792889672658419804) (lf 7674692292762348781588) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))))) (node (node (node (node (node (lf 90117) (lf 141304224768245) (lf 9445615752638705991700) (lf 90117)) (node (lf 810742502202318980) (lf 138551552737404) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 140200686117039) (lf 918839887703670814) (lf 140200686117039) (lf 140200686117039)) (node (lf 6510321741) (lf 1071979317867429924) (lf 6510321741) (lf 6510321741))) (node (node (lf 9731907717) (lf 3244301) (lf 9445669804630327558180) (lf 9731907717)) (node (lf 11745468587) (lf 9371657637358869921808) (lf 11745468587) (lf 11745468587)) (node (lf 99135164195684672269221896) (lf 9372062974519473537064) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638257863) (lf 130856849883192) (lf 15638257863) (lf 15638257863))) (node (node (lf 96217938911371) (lf 3293509) (lf 140746078748720) (lf 96217938911371)) (node (lf 11289650596080848748562) (lf 1144006672784883740) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 100949364644900102929432590) (lf 9372080995515052818484) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1144045712428351662) (lf 8560027915313891016712) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1302679) (lf 3473785) (lf 1071971067906097208) (lf 1302679)) (node (lf 105015642841255) (lf 1117009263874179100) (lf 105015642841255) (lf 105015642841255)) (node (lf 729159) (lf 1004380791356112904) (lf 729159) (lf 729159)) (node (lf 9150688575524852891828) (lf 1098955282677432332) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 872488965) (lf 115457138711701987074490430) (lf 6936723459416915230756) (lf 872488965)) (node (lf 127004935774343) (lf 116561320345684) (lf 127004935774343) (lf 127004935774343)) (node (lf 140750441922748) (lf 9298077834343338311710) (lf 140750441922748) (lf 140750441922748)) (node (lf 1040479) (lf 1098994318696153126) (lf 1040479) (lf 1040479))) (node (node (lf 10403029131) (lf 3473695) (lf 846767993437749286) (lf 10403029131)) (node (lf 103365704237196) (lf 864791193677381648) (lf 103365704237196) (lf 103365704237196)) (node (lf 119311039013001) (lf 927851485944463432) (lf 119311039013001) (lf 119311039013001)) (node (lf 136904835915977) (lf 1153044112770859068) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 26939175854093) (lf 3490127) (lf 1071971067906097200) (lf 26939175854093)) (node (lf 31339638579237) (lf 900815587817930780) (lf 31339638579237) (lf 31339638579237)) (node (lf 44535523156041) (lf 918844288031883336) (lf 44535523156041) (lf 44535523156041)) (node (lf 7315529777) (lf 1152996279987863560) (lf 7315529777) (lf 7315529777))) (node (node (lf 1269787) (lf 3539327) (lf 8560226102284798001212) (lf 1269787)) (node (lf 12819341491) (lf 7822176178857304195102) (lf 12819341491) (lf 12819341491)) (node (lf 1827015) (lf 1098994316682887176) (lf 1827015) (lf 1827015)) (node (lf 16577781943) (lf 6567779558648170446862) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 11074183301) (lf 8658083965) (lf 1098968476816900132) (lf 11074183301)) (node (lf 26940786663433) (lf 139651063988320) (lf 26940786663433) (lf 26940786663433)) (node (lf 125907840344261) (lf 9372080983420424912926) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990885) (lf 116011093688368) (lf 1990885) (lf 1990885))) (node (node (lf 9887797112474236461060) (lf 3244331) (lf 9445777892120896274470) (lf 9887797112474236461060)) (node (lf 61026049810471) (lf 954842292282884112) (lf 61026049810471) (lf 61026049810471)) (node (lf 15772278987) (lf 819750796135940142) (lf 15772278987) (lf 15772278987)) (node (lf 8255299691) (lf 127558314983528) (lf 8255299691) (lf 8255299691))) (node (node (lf 79724190736521) (lf 3375457) (lf 1098976173398360114) (lf 79724190736521)) (node (lf 64325524299813) (lf 900819985864507420) (lf 64325524299813) (lf 64325524299813)) (node (lf 5436416017) (lf 1117009268706312276) (lf 5436416017) (lf 5436416017)) (node (lf 16577880243) (lf 7674728314962298044424) (lf 16577880243) (lf 16577880243))) (node (node (lf 4228112399) (lf 12885450780) (lf 1044942872938086468) (lf 4228112399)) (node (lf 1126004373065187498) (lf 1144008873956327454) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1777877) (lf 950352989393338382) (lf 1777877) (lf 1777877)) (node (lf 136905641238745) (lf 6567779561946705330196) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 11208417415) (lf 141304291885248) (lf 1071946878650089508) (lf 11208417415)) (node (lf 92919941079177) (lf 1116971880478375952) (lf 92919941079177) (lf 92919941079177)) (node (lf 4899528711) (lf 918839888374759464) (lf 4899528711) (lf 4899528711)) (node (lf 7852564517) (lf 116010422566962) (lf 7852564517) (lf 7852564517))) (node (node (lf 43433863553039) (lf 3522871) (lf 9445831937515448074282) (lf 43433863553039)) (node (lf 105015105872015) (lf 954849988058529820) (lf 105015105872015) (lf 105015105872015)) (node (lf 112713566560397) (lf 1144009971320225838) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523735119) (lf 630578717843881992) (lf 8523735119) (lf 8523735119))) (node (node (lf 12013756563) (lf 3285391) (lf 1098976173398786098) (lf 12013756563)) (node (lf 1098981675319574676) (lf 927851479636181020) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1744981) (lf 954875277631717452) (lf 1744981) (lf 1744981)) (node (lf 139104664576213) (lf 9445399575458545303564) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 319523) (lf 878301993499017246) (lf 9445831971600308535400) (lf 319523)) (node (lf 106115557138605) (lf 7600869293167915466782) (lf 106115557138605) (lf 106115557138605)) (node (lf 1810635) (lf 1044951121959649300) (lf 1810635) (lf 1810635)) (node (lf 2072827) (lf 1098959680723877908) (lf 2072827) (lf 2072827))))) (node (node (node (node (lf 1106053) (lf 141304224522429) (lf 1044916484659019796) (lf 1106053)) (node (lf 1026919682631049348) (lf 918841538044854318) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 17114325175) (lf 1116998271308333086) (lf 17114325175) (lf 17114325175)) (node (lf 8389369941) (lf 1153044111160246308) (lf 8389369941) (lf 8389369941))) (node (node (lf 13490004101) (lf 3260687) (lf 1153011673151143972) (lf 13490004101)) (node (lf 15772000427) (lf 810742500590780432) (lf 15772000427) (lf 15772000427)) (node (lf 114912455614661) (lf 105564794617902) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911015) (lf 950367286131720252) (lf 16040911015) (lf 16040911015))) (node (node (lf 113810124955783) (lf 3424585) (lf 103361341259824) (lf 113810124955783)) (node (lf 11289920813158002606098) (lf 12886310940) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 131405666967751) (lf 954868686333313078) (lf 131405666967751) (lf 131405666967751)) (node (lf 7449976913) (lf 6936723444023752441864) (lf 7449976913) (lf 7449976913))) (node (node (lf 12282159251) (lf 3375485) (lf 1071984262045827128) (lf 12282159251)) (node (lf 1107989974220161190) (lf 138546787385372) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 974919) (lf 116007603929096) (lf 974919) (lf 974919)) (node (lf 8121147447) (lf 8560136003903971360780) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 2483134469) (lf 141304358953199) (lf 9445480653445977653284) (lf 2483134469)) (node (lf 127005875298439) (lf 136352529645688) (lf 127005875298439) (lf 127005875298439)) (node (lf 565315) (lf 9150512888952648220702) (lf 565315) (lf 565315)) (node (lf 1826975) (lf 950357389318963242) (lf 1826975) (lf 1826975))) (node (node (lf 11476787339) (lf 3195173) (lf 1098969576328593446) (lf 11476787339)) (node (lf 26941189349415) (lf 918839886764146704) (lf 26941189349415) (lf 26941189349415)) (node (lf 7969930299079227113608) (lf 113261241172046) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136904835899561) (lf 950373883738456132) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 44531361898505) (lf 3424597) (lf 1071984262045827120) (lf 44531361898505)) (node (lf 33538661834773) (lf 1116988373152940060) (lf 33538661834773) (lf 33538661834773)) (node (lf 53331750412361) (lf 1117002671636545608) (lf 53331750412361) (lf 53331750412361)) (node (lf 13577380159482921549904) (lf 846751500763332616) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 10671579275) (lf 810727101253836816) (lf 1044938474891575356) (lf 10671579275)) (node (lf 12685041835) (lf 9371702681051725103134) (lf 12685041835) (lf 12685041835)) (node (lf 1630359) (lf 122604942131212) (lf 1630359) (lf 1630359)) (node (lf 66528306077753) (lf 846754799298150414) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 1105927) (lf 8658083937) (lf 7010564478907416199204) (lf 1105927)) (node (lf 57727112241161) (lf 711647907975233552) (lf 57727112241161) (lf 57727112241161)) (node (lf 125907571875973) (lf 1116987276863143976) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892547) (lf 116012436029488) (lf 1892547) (lf 1892547))) (node (node (lf 95117487743109) (lf 3522863) (lf 1153014971685535786) (lf 95117487743109)) (node (lf 61026049777679) (lf 9298275985030361579536) (lf 61026049777679) (lf 61026049777679)) (node (lf 1679437) (lf 927847088032170030) (lf 1679437) (lf 1679437)) (node (lf 16040943819) (lf 1099005867393450088) (lf 16040943819) (lf 16040943819))) (node (node (lf 79724123619464) (lf 3490145) (lf 9002857882564526833714) (lf 79724123619464)) (node (lf 103915996995749) (lf 100062001020956) (lf 103915996995749) (lf 103915996995749)) (node (lf 114912858284177) (lf 138551351017568) (lf 114912858284177) (lf 114912858284177)) (node (lf 68727329415221) (lf 9002947931467330224136) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 999886538786652302) (lf 113262784528412) (lf 1153029265337188420) (lf 999886538786652302)) (node (lf 1126004372394033306) (lf 7379481342685233922078) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 761939) (lf 1004407180038225934) (lf 761939) (lf 761939)) (node (lf 1153058410315284696) (lf 9002749779680795328532) (lf 1153058410315284696) (lf 1153058410315284696)))) (node (node (node (lf 40134926016521) (lf 3219847) (lf 8560136017098110894116) (lf 40134926016521)) (node (lf 92919873962120) (lf 774706006990241808) (lf 92919873962120) (lf 92919873962120)) (node (lf 15503843527) (lf 1116998271979421736) (lf 15503843527) (lf 15503843527)) (node (lf 15638241445) (lf 1099000916571226162) (lf 15638241445) (lf 15638241445))) (node (node (lf 81605370723237347941498886) (lf 3178813) (lf 1044932977064558640) (lf 81605370723237347941498886)) (node (lf 855780147877691534) (lf 1144001175226662940) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 121509793800333) (lf 927847088434823220) (lf 121509793800333) (lf 121509793800333)) (node (lf 110621361574202983892762670) (lf 9445363544462503018504) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 10182836931262867980292) (lf 3457393) (lf 855787287454646328) (lf 10182836931262867980292)) (node (lf 31339772796967) (lf 1135017065582231580) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974726248130400632852) (lf 954876377143345230) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104933028053) (lf 9002749775282748817420) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10773132748219717271556) (lf 900827138461597726) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1564735) (lf 9297969747952281223198) (lf 1564735) (lf 1564735)) (node (lf 1827019) (lf 950352990869733412) (lf 1827019) (lf 1827019)) (node (lf 2056435) (lf 9002812830075578630164) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 1138823) (lf 9445872513900345000124) (lf 1071938082557493268) (lf 1138823)) (node (lf 88858040197222780681601030) (lf 107215270084660) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 105015642808479) (lf 7822320294045380313118) (lf 105015642808479) (lf 105015642808479)) (node (lf 8389369885) (lf 950362886608748582) (lf 8389369885) (lf 8389369885))) (node (node (lf 110512261177481) (lf 3227925) (lf 91263223595046) (lf 110512261177481)) (node (lf 1053937981860438154) (lf 918828891647868944) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 114912455614601) (lf 105565331488822) (lf 114912455614601) (lf 114912455614601)) (node (lf 1908841) (lf 116011094081596) (lf 1908841) (lf 1908841))) (node (node (lf 7600770206283894702214) (lf 3391821) (lf 1153025966801928240) (lf 7600770206283894702214)) (node (lf 12148170899) (lf 116559775957020) (lf 12148170899) (lf 12148170899)) (node (lf 131405532717199) (lf 1144019870683217974) (lf 131405532717199) (lf 131405532717199)) (node (lf 7449944113) (lf 9445480638052814864392) (lf 7449944113) (lf 7449944113))) (node (node (lf 10134659209) (lf 3473789) (lf 140746079174712) (lf 10134659209)) (node (lf 31339772813353) (lf 774711505487986718) (lf 31339772813353) (lf 31339772813353)) (node (lf 1777875) (lf 1004406080123928584) (lf 1777875) (lf 1777875)) (node (lf 16712130803) (lf 9445615748240659480588) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 4630814725) (lf 140204310388927) (lf 801730896981262372) (lf 4630814725)) (node (lf 1035927981128999046) (lf 112163273048140) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1663171) (lf 9150539910550412492830) (lf 1663171) (lf 1663171)) (node (lf 942181) (lf 950367284923760682) (lf 942181) (lf 942181))) (node (node (lf 7453250302387237781643) (lf 3326245) (lf 8781496947082539794470) (lf 7453250302387237781643)) (node (lf 34637904994343) (lf 1116998270368808976) (lf 34637904994343) (lf 34637904994343)) (node (lf 8560262142083443753096) (lf 139649520484448) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1117020816129425576) (lf 1098994320709419076) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 26939175837705) (lf 3359063) (lf 134148204101680) (lf 26939175837705)) (node (lf 64324987412501) (lf 105565196288028) (lf 64324987412501) (lf 64324987412501)) (node (lf 53331750412305) (lf 1135019269169315916) (lf 53331750412305) (lf 53331750412305)) (node (lf 13577380158383141290032) (lf 1152996279987929096) (lf 13577380158383141290032) (lf 13577380158383141290032))) (node (node (lf 1946378253) (lf 107212048171024) (lf 1153024867290677308) (lf 1946378253)) (node (lf 12819259563) (lf 105564660285470) (lf 12819259563) (lf 12819259563)) (node (lf 6510288981) (lf 950367282910494732) (lf 6510288981) (lf 6510288981)) (node (lf 113643491687329514818043960) (lf 936826793187803150) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 4765048839) (lf 8658034785) (lf 801730900873592868) (lf 4765048839)) (node (lf 31338833158153) (lf 810727101253779472) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412670172896167502018) (lf 783718700582027304) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1089999768121016514) (lf 14160855088) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 774698310208405636) (lf 3309873) (lf 1098971775351849002) (lf 774698310208405636)) (node (lf 91277957943850287122137102) (lf 94568603435036) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 59928551661581) (lf 1135012670891589678) (lf 59928551661581) (lf 59928551661581)) (node (lf 8389501035) (lf 134154579509356) (lf 8389501035) (lf 8389501035))) (node (node (lf 114358941237384) (lf 3228003) (lf 9002893911361545863218) (lf 114358941237384)) (node (lf 134702322573477) (lf 109964048269340) (lf 134702322573477) (lf 134702322573477)) (node (lf 114912791167120) (lf 1144052856703139964) (lf 114912791167120) (lf 114912791167120)) (node (lf 66528305913909) (lf 639588116658765836) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 8191210140077751713934) (lf 13087014940) (lf 9445777915210640457808) (lf 8191210140077751713934)) (node (lf 173731159187508) (lf 783713203023888414) (lf 173731159187508) (lf 173731159187508)) (node (lf 1007699) (lf 122605076840462) (lf 1007699) (lf 1007699)) (node (lf 2056315) (lf 9445498659048394145812) (lf 2056315) (lf 2056315)))) (node (node (node (lf 9740205152082650513412) (lf 3514795) (lf 9445579732637779984420) (lf 9740205152082650513412)) (node (lf 127554691580040) (lf 864777999537651728) (lf 127554691580040) (lf 127554691580040)) (node (lf 1646665) (lf 918826689403387944) (lf 1646665) (lf 1646665)) (node (lf 1099005867796758692) (lf 122608163455032) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 96216999387275) (lf 3309885) (lf 1153019369732063280) (lf 96216999387275)) (node (lf 1071961176664227982) (lf 105564390883356) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 990906280989769868) (lf 1144019870549000244) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 140203773452495) (lf 9445372551661757775880) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14295408787) (lf 3178869) (lf 1071960072789655608) (lf 14295408787)) (node (lf 65425170178103) (lf 1117004865827602460) (lf 65425170178103) (lf 65425170178103)) (node (lf 134704738771093) (lf 1144030862041153620) (lf 134704738771093) (lf 134704738771093)) (node (lf 136905641074869) (lf 846753699786522636) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10773348927598900822020) (lf 107212987695134) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 69823216607263) (lf 7527091324072197799966) (lf 69823216607263) (lf 69823216607263)) (node (lf 2056403) (lf 116009483042852) (lf 2056403) (lf 2056403)) (node (lf 70926889492541) (lf 1044916484390191124) (lf 70926889492541) (lf 70926889492541))))) (node (node (node (node (lf 1597579) (lf 2089087) (lf 9445831925420820168724) (lf 1597579)) (node (lf 100617059377319) (lf 107214598307894) (lf 100617059377319) (lf 100617059377319)) (node (lf 9371810785588483047582) (lf 9371846796239801221150) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 138553297895628) (lf 1044957720237375526) (lf 138553297895628) (lf 138553297895628))) (node (node (lf 1006739467) (lf 3522845) (lf 91266713255974) (lf 1006739467)) (node (lf 103915460010125) (lf 864786795630805008) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912455598217) (lf 116561118855252) (lf 114912455598217) (lf 114912455598217)) (node (lf 8121032745) (lf 1071979319478042684) (lf 8121032745) (lf 8121032745))) (node (node (lf 7600842271574514024582) (lf 3359055) (lf 1071964470836232240) (lf 7600842271574514024582)) (node (lf 16308920467) (lf 139649520484380) (lf 16308920467) (lf 16308920467)) (node (lf 8781650092566125297806) (lf 954863183003811894) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7315726417) (lf 936823494652854280) (lf 7315726417) (lf 7315726417))) (node (node (lf 14496743572) (lf 3408255) (lf 8781505966376422457404) (lf 14496743572)) (node (lf 1405154423445291048) (lf 864783498035396638) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 1777815) (lf 1044957718224109576) (lf 1777815) (lf 1777815)) (node (lf 17114783987) (lf 9445777877827245113356) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 13221568645) (lf 9445881518900173848766) (lf 936838887815643172) (lf 13221568645)) (node (lf 31338833174565) (lf 116561319559252) (lf 31338833174565) (lf 31338833174565)) (node (lf 97926681079912863791333380) (lf 1134993975838244894) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942187) (lf 1098994318964588586) (lf 942187) (lf 942187))) (node (node (lf 81000833945388945089052676) (lf 3260711) (lf 8560226090190170095654) (lf 81000833945388945089052676)) (node (lf 61027123601455) (lf 900799096754339856) (lf 61027123601455) (lf 61027123601455)) (node (lf 99740291179273090748661770) (lf 864790096179003438) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1117020815994978472) (lf 122609506025552) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 3288473609) (lf 3490135) (lf 846774590507515954) (lf 3288473609)) (node (lf 31339638464533) (lf 1116991671687872540) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510223437) (lf 1117005970171428942) (lf 6510223437) (lf 6510223437)) (node (lf 111830139851395719213236274) (lf 8781496930589865377800) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 4093878285) (lf 107214061027356) (lf 9445777905315035807806) (lf 4093878285)) (node (lf 16845889707) (lf 954857689606422558) (lf 16845889707) (lf 16845889707)) (node (lf 8120967257) (lf 1098994316951322636) (lf 8120967257) (lf 8120967257)) (node (lf 136905775554793) (lf 846754802519474190) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 13355786375) (lf 141304224751809) (lf 846766893926121508) (lf 13355786375)) (node (lf 57728186064937) (lf 918813493921284112) (lf 57728186064937) (lf 57728186064937)) (node (lf 8412670172895966150788) (lf 864791195287994408) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852630117) (lf 134154579509296) (lf 7852630117) (lf 7852630117))) (node (node (lf 918828891648401540) (lf 3391797) (lf 9445579735936314867754) (lf 918828891648401540)) (node (lf 131403384971431) (lf 105563719712796) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344827939109294114947084) (lf 927837187193028654) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8389501005) (lf 1153052361456877678) (lf 8389501005) (lf 8389501005))) (node (node (lf 10134659219) (lf 3260781) (lf 1044932977333436466) (lf 10134659219)) (node (lf 134702859460757) (lf 12885688348) (lf 134702859460757) (lf 134702859460757)) (node (lf 1745107) (lf 954873078608461896) (lf 1745107) (lf 1745107)) (node (lf 112434676543674628493180980) (lf 6936642381429482881036) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 6509797393) (lf 878294296917508126) (lf 9445831958406169002064) (lf 6509797393)) (node (lf 16980123837) (lf 6715425577628246376478) (lf 16980123837) (lf 16980123837)) (node (lf 1007643) (lf 950352989795991572) (lf 1007643) (lf 1007643)) (node (lf 8523833451) (lf 936830091722620948) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 92918464454791) (lf 3293449) (lf 8560226089090658467876) (lf 92918464454791)) (node (lf 1342130966160039970) (lf 7822131135164449013776) (lf 1342130966160039970) (lf 1342130966160039970)) (node (lf 44535120437257) (lf 1116985074618466344) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986798631) (lf 127550328823864) (lf 7986798631) (lf 7986798631))) (node (node (lf 113809185431687) (lf 3178821) (lf 127550328602672) (lf 113809185431687)) (node (lf 3288670225) (lf 954855485616750620) (lf 3288670225) (lf 3288670225)) (node (lf 61028197556239) (lf 954862083492184116) (lf 61028197556239) (lf 61028197556239)) (node (lf 1144045712696983758) (lf 6567779555349635563528) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 954862087049461892) (lf 3375481) (lf 1098982770468175928) (lf 954862087049461892)) (node (lf 93696104730989123407855654) (lf 1117005965339246620) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8117540287063797563540) (lf 1144050653250650208) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 134705544077493) (lf 8560090967907697573900) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 99517145063557) (lf 107215269986344) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953575583) (lf 9150404802561591132190) (lf 12953575583) (lf 12953575583)) (node (lf 2056347) (lf 1004407181514620964) (lf 2056347) (lf 2056347)) (node (lf 114852675792889672658419772) (lf 8560136008302017871892) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))))) (node (node (node (node (node (lf 90119) (lf 141304224768189) (lf 8560226080294565445652) (lf 90119)) (node (lf 1026919682631073957) (lf 878300895061114926) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 140200686117023) (lf 927847086958428190) (lf 140200686117023) (lf 140200686117023)) (node (lf 8389402717) (lf 1098994318561935396) (lf 8389402717) (lf 8389402717))) (node (node (lf 92918464454789) (lf 3293453) (lf 9003056033251550101540) (lf 92918464454789)) (node (lf 96218878664843) (lf 864783497095872528) (lf 96218878664843) (lf 96218878664843)) (node (lf 99135754527523827993837576) (lf 9372080988917983051816) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15638257831) (lf 134154579509304) (lf 15638257831) (lf 15638257831))) (node (node (lf 113810124955787) (lf 3342661) (lf 882808885621522480) (lf 113810124955787)) (node (lf 11289920813158069854242) (lf 95669054717980) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 100949364644899552838074382) (lf 900825490804768822) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9372022478413690945710) (lf 9445471630853560107016) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1237127) (lf 3506553) (lf 1098992666072973368) (lf 1237127)) (node (lf 105015642742935) (lf 1135023662652096540) (lf 105015642742935) (lf 105015642742935)) (node (lf 974937) (lf 1004392885984198664) (lf 974937) (lf 974937)) (node (lf 9298262528114529304756) (lf 1152998479011184652) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 2483101701) (lf 115457101795695841518534718) (lf 7674593222366639472676) (lf 2483101701)) (node (lf 100617059360903) (lf 12885688355) (lf 100617059360903) (lf 100617059360903)) (node (lf 140750441922748) (lf 9371864810638310735902) (lf 140750441922748) (lf 140750441922748)) (node (lf 778271) (lf 1099000915765919782) (lf 778271) (lf 778271))) (node (node (lf 11476770955) (lf 3490079) (lf 855775192826708006) (lf 11476770955)) (node (lf 846771849111306380) (lf 819734303461523472) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128107132035209) (lf 109962706288712) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835915945) (lf 950367286265937982) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 44531361898509) (lf 3539279) (lf 1098992666072973360) (lf 44531361898509)) (node (lf 31339638579221) (lf 927837185984806940) (lf 31339638579221) (lf 31339638579221)) (node (lf 53331750412365) (lf 927851487286640712) (lf 53331750412365) (lf 53331750412365)) (node (lf 8657903665) (lf 801715504221143048) (lf 8657903665) (lf 8657903665))) (node (node (lf 2080612379) (lf 107212047613968) (lf 936852083834486844) (lf 2080612379)) (node (lf 12819341483) (lf 756691605259616286) (lf 12819341483) (lf 12819341483)) (node (lf 2023647) (lf 1099000913752653832) (lf 2023647) (lf 2023647)) (node (lf 9372063017957968363702) (lf 6936723447322287325198) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 13221666949) (lf 70927023841377) (lf 1153011673150652452) (lf 13221666949)) (node (lf 57727649128487) (lf 1135043458626453624) (lf 57727649128487) (lf 57727649128487)) (node (lf 112713432342661) (lf 105564660367400) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876163) (lf 122608163455024) (lf 1876163) (lf 1876163))) (node (node (lf 95117487743115) (lf 3309867) (lf 1153012772662771750) (lf 95117487743115)) (node (lf 61026049810447) (lf 1116971880478933008) (lf 61026049810447) (lf 61026049810447)) (node (lf 13893197963) (lf 9297978763947629002798) (lf 13893197963) (lf 13893197963)) (node (lf 7449960491) (lf 1071984268823871592) (lf 7449960491) (lf 7449960491))) (node (node (lf 114908697059469) (lf 3408225) (lf 1153019369732112434) (lf 114908697059469)) (node (lf 64325524299797) (lf 918834384642424860) (lf 64325524299797) (lf 64325524299797)) (node (lf 6510223377) (lf 1135023667215827028) (lf 6510223377) (lf 6510223377)) (node (lf 9224480056519836713138) (lf 8560226073697495678984) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 86441664369572064459407374) (lf 13087801372) (lf 8781695121958818873412) (lf 86441664369572064459407374)) (node (lf 1126004373065187482) (lf 6641611579735509680158) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 16711885001) (lf 122605076348942) (lf 16711885001) (lf 16711885001)) (node (lf 141303956185305) (lf 738671706507608084) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 13356032135) (lf 141304291852480) (lf 1098968476816965668) (lf 13356032135)) (node (lf 128104447402149) (lf 1134986279256293392) (lf 128104447402149) (lf 128104447402149)) (node (lf 13893181639) (lf 927847087629516840) (lf 13893181639) (lf 13893181639)) (node (lf 6778560549) (lf 950362887414054962) (lf 6778560549) (lf 6778560549))) (node (node (lf 25840603750411) (lf 3178809) (lf 97860293378096) (lf 25840603750411)) (node (lf 131404458746023) (lf 86867861291036) (lf 131404458746023) (lf 131404458746023)) (node (lf 121510062301381) (lf 9372080992216517935150) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523735087) (lf 630578718380752904) (lf 8523735087) (lf 8523735087))) (node (node (lf 7748434236364146507923) (lf 3375473) (lf 1153019369732538418) (lf 7748434236364146507923)) (node (lf 1098981675319459988) (lf 954873077803057180) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 64327135043605) (lf 1117004865827766348) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664576181) (lf 6567779557548658819084) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 352291) (lf 105563719753758) (lf 1153052355081388140) (lf 352291)) (node (lf 139101174472885) (lf 7822230222052832739358) (lf 139101174472885) (lf 139101174472885)) (node (lf 2056413) (lf 122605479493652) (lf 2056413) (lf 2056413)) (node (lf 17114816755) (lf 1153002877057630228) (lf 17114816755) (lf 17114816755))))) (node (node (node (node (lf 1138821) (lf 139104664395965) (lf 8781695095570539806740) (lf 1138821)) (node (lf 1368103) (lf 107214061436974) (lf 1368103) (lf 1368103)) (node (lf 12819226783) (lf 1135012669817847838) (lf 12819226783) (lf 12819226783)) (node (lf 6241820701) (lf 950352991003951142) (lf 6241820701) (lf 6241820701))) (node (node (lf 110512261111941) (lf 3293455) (lf 9445831934216913190948) (lf 110512261111941)) (node (lf 129204227498123) (lf 819749699845537808) (lf 129204227498123) (lf 129204227498123)) (node (lf 128106595147973) (lf 95669055127598) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781927) (lf 1044951124644003900) (lf 16577781927) (lf 16577781927))) (node (node (lf 113811198697607) (lf 3457353) (lf 1071960072789655600) (lf 113811198697607)) (node (lf 12282405043) (lf 109962706092060) (lf 12282405043) (lf 12282405043)) (node (lf 131405666967695) (lf 105565330866230) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449976881) (lf 7674593206973476683784) (lf 7449976881) (lf 7449976881))) (node (node (lf 10671546503) (lf 3391869) (lf 1153049056546455608) (lf 10671546503)) (node (lf 1107989974220161174) (lf 139646433230876) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 581655) (lf 122604673695752) (lf 581655) (lf 581655)) (node (lf 8523800691) (lf 846753703007846412) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 4630618117) (lf 141304358953151) (lf 6567806592340562624548) (lf 4630618117)) (node (lf 819750800968704134) (lf 138551552901244) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 614467) (lf 9298086841542593069086) (lf 614467) (lf 614467)) (node (lf 6510288977) (lf 116009885696042) (lf 6510288977) (lf 6510288977))) (node (node (lf 13624270987) (lf 3227941) (lf 1153012772662345766) (lf 13624270987)) (node (lf 34637904994347) (lf 927847086018904080) (lf 34637904994347) (lf 34637904994347)) (node (lf 8560226109437932765320) (lf 116559776055380) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 128108474212521) (lf 1044951125180874820) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 3288473615) (lf 3473749) (lf 1099005860212703280) (lf 3288473615)) (node (lf 64325524299827) (lf 1135002771930857500) (lf 64325524299827) (lf 64325524299827)) (node (lf 5436465225) (lf 1135017070146060360) (lf 5436465225) (lf 5436465225)) (node (lf 13577380159482921549872) (lf 936823494652919816) (lf 13577380159482921549872) (lf 13577380159482921549872))) (node (node (lf 1302683) (lf 107215269789712) (lf 9445777904215524180028) (lf 1302683)) (node (lf 12685041819) (lf 783720903766032414) (lf 12685041819) (lf 12685041819)) (node (lf 2023575) (lf 116007872430092) (lf 2023575) (lf 2023575)) (node (lf 113643749955258445950943320) (lf 936826793187737614) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))) (node (node (node (lf 1006706695) (lf 8658067577) (lf 7231925407792333471780) (lf 1006706695)) (node (lf 31339370061861) (lf 756683904920027152) (lf 31339370061861) (lf 31339370061861)) (node (lf 125908377247941) (lf 6715398561528040243240) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990891) (lf 122609505796144) (lf 1990891) (lf 1990891))) (node (node (lf 112709673787525) (lf 3178801) (lf 801734195918815274) (lf 112709673787525)) (node (lf 61027123585039) (lf 9372062961325334003728) (lf 61027123585039) (lf 61027123585039)) (node (lf 59928820162629) (lf 954868685796442158) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943787) (lf 1153049062116687976) (lf 16040943787) (lf 16040943787))) (node (node (lf 936828446616682632) (lf 3514795) (lf 9445579740334361378866) (lf 936828446616682632)) (node (lf 103915996995733) (lf 1116992771199516700) (lf 103915996995733) (lf 103915996995733)) (node (lf 114912724066449) (lf 139650862661728) (lf 114912724066449) (lf 114912724066449)) (node (lf 68727597867093) (lf 9445669789237164769288) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 999903581552459926) (lf 116561319460892) (lf 9445831951809099235396) (lf 999903581552459926)) (node (lf 1548349) (lf 7527055295275178770462) (lf 1548349) (lf 1548349)) (node (lf 761931) (lf 1004417075643023374) (lf 761931) (lf 761931)) (node (lf 1121531563521933528) (lf 9445471637450629873684) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 9740061023700435124228) (lf 3252619) (lf 846766897147379748) (lf 9740061023700435124228)) (node (lf 127554691580068) (lf 6420178585559972954128) (lf 127554691580068) (lf 127554691580068)) (node (lf 13893165191) (lf 1135012670488936488) (lf 13893165191) (lf 13893165191)) (node (lf 16443547845) (lf 1153037515030003762) (lf 16443547845) (lf 16443547845))) (node (node (lf 81605370723245044590043146) (lf 3195197) (lf 97863783039024) (lf 81605370723245044590043146)) (node (lf 1071961176664260774) (lf 94569274605596) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 990906280989769924) (lf 954868686199095348) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 140203773485263) (lf 639585917098639368) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10182981059645083369476) (lf 3482023) (lf 936852081955274808) (lf 10182981059645083369476)) (node (lf 65424767508531) (lf 1144024264971190300) (lf 65424767508531) (lf 65424767508531)) (node (lf 102762974708232082422267924) (lf 1144027563506270286) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 139104933028021) (lf 747674507178983436) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10773348927599102173218) (lf 918841536971112478) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 34638307647519) (lf 9371756724247253647390) (lf 34638307647519) (lf 34638307647519)) (node (lf 2056415) (lf 122606552743972) (lf 2056415) (lf 2056415)) (node (lf 2056427) (lf 9445534687845413175316) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 1204359) (lf 1153060609606779068) (lf 1098959680724369428) (lf 1204359)) (node (lf 88859811120685952419553314) (lf 107214464090164) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 140200551833775) (lf 900806793335734302) (lf 140200551833775) (lf 140200551833775)) (node (lf 14832804045) (lf 1004406082137194534) (lf 14832804045) (lf 14832804045))) (node (node (lf 13490266249) (lf 3277077) (lf 846767993437683750) (lf 13490266249)) (node (lf 103915460059301) (lf 927836090902626320) (lf 103915460059301) (lf 103915460059301)) (node (lf 128106595147913) (lf 100067101638710) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047274537) (lf 103361341546556) (lf 7047274537) (lf 7047274537))) (node (node (lf 7600842263877932630150) (lf 3440973) (lf 936856480001851440) (lf 7600842263877932630150)) (node (lf 16308936883) (lf 11543511068) (lf 16308936883) (lf 16308936883)) (node (lf 131405532684431) (lf 900819987475267638) (lf 131405532684431) (lf 131405532684431)) (node (lf 8657952817) (lf 7674611221371986198536) (lf 8657952817) (lf 8657952817))) (node (node (lf 14563844233) (lf 3506557) (lf 1153052355081388088) (lf 14563844233)) (node (lf 66524279136309) (lf 6420223629252828135454) (lf 66524279136309) (lf 66524279136309)) (node (lf 1827033) (lf 950367282642059272) (lf 1827033) (lf 1827033)) (node (lf 17114800375) (lf 8560226075896518934540) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 9463472261) (lf 9445881521099734106334) (lf 90163711967268) (lf 9463472261)) (node (lf 1035927981531652230) (lf 1135019269370642508) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1613893) (lf 9298113863140357341214) (lf 1613893) (lf 1613893)) (node (lf 876647) (lf 950373881993625642) (lf 876647) (lf 876647))) (node (node (lf 1155085) (lf 3162407) (lf 9445579733737291612198) (lf 1155085)) (node (lf 26941189316623) (lf 1135012668878323728) (lf 26941189316623) (lf 26941189316623)) (node (lf 1663051) (lf 1135043457082949752) (lf 1663051) (lf 1663051)) (node (lf 1049465172316979368) (lf 1153037516237963332) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 44531361882121) (lf 3408215) (lf 140746079174704) (lf 44531361882121)) (node (lf 33538930286629) (lf 900818886352863260) (lf 33538930286629) (lf 33538930286629)) (node (lf 5436465169) (lf 1144026468424073292) (lf 5436465169) (lf 5436465169)) (node (lf 1990771) (lf 7674692286165279014920) (lf 1990771) (lf 1990771))) (node (node (lf 4093878299) (lf 107212987154460) (lf 9445804925813288452156) (lf 4093878299)) (node (lf 12819259547) (lf 900814494077878302) (lf 12819259547) (lf 12819259547)) (node (lf 5973385289) (lf 950373879980359692) (lf 5973385289) (lf 5973385289)) (node (lf 113643749955258445145505848) (lf 1044913185855307790) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 9597689991) (lf 141304359002361) (lf 8781451909986754379812) (lf 9597689991)) (node (lf 57728185999397) (lf 819734300642738192) (lf 57728185999397) (lf 57728185999397)) (node (lf 7822338331541218279556) (lf 9371729708147047514152) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876069) (lf 14966161456) (lf 1876069) (lf 1876069))) (node (node (lf 918813498284261508) (lf 3162419) (lf 1153014971685601322) (lf 918813498284261508)) (node (lf 91277957943849737030778894) (lf 783713199668314140) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100344827939109294114947140) (lf 1144019870146347054) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315742797) (lf 134155384815724) (lf 7315742797) (lf 7315742797))) (node (node (lf 114358941221000) (lf 3342697) (lf 9445615769131380408370) (lf 114358941221000)) (node (lf 134702322573461) (lf 112163071557660) (lf 134702322573461) (lf 134702322573461)) (node (lf 114912656949392) (lf 7600977402648716738632) (lf 114912656949392) (lf 114912656949392)) (node (lf 68727329300565) (lf 6936615359831718608908) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 2080612369) (lf 136352529055772) (lf 1071971067906326608) (lf 2080612369)) (node (lf 1423205656064065564) (lf 9150368773764572102686) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 679963) (lf 1071979316391034894) (lf 679963) (lf 679963)) (node (lf 8523849851) (lf 801722100888240148) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 9740205152083120300038) (lf 3178761) (lf 8560145024297365651492) (lf 9740205152083120300038)) (node (lf 127554691563656) (lf 7379409277394614468624) (lf 127554691563656) (lf 127554691563656)) (node (lf 44535120453701) (lf 927833888658145320) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892455) (lf 122608297689144) (lf 1892455) (lf 1892455))) (node (node (lf 113809185431691) (lf 3211583) (lf 103358120001584) (lf 113809185431691)) (node (lf 26941189333009) (lf 900812289282998300) (lf 26941189333009) (lf 26941189333009)) (node (lf 990904631520952460) (lf 900818887963639860) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 140203773452463) (lf 7674512142180183867400) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12147925125) (lf 3228021) (lf 1098981670956531768) (lf 12147925125)) (node (lf 30239992635415) (lf 1144026463994478620) (lf 30239992635415) (lf 30239992635415)) (node (lf 134705007206549) (lf 9298276022413756923988) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104664461525) (lf 936825693676109836) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 99517413531813) (lf 1116999920575774750) (lf 99517413531813) (lf 99517413531813)) (node (lf 1432213954964668462) (lf 7600878300367170224158) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 1728667) (lf 122606552809508) (lf 1728667) (lf 1728667)) (node (lf 68727329366077) (lf 1098959680723943444) (lf 68727329366077) (lf 68727329366077))))) (node (node (node (node (lf 1597587) (lf 115457138711704186634747998) (lf 747687701318516772) (lf 1597587)) (node (lf 96218610196615) (lf 109964250579016) (lf 96218610196615) (lf 96218610196615)) (node (lf 141300197744829) (lf 7822338308443889827870) (lf 141300197744829) (lf 141300197744829)) (node (lf 1826911) (lf 116009617686566) (lf 1826911) (lf 1826911))) (node (node (lf 2885787659) (lf 3359007) (lf 1071947978161651750) (lf 2885787659)) (node (lf 846771849111306380) (lf 783705506442493968) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128107668906181) (lf 12886311008) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047028777) (lf 1153024867290472508) (lf 7047028777) (lf 7047028777))) (node (node (lf 1187857) (lf 3408207) (lf 1153029265336860720) (lf 1187857)) (node (lf 1089971177462849682) (lf 810743593928343580) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 8781650092566125265038) (lf 1116992771199860790) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7315726385) (lf 1044909887320358920) (lf 7315726385) (lf 7315726385))) (node (node (lf 118757323341960) (lf 3441023) (lf 9445588753031174275132) (lf 118757323341960)) (node (lf 11511308765289750364200) (lf 7379454321087469649950) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1728711) (lf 116007604420616) (lf 1728711) (lf 1728711)) (node (lf 16577880247) (lf 1152998479011610636) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 10000375941) (lf 9408965512754617893054) (lf 1044925280483147812) (lf 10000375941)) (node (lf 22542605918217) (lf 1144030866671910996) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681115941660810297348) (lf 1144001175227203614) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 106994141370981130044981282) (lf 1153037514493132842) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9887797105876965343236) (lf 3424553) (lf 9445669805729839185958) (lf 9887797105876965343236)) (node (lf 61026184060943) (lf 7600977371862391160848) (lf 61026184060943) (lf 61026184060943)) (node (lf 13893214411) (lf 810743596881182766) (lf 13893214411) (lf 13893214411)) (node (lf 1925227) (lf 1071979320820219984) (lf 1925227) (lf 1925227))) (node (node (lf 44533509398537) (lf 3391835) (lf 936846584397103154) (lf 44533509398537)) (node (lf 64325255864357) (lf 1135006070465789980) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436448785) (lf 1135020368680943694) (lf 5436448785) (lf 5436448785)) (node (lf 16577896691) (lf 9445579717244617195528) (lf 16577896691) (lf 16577896691))) (node (node (lf 33537050976269) (lf 107214463729692) (lf 1153025966802305086) (lf 33537050976269)) (node (lf 12013887643) (lf 94568603975710) (lf 12013887643) (lf 12013887643)) (node (lf 8120901705) (lf 1099000914021089292) (lf 8120901705) (lf 8120901705)) (node (lf 141303956300009) (lf 9445579720543152078862) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 10134610055) (lf 141304291885304) (lf 936838887815708708) (lf 10134610055)) (node (lf 57727649128457) (lf 927820693310242832) (lf 57727649128457) (lf 57727649128457)) (node (lf 1630279) (lf 819747497601056808) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 134155384815664) (lf 7315693637) (lf 7315693637))) (node (node (lf 1171471) (lf 3359031) (lf 9445588743135569625130) (lf 1171471)) (node (lf 105015105904783) (lf 900806791724777500) (lf 105015105904783) (lf 105015105904783)) (node (lf 100344827939109294114897932) (lf 954858784957300782) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13429788191944845590604) (lf 1153055659186454644) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 10403094675) (lf 3309933) (lf 8781695112063214223410) (lf 10403094675)) (node (lf 134702322458773) (lf 136352327729180) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728707) (lf 1117002666804510792) (lf 1728707) (lf 1728707)) (node (lf 139104933028083) (lf 7674512144379207122956) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 158331687895056) (lf 107213927727134) (lf 1071984262045859944) (lf 158331687895056)) (node (lf 12685058221) (lf 864790095105261598) (lf 12685058221) (lf 12685058221)) (node (lf 104576584825608356753915930) (lf 122605479002132) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114833147) (lf 1044916484390125588) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 110510650499207) (lf 3326217) (lf 936838889694953508) (lf 110510650499207)) (node (lf 10994736874783047434250) (lf 711647912404434960) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 57729259970569) (lf 1134999473396383784) (lf 57729259970569) (lf 57729259970569)) (node (lf 6912794663) (lf 127558314950712) (lf 6912794663) (lf 6912794663))) (node (node (lf 96217938927759) (lf 3195205) (lf 7248216112) (lf 96217938927759)) (node (lf 1369121227842846736) (lf 92365419511836) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 100949364644900102929465414) (lf 1116991671688233012) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1144045712696983726) (lf 738665109437841416) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1237015) (lf 3408249) (lf 1153025966801928248) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 1135020364117164060) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002018649834406036) (lf 1144052852273938528) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9298276040563618513108) (lf 9002812825677532119052) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 125906229469349) (lf 107213658783784) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114341567) (lf 9297978755151535980574) (lf 17114341567) (lf 17114341567)) (node (lf 9224371956932425629850) (lf 1044951123033391140) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 114852675792889672658288700) (lf 846758101054357524) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))))) (node (node (node (node (node (lf 155655) (lf 139105067245757) (lf 936830093601931284) (lf 155655)) (node (lf 1026915284316102788) (lf 878301994572759086) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 12819292335) (lf 954868684722700318) (lf 12819292335) (lf 12819292335)) (node (lf 6510321693) (lf 1099000915631702052) (lf 6510321693) (lf 6510321693))) (node (node (lf 110510650499205) (lf 3326221) (lf 9445777891021384646692) (lf 110510650499205)) (node (lf 129204361732267) (lf 756683908678221840) (lf 129204361732267) (lf 129204361732267)) (node (lf 99135754527527676485877768) (lf 810743601981456430) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577847527) (lf 134155384815672) (lf 16577847527) (lf 16577847527))) (node (node (lf 113811198697611) (lf 3375433) (lf 936852081955274800) (lf 113811198697611)) (node (lf 92487031301390908245950482) (lf 98967589650460) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 131405666967755) (lf 918839889314283574) (lf 131405666967755) (lf 131405666967755)) (node (lf 7449976937) (lf 747672308155727880) (lf 7449976937) (lf 7449976937))) (node (node (lf 1499287) (lf 3187075) (lf 1153035862406725688) (lf 1499287)) (node (lf 135802505322663) (lf 1144030862041055260) (lf 135802505322663) (lf 135802505322663)) (node (lf 729111) (lf 1004393985495842824) (lf 729111) (lf 729111)) (node (lf 9298276040562678857908) (lf 7231970430594467725324) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 4630585349) (lf 141304358985975) (lf 8560036937906308562980) (lf 4630585349)) (node (lf 127005875364007) (lf 12885688387) (lf 127005875364007) (lf 127005875364007)) (node (lf 17181450430) (lf 7822347315643144585246) (lf 17181450430) (lf 17181450430)) (node (lf 1827023) (lf 116009885630506) (lf 1827023) (lf 1827023))) (node (node (lf 13624254603) (lf 3277089) (lf 936839987327336486) (lf 13624254603)) (node (lf 103365704188044) (lf 9371765723749927010320) (lf 103365704188044) (lf 103365704188044)) (node (lf 128107668906121) (lf 1117002670294368328) (lf 128107668906121) (lf 128107668906121)) (node (lf 128108608430249) (lf 1004417078864248894) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1140973577) (lf 3375445) (lf 1153035862406725680) (lf 1140973577)) (node (lf 64325255864371) (lf 954858784151683100) (lf 64325255864371) (lf 64325255864371)) (node (lf 5436465229) (lf 954873085050912840) (lf 5436465229) (lf 5436465229)) (node (lf 7047094321) (lf 7674647250169005228040) (lf 7047094321) (lf 7047094321))) (node (node (lf 2080595979) (lf 878288798419763216) (lf 8781587031169715273788) (lf 2080595979)) (node (lf 12819341467) (lf 9150341752166807830558) (lf 12819341467) (lf 12819341467)) (node (lf 1826967) (lf 950352989259120652) (lf 1826967) (lf 1826967)) (node (lf 2039929) (lf 6936741461720796839950) (lf 2039929) (lf 2039929)))) (node (node (node (lf 13221798021) (lf 8658083961) (lf 801730897383931940) (lf 13221798021)) (node (lf 31338833174537) (lf 1144050657881211000) (lf 31338833174537) (lf 31338833174537)) (node (lf 125908377215173) (lf 954857690277511208) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925351) (lf 122608297689136) (lf 1925351) (lf 1925351))) (node (node (lf 112709673787531) (lf 3359023) (lf 9445804913718660546598) (lf 112709673787531)) (node (lf 34637770711055) (lf 1134986279256850448) (lf 34637770711055) (lf 34637770711055)) (node (lf 15772246155) (lf 900825490267897902) (lf 15772246155) (lf 15772246155)) (node (lf 7181262891) (lf 1071984269629177960) (lf 7181262891) (lf 7181262891))) (node (node (lf 114908697059465) (lf 3440993) (lf 846774593728774194) (lf 114908697059465)) (node (lf 64324987297813) (lf 927841584031383580) (lf 64324987297813) (lf 64324987297813)) (node (lf 114912858317001) (lf 1144030866470584404) (lf 114912858317001) (lf 114912858317001)) (node (lf 2007157) (lf 936823496532164616) (lf 2007157) (lf 2007157))) (node (node (lf 105014032031887) (lf 109964249595932) (lf 9445777908613570691140) (lf 105014032031887)) (node (lf 1126004373065121946) (lf 6715398556030482104350) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 1777865) (lf 122605076414478) (lf 1777865) (lf 1777865)) (node (lf 9445854497302812360920) (lf 6936714443421567451156) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 7305658333200028598407) (lf 141304157634752) (lf 1153011673150717988) (lf 7305658333200028598407)) (node (lf 128104447402121) (lf 1143993478645252112) (lf 128104447402121) (lf 128104447402121)) (node (lf 15503794375) (lf 954868685393788968) (lf 15503794375) (lf 15503794375)) (node (lf 16443580645) (lf 116010422992946) (lf 16443580645) (lf 16443580645))) (node (node (lf 43433863667727) (lf 3227961) (lf 846774590507466800) (lf 43433863667727)) (node (lf 131403384938639) (lf 1116979577059786780) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724033677) (lf 819754094670823476) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449731119) (lf 6936606350433440595976) (lf 7449731119) (lf 7449731119))) (node (node (lf 1220629) (lf 3408241) (lf 9003083062545895768114) (lf 1220629)) (node (lf 1499191) (lf 109957605818396) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632900) (lf 1135019264605683788) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 134706483601589) (lf 7010501415318493364236) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 417827) (lf 105563720015902) (lf 1153055653616320620) (lf 417827)) (node (lf 139101174472877) (lf 810734800788160542) (lf 139101174472877) (lf 139101174472877)) (node (lf 1810587) (lf 1071972719723921428) (lf 1810587) (lf 1810587)) (node (lf 17114816747) (lf 801722101290909716) (lf 17114816747) (lf 17114816747))))) (node (node (node (node (lf 1204357) (lf 1153060609606975708) (lf 9003056024455457079316) (lf 1204357)) (node (lf 30239724216359) (lf 1116999921649516590) (lf 30239724216359) (lf 30239724216359)) (node (lf 17114325167) (lf 1144019869072605214) (lf 17114325167) (lf 17114325167)) (node (lf 8389369933) (lf 122606686961702) (lf 8389369933) (lf 8389369933))) (node (node (lf 11342585993) (lf 3457297) (lf 6936741474914936373286) (lf 11342585993)) (node (lf 11745452171) (lf 105564660170768) (lf 11745452171) (lf 11745452171)) (node (lf 110514274869385) (lf 105565197271092) (lf 110514274869385) (lf 110514274869385)) (node (lf 15503777959) (lf 1044957721713770556) (lf 15503777959) (lf 15503777959))) (node (node (lf 113811198828687) (lf 3293515) (lf 1153024867290284080) (lf 113811198828687)) (node (lf 100617462112403) (lf 112161729380380) (lf 100617462112403) (lf 100617462112403)) (node (lf 131405532717255) (lf 1116998272918945846) (lf 131405532717255) (lf 131405532717255)) (node (lf 8657952873) (lf 8560036922513145774088) (lf 8657952873) (lf 8657952873))) (node (node (lf 12282224791) (lf 3416479) (lf 130849266565176) (lf 12282224791)) (node (lf 1107986125593821334) (lf 1144050653250650140) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 974871) (lf 122604673761288) (lf 974871) (lf 974871)) (node (lf 8523800679) (lf 9002857861673805905932) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 2483200005) (lf 141304358887615) (lf 765702100364902436) (lf 2483200005)) (node (lf 1035927981531660455) (lf 139651064529022) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1614019) (lf 9371873817837565493278) (lf 1614019) (lf 1614019)) (node (lf 106390194929471084095537232) (lf 950362886877184042) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 11476885643) (lf 3260709) (lf 8560136018197622521894) (lf 11476885643)) (node (lf 26941189349391) (lf 954868683783176208) (lf 26941189349391) (lf 26941189349391)) (node (lf 8560262138234951729288) (lf 136350985551968) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136904835670185) (lf 116011630952516) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 44533509398543) (lf 3490133) (lf 1153049056546455600) (lf 44533509398543)) (node (lf 29140480991253) (lf 1144009971319816220) (lf 29140480991253) (lf 29140480991253)) (node (lf 44535523123217) (lf 954875284074168396) (lf 44535523123217) (lf 44535523123217)) (node (lf 13577380159482921353264) (lf 1044909887320424456) (lf 13577380159482921353264) (lf 13577380159482921353264))) (node (node (lf 1269907) (lf 79171279937552) (lf 1071960072790048828) (lf 1269907)) (node (lf 16845873331) (lf 810742501530304542) (lf 16845873331) (lf 16845873331)) (node (lf 9076798002143725928598) (lf 950362884863918092) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 113643749955258445950943288) (lf 1152999578522746894) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 2617319431) (lf 70926889590881) (lf 7674647265562168016932) (lf 2617319431)) (node (lf 26940786647049) (lf 94567663894544) (lf 26940786647049) (lf 26940786647049)) (node (lf 117111747289221) (lf 864786797241417768) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925315) (lf 127557509644336) (lf 1925315) (lf 1925315))) (node (node (lf 112711552868493) (lf 3211569) (lf 9002812842170206535722) (lf 112711552868493)) (node (lf 91277957943850287122169894) (lf 9372080975723843518480) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535388872717) (lf 105564793995310) (lf 44535388872717) (lf 44535388872717)) (node (lf 15772246187) (lf 130856044576876) (lf 15772246187) (lf 15772246187))) (node (node (lf 936828446616682632) (lf 3162467) (lf 9002866889763781591090) (lf 936828446616682632)) (node (lf 134702859460787) (lf 1135007169977434140) (lf 134702859460787) (lf 134702859460787)) (node (lf 114912791199944) (lf 1135043458425127032) (lf 114912791199944) (lf 114912791199944)) (node (lf 68727597867061) (lf 9445777875628221857800) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 999903581552459918) (lf 6442737692) (lf 1044949470007853136) (lf 999903581552459918)) (node (lf 68723570810909) (lf 7600842271570151194654) (lf 68723570810909) (lf 68723570810909)) (node (lf 1007709) (lf 1044957718626762766) (lf 1007709) (lf 1007709)) (node (lf 1153058410315186392) (lf 747678905762365460) (lf 1153058410315186392) (lf 1153058410315186392)))) (node (node (node (lf 9740205138888510980100) (lf 3285391) (lf 8781496945983028166692) (lf 9740205138888510980100)) (node (lf 1044928033423917192) (lf 6641539514444890226704) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15503777927) (lf 1144019869743693864) (lf 15503777927) (lf 15503777927)) (node (lf 16443547813) (lf 1153044112099770418) (lf 16443547813) (lf 16443547813))) (node (node (lf 81605370723245044590043142) (lf 3244349) (lf 1071954575231434800) (lf 81605370723245044590043142)) (node (lf 1071952929991475342) (lf 783718697226534940) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8117504253868195217548) (lf 105565196648500) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 140203773485231) (lf 6936615357632695353352) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10182981059645553156100) (lf 3506545) (lf 1044938474622779448) (lf 10182981059645553156100)) (node (lf 34638441930791) (lf 954875276826345500) (lf 34638441930791) (lf 34638441930791)) (node (lf 102762974726246480931749908) (lf 1117009263874277460) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 136905641205973) (lf 747674507715854348) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10773348921001831055364) (lf 927848736225869854) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 69823216672815) (lf 864791194616905758) (lf 69823216672815) (lf 69823216672815)) (node (lf 1826971) (lf 950357388916310052) (lf 1826971) (lf 1826971)) (node (lf 2072701) (lf 846758097833099284) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1597575) (lf 1139548161054572732) (lf 1153002877058121748) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 107215270101046) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 140200551833759) (lf 9150485867354883948574) (lf 140200551833759) (lf 140200551833759)) (node (lf 16980353237) (lf 1004407181648838694) (lf 16980353237) (lf 16980353237))) (node (node (lf 7379454313395251101828) (lf 3375389) (lf 936839987327270950) (lf 7379454313395251101828)) (node (lf 95119232770189) (lf 94567664451600) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311039013061) (lf 109964049088584) (lf 119311039013061) (lf 119311039013061)) (node (lf 7047258185) (lf 122608163848252) (lf 7047258185) (lf 7047258185))) (node (node (lf 7600842271574581174410) (lf 3457357) (lf 1044942872669356080) (lf 7600842271574581174410)) (node (lf 12282388627) (lf 136350985551900) (lf 12282388627) (lf 12282388627)) (node (lf 8781650092566125297862) (lf 918834385984782390) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449747505) (lf 74770549178376) (lf 7449747505) (lf 7449747505))) (node (node (lf 10067542152) (lf 3359103) (lf 1153055653616320568) (lf 10067542152)) (node (lf 66524279136297) (lf 6641584558137745408030) (lf 66524279136297) (lf 66524279136297)) (node (lf 1777863) (lf 950373879711924232) (lf 1777863) (lf 1777863)) (node (lf 16712130791) (lf 8781587004781436207116) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 10000343173) (lf 9445881521099733975230) (lf 846766893926055972) (lf 10000343173)) (node (lf 1384489) (lf 1144026468625399884) (lf 1384489) (lf 1384489)) (node (lf 46734412161093) (lf 9371900839435329765406) (lf 46734412161093) (lf 46734412161093)) (node (lf 942183) (lf 1044951123436044330) (lf 942183) (lf 942183))) (node (node (lf 42333143965709) (lf 3211559) (lf 8560145025396877279270) (lf 42333143965709)) (node (lf 61026184060967) (lf 1144019868133081104) (lf 61026184060967) (lf 61026184060967)) (node (lf 5302231115) (lf 1144052855360962684) (lf 5302231115) (lf 5302231115)) (node (lf 9150634525732254580904) (lf 1153044113307729988) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 3288473613) (lf 3424599) (lf 1153052355081388080) (lf 3288473613)) (node (lf 33538930286613) (lf 954862082686615580) (lf 33538930286613) (lf 33538930286613)) (node (lf 53331750395977) (lf 954876383585796174) (lf 53331750395977) (lf 53331750395977)) (node (lf 8255348851) (lf 8560136001704948105224) (lf 8255348851) (lf 8255348851))) (node (node (lf 1946329101) (lf 107213658325020) (lf 9445831947411052724284) (lf 1946329101)) (node (lf 16845889715) (lf 918828892587393054) (lf 16845889715) (lf 16845889715)) (node (lf 8120901717) (lf 1044951121422778380) (lf 8120901717) (lf 8120901717)) (node (lf 113643749955257345633878072) (lf 1071934784022183950) (lf 113643749955257345633878072) (lf 113643749955257345633878072)))) (node (node (node (lf 10134560903) (lf 141304359002305) (lf 9002812838871671652388) (lf 10134560903)) (node (lf 57727112224777) (lf 105562780172304) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412634141899923931268) (lf 864790095776350248) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258181) (lf 130856044576816) (lf 7047258181) (lf 7047258181))) (node (node (lf 918828891648401546) (lf 3195187) (lf 846770195682263082) (lf 918828891648401546)) (node (lf 105015105904807) (lf 810734797835190300) (lf 105015105904807) (lf 105015105904807)) (node (lf 100344237589254090412032012) (lf 900815589428756526) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8389501029) (lf 140751649374316) (lf 8389501029) (lf 8389501029))) (node (node (lf 1204243) (lf 3178861) (lf 9002947954557074407474) (lf 1204243)) (node (lf 103915996881045) (lf 113262583201820) (lf 103915996881045) (lf 103915996881045)) (node (lf 696403) (lf 918844281589432392) (lf 696403) (lf 696403)) (node (lf 68727329169461) (lf 7674485122781442850828) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 6509813789) (lf 138551552344092) (lf 1153035862406955088) (lf 6509813789)) (node (lf 12953559221) (lf 9297942726354516951070) (lf 12953559221) (lf 12953559221)) (node (lf 1007691) (lf 1099000914155307022) (lf 1007691) (lf 1007691)) (node (lf 8389615723) (lf 81367618945044) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 9740205152083120300036) (lf 3211529) (lf 9445588739837034741796) (lf 9740205152083120300036)) (node (lf 1400875) (lf 7526983229984559317008) (lf 1400875) (lf 1400875)) (node (lf 57729259986953) (lf 9371873823335123632168) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274535) (lf 116011630624824) (lf 7047274535) (lf 7047274535))) (node (node (lf 87420906365063) (lf 3350935) (lf 104457765847088) (lf 87420906365063)) (node (lf 3288719401) (lf 918826688060915740) (lf 3288719401) (lf 3288719401)) (node (lf 990906280989720716) (lf 918833286473154612) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 131407143362735) (lf 6125057697579801018376) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 14295408773) (lf 3277173) (lf 1153024867290284088) (lf 14295408773)) (node (lf 34638307581975) (lf 954876376337989660) (lf 34638307581975) (lf 34638307581975)) (node (lf 134704470204565) (lf 9372062998708729348180) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664461493) (lf 1152998479011119116) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 95119098552453) (lf 1135014319085289502) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953575607) (lf 7822239229252087496734) (lf 12953575607) (lf 12953575607)) (node (lf 2056395) (lf 950362886474530852) (lf 2056395) (lf 2056395)) (node (lf 68726792364093) (lf 1153002877057695764) (lf 68726792364093) (lf 68726792364093))))) (node (node (node (node (lf 873778601320824964) (lf 115457138711704186634616894) (lf 6567788577942053109796) (lf 873778601320824964)) (node (lf 100616656707719) (lf 112163273834572) (lf 100616656707719) (lf 100616656707719)) (node (lf 12953567420) (lf 918821191845249054) (lf 12953567420) (lf 12953567420)) (node (lf 794719) (lf 122606687453222) (lf 794719) (lf 794719))) (node (node (lf 2885804043) (lf 3408159) (lf 1153012772662280230) (lf 2885804043)) (node (lf 103365704237220) (lf 864790094165737488) (lf 103365704237220) (lf 103365704237220)) (node (lf 128106595131529) (lf 136352328155256) (lf 128106595131529) (lf 128106595131529)) (node (lf 66527500509225) (lf 1153037515701092412) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 9346855575561) (lf 3440975) (lf 1044949469739221040) (lf 9346855575561)) (node (lf 1482805) (lf 819750793317302300) (lf 1482805) (lf 1482805)) (node (lf 8781650092016033906830) (lf 1135007169977778230) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8657936465) (lf 74774038839304) (lf 8657936465) (lf 8657936465))) (node (node (lf 14496743560) (lf 3473791) (lf 882808888305942588) (lf 14496743560)) (node (lf 1405189058262908968) (lf 7527028273677414498334) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 2023635) (lf 122604674187272) (lf 2023635) (lf 2023635)) (node (lf 17114783975) (lf 9445804899425009385484) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 11074117765) (lf 2105473) (lf 90167201628196) (lf 11074117765)) (node (lf 57727112241189) (lf 136352529055840) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926681115943859833552900) (lf 9298275992726942973982) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892581) (lf 122607492284464) (lf 1892581) (lf 1892581))) (node (node (lf 9887797112474236461066) (lf 3162411) (lf 1044926380263669798) (lf 9887797112474236461066)) (node (lf 34637770743847) (lf 918813495263854608) (lf 34637770743847) (lf 34637770743847)) (node (lf 15772262603) (lf 864791195690647598) (lf 15772262603) (lf 15772262603)) (node (lf 7449976939) (lf 1153044114113036368) (lf 7449976939) (lf 7449976939))) (node (node (lf 5436219409) (lf 3490139) (lf 1044932977064607794) (lf 5436219409)) (node (lf 64325255864341) (lf 1144013269854748700) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510223433) (lf 1144027567935701070) (lf 6510223433) (lf 6510223433)) (node (lf 16846332147) (lf 7674701293364533772296) (lf 16846332147) (lf 16846332147))) (node (node (lf 85837127663780156267462668) (lf 107214597963804) (lf 936856481880997956) (lf 85837127663780156267462668)) (node (lf 16845791403) (lf 1116987276192055326) (lf 16845791403) (lf 16845791403)) (node (lf 14564368585) (lf 1004392886386851854) (lf 14564368585) (lf 14564368585)) (node (lf 141303956283625) (lf 9445669792535699652622) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 11208351879) (lf 1157564759124410560) (lf 1044925280483213348) (lf 11208351879)) (node (lf 57728185999369) (lf 954842291477118992) (lf 57728185999369) (lf 57728185999369)) (node (lf 5302198343) (lf 9371765736944066543656) (lf 5302198343) (lf 5302198343)) (node (lf 7315693605) (lf 140751649374256) (lf 7315693605) (lf 7315693605))) (node (node (lf 25840603766799) (lf 3424567) (lf 9445777894319919530026) (lf 25840603766799)) (node (lf 131404458746027) (lf 918821190502694940) (lf 131404458746027) (lf 131404458746027)) (node (lf 114912724082885) (lf 1116988373153349678) (lf 114912724082885) (lf 114912724082885)) (node (lf 1957999) (lf 1153055659991761012) (lf 1957999) (lf 1957999))) (node (node (lf 12013707411) (lf 3342701) (lf 9003056040948131495986) (lf 12013707411)) (node (lf 846776247694688404) (lf 138551351017500) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1990867) (lf 1144024264971386952) (lf 1990867) (lf 1990867)) (node (lf 136905641320661) (lf 8559955859918876213260) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 158336117096464) (lf 878297595452440606) (lf 1153049056546488424) (lf 158336117096464)) (node (lf 16980091061) (lf 7379508364282998194206) (lf 16980091061) (lf 16980091061)) (node (lf 1827037) (lf 950357387842568212) (lf 1827037) (lf 1827037)) (node (lf 16980599027) (lf 81371108605972) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 11342520455) (lf 3178765) (lf 8781587017975575740452) (lf 11342520455)) (node (lf 1342130965958639626) (lf 9150296708473952649232) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 57730333745161) (lf 1144006672785342504) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040927463) (lf 14160855096) (lf 16040927463) (lf 16040927463))) (node (node (lf 113810124972175) (lf 3227973) (lf 130849266139184) (lf 113810124972175)) (node (lf 1466419) (lf 1116985074618007580) (lf 1466419) (lf 1466419)) (node (lf 100948774286038799349235726) (lf 1135006070466150452) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1076488969238724782) (lf 6936714436824497684488) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 3691241495) (lf 3424633) (lf 1044949469739221048) (lf 3691241495)) (node (lf 93696104730989123407757334) (lf 1144027563506122780) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9002984002601856041108) (lf 14965956656) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9298276040563618513076) (lf 9445534683447366664204) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 99517413499013) (lf 13087801516) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115691372719) (lf 9371765731446508404766) (lf 106115691372719) (lf 106115691372719)) (node (lf 1810525) (lf 1044957720103157796) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672121417788) (lf 9002857866071852417044) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))))))
set_option maxRecDepth 524288 in
private def p41049 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23ba47ac2b1188e3cd492a88f500864982158cc471e6a3d347a58009007e23d414b8f1505623d1c0f287f5250e312e93783d291eb3c6c47a8206988f3d347a58f1b1b2e49341ab8ef51e5a49cc01f829b040e49543358f431e8a159412d87ab188e49946255273a49a0d2c79383571dea3d347a580091dd200a494592551e8610ac330856502da49cc21f416d82b22404437889502d94a2e92683571dea0d2c79381591e9a3d2c39c81e700120a5478a82b11e8e1b0404e827d118621b446c8308a49b3c6c47a924ca4ff00fc14d8202a49b3d347a5928f1e861984215820504120a5414d802100863c541588ee91e8e3bd40f2809d0d82134c2b2827d087e22fc4c388fa87eb017c11842b19e2a3c6c91682af0562017c77842b19e2a3c6c154922d056208c43458f4880130fd4004495f8c7a22dc4c4895090e321c44af4a93930e22d21fac31f03ca079c78a8f2707ea3cb454981f9052a3cd419b83391dea3d2c3a0828905160ecc1df83bd24fd2a4e79681e71e4e079478a831f249a3bd4021820b0cde3d2c1d583391e690fd60f28f151e9a4a2c1fa8f4a80130c7c004928f1e8610ac7a38f4d1e96196c549928b07ea3c549408209004200fc0218ee91dea0274269924924c609fa940cf471e3619ac940528f808e19c4104528d8cb610ac01684d3087e1d5c36e528b9e9a3d2c18f820300864a3477a4a939e9a3d2c7a3831f1e361af435f86c11e923c541fa925504063d0c006803f05263ba427882e109a62a4a1fac29507e93d363378f471e361c7439091f31e8a3d34185c67f0f7e1aca004c31f00123c9c9478f2d06420c9c94592911e6a3d2c78a81f9250e3d1c46088c310d621b445b88d9046e3c6c38e87211e8a3d34132927b1e1a1cd41b5830b000e084a45cc86d1171492e9258f1aa5230c7c19283271dea49dc7a5528f80123c9c78d928f24f248b2947d28b1e59229e4b188a6a5170c7c1908325064e3cd477a8f4b052a49de02192758cde082a28ac43100c21454344847080130c7c78d92751dea010c004820b11eb19ac93b43f5a5163cd21cfc6c104f50026796928f1e2a49d477a8237063e3c6c00491ef0e823d2c19c8f3505360e8c1ec83e11dd23d1c79f809d055a09e445f886911ca1c747a282651e1a0dbc688874f073d00269478f1525224a1c460886b11ea22dc45f886911f623941b392751dea08dc78d8f4700123cd41d183d907c23cfc1fa881b073e1c843d3885f1e9900267a381f9046e3c6c19c8f4b0e3a1c848f98f451e9a19fc13287bf1e1a47ec91d8213042a11cc2b1857700020024318843d1e854a4678a8f1b245a0ab41c18f3ea51f49d477a82951e6a07e41d983bf077a0a2414592910e824a3a949c8b5130e2332948cf35063e49fc947cf4b25170ce4796527fa3de057c0218d971b3208ac21985fd0aea05ea115c653003e08ac329801f0f4606441c85275a4ea493478a5275863e49d41b3927f25163d2c946c33f1e594a2e33787410416003c18e52898e821dfa93ad27524ff49fc796528784f64a163608f46a4ff07e418f8f1b066e0cfc79a8f4b0e823d1c93f928384ca4a0638e8f44a4ff3c6c139927b24fb1c847a6527b90121efc3bf52759e5a0cdc19f8f351e9608dc18f8f1b0cde082c010803f008e3ba47a183a3013a3cfc1568279117e2304434886b116e49d4786927984ca49de9258f44a4eb10ac10a8631249249ce2698f46a4e32624460526fa4c623aa936d26310fd49ae21780470ce2115a934c82f10c9499e21780470ce21162932c5c10afd49867748ef5037a49847a15263930e22fa930cf4709e2134c587525f9312235a92ec5c3033d13de003830689e313dc2f184f0a4b7130427952598b8e12c24aec6dd01822574442c9411109495e44188ff92f223fa92ac0470ce2081a929c03f01a549461b58f2ca49f25e4456524d9e5a0cdc1928f3507563c9a925c71d1e8d492643f88fb018205a421f495390da254c31e5247856a0adc922cef11e9202ac921c6cd05252a4e7748ef1029e048c549524183ca01441608216913b266444e523f8cfe47ea91ec6690d6104662c888a1130224da08bc1170026046291dc74106a61e0a91cc04f0cee085a653cc4b0d3a329a91bc27304d619ac3585235816217f2919c7410cce1df2918c0ad0bf91aee35d8b9d0d36305a917c983121b25b4486522d9e1a3c6c1558f148d771a7434c8ba68d731aec31f86b8a40b189c902522b85b6489a914c49d091a16ba913c6cd0dfd489691287270e464622912d0fb0e3643f2911c6cb0df548861e4921f8fda1fac329521d8356007a7b7c46708d208d2259cf71056a3dba256c4b30b2e12b290dc42f0aee19b422d5219905a2192365c6cb0d9217f290bc5c7033948562e3819ea4272514908c98f1251483e0d580b2a41b12dc26b4923898a147a413c6290b5e209c2fe487390e6248a905c179033948263138465097a151c28c52078fc60a0c1f083c6a40b119428e52038fd220e2381c7e3102d1c067838f1704923c721e1c7030c8e1c020d0c5c9033d065e0d0859b032d0f061e185fb078148060c481a903a547fe37686ef022947f61738234a3f7199c35851f9835a07328fbc5a90b32025425751f58e221c2c8d551f39e923d1c3868f1aa3e3028c05385fca3df057c18e51ed83c207ba8f5c03d01a9) (q (ReplayFast.packedGroup 6 0x22dc43588c111ae493431d827a805305bc11b89751e2a0794786922d00423cb40148f3f06de18e2014c39d004200a44ba922d1e1a3c540b7823700123c6c1d18f3510da07ec1a883531dea3d2c7a386c10fea220443488cd11d60bf406983d490db21b4647488183ca22d445f8217000a09f2436c3f9190d0e768f9816f004225d49168f0d1e2a079411b839d06ce18e69228214873b25d49168f1503ca0e7494344f7931222021cec16f04e619fc0fa8021005225d49168f0d1e2a08dc0048f1b117e2304434886b119a22dc9208ef105fa047427b402192ea48b464488bf10d223347968f0d073a0dbc79f836b1e4e0d9c0b7802103ea19e47a48675005225d4916823700123c6c17e811d11ea13de1748cbb151a00541fd8110873b05bc7868975245a3c540f28237073a00149228212873b25d49168f1503ca05bc11b863504fa22fc43488e51e5a00241cd40219e1a19e47a486750c7218d4318816f04e619ac7968975245a3c540f28237001221b4010803f008e010c0fd8ee915163d0c77a8c87013a0ba427b827d1e7e3c9c45f836f10d2239447d839d0f4e48dc239843d0ac6159491d8f4a90db18d44ba922d1e2a079413d8f2d10da05bc11b8009117e21a4472839a90db05bc139866b04163c3431a8f2d12ea48b41b58f2706960d4c79a886d1e95034e08e81bd01a63ba2436c9751e2a0794004827b117e21a44758976805321b47938901001a25d4916816f046e3c6c139866b04160d441a583531dea3cd47a5926f117e21a446688eb12ae0bf408e927d005218c49288ef102463ba406d84cb1e8e1fd436e52518012028477481bd07a100a64368f27001a24040b782730cd6082c1a58975046e49bc45f886910fe0d4477a92511e1a00a478a527d801a24040b782730cd6082c93788bf10d221fc4368f2706960d4477a925112ea3c3478a82370c6a00a69208ef1014200a2937c09912ea48b478a827983ca09e2928c09912ea48b478a81e5116e21ac460928504f921b604c8975245a3c540f2886d116e21ac460827890db026427b8975245a494227bc975245a3c3478a81e502de08dc00486350c6e09f446088c310d621b479688b711b20dac27b8212a4a33c3478a81e502de08dc92882149b2f26644bd4c8992ea3c540f29286920302644ba922d1e1a3c540f2816f046e365c4808c88a497230c45c9240a48b22dc43588c1250d24060b7823712ea48b478a81e5013218d413e88bf10d2233478d8d9705fa24041514d9782de02644ba922d1e2a079411b8f1b05363ba47a386c104fa22fc43488cd026e0bf2644c279118221ac45b92411de202841514a8d87fa0c744d5c64d0df925de1e987f51e8d25d64ba8d971e1925d64ba8f3f1e5a25dc1b583b31e4d25de4ba8f3f13563c6c4bb80a501563ba40a78ef102460ad45448a8f07fe2a324bbc9751e7e25dc16f91f292ef25d479f89ab1e360a4c3668f49056e322c1fb8c8892eb26ac796816f046e3c6c4ba8869116a365c78681e305660dbc4bb8215042619e402892449b2f492c0b74cb990b610824bac8cd12ea05bc11b8f1b014a02ac7748ef10572311e09182fc92eb32e4466816f12ea07ec4d582371e360a4c15482fd23e6047417080d31de2048c77449759356365c4ba866b041600fc6238a8b9dd2002478d8ef1029e048c54549759b2e05bc78d8f4504e60b6c4ba4d97935605bc6cb8f0d249709949258f4499731b348f949ab9e363d1c0b789ab25063c324d5c9ab1e363d1c0b7820d04e647cc3668cb905663cfc93e886f8cfe21ba65ccf2d02de07e40fa89ab041a09cc8f986cd0cfe00245028cbb0ca649bc793836b19720fdc3ce838aa4df0ecc18c8f3f06de32e2926c1e306d60c124d5c9ab188f0b848f949ab85523c6c79682971dd205bc0fa823700123bc40a7812313560bf44668869116a311c78682db23e5311e154897700a23cfc6238216a48f22d44c38f4d919a0bf26ccc97911dd365e0048f1b248e321a623c67905be3d224bbc2a903c60dbc10a82130cf201447a482e11de125d63898f489203028447ac12d1de1198621586610aca10fa46ac04306ae082a40cc98711a920462fb84f28eb720442f2881880533ba404e8f351e3606f4014875a912706ec1e8475b826e02e222dc0610b5d0ac6217845a82df0ac47748c471e6a3d347a580091e8e196c3fa88f5250224042178047251e05bc15146bd80ca16ba0b7c6bd0996116c2b1816f06a23c9c39c875b12ea21b447783d290df20bc37e416f8ac63d2c3fa8ef5037a00a41ea88ef10da224c0b746bd92024a3c78d8c471e6a3d347a58f470fea4a0432d82b11dd2002435e8f2706a23bd40de83d511de23c4436886f12ea256c36e863b24dd1af64808c471e6a3d347a58f470fea4a041588ee900120bfc35e895b10de25da35ec42f1e9a3d2c6238f351e8e1fd432d8f1b1b2e366436e86bd0e3a47cc7a2867f0ca61acc35a8793091a1d142fb87e50dfa1bec170851892033c6c6238f351e9a3d2c7a392810cb60ac477480091e8610ac01684d3249a3bd4021820906a23c9c39c8901087611cc38e91f31e8a49ce33f86b492ef23c40dd83d492033d347a58c471e6a3d1c3fa865b00123c6c480886f12ee49be3ac871d23e61e9c7a292618cfe1aca926c4d3005a10ac3fa865b037a15941ea843f11fe) (ReplayFast.packedGroup 6 0x49463cf9250a72316b40cd538f8c4e11942d7538d867e0d1c82d538b8336067c9c4c17326112e4e3158b92a70f10d42555385892a16ba9c1c409031e0e3294ac75725294e0617d8730925f0244495c183242915a62da85570c261b6c21b93810ad224bc495894d1302265448a87ff037613729c0c613037206dc3ff84dd123326544a68918a52b155c30983cf2529120e22f920d09064a1e9438912a6ff19ac35a537d830e067294ac7fd02d24a529bdd28b09014de607880f7003d4dde25684ab0cce1a0c35953758b5612c29b9c78910821f5430983cf0e9e26343fe531782f24c5a9b8c52b26ad4dbe29f8730a6db1f843ef86529217179c2fd881691f32604485489b91f2226a9b5c183012206629b4c20f21254d9e3da897b132f26643118997103d23664bc88d8a6cb486c3da53638eda1f2a9b0c7990f9d4aee95d84fca6bf075c5d9535d872e1e2c3da457d8b8615f278ac62b082e3c529adc0cd003d4d662ab8568a6af117c24348c992da232416953558e664d4e4bf898112d14b5e2e092d6a6a31f3c34185aea69f21549a6c7950f954d2e0488152a667102c999457d8ef215f29a4c4c10bf93c9e3148f26a68f097c7824c8b993a075c64553458aae059c2b553438b56066248dc99912354d063f183df0eda204a99fc67f0df54cf63f183df25554ce6311878926714cee1f7932aa6731b943988823266f4a944b24c8b99162eca96bc55b25ad4ca62c3858506fd4afe2ab85b702d21d4c306856a9e87156c95f4ca18ab63d0a645cf4b1915326622184f099174a0c645496b92da25aa645cc9d19164a7a649c59b0b5a1f2a645c1ad081a2bb46498c8b041e0fac650879103064cdc99c861f0c56076c0e58a8f01ba03fc9948c98a673212c650533795da0bdc645533583b62a3a999c30d23f915e62238578a66318a442a8795106d3d2e20886291e954b5e3b592d6a3f318ac8fc457d8ab6185c2be532d830618ac0e5819f033603c49964701a132097c380532f8c322052996c1712611232e47c88caa657083c1bf53298dd2208c1699327933e4c964b688c8a64709dc1e4498d8f620e2e1c5898ca6434c2c3d8531f8c56063c0d681d2a63b185c40b531b897a17f298cc5f909e924a630589288717263c4be4389871216b41c549298faa1e242ab85b70e9a24a296fd2df0f594c5e0c393158b86066a989c5e50bce0f12988c5570e9a15aa793c40b1e4d4c3e2e192c2a61b024490a49298ad624a4497898f129a25f44cd89950f5a207438387f8a61748444be5309810601e400f53078ea61ec2941c62b25054c162ab84370acd4c0e3ea929c91bb266446e53018dde4bea6cbcd9711b94bfe952897aa5fb117c499c9991266164297dc79b0f3e194a97cc99f124325b449052f787ca10a297ac3fd07b61092979c5b70c26155c3a687fd037215aa978c18325b14bbe315841123f115f60bc857ca5db16f4975c6990f694a6e90f929aa4fb188c1f9927ca5d316e429f862ea5cf03fc90452e58abe17f294dc407078a0f1c18c929aa5c71a1435a52e1a3e2007a96fc58b090d4b763cc87caa59b0f6c96652d98c564b6296dc5a50b5a4b661fd91f8a5af185c2be52d582024822969c6df05e14b4604886b491bf260446f52cf8f2e1e4c32952cd8fc6204a965c629080a20dc2fd81cca5931f9c3f28652a58f157c3f28744a4cb156c93252c58c521fa4208883ca587156c30a857ca583156c2be52bf888215e295ec549097a13ba95dc4b509e94ae605a814aa56f156c2bc494b929a252a95ac18d256711a42d752b18dde1bd432952af8ec21dc432952ad861a0f02955c30d07894aa62e4819aa4fb1b944104c498b9249125c9c1ab01e2072a471c8f911c52bb65c98aec988b49f44944b93989231145c952a792864a964cc8996a5471e640c792a1861a0e32622d29f07f6311294fc62b1e954a76311879107e2207a94dc2910ca54a6623284b0a52f263c4c6529593224a142b5529189124a2e4949287931e24225c9c1d7172549be2e4926ea50b260449552838812063c8fc5281931a49f64c7899aa4f31fa43ca862910b20ff441b526f8306066a928c67f106949160c3819aa487156c3b786cb0ca548b63ae87690ca522964a688a49133263c44c521b929625344c251fd830e1e841c651f38faa1ff27a5c18323f13d2626385fc9e8f17043e541ef806607ba7a1c615088215ea45ac0a505b6490a43ac8b5130e21d279fc68f0d1a16ba796c6cd0df93c9e3f48f158f4220da1cec68f07393c363238ef580b208c2778c2870ca5366633685770f0d322633386b292030dbc33c890081b71a1464440d781ae003406d48ad9b3222b2774c5c50b5d32ee2e4819c9913017c11a4c878b5a0672546c5c90f2a1f32545c66d0efd09f636282c5013e09f24bbc05d0b5d23c64b188f092eb027c160827c92af1e64481c5c50d5e1f32480c1e104760b2410a48f58856134c21f48e59282240a46bca93115123060dd80b8917f119c2584881847e3c32436c6810ca521ae234801e90d30784331834303d91f4604d812301711f262df85ae8c77199c35a4639808a15dc0bd439d80ca08ca0b7c0452435034e3e485990fa100a60d881af003d002678d816f24f20022010c68b00be47f2004c975245a3c3478a81e502de08dc0048f2d004200a4793836b042a))) (q (ReplayFast.packedGroup 6 0x6625d9c615258615ec3a38435276d2c2e49e88f9276d27fe64e89ff0b862c2c64581d71766060c99a819ea8c30b84913545f80fe061465d545d8122065aa2dc7930e89321e2cc8c86a66b023c99a54558bf213caa27c66d08b14f9622f938ca6bf023c13a520b8c0216cc29b843727c9327e0aa8153018e326e07d801e8213074c081c1030212007a64bc69f26b9323ea0f8816951f1f8c1ef881693ff27fc5479455193927fe64e8c9b26be325ca278c9f10a614fc2d989ff2416059c9e48b0b191e05c40ba81d7176651660c18b93003e03dc9ed520b832e023c9055457811e065aa27cc9d289e2a3ca2ac1db1615513e2e4944f1766060c58594491915514e42a87dd28a31e5441a544f83ae2c2a96fd2df289b059ca25c069032d5126047819ea88f140c0948730a88b0c643a253438b2e4d0a9eec79127b9510e3558652a5bf23e449e92dea88312f428f543f8ce20ac2919c35f24660d92a1ec5ad033d50ee4908948a873060c0cf54378a4a4e329afc5c7193a2c2c6458095033e060c9af543585b60a3c13581fb003d50ce2328550a86312ac21a9358a85f4a9448d87d50dc620742c58502a85b1bd4377922ca85710d43a392b6a853105c0e654278bee205aa12c921133e208a948c4370c124a449ac5321a64215aaa11c6df10394ffe9ff899ea84313f497c881ca83f17dc27a541d8f42105c41e540d909a1f543c4940ca8371044a0cc7e9106d505e49088a2a56701749595415a6da17f29a2c7472689504e3ea881ca8231a4c243540f8d5e034aa06c6e31039502e01d803509e1502625f8652a80f12fc27654058bae2072a01c28f078d5006046844909554ffe4908500a7fb1f543c4881c877f0efc2fe490f8aae12c4256845d086a243c9088566a7f719243be528b8df2146a187c4892516159a0c5c18b061d4fe636b87f88a271b2c28984c8a7ef119428c53f588be13fa9f9c03b08a94b7e3a6869925bd4fc625f85fc92ff06444bf53ef888213c29f6d2130acd4fae21b935909aa4fa648b892ca79318043a993c8a7cf140c97c8820a7cb4d6490889450c5d4dee304843726f64d629f1c4fd0e5621ce439896ea50f120494384d4a7c3062400f53df8f124f763ea881ea7b706b40e553d98db61cba187c30f02c94f5e3368456a7ab03740a653d3a616159a9e8c4bd0a2d4f3e22f85028f0f1b9c28147818f0e190c3c053cd896e13fa9e5c601109e1d349e4c62f242615aa9e3c18902c94f1636586fea787196492791eca5d7214c97553c18cd2115a9dfc21b07214ede9db87aca77b1b6c39553bb8d3212229dcc0470ce2082a9dbc58b09014ed634c88530f6d4ece3ee8834a71b12dc27e538b861a0e2299dd2b72673011422b52f5896a02d426b52bb897a146295ac6e507de208a924c6e309f9490e3ea927ca4731e643e6520b99162c2a4ccc037007615ea4c7c1911313016c2d7498781ea007a226c44d256d2606021857e92ff062c00f497989aa13f448d891092eb188495d49718ebe490a215c42b249125b62e1938a92c7211c99c416d864e05b24aac791267524a6423892892a30d149c6494f90ae4bd20f7c66503dd253631592b49283078c4ba48f58cba23d249fc24b24710e7e0f2839e860f170c905421383c6084a0f3c1e7060d0c160f383048613079c184430383ce0c0a10bc1e3042d08560f1821484ff079413f427b83ca09ea140c1e5050110ee215843a887b10ac21e443f885610fa2b6c5570ad907b60f081ec83e707840f944ff8c4213fa2b5c5570ad5159e2ab85668adf155c2b7462f8c3e18ba40fc623103d071631281c49043188c410481d8c462072412c6231049141631085048a07188428144fd8c4213f2280c6210a0107c60f081f083d707840f545dd929a177249ac94d126921e64bc887891cf25e4473493b931224ea47ec98911f923b64c488ec91572624455491792da245a447c96d111d24de4c08936917b260445e493d930225fa39dc98f0e7524e64c789389227263c48948db931e236a463c999118d23de47b8954920b23dc48244bb928212ea446c941111921ee4a0887a91d3258c474489592c6225231ec9870c791cee4b8873a8c7b253c31e493b92a218f22eec93f0bb924e649e85dc8b2324e42c84937926e164249ac93b0b21243e49a85908977243c25d53b18cee08660f18218a5d3187c974527b8cce49ea7a1c5bf0c2a3d0a9b5c1830399208e31188228af3185c2bc52518c5249429b0c5c926c119862e3936a806300c4330427d83ca09f291dc66f247548ae345922aa40718a490149238c4e248a229c42f08a5116621784588e8b157c3a241658ac205922bdc55b0af515fe2ad857e899310cc2644455885e11529d7c0a323d5115e21784568a33189c28c4471886211c228dc6270a35145e31385168a3b189c28e451f8c4e147a41ec629107920d63148834907318a441c4f0180123c029d6c1870341074631581d0839718ac0e541cd8c56073241bc629106d20ee314883aa63f102498f53318fba4cc2963c79b258d48063159200a75706040cc536985ee4da20e9c62b03a54ea623385aea74f14ec36d91d6a74b11942a584b0a74712dc26a53a1897a13ca9cfcb93003d4e7607e939b835a10340e7c62b039d4e6697f87b0a72f153425553958cce1df49c9c6490d6515e62ad87750af1) (q (ReplayFast.packedGroup 6 0x75c5d455d39c52574614b8daa9b63169c2ca819b06ae36c4ae7d5d103ea169c3158595033e05c4ae989db174a076cae78a68aba7075c0ea89fd2b9e2a1aae8c1f50b4e18ac2ca8afd15a226dc0ec8a4d033e05c4ae7c0c52611573604f82af2993532417e55cb8c5657266348b9b2b8f075c57954cd8bde17b4a6655c58d160fd2ae1c02b03d55706313862b015656fe02f811a86f70dec73e8e4104a237d2adec69b05ee0e5c87d55bb8b921f3a2c7c337067641c21bdc37b1ca209546f6437b849a096c6ff437986f6163c1bc55b984a2095c78b55b786c215dc1af55b581560b6414955b3804a47b2ad8c06500be1462ad7c02b23d956b624d926aa9935324140490585c20a4a43ec90510f956ae04e82ab05013f9ead58fe70682411aad5c32b06523f129b1c85b26c556a63748820ab4f117c29584feab4b14c428055a38f12211c40e43858b5a20d441b868b05ca0e1411a55a18e820c72aa0c035028655026aac53b1aa9567e293852d1aad3556298853f1aa9567628b851f028e15529d3c851274d566e2e086170ed64ada907c105241d4f7e42093dea82b1864a0a5599893e19a401d8458ab0b17240bc92c32b0a15fa8acc5b522b1565e2dc852b0c5d56560ae80a9003d564e2dc95918c0a18ba585c5bd0d322c2aac7c5310dc6563440e85850b1618bca1d84fcab1b267c4d08921129613f42c1862ea4931b8c92487912849562e2e1808302ee0662ac4c5b90a7e265aac3c6ab0f99493639c924cab0b1e640c387cd033a560e01d8669093e115aac0d18121f21c748bf557f8d361a64638557d852e00fc06c557b8d32271aabcc20f07de4292abbca3f143627f4506869b072e083c8545575aaea417c81382471e0555d6aba823b04a63c3aabacf2f047a42a2ab9c96b129155c630b86190561556e23986b09e0f19b43ad4ef79e0e0944122825d1ded3c1eaad8257047e3c1aaadd55b1df152ae36694aa9ef73dec8f78f5eaadf11cc21d4ca795da1a6c65355698b7614ecab4556d8036004406c41fd83fa1ddc1b0556b947e1a64518556990a65352a69c2db045d1ece2dd885329a61eca102c66f0409559ea7086b2aacb185c3ba880eaac70cc480d5561a2fa0c8c83b555fa9a61ed2aaec1d517cd556e125901caab300640bd555790ae109aaaad2b702f53faeaaa8feb20ae0cfc7e14feb867a0cec7f55555a2863f9c1a39046aaa7075c5df5551807a05eaaa7c6810f495536022801eaa97180c3175549900617f2aa3c6030a7618baaa2c10b020a007aaa1c0412a83028406a553f8e8e3d0aa9ec0a501a954ee5f4878b17b554e602180470af554de325864f0dfd54d632086feaa6708d43cf868b107954c62eb84fcaa5f17942f383c6aa5b0a0c14f552b898a007a650c5bf194154a601e80410af54876a899379031b544c0e881cf031a4872a93c0f301f2007aa92c08500f6007aa91c0a102294c0641b9301107152bea57843c88eb11d459a552187b60fec212551f8bee13b2a8ec1ad039d546e2cd85ab095d546623680fb0a31545e33684aeaa2b19343c15513835206240e65511865a0df29e3d48908751ec60d493c687171ec41c58800aa1f0a0c15154a58c32529296dc7e925b620daa86c1a90bf9542e2868550aa1300d406a5507896e1402a82c8471591540e14183c0aa0306bc18e53e1831a4f82924c539096e117c92445698a7215a2a7fc78b0f122d42a56c5990b364b2aa3cd4790f694bf631092fca903039ca5681c4a2b3182421b9480a107476c8ac8331210553f63a7874d19f553ee3248782a9f31a644b154f78202054a9f5c609096e4dec38c93eaa9eb4bfc3da54f38f2253c641194efa54e18baa76c4a1092216baa75c6830d0216baa72d4e50a3153a6300856aa9cf14e494854e585d2145aa71d30b0ad55386333875a83cb07940f748ad83da22b41ea54df8dca0be43974997932e18baa6ec0ff03952a9e3c4878b154d536e3009320a9b31d4c3049320a9af10dc9ac4cc187e20fcc66053998e9e1f549cc881ea9ab1ec4a69d21b0c5d53463c4878b1a41533e04f82af04f153361fc94cb85060f1a4d1c28b0ca5238e47189a2a99349c446754c7812a53160c39214a987498c14054b587b652d24cbc99712855306a1d8502a97f1a1411a54bd8b6a4faaa5dc6e5104552e617c86e50e6152de055801ea96b0fdc21054b38a1a154aa58c7d5252952861fb83d7294152be31e88faa9431e64a50830d0f9a0e241b18361008619ac1328206a95b505c28154ab814a0a4aa54c4330bf9529e1fc8420a94b1d1c96654a3897a13d23f3c67f25911f963e787e70fca19fc3338652996b214c65a54a18b3616641fb92a0a67b06b499e549f807e082aa4ec6a70d5a194aa4dc6ad088612a2a4cc7e90789525e3ea87890ff21eb4383881ca92b495c21d54938d5e1f3aa48c685001608caa47c24f220552364268cb0996b214465a548b83e6522648288b2a90f1bcc3768652a90b06ac08281caa85f4a94a17882101ba0fac0e8548388e216baa40c56727d21372a3fc56728fb4c2c3d6547b8f5a51e649a8984a8ef05fc9818791126e2672a3ac66723f651ce324877ea8e319b4229546f898213d2a36c73f0efd51ae1ca87b0a8d31fa441e546780d2067aa32c4650a2d518e0c3819ea66b2e4c4b64c9da6da203a645c07f030a) (ReplayFast.packedGroup 6 0x372611b8239049a093c70888c11b1d36fe11d8253046e0dec70788c11b1936f6117822d0d0a01646cd4d9380b208b263bce731c8a23b41208e1491db08dc7228e7304b2096c6c98e8f118301641d0c68504610c0e76c95e306060f7476c95f1118223b41d08c771b7a57b263bc6270c5631da6decdbd057a06ec7224dbd8c562e540eb8c5298ef2b4457780e715f131461a883c891db0f742f78ed9118217b42d385951d76067c1a88c7501560f22473c8e7108a210463d48e79902212463e43a198a2371476a88d1119e239c4768dc9063e371c0dd8ebb02f20f541ae83a115f61d346eb4c518c4e18ac08e8c51022e04dc6e24c51a99a36f2460d5f11db20f7418180b5063e189c314862b053a230408b8dd3023a36fc6fc82fd0786380cae188af11e231444498e9a98a3189c3148c510dce31da701cde9056e380a6fcc31f11a2233c92788ed2b86224c6fc4dbf863e57ac6f648c187ba0c0caf88ed9063e189c3148dbf2be60f0c04d8e031cb23a6c01595c3024622c444288c0abe736fcaf9862718a157ce31386290c562eac63b80e718a9314637286e318a136fe6df8dc52b8622ac46781371dab189c31482fd078637543738ed4abe30f7418180b52bdf07d415355ed83763a6aaf5d5c3115e23c44498e44abd3047caefc04d00d9317eaef8bab07da317aaefc3f307de2e62a66c6270c56038c06f8ba09db30f74a668ed8ab9726dc9848a4ca5274a4c62355c18f7e1df26d8c4730a9d0b26141829c857757046d882bb059136c66d88e46ab83375475482b91cb13b662d385952b963b64ae08b5b03b2512452b55c18b4e16540eb81d528922ac276cc5a70c56165456d8c0903b651245394ed58dca31da768c5ef0bda18a4315841b05060f2275dc5a70b2a066a758c2311c37005c3294e0183ae2e6a6f2c1d71a91374e16c95c09b97013caf242c985520b341648dc52b82383a6d8c2a9057a0adc6e595c11c2d368634582308bbb0dbc10a430387ba0c0a27dc1db18110c0e18185dd063e380401281eb1156233c66d82a90c4e18a41e184fa9aff013c10c44fb860613ec2ee831f1c0200940f588af11e23a6c768871d0e423b1c76d8d7f1db21fd41e94d7f9d360c7c31487bf2bbd336e09d82fc8bbb36c42ee829e8fef189c31580a10fed21a616d95d88bbb13ec1818e011b620c7c31382a70bba22ac467886919b63684768871d0e463b1c75e84a50292154a66dc2a92bc531d6313862b00aa046a2eec1ed0bba197c74b4869abce0c7c31388690bba22a45498c751b423b4438e87231d8e3af4252855298eb189c31486cd078648ac37d82e10cea19fc63a871d1ba657a470f4c759c3657a46e748698c4e18a474b8e9b0e3a1b3437d867f1d1d13ee1818e0109f6336c63a88690e1a37946cf48699afe1c346cf45dd83c207bc0f581ed10d200bc32c85dc9aff05246bf4de58c4e1c343898d7f0aa612947614c7598ea35fe38b870d1d7531d618f802503d622c443d80a518ea11cc6bf8de5023a0514038870d009a374a6f2c6270aa135fe01286270c56033c09d80710e1a012c02681131ba531d63138c75019e154a66dcdb1053d31d6313854e8fef050c6dc47f18d8a09ea30ec11d01a9177632f8de51d8513ee6d882a686db014416595e4860736c414f8ed51c8e36ac7008db1063e395432f81ed11522a4c18182a905ba0b5c16f8dc51c1e396402895e486070c7c72a865f03da22bc47888a91032391c1b684fb1c8a0c7c1e883d30fea397418181b91bba0d5471f83f7007a390405285a70c5616542ee8b9913b60dac0cf81711c1e016400f45dd9c8218a431585dd0c3a383c136836b2bae2ffc3748e588c3b57643738e588bbb189c2d3862b0b2a30a40ed944914f10c0e314862b173627a4181841a89f70db418f8e550cbe07b445788f111d2391c72284fb07660f4471f831f0c4e169c2ca81d51c820e6c1b58e0f2b8237140738c7528922b0227dce45063e3ac2181c36706050db618f8e550cbe07b445788f11c8e35fc722861d0c5218acaf583b307a20f4c71f87f70fe21fcc72081b506d60db470795c12bb2371472c8cdb09f617744d0881f17b2075c6714cdb8c4e18ac5e781d719b50c0e052831f0b4a169c1d98e3f071e0d7c181821f007a055c00f55eb863e395432f81ed115e23a41cd8e409dab38046d8831f0bde17b41f583c7078a0a0c1868e451caa197c0f688af11e23b54af5841f197d57ae722831f0c5257ac1f88eb119c557ae1f5862b083e2f2276aced51c820dbc70795c12bb237141668e589dab0c7c31386290c563b545cc8bf517fe1ba472c95d72bb209b276ac62907e63484758c1d707a137966cf8de51daa3ac42bb9598abd3014410b55e7823a0bf2af2c679042d578e3138629078557866a695dd83ae2d82aeac3dd053d38066d88e012ba9576e5cd81d718d15756aea83dd1bf157561e6829e9c0336c47008ded2baa0a1caee95daabbf21743f783d2abbb189c314870d267e380aaeacded1c025754aedcded2bb63802aecc6270c525762aedc71d1bfd5766366868b0e095756aea95d78c4e18a4366867f0e0957563868e02ab9f17bc2f695ceab0b1dccac255cf861a0f226dec6270c562e540708c509b7301540894db183ea17b42d3862b0bbe16546d883cd03360d74ae78dbd1b72205c3fa8b0118fa)))) (q (q (ReplayFast.packedGroup 6 0x3a0c2a5854d0df60fe411a811b04d607d40bd8617256e1d1c73c81d713aa26fc4de89c92ad31e2c1ca8fb78c0655a273cca0d147e286c50a8a431cf20e543728fb6aa9310bc219855d0c2e552495b4eb1a8862694a2b8011003a192c00b82732ad60f9c758841f02f6170c0cf818707f208d2ab5ca0103ae26e2a61d56b03ae55ec4ea5443802e192c9659443298608cc32286b3299a004471482092b9f0f94abac3f9083d53364fe81d7136d530e008801d030e0ffc0cb819f083e170c1f2817aa887192c00b82310c8a1acc9ec94c303ae27f4506956b2885530e32580170462191435989b713762754abd944385ee43ec78e824721314f6621784310b8e12ba9e5d51b24294b2e42d92ab87b610a24d2c9a503ae07544d949a593a607644d2517383ae26928a4c3e7085145061dc85fc9db318a42ae84311dab1e8476c4e9b8fc617f2741c42f086202442e384aa948f28ac4248a2e948b20fc3298e811d0621444258a47148a4bdc5158e9b145d3b2e0eb89d4948b291476a8a2c948f3a0c42586531d02291c7654f0d8b8215ea77bc5c90aba10c43cc8ed9830e16ba523c84b10a220fc5238a451dab29244eb879503ae27dc0c192ca948f253c425842f0022007452389d92b3605ec0eb926f13f13b2e5158a2f0c5215743ca84310b9216bc0c18dc09d77063c1c84eb183ea09d2741c6531d0628a274dc76d0b924d3a743ce871d36418c19491729d370c8c190906e9d0f41548a0833522913a0e329883f08523a0451f83db1482210c93c8a429d03214c423884d148628a44a78a409cf310cc21880dd01ce397628f8a389cb30f740fa83609cab03d426285189c8f16cc3174e418a7a4f6271fd03d21f60cd48844e299dee55d2712c21b080e0e42710c57708b1328e2079418952b1a94a2148018cfe1b2432947e590761f9441b47fb8ff6173c4004a918b764f2a482c5a70b2a024c0cf454181561b3448245338c4e2a442998cab0a5e3292299c5330a82328a548c627152e2a542958a909c3f075c5354e1b907e10a270bc1bd13fd38566358c670e9a31b26eac0e11ba93846005800d0235383e2d38595289124fe368865283c7078c49f4e03843a019a103c66b007e081a6ffc685045d0c2639c83089bf309445764ded8c52218a6cdc66b04d200e41034c7784ce31da6c7cd9b1b1e37d26f4c8b110f601b26c7cd8f04ae39f26eec87b1161375e2f785ed2995374e56d8dcf83b22d6a6e3c287050a36ac70d82329b1b1a2c1194d859b8e36146f682531b19361612c824d1b09371e7208df5049e363a6e2c4a5012d0c1647788d9060937064f48dbd83ae27120dec3dd037a17bc2f68283079236f41a88eba9b7b0f74a9681bc9b57192c114801e9b3f1a141194d8783ae3532181cc07086e3002163c2c7060518ce31981e6998b33147208ded0476383a662ccc51bd209347084cc5848208e46fa4c778d0a312e02c823291e71b0414041bd87ba06f2476cccf07ab075c5e443038c56352c60682bb83ae2d7a0dec303037a0bdc1ea82bb06ba3aea15dc62b057617b42ef881719c22f5c0eb8b2c91d70fdc20f43d59b7e0c0a161c68b045d06f672288eb1cb206f472887071ca906f64758e59060636fc1618dc5037a0aec11b831f0d0a08c402c8d8d11da574c04d8023023e06ec1ea80b9110a23ca476cc4b04f923ae0de8303046e576434595cf045d06f616183031b8a390470782491ca206f416582c11cb2575c71441bd837a578c72c41bd858637141818dbf05760c7c3138629189609f4ae988eb1bba06f46c348eb9c1e39042f685a50b4e177c1a8835d1c7e0e3c40b836b19890e0e47883d285870aec181831f01ba391472083831c1e091c6c687f718ea36ac04c80ab037638a4af183d51cb223ac36282c329850aee18186270c520aec63b83c311da371472c83831c1e39041238d8d0fee31d46d580ab037638a41618d87965e1b8c59248ed8c56189c476811706060aec1c186290786367c7088e2104b2361c0a387171c31367e3158627022e18a41e1824104863a0c6c781470e2e39e2476c30305760e0c4764c7798ee0c0a6c1c05f045923b66e082411b8d0e0e11b88ed07063712476c23711da367c6e78685046201646e382591b05367e12d8dc691db08dc1c1cdd300be573c11642c7908618a46cf42bb870617bc2f683c70706037447682bb2bb20b1c70b82b91c1d0b1e16382b51c8d23b61c18dc906060e0c6df88ed1b7a375c2f785ed1bfe39cc74087f51bf23a1a6ffc5ef0bda090470a8e031bf30d4c1e24dd7860636fc7228e412ba2383c72a836f0fea2c7c72e81bd06ba3772476cdbf046e17bc2f688ed045e08b41e2868500b20d4c6eb8df91c82097c6c64df984b609746c74dbd846e391c73a824104b2096c6de8e169b9317bc2f692aa9b4b333c4228cd49b37366c12f82531bfd366e6cd82551b09367e4288d4c87070e0c73983031b7e3aec1ae8e870fea3a021c1c3031b9209041c188ed1c290e0e1818dbf0b4e16541c1835d03350e0e1818dc904b609641208dbf040208dc6cf8e03070636f26cfc5ed0b4a1d146eb8e031bf23c346cf87f51b49380e70f87f51c4937e63428eb09baf3b0c3fa8eca9b930c0c6df8e451d760d7472e87f51ca936fe1bd8dd71b9236fc7204dd786f608dc6f68df5048209646f488c11b09) (q (ReplayFast.packedGroup 6 0x14a490656df91f21202b6ec6df2dad21ae218886aadb70a2415154d78c121a64a6b937b2422162c4be92ecadb3086cb17542ba6da20523dbc93d11f21edca158480adaf1e8420a883c8b13162449c56d58e9a1ff2b69c79f10795b463bb876525615b3e3d09610ad9b1dd440b52058a964812b65c6990a721cc2b64c52701ce58cab63c46d00cd505e29380e7038a505cb1956c58d261a64694854b0b7e119404984b0ad87248449656c182aa14340a556bf807e596aa39c63f28e55af68ba834120c93f9e7f3905b22760cbc7f756bbaa36066280ac23508d61a2c28f500f9e7e08ca7f1cfe3202a1c7480756b98c9619443d29626ad6f191432586b0ad6b53ac35856b384d6036c13a4e5d8c9610c432784331cb95ac60aa814b0202153ab57c39719cd5ab62db9320ad570284b5256a98bae135ab53cd2107da338ab52c055022150fe023943e88a73c1c22956a3a4a2559ab50d2510d655a7e32086470d655a760218208ad370bfc1e45699894a1ae2b4bc54b29ed5a560fa8364ad27028408853558a724d52b3fc6992cfd5a4639e877f0c7e1e92b47c22d045e018c79f568da2f2070c7da51838e1a460a3e4c4690f9113761f983f1198508ae18b822a89b313642e684dcad174a94afd56898d32474ab43d0f506564392b42c5990b360e3ab41c27504d61a148fd568187660a7ab3fc2f912c559f6214841f07fa21729e0c499278159ee2db9310a31f43f48c78717230159e628485fcacef1fd48ef56758b32166c1c656738c8219343bf5671844a0e42b37d0fd23121c4c8c742b18cda0104158566d8b2a17f2b1dc7412c7559ae2db85bd1ab559a625b85250dd2599eac68822accb1494aa55663a4224c42b30c0fb02a5597e07a8c9aacbb0a241e3565b8cde0822b2cc0dd02954e663c49398acaf11b428f56558fba2052b29c62708ca1f22b28c28305d94f4e34f8609086e4f4ab27c10d003d593648984d6ac9716ec301875327d959260ff82a6ac8f1d349f6564587fa5062b21c3fd084150ce2579433095959063ea8996ac7f119472a546b8f1651aab1ec059012d4fb629b843727da18bab1dc66f0efd58e631487e9246a0f1aa8ac6412a29100e2019556811b02340fd826aac6f568440b421d80f60872b1ac999033158ce3739506a6ab4d543da56318e9e1b6c3fd46d98db21b5449d562f880e4e2ab16c78b0f12344ab15ce531d821c4c767562983ea09aab13c4310aba16bab12c60325d1588e314855b0c2e1f748f85621818a032c00f53ab8b8605cc9d553d38b6e4f4a10ec0f9043a054c033846d0a9d0c4e189961cac3f164c2d08198ac3b06040b2561b8b2616840cd53918b324e426d5cdab046558660c280669c0703e42348e02ab9f061cae7819eac2f0244ab593d8ac2b12c425586690561584e02a8035012d58464338ca2a60f16dc983560f8a7a14ec2938ac0ac1b273400f560b937e007a03bc17928ad01d603a800100ed10e629c86d9087213523d7c7af0b0a1edab04c7892c0f1b8c41192f92a0d4f4e9e987b6ac0b061ca2453bf882a1e840c393beac07041c491560193c6007aaffc9f7003d574e0c28081033156e620691f8a7ef152c9fb559f8f421e6c18e558f8c464a9449985d32bf5560630494d6aafb212cac75225a44a5602a73c5b529cd4bae2dc92ea8a27178c28953c98b764f22948c5b525214dee2da937aa76b16e49da54018a62567a185c66706154b6e12a95b8a49b0c9c92652b58f224ad20c4c1890395163e19f858ea487104496d473b8b7e50022acc843248512ee2ac873a885b10b425d43e587ca574a723c6011c8d38863368e20a9a71a2ca69438580c60e12907c4c5241d50a6052957ca67b063ca1441ef88124cf20f0c1e103dd23d601688f4a4ef0d7493b45798b7e15e218ac315258d57f63719531104157ee3c4881eaa57147428d846d2a5557e6974853f129225ac39947c98ab61f22afbc52b08be13f2afac5fd0a2702b4289498d8f1226348f9448f80b6123c2384979896e25e2af9c36506be1d043be55f1835a18ac3f186190bf957b60c1819f17264c22af5c4b72b4d57663ca85aeabaf152c74155d390b657463b6875aa1134224ae8833906864182ae8d17123620cf483655cf8b320e3a844d19121120cd48d8556b8c96191435954cd811e1ad2a61c99b252e47caa21c54d1d054aae21786510c8a170c2bd92b702f21dfa8e8c1930b5d473e04a93d89f67473c88f870d23a139e67f58ff506463f2a72ec6fd0a3d27562fd881490134b2c21984310c9619144d288090122023c35b94cd255620fc42b94c313aa274c51f8a31148606942de87891cf23ecc50d817f26ba0fc44bd889d254a071441180dd0dbe1b8c72e4fb387fe3ac61ed841e9cf3290c327864b0dfa283417b86e52255275696589a51012024495594c310ae20fc04794cd00d2075c4ea89c713b239e41cc8397137a26fc1f288ea9cf31e2429f85bb03ae4bb44bd8983130a4a94486894b26ae18bc4e585cf0c06207c93e89c9038626ec2a481011f6520269558e791d62510c4d294572596006c3258645002e070435885c71d06152c2a6956d0296046cae7842f00220074322820b02f609ac30b92b705c6202420f4e799d62510c4d29457259610bc008864f003a006c3258645002e07041f39149083e215c35885c7298e) (ReplayFast.packedGroup 6 0xf84a81421d811e4eac2e186172d6254a4b1181850439326e64d8518aecf58840a55765808a3882033c21f00cd58de0af9636a87b1664a1e536f8d324dba9ebc57b27ae4b02bb1c0cf02a15d8648d9436a6cf1e249b3575f8c32033cb8b575d803e00a48f885fd015a0532b45c97b0b9e5a2a189c17106255d6e0a581550a96046ab9fc1852c47185c2ad86290fc600a400f85fd2c4602b40a54e038122380ab88d61501ea4822b31c28305d501262e38177009153160c387a1081651a431487e30ab6185c2e18ed90b5e00a434484710a1e17f2701c1851c0551eeab98730a70f0c34b88531d8ec6511296fc2431b95263606e920892531534b8447798ef24c72487c0dd02a5111e48689488577111c15d8d4a888f1894223898d0aae1d342db94c5125234340bf878b121e15242a68d391a52117c34c947a921f1d34305890f1a521a64b9f490f8b6e1d3430580910b8e243a494d4c50f4e219c96f898d0c4a24a49c38cee925305a4494975aa70f53144c6874d25be5d4469486990b6e4e1c4be87ad0f124ccc6a654c583ae4b7aa3fc16728ad4e1e9089297266635343ea92f2921f243c34987ad032e25f40b39662a5bf111c4c685b70c162d6c9c38b530a7e4ba454892df128d4e1e2db874d0c1618942a680910b8e53145a0817f0f16243c349930d28fe16ac9c3573fa8fe10d4b9f498d931a5d166a08bb383ae2d624c6c4470c4a18549aa8bb30c262634bac85bd2e8a075c6778d0d0e9e0f3c1ca817f0f1651ac34c897d252e27fc3fe80cf0ba651e422f97171a715d163d3886700ee1ae40eb97452afe46324c6cbb30c261e9c223935510ce170c98b96052eb216f40eb8cef18d21d3c1e78399131a5d6e7938d4c9767111c9aa85c316b616ec302975b128e24f447c975d16821e2c5a986990a7e4bac5d9839502f22cca9aac54d26a95d762e193172c0a2ccc579874f276d5d6e31792e90a422d4c9aacca102ee4d52bacc1d71a515c16a8c8028a6ab170c30a855b19421104048970502e612ac2d1886b23e213049aa57579336484494b92f2aeab07d4b925611ac224edab18c69b15e558464be92972c614c461cc93728b030e541c544478f4e1894223858116b634c46a086130e9a16dc36c8d290122171cbaa8d0d0f164c340cb85ad02ce24a49888d4d124e4844b08891b12fa333c3d696c90d264e9469c57558e9a1b64ba9cd292ea3061c986574fa61a34a2ba6c0b5037d1606b23844703ae2d642c080910a762a44b62c167032d591e0eb8b548b0318142dd8b592c8e2d4a223c7a7088e16045ad8d3119de170c1e7874f10ce58c44c5899112364a9449e93b718d258146868395260651ac3d78d4d0b065b1469c8527096e5b2427e8ccf0dbe103c901574b85e25a8602f82328b03111c3d385bb03ae18145aa8b330e9e219c29d862f128625144a392a5252e24f4a4b946b16c23c9c5a04449a756007a223c7a710ce5d2c0eb8077262e34c4ba28c691a1a1b6c34d878b088e25ec4c188dd254a25ac9959303199e353420792030dbe1be439585271a71111eba5817903ae34c498b974500ee31a468683130d361b6c51485c30c2606943d388670c4a325c9ae87af1a5216043a380912ba64b042bf93430bca111c224801f2d4235343ea9303133624e425b8d390a963952b50d6a123bd5d2e5ad8b550b76181403b93172e9314ec5798b410c5e4d9634d878b072e4d92995c17f07da4caaba3c74f28d55d166868077072e31a2ba1d43716ad5d06296845f2dff039c37396feae7f13c4b9ec0cf13fd57560fa82832ba94aee2a492baae77040428c573983ae2ccab9bc69f2b8d5cd60eb8b52ae6705fc0e2570b87325c2ab98c5371a4d31169ef8c452cf55cbe4a59596a9af1b9c168478788be1e1a9e9c5210e614d562a6844109dd25de03089768e9314e4a6b46d58d364f4c9aa845f2d961d2436a572d80aa007ab95c5c70a9a12c29aac5bd26a95ca60418196992f16f464b4313835e0c4ab93c01f2c4203cc0a55725811e067cb91c27504d60614a5f572181125c7e0ba8196ae3b152472a571b80f258840a8552f881e54bab8cc645003d54be1ee952eae2f12f42a484f2ae2b16ac0cf41f38cca07cab88c4072e215c4e02f8110ae230f74a814961886e25849f24999aa520352024c449133254a4a9c8048ae1f02d40a853e58a464f92b86d2b12dad59ee305967aae171a7c3d75709819e05529a4c02926915c1e0508154ae0b17dc2f29703888213b2b80c60529ab16eca6a56ff8e6221cc281450b8a1616bab7ec6f92dad2a2e2bd8a8b2581135630787ff0bae1352b7dc72b132725ac4c956f985060a82b7bc6990b7a24f43db858b25d91b6629c86d8ad8750fc257552f850654ba9dbc3992dc12586b6196f68dd734141cb8c608db3182421b8699276d1b5636a86d912c21baab7bc5b70c12159aa1ac7e9081e51a4a1a83c6adeb06143e456a9924e24b495289172d52207ab74d6e929fa33faaf9c7a3275150ce21a86932865545e2e3809503ea4d0caf983652466545ab79c7a1081651a29dbc5bd276d5856232854b2c295bc69848196addf061cb76c095242d5bae0c38d0cadd30c7ca7e87531ae15b9e3bb87650ca551fe2db947eadcb1a4c3a387acadc749ac14f53b78ace24b4908890d12fa4edab70c69b0f5d483636784c88a53))) (q (ReplayFast.packedGroup 6 0x1e2c2db86012d8a4c82450c187261a0f7a3a8d463248a020c03c8171003e130406384f28db307f415d87a70b860f7c04894430a9a3d0c220949d26ed0f7eb9a8d2883fb1d440fe8d30843b518c922806902ce539a0fec3df043a1d440fe8cef1a8211863a986d8851b16840c292e0843b1d44698875107be16f4239828d05762a3c2e186170f4e28945138b5b1a1a069430886990a7205fc3c583950f6a5bdc4bd88a1133a24544b488dd29b2333c10e8d4d10ca0fc49b3958f10460dfc2eb87db0fb2118c2308439127622dcaf282370d72463210eca29043a4bd2a6cc78b0b7a1a643da897b11ba05fc1f681c506fe0ad416596caa5eb343435c8c6922fe4cac2a789ff199e0a0c20786f902020bc2146c7511a620aec14692f4a8cf0bdc4b152f58f4e185c4328bb30fc6205276cc46b0b5d2ece1f089fe851b0aec30b81870b860f7c2de958b2c0a1d44547857d0ab618a43ee87a11db231a42d786990732117429c96f7123e4bd469c89ff08da11ac5d98983121a121c2408069086a4eac95b801f0ec61dd42628653290e0a343684bb398d2170c4ff855b2e161d1c95b92c1251e05cc00f9621098a17f405782a0951f15f46774751ac8e2a3c3a883df2c962eca701c69f07321ed23a8d6470b76180c1ef85370c5e2a3c3a8894703ae24f45a0878b072a4baa547c1fd2e71257ebc68b408ea3591c30183df0b8658140fe87512e7257743c4853712be0e64ae3495f8b7618bc4a3893d2e6e1ed23a8c5c3030e156c31487a10b5e117434c96470b7614dc301862f128e23e42e19467090d0f7e0fe83df0ea234c46948d4d19de2d6c04885c70f12257c6a085b702d253641ca96eb033d257e3a88d3116b606941ef8d4d0f1234a404881fd19de28a415d87a70382156c30b93ab0af201244af8d0d02fe0e541f887e310ca5e2c4bd8a8f0b06538cb1694251a72189c2a5975d2372380c20d54258dc650949c6562d812228a429085271a72189cbae9623830a4c32a71cc6904123ccca479066951f185ca358747101d257eba9875187be5cd4b23975103fa2a3c11b81d70c0658b42dd853b0c5e250c4a388dd254a24f45b08b411666270c4e0817f07e20e5495a929d28d6563c1bf88230fb61f643a880532bca19e44af4a8faea22a3aa1ac6032cd10f7e0fe83df1a6234a46778b5b2ea234343c58395286a35042db816929b150d615d8617009202449d585c714525cfc0cf537b8932053297ac5272d924e34b6e8cce87bf0f7c048973487bf0f7cb2346d58b7618043a994e3276d0f7e1ef92f503ae07f429d86d528ad4bd60fe83df25ea5cd40eb93ab0576185c02485c30c0616ec0fe89c516822ccc29d878b072a18bc4a18947123624f43da8693274a2d5cb648b211c06588a97ad4c72c0a515c67485c302ce5dd49e48d2687bf0f7c547c1d70c0616ecba443df87be07f40eb853b032e1b560b38b5927922cca1efc1870b8618a43d0855b0b5e117415d87dd2e6a4e3c0eb86030b762d5c29d862f1286246cba196c9164107f6a1a86d51a620aec2be8d4103fa1e9c43286d90e8e0f7c3ad47499f3606dc80846d5a86a591c15d86d503ae16f430185370c5e251c47c808f00d215f45ac84372f02122236ac2bb0afa065c0eb975883fb50d42de82bb0afa5e246988d41086e5e3c34c853903fa01a4047848918d224344c18c9683fb0aec2be97891a8250d469886d90e8e14e434c8b5b2f1e05fc0d284370c2228a43ee85bd08e61b54634945702ce56049bd8927125a117422f889d11ba245c4b58d3907be0c543a48ccf07da071406e81fd0a3e178c54741fd8f161b7ca4396cb03fa0ad417f83808e93040437c96b125ea147a36ac5390d321e2c0bf84370aae289c512881b0b7a189464b839712f6260c3a4947911ba24344b5816708be11849958489190e34e436a8ccf04861be4bbd837eaf1f4ccc686578983ae50d42de82bb0afa5d64a2b978916aa14dcaa58947127a5e3664b8af2af134ccc5a057818d3e2bcabacc16716aa482c5ac5435857615f43d39781034a50d4bac80910b8e518cb1683df2f1234c46a08d4d1a1a18442db83f102fe2194bc5897b124e5e1c634945702ce15ac3a3875aaf17227495281c51046037436f86e3240a34e2bc4c1d72f0150d6bc081a5057615f4bac80910b8e518cbc183df03ae28a46988d0d02fe5e246349721261a58542d681851a7200a4a1a8ccf07da505abc4c0910b8e518c686878b057615f46a085b714520f7c3ee83972f0e25ec46e932b199e103c04885c72f064c340cb818502ea500e0149403003d5e1e34d935caf0706040b88198aeb35d64bc0c2bb0afa1894bbf85570b6e2d545ad8b530c1214ec04885c72a96518c4a18945128e2d0448d92a5242224f40bf878b12661174bc0935d2f062bcc5b0972107e2208cb0a97858dc62d5abc0c5c7012216dcbc05783857602442e3946316822d544e283df062615f49ae8af32e424c34b0a85ad030a2d5c01496c9286a2c82bc0c6932c6212bca2b843502ce4d62bbfc57d16b15df606783e92bdd03668f880d8aef70fac41e549d8c3215340498f4308821d8c256940729395de649b8946aeef12f4a8c57758a7e14ec6915743adae1b7c37c9742aee7170c645857b089e007abb8c0250cbe07c2bb7c15f008605eabb6c65f03d95dae2908150aed3) (q (ReplayFast.packedGroup 6 0x3d5c0998faca9c715842af831c9933153464c54d99046162cafe54a9851e02caa4ec8511a9d526e4258d50a8fb212c4288d52a8f335444228d4e95972144565544188d61462681c84b10a2340aa18c4bd2cad25a629f8968a84f2a5413a534190b64d029e9c5c125854bd62d992f4a7771aa43e653b5803e4dde2a5963ea6bb10dc9dd53498b8e5aea990c0dd2b4d4c6e26080b2a6171574a5453018c0a1ffa97ac74729d14b9629f854515514b8634486fea57b1a64395525d8c8a19443c1522f8c0a47ca8e9c55f0f0545fe18b961ca2f32ad42be8aaea10b04047dac5491e8b12f428d4e7d8ea651aa2bbc4f109e615dca1345678c02159a710c6e72245327e313931a889f113c2bd4c9b8dbe1174a20498785f2037c1f986e505a1257e8d487f523ad041e083964e92770bac17882270de2194a49ac2fb00d63c7236ac74d0f59121637c82ca87bf01ac24342cb897a151ca3242bb881e4c020fec653243e4b920c5c7a7057607f41ef847303160b2c034808f0daa28a46778c690d3e0e64b9e848503262d6c49a808f0c32156c4b684c10d72463473e88650fba06c42fe448598d20e6434f8b5b090a24d66a087498ea64afc98587ae890b31a434f8a2908e618643d385c3258615ec3a387630eea10d4242845d08be34e42a493d1290e219435c87488dab0b2c047818b07be07f431286d503ae2d040bf89348f6f130498446d583165ce40eb83df0596023c34c84730f4e1ae40fe8af3073214fc8c6917f10ca15240a38b571f6a070c0739179082a2c82242c5bd0f5e48bc24242cb83160f7c2de86d519de0b2c6a08753127634343db946a927724ec0fe818b0daa33bc1658d410ea60f7c34c85bd08e60aec30c945702ce2d6c30692bf1142249c908858b0f12246c4be8d4d0f5e4efc667973d12be011422c817b1c4219a4338815f210a0c8c8af495f92be4af469c495f8a5a1b9c4ba493b83161b5467782cb1a821d4c63487b7276d0b2e1ef81fd0daa1a640c58cef14520aec30c85c327562d6c0d2893b2c0a34340bf878b072a4bb44bd8983113a23744b587e312be05dcb9e8e0f199e0fb40e2837f01ba0b2c15a93d30299257e2e1855b0af6066c6459773089e169c9a4493b832e05dc36a81fd14524eacb9e893b1a72152425e814d2a32261a49dc1fd0daa28a41ef8699275631a40cb81772e7a117c29691d28f6f25f490892bf16b51b560c583df0f6e24eca2b86d48f6f257c36a818b07be0aec0fe86190b864eaca2b81770a7e075c4e287b7144b152464f47b78b7a18945a08b3316ae05fc3c58699072a117c3db9479128e172c974495f8daa062c1ef960528ae170c49dc16703ae2ccc5ac853f27911b560c583df03fa189449d819702ce075c36a85c3033e05f449ac7a70d3211cc35c85bd1682257c599878b072a261429f917f1cf624d42a4845f16ad24ee1ef818b03ae2bcc0c3925d16662d6429f891587321d4c723921b27691d467a2907b047a42ea0c5c3df0b7a07f415d86250afa062c48a808f0ea234346a08c6902fe1e2c2ab869f072e4d74a3c897b08ba117c46e8d392656152425e973b199d24560c582bb03fa15f43a88d0d1a82155c48a8a2518d124561ef86990f1605fc2de81fd0c4a0e5cbc3947912f6117c46e8d3926561524a7b8cce8ea3075c0c582bb03fa15f41ef85bd0c4a27145a08b5902fe1e2c2ab860125d2250c4a38933127a117422f895f16ae515cb908549097a39540b88c9a8db35de4acb418b857607f42be83df0b7a186436c8069011e1d445148d4116b631a4306869f2e7a062c29085491a72117c9ab8a8f120e2424667891b242224540b3817126b24c2421a946e922b117c23987a70d721a7c9c8891510ca1d2248ac1870c321f7420a96d723fa0e4436f868b24561bbc18889750ca619c415089fe8ea3075c48a418b89e610cc2fc84c10ea24c240ca818a922b1b640478069057607f42be83df0b7a18645ac8af30c021a7c29f92e9128e23e49ab848716ae11742a4893a8db30aec0fe819702e205d448a86d90a42152469c973d144a0f7c22f8699145231a48e9ca8f199e383ea93814a951f0bdcb7f46d982aa28a40cb817502e2031c00f86d902a524560eb819702ce0aec0fe857d07be16f430c87a716b62d6430086990a7e4ba44a18945123648449ac856b086a1d1c51289150a922d5c22f973d12ea1b7c37186e716c22c843ee96d6944b5df44ff491596b614fc23986b915e6474c8bf8f4510ca094c3ee907b06ae205a450d47d0ad51b6602f830d2b9d0f7e36c83df012228944508a8f19de34346a087530b6e51ac4be9211257e2452547c8a1144a0f7c04886d903ae245236acb3316b21b545794a2583fa0f7c2a694430b8e024436c82bb0c4a518cbc18a2525c234346a0817f0c1a51740b38175151e383c6344a8f8b6e155c3c5869b151d4b860eb8a2587be02442e3978328c60aec0fe854d28861b64312977f16822d6c300817f144a059c0ba92e11c1f383c98685a10b560614258949b003e1a9c26080c7282a02a40a652e18f1616dc2ab8af32c622a3e1cb978728f225f422e8a27a42250c2512c5b716b602442e3946316825e0c2a6944328ae574c9a18af309565e1c2228985003e252cb888e470a622d5a4b4c5311a4924ee25e84f30286146248acb3316822d645ad8753072a) (ReplayFast.packedGroup 6 0x133423d843aaf6b498c1cf4e839d06214c4238d4caf670274bd8c6c104fd5ebe34297ad873a08cc03185aeaccf127cb335701a7b6106a6e7c7150e521c848ea4a73909e5c0227dc4fb14e6373c52b4a7383aa075c55844fb95b613ec53957ab8026003404b57a594a62ce40ec8ad68cc7198c1a3802f03e15e8e04f827d01d6223446257a18cb207c26bfc36b1afd5d6e11d81f0aa87550caa084aaaeab17ec0e956678cd21adab11c5c710d6007c04084aaac2f210c720561187e249225d3d7a1174e4bc463554d9a54a246c371850103865362a91c0552a4558260c1819f2bda581e0a381a9039503de0c280f70395575e2939606aa93552419d832f228955267fb83231fd9526e0ac816aa8bb08f4127909ea84b0d548f753d98cce1eec3bf52f7802a006408a4e9b8e261c748f24e83a9363522640c17f2f452e8e005801502f655da5a3c52728492d16293960896072134b08417d82fa0b8e1fc977e82fb024490a8181030a0b8cb0b9621029624ac0cb817d2eb60034055817b07c60a8a171c091032e48540c3818102fa171c171975514225c92171c17d16060b8caca4b038122065c0be92150302032c0bd83e32ae9100e0be80910b8e100cb029215032e060458180cb02f60f8caba97549607100c048817d032e48540c281811256171cb02814b168a2c0c13582d905412d1604885c716890b8e048814b242a06140c0892b032e171cb0283e7083e0b8c5a2d7552eb600340bd42e385c609ac581c1f5142307dc0bd49298dc61402201c17d012224a4b0b930d030606040c281872c42052c0aa80dd0a42152c5bd8b032b2a0f9c50881d7184230ac61985b31c3618bc4a1891b2c66541c5ea86e308063102508ca11129e2e3a581c8530b760244494817d2c2e4c340c281812c422dec0aa854b0a42052c0c381832b2a18bc4a18945128e246c908893d17462c0c0eb92bf01ba2d14bc38bf517e62f6ca8392f70dc6215c5ff4b4581ba2e7c5d08b972c6651745ca81752a4d2c0e2dd8b0315a25e1c56c4b0381ba2c0c5a38b452d92541c58f86e308062d42581c5bb0f165e1c4a78b02974716ec5d181d715f65e1c5a44ba397465e1c5fb4b7b8c02180c3038b6e920b214c4824b7381560a8a508c84b169a2dcc5bd8ae707e21e4430184b70a76283e3719666920b214464047b3909e5e920bec0911252171c74d8e8327b2585caeb85210d26241403b9605242a24ac0be87b32b2928164fb89e113c627d41ca97aa8f6710bc1f38617083e10a495b83eb10ae55243a381a307f21ecc5068a051422283c5038a0b072a1e247db47b3ac461ecc5198a39282e27cab11c9b51392505c4e547b38c0e20244f089e313ea0e543c587b29d3702449d58e9b2c4658826b3c6110c26359aaafc5bb2abd5eae2dd8605109e18bc4a3893d0f6a1ebc3a7953aacc3152cb3057a9909a0f3cb0857a1af422bfa6c7d68f045e1a146c757a7a51e082433584aeac231d3cb084e9b9d365652bd2c74f2e015e8e0d29416ab2b0f64b3e4e9b812205542a5814b2756156c30b80492a4e48540cb892b0b4e061408d9595015a3a6abd0c1d718f52c0ebd081d716055e8642483f103ae2be4b038af6af3f09d41368059046935fe54988191afe18dc0f3579d8546080a8ddd1bb0399486e2dd869925d2486c3d657198b9246ee0cf819b00aa00dcaca5077ae3208227a0d11321720914121823923763d0483b979b80725cfe33582088b1b16341bf48d5a8ae023c46a826aad3b15842ad817aac6b170c0bb9634a2eb0d74b4e48fd809a008c08f807083c7195c0f1843b11fa22da8a5c00d0229177612085dca2873234b9f8baca0e341c482b914b066a450a838d79b20e20c8c8ba579b86420ca48324e6da9c639b2bccc0fd263d140648d92a50a015e5e10782d2af2b17243e5579384a256babc8c09b01795e3e02882b5042d5e3681a905f048a40827e2cfc506664192bc5cf3f29055e263c8837eaf030f84a87577f87b2107abbdc3e92ba15de680d919706764232baec55b0abe1e1297cc18327b5207e3c58397265517563d0883c8a03140c280858b2809046608c881f133a268449b88a50baa071208cc5db0ba604640e2450590464be428257598fd220d2ba9cb3319de075c5ee5749801e002c18e8649046510ae32e84d308555d0e23e843a9feb047497285431a513fbe7f78ff506863f12966c6170ed64b32996d32d035257b2149c6cf05255cfe0eb8b04ae7b00a464f573b9096351ab9cc85119a55cde4288d10ae230434a18566ba5925c32226c76f0b821132b19c5272c65144e2fc8512a9d316cca74517f835e45fa2b3c5b30acd51163ce9444ac2716ecb3555818b6a5602ae9c1432c2555de2e395d2831306a40c4556baad655daa4bc841292d511e29a9446a7d714b49f556ff8c2e203a215c02d085556264259588a9b716dca6d54778c4651da187c5b5061d120e2918482add712fc36856dd8ed63d0a790c7f51e415b5e1a996cb8e821e12b5dc84b156d23261e383910d163cb2451c8c911455ac6acc803b08b219b43e656698d46119c25446f78dee147ab2bc6df2c9f103ca3456318cde1e12b16c69d2bf157763cb87ceab9f01ac34e8f4eab8f1f8c42d8814ab1f1a8c3e747ed8fd61fb454a921f0f2e1f32a7bc7f906721ffa115c31904553eb63ea87fe9eaf))))) (q (q (q (ReplayFast.packedGroup 6 0x4dd2b6bc66f2dad629636095aab147139c06a46d58b6a1a6436a5447a88e4d5ac50cf19313f04b4777514b82f6002c8a5539990824e6298ac179262962763ab94e8b13700740bd58978d36625ac4cc24d213d625e298955ea97f09aca5f8274b12b007c32595a3846a48da7afc1bb03723d7a7b4cf69037641aaa60c18330994b6630c8c9e8527565c22f94c081e32c6c58c89ff01e2568c1f7939d160903c69ce84050fc64a0c0d692d907f60f6ca8e8b090b420f1c06e80ff01e21e441498b112bae57c45875893a5d22c32c48c5310dc61402c47c3eb2a3962361f79434ab474a0c584486b896212b4222886aaa63117c29686e32a62568ac45c23b21f562261e19136b10f17e42764cb182f215fa5e0d7d9062e5f7258cd87b17822c6465854db8ea61e2c1ca94da90e721cc9c6582b82f260aac42c0dd263d620e1ff8c8cb103060ca10c095034116263ea87890a4e12dca0686e3284216244cd587f830656e293ad53924e95e2e35e978ab0e7076c52f550d8ac25432202c9ff080a0f6cc39587db0ee2ef2855c4bf09e9230613388c0a14342ac8108331214161ee97889feb0f34bc45de587783aa2a5ac3ac3d7085161ce41f9871885227fac37c3f9084d61b63059858a84b1d04a124cb78bca1b42202ccb7196210144218cb2996f101465b586b830a067ac34c3ff1de9619ec3390f9214e08e482e5867b0ce40ec1209024b0cf08ec1269096b0cb075c5e14cb790a2212c65b58619e2e3c2411c8efcaa9b0a441e554ad8c2e566c3b580d31e8e10bc33487971939386e1ed8e1aa91b02848f54cb583b2293a202d85f0809280e048930d2f8e065c0c0954c8fcb0374c214405b0c252344ff8a03107e32d43ca8b1917821014a5687e52699618e0eb8bb08f53247c3d496deae87009cba15861a91a32c4c2fc94f13fd490e41f9242b0bb17043e7585ba152094484958598b6a15aab22d6bd1e155236a468795107e59144ff548d8fde5232bdfd27913fd43262a684f28fcf1e54bdf87e7106d0b0684a8fab05824322241c4370905615e17282c29633075c58c468d845e0b0c346883aa76708bc161879f27651ade32486b6b0ab08143ad548d996a523465753c189ce4f026bfc5c3256d05660ac8d7e8613056418458538c5221920b6c565005a05b447a58518f260c72c27c64d0f09613604781a0b09749542bf4e25830e3892a44c6df10455076a4481e0a67b4cf42fd941cb0934f842d758478f3217249b0863b0f9561163d08390b087023c0a5452f88be14bc28153e78dd24f9a280c5011c8d61063c89834b07f21242dd852b307a569c48d89211286267c31785cf2bf560f62dd87890bae17344cb583b8f1260d2c1cc8cb124960de46f93289d8b1c3438e8ec49cb7390c3fa8e5ab06b565c374894312364a94a02d4052bed60ce30c97c4b063185c3b5880eb05f1e54a0c491992321ffa1dfc3bd077d60b63ca941ab0571dcc9e9582980260352c09c6af302514a630880b70a51609e30b85fcb04b1724996582381120672c10c5c92bd9607e1e083c7035e5682c0ed4eb0d69581e0c18b932c0e4c22a16d42d28a5606e3af876f256160662e287cea71f17149c757cf8c061494be7581783024aa2066c5f90bce153422280cd09dd323e30c8c8eb02b12f4904846509de050c25558138b8a12c2c08c50d078545d63379174ae87195cba1580f835a1fa420883c6a48304c403649419526498c920863512816036c06902504961d42c06c1e904ae1d42b69c22f05865b4ac05c41126615c0e30a9702b0131064087883d0bee17ec28f85ab03a55ab63a996acb00f1e642e493610f96199cb655805812a4852c01c2f52f2d600617b86e705a55ffe0c0817125515276429949ca7031a6c9c057fd8aa23d0c2a957f590b610a28b1c32322c55fbebfa97eeaff7060c0e557f9afea2fa2bf7d7ef17d55fde0568114afeb5fd461f875718655fd63a7875318695fce92b80c0afe3049c0908ee2afdf1d345f24ed58c523b524c4c18513115fb677681311ea159e63a6874f17c94b862d786cb25c10a360c0828ca60f1e2498341c7838e59e2bf5c5430d32447a951c40925453ba635a86b30f323ba28fad1f523461c1c8d2492b812a24aabf4c1ab039559deb3b91e2ad7b094c1239022ad47210c670548b8066522c21d4fef8fba5a8a4a8cfef12a25af2bf3c343208d5f961969070a27744ec193833d209144ee82d833122755f8e1fb91eeacbb00a4b2e430f886e0c3aa49c5c9292546fe32f95aea0f346fc83e865d20f146fe332865f237d4ffe37480e327fe2072bf0c91b254a4e342c5881cafbf212c3c4921aafbb1e641c657db830e0e32a53c3d7294d2abe1eb88ea94bf2abc9788a5eafb331249d6803702f55f5e31f86852fab1e143e6532b87264caaa40c45f29015f4e33f86fd0c821acab8cd71903a15f46881841d21ed5f3e37484b72b1a56a2be4c1ad2f915f3678a85fb26795f2e9f88652af93103490352a185460d5c15051bba3765472561c799254129ee032823094bf29ec56181d714bd14062808942af8f06140409214ad1716ec3c4884b0d32486cb4587acaf8b1f8c1f08814af871f54421881caf830324068801ea497492c4a057bf8f2a20eabdec2d90d0a0fd249fc55d0abe17c42f9893eaf7751f46a688431a955ee63348458af6f) (q (ReplayFast.packedGroup 6 0x1c1630b89ee839b26cc50381cd0ca21e9c32289ef0efa281443089e9144628b43a6870530fe2822503ca05145d1c164e5864f0c960aa4374870523d107364e589b313d228140e68a2f0ca21e9c322877d10c2281c2cd864f0c96288c516874d2b721c1450486e923d10736503859b140a06b44f489b30b76272c219855d2be2287c4e28a23145e59943c4894524224afc50981ef142e6234504840d0399281e5038a0513d226cc4e5861b0b7618ac3d38a1f138a288cb32894524224afc50981ef03065ae2503ca07140a272c3718a2e940f26cc219855d2be228142ff89e91396193c32586fb0ca21e9c322877d10c216ec8f48a3d140e26844a585310c5d281e9fe8a2c940b26cc3d38a0525de16b4433941a940b10cc2ae95f1143e1044a8e89e9139626cc2dd96651286246c29280dd2a0e1b7c4f6c9ed258927a64d987a7107e27a452389fda83627b62d692ee93d326cc424884f107e490ca908a48936b0fe4c6344038806272c4f9853113663a042dd89ed13fa27e44da89f70c0a53bca0649b58f1216ec4da86070c5e251c49e87ad0e8e27a41ed875a93fb27b42dd8011003a006c00b8f272c021e2c4da86070c5e251c49e89fd129e27a2201c403136927b634c89ed13d527f64fb85bb0f4e10bc50287ad0e8e1d3465889f0880726cc3d3840310ce21741fe977f13b9100e4e589f30a6226cc74085bb0c0e18bc4a192a512361e9cc5a89e9129e27e4a9889eb080627724f6c6930d36473c4ed49b393da28ac4d98a4324f228a24d9c9ed140e27cc4e981a514161f54514881b1396193c3258a0f107e1bec37189b3143605fc1f89405134222940e28a0101ce0b8c50649b393da281c4f98a2b1396006c00b89fd1dee044c6ea89b2941f27b4515842f141e28ec5108a0b13da274c50a83cf1452206c4e5864f0ca2192c32286fb148a1b8c8da83d91401283e4f68a291456282c3f7856330ea626a505c9ed1452281cc5d89f2940f27b49788a2893db28ac8b989ed140e63249ce9536940f28ac50e917313da282c4e58a3f0a4a180c25b8a35140e1e445074a07946e4a0c9ce8a06946f1ba450c9435146b0fac94f4a198a4a180c2c2858b0c5e50ec9c64a0b93965f3c941939d143254dc5058a370dd20fbc3c88a3525a2208c4cf89a11242252c31785830a06633e06e92f8946b20fc4228a1f2a4228d2be7c53113954b462ff85cf0c0a27bcbe749eda2e6287451589ed25a2075c4e452d1945628748b992d113da49e46de52d193da4b446de58cb9286391ac62c091242d4b464f692d103ae2762968c9cb318620240eb89d693db272c4f689e924f227e4c6192d113ed5f8604884aeac170fdc2134ef984b6095477c535780d21a4c9ab5173a2e662d240ec603096e5634bf0881d1286161431751738382582c4d692f122e5630e30184b70faa55f250eca2b31862872c60c79510aa328a50eca1d318245ce8b989a6b183287400d80173181630e0ec960b83b6572ec6289b4a0331e4480c54058dc61e4440e50198dc6501250ed019143a582c6de8ef70bbe061c2e4811d085e004400e801b0c8a0fdca31960515865f64ae58209256e0dec3df8426ac17075c50eca1d147e28c480c89cb0b92510c9d6960513d601a44ed85b90a56565c4a388f90d3a4d5a80cd8cb147e272c008801d0036005c5189019319e14c44ec960b07e21e44c6887d5132e16e4c6158d193ae20246de58cf83ae406651898cb147e28744e58011003a006c00b89f92c021e444f490190dc65f0c4d0894b25d2510c4f5501993f226d44e5842f0022193c00e864b13ee3b1cacd885b0c324d0437d89e102f61b8c0b490189e1b185478658cb943a632ac66c7951945632e93c8dc0947f1944322864f0c96291250ec9cb08661574af8939d2a6e28749788a3e943b4a0c50e92f1142d28769ce8a1d31934bc451758c787ae107a50eca1d25e2282250ec791146260d4a2192f11439631697889c4b187510c4e355378f2a54dc9624a3f945a21145174a2b947e27d49788a2a9d97033cbc04a3f9d9628fac60d2f930fe04522c4ca411d021884a068589133628cc94b92ab0ffa1d3451d4a3d947a1d3452457cf948228d4be78a48b157211cc5558bfaa8e50ec9f252ab8c2a4aaac5ec55d0862170c76a57558dce5202a23c5350b7a1a6422f94469e2b105c78a818f2ea93fae17381149f8b16cc9f64e799cf23fac19383311f8962ee4048a40b16f14ac28058b5934a27cc4d381db13695f9e83895ff2fce44eaaffd071067244ea763c42f0022007400d801713e2566caff4a31b16e274c309860d316927f62e4864b0c8a061c77b9605261a27f435a8a310d3a3b1ac5bc605316d626e00886510c8a1e14c4d98b999264aa2968c42f0022192c322959b10b60f94c4d94572722065c96895bab16f181c3009626b16b10bc520959b1475589e2178011003a006c00b960d2b36275a4f7c7e313dd41962e087992c4d28863b98cb09397272c5104a398b8615ea4f7c62b035a4c2a4e5c9cb1472075c97889ee9963170c6584e799fd639e4192832f20c95e6e134979ab167100421158b18be617b42d758af8bbe1784a7553718b724dc24eac5e713a962b669f86e719a9361e6c38c0e9aa7354ca3c8d7ab157214c63f58a98c2e4ada6a9cd53109e3532c53c7990f4221929bad2150b8e) (ReplayFast.packedGroup 6 0x15742b08aed07c658845424819809a04a403847ab83d2099c1508aec8d4338dc71381e904ea0a846fc407380e6586a1a6c267043338dc38e8e3880e7156c2d085930ac205ec01b819e800f0c7c19a833b067a0c8c7178ddb1c7638ac0038e3704aa079c6d385610c7218c471980731b11079e01e969c80e738e40038e3708fa4502003c55f0cce49ecbae8e3d07c21012000c001000e0cd41918e2f074638aa003c00703ce22c443d80731c6600cc10c8da70d424c146c4804f069a04ec71346a183ce01cc71980331b86389c31bc2b511710d3611d806c843300040f388a9103201cc7198033043222bc44a834d11e2224a318c55b0ac200dc1aa817a86b717cc2fa83c8869b38bc1a68e3b074638ac1ad8ddb036e526a1adc03706b65a721a6ce2f07464934715421983ce01cc7198033116221ec11d82191b1101ce458887b00e6369c2ad834d1b1256641a7ce371c721c74713434d805608ec10cc04f248101ce45988f7116221ec11d855b00820d3471a82191c6e5664bdc8d8908e600940278072869b01042ad93c109ce38dc15884550cee38ec23987ab0d41086638d8e3883cf08ec018c1ed000f197c71c4001800222ec474859f0b4208341c880311c620dbc11d839a8003167c2d0820d072200c4718836f0476156c0038819115200049d882191c6e18c4bad8033004a38ccacc8d88800308ec2ad8001009e5d6cbd08d890cca38dcacc8e3280630c7c19194e31c55001e718836f0476001ca068214800f4fb47178e3106de08ec31b80311c56079c0039434806319dc71b8e3106de167c2d0820d072208ec2af8561063a0d341a78ddb1c76198c71c88b111ca00c4a1ac213281b0acc71340318ab601440278dc31b1256649828e331b4e134c01853ed8bea17cc1e683c6a60b00d42ae856101425cb294cc5932cd9458e19e91629d57134c75551c18c7e190437e4eaf89a23aba6a9c7a71aa544ee00b801b0221354e6a988491082352a7ffc5b526093f2e0b395809f33171c04a92989aaf355c29e853b1575355e55c85451aad25464a88f93238213448e545118c4e167428885fc92a325448eb84cf1f39254626684d31f31163e4a88fcb0b1e3f1c19e8ffea0e34fb489d9070a7fb061c1c753edafca5f9a7e5c9510b1e0cd419c8fca9bbb00940f58ddd00e54fae43886dca283134c5244a0d87764502504c86510c61efc40b486d8f3a21b2387c70f22561c64898470f8e121c3c89449df835a52624ddc6050b7653bc96649a9941226a44ef8a0d03ae26ea4d4c9a9039a03fc1fd951c935328344d481db13753fae05081450a1a017c7f542bb8fd20aea162c2c52f45078e01381e296e702845b9521b90a6486a8e7c539239d45ce22f9172949300cc52453d9804657a251bc2e9146d4f1e0c39844a7272124c1e535d8cba5eda98ec07d2cc13a6e3928e9aa12718648494fc58c063f1280ec66520390c261998308a5a3050cb5552cd90824ff2906c73d27b1359e3038d66a043216c96647eb8fd6408272ece5d0399144e2f88512816302c4906444d8c2a1132955c2d907ea191cada52438c2a5dca5d9c3db176548beb0297248aef185c2bb51cf8b6e4d72450c5b7114145ce2da93eaa1270f6cae34e038b7a380a83dc1b12c712d164238b449b5736ac11650278c1252f273ec5b71cf94096422922ea0431e7498e501d806610fa787c7312ae6391a784c68504ce61a463b4e818f2e1a14add4dd58c7e19243cb86a530ba1e126dec22707212cc63f59444949319949e381e0947f172443342e785ce571251ec65f23d923ce157809f11e528de4179810945b0eb43654a2b84860904c304a1f865e0ccc846444f8c2a113a50eca1d143e40ec122907a943f08fc11c911e943b42ec84b825120491c0650e8a1f0e02096c12c8f0e943f2874784909304ba42a250eca1d143e090c1228f2e943f287478b824b21f528761208249048e3c7250bca1d142e5e3412082492079287650e985b049a095484c4a1da042407412d9026942f08e411f988a94271904c274a0f8f225622503c65f2b65272e2e3808b033122e611c812d05fa234492788b923da18c4bc749c786d62cc24dbc47308e126ce6068c070e9a302a4d2c6432725162637c980885e716cc94a423382f6007c0c2896c839b073411982f303ae28a2179c1cd0466069450789b30f4e272c17989a503ae29045218a150c261f541e78588934b26cc50786458f4e13fe1eb967c85e708cc0e681d707fa5dfc500423393a6283c4e289d709fe272c0e689b30f4e2694119817d137108ce42789c90c1e19144d285bb2cca250c952891b0aba10c43258017138e281c9f693e501ba039c0e189cd0dbe26ec9ef85c307f20b8c4ec82f32ada3b54c2182328c8b10bc3a3874f0e9a26f465889cc89ff283c4e289d713a618144d9884f039a1e9c4e580110ca2007400d8645002e4aac3be960d0e9a284ca2189c70a56565c5488943128a251c0b3891b252e24f427f80e713760fe420f945707ae26dcb8589bc89ff271c22f850309fe175c3fc87a72af65adc386912c942726940e64a0f839a20246de8a288807062c27d41cd88064bc40e68a28923f247c4ce9530839b100c97881cc9417175c9794a0587ae27a61fd841e839b100c4d9862b0f4e28144f481cc940f271caf589c893d3060c2e192832d71))) (q (ReplayFast.packedGroup 6 0x5e8e2a48518af430f6c6419769050648ec14f578d8f2a20f29adc0c726b55de62d581d0ae5f139c15355a58b420742953c6e32b4935e64288d449aeb21444298d749ac721446bc4d2fa54e4ba260ec1d914bd2dbe5b78d2f1ac6075c9788c1ca5ef024497b551190aa3c9aa7bd72f134102c60588a0ca83b1f543c8817f07e24a744cd899d252e237c3fc87ff29ee5442288c17704650186030859d0bfa1444bfb501da83a4072bb9c03f2e7d5dc6916875aaeb731bc4228c68a6170734313930aa28b179c1e451138f16557a06cc55b2a520362419c83321bb1cf43d2508da11a451482c833d22d11ade32186b69c4f43741908e26a1bb453419b8feca11b42348338331232d42e63f183c8a123178c2f380b2857f0aa46ff90912196427c15f9112a123437485c82ad2121437615582b321b9523ebad948f18ee5dc4881823921595dc611d9898aeb7419c822825904823c1463b902aae73523c833904504b23c12a47d48f1e660934791548f84a6523ab43c4310866145c0e64fff8c123ffa92eccdd07e635ca7ebc66f0412099492e9515247625fc436838e9fab5a1c7ea8fd6ad0f5a1c7eacfd5066e0c948734fd59fb20c847ea508f856a423ab9ac55b304d5cb60c0817aa3a30654b4e91d0ae4b0054005817aae33040c0c656b9807a00fc73c56b78b865522b55d2cf0f953ae60eb8eb8acdb14e421b84d8accb212caa3566197ca075c67d565997c2075c67b56398b7618baaa4c617277249d4c544f09aa923c247e6560d812a1abc13a5559801a5562afdc3271bdd57d6bbc95f5067a0cfc7e655f59fee0d1c83352dd8b924b72af5c13d02523d5a9fdc63f27f51ace93c83fd0d6649843cf9468abd319ac35946f58dea1e7cb2755c58d0a3bd4ae253c788024f1aae3c795303157160c393ad2b87485435c55c18f42063c1c8933da67a0b9c0e855b99e7e3bd2ab6d8ab174d26ae32489aaa987184ca614c858faa530cafd4c838fc6315630c8816950f2a1c62a8a6891cf239c641884d1909317e3ca883698ab55b45d2490598aa31ec42589052aae320a62ad8ab2aae24144268c7c950f31540ea81d7150d315652681d915f9313662f8c55189956d6186822507114ade30a85c1256d417e2a684f09f2b3e540db9004a07b417c12982592079417e87d824f20bd4f9e07193e6ab67060cb8c936aa6e70e549b9557bac425962ab6c1d903b62b42a9bc61528dd4bde2e393a491ab023c46a826b0cd609ca8a5d2f722954ef629d93bca89b1f7442a8814a66f5f0c99b872aa39f51348e751018fd20f2a878d78b071d423619183272119439627d85a90b325f82821d5f503a540ce872903321e20c8c8215033867a0c9c81950e5a20240d419890e48827063c2098108aa63167c36592ce93bf10444ef552185c2015428681471b95541e1a9965aa9df1974016843a9b9702ac08a487580da21d46e551ed8cb2095c8f654c9ae6a3002a5ec75d0e89526630c84f2a73f4e7c66754798cd248a42d786b1288b170422c5443ae72333aa1acbc903ae2c82a06c615193d4fb62e085aea76318549d0539f90a63342971c5c509554b7e40a861901a949ee13282e6923317642ed891909b54936aa08f3c8ef71dec9605241853e10128a0c1db14fd408e06784f29e13419c19290589d9307545504eb983b629ba757c177032d370e6e18f0a9d5708841c84e3d83ae302a71dc18301ee4e7a1a4c1e9069138e60ec8a549c6f515cc21817302ee03141194d979b2e207a71ac40315b538ce4288b5a9c6321642134e2f83b62a02716c6690cce4ada715c1d71a95389e19290009b87370c8574e0da61206626fcc5c3151537ae94792b69bb7010cb9f4dc384ae408a6d3d78b0721362620681088f571eac7558eb891270f744494d538b3e16841c64c5598aa0fc45ca4c518abe156cae0495b8266030a10ac2b704290d3e15b834e91ef2c2458d83f115a523a61d5838c91b31fd4764439b8be2156c2f0839a91770b6c77a41eb848a07aa2eec2b30bb922e61368a1715d9224e1eb89fe8f57133c7574359826e53221abc2631de90d3e120836b042b19e410a430991b20c221a6d26d01790d2e3fa8d9082db19ac97140018ab600046f5834d04320d3c6cd979b2b320a6c1ac8357069638cc6d38e391c7638b46ed816d1c551a862f885e109e50e6ea1f9267093213ca1a6c0011bd60d341cd961a87070e0c4ad455d80e60adc121924687c709041b58c5a873717d42f98c50869b389c0008deb1c720864bcd871d1c6d08662d08593033d07ae33b978e83c705241504073856e4b7a000c0011c5900c66a994791a91001e23e81e2800307a40008e0d000e01cc713824d069e00c445788ab11d2233c10c82fd05520d346e182b91c620a7c4ff8aed1e1207aa1a6c0db06ce0e6a10cce270432370c09d81371b124c146d34219823a048c094812f1b4e362471a803500b2099c6e240319c4e0934003803080e700047068e27049a01cc1a687ab04310d367138da7026e093400395c31156233c17e82a9116221ec45788e9005600047068d890d420e6c036868506ce012c11a40738b42164c039819e83d736240128e27049a001c71c9771116207ac43d804b00d907ae12681e903d622bc45588e9119e0e6c17e8367055252fa039ce27049a01cc0008e0d00b24c146e1812d069a) (q (ReplayFast.packedGroup 6 0x191497883d7129e2f4461b8cb907b62dbc5e08bf717ca5fd46194be5a5e216ecb328943254a27c4bfb4bc1afca0f5a4e6c5c7132b0244b0a45818d36519a1ebc64530e619144e692f119722dbc30883d717822f4461a8be517ee1b6c1e7858124f230dcc6187d50f22309c3ff898b132a4a944a597c32c4a6064b748c128b032f9461a8c332fde16ec3c58580978332e45b7864507ae2734978861107ee5d445e0960b0fd217545e886df186a304c61986db0a764ba4ab992bc97a3075c32243d7939a4bc430883d7155e55d40eb8c3517ee2f4436d853b186230dcc6187d530321e441f78c272b124cdc6098c798d264bda618c3d714770ff420f4645a5e259fc32292f11862330468d81a519722dbc51d8cfb129e35cc9788c3107e205fc0d283db2aea3374a0b8d6b18f25fd46b74c798f224bc461883f102fe424c1ca92b5133a268449e88a525da07146ad80dd0122152c0a94a3b929e35cc1ed83e5307a28ec18992f118620fc40bf8cb916de55d466e94171ad6597c3c88d6f21264ad44ce89a1127a237c452881f038a31e404781532f42152c6ad96130d3253e43d682b50e8e32b41c082ff1cb133061fb8eb10c8b35c4660864524f254f49788cb916de18444e68c311ae6346c67d925d8db65072660cd71139a191493c953d0b9232e45b792f1186235cc68d89b50db606949818cc102fe33744cf89a103aa1b944b588a514be071465680dd305231e417b872f0a424d2c92e553dacf21912a7ed53d053d4646b8381528c8b5dfc65c86450f022dbc6b88d6f1a3633eca7e86db072a4642322c6451add582e42e960aaa9b487caa68652b08b252cb32583d81065c7ac14c1f5245d609e34d9112af4332e45b7852124ba171c048846526ee280c255567f94be076cb3f56e981225a5a92ec53b0a72356a6bac00b3051273692e8d7524f2273292ed25d1ae156ce3c8988ca68317dc2fc83c4859b0ae4166872e9973132c1308cb9107e49746b89833080949768498d6f24f2210c6b951b787f656ca8bdc0d30f261e12849c84d1ae2253c4238d729973132c1308b81268233ec8bd8cb9212635ba65cc94f25e230c465c925d19ba35cc0d28789297626744d0893d114a5f9468d817f072a071497680dd01ce356c9048d6a99730f6c1fc91b7197235ba8dbc3f90f4e5e84656517b899609845c0934119f64bc461881a51ae2609c66e917b1ade49e46b9925d03aa156452f899d1342237c4528cad07b2033c20f83f71a3605fc3c8932b038a1f9463c517b89960984c138cdd17024d0467d8d71079e4bc461887a72dd21e04bbf8d1b07da0e548bd83fd195a21741ec91b6aeff0fdcbbf8cacb04f132c13082e319594d069788c31034a609c30c894f268235cc6b78789136a3374557925d2976346c4ce89a102fe075446f88a514be207c0e28c7901ba039c0478d6b0a92054ac13d2f1186206946b889b519ba2abc68d817f07da19146b792791ae607549818a5f134222940e28cad01ba039c0678d6b0a920542beec3ff2fb95f9e2a194b8ae772164214567f83aa30c2b24c5432cfd5336b2f9208a95318ac77b9824918317243e6819d11820e42a07c2872dd54f560eb8c069c6315242784d63812253324e6c84b1ac509861308b5904c22dbc71889cc9783061c5e04e3185c62c4a60ec069275927365ac89cd15f70fdcbbf8b12939b2d649788ae3183a2d244e68b2725e22b8c1f68afb170e253c1fe98c7170a2e0c59b8781072a1d3c8bd4afb939a2e0c3c588530b762c9c4f8899d127a5e1c57d808f1c620e5459b83d72cfa5df45894e3190a616ec97587b516ca1a4c2a69374939b2c9c9788ae307da273493c8b8710961b944f8899f13424c944a581d914be4b2c5c2860525d22d94048854d261a4dd42d586af25c62bec501820f05ee031c9ea82d29af30f645894d45a91e285a676c0e70f0d320e2008e3093e3212c95a442b818e13040d880f3295109864f881d708560982511c0d12c9110aec3f8c0684c309849418c0684c3098421548bd87c2320a215cccd180e10ac7a58d468857181cc398d431092342c3c592f901fe34dcc1a892f1a4d09861308a23180e6094c394261ae76181c6858ccd180e33b4bf38f4b04c10de6931842a84c335146bc8d4710c60fbc3c893dd0faa266c4ce89a12b124a5c45e88df1296349c8f987ff0e8e0984a078c6684c3083c17b839326520de431783310e360982c0cc6e517a15cee603980b1a8e333468586072e764ad44d0894b25d2349c4979872b02b101cb3058098cd619bc3e657e7879e35125ddc51f039927c65b789f103ae4bc41fb977f17755f961fb8eb0af9f151c7cc567987ee59860c38ac3178127c697897cf13e2075c61b83fd318e4bc44a78c3517ee30cc3c586072cf2486cbf24d778d3a4dc24f8cd7725e2075c5fb92f1186616ec4f88c3526e65f9c5e883f9318e5982bf3d2f113e25f9c61a49f1a5e20f6c30c8c330c0e076c52f89f12fef55d45e849f18b761e444f883ef0dca53c4290853f0a62304c61385c7302a4ddc50157cfa5e249e4be792cb25e2075c5fb8c352fce2f441718bbaafcf1f543c8860707de5624bf2cc131776076c52f97e18a9a0244b844d77a5e25f846bb81d7186a213c6194d779096253c4298d76afc34bc493c884b2f9f075c61b54b590b652d2bdbc2870545) (ReplayFast.packedGroup 6 0x626e30991f2a7e34fc4c4d98a387b223aac4dd28318114fc69f883d925e22f9c61d89f3187a2f4c5fc86130faa0fbc9ee899b133e4a5c490896b23e61ffc3a3874f0eae30e41eb86db183e4f4c2278173313629f406796db0465626e7a18c15089e1b942e489f305f2150c297873118521a4c34e86270f9a2e943cb8793287a01fcbbf53f19a96333c6778c091a1a28a46a686130faa0fbc31593dd133606b494b91f30ffe1d1c3a787571a9235042e4855b10c61b6c6988615089a4fc43e5589981ba0502c46c74f190b184c642588b872a5ab2755c7a31d5561ce4bf9652a08718ac821562f897a1524a8c962e85930f841644cd799b210dc66b52ff8f1252ec97f9786b0d332f40738cf88a23023c9d5851128ad0d26a2b922f02ce0d22c30cc7f103e3482b83c1cd01fe3972a07d40f2dcd4eceb838ca08893562c2244961a766427a3d4c9610f524f92b8dd71b02a55bbeb77978ab0bb102c8fe56ad8c1a05a4b56585b8d3244babfcc9a3078d4e36490938c903b149440e57938082628a7fdcffb2ff154aeb43952a90671a1c41955c1882e570282fc0cf20bd26ee42789ba82b30c940ac4d438fd2350a8f6c02523d953be26994eea97b1e4ca5e4c518cce3142b1dc3532c754d76013935c8cb31964bc94b5987ae2d62227c5c3089d4f0602093c08a2717ac28957d78c925f5a08cc623023140664259018940710bc501428d8b4e0a320e3c627038d3d0611b8f40b01b16e4c5f46d5909a1b520acc24702b15fbe034980c9ff71e9cbf74f8b9ff606dc7c5584f8b7a1eb2bd0d6f5005137e63a08df8933347c44cc53eba7d622ca716ce2d0d6158be9ad814ea2ff05cc8bf452f8dd214ba76cc6270f463b62adad5292a720a82a80c4b72a0138360c18b931c194cd60c19334977710c42198bbaa98b11b4a62463b8f3210ac2038391044e18ec431876b2f42566aaa6cb31080e58bcada822700525532bbfc0292efd606630b876b07c21c0aaa6c30d080e5532be5c5c90ee605e4c158a21032e4e44bd0533b8da25bac2f1933b258141960e6862720c93ed61418fb4aa03148c9fa53bb8ee65f2a9bed3091c1d113e0bb844e970f0f04a8083c692af17042ad8ed5030e1e54314840b2de60e341c88b87063201949dd8a7b011e4df40bb802912ae15d44b849578b821e541c8855b0c524eec53d9587290e255a9ddc7950c5217042ad86f9303630d49dd978aaf97324cbe557f7862a5f6e61a964eaef3119497154a9881a043cbbc8518a68706b431594a888274d2c0e685c10f32060c204838d062e0e442ad862b0b5e4c7c0d6934b08265c1cbc5808b268533ee3748cfa9b1306b46c457cb8ee605e4510982b1976560c06957aba58e30d2bd0d5830f9952a63cc94a8aeff156c22686152e97487cbe5570782e605dc08153f18f2e4b3c90f93f09b4f1a242d749578f3217042ad89571b4d5b9630b8702acff3bdc4b6567982e65872b34c519039926069dc898097031b6c5c056658b821dac9a756518a9a59a2b0ac06504d5582e7a186b4aa7b0734a9348e9874a23a272cca7b07210f761ee8e58a9bf17842f884f4a9bb348463f820f19c5532e37498b6a9534c7c03085aea90b03fc97c50f1830618ac2e495ed21e206a4a6e54678f325f6a460c799030e2302a0dca7b071d327630c8c9ca4471a2491143e982ea0fa2a04c18500f2067a9eacc1f2b0230521f4c3e903fe0d929a2c2672b89110e27884f308865022712c7991c4939660fa8e59268a0d7a53dc5af1e7e29ea9e6c1ad081a532a9a5c10f273543c60c185c90f3252a462497d9125e15840af90f08c771f2c31d87cea66f0bfc13b83c0a653223407452bb841e431a347c029030e0c34189838f003e3bd4144868f31620f22958c45f0a46246c9e644518c321144276509387d24cba7dad74b2ca133b62968cec9d774844ac04d79a83635c43cf92269ab71e8420b8eba8b1310642c4810f1ab535ce3d08417107535ae33f953524c12c4e6b592c4907720ec589883c9ae310449014d6fa83635ae2088d5b8b5a07426a1c411035a0f2a68dc0352f56035267dc0e33005337627084e90bf9330600a8181290532e614f96bf054532b638f9106986f53b4bc54bf78c922fda61ac6f9039a4ac2619d2c928a130c63a392dc984f17d40e54c138bce072a5fbc64d0dfd2f9607f8fb4810b002c0fb8085297d2f4607f92ba97831a743984b878d160e425c2c6e72bed2e0eac38652970314ec397472d8db61cb25b7c6f92c9d2d26a42810b003d14be071852e95c70f5c5718d42966f083c9949786964f5b9413a4b138fba219a571c3d71626351c4238d4104c216ecaa38943254a2b8c0eb8ccd180e27c49418d0a95c761fc5714b1387ae35047a593d495f71044a8e4ae387ae4f546a0499587ae4f523cec3d71a810336066802887af0f5c3ce92f115c5130e26186d08f3b1e741ed97f507ae1e745c0894f170e212c1ed8cb916de14ec3018b830b7618bc4a192a5132a2d2495a9575164d26561eb8afa8f3b0f5c5c28cb916de1b6c3ce9279170e210c4ca8a5f0a7a59e45898b48932b0f5c5c2879d24f22e1c3ea88430b9232e45b786db0c1e2e04c618b772cf22d241f8941d0f222cdcac4983d132a2d92589d303133e25ac58994df164d2c4e17183d716251e76b3e83d71af119163ce838c87af)))) (q (q (ReplayFast.packedGroup 6 0x10a426e885b0d3e330c670817f0c264c0ca0e899b13421b6c94b88a519b2626c0e280cf0e8e1d5c06e82a707ae610c94792b68d3f14441ec842910b655d42e4869f07ae357c5d38d1f0ab21d5ca614d5fa8ae5124508d22f030228425d3d2b511c6266cc558c7c8d3f14441ec842910b6172434f8a1b1a3e184c3ea855913364a5cc4d87ff0e8e1b6c68b844f019e4b0c1518173051208ca34fc51107b210a442d957509ba17240d2817f0d3e515c047944902e6061495a89a1114a071406e8e5d2ecd1a7e4718c7d0c26507436d8c73089a113c0678209054d14461ec81a503aa0b8c5528a9d09ba05fc3c892b5133626744d0841f0852226494b88df114a216c0e28ac701ce184ca0e989b15821b6c3ab98790c4e2afc1eb81bf0c2a12f42ad80b5141a0a8a1a4c3d9148634842e485110f6e55d4671834918fe6134a2b922f0302556402182328a2334840bf8a4307b206943db9575083e338c1f5834918fe6134047851103020614062976702aa03d42908d6d282e1b9c6b4948126aa357a1a4c393069102b616482d5015a32cc6578c91174e0fdcc3b9751194a16f434f96050b86107c1eb83db29622c6234fc5bd15da4c4434f8b1907b662ec5764ba7995e1e245008c91038232541f88395311662341eb8b190b8655241ed81d5152e55d487a914305ee2bb40478511002652fa3f2d1cf2b0102b616482d5015a0f5cc5183d90c1a06947018e7319fa34746bd957502d205fc1f8879119be238ca5d8ba71336268444c88a50fc939ce70183d90c1a0694a6885b702fa55d420f83eb1ce634046738cbd02fe4bfca5d8c5913362684a2b8899114a059c3f2c1bf038a02d43f24e73a9a218340b4988b0ea6228434c8d149c07380c71bc1d51589380ea688ec93116236e0ea8aa486930bdc87a40ad85920b54c518349034a0754aca88db101213740568cfd19ce32f4550817f02fa4ad467a89a10b7a229497f8e36815b236c26e8809015a347466f8ac502fe4ad447189a1174e2294288808f038a004c00c957a815b20243c488db09ba170c1ec80ad19862a94a5d817d133a267c68a893d124216f434c8e0319da1eb462e8d190e8e1444baf98a905125b8a056c8db09ba1f8c1ec83951ce643d4747817d1d9614440478013003206c4bb380ad2e693b2e35c957f22dd3a3e0bf8a9d256a26744d088df114a5e2415a81c49c6f071462c80dd1c6d37e606e81bf016a610a46dc7e307b20fe414188db0ca22e1a31dc5c30c750d26c5183491af6290c68083d9034a3484a68817f072a236c67183ed03aa2b240be8d5f25da25ec44e88dd038a5fe41bf48db8fc6185c2e183d92f410d261ec88eb06911ede0ea8ac8869334046bd8d7d0e9e170c1ec8d2103aa2b240be8d5f0b7a51ac4bd897d11ba236c1a483f910ba10921a4cd21072a338c1a498608c7737e496042c985aa27fc3db974f0b9218ec0e083e105921e640c384fb2fb23124b029815261a15840af8c691a520e3ca0d869d2b8a3a3a164c63b2e9e33bc6a085c91a9a070468683f109f63b2c698919b18d26134a2b818102f655440fb82c9245d466e0e0816909f61e441f8860d034a238c667919b1a520244b4b8d392bae149c06e94d90296225cba6519b8f220fc4b0895810a721a74a7384371a725aa4034810125713b2e1f0975f1d960f0c20d8e9923355d3ec0c863a91c71e4495a88e326551ede16a84031a9118ee6a68cef0382352c2018d490f6e34340c3863b1a8252c427d85b52e9d18ee6a588631a9a33bc2018d490f6e343496e87473136262c95281870b921f5451481c109f64eb4b02896d261a18ec93e8cce8f6f184c51481a5038205fc1f887912606507427d899b133a268444c929711be2294c4d81c50e8e1d5c06e8d4130f206fc05a86db1a624d5430a844f27a634a40b987b70a42152469c86e32902333c215937c8f6f13cc3db814cb0f30ccc19f837c8807070420149998ab62662bfcc2b521e95bde1ca96f6af2f0e9c1d6838cae1f280c255570382d25602b6fc09102954fc6b8781be923f247c34c96de9d331b943718cca970712f4b8148c9a43e5fe2287c3d913d10b569f8850f05aa61e4419c85b22910b5628793f10b9227fc6048a2903060b54686981921e21e643158d4d14521f8c0d683e12f924c7c2049383199e0f1c1c888c906320a24145805f0dca045474c8ed914f648b45c142d58306353451481ad07c25f2466783ef10661b9495a899f264a4f6c06e82d504ee42e4b268c6929820684954914b006e057c5a4564d85ee5e5a16ac2d505a2083c17c8c6929822ac2419d7c9199e06b43f1862b14524b5cacd876b2e6a05cc0bb8435117a12d495a94591a62266c5588611016e14f4b26450fa7e2143c9788bbd187a20cc1f388eab1771ae41cc916e906730e43c483e713e62f9c5fc839531160f5c3f185c30c2e20cc5e997a185060fe4bb492071bae2e1c32187430ec622f496098a902ee5e8499c483398721e2495a899d127a4bb460a817d106629f259bc397166d20ce17c90f48a1f4fc44ff8c091a9235343c48cef0a1e3504c4592831a19143e94181ad0c561f8cb9a86170b86156cbe48ccf07c2060c6a68d0d07de21943728813233a46d41e188330a1e16bac5bc3e713d14fc69f898b5b0f227fab56c3992d594fc69f882e330fe3022c55d2970eae) (q (ReplayFast.packedGroup 6 0x25c24a81871dd108d634586cd05b608d479386fc805746cc88795ab2366443c83983751f220a9c01590b50c6a5d8a015c02b221e081c11c8a3d115222c49318885314a0dda31ac20720e6443c1338541a99e2bb21bbc7d10e1a1b1486d4375a366443c10380990996139c8d0976300a741cc01991b3221e1a4c14090b5047228f4524901d115216d4549870d236a014c86d82ab0c69014e29080691d3a3a84a908fbd056a0144bc78053042619ec243890712660ddc1ba914d23390a0602c82672e99081e2a08f3d221e026426591b3040e3e440118133018621fc442926311a60a0486d86592b550a0636082812ec5196638691b52ec604cc33f92c31f7a196485a8243111b0ad417e46598cfe19ac915826524121ad2103d1b3221e56ac8d985411e7a443c32c9763221e46cc38691b50cd6081ca4f823704ca42d444690db0d820aac09d919b12b605141748a88a33710844ff488da956529c4ff4659a21e5d8c2a0829721b61b0404c80cf221e3cf438691b50cb251842a0910f149a099485a82ab14a22234174895bab9a3ef2446c42114ad1966a0d8f3c8c6b5ed445445419e7a443c839824f004a026426591b3147a22c4442854112b63e422a0d10f236656ac88791b320e63cf4012824f147a1c348da88ab119e22a493185410c6a3ef409488f321b652ac15482fc8c6b41cc8878f3d049e2bb47f5826a8a830264265910f236641cc012824f147a1c348da88b111ca139c8d09743235a19fc43d829f25863ef409495de84f712649354099a366443cad580991f2246cc2a08f3d04f656b48d084d3290109ee13d85411e7a051c7de80991f2246cc8879073054e00ac58787d109a6220c8d0924f2b0619648d645418a4209ec08e80991f2246cc88785410c6a11ccb2c888c8c6b02647c891b329864d122a0cf91004604748d9910f20e60a9c12791bf1162221431a80b91f7a027486d854114bb1c348da427ba21e02647c891b304f646a452e84d114b509ee13d8f3d221e02647c891b323360a9cad691a1292a15528cdc27b1e7a02647c891b3161e4e242aa427b81323e448d9910f026609ec52d8a4f2352134ca00888da3421264bb14099ae9e443c8d98f3d2dc650a401f90db013256ac08e86c1028a3ef4a3095cc8133466c06a809901423ef4094804d11e60abc52d88c5111a03ac27c85250aa246a2b71cf3d221e46cc8398025049e281c458887b2f0a5b8c08e81452bbe3ef2bc2cf3d2366443c839824f140e22c443d88e5004a035c14f80a501aa01048d0935d23521c348da950b0aaa3ef42398818a29b0ecc8a65573aae6551aba7d1b3221e56ac88791b32e9e1294bb1c71d23595d3e0a48554ae9b00d40a48dc4ae4713345244ab98a8a2ae2b82d1b32df746b438e910eadc7443c8d995ab8e4646a2a4ac47327121974b2c84cf2d2e048c8d4809d1f7a56ac86d44cf805a04e4267949501855a5e01697f3087556ae2529521235a1c1c8da4281813a56ac14090b505520abc342826507ea3ef2b2cc02d09a653bc92b80c2aaf7051c04b54cf849a45da9bfc67f04d24dfaa61d1a9004604cc26980c3110621e438691b50a9e14347de917704b24f6255cc53b0a7e2ae2a40c42916a9518612c9176a83704ec887526da4da02e2a00c0b523660a9c2699344a713134426991a90936468213dc4d104f51b168da95211f7918d604d811f017109ee09a8a5a84f32a4c93194cf04f209ec7de80050c6a1b1410b91b505ce42d29a2d26b234119f66868ccf041e31a2029c67d00a6085a961c50d28c14ae663482f7199d49d66988d41086e34a2926cd4d07e234324a6c5c51299473ebc28b60964b473c37186e516493566a008d590a723582739c539157d297609c812f027a39ca070c0e114ba039c52840e181be038459251cf965e1b9c5bf519b88522d6a815cdf91a953b2e5ae874d16b13b263078fac9d1f300c36d8c0c9ce73ef49268f909b7f36fc58c4e0397161b6c5b84df98db634c26dfc6db195136f629693f486070c0c6014d6d97360e5c5f74d69acbe5c6a4c0c2432055080e10289810405082ec04820a9abf36fc53d4cd9ae4651225d3c1d5158d1ffe56392f103aa30ea34fc5c3277249d46bf45118f4636f21a4c549097a5c1464f42d5a0da0c8c8a342c982be5542112c0c712da06040c2935a815b0b5416480ad069232cc28881870f3228041fb838d07220c5c34f8e25044a2bb45d38b190c261f54624966102ee007c14798772ea203cc2158ca505e232a434e86df0a721b6cb7d87fe974f061c3cc83f70722089c1128e25071a0c5c3f183db10b6500c8bb9855308e41cc04582531e791a7e0c3879907ee0e442e48c8d275a59848108b190d3e626c3a393450f991a7e4c592a50ab1144605682c9069228046488cb305aa069464a817f07e21e440ea8a9725962c643099303283a14444cd899d1342323444c929711be2294c4d81c50e8e1d5cc3c80dd0db60f5c0df8ca9016a10ac9e99389029514463c883f102fe06943099303133626744d08899252e237c452989b26560714c3c8df915d9137630a971686930b24c5182c907b202b416a81a503820d246808ce702fe0fc40ea8aa12aea10a465e885b256a33fc4cd89a10c261f5494b88a50ffe071436d80dd30d259642a4976286930b241ec80ad05aa06941a485112aea) (ReplayFast.packedGroup 6 0x2b8c3ad82b1046e490405280d5007a24142a88a070fa21c84a8586f91f760ad49cf4a07a06e3c647ec804f02d23772482c053046e1ca6394910b206e3c64883910508f65c8a47dc26b00a5239e74e81271f5521f63ee932e8cf711cc2aa427983ae2a0a124c67f0a1a489a038c0251bd2281a029c2492e0a092485a910f236601c479e80530e461c348d486352369014e0388f3d2366443c33d8aed054e1c8c8d484a502924f0468d91a10996014a038d10f0cf646cc038872323521c348da8e4508e612648d082791f2204cc7aa887d29dd09e639191a90cf61c348da8e4509324684013865d08e62bb414b90db05561b044468fbd0a1a05142a884cb087609e447d488d82525732038d1b3221e19ec5769073053e01c45038473115222c44558a9311ca233c03991b50cfe49cc33491a126ba46a49618fbd02522232038c04f221e46cc839829f004a281c45488b1152621ec0398071103246d409e8fbd0cfe4b0c8d4424993f6239c124890491cf239c4fd9699195b1ca465642c19f4a0b02864c0392cb5239e47389fba8365e8488548e78492239c482d05b0cfe10a477f89fb0eb61db4bfc48e784923f1c482905b0cfe559ca30905b24820b7c1fe88e6a0b71f44864910a84930924750d0950e4242c2124cea104920914120916e9d433a84120872122e13a86750905b221632b431a90c8995b32b48854ea38f761f0c9c2914c9d433a8c7504f0b8eb65eea750d0951d423c2a925c1db15693a8e7518f19048e43d2751c2431d45416e92590370482416aa0fc5e7310d492e11d823921e93d56027924a824304847aa81271dcd4fb6b33875aa7b317042e292669023179440850e78bca507a837ccd51096333a835c67f244d41262f394549fdf2acc55b884915613fa620c84fa9f8f3a0c7f78dca90631b2c34388310df53cde0ed81d714d93ba60318ee89e575cdc6864eff98d221446364eef9e4e534a722c66b24e5370eab7855291cf239cbe98dc295972b2c429884d158d2b2e5658ac49b975274a408d489aaf150c6ab423d847a5914851423d9b9608f4b5e905a9b973bfc11d8f2a9b87370c384906d216208f479c4dc3a16641bc11e8f3a9513017c6e54891897a56c238fd75b18d90e1613d9049064a3f1a13dc32306763fa2090c12102623bba11fcdc304f608fc1258efe84f741ac79b823d215d05662ad93ec81771b3433f866b2af61bfa04dc4652a8500ae01595ab22165e84ba197132b56442c0158a890cfe026c3ad87690eda1d74ba7944d2cb2186435797f33029026eb899743319a2a2433f80bb27b25c4c544867f0cd61ad42e297430f2a56ac721910b1c8a00ac38f91070c6a1264a768f19220a009c04d91bf007e5dcc18f802b21ea4d348ba8fd92a0e1d84873949b148a22443648159070a425204dc67f0cd61ad424c91050cba11cc913908f2586151c7b98fab04f6026cb4b53d9ae865c4cad58e4322163914544802b248222ec913982f24f21c7c8838507141a13a470189c790a22d7a05dd5ab138e09a478c82652e261aac35782370056533cba1910b15121c7c88380bb237e0b04bc294b2817700ac38f91070cfe1e54913908f2fe63dcc7a3802324ce441426992c31f56026c08f80bb110621e49ec49c7ae261aac544867f2e861e54ad58e430056490481b86cd244e60bc3f48f2707665fcc8738651258e1724957949521ea099c19189c7212960562a78cacaff35794b2c57f38dda2912bdacd3310a234c2bd0c71922110926884824921e95e168478145058156ae01595ab28355966b2c875aab572a24ad5802b2e265e14008974f24815e16ad5875b2e261d74a708a8900561abcba1944d0c3210a44e294870a9e1ca2ba7c75b0eba538433f86cd14895d0e015842916b6212c5b05713805610a4b71cb5b10a62d72008c75b0eda19fcbb9973f237e0044af256678eda596ab2cd24119726152af2c6cd2ee156ae21495aaab5b1f0c2d755ab805638ce7198b5eaaf71be40e682df0fcd533e596885116513d1e3af8f46a9870a249f054ab8cfe1a1c3e754958c5209aca5f83850d7952064268d4a8e531c8439491a4a8c319ac930541b8e421c948d553898c566122847c2972955074e9f081d29f4f02ac0e4811a9f4b423c7d382ab1f49423e157908e9f1304f40998f88a68b09b4345979e88fb11f440c4a899512442c01590c98e124432268c97f071d09ee26984d1220a09ec88340c398d231b44278c6a817f00fc02384f4800702fc00180c2a03b4324bb2445b8226407422d524b804601c251ec0ab147946fe1518404a33b04a40998f54a33704cc7c6514d812e17244c4501d80ba044a751c2411e553a8612c90a29b4b36946694e9f9d3e3cdc12c916e9d3f097412d8f2a9d3b04ecc4f4d9b827e4692544c7d10055297615b95e4949b11cc22b4a3d85b25c4a4adc11d022122ee15384048fa31c8438a91ae8d8b21e403643758d82492a060c09d0181081e33f82671175026613397bc8057443c8d997630056081c04c866b1b3609a41ba82a306ee19fc31a86cd09e210bcacc96670ca61d7c2e096aa8cb30154abd4375840e00ac6cd82690cd600e488780991d3e3a8c0678375216a196433dc24122ed1966887820700560ddc31a91a91b3609a404c80cf027e293231ac4a526fd0dde8878a5d23650dd602c868518ee))) (q (ReplayFast.packedGroup 6 0x156c2e08a7a9e1f14c43738f0e9e6b1dcc2e092389e2f075c6064f158aae182c49c4f0b88063022777d28309f53ba665a8ad29c5f075c7174ee783ae4502772c1db14e13b863c5988a9d4318fca7d47a99eee3a8489a4529886e16d422f87a8890710dc2da80b7090614a409392b112213b2605b86db2cd922ee42188ba9d43134c88e4e9f9f96065a61bc187186e0e3a6f4c79927f932164838909123648446f484fc908321046424e9da7be4f746874de98b9a15aa6bac1712c39356648186af02de4f2a68dd35b09e13396635818b1735336e66d97f12fd9336e09d812d026e3b82656ce9931592b3e05582d92b7d2916522813702763b92566d2811f59291678b81311ee11ca694b8728940f4ddcc3949fbaa265c62482c44525c5239e489929709a922ee36d8ec8916b103c880486987e20e549cc44838c12120a09cc12f02723b8209ac1351ea11f4655a8a5f0faa4f7c94087298c165b52362c53b1555085e9238216805700ac55846b1867645b22b2d43909f515060a1952289ef0634a619700886748b4b554431a49a3022212cd551ab1108621884332cd10dde1bb8421220e3e2479a4421826a04e478c43779ee63e24773407186ee212c03840db9eb63e1c2b28f8e80df036c0374377959e21440384235846a212cb51423599c6214467240db9096214c56640719592210c563406faa0a2b12015c851156900460158011236601bc88780db04ca5d8a037c0db046e004483991b3221e01bc01583770d160b6c79682350fa2012c02c8fbd1e7a04a4038437780220dda06dc01100de00ac1bb80bb85b613da037c011236600ac86d80bb221e1c8c38e870d235246b48da863504ca391493d8f3d08e612647de804d234223cc0948027118621e403740bb802246cc0159073221e0a7c391871d0e1a27fc8d491ad236a150411b826708423cf417286b11f7a036c200981080cb19ac3628dfe802310a405d802b20b627ec656806504ca19ac7e38e450022152cbdd81cd0fce0b94ae2985680cb00ac82d868b195a27ec05d88bb248208d414082c71dde21a436688b52456005c0328063019e4c7428384250f2a509cbb8982f02b2157c30d8a0c884b372cb41875a817700ac05d91bf1176109482d89fb04ca3bba212c02b017646fc163905a817702ec015842511ce416c0159241046a48ac3e8805900ca35d425e87e90a324cbcb2184e90e52372a473c02b20b602ec1639241084b09944fd42c78d160b6c79640bb8056416c05d82c7058662cc015905b0d160b1c1188d7505ce014c4fd42c7817600ac212905a817700ac82d82e70d16239c1618231001613dc92080bb058d239e82d802b05b649044fd8cad1f8e19acbb98e4511ce004425097bb0f961d8461a48fb9d3e442487a825f1e31109617284249033099425280392c791f4679380208ddf5c94a2f46c58d0a0e840328ee889ef1a2c7778f2c858f5eec9f68e82826709548b840bb9e2a13ea029d1c107864824939402b885200ac8d996fb005642d48d98053046e04cc35286af221e1c3439191b5235202ec7c889ff054e0a8c13492c31e7a3ef48ce8023056a0bf446784f72f22132ca0040bb805646cc887872323521c348da805302661abc35586a5046e0b1c1348f3d01761ac47de8145296502ee05d94290d9a423c2a4957b0df51ac688791b321b61b044464133805642d48d98053046e443c3588f9113fe0a9c15182691e7a04cc38691b50cfe1b14468872305fa46a415a92c31f791b16015910f216a1ac47c88053046e27fc15382691e7a008c099804f0d891ac6015910f216a46cc02982370e1a1c8c8da91a90cfe4f048d0865d058e09a479e9237004e11cc3588fbd028a4b0ca8590db09960aac21d88e511a6336a358c027056a04a440c865190f6234c17e42c780564f048d0867f221e42d4839803313fe0a7c96186371f7900ae0158ea085830fec536412192823d3206bc441247902ee052829724a500ae214805301ae22ec3e880d7058222ec8df802b00a6416c4fd8cad0d9a19fc35588e7258629142af86511e8e5dc4bdd82c70fce02ec2838a0d0c361524090885124950b0645d80530fa200ac6e58e830fba20542f188bb0eb619bc8df905b13f632b4366867f25861ac4522873d106e0b7c91393f7058204860908ab08583214c0ed8ab281af014c06b82c120b627ec65682690d4a1aac35781490aa649042aa86270a0e1b342748a450abe1944af297bb141a1f9a160c0d700a6241482d89fb195a19fc35588e7028a23ec50380cf0a92527c0e695d12f7602ec16094430dde4abcbca4a0780a627ec35786ab20b619fc656854f28520b045038a450ca25dc4bdd86f92885281e37686f120dd241606b805320b627ec65686af0aaa154c274850d0e530ac439448e78f761e54785472995622144b5d944d15690ac647398a081af035c158814919590ac6029827301ae372c74187dd102a185c30c875b0562014c11b925129c247ec39489d50fba205430c94290c2e1d6c91d90b88e53490482d86cd148a1cf441b82df244e152c39440d79b963a0c3ee88150c32014c06b9509014a49043e8c26913f5035e4fd80531b963a0c3ee88150c32185c06b875b24a253848fd84730fa200fc14b81f501aa1e0c050873d058220dc7f4939e8fa3014c0158dcb1d061f7440a86190c2e) (q (ReplayFast.packedGroup 6 0x2ab452f8a9b0dd21bac55585252b661404c428aa28dd74bc45568a9b0dd2297c54f81690c0e18643758aa30f221ca2375c7e30b924c7c8dd914b0786379a2c6d2f129823bdc97c929f30fe03741f58449249634246328ccb1d3214167f492b483df0bcc97881830fa207bc1898505269652145668ab31546163455486eb02ea26b6aa293da8dd716ec0f7948515464d2c54d83ef03065bb497f8a848b1b52141fa450585e61f443f792f10c0e14144978ab322f22ab43c487288a0b073418981ef035a4bc4303987f10c214143c481751c762ab455498351535141618981ef25e2181c43087890a0a1bac2c698352b2e33244a192f9096e246c990458d839a1632375ccc71a4a348cad98d048a0b181c97881ef10c21e243f186190a0a1bacc1a9597153632fc4a3893d28ae325c62746eb839a0c4c2c6c183155a2e4cb7845058f12073418981ad1552331c6928d0525f238341f786e928ae037494c88230dd6318425a899d041e141446f858c90c3343c69d8d2b308233423e8c2f30fde4bc40c18607265a26b48bc92a3062616cc551879107ea2aa43948aad26962a6c37283ef29e21b14904954502ea4aa2394c5b324961b8c29880dd311e53c21fad2f10c0e4ba44a1891b254a406495a8aad26962a6a179c1db01ef4bc407b82f3145e4cd455b42f3b0fe03dc97882f310c200c45668729266a2acc55a8a9b0b761f4455683f5153e4dcc9418aa287eb4bc454d85c30ab6060c315889302f25bb454283f515465a3c10790b503723f421fac5c30ab6060c98f84091db20fd23e8d2f115661ba429889ba8e534bc456680f705e64cd45598ab50e522a6a1fac3f527151ca697286e5137503dec3f92f105e600c40c18acd0e52354455b8d47035a2e4c94180f71a263b84679831326121f42394d2f1188a1ca4978844918ae24bc55a4c57a5e233344cd9211252e315a224d2f12506112262bc7d525e2315a622d2f118ce1ca6a428ab525e252145598a5f25e21ca494f81b907d63112633d2f10c0e319c6a78cd31a5a60ec69e4c67a5e21f5466689a118ce252c6938f4d2b25333694f928307d63a72633c99b1342484494b894b1c8e4bcc7894c57a5e64ef25a4d485156d18b629b95928a0717240c1862b263e1e64204917f021604141c8801f1e7a05dcc114449999a342c13095b31a6d0bce0ed987f25e251f45a48607159a112455a8ab7153e2a6c3ea83cf05e6297c9418aa307de4f743c88a051336562436d929715522aaca9f87fc889306b45a492f110c651f42e4818329823bdc97c929f290a03dc99e80dd07d60f0c683844919aa31bc65692ba88930f0c0c18b9325e2218ca3e8e990f22208c863899f1242315c2c185b30c5a47642819607089234da62bc79125e23a640c18b9328fa181ca788969012211247d2820f18ce315ca588c6c9a0f4bc4a3e86071a22344c6848cad3186492c8a68d0726aa09825a4c1db25e24cb443193bb28fa181c52f8ab5156e16cc5a48a9b27364d2c06e924b15592d269518aa30f220c4c3ea89ad03060fbc4cb92a927b614c40ba8b4915594cb62e4932d30fe5c1a9dec92f15654ea69d48a5e944305e43b98a21305649ac1b24a239126288a9d4ca9f1dc22a8a675cceb1dc23422362c5450d89424e3cf87dd1126424c62a882b281d4e163de9384a73f53f4153514d98b632fc68282f721e34ba429f869d28f53bde0c18b930c56453477b90f0a733391c90994e8a6df06e48515077807241da9aec00b002a08ca9a8c1bb1f3d3e5e0dd8f96a6871c1c891533d8c56360c613968ea67745d494780432aa94c9e0dc81bb1ec52a2e3cb93a88b3316643cd8a8aa63b156ca0653198b764dca420c74f10814ac62a59778a55b14fc34c955ea50321146894d35909634d293fc8932bdd49ee93582a6959b5c1c4d64a05959a27c2322ca0513fd0c461888644a37307ec1b25187a30e0dbc8dc45298e8e059c1b240e385f2038a187c609061d148e291852880cb0994032525390a64dba4abd8bd12ad492e42598909aaf04746ab424985c2092213dc33504f5491e44980ac9f4f01747d340678322019a20ec41d21e9490644996949f8f1714b284417882e3f1a91ec8932b6d48de1eb8c0695130b6454452338afa5ada7a3c7931e8d1de64498778a3a3224c9564dc9912637221b1c89306c50d96449836486c3224c1b0435f91260d7a3efc7df2979079e44981e6a37f224c93f468fa70e1a3a8ddc18f268527be4f79458a353190499d519d9126545a8a6c1872cfd33062b08cc0a28300dc8e849198ba22462882c5a52a6144063cb9350a1b71e5cbeb5073912648ca67dc3ef19f501862d18060a0df21449de4dd59baa51ca515c20d1455040e08781cd0205416e1f792fe970321445c04fe9a64e59327ecc83f00213f1e0c7933c9f7b1ae4ade40e381c6535a7d6c84b181d3eaea3f8aec9f4b33546669891199529967178a649f1f060c8dd4f8983aa2fe27c3c8db17f1239e47389449587061c56147d1ae3e007a394c7d5108a4a7c94183eb0fa23a740ed899b16ba1ca45ac4f139a5614ac69d4f059e263c1411d8f328fa31f445594f739a8a312cb9c4f719ee2075c0ec8a669ee32bac0ed8a829e6f3cdc56a81d914a13d6e2f3931894cb2ba40ec8a649eab2fbc1078bc89ea31e54bed87612fed3d36b9882609e7b) (ReplayFast.packedGroup 6 0x1bd4abb940301164d24375907304ca02324edc78b243629d42d9897d128a5e1c3d6862f14d21a4c290809526e926ae1798a6d14fe181c538878b15021d3490d8a75112659ec0b395772a6626ac534919d14d526ae1cb820f26dd09e6179933304f102a6359866107ae075c05441fb82ea278c0cb40a9912616cc179860714fe1e245578a7113b629a405489ee822307ec0448b2701ed02a64499575134e206c53686e507de53c429085310a7614fc53c8a7714ea189c30c82cb24126014be38f991356470408880a90b421a9cba549ef85e6206c540885d13de529c53649dbaf0e25ec95292b52aea29b2359c66113b61acc179870583ae214c4288705129e3102359c9db0cc2075c557889307ae0bcc30386b328ae631c0b3967d07fa31045ff878b13ee306c0be8bc293ef1f8c449921b24161d1c62a8c248d670c4cc1e88932aea2abc1eb85b305e6181c5128a3b0f1628bc359894f13f22eacbc383970d362614aaf92ad1296148460d89051406588a359c78b17ae310c5d489f7041e0ff43f483970d360bdcb69955f255a3c3c8548521183230b435986692c7e588a51dca3b17fd28961798a3b1881276e42581d713b5278e01c803706c9276e3308aaf11260f5c17986072aea0c4c4f185b3307a2a6c3c88a9f307a206c2d989db011e515cc63816707d62a8c51286e529e21484298853f02a64644b2f801f2f8e3042512c5b3144a2f2cbe3801f26ee46445e785210dc653c2512c5b30a7e482ca788bcd0dc628945e74aa3802e192c0e683f50a96568a4edc81b189a2e544ed86e529e214c429d853f17422e7ca668b9c953f1e4440d85b32f0e0e5c34d897b255a557c95285210a6214ec95a83f5179e2f34a668bca95371e444fa8bd50dca0fbca7885310a7614fc6158c21299a305a4f1d83d0b662fec4f18bc70f121b9454d8b99011e631c1f594f10a4214c40a9965f17e92a6e4f1869b05ee3c3c8788bf517e2597c52fd209139928be3f784fe8cc349e41798661145e075c523c84b150528be33083d703ae0bcc51783e5150128be93c82f3150616cc4d689ef136a29b24f7c2f314e21e443ea86070dca0fbc95a94f12b12267c298853b14ea4c9453c8a7724120b2c06e802114d6593453480952c5126b61fb8ac28cc3075c33047d187f249e49c593872db2474411382c729424aac1488bbb255d198693c82f30cc2214442589ee8cc349e444983d70b660bcc3038aaf2aea19843e889ad13df0f9462149ad8f221724a0497ff307a26b437283ef29e21484298853f07ea007c4f7809126ee50f49b18c2c93df0f9460c49ad87ca2f5a3e8c3e517f919862e494092ffe224caba927905e619843e88bc317b227e444998292c422eac116820f13530bdc7b681bb21292416974862f183614c49bb8c2e8fa31e443ea9409307a16cc17986070fa21b941f792b529e256244cf85210a624c941fa88613052007cb8d80dd01ea59345d04861976a4ed45dc47d18f221f5417986071352007cc6383eb132e56242988bcb26ee2f3a330c5b305e62ffc5e387d50dca1f4433088208fa30bcc30389a11296551c9748bb117e65f845f84755a2ea43240cb470590a630fa375d5e920e51ba642b84288d8b2f7c7708bf08cc30facc63464f8a4256242988bdf17c602442c6c46526ee5c3a289c5c9281258140c397d90f32312400c800f003a057cbee84d10a03436c11844498eaa4fe2179cf4b009103de0ba91b88093076c07b92f110ca3a0c0248d51145e2adc5a492f9266a4a0cc3f8d3f078632b46a38d130a624764770814519e63e7c44981bb002103de0ed85c90092060c97880f730162adc5a4928330fe530499e8d1319aa31bc1078cd5078632b417b909c81ef060c97780f680934bc440d804905e611240ed883f295a3fbc52393348893076c22442f390360bca224c81b0a0101260ed804883df1b94be140498a26156c0f785c7035a206c0c192f10c56181c32782a90dd61f8c30b973500921124265858d10ca198455986c50dca16ec3c487d107d6074482191d90a121542330c617009202449d589ee8b1b185c3f1881b05522b342ad818325ae05cc4f791bb154656cc4d68aac8893206c566858d10ca112499a8aaa8c9f144c0f785c710364bc430382f30afa185c02487050c9e132c374817322fe4b5c33092c115462acc54f87470f220e5436294d48dd306b40c18e3b1b122a6a327c705266a2a6c55593b32735163630b804925ae5b740b989ef1555144e0ed86e883df076c0f743f58c96193c37e968683df06b440d92f10c5616349a5948515362b3455492e50dca0bcc0f783f50fc62a8c98e9735263e140c2aa851310ca47622c6c6e90dd6185c3f185c30ab64bc44b481cd1036060c430959b25ae01140b989ef1b122aa48dd858c90c31f8c2e1855b039a060c3158865266a5594554855315665ad4b4446eb903603da374c81b03dd140642581ee889360cc4ff41ef83de1404374948508911ba69788ab325064ea2224c92f25e2181c97c929f250661fc06e83eb08922184675983f19d23b84682450185e64bc430381ad0fc614049a59485159a2a6c52f85b30dd21bac9418aa30f220fbc3e8c6c50e531b94a7846eb88ca18642a39209193e042c0828561003e022c48246e9a90a4bc455492830b1b0fd4551450185e607bc2c6987f25e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ad41f7905b306e2672312c3d924f259f2282cbc7083d112622483ef07e22f4a224d6a7187910761f786e50a09038607092f1150d09feb19983930010396193902481c3628c07280e10ffe4bc471740e587b20b8caca80e1083a039413f97cb24f201c40ea92f1085b210c5a4427fa4f2210c51d40e5883a56540708a672f960f5cb9d8a672f964bc47c38a9b083e0fac0728c3d17a629f49ee86e5041e267c992896b19f60b4c7208c2901ba307c9048c150d3a5f9a072ca9b0c2618940d2817f164e1f543c893dd133626744cf89a103aa4a5c78a88df264a25ac4528a9d135e26c422481c50dca083c07380e5059e0e04363827f1186231421686db0e5a1fe434a873912a5299e93c8a4725e225561e7955d13dd1076aca80e100de5f2c978841d11b63b9220ed2f1083e10a40eb81db14da29bc540839305ee1072070d59501c22e2c4eb91b714c903860709594908b17243aa80d30f965e6ca1e4587a70a6072211c851159503861ec82e325e249e421183eb156603844228aca81c31f540708bc515aa2b942c38ad881c31f5455b8a4b14aa29445308791260618143729589133e2964992896b2c9a2e0406e80e12412296a211d27925e2108c41f8ab30faa299c5e28ad515ca2b641f785878c0a15140468791132e26742c385b311be25541eb83932f962b5a5e2ca2f178a037c3728559133e4c94c0188da94cf2adc5258a5514a2299c0bf820f0f224c0c372899d133e237c9928381266e0b3a5e3c427079a20fc9234ba7974e30ea5e2cf3716512eee1e6924697570e64b574a8195020f3c5374ba98eaa37aa5d0cba103ae38da5d0ca6303b22e225cfc397173b083c1f690a497330fc45344b97af8e5a4c9044b958b2e5c525c9cc3b00de2ba25a4cc3d00de2baa593c06f0f6d2bfeb40836095ef3c8c0968ef295e330d441e4acd90a64ab2565cb8b10862e32512cb3915ca28945c64ac387ae55b4561806f134e31ea563c5190a3611ac7964087810e052c0aa854b1c212b0e5788afd15fe2bdcb258af495370bdc17d8a9c93033c1454d945d13012ade17b82fb14a12ad63728b2895673dc45c64aada9c60bc4175868b1b1a5eb400a985095535c940cc4aa3a6a61ed254fc84725692a6e791945d2089299e5258a5507e2299a54cd2fb283129a654c83f314e128ee51d8a479fb202b251dcd7d079e3402517c3f307e22c7a512cb2911c62d2a503c3cf015927de6c98d8e93df2a841e78ac693c731ec0378afe8037006c009800d2cb9276e29f8b2293571484b848424934f316462e8ee115f9236e4d388db1695269e0eb8e38920b16ec79b8d972f0d240e95289f091431d1cb4547d1a27639723b3c3cf1fb11d363cc8f3d07211c160bc85c30ee6288438296ed0b5a240a382c3650e0a0d8a210d2d102921084b10473b8ece0c52382c35130951bae1fb830d071237242ad87731e6a1f4403283608d8b10043f485d5278e1e8431481872ea25814bc586f914f51ace2a584650e76281a221c4411e863f1c2a6875f0885193e0c397dc84f30a9c15182011de102a625e94310a3e52fc80a845d00d25044136406f83b601ba046c82127ba1b945e3406f84f202a403783d703ae0bcc5378a7f011a3b8453898a314d509e60eb83d700de0bcc0548a6f02d249e454185b30c0e291ca588a8107b6216ca5a8a710f22108c2d983eb07f20b04a5d86e5133653c4908853b0ad6529453b40a98152386c05482f304f2206c93c870484f302a417981d710a2212c62140a983ae02a403783d705e6181c13c864f02d21acc4a786eb0ea63b849e48bff0a6214fc3c48bf50d8a31e445046eb85e6181c5fd85b307b6253c62087912aea2f5437283ef29e21484298853f1856305c9bb84650122171cb8746b387ae193c0b4806f015209e42d982f30c0e3fec2b5921112fa56545df946b1761193e1eb806f015209e42d982f30c0e27845f4953b0c9e253c1ed8bed0d662e5c04794572ab25c94aba841f178a52fc1f586e5008653c400f853f03024c3436246b385e62f6c2d986072f0e0e5c34d897b255a557c95286c50a6214ec95a8be317c24b545e2464f85e654ec5f483d70c0e3fec90d86c502fa2eba13cc3f71d625d44c5183f7015201bc1eb85b305e6181c7fd827902d215ac49892111136251431785210c9e52c494a8bc30bb65bcc9e3841f0cc30f340df80b502a2055404782e68c9f4ba460c427985e62eba054d2cb24f201bc1eb85b305e6181c054827917da310c0b483cf0eae4a542b585db1262484444d8945037e18bcaa392e9120a02d42908c251836280c27842798b920bcc303827917d62ff40b487910c9e2f5caba83cd0cc217642ed957d185a5ba460c92e92416250c61192a528464212330c2f30c0e198461681012dd23064974920b128a308c44c854927e119861798607249614c406e8e471286251448d92a5113240640df8c19016a5b7a327c7910b661b941f792b529e2266c29085310a7e48446168c1926b20244232843525c509e62d982f30c0e52c43ea8bdb04f22f141718bae84f31e4437283ef0c9e53c2054c06f0a25023653f884f10922a044a78a8280df1984359808d00de253c565408d83ae0f5c33086b3015209e4189889305e6181c53f89a7150629c41fe87e9129e1e2c540874d243629d44ed92112cf6159c4d58167086a) (q (ReplayFast.packedGroup 6 0x51dc4cd921126b2627423a46258b92189498681812676554415347b7814e10a441f967d10b20eec0b383d7084216cc30095590aae107c1fb83f90b9250241f580cf2fc21d9c290815502a20a8c63a811b05161edc22e898728ee1ffa4c3c53f16851ede1fa914127a2470496744218b66180459f989d24222514aa392e916ea5f845b643bb8776029c20f83f92cfa1704be59457032e066ca0487b701220604210927b0afe258e3aa82a691b71f549ee88210dca330a3b3c3d71c8e250c95285b30ffe1f544cb87910ab22c7a1ddd67d0ece186c1dd46258b8a024c35782730c4a3dbcb6143bb814e107c1fc85c9032e066ca04818108420a8c14483bb07724c2c98447ff87ae182c5a487d50ffd1d9e46d8767014e033c20f83f92cfa10a442c85c92ffe60f40cb939128125ac4475814709e125565808b91169e1074596490597a610745d243818faa1e449818997133a26844ed88df114a0e040e2820f0bb255f457c48eb819e3974984802905124c6a46dc7b72cf91ffe03787d195b2283c56e47b7814e033c2e49457032e066ca0482a303020a2483b82a68ecf5f8405347298f160e5cade92ad16451ba629f92bc8d8f355c55c8e7315750c86352827284f73f9c13d833706423f0a2e7c619285512ee41f91488347185ca1540a7814e20fc0d144498be617b4a75936c845f0604ad041a78b862ea2054d5392a520a9a053c0a907ce5fd405340df9d0208ba053c0a907ce27a40d380a71872628c25d81a701be029c0548bf913e61e2440d87e305c62f4c2249649297630544ce97c7127a237c59b8ba5300a02540c08197297e07dc0fa8be702f60e5430b828d148912ee0d380a701520f9c3748c3c89671e242dd955f0b9e4d9a211c32121d1069e17181a6853b151c5c141a7834e108c06f80a7053a12cc05380a91e6e16ec2a283e703b612ec20f8ad107d65924a638adc89771b943c484bb155e2b5a25dc69b27020e64551429d8846037c05384b31e6e029c14e82f90f1216ec2a283ef20b61ca4a7c939312c6173c303860315ba4ffc3498ad115be5f3c57044b39dce2b9a211c0a907ce1ba47b8429d83b62b6206fc0a701be29f40d3d8b70151037e17180de8347452405440dfb146037c05380a907ce27a453f8a4b14da12ec2dd87890dca01bc30394f10a4214fc298853b14ea29e453b8b9727dd037e3ff80a725e22a0a053c0a9106602a41f388eb05c602a43ff81c10fa2069c0ea8ba111b607640bf844916522e3406f9649256a10745b389a1150e601404a97c7114a169c0c08197297e07143f1804303ea068c00f97a508465cd41ca80a71489069e17180a90ffe07041f386c7083e1f8c1f587b7150e2e8446d817f034e1d9c5648a61157e4ad40d2899d1342505c46f88a515820714313829d03ea5c849cf429d94c22b24550829d148e0e541eb81bb2f12185c2e1820d133212ca3b3c1c11ee2075c2dd89f10ece296a0d3c8db02fe2a9c45e8747120a2b2453092b5034a26744d0893d114a071406e80e7158248240d38aba920b1d1c46d81c11ee2075c2dd89f12d16267452c893d2f8e0254a358197297e0d74bd246c78f6e07045d088db120a0e5c3638ac88fff02a442b91488f6f29440eb8a9c8ee70a240594767b08a26823a5c2f90dca2e02394c5450e511b5e35794212c1a0254a1f951a8da72eac67e83931a3902a605492f114ca2e9c5c5462584da436cbcf45d18c921a943cb97d48a1f2cf40378cfe885b1c6c8844423812a6014b96819687bb1a94aee4301a2f61f3a160c337203503969a084ec81c301fcc3540a9b1460b8c1ec89e901c2143c0fa82c1060249e407297cb2c1a0f5c054807103aa10b2054c3d9084607d41ee8f8908924f744cd899d133e244c47c892112d607545e98c150dca0be42a18ec90b6a14bc3988c1f18521a4c9a2826d053e28f405443dd8c260f6421181f514fa2a7455d85590b6a107c4cd92112d020f72287c2c101ca0f641809279148e27bc1ec9279148e4bc44d742c187b20c0407280e100de0b040fa877315fe107a160c30124f20f6407282c10ece340a25dcb9914da0fbc53442c181ca0bcc037830124f20f6430980e103ae076c7b882e3083e0b045388a810faa0fac50287910db6562453b8a75012a1abc22093ca860313fc18044238f6e30f2180d8a306010dfe30981690eae6162180c3d90c4a0394214841f107e0fec180895501590c061ec841f07f618940728eb903ae076c7b88ee7263229c2169cbe71dc22fe214ecaa515423b84562421186ca057c1b041a78d32613a072c2e33146143c070862508462acc3ea80e515ca2b645258ad50c0a15143c889f107de0be4372958929e2267c4dd8add0b0625ac57380950d5e4f9cb0b93750ffe2b82072c62515661f4421180e1145e565407281d91696273c4e88b29156a05fc9ee80df05f2266c4cf89a1264a25ac452898705a6585c0e28277041a08445b885d1034e0f641808b39062607d4b14829d00fe5f02180c7910faa507436986d72f62230c4a983010e9612ea072cab3145e1f542118a6114aa18140bf879127ba56244cd899d14b24a5c46f80952c1a1abc0fa827314a608341bf838106420392533c5c5151526c63cb85c52b1d26be1e7955c8fff151c56f4739a10e46341298f4e88472b2c211884b17211cb61cb86c7841e) (ReplayFast.packedGroup 6 0x452442d817d07ce107c1f5883f2aea628c17183f508ea143e053808d2292216c0be83e7083e07d4047968315fd11d62dd87890d7211d437294f1130e14fc3948af488eb2c7c3948aee87eb16ec3c48b1d166a1b9429f94f08773029c046914910b605f441f98a3129e0b8c59f8b8f16da15f4a7f853f07ae1804723921b128a251c3a3921111f222f43f28b7485c7029c046914910b605f4171806f0b860f9c30b82f3063e628cb72876307f602a4214817323de110c1dc81d713ea08ca1dcc08d07ce0c7c05398a305c601bc8a4885b02fa5b943b186170b860fec21491ef088605ccaba83b91036181c179878903ae0fd2221c1b1051242e21fac6170b865b940548747281220fcb00839529aa14841fa801e8853170c053972927ad0ee6053808d2292216c0be885707ce107c171806f0b86185c18f87e301520fec9eb817308520a8c14483b9261608ca214c2f3018a075c4fc823287f7029c1f39575083e033cbaf84430546610c7d3944885c702341f3841f07f6029c0469149107e216c42b817d314610a4171850f08ea2b6456a8ae70e5a2b42287c0a705c6628c046914910b605f418f83e728ae023c042850f2dca170c0b994252812568c32580292ece08cc05590b88a1f029ca2b816731460b8c042808f2292216c41f831f07ce0f5cb92817b0b661804a5f81af02be42e414b81550a4218bc9e4850e88eb029c17198a3011a452442d817d10ae20fc1f3831f1012110c2e58b7b08e9172e3f186172dca170c0d38cb9054e02a4144828d12d911d618f83d7158611d429f92e9122a143e4a18b4d12062caa23acb4316d21cb45914443819e258c45e442996a22bac5c78b6d02fe53fc2dd8395255a4bb42e5860312f62dd497e975f16fd0f660678615088502361ec808c810f3914043973e884335146c99738802f005c9ae43bb8c2a35fa046c9e901190e0693781733041073617b8bc0837b1d7c598411993ee285a00ec00f003a057c26840b1820254f2046d67d0b92029ca0483bb083e10a442c883f07f20fdc058817902e605dc08c808d147606f46b38381146627cc50a8a1b24ba29020dec5c92812033c210850f0a922dcc08d408d82ee05cc2b180a7083e0fdc1fc967d0b9250241f5842910b220fc1c081cd07ea39740a2854b037a075c0468ec688430fd4210408d8faa075c303808d1342252c97489eb08435b6c00f41bd8c0e075c06e8bd913f2306cb2f853f25d206f46174119877602c40bb817302f2029c20f83f707f259f42e4940907d610a442c883f08425f8408c8b67171a2e2c4e98b29144a143c46d8afd01ba597c4cf808f16f226ac4908786884305e42b18859107e029c1c08a312c4e27644e495cb137a49744df438182ee05cc00f96212db504661dd80b102ee05cc0bc80a7083e0fdc1fc967d0b9250241f5842910b220fcbf0850f01ba0e042108ae913ae2d3c5b5965f0f2205fc2dc8b7d08be0462210c0a72fc2107c1f586050faa1f4430280a72fc210a441f8421163e2d0c69785588843037405397e10c2a033c20f83eb085220fc9ee817f133e2684490894b114a07142ec8421011e055429085492b264a9c5b14421834e0a9a1c0c0dd13b22cbc5c88b6d2cbe1814974853f16fe06f64a1891b0f0d02c6053967d0b9250241dd81bd00de0e04bff983d0162290423a40b1814e59f421488590b92502420f83f907ee06f403783812ffe60a4210983d07ae0eec0b383eb107e236c4cd92110ece186c05893d511b62684452899b0faa188c3068557034a24e425a877301ba189468b85691a291dce72e801f2c4200a43b94767934222944cf892108425f8428780dd0c4a2fe450d8cc31a2a597c6768d188c4b2414305c1a52e65143e06788eb029510861168a4319c631fca6e962113510e060de806f07ae029c20f83f707f259f42e483bb07d610a442c883f14760e042878b931a3e33844718c7d142261321c0ca3b0c4602b42ab8a0711b61f540da8cbd17ce339c4cd89a11e2a05fc45284b5038a03740738cf927ee33d42da856928ee33dc22e97a2837b029c20f83f707f259f42e494090852216441f84212ffe60f4c14822d037a2e3457289d316522ad45a58afd003e5884014820f083a0bdc14480dd01ce42740a880b30a0e2de20ded67d0b92029c20f83f9084260a4c1e97ff07ae0fdca0483bb07d610a442c883f0c0216cc30581bd13ae2d3c59689552c421b943c880dd2ed653c20dec0a7085220fcb3e885907761724a04841f07f21084bff983d07ae180430583f707d60e0430d80b10ece14846aa83f51ad102c60de930d139a16840e680b12c424a821c0c0a7085220fcb3e885907761724a04841f07f21084bff983d30520f5c300860b0b660fdc1f580cf2fc21ffc3b38521130e0fd4b8d817f003e00a406e80f50512496c1c085e52d35182e4ec8475803e588414492a088430f5c053841f07ee0fe41dd816707d659f42148859107e10845c68b8b15ca2ce45a5860b11b61d5ca0e899b1c064844bf0986d16cd10861eb8557014e107c1fb83f907d659f42148859107e187c30085b30842143c5c98b91169e2cb43c889f102fe238c372899d160253c449b808f0a4214fc22e981316d510861eb85b30c02155c053841f07ee0fe41dd816707d659f42148859107e10843db861b0c4a1ffc3b3898727ba))) (q (ReplayFast.packedGroup 6 0x1184048943d032e4c3458a817d080a524c4d88c9315da49dc7b9450f93fe2c540be8b0916361e4425984050b7214fc25d8b1910b640841eb860129e21b94c378b0489672c5458b89ff080a05f42dd8b0930f62b4c0bf850f1636144c57683970d365e1c9b384b312f6176c298853b0a7e22740e28b11161e26345864513962e143c4ff817d16121e2c2dd8461080a515c04781670a262c642998b0729b60f5c1ed85c3246655d466c453388c2023c4ff9457163626e420298c7307a01dc0b883d70c020fe458286e529e2148429881532cbe2c42289c9ff162e61ec569850f163605f458485bb0fde21a442e85128a1f27fc1fe89ff2aae2c6430289ff02fa2c243c585bb080a631c20f8b07079a1d3c1ca87b307161c8c87b40f18a1e11842028b1b097603c2289d875160d143e23085310a7614fc5888b0f25ce2c3225dc6052c8111d6a05886a88c3293c58a81d930f62b4a1ebc3d713fd11363c592ea87eb0fd41fd42e388161e84314844d2dea061cb298579317a0dec3ee82e30c2e156c2ea87eb00525c349e2444d8b860b8c2ad8ed5298a156c2e18ed506f611c431487a1131e518a215c6172d9910966f28b5c87c3031c260949886f710940c385c30afa185c2ad842b1e7e088434281a706f60f84576442b884a061c3d1842987220e8c1c74425830e170c2ad8425246610a421594eb117110ae3d181870ab6170c21483911db218a4662840515da22e413586a50cfe1a9c04785330aa63afc75e8e4d1c32219415b817d310510a63d182270442357c57644258c2e1c0c212876b011a185c2f6985310291096171855b0b86061c3d185af08de192c21282a7053e02948bf801e884b156c2e181870f4616bc2378f3f29d6192c2be8617034e09cc0478425085205ccbe087e3133110a60c3855b0b861e8c2d7846f2be6192c171861727ae45fcbe044258b86061c2ad8f3f0f460e3c75583b305450ffe1ff911f22521c2c89543ff87fe1c6c388913087ff4d0c89043fb9f661c5c39191dc87eb1c4c39391d487e71c5439091dc87cf5fbc3a888811e010ee617980ac85c7185c0c3963485a72c845b083f315b505f6bf2808d1632214455782e3011a05f403783d7160e0b4c93c8b17011a5d44586853f279224547d542d3811a1fbc0be806f05c6144cba882d285c74a0c0be806f011a3ba2102c7d5103905f6941817d0ab61fbc04685c3040a5d44b0293170d722bb465386c510ba0b4c8c681d7177e0e645d74205811a081477442d38c0a2c1c58b8b1b161a1d3cbef4205811a07be0ed8e1e82fb4a0c641817d03ae1bac641817d05a6320c2e087990c0a02345d78bc3175a08141e78943128a251c952929711f207bc45d90250b0a162c5db8747256e3d0c3e68435176a1a4c29f848085a71bac641817d03ae0fdc0c385111c4a17043cc8605011a2ebc5e183cf040a251494b88bb204a2edc3a382d30f99081604681db25d229acba88bb482fb0234569817d0c0a02345828b1b0ab207644d08a4f12965d44c49417d811a2b4c375817d040a023465a4205830e41943b783ff0a221d7c32987990722086c04682050c9e17042ad841f2ea2066c4b683ab075a0ebc35a8575085603cc263893b0bfa10942a7837b1d4e37340e18ad082fb023456981870f3217043e6808d20ca193c0be8cb485a71134b05417d8d260ffc0c3808d083e25b41e683ab085603cc17886df161e05f44c9906e82fb2c6c45d8b0e81530fcc59440a7879e2102046c08d1066023425d98a3011a253c05482e307ce029c2be817d2aea107c28786b905a6278c68e8d7b1aba337c17b820f0d3a1b94895985721310b4e054850f011a0f9c053841f07d60ee42be83d72aea05f44a782e329a2584c16986b92afe0fd41fd8cc3072e314a1fdd57f2976266c4ce9211127a23e43d68747117a0fec63987e518e10fee39685811a2a14e468b43f58c1a1ed48b7897b12fa06ec0dc92a524223e04a5d9359019e335a169c0a7011a0f9caba817d129e02a41718d2119c6143c7de8c7e8153023425d98a3011a029c8a4885702fa0ee417183e72aea02a41eb860d05a633f466f8d1d1aba35ec0b492b50b6a266c908856b2b021d1c45e8d6485a70ee405483d7011a0f9c4f482e307ea0b4a054c0a7011a0f9caba817d05c6185c2e196e528120fec054842902e650942218461011e6252230c5c32812172c116956a87eb0ee41eb82e3011a029c8a4885729a20f9caba841f07d605f41fa9457011e02140b3972502f652fcad181af02be07e432490b90f060a5c45e984301ba11d46738d1708c2345223acee10c1633d467b8ebb113d0fd635c89a72afe1b4cb5690fb05ee32f21dcc3b9011a0fd442d977a87eb02341718b8907720f9c053817d314655d428786b916962ca4ade8afc8773023425d808d10660b8c053817d16722e245b385bd0d320b8c046914910ae2e343c483e7314655d45a58b29072a53d454f42e3811a0b8c1f380a722924bc420f885b02fa0ee403786170afa170cb7294090ec60fec05493d702e65f8c22181d713c2007a1dcc0a7011a452442d817d07ce107c1f5883f2aea628c17183b907ea2cec5b48b4d165615f42dc853f0f221b941eb860129e10fd61dc80a7011a452442d817d07ce107c1f582e308ea0f5c30083f488eb15f4b7288a116690fd61dc80a7011a) (q (ReplayFast.packedGroup 6 0xa8c03742038eda22f20f7c29705360f020dfc2a500dd06ce058814a82fb1dc4c04836481e30c341b084072a9a59d4c0440d9880e144494d406f880a03c406c806f044a05f4056870500de03640d981bf275a32520dfc1b307ae03c403789ff01b2080c2028225177605f4bfa8b1930f62ef40d28cb30faa184c21a987d07e24a744cd89a10b92065ca1e889924224a5c4528167037e4d648f9860b016a16d43a380dd194a4dec3e641b380de03c406c8203080a08945dd817d015a10bcacc803b0b9206cca04808f01225ffc5769255194a513c22c93f326b61a7491c863f22de3da4625823b215d06ce03780f130f661f20bec06f02fa324406c870500de0894659817d19220e0464a80f113fe4bc45de83f107ae1834101843501b210140ea81b9152e0f94c1e89b51632323446d899b1342484445293590c1616d406e80e7194a297c655417d80de089420280f117760c7c147406f84060a749dc80f113fe03640379021163249e40be82f3090a2ebc5e18bb103de06cc1058aec853b03c44ff80d90e0a01ba101c0d913fe49e41014225af7e0362101c0f113fe1014101806f17760894147c29d01b227fc42d9870844b036407889ff040601bc5008645177a0754bff85c9152e5024c1e801f044a26b464a422581e227fc101806f196603640ea8a9707ca2c643ea983d07ae155c20283f126062684452860b01ba26d464680e71956297c65285b50ad251dc654845d2e39080e06c959b04061c1414e420381b21c1406c80f12b3627fc0be82f3163217041c581d703de2ebc5d881b315da080c105c39315da03c44ff80d90b82502417989dd02fa2c641ed820b044a2edc36d853b20c2460487e824f02923cc2105c0f113fe0364179817d17622774309828f2552065cb94818104164c22147c9dd02ee05cc9be820b84160a3a1edcaed17622eb41169368851f1e443ea8405029602445da92e92b12250c1f583ef254a2eb4a09828f25a5082e4ee840501ba549c20e8bac836703c417981d7175e0f3c4ff80d903de1704a04817d176227743ea861328ae6134047816702ee05cc2d68233232206cc1ed81bf016a383c10594be87b72774202889711324a944a2940525d221820d9c52105e607bc0eb87d50c2610142ec81b32afa2ee42a48bb70db624621c5c0f105e6619214ecb19097603c2088c69d2e810366078840502220a7406c8b1908c204443f480f101b22c6430983db034a0a744ff8405195e32443a783cf07160f5c95f8ee10b6e05a4493893124224a1464a81d5252a246c44d897d132210049e38a970bae1fec2ea97511b7e1b7c20f8ca50cc21b5429085490b1613f4655438b853a0f6c06c80f102221fa44ff855b0b860e2c64a86c530ed0e2e2ad8b19195e32441e7874f1402184c4ff840502fe1e2c1ca83fd07ee1bd427f838b15da2c0c9db8ca912f625f42278615252e1ff42e984b3194a16f497e8cab0df25c44b9e44ff8b8632bc58c84050d261ebc4be92970ff636fc30a8e2d09674d54c3b438b99221d3c20284b3194a16f434c92ed071639ec87d897b0e1a4bf4912968d2316143465544b38b86025413a93b90d3e546c8fb9349095a5124b2985752ff90fde6488caf07fa0e540e0914307da45ac1b381c122860fb46488caf07fa0e542e1855b0c521014be884b305f2038454b953311a903664ff894f053a04446488caf07b603c44ff840507ee325477083d70c2e1a7c2e180d901c214141fc94bf011e61da06cc0f113fe0f6c14e8caf0222324420280ad19660fdc64a839507e23b841eb86170d3e170c0bf87e30f12070457681d503762a5c34d872d22860fe406c837d11c2237446f88a512f626743058c971046037465286df0dc6481465540d986523d9c83a8dfb01b24d5435c43f781e227fc14e83f70a0912ee2028461940e32421edd8b5053b044407889ff080a0bcc037817d0c0e11842428bb1175e1e2c1ca829d0c2e617c5e187e307b612ec3a392ad176a16fcaa492c12c6e41c225dc3950f160bcc30389ff00de07bcbef8fb7176a4d545db429d81e227fc0be82f317620e543c585bb0c0e01bc2028b19079e1d3c3d9838b0db6486c2988bb7176a0a745dc448583ae03c2230c46101e104460788111195e1186179955282230e040788111192a0bccc31411181e227fc2428b190afa01bc4a78cb302222bb44ff92f1080a1cb4230411181e227fc2428b190afa01bc4a78cb313fe01bc9788bbd062611841f8817f034a27fc0378a0107ae16dc306878b080a2a7c4cd899d1342484449e88a503aa04440e28a9701ba039ca2b808f1956059cb178a5f26b232a421b8ca489672bb48a1968f173d12163f784ff13fd11864da914287032abc4ff40f181e20e044ff8a35096623da1c0c9ff08c22b4c07884b316120e041f68b04870349e458b84b316121e2c1c08b19080a26d4583874f072a2c543028a731f6e4ab42988b0f161a121458844b382fa2c52230ca3501e10e0607883eb2aae27fa078c9ff096649e44ff84b30a1e2c340788b1910b6144a078cb150c0a03c41eb850f161a2c6c4ff817d161212cc23089b9080a0e04be5935515a62c1c92e8b0e81e312cc2878b0d0b8a27fc58a817d16122c6c3c88461080a18042d980f115a6024498681970b56059c289885b16324c0c25d899b0a42289a289c9ff0966) (ReplayFast.packedGroup 6 0x33c9a845ff8dbe1b8c5f28d3887f70fec36f8be5273a2c921fdd39d044a2d8445c8321044a0f84bdd85ff16b6060c1fd83c316ae14c448191d90b7215345a943fb8a9203fc7a280cf07f5240e30287d50a6218bca1789428bff5eec5ad86150bfe179c3ea818326d6072c1f580dd01fe20841e189a112964ba44818b6516ee153429891d89207492c4978b62917308941f08779947a2d7a1fdd71707850f864ee8321844a0c84007804310ca1724481432190c60c84432854d0c3218ac4f089e3144e0f8433885f1097e220446a8a6724521bec1fa432187f618ac30c8865019e1de427a84f121ce17c425f84c111022ecc40b965b0f821ed479f83211172051c0c447798c32224c3b6881712160f5c8738145018e22040e543ff96b201246a043fba4ce219443183fb019e53044088779251d0fee2ad84df2be10fd61ff83f50e3a0fea520c647097e20720d5c0c703564c6a51ec2f31a9528ee5ac8b5b16a62c845ab94cb16c113be315950d003e238402384ee946b3dfc7b183331f4128ce7f290f3066644e2518cc032c8e34c2517c1d7180528a66a582f31e2d07be123909480df07bc0374203840601ba221c44300dd289e811806e810b0214037496d92da01ba512d7e100dd0f661ec806e944749ec0374a1faa0601ba4b4c96900dd286e511806e942b4e7c0374a11ae5e01ba00dc01b00dd24ee49d806e941f49fc0374939927201ba27bc4f700dd2326464806e940b49040374a019f6a01ba4ffd66300dd27eeb7c806e93f356d403748f791ee01ba4fbd81900dd1a3e347806e87d30fa403749f5a79a01ba4f9ccb900dd27bec14806e93d75edc03749e9abaa01ba4f1d75f00dd278682f806e83c7078c03749ddb06601ba4edd7c500dd2766bc0806e93af2dcc03749d3aef601ba4e8d50f00dd273ea96806e93935df403749c5aed201ba4dfd52f00dd216642c806e937b3b4403749b99b8e01ba4dacdd700dd26be903806e83ef07dc03741ff83fe01ba14dc29b00dd0a5e14b806e85330a6403740d181a201ba14ac29500dd0a1e143806e85170a2c0374285850a01ba064c0c900dd07d60fa806e85430a8403741f983f201ba100c20100dd0a0e141806e818b031403740cb819601ba4d6d36125ba26c43338970935717dc40a40cf819e01ba13cc27900dd26a67ec9176934f20fcbdd982d1b95268e20396709333595ca1b4997ab420c7432186490f261ad42874993afd2007a4c8c6852bd113f627e902d20620c9c81740a381465fea4c7cfd9236526363668652930f1e6411dc857072103c611d80f081b308ec06c497f84764de2224c23b0891068e11d81a292e308eca15496d8476268a2e7c23b0b9d0f6611d83d884f308ec13c41078476041a281c23b0a0525a611d97c092c708ecaa2495584762a624a7c23b2cd51ace11d86b2927708ec849493984765c9a49bc23b1f1d24c611d89fa886708ec21944f7847613da1a4c23b0691134611d84d0923308ec9c441d38476074a48ac23b1865232611d88c8920b08ecbbf49038476383247bc23b2ecd23ae11d93348d1f08ec34740cd84760332470c23b26b5236e11d977091ab08ec96748bd84764412084c23b021121b611d886c846708ec11948bb8476327245cc23b2a491f9e11d87e6914308ecb2f489b8476606a44cc23b2dcd225e11d9606910308ec9f0486b84766092146c23b05190aee11d82ba90d308eca014861847658223f6c23b0fd9217611d96d083fb08ec0fe485b8476490a115c23b0455216611d962090af08ec4bf480184762002420c23b152920ce11d95ec903b08eca0a4029847600a2404c23b2439063611d818c8fff08eca1647fd8476521a3f5c23b12d91f9611d936c8fa308ec95747b784764c223dac23b24591ece11d89708f4708ec97d478784764b223b9c23b243d1d9e11d92208ca708ec329401f8476007a39cc1810341095639c876704aa095c7994767a68e419a3a8c181033d1ca62e4943d032e067cbca8715830218e2382c66907ad1bae11d8d1a84630b5c11846d58b56166c9cb46d387260e64687469f8b1e1a7c01e82a7854e01ba362ce2b18191a7e0c2869e811b36fc046902a8d3f08ec2c7907102be007c34f80a5053d1a7e11d858f20e2057c00f81bf05130a24037466188e61ad2327c23b0b4e168402e80292462007a325c9691a5214b469c4119846e0462289c5131d1119166b184fa8c4b4b947fa8ab08c274114881832321e50bb617682bf189d1766901879510cd1756bdd88632119172e2c08df31d0a0cc473145818b0257ec702458186460cf473445339d12382c1918e6e8a27382c19e8ede8a234114881833d2271143e2e487cc8a0b544c941831d1a8513fe27f8f8306623de227fc323067a3df227ec4fd21a60c8c86744fd867a0cc486644bbaa260e8c3d844b38aea186a242d04f21020c9c82e4461ac1e11842988535157d1186b078abd0a8a3582217c23b14ce48b220fce4724266272202c7571f8910065d990b887fb18ac2fe4385943e558c7e6427b84f60e1214fc29f00dd0fde0c287b91312067a1f2c8bd00dd0f6e31f953487af1794a8f438b847652da152c2a519dd0e0623680fb2c310a961799752854701e40cb80138476004c9ae429daae62e0211dc22504750a3ebe4806e847728a44e282f31b810896046806e8417)))) (q (q (ReplayFast.packedGroup 6 0xd401e8196940f0bcc67749e1844a0a9459945258a4a4e8a2ccc79b23de16624ded58127d259b24d1c85510f925be4b2896f1236252c5c285cd25d1263642a9453269e52ac37687b48c83190452040f18f3203c214ec8510539141620885048dd3214c374401d803200722ccc7950b3123a6bce81be91b3373c53941918322268a423c0912e551cb6423872c91a308940c548cf844a26f20f9c03303e50e0603c838088872ecc22148bd8e82194a446c2371abd13de11284f690f71dcc7a4865290df17948a2480b85060bba23ac00d001e11d2402c0d102691f0e18f8a068e93387471187f51c2519162f985f10c8a2364746413980aa0e2a092cadb181648dc3a48bdc823f047c0048139024a3bb209ac1f7054d047e08f81348edf0bcc579465b80520f2209cc1392bd60022327cb5d1a92079471e46459d863b042fe4631aff613ea09cd5eb0271160633f898c86bf0c341af44fd830e1e642e48e58898f1e64287436f872a0b7e68682f31681084e55882f314ad081e1c98bee83cb35241798b5c83c7079482b95ff1cf20c7c829865b040e131c14c903309fa1c8c386871d090a415482893c1209a078c77d80270426234446688ff24c623cc7d181452a1614342658dc284273bec38690550e42416436082590276223417e8fa3055a28dc82541e3a78208940f184a50aa615541dd850d09f60624aa84207816a0a8481981e520a61c84391870d0e3a4164242905520a2084c1208259203e081c77d42138d9a09247d18581044a18c416f82db2096407c028836f2526084a318c6cd04923e8c2c08ccf16420bcca1a458185520ae4437904a83cb0cf419191630cbe07942638581219e40cc12687210e461c3438e95af22d2455c8b38a6111561b3412488cf1f62311c15482b910de453a2c0c277054107968b18323067a0794aff8e79044a40ccb5c8299063e1c8438685d522d2459c3f48d43105e13ec1e580c502ba08ca0f2c33d064657fc8b19033053213f412686312d72160439087230e3a45a48ab8a61100a202c9e091f122a6035401981e5023a078c0a288b11e523ec443d95de8c6357fc11280cf09f60a645d98d430ba913fe27f833d064639aa27fce07064e37c2263c4ff14d10e367938bee860329cc3094227912606cc2e4818706021e64112842928c631241138037071a5a742038a6c860345d4864819c844f0ebc1d183170e821e640c39797085223a411281b3148a1724449946318921d54bec8059006e15d4318876f003e131c180822714dd0c062f5803700b20ebc3a082250ca61b443228300898f17f479f84c70ca517a6ad09425302d08be3b9896d079506ce1178893044a13ec2e480e128ae6134047960526be17a40c0829b03ee5d940bd801f03660554a9b89e10a9d0c062e48893044a2ecc01488632b760c042ba88bc8bd3601404a81810c724f2a117c5e90f761f0c449822f284a061ca318267085108be3e192a9248a08ba2f4c2250bd2515c27d45e98c9e1f0c07085e90d5e1a943df86ab11260894bb28a7f03ee29f4acd875f0aea5eec4208773005229e253fc64f0f861efc1128bb32f766334538464f8f7e29fc5d9864e94ff0fec44981972f363c22327c8930d4a1aac11287730f86193c2ba861b14fa13ec53880cf13f529f60fb979b02f6056c0d0464f844a13ec070984d011e58140c088f710b2193c02189fb010929e631486cb28a129debdd98cd288517a63dd88930bd216742d092a914eb45040d04a7394e61c5c39191e494e7475c38691d8864b29cc53a90fd21da0c947ef4a7594ea29dc1928fe10e0e3f7253bd0fb0e0e43fa53ad0ef0e0e43aa539ca730e1a1c74806915d064a462a539d66f14e60c948058713202529ce8ad871322c1226e3ca889b2c9d29c6112922f09f512ee25d95a094df061c1c88eab14db357cae44a6babea0fea534cf65064e3daa533c7a32eb129961268f1c94c30c8c19e915e899f42341fd420588f2195c267412f96c22d7c5aa8b5b040a2d5a095cd1125023432092c12f024a3b8a08fc12b023d04d67ab813d0269297e11284fa94b70fec4498a5b1cd90cc68229139066243ca52dce0906623b7252cc5391a51095e81e8a5904ae40d2130c2611a81142e313850a868f0d1c7e49081067e41721a3c34720120cf47f8434786760d1c8c24a538ee60f2a1c2c38520b2294c8b44a1d943a051c7144a5984ba40f252ad13d20ba0cc48c24a53868e3fb2528c5f329c60f2a29ec53b0a7a2ac2527c7a32c9d28be1798a2e949730242988c04948f2fbc56d8ee1181510960c58424948b1e642e48187112618a420596f307221a2c522874d1dea2aa46d04a4588165bcc44d96609183061c3cc83910b9248e43a688c12e4a0e82521c173003d28f604885c9144f152c2c649e18b92023c481c1a101c202140c088a111ed22e642c82a08fff1ffc9a745d98bb251a22e8c63f0ba10fee44983fb0d93089467743fb844a0fea277c2252ea50fee44984ef07f60bcc59945ff909614c4a6c98ca89df0704449975287f708944498bdc87c3160cbb089648643089462740bb858e20bc05d411fabd63d5c08f8f74835744cc892871b2259012602483210a9203fc25e8bd12a3216ac23594a9158e1bf40d586c9182613ba190c04930fe0f0a024c22506420fec0248d4d0bfe0f84bdd8bbb236a) (q (ReplayFast.packedGroup 6 0x65a1d7ce3516b90e8611284710cd2199c335883f104a1f143de86ab0d5231242ef864307420ebcaed43a18cd211c441286ab1892224ca338de90816101c43183a12b365c922efcaf307f60ebc8198a73080e519a1d7c89307460eac1d7818707220a8416481e72b3635fc44688630bbe5bf4bc5464391260f34ae083b88b970e645cd4471844a0fec333866b1126190c40791ef206618fc41287c50f7a1aac35483e308e2172c27f489f8d42576a2e5c5cb206608e48508c771b0a5eba238c3fb20660f8c2e588931bea4184bd690a109fe28ac0c98989228211c4386872320c6142cc3344ff98d22bcc3508e0087c7172c19384ff03c65eb419183e32051212e1fd85550d8e2952407c80f10930894412cbb310cd204e1128866901f190c335866711260fec73c831d02c24aa23f9d5c90cfa1d740eb8f548ebb2d041078b208e332cc421486530b4228b209ac0cb02691b464d98c030d7730046038fc518110cf635d818b1a561a746724191803e56843cc8190821322040844327867a0c9c534456f87461762219c0ab01420a82057c0af246910be16e82e11075036647f88f4816f036442580b716c10f7600a856102b6403a06cc0b716b503562e483dc816f10ccbdd8e8311e61da43ae80d9181220fc2e48183016e4d842248bb313aa205420498af119102de06c84331812060c74185c92f7623cc3b68cef0ed635040b487690eba18ac6a6883f176627543f189f513ba276c66787f30bc21b9421783c3290a02ec29e80b70ade42e4a1295a101aa0064007871925be3d822b7c6cd12da23546d340d585fe5094ad08019001e03547bd8f5d0f76142a217c83f13b6178c4ee87e313aa15bc38c842f21721b44a1288db315e4032217c5e10ed21dac3ae828b12da10bcc57947124ea47122b7c5e10ed6404ca12816f10de4724145842f24e9136641f87ca89af178c2fb880e886703641798fac81b3075c06c97bb1d0620fca568d40829b2ecc40940d9af763a0c2b1860d10921fcc0eb8d4d11e61d1c3b68cef02d2036469c814d1a5249d429c9581124e24b4952891708664934686879117663f640dd84d909ae1c2441244339a521d1c41f93610d263074187414d8c4e33bc0b48465029a061c3cc8c49271e450410c414d8c1a158c9268d0d029a075444f8a61242202442b78435256103660eb97bb1d0623cc3b68cef02d221243f98563034a070427c91731a5203649268d0d02fe505c6678bb305061b5c4f940d99d065eec3b4883f0b9226c421981870eba089c4d685e701b225b41e1876e829b070430584fb01ba02442a589cd256201040a648f3af7620fc3adcbb30eb52126bdd883f13b920962eb88248fe734d469847cfa1ce4cba291c5230e124a1a0bec17d1ea117962fb85e5203a439a3e6c37b0f050a461488a4e8f5711bcb0c476f8bc632da369c6d318d60e5462d46018f12180442494d48667459419990168e9343447e9833321c51a863b78c688c8b46ac003919e84f709ec7f3432f865e19146ef83411bdd191619583291bb11336bcd87ce87373c7c78c87f31e4507be78c81ef21e90d7e366829e865f39946fb832f1bc10d6e02a801e861b17243cc818719760c341af8de904c600e402c868e8697235428740bb844a2982000c5610ab602ec4498001008e05eca1f829b0be217841ad84f28177156c00086710abe16841a5839b2b3202ec3c2877d06ba32ea05dc0010ab650fc2fa85f301764cbc3df923b07910e6e000855b0b3a164c1cd84b1287e1584266808112d11336000855b287e1a841cdc34b0002126c2d0839b06ba485a1cdc0010ac218e4000835b893623ca1a5c5f30b3e17842c9834b0f9a205c1128dcb10ce3b3476b871d1cbd0d2e000855b2b32086205dc297073500062fa85f314de29f4449961b06ba0d4411289b9017600047248e5b1a66134c2668da8800329bc53e88932c360d741a889b90176000410085f50abe17841ad87ab04b6096412086450e921a14329834b06ae29fc143893e86970d2c6d14a7f8d0a31dc1ab82e51aa51eae1ad89b9017629f40fa82252c360d441ae889314de17d42f98c6314fe133614b83c886b729bc53e88932c360d741a881f5137202ec0008225099a0a5c1ad44cd9a6631b412d8259099a36cc7568d95094a1eaa266c4cd09a636d46db84a51b0100061128e711cee3a143fa8a8100020a5c6d684d31a6526e62f98a7d2c36224c1ae85e1102d02ee54180011ca629f4b0d8e7f06ba3b4c2cf85a106a226e41c78d5303ea08942ad80bb1d9e2a1c70a825b13223b02543ca830002394c53e961b1cfe0d444dc8d530b3e16841c782d703ea08941ae85930f9a1a8cbde83571ba2367415e8259189d2a0e53e961b06a22a0a4dcca7d2c360d4444985f50be60f2453e820103ea0894b0d83510086394c73f8e6713720f8c70e49b98abe15842ce8593137237fc6c984ae950717cc2fa889326452a062fa85f3264523ce2d09216918b0abc4798129009a4ca44624a7f94fe134c75987f51d1529fe6d787f51b7529f6536961a94f317d42f9855f0ac20f1c1e48409063929ce17b8b2094df17c42f084f50ac25f1c4b44a6d80865a72534d0471be2078a530c21309f528e60bc8a3884bf097c77c436586ca163c4f040a997762b940548b8c948b544c4b1818c821b11b408685189483) (ReplayFast.packedGroup 6 0x1bd431485c9105e0a0c23a97ad2b92352c240909921361a746fc8a251a5112065d980b1075e006441f84fb1812109428987950b420f6469c889308261b7c20486f50c521724417828308ea5eb468683fb2b920e4c854869d0e3a097469480911e2111d62fa8a508813343460488ed0cfa4ae407383ed0811104e6868c090bb2593c1f588ed0cfa4ae407386e70813228c30543d98162006441f84fb075e30242128bb30f2a1684ae488930a2634342e48d4b0c524bdc5b78d2911da19f434e83ed07b21024b47822d1b26156cb92961e881342fc8608df90e16152485d43d9905e0b0c85b43af8162075c27d8019075e4bdc6008bb3181a181c1fd883f10ce1e5497485a116de2514ae4847124221a7417b837f2bf248dc2048e8e875f02c45d981d7181a181c00c83fb107e30144338a3f14960ebc2828169083d0ebe3ca85a12b92144c60684fb11260f341f384710dce0bdc8788c0101220f645188e8f075d102606784dc87cf1e54314855b0b92103c37a889b2f5a27fc50e80f901e64a3c1e59264875f2e0423a887280c34c7c20487990b9206b40c1862b0ab60564209874d00c2140c2ba96ee816320fc05883e71e960eba1f3c0b116b62ecc5af86051382270c00c8893079a20fc3ca85c90ade3d2c56d851316821684579853f16ae14c42408b5301220f9c5aa86db096e11d42c5943712f24f8c48e891b0cae1a5448992971286136c98087fb1c8e00b43eb8737295d162e36f86e72c9e2c8223ac60508ba160c257862f086a239a1f3c091019e211c64c854d073a11d410483e6890314c43ca86290b72565c34e845f1286251c547891b11f22c84240840f2c9e0a0c21a86df279e603406e8b55155a033c4ba85e7116914fe7a58af315b62d6c30283fb25ee2dbc5a98b210a7e16e49748943128e237447c8a7326561a74b16858b0db612045aa8435019e38c22d0c1b30a1d15be0588a571e96374a289c227098d144679792db1df9141e29d8a588a0b5d1491b44c39a56062c600448587461182238c8ed15a9118694f84fa88b723840a843e38ab6474a1d6d6f507950e86ab0915086471a8433e82f30eb908be4298b5a82132ecc009c323044a00641fd8893074200c4117908d0756004c16482a08027006411283a100620fec117908d07460eb41d585130646224c1e6801323de0f8c27d83b92a3a209486a917d00320fec846815f0a22523c1508433055a00f408483cb15de01fcb5943e38e86156c0af82a1018a21642e187b7030a1f242d796150d6d004e11283a1006208bc1128eef00320fec84683ab0646057c449801311710f2e0bb8a42845f00641fd8225074200c44498667251214cc19187810ae615d4906967328e651b4bae947519120f2c141822f13f205ccb7a801e879700641fd8533044a1bf41e5938309f61acc3098c3711b10f2e29980952dea52fa1d0c323044a006444983fb0c521fa492883a11b9642343338d990f0259cc90694750efe0aec2ba857312aa299c5fb83a72ca611940fe81930a0e12aa1d0c89302be0e8cacf88368647089400c83fb064657d41a3cbb31b950c8e333801911260c8c1a39288864700641918347901a276a193c08f2a110c8e1fd80191e1208946e541e38d8e078c19184848547203c947422fa3e202bc15040199766006204dc15d01c225a203dc15d2aa1006600c881280c70a8c42c405d85464aa40af88588033026c11781610032017411283ab03060a8427d885900f6018c135422f81360064112822e863701840e5422f874647e4c2684fa813700643de87c50f7e017411283a117660fec35285d507c64b1c6a197db14e1006611280b10f7a1efc02e822507f618a400c8471258a5bccb278dff0fe6428419381e3064640a200cc7bd0f8a1efc02e83a1105e08bcae09273035a224c33f83e314a225341a385211a86224c150801910b225a4a8e809b08c1006600c831b24025f6c32983cb23fd0d1e0d6889314a2350c31483fb0542116c0af816129da0d1a22dc3fb10b225a4a8e950b291a0d1a1f1c96d07564b1a1e5c0ff244e2fdc282422f905e0e8411287bd0f8a1efc02e822e8633302429d8c02845f18a4449822f16625f6c460422fa4e6224c3f483192da613ec9398893045e0eaca7182a107960c6c5fb8859030a4e3a1e5c893063a47bc0b098c4845f19fc1fd8e792066516c1f190a1045e57240ae81b10f6e28aa18cc62913f60a0c61a8b6f2f562ab42af831b08664acc42c845a80bb224cbcd805d2e7e010c0cb405d80ba0894058cbb310c501760fb826507960a6c14a88932f3608941d084c30cfe20ac41788490f7e1f14357805d06320e4418d80b10a1a052c66d8a6081632fdc2a980b105d50e46a7186290ffa0c7400a816129050c66132818707210176314874500ba0c646ad894f130e1c643fe909102aa045a02ec1610b561684449831d00ba24649078bf702060baa02ec5ab0ade017400f84fb1caa02c45fb4745912610a4a7185af0a2a15be0a7811f14c1130e1e5822508e32ecc2b743cb844a2ecc4338225112611c4021973f176637b41d082950f7e1f143de86a50d5e1fb43a288631082130c2f3876f105e0f2a261c8930fda5a7426186cb01c200a2261d1a9098633040bd482596ba0e545a0480f8d5e499a321c02d0cba134c4ae45df84ca2642238c8932f36))) (q (ReplayFast.packedGroup 6 0x475c09b82fd119a25047e0814714c10a56155809d0032477c36083588233098c449979b0032430c38e90c48063004c00c889322060a848c9979b0e3a463200bc0e1003d004e5d980130232224c112803100561e0414483cb2506005c27d411987560a5400c83fb06363c22009c893044a00ac01887810b8651cc19990dd0636224c1128031074a00ac3c0855b28e60a0c1d5829500320fec00982bf0c2614ccbcf81190da65eb462782b321590cce449822500620e9401587810b86156c14182950032506490185ad241a4d1408c92ef2b910c6e112802b1b950bb62898dca85331c3c39283f2836706cc8f091df0e1a44ba0fec02d11ea495c05c40c38572070c5e4403180560a540fe801901863c9c5d98030844f1b344aa40c38056089400c810903fa2ecc14183a50762030c01893451071030e112801917660a0c1d280c300621a3450b41fd80320fec1d5908c83673a6c89a87070e3a44da0c9c31b0b5d0596179975303ae172c605412b94e62bca06fc6ab0ce502a65718b5880c3465c1a28ff6807b2bcc1cb8b40805700ac03082270056224c2f4803c80c300ac01e889300c2509425d4061976602a40c1862b007a00ac2e4889300321e649b098070cce156ca75877300c210a2054c03d0056224c77b85e8807b2ecc00c8893007a211400c80df0f2a56ec015866701521fa49288d63007a1ad43f383a5074e5d6431482a1019600ac4498019242a065c394815b0daa12cc3d9817a81bf0bb401e801902ca037c0c98bb3044a006414a83a5253e57246a28da5025606cc5ce9579181d064e0c98019007a224c42282a083272ecc00c803d05da059406f80a90666089401585c911265afc14c80cb018a033c42c8193005215840c096792202284c30d81fd0cce0464ae4943925f252142a041fd805208941ec81fd083652142644165815261fc1768333044a00ac01e85c911262eccae4834d2192020c4fd8063005206040b297bb00320fec29983dd1a890d3601e88930032211405483330b9227ec3a8885886671724a0442ed815200ac77b8226836706cc1fd42bf80320e841fd419380320fec2998cc50e3d02a611285c90aca2ecc1128893005600f48648019032602a4bdd84fb30fe4a0c21086a0832700641fd80871e1102a601b8193005600f400c88930c521e54add86672eba3a8a015c225015200ac15f8019099d0afe5d980190b924d34bdd40a98032224c96e85c9015247bc3c987ca81532ecc00c83a30a2629ac015cbb3003200ac1d1982f2f7600ac054811d090902a601583a3003260bc05d929f007a46fc449928f052a0c0496e81e32f3619acb9f82bf001e5d2418e86490c9a1ad495886fb05da28047a080a907aa29ca015c893007a00640158ddb01a50c9e7ce871d1f350c268e5871d238d0c0689a8f77223a0d34865402b807a46fc00c83fb00560c0408e8bb3010f269c27d402b97660a54449803d251e46fc00c85c9061229dcbdd89a700560aa43ca9759010e1f1a184c01907f61d2451a832706665ecc1a688c320060c248aa433380320ccc1fd434d805a0274bd984d306990c9e04e801907f6479c8e6901b06f25eca180ca35026e28ca11ac4bf017d078e00c80d283670e4c095407196c22d041f88ada807b006401e98b9007a49bc0d9403d807a50f4038803d0f26224c3cc91ef0b4a006406a83fb011e0254044823501a61aac13488bb109615540f142358b4a167c44987bb0ed620343da817b02ba1b2c320855507e901c601e879311261e648f787950b4a167c00c80d50602022403f802900e21eec0d9987f2f3e58c4337857510f60f9a038c08f00320fec06982690baa4234819842707f201c417c8234860350f401ec53f007a00642e487cb1126022403f84cd00520a841d2936b036500f600c85c90f9600f42c5807f032600a418080a1039606ca180c58b1126172400c87cb03260ff4add8267085217a401e807f0052133435580d50ee65d74a4983fb064e08940d9862b0396269c48c8cdd0a2a0c022c5c0192b761aac44980d50b921f2c2c586530ebe1ce4aa8458b807a0064add86ab112603541fe87730b921f2c50985750adf0a340d043fd8032524c2e487cb2eca0354449959b101a1ed4403955907fa55440f3803d051a05740d0808f064e327c25f855309d90ff62e480190f96201c06a88930f6a2034a4997652b3614fc0478089099a5a740bd82a1044a057436783fd09f514fe00c85c90f961724a1c81b28a275eec282c83f305d03be333880081db33c44288cee800b03b400280ee8a0758ac7628e4f0e0e395a26ec7630eea194a216c4dd0e4610b226ed1a30e3a441a240d685248911d688591ab0e2646ba02fc05f2d250d461a8976e88271c6c393910a87cf0f2c2e180e08033089400c43d98052294a058c0430541006644983cd107e02c400c83af83064bbc1dc40199766218c05884fb176600641fd883f075e352c60484250a261e5468685a12b920e4c1ec8d3908261b7c23a8481048a090c8c484fb0a261e542d084092b920fec4498df90e4628941f38d290a0a117c0b487570b6a32142434481803220fc27d83af181210945d987950b4257242898d0d08ea0fec1c990fb0d3a092c6948091144a023478f4475976602c41d78019107e13ec60484250a261e542d083d91a72224c20986df0812) (q (ReplayFast.packedGroup 6 0xb6c915908f06ae5b0204dc003009e42c414f82a7044a029416d80cb058e442c0118fbb0136030c0519198809f000c88580231f76013c090906d054e033c31b802500663ce4ac1919e8243000c0118fbb22160ad408e81351e72052c12182970242435a09ac003009e19ac0118e931d2e5e6c9bf82690c6a01f4253946102a2078c42c87bf0b0e05840ad836281f7199c45e404f8006013c8d540a3905e263a027c0032216000c0118fbb03d62a4c4668245056a579a011c003023a442c0518147028a3ce410581e300464b0c1248a370a1a48ac33a91ab233242c412e804f0566085a011c0030146051c79c81451f1a008c10582a7221604747498e97235e11d407d80cd216103ee16c8064819b090c02782b710e9028e0018135044a46948858717082646bc8d5867f0cd2033435a864b01ea03eca2b83cb014503360018135234a078c1128413235619a48858717235e19fc7498e97093e12740aa818b04aa138c43288671056207495980cc8317000c09a91a5082646acac19191140504d60018251234a104c8d5910b0e2e46bc0f18225107e3a4c12a886510ce49a4414864f0316095c07f80fd101204d46b5425794960c64a0f92d884ab000c88586af05ce45c4858824109fd094600191a5082646ac8858717235e467c0f18225107e3a4c74b85150c9603ec07f82510f8a1ef42d781810a0e1bacbba8d3084a3130c001847b08f23ce48d581430d7209a415342338006081612c917083fb096c8b841e7848245c20f1c003131d065681d832921d1064e0eb89c705e62144606413194ee372a084c18513120672058c00306c9028e02297b8813b000c153402d8006082a015c225016d000e112802b068e000a00cc5c32a520a32009c2570a21000e00196c50056028c00c80132f9a04c4112802d00065e6449788eb032e02c40c480dd01fe28ea009c131044a0fec41280130032440a009c131044a0fec41280190026042404e9192821308941fd8825000600647994013826208941fd88250026006486a409d81460704016811d0326027411283fb104a00647dc81091f09027604e802324da5eca084c0a3005a03f4112800300320a6cb59810904aa2bca0c9c09f118902c600988932aa202c40bd413181460894009801907f6224c1e683b90fd25f3409881e506de3fdc0c983eb106e1e6c8f78d4283270fec11280a30032224c1e683b92f9a04c40f2836f082245f2098c0a30032224c1e6982d0771028e015822501462b6c11280a308062d72051c22501b23c2c06c80a305360894016800300320fec1e686070b76075c0aa85210c5e25144a39297127a2ecc606874f23e65d1c1c68c0e823351ac5f740d9844a193a051c10901450306a1d962481470894001801904aa09d4ae4409b91024f6a018c3bb02f500b605d8003003200b409b81311e4500b6016800300323bac09d8f76805b08940158019112600b401884fb08c218ac0c189fd250661fc0d683a90136079c5d987812d22170c30a8192813700ac00188930332170c08c4031805a0894015800311262ecc3c085c309f6060c0d697fb291a0662016c225006200b42428225053600641fd8385275e52343184031844a0ea4230402d853600641fd8a5f0c56060c8fc9283035a0e8c05d8a5b19ba420c09f8330804335bc0108d708007036411280c1005a00641fd8195000600c4846400381b2089427d800301360284051409b844a000c0608195005a00ac08480d9006a47ac0f181a90136007c02c8a170d41078e060889300565fec02a83cb02332ecc3c040d9844a000c060802d006a00641fd88930286033c062823302ba057c0c4908d14621d1c01580912cf2109435d40c180320fec0168f090182419c7fb802f0032464c881802d20ce004c86a83a322fa00ac1568109073e4634461825127850306016801907f60304845833b202d030600c802d0182411401581090e3a421a060c01907f60cec7f2802d0056042438e9010805b0a6c001c0030032224c016979b064e3dda05ec03501420d6a05cd5131b7100c627d83a3126d000e00180b5005b004c15040038182047405e8295013a00e44498119251e596c05a979b0032000c89a91df23961c9c01691d70172051c4428fc111a60abc17e825b0061000e04e80190d82036418484d30005036600c83fb22724474321875703f9030605e8295013a00e4449811904121954947965b2f3600641fd80c1226a477c8f391cb055600b410280b923ae220c43f88ff01b211cc21e81e30ea6298a06cd63d0cb243147e082451281030605e8295013a224c08c928f0072596c05a801907f61b0415f91390f524474016864301b2030215fc1370175000e00c80031106221c47f8871057e0c2205ec225017a224c1e683af09f50aae09b9134817b0a5401c88930232082432a928f2cb602d4112979b0032047405e87a912a20c2426991df0056225c048833c817b0274112801905560c2401680bd1106221c47f887108760afc8ef869d113d0afe00c83fb0d821c7494691e2855702d4009801906010a56449979b0026006414a40d991061d5c06c411991265e6c009801902320a5686f90e10e3a432a08cc2630032046484f88932f3644bc33b8237226a06cc1ba871b1f5e449c0a3850d012a154a08cc23711265e6c00c822502320aac14a871d0e4e) (ReplayFast.packedGroup 6 0x263ca85820b09ce3fac85880a1221628dc8cc90d7055a143426580730c8a3ce405c80bc80e7000c0368025235e442c31a813b1e7101b60018d9b2215017e0968fba80a329248cf402f88e6154a013c0030d163fac96181be804b000c01291a50e2e442a012c025044a000c79c910b02760132012c22500060094885802704d20142013c003004e0154017820b0dbe5d3423a4027800600bc012910b0046009c858881900a31c4c8d5402780063eec88590d7004e19e4bc788b724e209f2017c003004a0a5c7c6910b0dbe01447dd8123005e09a423a40518006009401c86df0046015423a82691b8900be01380231509009e001917100060094017803f2216009c11b86df00463a4c74b825b04b209048d58f3921620a5c63b86852c7a3bd417885c7030e12541c385ae805f000c8858237004a082c0178f3922e2096c12091ab21625e6c02c8c770d0a08c477a8187062209e2013c003004e3ce4017c0030466442a013c003046e009401180550072025c8858051235612940018025046e009c885805123560a5c0174051800607f2017c003004a008c01c80bd0302015404b85c70dbe3a4c74b866b2ee6125424f94eb02e216bcaa1941f07ae5874b7587430ca5009e0128003004608dc01c8055012e171c7498e972216082c1c58181004e079c858402785b256e2012c00320da00940178051004e3ce402a82a7000608dcba681332355009e001802680a3000c153829f221600bc01280231d263a5c112806d00a242c402f8073017a3ce409d821280e72a24284805f2a260ecc50687b109d25232028c00300e6014479c407380060a9c885802f20da01cc46b809a80a3000c036802522160a9c028919908660a7c01780231d263a5c2a08509141a13a4a84405180060fac0288f39017a544c968406d80060a9c14f802f004a41b436f82d905ba42c48cc806d116e22ac0f0919f278211d2036c003221619e42ee917080a304ec2ae402f800641b48b8802f049a442a017c003004a014479c917100ea0154836806d1ffa00bc061809f0132198c0f891b10cca467cacc803b0ae20e2c051c1810335026600180511e72009404c90b1015641b47fe802f00ea469401188a9115e2a4c44a88a71202466416e96a5014602f415340a3800607047fe815702d60bcc0ef813f2215027e00191f480db000c8b880a3235601b4454829f0006014479c8037004a01d402a8099071642c40ab815f228e0dac8858215116e027c92f863280db000c05191ab00a23ce4012917100ea2a4c061809921622784001803722e200940368355228e0d3c88540c380060a7a036c00300aa084403640a380061c448d2409f800607b483640758006015483682d506763ff401b815f00db0e2c05e81be80a3000c8858003044a469409e804d80462982012c003221601d40018fbb2216014479c812920da093c012804d013a01b443b88ab0137000c8f681e123564f048cf40518006442c03a8003013a0a7c052910b1f7641b4011809b2162014411c8a5d116e22ac0f09793233d026e001809d0dbe0a0423a406588e65d92027c0031fb1009e12991708047013c032802304d6000c04d8027235e442c0a480758e2e4692011c003009e08dc0118fbb004e46bc03290b106da22dc938807504fa435a04dc00300ca42c402782370135019600180231f76019479c804d009e08dc8858027235e047438b8475234a0994836829f054e45c401280a52782467c332806d28ae21dc1f388ab03e20c7c16482d480cb000c027802704ce11d2027c003004e11d4001910b00ca42c40f38003009e3ce48858027235e1c5c8d2814901370a9c03a820a809f000c0118fbb009e442c01391af057a090c19040658006013c0118fbb2216009c8d782bd1d263a5c3428ef500ca3ce4836824f0641013e0018027235e442c0118fbb009e41b414f82a70e2e11d48d28149044a3ce4127809b013e42c416b919903862e6cbcc94910319027e001804f20da0a9c01391af22161c5c8d281491e72009408e80cc8137000c027906d004e11d415391af22161c5c8d293c1233e19940a48f39049e008c7dd804d023a09ac001906d004a086c8b8806d10ee22ac0f8908905aa0ceca128ffc809f000c011910b004e013c85882ef03ce01d600180231f76442c01391af057a0db454988cd052e311c7c6404f809e01d40018f8d00463eec8858027235e0af408e871708ea4694132816d08e6129479c865111f901d60018027235e442c11b871708ea46940b684a5040a3ce2027c003004e11d4001803f004e46bc8858e931d2e177c132866b0d0a1ad406285c503c61ef4bd788570e2e53b48d2402780063a4c74b804f2162026c01380650bbe099416d8e45041600fcbb981e3000617147498e970f7e1ef407897ae804f000c8d580030136013c858910b0146082c01381490e4e4692013c0030136013c85880a3041600fc0118fbb21ae027c88582af023a3a4474a8f3902a6013412e802701860b948cc818d038603a4444888b10f2229c3928225180a2e6c10d917117de0dc41b9807503ba077c23f84770c0e1b62061c0032216026c02790b10146435c79c802302a6009c105803f1f760f0c4c78225105e46640c680c2804f000c12e80231f76013404f82af023a13e42a5854901d649ac444919f10f2009c23e40a38d16))))) (q (q (q (ReplayFast.packedGroup 6 0x111c9b84377923624344b59446824708940918b5686e708943bc412b844a04aa1b8c6e70a56073487889650b9a246c5c24357844a10440d687e925b212f457d859f0ac2157c41d89630ffa143422842c38f0e24541228c5e82530894161812929910c160fa827485b708944338f268587089469442c1844a219c00842bb8d3a150c1ef42458f2a20bc37686f305d908ce23984cb086e095c1194241844a333c1798b20847b3c840c64129844a04a2114c46f04521a42117c22509fd018603083390581081e16d80c282fb1e540be41b5830e060418e4193844a2d541798d308263061435e40ed844a5dd205bc2250c95021e1128402809f515c52f402b844a20fc015804f1d060af46e5404f809e02dc2e48376809f013c11280b7010d013e05b802b019e03b40c98a0f044a02dc77f83712f761e54027883f02623c9cc6697591e560b0c10781b906f103b611280b706e2013c4d380ed06e62782076c225016e5eec41f802b019e1794a2887950ec21dc41ae82a10b0256ea05bc22500560d3405b402b844a02dc0da802b1a9208f411281b50056352407680b71a6220fc69c982d044a14141f58b5b181206941038ccf282e05fca888d0c840f20fcc66402b844a06d43278225016e03b4103802b0b8a1ffa103c225016e00ac10396e30b8a0e1411280b7040e5b8c28283eb16aa2c8411786df005603b441f8b57305a08943ca8adb01ce5b2449288cb2a22524c5a0964d15e5081e11280b70482081c11ec02b0b8a0e12103c1d7048203b441f89d3044a08bc1ed8bf705e62f2407680b70482599491b802b0b8a1e5441f8bdd02d23c9cae389b10f960e3418286af0b0237fc2f38b9b047a081c10794251f9d090611281b50c9d08be11281b501da02dc3ee883f28a2193a0dac8530369089e6b88411044e03a20dac225016e20fc4fe8225009e08bc0da8d31016e00ac076883f181213ec2e3809128c634340bf8241199e0fb4a0b8a271a71090611282bb1946091412090e4805700ac42982250722193a015c0ed005620fc1ab822507223524694869901da20fc12b9275073e0e6c390875b223648fc88b439b844a0e7c93a883f01da095c1cd8391005647241128d491a521a6441f86f30eb647ec8e1439f844a350441f80ed073634c42838d2900561f7436f8709106a16a41cf9159137a1d1c0b384d72b3a321a1cfc22507225b8c0dd804e8737089469883912dc618446a48d290d3216f42838d39096e117c1cd8d4124ea148a1cdc0ed005620fc1abc61706ad0e46076883f13a603b40159453107e17241c294ab28a663345fb83db1e4e1e549138391068e0d5a1cbca2f16a90e164c680ec86f306ec7ac4377844a5eec6e5879509b10dd614c91ef01710bb63e8979481db0894bda82252f7620fc7938f2b1b961e54bac813105da10442e483eb06e20dd4076934d0ee21d843fe837710a230246408d3886ef08943624375844a0dc4bdd82ed08220dcc0274193844a064a1b9c3cf0d890dc61128e32832727841b98193044a27841b88373844a013c6a583cf16b5064e0c98b5e86e3013c1e789c686db3a843d583ca869721041a54003800610b21b5c00314f10d9600189a8865f000c197435f80060e6a1adc0030f9d0d66001835e861b000c1864357800659521a7c00310090d3600189a2868f000c43743458006196a19ec00313a90cee001932e8667000c4d54331800627d2194c003191d0c9e0018c548643000c34f431b800610aa0d1c00303450c1600189708603000c2e742fd8006288a072c00301c90bc60018a1e85cb000c50a42dd8006284216cc003303d006e001801a8023000c00842d7800623ea16ac0031f150afe00183768563000c15842bd800621f206dc00301b50ade001890a856b000c5c342b380061a3a157c00313e50ab600189ea8557000c7ea42a78006389a14fc00328990a6e00188e88533000c83842958006277a140c003141109f60018e5a84f7000c43442798006275a135c0030e0509a6001857684cf000c4e842658006257a12ec003139d096e001827a84af000c2294255800641ea129c0031d0d09460018e3e849b000c4674249800626d2122c0031e0d090600194e0847f000c989423d80061d9a11cc0031d1908ce00191a08463000c40b42178006205210ac003234d084e001910c8417000c79d4205800642ca0fec0031bed07c60018e4283df000c80041ed80063fe20f5c0031b21079e00183c683cb000c1e241e3800644220efc00322dd0776001909483a7000c81b41c38006441a0dfc003214506ce001916c831b000c78c418b80060f220b5c00321b1055e0018f90828b000c8d6413f8006443a09ac299036504ce0f28699025334a41798b5282470bcc69c41218b8a1a8c45f40f1897a5102075c0030b1e41c40af97d9132d03a6001980e819b000c3ee8c550eca1ddc49d8af08173000c2c7409f8c7e19243e6409b8d7e4faa04cc0030132417419b90688133000c1a086b080eb0bcc9cc8b5880e7000c1f583c080db281c599405f860a0f42028c00303dd0136001823c804f10440e94025844a217a011c225009a000c885805f000600948d7806d00461434a858553099611cc039906d053e0a9c01382492a42139c11f805080e7000c036910b004a46bc03995211e720a5c8cd4073800601b40118025235e) (q (ReplayFast.packedGroup 6 0x515ca1e8d58824b089430b8c0901b221941ca878b0fba3edc3a3823080ef089403b8125045e05942e384fb01225e0c56d802b00220c640dc816b180e05e4abb8859264d05ae11284fb0122302472381ff128a036490881a125ea324a092c22500ee05ac27d4077844a302427d814d025204940bb822f28ae01dc0b392370056482a092c02b044a5f2c0a68c09025214dc09284fa82ef089456d8c0901b209242be8259109e05da124c22502520534604853709f600ac09241ff844a02442e3946317de16cc9b28e4682d702442e39783300a5c840c2893913dd05961128adb1812181c0b281ff01b1049611292371c8e251c47c85b302520c0c905816728ae08bc34e944b091100161128adb181213ec0a68119107e003c0928319000a05945f78129275a312434e85b92c4a01a40b38947241623e46038489086a566a092c22515b6053427d8119001e0c640924165844a2b6c00784fb10aa05aa092c225107e08dc56d8c090c0e03640b288650d36444c09282e317dd07fe11284fb0122171c11b8c09107e518c5f78d6d0632609a0bbc22501b230240a681290da218b44a3893d192e2fbc98b97530e9e5c2a007c22504b2302427d814d107e218c4338a3f001e3a3c3ca8257045e07fc17b817716de11c20ffc225045e1e5427d800f1812184441f962d025228f4602824903fe23b212bc225011e515c0d081671ab250240c081292416301c47b885907ce055407a854e82ef08940a68c05096e1e543148e8f04b2302427d81771236095c117808f28ae3564094854f121e569a12bc2251236053425b8e8f04b2302430881ff08e2095c26d8913128a552c2c1899884af089474781bb004505de11284b70c2224444a1898b0a4a136c7239625086a02d40dd8c0702521fecb7a80910e8e052c9d5857f04f205dc00f4249844a302412489650e5e1b7c1c642499236595c14e8583286d07fe17b86e7053a0f845c0416b844a05ac12b8ada82d7089404893ad107e05ac6868c0910d600141b987c300d905ae1128091275a0bcc5f7800510c502ce112808f034206042e494092c0a05340078855107e095c02e80b316b601c45a0879105be250c95294d913e22d5c590810111ed02ce112885500ba023c0d081810b925024b02814d107e095c0eb8d0d08621e440598d3911ee040404288a08167575c06e88f680bb0894af04005844a215412b816b1b0e08940a6823706ce003c42a883f04ae00141f5843107e20fbc238805d180a1b8cc068129012250f411286e3301a04a43f189c5003609244d785f5035e02cc7238c07075a4b5a059c249050617244a1892901ba030c4ff8aad03fe04c46d5405d935e06bc162400f844a141c29d8527147a34e2002c791029a05ac308823706ce20fc12b85c9000a12dc92486e3168e575c09488232b1a117406e809106f6052c065828301865e9cbff97c710b10016112816b04ae001460281d71a7100161128791029a05ac3088237107e095c08e80b32ea628f4094869d0fc6003c60489e513ce56242dc96250bae1f643ed94f1128a1b7c37286e1122611c421c81010506254c06182ef1112230c0b680050fe23ea2007c225072608dc41f817f11c623b414182ff002a003c0c0834500ba0a6a17fc2830202189c3c88367107e1724162818b05fe538c18e874306fa192446f97ad133a522417742c58202189c2e485f503621edca1e814b10b204c41c040b38b925ffc3b681fb2812228400f84c5003e00a442c8289016505ae112836710aa20fc12b814d0f4e1fbc08e89c313822d6c5b08adb00e2187c301853b0f2205fc16f8943128a227446e92a529b2244c94e882316ae176c2e985d70d861b7c51e81c5025216e421c8933061227c43ec86e112a618f42318b33164223bc4b982c50eda0a0c1e8875902d50c26112817f0726238c5909789041a040440542df844a14ec41f954b2c4a160c0948b47147a2d5a12bc225029a530477b82df045e21ac036839304ad09fe1128b6105e6353212bc2251dee53040c1862b0b9224dc4308833125e4aa420683dd0a0e0c8c853414d844a0e5c6984119844a04640a6939d25063d2ca42929f25f209046a68d3907d6037412b94c1045e0c8c13f4257844a4be406e94851a722d1406c414d844a04641d884cb1812053412b80d90056100a12bc2250762004408c87e3037606e426585c9306249d426587e33062095c0158eb520063adc7c997250592216410b875b068e1f7c88e815b0ed225b4a758308829b089460487e30056100c06c98310eb61b5c11287e3181200ac20180d930622e8c04893ad0b8e08bc0a693a51a720dec1e0c2672d7e09721bdc22511da1b9c204414da75a367c3aa8980823308944f0801103720ec430882f303ae1f8c08c802b0a760f0460386170af205340d187470ed60dec06c956917dd0f062d98e47128a48442b583bb8e8e1d6a08cc02b044a04a42dc87e32c4a482c4a38c07127a0c6cb7f87470ed60e9c08c80d88773024409443b193c209641e7801084b308945144247848e096484b43af895a04a21d5c5e306650ea604a8128874f0894171837b10ca068a149c52b05250e966bc80e88747272c09443a1844a5b3a1cfc4bd073751940944391942e08ba0f3c7e9081e0a0c0f381af05e220f4acf89e9071b1bd420796f314010e1611282de86f3) (ReplayFast.packedGroup 6 0x297c2e481bb28ae61340c089ef010a05ea0ddca5f078e100c1fe837b071a1524bbb822d069a08940dd86c9079e0e4c0df41bb8a925ddcbff88e1037502de3f481d707da05fc52f844f0c2a156c9aa8349025206941c680b72ea9052e30c814a82330bfc08c85bb000a181c01582d7038a083c290862f128e24f452f854d0252033c2268395141e0b12107c2d705fe181c0028119038a297c04780cf02a907163c587a705fe00ac1178413159a625c52f8129072e077404882cb0b8e119492c84ab0cd2498208cc00505fe00ac16b82a914be046411782f7041e077406781c502a1077617b85490a9a0e5c1b88128838b360c0ddc1dd03763db208cc00501b2297c154984d011e06140c08969010a0ac2078c5c91319017616b805d05be001401582ff256a26844a581db0176181c97481290122171c26593550a9a0984723858d084d0176154827900560b5c0d2817f07da046402e92b51342229404381d714be071406c80dd01ce0e3425e92090a92546428c851b025203c480a85ab2382613435a83c707fa1a7485b411980ba0fb401592b50dca267c490896b03ae10e452f96c9071a02cc191808d237902ce015808701b217241548a3d025203b40e6822f13de02cc08c42d784920e140eb82fc8007000c011413d9e4a04f489e42c18fca08c20a7c7230e1643fa08fc11f029e02ea0d3c03b034e065a158c02d071603aa136c6290f3e16ba0f6c3dd2e69069e02386712ae205bc135403b807609b4338943f24d655c42be8095034d026604c82b11f920cd40f642b181323fc2136c03b04da0244172426d8076115c9f987e30635097e2f8807709d903b609480ed0a720f12127c2f3031d092e0158086803b140400e42478c424e342c842438816598211dc3df0475049e09d81271f5d082e02e82de840b047452f41fd8b8e04a20f8c4192f1907ae7df812d224d07a614380c2802709d4117801304be40f45328f0283975ffc2e49409003d06ce1368390831f075c002418d864600420c4c4af025105b63f2832680933d2c024414b8fba08c20a1d78d064503ae0a58cdb017502863ca832280fb01f4391870b042501f60e1870d042901460c18450809b2204228403f809a00fc52f818300a20684ae1405183060144bfd85e70bf63d2c1404051806a18ac05080bd260a574ca898495094e4e141e88918809b08bc01f80bb05f6008c026803500a2076c0ea82ff030601f40408451017a544c00181e3146e1c1c109407d807e02ec011822f009a01440ea81db05fe18ac01a80ea80a3008c117803f0176013401a82fb107e0144181862b06fa151403e80eb8252025c7a595d30d3a0c7419197fb047217241fb82b680fb060c01a8069016a020422880dd014255040a0888f1292391c5ac83cb1941014601f81c114bd013605d82fb0562078c383805105ce084a01fc03f0099014638e818d04960772026c023045e0b5c0a48002807f08bc011807d007e1f140758051009a4eb4a048d9e80a339140b680510e1a082c121820481d70684be38142807f00fc41f80d911a2033c002407d80fa062401f87bf00f2024406288590fd65ffcbcd80eb09dd062602b81438302216203ec0910d7100fe12386b9007e050c03e818910b100fe12386b90c5608bc011818f03d200fcaf485df00020314340888129da014439181b2831f091c117818f0b360c74160804d0d0a105c64496a1056e072a0c7c22f03d607c42d6818f009907c611781eb048e2694061804d2f7a063c0e88387105a553a0f5c1fd03d6093c0f8418f8c565ebc0c7979914f5091e3de87c5048e050c0c480350c56031442c8881184e2622123c7c5287106ce0d982471e0111460c48992888f0eb4298837c887b061400f44298ac224621d8c46502510d9ec02812885c310a41e28545076108ae14582890455096617082a0844b09641b34133844a04ca036c22500d909861128260886308942184071844a01c221dc225104900f6112803c88730894518442f844a10ba219c225166504be112812e86df08941b743ff844a0ffa216c22511d910ae11285d88853089429e4427844a292a212c2250c490a9611282a485a708941694421844a333a20dc225239d104e1128d6c881b08946564409844a3b2a201c22525710ff6112867c87f7089493a43f9844a26ca1f9c2251ae50fc6112926887c3089451f4281844a0a021efc225314d0f76112985287b3089470b43d5844a37b21e8c22524310f3611289e6879308944f243c7844a31a21e2c2251a610ec61128aaa875b08945ab4397844a30121c6c2251a710df61128b5a86e708945a04367844a2d7a1a3c22516c10c8e1128862863b08944324319844a32fa184c22516410c0e1128ada85ff089460442fd844a2fba16fc225181d0b161128bdc84f3089420d4265844a335212bc2251a9909261128d0c83ff38a4137822e82ef09948ed416b82e618541e5896924b505963a096cb036a22f43448158824b1714a2240778ab600049334063a9ee56a2007c61704610016112814d09f6302456d80772ea60464002883f001e08bc092812902ca301c2e1960517de185c2e18119107e04a4b1289470a6e018cb7b80d880c7023c9d5959b00c60bf20b2c1692415049611284fb00ee00141178adb029a0464007883f2ea6531c5f78165148e04946034165811e))) (q (ReplayFast.packedGroup 6 0x12a40944215895604a2107c5470251082e24c812883f7126c09441dd888204a20e6c4450251072e2a68128838b152c09441bf893a04a20dec493025106ee2468128834b122c0944093812604a20cec6a70251064e225812882d31ab409441418d4604a2099c6a90251048e2508128824312440944119893e04a2088c4a5025103de24b812881db128c0944081810204a2045c08b025103962df8128815b11a4094409188ce04a2047c5c50251021eaf193c4807308fc072403788d61bda01ac283031500763f1831b13ee0e9a000c08f010e00041cb8035003a1e643138039030e056423685c10ab63b640de82ff14be063cac58904803b0004047801d058a00dc112803905fe00d406c82db0b760b7c9888a5f0b8658141174039806e0004047801d058a48dc17f85b3005600d411294b105be090c16d4037806e0004047808700720e5a01bc001011e063c17f401d806a4ccc000808f003a48dc16f80370b2e172406c808f00020bfc04383970056297c0c7854927a21b7c4f182250faa5d5c9664037806a023c00082ff010e0e5c52f818f28c64914a048549006e05c4450845a803b4c5c01a4001812200740eb800104ae00ac01a88d112ae036200ec08f14be075c3ce80350002095c3d0818701ee00ac15488d101b217244c68c49275a6134a04930d02ce01a401b822f02521a74a7383c50a920074bff81cb114254ac72a859d0159007662485c9003a5f62059d783003d02b60c385c91db21e8431386ed048a1f4418884fd2b0e0d2a000c1d7006a061c047805d000202b4ac2879d0b6a04a49868a5e815b000401a805d0f32206c0eb818701ee189c01586c9015a0f3c11289f70f3a16d4094846514ea3122000c03500ba1e6440d81d7030e03dc015808f01da1b2405683cf044a27dc3728001125a25ac52f89e301660f12000c6c90f3a05a4306802b015a0f3c112856b26b21d1c088834307ca0fec9c780011be503b60eb805d006a56143ce860d103603b411283230ab24b744cd8747242215ac0b3830c81db023c52f805d006a1db4263869307d2075cac2879d0b9203dc4f189cd01da0f12088c02b0d920ce405640f7810e075c1c640ed843a04a205bc48700d22e52043c0870123023c52f4087810e0bcc0c7808705e6075c29886070dce00ac01a8187016e089404881292b2e25bc4a281cd242208bcb029457309a170c0b38ae307f253a2048c1870122171c9aa93ad03322b8c06c8167152102de04382f309f20aa40768bf707b602dc0eb8531005600d43ee82bd069a0b8c067832707e203643c189c923fa08bc6b5835503ba1a6c7ca40ed816e5bcc01a40b7810e0bcc29886e709f20aa41e180b70252063c2a680cf1f2e085205bc08703ae0bcc16f84f905520f0c1e683c90a62181c373802b301a117cacb829312de60d44a1878f0f1a246c95295f72bfa12e415c82cd0e621a5c4a98959012a0c8c89b40958fde1b72043c09501b2021c01a4095806a4a0c04a40a78d5e04a204ac2ff005600d415481870b9258149868403045e0444094408fa50600d2043c24b25060bfa036c27f0415017612580d88093023c05d403993c6297a01ac05d1e960b5c01a80d90f160174179802b04fe0c7495a86e5133a267c49e896b0072012409480ed026616f495e87ad07760232024c05d0072064c308802b05ae09fc95a899f12d6267449e899b242200d406c872d045e0fbc37281830b8e0254024892f060e5bb405d82e107fe059c17c87310b6e50cc9ac4049863a09fc06c82f30c5600ac036836f014e4c1c0d682250f3a1f8c30b83332e6900e616b805d04fe00d406c872d045e24ac01582d700ba09fc95a899d127a00d406c872d045e0fbc3c582f3025204cc2de92ed2c921eb41b780bb0e8e060c364804901ee08444bf93da806b0174179802b05ae021c13f8035078e633c20e403580560b5c02e808704fe4ad44cd9211310200d401c8193025202dc51083ff2b0214a47ff40b7832604a4179802b00da02b41e782250fc65c0c3ce959b25ae0c6c99c4039832604a4179926b0072566c0fa83ff2e0601b201cc02b044a1f0c0fa86c8806b017404382d704fe0fbc01592b5133e24844479325310204a437281190176109417c852f024612f401a8039030617240ce804303ea0bcc015806d015a5a7405b4039817600e4034807f034a00b405a81210281069603f827705a2048606e8050806b0b5c02e802b010e09fc95a83ef133e4c944b59881023202ec21286e505f252e434982a9013a030c13b82d1059e0374106826f006a13da08cc049019e027205bd5f1079e0892043cf4b00b902162d592ee80bb04640eb811900ba00ac154808708060ff412580d9010a21544b0408585ae04640d28087049603640bf83ed010a0f14a0b838d03aa02ec02e80b703761b2415485c526ee152c04892f7024237fc354978307020b0c00f87bf03f506ee16b811902fe06941f68085078a505c1c680b703aa02ec1128087078e5ea451e80d8816f021404682250552021c20183c7023200ac16b812901da1a74399896512ce23744899211252e207c06c80b714421b241e78022816f04a41e2802b0f3a0fecac081b909a9021e16b811902fe06941f68085078a505c1c681d501760aa4047802b010e03642e48902810b0b5c08c805d0552092c06c80b703ae) (q (ReplayFast.packedGroup 6 0x57ca1282c9006a0d440da83df09ea030c2f885eb097a0ecc970883d2fb20c7207cc3e50c3203e43b4816f0be2538c27a80d10456030c1b5804f2d7d05be1f292d9005e03f40cb81518092432207ec0cf013903e6000843306760f941ee80d92a2a3a8491d869901f603e46f18239068237f2079c3e50e8203cc07e85c30f05040e00083ac81fb0f944ee88030b2a164c33780c3077a03e666e809c81e71f044ee40db881e0bc201ac9af006a101ca12400581160012051c3a9060902060b7819680fb01f401140058102007a000c2550002001201fc1fd05e20a0c16c8aad001f029c2874005801e00140ea82cd032d0006007803f0002095400281d703aa06341304001801e07f4000817502e2028c00281032872031e04080508147031c00781d5059a023405180cc818f0364000824b30fe001600782ff000a076c0c640a3800203cc06280ea811b061403c81a0801f003c2da803f044a0004015808d01ba028c079810101f2031c06c80db071a03344f0837f252a249c2eb891b1b79036e06380d90002023405180f9020203cc07e803f044a003c306802b03ae0e5cacb894524220dfc15280cdaffe007c065c1750106065a063c001011a028c08080fd01ba00fc112800f0c1a00ac12582ff072e565c4a189451236484494b8a0b2b4d028e00081db03c90236000987f01460bfc12580d903aa02340a6803f044a000401580c7071a12f4165803725163d1428c87c306461bc42d482ed0549031e05182ff03aa02340a680c7019e03aa063c45f0a5a028c17f824b01b20754046814d001e16d401f8225000200ac03480790092020c117869d090e241c48494d92422095c1bf8795054a5ffc00f80c702a2032c28787711ea1032ebff801f019618d40f340cb850a0a82051c1db03ae02340a682f3001e183401592e9128e23e406780eb02a201a402482cb045e35dc1cb408d8996093c265803f044a003c000802b04aa0bfc12580d90b92028c12b808d04c214e42b485d7204e059c0be40a3801e00fc112802b0faa15a201fc001031e07bc051818f03a20f140668257000200ac12581d501b200fc9d680cb04920404b08838c807f028c0c781d1078a14e40ea800f005601a4024803b045e1a7418792910e8e059c0dc81b7046600fc06d40cb8146063c0e883c50496036429c81c1001e10dc06682570c1a00ac9d680eb049210c405a87912d523a7a051c18f03a20f140668257001e158c000802b03fa095417f824b03aa036416693ad049210c43c88241071a575c5a380dd08ba0a0c07580c301960314a1f8189014e5dcc051843d033d090608081c502a507460c7800103a207960ea81ee83a30904000418f80020bcc0ed8241031d06361668386819b00040f280d9019a0bcc0ed818f0296033c016809d055a19bc3d1842f01d6054402482cd2d3245d434c8f5f05a903360f280d904960004007818d05fe0a940c184190b1224c40e880cd071a05d41e2848307450796c608000831b003c000802b257e3b843a99211049225f49df93b7045d055e2f185f70461003e000818d0f3a055c0f287e9057a0b8c18d800f0ec630d4207829105690b7e0c282de857b055c0f287e90c52170c2ad800104c2113c15e879505c24f4c0b9840f04f625dc09889fe85c3226c00042bd82ae07943648225079e000406c8813074209241ca836484c31b2411283cf011a008a0f2c57d02f2055c2e18001081e1cec2158c35137e1dea0abc25505fe055c2be8323277601720abc25505fe000401586c90f86089430b87e303aa092c0ab80d92b364b5c022803b0ade079212ad87f000107bec3f82fe831b0bcc0c685c31329063617981d7031a48da0f2d3ab05c203ac079801e831b156c179818f0c2a113c0ed800102ae103c12a818d2756033c170801e831b18542ad840f04aa1fa437a86290482113c03c802904f60f2c0f28c9f03020c4c2bd863b057a123c0ac41578002090401580cf064606340bc932703de06dc0ab418d844a27841e7818c8483033c4ec4001800209041304387839602ea1c0c97702250dee210800106f90dc616693ac814b029430e40a382e2028a1b7c3b1038a0852033c79912ee019a15dc02b05f61a7415d802f19361cc21aac21d007604a21a4c85705bd047625e811c866b07a40fa969e866702442d7431180b2025a186c1dd2b350c1e1d881c50a390bf622f852d0b7a247a173d03b21f20cd40e140bb819e02ea0e8c18303a10b96067949885c303e407542df815a16ba16dc3a903410b5e02481a083a3106407e81d085a303940ee857a823b0ec428c4097823a025a167c11d0cf500be08e802e82ab04742a84113823a044a08ac11d0229045e08e81168177055405d415182a202ea0a9c1530175072e0e580ba838b071405d4093812602ea166c3b90175033e06780ba8597152405d4147828e02ea0a4c1490175040608080ba81fb03f405d40f981f202ea07fc0ff0175031606280ba8197032c05d40c7818e02ea03cc0790175020e04180ba81eb03d405d40f381e602ea115c3b304550b162d19222832b06540e142338ac608ca161c2f706e1009e0d68026857b1e842cc409f813e51ca137c6030a49097e2f0825e80433c9c01040ef8e7e03ba130c0010859025e2398096848711cc22c423f88e61152116c4730d7104a62588128843b) (ReplayFast.packedGroup 6 0x26427685eb015316bc16283f48133138c03285fd0752168c0944059809e002c13484f129325564b9280450be217ac25f81570b92007c3da87b900ca06041994035800210cc005834d0c3200d402c826909e24e84aac9725251e011400f80c302be04b202cc61904d6000401a80d12d3a013c219834d0c321dac40196bf059201ec0618c9f0259013e005833b0eb61f8440883d70ed61da43da80d12aa2019409288d50302013a01ac0010866002c01592d7006a0cec3ad87e110220f5c3b496bf0f6a0324068812511aa3c240b08243009d00d600084330016186401a84f127424a3c2238098806b002c00c96bf251e0f5c1934019800210cc005834d018602e43df83f5058e06ca005c001006a01641f28433015208bc00c829722ea4324947835b00160d343df8325058e1c02005c001015208bc02c83e50866006414b928f06b603641cc869b0c32596c05f84bd046a003400590c922ea19bc01a831d0f4604540e5822d02dd006604e800107ca02a411780f701fa04dc06c843307321d1c4ee883f2dc2260c486888f12d602d41ee8803006a186406480d109c2046c2fe807b02ba00642b98969005e0c7400280ad04da322400940b585f61484107806b01d616f405a9899057504de00080fd015208bc21983e500b200d44ee834d05f61efc096820f0d3a0942096c28301e503de00080f682370004219969d065d02a605489dc81c71ebc4bd88c701c503de219803504b503569d5885a815303541f280a9006a186404e834f0192138407b40e380020eb4071830881ef00041ee88030866096cb4e85fd07ce01ea06ac0f707ca1da406a40f780020f943b580a9086600d430c88030f7e096c04e80cf01a201ecb4e8275193e04b2079c40d0786094a075c619005e0194a5140a9800210cc1f28059006a186414b866f02fa07dc07981cb059603dc054876b048613d4a37835b0bd612fc3e087bf0f6a09cc91582231e7e0c940ad801e8153277400083e50e8e10cc07981cb01b21a640158035063a02a43d7985d087502a618e8035052a0f9402c82970cde03cc0e580f70a420b2c18e813901d604dc06e8985129625ec48d83dd02fa186440180af005607dc08d89770b86063427a84b501524fd4723838c8273186464387a300ca42aa09bc2870f4610ba07bc04901e7016414b861901ee13d425e80f3025b00bc1d440f380b20a5c30c80f709ea12fc25e85eb06b651bc0be83e50cde04b40fe80f30f6a194c18e873d05be0456075842f022904b602c829701ee186427a84bd005d03de00081f700b20a5c1f2866f086600d40c880f704864b5c2b881f7052e066400082ab04c607dc14b8481033610ec0c08139026e04b47a940f781ee07ec0cccc8b03320604158419189be016414b817d07ca1864032863901ee06940fd815b02ba277441381a1063906360fe85c3048503e64db85ae80e701cc14c8ddb0555016602c83e480e7078c896832d21d50166157802d0322030c33780731d421e0c39e83e3031a000406181f70c321f941468433067603e40398059006a0f74aad802f035e33720c8c001031a030c337807300b207dc12180f9006a18640c888030f7e1ee401784bd09ea10cc377828d12d2158464f81af8a1601ec19241918cde035606a8300831b172406180730cde3a843f280730b2a164c01a802d19ba01ec0c6418f80020df45ac8601068d063606181f7032e01fc1a240738b8601ccc5484e7005901ce30c89f90ab6016406180350cde596c3b5802d0192139c2bd83cb00fe06140c680730322556c1ee94ea80e7000440183cb0c3227e4219876b0186596c3b1855b0446087c26e843b031e04c4039824d1ce90646061861913f2596c01680c909ce15ec1e5807f04e5063e3d2882b2dd506360c2833b060217b42248f3f06da04d4343897682df3fcc89f832b03bd03e6067802c80b301644ee830d063a0f7407281dd3152200c061861905a245d42ad83a902e603cc26e96eb097e20ac27a82df12d103ce048819d0311019e0a5831d0eb501660fe80c3006a18641f28443080217e40d780bf02f6007c645965a806b00d44ee404f812262c201ac03503fa0f94401803500ce030c0b7818d09c2013c07982c901f2337402c94e281f303e41ee405981a20a2418b8969015a0ecc11d822b00b2199c0c4418d80ce02720b0c16110ae56820b7c06701860f9401a820f0e8207740e6866d09be06943c187b902de08aca71416f80020d3406182890c3224641df82830766578c169840d1d51019e01a83e50c3205bc0be818f017e13d40c6965b03ba06940fd85ef02c648ecad080670051063e0b7817d07ca19bc01a87410c3217ac26f84bf0982194c048818f0f7206d42d7418f863a48ec13695390af6215ca12418d82fa0f944018035041e186405f84f50bfa596c10581fb0c5600b41398acf01d505f630c85f100ee13d20b7c3e5100600d410780c901a2138402780f306a248ec1a687bf01f233742b0850303220f0a07cc5a72551013e06880c90bea17bc0b195a112d20f7c1a4403587ca186401a85f9067a058cad081b1077a0ed406180bf2cb600a410f823a806b1f8c1f2803509ce137c03280f92e6a18ac04e804f251d03e61f2866d0486011c16e40f38ed607b201ac0f307ca186401a857b003a509201ac33b01e60f943a0861901f2)))) (q (q (ReplayFast.packedGroup 6 0xc27284e7023e19c403b812b0d4a0a8c01693d3008e0c8c1ea87e9015e0f9a023cf4712d9003e001852100560494072811f044a278421a80d90e9e02e42dd9591128a251c9088b0b0ace0774054400381ca047c11289e1001e03643a780030056204c8ed91e70e4644e2007c0030ce2011c0c680e5251e02ac1d480a7001e16a409440ab81ca4a3c09280030ce2011c0c68243261e03840b5400381ca047c0018d990f0258ec072812500a219c4023818d251e322c05580c901a902ae82480ab0229000e0728125251e011c33880f70486019430a875f28be000cc0b896881ef03949478671008e06341d480a701ed000e00184f3097e194a095c0d3151a0c8a092c0e5251e19c40238a4d07520634a1c80e5251e19c40238a4d00be02061d480a7287a0204287411f8016069a028c0e5251e01241028671008e039494783a9149a090c03f818d030601440cd817312d20e2c01640e581ca047c02fc05f01b103960c180f3287e05e43388047149a03940cd411f81e65f2ca1f411da252046e0f187f522590456b3c801e81f70a340cf40ad815a02ca07bd715025102ae01680ab023d03ce18980f301920a2401640f38ce2011c0c6801f030a067c0029315048503be2a28535071903ae11e8f1e80bf092c04c40018002017a038c00100e1039e000843a807b000401e40e3800204aa06dc001025d035e00082d2817f000420440bb800222b205cc00106f902d60008372815300045ac40a180020c2204cc001060500e60aa803900160282037c143102501164098323011e209a01cc8130016055200cc1f90139000e000800b044a192431f80450f0a51cc2e0879700321a94bae83f5069e1b7c344800309e200b49d881dd05120a0c1d6891906120c0c073802b06fa181414940038002002c0678019008a51cc35283f50d121a2c0018433244a06cc19b80390a8601bc80390050e3a3f6a037c01900160114a3986a507ea1a2401c82970c9218fc3c286150f2e191c03283d7283e13b40c585eb02c90116000804507ae507c278809908660344001806f052e062c9128339066e3f8c0af8030808b011404cc67f0d064f4432480190c8e2104005807d009e0004219822501b210ec19c884d2de6106c01291e8808b0fd400084330016089431f8045003202a434380990c92191c1a5881281331f1c015809901b102a611293d901b200ac40980998e9e05dc8f1871b23cd01ee214801e80df000400582250866030c04e8003019e0a0c043807b0355011600084330172000400c843300de011414c815f02f605ac03f827080df192411083748033006431f80cf01a2082411782fb018601bc33f868b142d01ee3fa8343207d01be000806f07ea0504341854327a20a0c1848e21075901be000800b044a10cca3980d90e9e016489240398016023c10e81dd0ba1006604c84f08017002c00c80d9006a01ec043803907ea5fac03380a900de030c04e92271e5a032408e835725a2256c44881fe8153002c01c83f50d12006406c803500f6021cbf586191d4207741688573043901be005803907ea01ec037809f8c32052c8e082c080df002c00c80d9006a00e403d80872fd6186403784dd03ba501a037c66f0fca0cec005803907ea01ec00c86192a2a48ec37f86fd274220bc0374039800202a401a807b010e10cc005809f0072067433f854300fa108c0274039800210cc0548039006a01ec043809f055607e4005825f069e006430c816d0fca02d4a8a817b2ab205747eb8c9f08761bfc027409f815200e40fc80350032002c04f8543033a05b405a923a813f000401c803500f6021c21980190016070c87c843b0672449491d809f016900e600080a9069e00d403d8087086600640058619013a00e4064854304d6392c0ca8e4d038640ec333874102c20d04aad878329d615cc7ed408780020be418440398002006403d861904d6199c1f18747018609dc054834f0d2600d4219800b033a1f9419d883f07ba02d4a8a8783117a1cf401c81bb28f25cb412d403980020364276941f007212f404383eb01c610ecb7980f2816b186426e80d7280d02a6000801901b210cc0058619045e0e6413589dd0616013a04cd28f013901ee00c80670782000400c8433001618641a7807b08764efc04f81870436026431384bd2742043427680c912d219b42b0881d02c613441c485a929c902660008347003203640058619075a026425f951509da077421a82fc81331bec1fa866710da03ec1c7407b806a006406c800b0c3201ec27684bd097e026402786670cfe4cfc45e80da81330f5c19d883f0c3213b425e874707ea1b7c04c83a9075d026600086990f5e25ec4c18377075901ee0059225069e000434980190cda0f8c21a8747006a0364219800b0c32013c077867f0676556c06b883f07ba06fc08c81bb2a2a1e0c3d788bd0e7a25f42d792112e5a0aac09e8b590b6e15b4195828d057d013e8c7814f009d0166000854506f9013e8c190f8806b002c1728157019e00d40a8809c806b002c05d4019806a013c1f2876925ae002c1a686190dde172402c85f10bd617dc2fc84bd097e13041d5828111aa006430c81f7003e06040544059a5ae1864a4c84ed01a225a41218181075232ea027c61904d60164068969d009e00d4005834d0c321dac40187c10f721efc03d972d193e) (q (ReplayFast.packedGroup 6 0x32400a8037002e0814440804502e2007c07081fd005e258c9ed404581b2059c112852113c21d3c1f380750171005e00b8037003203241f34017802a081401b81670032008c112802b01a2032429080b9015201d420f874713c207d410885c9002d00de00a8205003213a406880c9002a22040cb83a900fe00bc00f8451148a15843d883b7038d008e01b8023001607d400a8087005e07a4022819d014500de011800b03ea00642708015010e07a401b80448047006400581f509d209ac3b680910eca277418f87ef046e010400a84cb063a016c01787fd00ca008c82081d3207e1afc32e83830129008e33281e1115e22cc478887100ce0f4c01140678dba1afc1e9821280cb446481c911b2eda197c04d405b80322774274826b1006034402d8111024603ea02dc0a3001500de0668036808b002c0fa80411132019c06f816c800f1fbc015835f008a204a002c005000e009400583d9002a0064015823701a20bec02d806b005e08b46c58f230b921ef4bc18969020e061409896c680b70014003801903fa002cbc1986b12d1015e005876d028204cc0b6402580160104012869d0d3607f40c480d90b521db42874025802a006406880c9008224d40fe80ad0311001e00282a90032089400a802b046e13a402082fb000e0364409869b002244bc009c667134a4e5451c877e800f005417d8019044a00ac11b80d10192010426585c9001e009400995cf06be44bc9b0911d0312001c1ce909e8027172419187b90c52004c8ba96bf2c3e042405940258256003e00a80190b920bec112802b01a213a4064804500d6083c09981210282003c00883230f0e0a340128054802300ac00891350fea44e2007c02b0f7e1eec7308e5f12320e0400740459e461efc0754005800a089400a828f04090016002825c804b09f47294005846e1fbc01a80190056034400a8297000a0c4404b82ef05d6015c02d86350fde0bec34e8e4f225244bc728811b105e0f842d787b90049001600c87ef0056032400a80ed037a0bec002856103020114409832300ab18a4aec4045846e04fc89a87f522720c4cb5f40358032034427084e90192005405e87f7260a01540c080972e9a083c07681bd022616bc0d48035008a20c409a403985ea028200cc065002a00641338087013a07e433582010cde08bc005869d023a089200cc08900ca18fc00c92c30059006602080190196083c0448065002a079c08b8411258a10ac01c877706510066032801900820d6c1128065005608bc04e866b0cde01bc34d80d301b102260208f5b01120052048c77700150226bfd820480df59dc0a2406580ca01bc1178015040a00bc0fe83a928710196072806f045e00541028183012208942908065089e0224b9081a113c2036440980e70e9e089c0c7406580ca024400a820501ca083c97c850d044a00ac2908a4507d608144f6837b00ee09fc05a86050b7253ca072c01525060812037c015040a060c0488065005608dc037820f01c64bbc046c323011901be11b8015040a060c315809100ca00ac071869d01ca0c8c72f912f045a172403740e5802a3d2c102409180820d6c065800b00820ca43b28f5b07b2537c320865321ce4b6430c946f002a1e8c0178091143607f448c8204819f081400a40cd821e0812065c323063a002c3b68328811b1034c4440739312025a037d4eb0cc100d62cf803480cb0054031d87f0409011e01580d91026616a01ac5a519b9005600a80f70596072c02380350c32033c0208f5b21ce085c27a946f065212fc3bb876d0eca226418e8063013a07d403240638f3e30d4065809d0452045400f40618056040c05c83792b25011e023822501ee00ac16581cb00c20f0c2068323226e040c1bd860500da028414987d50572018a030c0fd01ee0b2c0e5806100cb08bc015810301720b0c050406181ee0b2c03080d91026092c1d2809880c31e5400a80f7039601240d0850f0b9203840cb818100ca010c1ae896902f654dc00f4015802a011e0678266806302340664015802a03dc02080cf21ce00ac16581cb013a00b4835803103ea038c11680730f7e0c9c1b183b300dd00c607b82cb019e00b4835809d0cd6005402090e70d2600ac0e5803513c200c4786804701c61984324963100c201cea28812c80c301bc1d98072808f02744f0802d20d619ac3528047064601bc3df83b3258e25b2023c02b28a20044030840d2dae0a9c8ca4031844a2784335802b01b2204c018822c802b03dc02080cf21ce00ac16581cb024a089407e866b008600b4835812713c25cfc00a80d9102600c6aad874f24a2375420691e8802b010cb9f8a6d01ee010416581cb0d4a011c3df87c50f7a0f54018801502b603e2023c0432e7e1a94536906b0cd600aca288047081a0d44b92817b1db60a2c0c080e4824f03dc07e8043039607d4093822c825b103489b4127819e00b41448313011a007a092c0f70082033c194803506ba027208fc22b09a104561a98d7481ef033c052c0a509e1039646a86a51082029ca2d89b72b590356001825c8163028437381028157000c0584051859e00bc08594308083014400182dd0081014600180a527820142052c003013901de05086e500d9010604e80c300820292028c1490025003e0938af68007000c072800f00a2068438a819680070394947800f024a) (ReplayFast.packedGroup 6 0x4c3f881b0c460264141800f0152155c304802b0172018c125853b1c8e17fc2d980d91286040c00388dd020202d4038879102fe53c449986df08ba580c1778307006208347e2920b13c20cfcbc4400f8002003c112987f013215f44f0824b01b2566c3b5801900460c840d0400f80261fbc000987f01321f54421860f0db6206c05c8323004214ecc61810300c600ecac98943128a4a9494b929d0ff230c405a40018026206c00780d7013200dc05c853b0c0601dc050802b002e1f8c00e80b504f21e44ad9824b003653c408180d9006216c42dc89e1059a238c1b78001045d0076009881b001e035c01b80b90a76180c03b802b002e007405485b31c8e53c44a28789242203646248fcb06e100de05c81d90132003e00981ad017214ec30180a100565fec007928301ba26841c2894b083a4ba4b1c822f006e036200bc81b014201dc00982250faa206c01580b90646005c022803b2c4a250c952927d1042026407f803c808b004c37282f90e960a744b28585254a5f0a020c1290082062201ec3ef263e02d2007c0b913e2003a01dc013038a4e9a010c0b901b2092c3f788130076036404c803d0c1e14ecb1c8945252e1b6c3fc87d312864a942dd8947127a525c19882651ae20e946b780211e4e104407486f3258642f48c38318807b03643a789e10e8e02fc6588179015500ee06c853b0fde204c30786db2c7225244b5803d0076026436f82a91ae201da01dc03b045e1cac4dd86e90d2601b40498099004209ca01ec53b0c1e58e44a4896b0552021c720809900ee1b7c6b8403b85ee1a6c3994039838a0e6a01bc18305b500060008080806b00041674033800236c2017c00102a9009e000823e804b00041aa40238002069a00cc0010075005e00080da802b000430d401380020532008d2830131003e94180b480170dc406c40098b7200acb12894711f2250c48d853700124f9406e86df02a64d5c1fa400981825402003c0010f3205349d6804900f20b340418c490b92059c159920b01520f2c0628289053500163ca92c480030004005400380f6256a000c00101920344067888123f1000600180070056001400a8009000203bc893808705d207aa000c003019e03240688005002a12f4000808705d204340264009905e0c8a000c007005600040028411064644bc893871b2269000e000800507e9000600a8059000a0054000800300120a0c04382e68013030c001c001063e002c0158005002a000c14b941f0cd65e6c1eb818b001204ec18f8007000a070c87c9127067244943df92888003001c005822501a2001400a89e10002000c14b941f03ea0f5c0c5822f2a0e0bec89281c30fea4482000c0010186001c112802b000a0054265828320f2021c0e1903b224e448488a87f503e600cca45912511621efc33388e52ab610fc2b193fa8003002c4f083d9000e00ac002801509d6138c33480c30506021c72581c321f2449c1df8a0d21d20d8491e911106d21efc3be87350001002e00280a4800f18640058005000e00441fa800f04620f5c07982070365003e002801107ea001c30c800b0eda217400784ed063a0eaa007c00500220fd4005800f11321a2c07981b2801f001c30c800b000a12fc00781e88023001c00580110cfe004c3b683351131004e30c800504621c140b64011800e001405280c90016286c30c801501aa13b425f8157097a1db444c80d90d021a140098011045e08b417d80ef00160c7c00284cb20f240eca459114802300140058a1b014a032430c800701aa13b425f815711321a04342876d01b2004c03e831f0fde005411b819d0a8641e400880bb20fe1c3483e4011800a41e4005831f0fde132c0329121224640ec35f93eb03c1001e00280a50192002c50d831f0fde0054043800700221a0433f868500fa0f943b680d900260f4c477924f002e08dc0ce854322425db481d401787ca002c0028a1b014a032400380110d0219fc342876d01b2004c061863f009e047c01e401383ea541c02784d10079004630c826b000a00540438011000e002c18f86190eda024464488990602556c11b81f5097e0e7c2768119063a03bc102903b1e360fcc6ee804b297d0046003800b013e1db4644889903ea0d62003c619001600141fa8007013e226425f8359001f03cc2764007800a0fd400a80870c32003c1e18007053e5fac06c400f8c32002c37989dd04d61db418e40078d121a1c00280a5002a021c064800b143603bc1028e4b03fa2462002c0150032005c1178005007213a40208023044a001c01780250222003c4098013002100960158015002e08bc00280390046001c0468629005e07f40208025031216ac2d4859d14f61c02012c015000e00640158017045e001401c8023011a034406482050a82009a003c0190046089400a8017045e001401c80d10c4e083c035869d004a001c0238f1d1c9e17243ca8072800f00ac11680070b921e5404b89891cbe394c628827c804b006400b822f0d3a005403580230056001401c80d1064644bc7918205012e00d402980508047005c0058023041e0094101822c804b006400b822f0046083c34e8015000a00e42708e4f2be20812011c0150032005c1178005007213a4068802f03fa008c01280571ad600dc3ee80fa806f00ac18e812c804708142a080c6802f0064011802b01a2))) (q (q (ReplayFast.packedGroup 5 0x1b43498141026641bc3c386df03e202c2002c013002a02e429d86030056003405a800501b216ec3c59639128e24f4bc3822f000e1d1c3d6921b0d26003a003c013001a060c05a802b0172001406c85bb0a76180cb1c8947127a5e1c117800100da1f741188617015239f44f08a0502ce482c1b340058002602c0364003802602d4015800100da001437686f3000e036405c85bb0042089429d86032c72251c49e801b0032000c00682b7039d006e3a3889928d6278200cc013017200ac29d8603000e0364b1c8947127a00040368021044a1f7405a80050de61bb44178019015239f44f088990eb5006618d81a2800f00040368003002a00340c185c900aa1044ad24005800600340008b1300d9000e00a80b9001a000403680050b1203fc043810b020a00ac36f850d0306001c0fe80190f2a0154001855f01161ff40c982148033004c29d8603005603640109639044a2524012896b0d261cc2003c0130c064ba42dc8949053a25ac112925301e20362002c00d000201b407f8015017202d400c801b000a00d428b85f1000e172402a40078026180c01580d900421e2c112921b0e8e055a002c00100da003400a80b9016a0014a298006803716b40e4883c800f004c01580d90b7614ec3019639128e24f4bc3822f000e003a002c013005600040368225000a008200cc01301fe00ac2f985f70fba145c11280350042023c0c18054802b0034000808500d90036102800d016a005408183b1002f004c05c860300564ba44a388f90b7214ec22e85ab0132092c06c82d7045e1a7405b4015802602e429d802b08ba16ac04c817f000201b427c824b01b20b5c11780152cca514c05486df0aae16cc50c8246802b004c05c853b044a2e5403482cd0d3a0182006c01301320004036802b017214ec02f8205001a0894b3298c101520284723894312365b240788102801b004c000806d0f2a1fa405c8603005602d431487ef002e02841f6801925d2250c48d96c9020600344f084050152156c0ac8181030a00540418eae802b00a400f80f5098a0a2406290910bf90036009800100da1fa431497cb006202a400a800d036203d42628923086e009c2fe82451d49006601587ef0b92000403687e90c520b340cb81a10432061400c97cb0062005405791f1005900664f08041014e367c6ed822f13021efc19040178026000403687950fd218a4207964f16de1b7c081980d059a065c0d0815b030a09ec0ba8a410086096401f400f83fa0ea40204007802600ac29d860301b258e44a3893d004208943c585bb0d2605a40ce91130f5a039c3a389e1062a07d4160865312da0d643b740018026) (ReplayFast.packedGroup 3 0x81400b400d800e017a004c00100da000c3d0862902b202a400495110449002600980b90b66001414e808705ae038a003d283000500160018011000600040368415000a0894998805c800b004c0158021038202e4001800502060764000806d00065bf42fb86f9020200e400b851e800b004c27c820506e200cc004400380260034000806d0c5200ac05c853b002a000c002822500421e5400780071c8e02a40c18158801f004c0028003000201b4015822500421e5408180b9301a1b7cb2780b0800f004c36d810301722514489826f086a25244b5800100da00ac010808f000e08740c4802f028e2bea003c0130002)) (q (ReplayFast.packedGroup 1 0x1c04c8005017200ac001800100da002402e8013030e180ca2982250db6076416b8371045e038cb16400980061b7c006800f030e0022007c0070762) (ReplayFast.packedGroup 0 0x98003005602e4002800701320004081820501626034125800a8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41049 : (runProg 6 (evenMask 217) (s41049,get4 s41049 0) p41049).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [40, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 57] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6704 := (m.poolC false [54, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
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
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h32 h56 h76 h78 h81 h88 h92 h93 h112 h118 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u80 := (R u16 Z777 16)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s41049 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3184,Z7264,(R u1 Z3 1)⟩,⟨Z927,(R (R Z4352 u22 22) u112 112),Z927,Z927⟩,⟨Z1605,(R Z5268 u32 32),Z1605,Z1605⟩,⟨(R u45 Z2330 45),(R Z6336 u118 118),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u76 Z176 76),Z3373,Z7477,(R u76 Z176 76)⟩,⟨(R Z1068 u29 29),Z4782,(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨Z1858,Z5415,Z1858,Z1858⟩,⟨(R u113 Z2603 113),(R (R Z6556 u92 92) u118 118),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z336,Z3637,(R (R Z7650 u88 88) u92 92),Z336⟩,⟨Z1258,(R Z5086 u78 78),Z1258,Z1258⟩,⟨Z2020,(R Z5646 u112 112),Z2020,Z2020⟩,⟨(R Z2837 u120 120),Z6787,(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),Z3861,(R (R Z7755 u92 92) u118 118),(R u107 (R u76 Z542 76) 107)⟩,⟨Z1386,(R (R Z5178 u78 78) u112 112),Z1386,Z1386⟩,⟨(R u43 Z2210 43),Z5954,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2995,(R Z6996 u92 92),Z2995,Z2995⟩⟩⟩,⟨⟨⟨Z35,Z3235,(R Z7401 u92 92),Z35⟩,⟨Z971,(R Z4564 u32 32),Z971,Z971⟩,⟨(R (R Z1673 u88 88) u92 92),Z5289,(R (R Z1673 u88 88) u92 92),(R (R Z1673 u88 88) u92 92)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6392,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3463,(R Z7512 u92 92),(R u65 Z221 65)⟩,⟨(R (R Z1144 u88 88) u118 118),(R Z4833 u112 112),(R (R Z1144 u88 88) u118 118),(R (R Z1144 u88 88) u118 118)⟩,⟨Z1880,(R (R Z5472 u22 22) u32 32),Z1880,Z1880⟩,⟨Z2652,Z6599,Z2652,Z2652⟩⟩,⟨⟨(R u16 Z355 16),Z3684,(R (R Z7674 u88 88) u118 118),(R u16 Z355 16)⟩,⟨Z1308,(R (R Z5105 u32 32) u78 78),Z1308,Z1308⟩,⟨Z2049,(R Z5701 u112 112),Z2049,Z2049⟩,⟨(R u56 Z2855 56),(R Z6827 u88 88),(R u56 Z2855 56),(R u56 Z2855 56)⟩⟩,⟨⟨(R (R (R u76 Z617 76) u80 80) u92 92),Z3885,Z7781,(R (R (R u76 Z617 76) u80 80) u92 92)⟩,⟨(R (R Z1439 u12 12) u32 32),Z5201,(R (R Z1439 u12 12) u32 32),(R (R Z1439 u12 12) u32 32)⟩,⟨(R u107 Z2234 107),Z6020,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3044 107),Z7036,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3265,(R Z7431 u88 88),(R u65 Z68 65)⟩,⟨Z994,(R Z4704 u112 112),Z994,Z994⟩,⟨Z1768,Z5311,Z1768,Z1768⟩,⟨(R u113 Z2507 113),(R (R Z6456 u88 88) u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z272 u22 22),Z3519,Z7558,(R Z272 u22 22)⟩,⟨Z1160,(R Z4884 u112 112),Z1160,Z1160⟩,⟨(R u109 Z1925 109),Z5526,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2688 49),(R Z6674 u118 118),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z376,Z3756,(R Z7694 u92 92),Z376⟩,⟨Z1324,(R (R Z5128 u32 32) u78 78),Z1324,Z1324⟩,⟨Z2067,(R (R Z5774 u32 32) u112 112),Z2067,Z2067⟩,⟨(R u113 Z2928 113),Z6862,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z724,(R (R Z4149 u32 32) u78 78),Z7822,Z724⟩,⟨(R u93 Z1513 93),(R Z5220 u22 22),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u107 Z2271 107),Z6116,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3090,(R Z7169 u118 118),Z3090,Z3090⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3313 u112 112),(R (R Z7449 u92 92) u118 118),(R u65 Z127 65)⟩,⟨Z1011,(R (R Z4763 u78 78) u112 112),Z1011,Z1011⟩,⟨(R u43 Z1792 43),(R Z5373 u32 32),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2530 49),(R Z6492 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z309,Z3578,(R Z7629 u118 118),Z309⟩,⟨Z1190,(R Z5066 u78 78),Z1190,Z1190⟩,⟨Z1973,(R Z5579 u112 112),Z1973,Z1973⟩,⟨(R u56 Z2792 56),Z6713,(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R u65 Z446 65),Z3820,(R Z7727 u118 118),(R u65 Z446 65)⟩,⟨(R Z1355 u92 92),(R (R Z5156 u32 32) u78 78),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5818 u112 112),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2976,(R Z6913 u118 118),Z2976,Z2976⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4204,Z7847,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1554 93),Z5239,(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u109 Z2314 109),Z6198,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 Z3139 109),(R Z7235 u88 88),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3197,Z7281,(R u1 Z11 1)⟩,⟨(R Z933 u81 81),(R Z4384 u32 32),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u93 Z1610 93),(R (R Z5272 u32 32) u112 112),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u45 Z2334 45),Z6346,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u76 Z181 76),Z3385,(R Z7484 u118 118),(R u76 Z181 76)⟩,⟨(R u93 Z1076 93),(R Z4799 u22 22),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1863,(R Z5419 u22 22),Z1863,Z1863⟩,⟨(R u113 Z2613 113),(R Z6568 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z343,Z3653,(R Z7655 u88 88),Z343⟩,⟨(R Z1279 u29 29),(R (R Z5090 u22 22) u78 78),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2026,(R Z5665 u32 32),Z2026,Z2026⟩,⟨(R u56 Z2842 56),(R Z6796 u92 92),(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨(R u107 Z551 107),Z3868,(R (R Z7759 u92 92) u118 118),(R u107 Z551 107)⟩,⟨(R Z1407 u92 92),(R (R Z5184 u78 78) u112 112),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2216 43),Z5978,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u43 Z3005 43),Z7003,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3239,Z7409,(R u1 Z40 1)⟩,⟨Z981,(R (R Z4572 u32 32) u112 112),Z981,Z981⟩,⟨(R (R (R Z1677 u80 80) u88 88) u92 92),(R Z5293 u112 112),(R (R (R Z1677 u80 80) u88 88) u92 92),(R (R (R Z1677 u80 80) u88 88) u92 92)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6404 u88 88),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u65 Z231 65),Z3488,(R Z7526 u92 92),(R u65 Z231 65)⟩,⟨Z1148,(R Z4859 u32 32),Z1148,Z1148⟩,⟨Z1884,(R (R Z5483 u22 22) u112 112),Z1884,Z1884⟩,⟨Z2668,Z6620,Z2668,Z2668⟩⟩,⟨⟨Z359,Z3708,(R (R Z7678 u88 88) u118 118),Z359⟩,⟨Z1312,(R (R Z5110 u78 78) u112 112),Z1312,Z1312⟩,⟨Z2053,(R (R Z5756 u32 32) u112 112),Z2053,Z2053⟩,⟨(R u56 Z2860 56),Z6837,(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨(R u109 Z657 109),Z3996,Z7786,(R u109 Z657 109)⟩,⟨(R u93 Z1496 93),Z5206,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u107 Z2238 107),(R Z6054 u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3063,Z7102,Z3063,Z3063⟩⟩⟩,⟨⟨⟨Z87,Z3270,Z7435,Z87⟩,⟨Z998,Z4732,Z998,Z998⟩,⟨Z1772,(R (R Z5322 u22 22) u112 112),Z1772,Z1772⟩,⟨(R u113 Z2512 113),(R Z6466 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z283,Z3540,(R Z7569 u88 88),Z283⟩,⟨Z1166,(R Z4897 u112 112),Z1166,Z1166⟩,⟨Z1939,(R Z5543 u32 32),Z1939,Z1939⟩,⟨(R u113 Z2718 113),Z6682,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z392,Z3761,Z7702,Z392⟩,⟨Z1333,(R Z5132 u78 78),Z1333,Z1333⟩,⟨Z2079,(R (R Z5780 u32 32) u112 112),Z2079,Z2079⟩,⟨Z2949,Z6871,Z2949,Z2949⟩⟩,⟨⟨Z767,(R Z4160 u78 78),(R Z7827 u118 118),Z767⟩,⟨(R u93 Z1517 93),(R Z5225 u32 32),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u107 (R u76 Z2278 76) 107),Z6136,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨(R Z3100 u92 92),Z7196,(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩⟩,⟨⟨⟨Z141,Z3318,Z7455,Z141⟩,⟨Z1031,Z4768,Z1031,Z1031⟩,⟨(R u107 Z1819 107),(R (R Z5377 u32 32) u112 112),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2551 113),Z6526,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z321,Z3585,(R Z7637 u88 88),Z321⟩,⟨Z1194,(R Z5071 u78 78),Z1194,Z1194⟩,⟨Z1984,(R Z5608 u32 32),Z1984,Z1984⟩,⟨Z2807,Z6725,Z2807,Z2807⟩⟩,⟨⟨Z478,Z3828,Z7732,Z478⟩,⟨Z1361,(R Z5162 u78 78),Z1361,Z1361⟩,⟨Z2177,(R Z5831 u112 112),Z2177,Z2177⟩,⟨Z2983,Z6941,Z2983,Z2983⟩⟩,⟨⟨Z883,(R Z4216 u32 32),Z7852,Z883⟩,⟨Z1563,Z5244,Z1563,Z1563⟩,⟨(R u109 Z2318 109),Z6296,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7239,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3206 u118 118),Z7286,(R u65 Z23 65)⟩,⟨Z954,Z4420,Z954,Z954⟩,⟨(R u93 Z1614 93),Z5278,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u45 Z2338 45),(R Z6364 u92 92),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u76 Z185 76),Z3412,Z7500,(R u76 Z185 76)⟩,⟨(R u93 Z1083 93),(R Z4804 u22 22),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1869,(R (R Z5438 u22 22) u112 112),Z1869,Z1869⟩,⟨Z2626,(R Z6585 u118 118),Z2626,Z2626⟩⟩,⟨⟨Z347,Z3671,(R Z7661 u88 88),Z347⟩,⟨Z1284,(R (R Z5095 u22 22) u78 78),Z1284,Z1284⟩,⟨Z2035,(R Z5670 u32 32),Z2035,Z2035⟩,⟨(R u56 Z2846 56),(R Z6802 u118 118),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u107 Z558 107),Z3876,(R (R Z7764 u92 92) u118 118),(R u107 Z558 107)⟩,⟨(R Z1411 u92 92),(R Z5192 u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2225 43),Z5994,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u43 Z3018 43),Z7008,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3248,Z7421,(R u1 Z44 1)⟩,⟨(R Z985 u81 81),(R Z4604 u112 112),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5298 u112 112),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2490 49),Z6418,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3495,(R Z7535 u118 118),(R u65 Z239 65)⟩,⟨Z1152,(R (R Z4863 u32 32) u112 112),Z1152,Z1152⟩,⟨Z1888,(R (R Z5501 u22 22) u112 112),Z1888,Z1888⟩,⟨(R Z2675 u120 120),(R Z6640 u118 118),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R u16 Z364 16),Z3715,(R (R Z7682 u88 88) u118 118),(R u16 Z364 16)⟩,⟨Z1316,(R Z5115 u78 78),Z1316,Z1316⟩,⟨(R u56 Z2057 56),(R (R Z5763 u32 32) u112 112),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u56 Z2865 56),(R (R Z6844 u92 92) u118 118),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4031 u112 112),(R Z7792 u118 118),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1501 93),(R Z5210 u22 22),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨Z2242,Z6068,Z2242,Z2242⟩,⟨Z3075,Z7126,Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u56 Z3278 56),Z7439,(R u1 Z100 1)⟩,⟨Z1002,(R Z4754 u78 78),Z1002,Z1002⟩,⟨Z1776,Z5333,Z1776,Z1776⟩,⟨(R u113 Z2518 113),(R Z6476 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z292,Z3547,Z7587,Z292⟩,⟨Z1172,(R Z5057 u78 78),Z1172,Z1172⟩,⟨Z1959,(R Z5548 u32 32),Z1959,Z1959⟩,⟨(R Z2731 u118 118),(R Z6692 u118 118),(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z3767,Z7711,(R (R Z403 u80 80) u88 88)⟩,⟨Z1341,(R Z5137 u78 78),Z1341,Z1341⟩,⟨(R (R Z2099 u112 112) u120 120),(R Z5787 u32 32),(R (R Z2099 u112 112) u120 120),(R (R Z2099 u112 112) u120 120)⟩,⟨Z2961,(R Z6889 u88 88),Z2961,Z2961⟩⟩,⟨⟨(R Z775 u80 80),(R (R Z4171 u78 78) u112 112),Z7834,(R Z775 u80 80)⟩,⟨(R (R (R Z1540 u22 22) u29 29) u32 32),Z5229,(R (R (R Z1540 u22 22) u29 29) u32 32),(R (R (R Z1540 u22 22) u29 29) u32 32)⟩,⟨(R u45 Z2301 45),(R Z6154 u118 118),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3104 u92 92),Z7214,(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩⟩,⟨⟨⟨Z164,Z3328,Z7459,Z164⟩,⟨(R Z1039 u92 92),Z4772,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1833,(R Z5385 u112 112),Z1833,Z1833⟩,⟨(R u113 Z2558 113),(R Z6534 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z328,Z3602,(R Z7641 u88 88),Z328⟩,⟨(R Z1198 u88 88),(R Z5075 u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z1992 u118 118),(R Z5615 u32 32),(R Z1992 u118 118),(R Z1992 u118 118)⟩,⟨Z2829,Z6742,Z2829,Z2829⟩⟩,⟨⟨(R u76 Z488 76),Z3835,(R (R Z7737 u92 92) u118 118),(R u76 Z488 76)⟩,⟨Z1366,(R (R Z5167 u78 78) u112 112),Z1366,Z1366⟩,⟨Z2195,(R Z5855 u112 112),Z2195,Z2195⟩,⟨Z2987,(R (R Z6972 u88 88) u92 92),Z2987,Z2987⟩⟩,⟨⟨Z907,Z4232,Z907,Z907⟩,⟨Z1591,Z5249,Z1591,Z1591⟩,⟨(R u109 Z2322 109),Z6308,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3167,(R Z7251 u92 92),Z3167,Z3167⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3210 u118 118),Z7291,(R u65 Z28 65)⟩,⟨Z960,Z4484,Z960,Z960⟩,⟨Z1618,Z5283,Z1618,Z1618⟩,⟨(R u109 Z2363 109),Z6380,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z194,Z3452,(R Z7507 u88 88),Z194⟩,⟨Z1129,Z4814,Z1129,Z1129⟩,⟨Z1875,(R (R Z5466 u22 22) u32 32),Z1875,Z1875⟩,⟨(R u56 Z2645 56),Z6590,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z351,Z3677,(R (R Z7669 u88 88) u118 118),Z351⟩,⟨(R u93 Z1293 93),(R (R Z5100 u22 22) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2044,(R Z5688 u112 112),Z2044,Z2044⟩,⟨(R u56 Z2851 56),(R Z6820 u88 88),(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z3881,(R Z7772 u118 118),(R (R u76 Z613 76) u80 80)⟩,⟨Z1428,Z5196,Z1428,Z1428⟩,⟨(R u107 Z2229 107),Z6008,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3035 107),Z7026,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3261,(R Z7427 u88 88),(R u65 Z64 65)⟩,⟨Z990,(R Z4656 u112 112),Z990,Z990⟩,⟨Z1743,(R Z5304 u112 112),Z1743,Z1743⟩,⟨(R u49 Z2497 49),(R Z6434 u118 118),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R Z268 u22 22),Z3501,Z7545,(R Z268 u22 22)⟩,⟨Z1156,Z4868,Z1156,Z1156⟩,⟨(R u45 Z1904 45),Z5509,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R Z2679 u120 120),(R Z6658 u118 118),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z369,Z3721,(R Z7687 u88 88),Z369⟩,⟨Z1320,(R (R Z5122 u78 78) u112 112),Z1320,Z1320⟩,⟨(R u56 Z2061 56),(R (R Z5769 u32 32) u112 112),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u49 Z2902 49),(R Z6852 u118 118),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u16 Z683 16),(R (R Z4132 u22 22) u78 78),Z7807,(R u16 Z683 16)⟩,⟨(R u93 Z1506 93),(R Z5215 u22 22),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u43 Z2247 43),(R Z6088 u118 118),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3079,(R Z7136 u92 92),Z3079,Z3079⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3297,Z7443,(R u65 Z117 65)⟩,⟨Z1006,(R Z4759 u78 78),Z1006,Z1006⟩,⟨Z1781,(R Z5347 u112 112),Z1781,Z1781⟩,⟨(R u49 Z2526 49),(R Z6484 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3557,Z7603,(R Z298 u78 78)⟩,⟨Z1186,(R Z5061 u78 78),Z1186,Z1186⟩,⟨Z1966,(R Z5561 u112 112),Z1966,Z1966⟩,⟨(R u56 Z2746 56),Z6704,(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨(R u1 Z414 1),Z3813,Z7722,(R u1 Z414 1)⟩,⟨Z1351,(R (R Z5151 u32 32) u78 78),Z1351,Z1351⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5797 u112 112),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2968,Z6903,Z2968,Z2968⟩⟩,⟨⟨(R u16 Z786 16),(R Z4188 u78 78),Z7841,(R u16 Z786 16)⟩,⟨(R u93 Z1547 93),Z5234,(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u45 Z2310 45),Z6174,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u45 Z3117 45),(R Z7229 u88 88),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3353,Z7468,(R u76 Z172 76)⟩,⟨(R (R Z1063 u22 22) u29 29),Z4777,(R (R Z1063 u22 22) u29 29),(R (R Z1063 u22 22) u29 29)⟩,⟨Z1849,(R Z5403 u112 112),Z1849,Z1849⟩,⟨(R u49 Z2588 49),(R Z6548 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z332,Z3620,(R (R Z7646 u88 88) u92 92),Z332⟩,⟨(R u56 Z1211 56),(R Z5081 u78 78),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z1996,(R Z5633 u112 112),Z1996,Z1996⟩,⟨Z2833,(R Z6781 u88 88),Z2833,Z2833⟩⟩,⟨⟨(R u76 Z501 76),Z3854,(R Z7743 u92 92),(R u76 Z501 76)⟩,⟨Z1381,(R (R Z5173 u78 78) u112 112),Z1381,Z1381⟩,⟨Z2202,Z5862,Z2202,Z2202⟩,⟨Z2991,(R Z6982 u92 92),Z2991,Z2991⟩⟩,⟨⟨Z922,Z4252,Z922,Z922⟩,⟨(R u93 Z1600 93),(R Z5253 u112 112),(R u93 Z1600 93),(R u93 Z1600 93)⟩,⟨(R u109 Z2326 109),Z6316,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3179,Z7259,Z3179,Z3179⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3185,Z7277,(R u1 Z4 1)⟩,⟨(R Z930 u81 81),(R Z4364 u22 22),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1607,(R Z5269 u32 32),Z1607,Z1607⟩,⟨(R u45 Z2331 45),Z6340,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u76 Z178 76),Z3375,Z7478,(R u76 Z178 76)⟩,⟨(R u93 Z1070 93),Z4783,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1859,Z5416,Z1859,Z1859⟩,⟨(R u113 Z2604 113),(R Z6560 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z340,Z3639,(R (R Z7651 u88 88) u92 92),Z340⟩,⟨(R Z1275 u29 29),(R Z5087 u78 78),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨Z2021,Z5652,Z2021,Z2021⟩,⟨(R Z2838 u120 120),Z6788,(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),Z3862,(R Z7756 u92 92),(R u107 (R u76 Z545 76) 107)⟩,⟨Z1397,(R Z5180 u78 78),Z1397,Z1397⟩,⟨(R u43 Z2212 43),Z5960,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2996,(R Z6999 u92 92),Z2996,Z2996⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3236,Z7402,(R u1 Z36 1)⟩,⟨Z972,(R Z4568 u32 32),Z972,Z972⟩,⟨(R (R Z1674 u80 80) u92 92),Z5290,(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6394,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u65 Z225 65),Z3464,(R Z7522 u92 92),(R u65 Z225 65)⟩,⟨(R (R Z1145 u88 88) u118 118),(R Z4839 u32 32),(R (R Z1145 u88 88) u118 118),(R (R Z1145 u88 88) u118 118)⟩,⟨Z1881,(R Z5474 u22 22),Z1881,Z1881⟩,⟨Z2662,Z6600,Z2662,Z2662⟩⟩,⟨⟨Z356,Z3686,(R Z7675 u88 88),Z356⟩,⟨Z1309,(R Z5106 u78 78),Z1309,Z1309⟩,⟨Z2050,(R Z5753 u32 32),Z2050,Z2050⟩,⟨(R u56 Z2856 56),(R Z6828 u88 88),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z618,Z3886,Z7782,Z618⟩,⟨(R u93 Z1493 93),Z5202,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u107 Z2235 107),Z6022,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u107 Z3045 107),Z7071,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u56 Z3266 56),(R Z7432 u88 88),(R u65 Z69 65)⟩,⟨Z995,(R Z4708 u112 112),Z995,Z995⟩,⟨Z1769,Z5312,Z1769,Z1769⟩,⟨(R u113 Z2508 113),(R Z6458 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z273 u22 22),Z3521,Z7560,(R Z273 u22 22)⟩,⟨Z1161,(R Z4889 u112 112),Z1161,Z1161⟩,⟨(R u109 Z1930 109),(R Z5527 u112 112),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2692 49),(R Z6676 u118 118),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z380,Z3758,(R Z7695 u92 92),Z380⟩,⟨Z1325,(R Z5129 u78 78),Z1325,Z1325⟩,⟨(R u56 Z2068 56),(R Z5776 u32 32),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u113 Z2934 113),Z6863,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 Z732 16),(R (R Z4151 u32 32) u78 78),(R Z7823 u118 118),(R u16 Z732 16)⟩,⟨(R u93 Z1514 93),(R Z5221 u22 22),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u107 (R u76 Z2272 76) 107),Z6118,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨Z3092,Z7191,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z3314 u112 112) u120 120),(R Z7450 u92 92),(R u65 Z128 65)⟩,⟨Z1018,(R Z4765 u78 78),Z1018,Z1018⟩,⟨(R u43 Z1793 43),(R Z5374 u32 32),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2531 49),(R Z6494 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z310,Z3579,Z7632,Z310⟩,⟨Z1191,(R Z5067 u78 78),Z1191,Z1191⟩,⟨Z1976,(R Z5580 u112 112),Z1976,Z1976⟩,⟨(R u56 Z2795 56),(R Z6719 u88 88),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u65 Z449 65),Z3823,(R Z7728 u118 118),(R u65 Z449 65)⟩,⟨(R Z1356 u92 92),(R Z5158 u78 78),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2155,(R Z5823 u112 112),Z2155,Z2155⟩,⟨Z2978,Z6916,Z2978,Z2978⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4208,Z7848,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1556,Z5240,Z1556,Z1556⟩,⟨(R u109 Z2315 109),Z6214,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7236 u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3200,(R Z7283 u118 118),(R u65 Z19 65)⟩,⟨(R Z934 u81 81),Z4392,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u93 Z1611 93),(R Z5274 u32 32),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u45 Z2335 45),Z6348,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u76 Z182 76),Z3386,(R Z7485 u118 118),(R u76 Z182 76)⟩,⟨(R u93 Z1077 93),(R Z4800 u22 22),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1864,(R (R Z5421 u22 22) u32 32),Z1864,Z1864⟩,⟨(R u113 Z2614 113),Z6574,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z344,Z3654,(R (R Z7656 u88 88) u118 118),Z344⟩,⟨(R Z1280 u29 29),(R (R (R Z5092 u22 22) u32 32) u78 78),(R Z1280 u29 29),(R Z1280 u29 29)⟩,⟨Z2028,(R Z5666 u32 32),Z2028,Z2028⟩,⟨(R u56 Z2843 56),Z6797,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u107 Z554 107),Z3873,(R Z7760 u92 92),(R u107 Z554 107)⟩,⟨(R Z1408 u92 92),(R (R Z5185 u78 78) u112 112),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2222 43),(R Z5982 u88 88),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u43 Z3009 43),Z7004,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3242,Z7410,(R u1 Z41 1)⟩,⟨Z982,(R Z4580 u32 32),Z982,Z982⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5295,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6406,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3489,(R Z7529 u92 92),(R u65 Z232 65)⟩,⟨Z1149,(R Z4860 u32 32),Z1149,Z1149⟩,⟨Z1885,(R (R Z5489 u22 22) u112 112),Z1885,Z1885⟩,⟨Z2669,Z6630,Z2669,Z2669⟩⟩,⟨⟨Z360,Z3710,(R Z7679 u88 88),Z360⟩,⟨Z1313,(R Z5112 u78 78),Z1313,Z1313⟩,⟨Z2054,(R Z5758 u32 32),Z2054,Z2054⟩,⟨(R u56 Z2861 56),(R Z6839 u92 92),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨(R u109 Z659 109),Z3997,(R Z7787 u118 118),(R u109 Z659 109)⟩,⟨(R u93 Z1497 93),Z5207,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u107 Z2239 107),(R Z6056 u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3067,(R Z7109 u88 88),Z3067,Z3067⟩⟩⟩,⟨⟨⟨Z88,(R u56 Z3272 56),Z7436,Z88⟩,⟨Z999,(R Z4751 u78 78),Z999,Z999⟩,⟨Z1773,(R Z5324 u22 22),Z1773,Z1773⟩,⟨(R u113 Z2513 113),(R Z6470 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z285,Z3543,(R Z7577 u88 88),Z285⟩,⟨Z1167,Z4901,Z1167,Z1167⟩,⟨Z1943,(R Z5544 u32 32),Z1943,Z1943⟩,⟨(R u113 Z2719 113),Z6684,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3762,Z7703,(R (R Z400 u80 80) u88 88)⟩,⟨Z1338,(R (R Z5133 u78 78) u112 112),Z1338,Z1338⟩,⟨Z2082,(R (R Z5781 u32 32) u112 112),Z2082,Z2082⟩,⟨Z2953,Z6872,Z2953,Z2953⟩⟩,⟨⟨(R Z772 u80 80),(R Z4164 u78 78),(R Z7829 u118 118),(R Z772 u80 80)⟩,⟨(R u93 Z1518 93),Z5226,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u45 Z2298 45),Z6140,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3101 u92 92),Z7200,(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩⟩,⟨⟨⟨Z160,Z3320,Z7456,Z160⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z4769 u22 22),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u107 Z1827 107),(R Z5379 u32 32),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2552 113),Z6528,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z323,Z3598,(R Z7638 u88 88),Z323⟩,⟨(R Z1195 u88 88),(R Z5072 u78 78),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1987,(R Z5610 u32 32),Z1987,Z1987⟩,⟨Z2813,Z6730,Z2813,Z2813⟩⟩,⟨⟨(R Z480 u12 12),Z3829,(R Z7733 u92 92),(R Z480 u12 12)⟩,⟨Z1362,(R Z5163 u78 78),Z1362,Z1362⟩,⟨Z2178,(R Z5838 u112 112),Z2178,Z2178⟩,⟨Z2984,Z6944,Z2984,Z2984⟩⟩,⟨⟨(R Z904 u22 22),Z4220,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1572,Z5245,Z1572,Z1572⟩,⟨(R u109 Z2319 109),Z6298,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7246,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3207,(R Z7287 u118 118),(R u65 Z24 65)⟩,⟨Z957,(R Z4432 u32 32),Z957,Z957⟩,⟨Z1615,Z5279,Z1615,Z1615⟩,⟨(R u45 Z2339 45),Z6366,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z186,Z3415,(R (R Z7502 u88 88) u92 92),Z186⟩,⟨(R Z1091 u81 81),(R Z4805 u22 22),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1870,(R (R Z5444 u22 22) u32 32),Z1870,Z1870⟩,⟨Z2628,(R Z6586 u118 118),Z2628,Z2628⟩⟩,⟨⟨Z348,Z3672,(R Z7666 u88 88),Z348⟩,⟨(R u93 Z1286 93),(R (R Z5096 u22 22) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2038,(R Z5671 u32 32),Z2038,Z2038⟩,⟨(R u56 Z2847 56),Z6805,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u76 Z593 76),Z3877,(R (R Z7765 u92 92) u118 118),(R u76 Z593 76)⟩,⟨Z1415,(R Z5193 u22 22),Z1415,Z1415⟩,⟨(R u107 Z2226 107),Z5996,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 Z3028 107),Z7021,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3255,(R Z7423 u88 88),(R u1 Z45 1)⟩,⟨(R Z986 u81 81),(R Z4632 u112 112),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5300,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2492 49),Z6422,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z244,Z3496,Z7536,Z244⟩,⟨Z1153,(R Z4865 u32 32),Z1153,Z1153⟩,⟨Z1889,(R (R Z5502 u22 22) u112 112),Z1889,Z1889⟩,⟨(R Z2676 u120 120),Z6646,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z365,Z3716,(R (R Z7683 u88 88) u118 118),Z365⟩,⟨Z1317,(R (R Z5117 u32 32) u78 78),Z1317,Z1317⟩,⟨Z2058,(R Z5766 u32 32),Z2058,Z2058⟩,⟨(R u56 Z2866 56),(R Z6847 u92 92),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨(R u16 Z673 16),(R Z4032 u112 112),(R Z7793 u118 118),(R u16 Z673 16)⟩,⟨(R u93 Z1503 93),(R (R Z5212 u22 22) u32 32),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u43 Z2243 43),Z6074,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3076,(R Z7131 u92 92),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u56 Z3281 56),(R Z7440 u118 118),(R u1 Z104 1)⟩,⟨Z1003,(R Z4755 u78 78),Z1003,Z1003⟩,⟨Z1778,(R Z5335 u112 112),Z1778,Z1778⟩,⟨(R u113 (R Z2521 u81 81) 113),(R (R Z6478 u88 88) u118 118),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3550,(R Z7595 u92 92),(R Z294 u78 78)⟩,⟨Z1173,(R (R Z5058 u22 22) u78 78),Z1173,Z1173⟩,⟨Z1962,(R Z5549 u32 32),Z1962,Z1962⟩,⟨(R u56 Z2736 56),(R Z6694 u118 118),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3769,Z7716,(R (R Z404 u80 80) u88 88)⟩,⟨Z1342,(R (R Z5148 u32 32) u78 78),Z1342,Z1342⟩,⟨(R (R Z2100 u112 112) u120 120),(R Z5788 u32 32),(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,⟨Z2962,(R Z6891 u92 92),Z2962,Z2962⟩⟩,⟨⟨Z776,(R (R Z4172 u78 78) u112 112),Z7836,Z776⟩,⟨(R (R (R Z1541 u22 22) u29 29) u32 32),(R Z5230 u112 112),(R (R (R Z1541 u22 22) u29 29) u32 32),(R (R (R Z1541 u22 22) u29 29) u32 32)⟩,⟨(R u45 Z2307 45),(R Z6156 u118 118),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3105,Z7226,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3337,Z7460,(R Z165 u12 12)⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z4774 u32 32),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1837,(R Z5392 u112 112),Z1837,Z1837⟩,⟨(R Z2574 u118 118),(R Z6536 u92 92),(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨Z329,Z3603,(R Z7642 u88 88),Z329⟩,⟨(R Z1199 u88 88),(R (R Z5078 u32 32) u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z1993 u118 118),(R Z5616 u32 32),(R Z1993 u118 118),(R Z1993 u118 118)⟩,⟨Z2830,Z6747,Z2830,Z2830⟩⟩,⟨⟨(R u76 Z489 76),Z3842,(R Z7738 u92 92),(R u76 Z489 76)⟩,⟨Z1367,(R Z5169 u78 78),Z1367,Z1367⟩,⟨Z2197,(R Z5856 u112 112),Z2197,Z2197⟩,⟨Z2988,(R Z6973 u88 88),Z2988,Z2988⟩⟩,⟨⟨(R Z908 u22 22),(R Z4236 u112 112),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1592,Z5250,Z1592,Z1592⟩,⟨(R u109 Z2323 109),(R Z6310 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3173,(R Z7252 u92 92),Z3173,Z3173⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3211,Z7292,(R u65 Z30 65)⟩,⟨Z967,(R Z4496 u112 112),Z967,Z967⟩,⟨Z1623,Z5284,Z1623,Z1623⟩,⟨(R (R Z2381 u78 78) u112 112),Z6384,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩⟩,⟨⟨(R u1 Z195 1),Z3458,(R (R Z7508 u88 88) u118 118),(R u1 Z195 1)⟩,⟨Z1138,(R Z4816 u32 32),Z1138,Z1138⟩,⟨Z1876,(R (R Z5467 u22 22) u32 32),Z1876,Z1876⟩,⟨(R u56 Z2646 56),Z6592,(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z352,Z3680,(R Z7670 u88 88),Z352⟩,⟨(R u93 Z1299 93),(R (R Z5101 u22 22) u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2046,(R Z5693 u112 112),Z2046,Z2046⟩,⟨(R u56 Z2852 56),(R Z6823 u88 88),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u92 92),Z3882,Z7773,(R (R (R u76 Z614 76) u80 80) u92 92)⟩,⟨(R (R Z1434 u12 12) u32 32),(R Z5198 u32 32),(R (R Z1434 u12 12) u32 32),(R (R Z1434 u12 12) u32 32)⟩,⟨(R u107 Z2230 107),Z6012,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3037 107),Z7030,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3262,(R Z7428 u88 88),(R u65 Z65 65)⟩,⟨Z991,(R Z4676 u112 112),Z991,Z991⟩,⟨Z1754,(R Z5305 u112 112),Z1754,Z1754⟩,⟨(R u49 Z2499 49),Z6442,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z269,Z3503,Z7552,Z269⟩,⟨Z1157,(R Z4871 u112 112),Z1157,Z1157⟩,⟨Z1913,(R Z5511 u32 32),Z1913,Z1913⟩,⟨(R Z2680 u120 120),(R Z6660 u118 118),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R u16 Z370 16),Z3722,(R Z7688 u92 92),(R u16 Z370 16)⟩,⟨Z1321,(R Z5124 u78 78),Z1321,Z1321⟩,⟨(R u56 Z2063 56),(R Z5771 u32 32),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨Z2916,Z6853,Z2916,Z2916⟩⟩,⟨⟨(R u16 Z685 16),(R Z4136 u78 78),Z7811,(R u16 Z685 16)⟩,⟨(R u93 Z1507 93),(R Z5216 u22 22),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u43 Z2248 43),Z6094,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3080,(R Z7141 u118 118),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3303,(R Z7444 u92 92),(R u65 Z118 65)⟩,⟨Z1007,(R Z4760 u78 78),Z1007,Z1007⟩,⟨Z1782,(R Z5353 u32 32),Z1782,Z1782⟩,⟨(R u49 Z2527 49),(R Z6486 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3564,Z7604,(R Z299 u78 78)⟩,⟨Z1187,(R (R Z5063 u32 32) u78 78),Z1187,Z1187⟩,⟨Z1967,(R Z5567 u112 112),Z1967,Z1967⟩,⟨(R u56 Z2748 56),Z6708,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u65 Z434 65),Z3814,(R Z7723 u118 118),(R u65 Z434 65)⟩,⟨Z1352,(R (R (R Z5152 u32 32) u78 78) u112 112),Z1352,Z1352⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5802 u112 112),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2971,Z6908,Z2971,Z2971⟩⟩,⟨⟨(R u16 Z792 16),Z4192,Z7842,(R u16 Z792 16)⟩,⟨(R u93 Z1549 93),Z5235,(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u45 Z2311 45),Z6182,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u45 Z3119 45),(R Z7232 u88 88),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨Z173,Z3357,Z7474,Z173⟩,⟨(R (R Z1064 u22 22) u29 29),Z4778,(R (R Z1064 u22 22) u29 29),(R (R Z1064 u22 22) u29 29)⟩,⟨Z1850,(R Z5409 u112 112),Z1850,Z1850⟩,⟨(R u49 Z2590 49),(R Z6549 u92 92),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z333,Z3632,(R (R Z7647 u88 88) u92 92),Z333⟩,⟨(R u56 Z1220 56),(R Z5082 u78 78),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2012,(R Z5638 u112 112),Z2012,Z2012⟩,⟨(R Z2834 u120 120),Z6782,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R Z510 u78 78),Z3858,(R Z7746 u92 92),(R Z510 u78 78)⟩,⟨Z1382,(R Z5175 u78 78),Z1382,Z1382⟩,⟨Z2203,(R Z5867 u112 112),Z2203,Z2203⟩,⟨Z2992,Z6987,Z2992,Z2992⟩⟩,⟨⟨Z923,(R Z4276 u32 32),Z923,Z923⟩,⟨(R u93 Z1601 93),Z5255,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u109 Z2327 109),Z6320,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3180,Z7260,Z3180,Z3180⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3188,Z7278,(R u1 Z8 1)⟩,⟨(R Z931 u81 81),Z4372,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1608,(R Z5270 u32 32),Z1608,Z1608⟩,⟨(R u45 Z2332 45),Z6342,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z179,Z3378,Z7481,Z179⟩,⟨Z1071,(R Z4789 u32 32),Z1071,Z1071⟩,⟨Z1861,Z5417,Z1861,Z1861⟩,⟨(R u113 Z2605 113),(R Z6562 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z341,Z3641,(R Z7653 u88 88),Z341⟩,⟨(R Z1276 u29 29),(R (R Z5088 u22 22) u78 78),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨Z2022,(R Z5663 u32 32),Z2022,Z2022⟩,⟨Z2839,Z6792,Z2839,Z2839⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z3863,(R Z7757 u92 92),(R u107 (R u76 Z547 76) 107)⟩,⟨Z1403,(R Z5181 u78 78),Z1403,Z1403⟩,⟨(R u43 Z2213 43),Z5972,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2997,(R Z7000 u92 92),Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3237,Z7405,(R u1 Z38 1)⟩,⟨Z979,(R (R Z4569 u32 32) u112 112),Z979,Z979⟩,⟨(R (R Z1675 u80 80) u88 88),Z5291,(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6396,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3465,(R Z7523 u92 92),(R u65 Z226 65)⟩,⟨(R Z1146 u118 118),(R Z4844 u112 112),(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z1882,(R (R Z5476 u22 22) u112 112),Z1882,Z1882⟩,⟨Z2663,Z6602,Z2663,Z2663⟩⟩,⟨⟨Z357,Z3688,(R Z7676 u88 88),Z357⟩,⟨Z1310,(R Z5108 u78 78),Z1310,Z1310⟩,⟨Z2051,(R Z5754 u32 32),Z2051,Z2051⟩,⟨(R u56 Z2858 56),(R Z6829 u92 92),(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨(R u45 Z622 45),(R Z3980 u78 78),(R Z7783 u118 118),(R u45 Z622 45)⟩,⟨(R u93 Z1494 93),(R Z5203 u112 112),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u107 Z2236 107),Z6024,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3047,Z7086,Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3267,(R Z7433 u88 88),(R u65 Z70 65)⟩,⟨Z996,Z4724,Z996,Z996⟩,⟨Z1770,(R (R Z5317 u22 22) u32 32),Z1770,Z1770⟩,⟨(R u113 Z2509 113),(R Z6460 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z276,Z3524,(R Z7563 u118 118),Z276⟩,⟨Z1164,(R Z4895 u112 112),Z1164,Z1164⟩,⟨(R u109 Z1931 109),Z5530,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2694 49),Z6678,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z383,Z3759,(R Z7696 u92 92),Z383⟩,⟨Z1326,(R Z5130 u78 78),Z1326,Z1326⟩,⟨(R u56 Z2069 56),(R Z5777 u32 32),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨Z2942,Z6869,Z2942,Z2942⟩⟩,⟨⟨Z750,(R (R Z4152 u32 32) u78 78),Z7824,Z750⟩,⟨(R u93 Z1515 93),Z5222,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u107 Z2276 107),(R Z6124 u88 88),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3095,(R Z7192 u92 92),Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3315 u112 112) u120 120),(R Z7451 u92 92),(R u65 Z130 65)⟩,⟨Z1019,(R Z4766 u78 78),Z1019,Z1019⟩,⟨(R u107 Z1815 107),(R Z5375 u32 32),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2532 49),Z6498,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z314,Z3581,(R (R Z7633 u88 88) u92 92),Z314⟩,⟨Z1192,(R (R Z5068 u78 78) u112 112),Z1192,Z1192⟩,⟨Z1980,Z5586,Z1980,Z1980⟩,⟨(R u56 Z2796 56),(R Z6721 u92 92),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z455,Z3826,(R Z7729 u118 118),Z455⟩,⟨(R Z1359 u92 92),(R Z5159 u78 78),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2175,(R Z5829 u112 112),Z2175,Z2175⟩,⟨Z2979,Z6935,Z2979,Z2979⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4213 u32 32),(R Z7850 u118 118),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1558,Z5241,Z1558,Z1558⟩,⟨(R u109 Z2316 109),(R Z6220 u118 118),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 Z3143 109),(R Z7237 u88 88),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3203,Z7284,(R u65 Z20 65)⟩,⟨Z936,(R Z4404 u112 112),Z936,Z936⟩,⟨(R u93 Z1612 93),(R Z5275 u32 32),(R u93 Z1612 93),(R u93 Z1612 93)⟩,⟨(R u45 Z2336 45),Z6350,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z183,Z3388,Z7488,Z183⟩,⟨Z1078,(R Z4801 u22 22),Z1078,Z1078⟩,⟨Z1866,(R (R Z5426 u22 22) u112 112),Z1866,Z1866⟩,⟨(R u113 Z2616 113),Z6582,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z345,Z3656,(R Z7657 u88 88),Z345⟩,⟨(R u93 Z1281 93),(R (R Z5093 u22 22) u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2032,(R (R Z5667 u32 32) u112 112),Z2032,Z2032⟩,⟨(R u56 Z2844 56),Z6800,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u107 Z556 107),Z3874,(R Z7762 u92 92),(R u107 Z556 107)⟩,⟨(R Z1409 u92 92),(R (R Z5186 u78 78) u112 112),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2223 43),(R Z5984 u88 88),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u43 Z3011 43),(R Z7005 u118 118),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3244,Z7412,(R u1 Z42 1)⟩,⟨(R Z983 u81 81),(R Z4584 u32 32),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5296,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u16 Z2453 16),(R Z6410 u92 92),(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨(R u65 Z233 65),Z3491,(R Z7530 u92 92),(R u65 Z233 65)⟩,⟨Z1150,(R Z4861 u32 32),Z1150,Z1150⟩,⟨Z1886,(R (R Z5494 u22 22) u112 112),Z1886,Z1886⟩,⟨Z2670,Z6634,Z2670,Z2670⟩⟩,⟨⟨(R u16 Z361 16),Z3712,(R Z7680 u88 88),(R u16 Z361 16)⟩,⟨Z1314,(R Z5113 u78 78),Z1314,Z1314⟩,⟨(R u56 Z2055 56),(R Z5759 u32 32),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u56 Z2862 56),(R Z6842 u92 92),(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4012 u32 32),Z7790,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1498 93),(R Z5208 u22 22),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u107 Z2240 107),(R Z6062 u92 92),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3073,(R Z7112 u88 88),Z3073,Z3073⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u56 Z3275 56),Z7437,(R u1 Z89 1)⟩,⟨Z1000,(R Z4752 u78 78),Z1000,Z1000⟩,⟨Z1774,Z5328,Z1774,Z1774⟩,⟨(R u113 Z2515 113),(R Z6472 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z286,Z3545,(R Z7578 u92 92),Z286⟩,⟨Z1168,Z4902,Z1168,Z1168⟩,⟨Z1955,(R Z5545 u32 32),Z1955,Z1955⟩,⟨(R u113 Z2720 113),Z6686,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3763,Z7704,(R Z401 u80 80)⟩,⟨Z1339,(R Z5135 u78 78),Z1339,Z1339⟩,⟨Z2088,(R (R Z5782 u32 32) u112 112),Z2088,Z2088⟩,⟨Z2958,Z6873,Z2958,Z2958⟩⟩,⟨⟨(R Z773 u80 80),(R Z4168 u78 78),Z7832,(R Z773 u80 80)⟩,⟨Z1519,Z5227,Z1519,Z1519⟩,⟨(R u45 Z2299 45),Z6148,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3102 u92 92),Z7201,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3322,(R Z7457 u118 118),(R Z162 u12 12)⟩,⟨(R (R Z1037 u88 88) u92 92),Z4770,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u107 Z1828 107),(R Z5380 u32 32),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2556 113),Z6530,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z324,Z3599,(R (R Z7639 u88 88) u118 118),Z324⟩,⟨(R Z1196 u88 88),(R (R Z5073 u22 22) u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z1990 u118 118),(R Z5611 u32 32),(R Z1990 u118 118),(R Z1990 u118 118)⟩,⟨Z2827,(R Z6736 u88 88),Z2827,Z2827⟩⟩,⟨⟨(R Z483 u12 12),Z3830,(R Z7735 u92 92),(R Z483 u12 12)⟩,⟨Z1364,(R Z5164 u78 78),Z1364,Z1364⟩,⟨Z2179,(R Z5846 u112 112),Z2179,Z2179⟩,⟨Z2985,(R Z6947 u88 88),Z2985,Z2985⟩⟩,⟨⟨(R Z905 u22 22),Z4224,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1589,Z5246,Z1589,Z1589⟩,⟨(R u109 Z2320 109),(R Z6304 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7247,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3208 u118 118),(R Z7288 u118 118),(R u65 Z25 65)⟩,⟨Z958,(R Z4452 u112 112),Z958,Z958⟩,⟨Z1616,(R Z5280 u112 112),Z1616,Z1616⟩,⟨(R u109 Z2360 109),Z6368,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u76 Z187 76),Z3417,(R Z7503 u88 88),(R u76 Z187 76)⟩,⟨Z1126,(R Z4806 u22 22),Z1126,Z1126⟩,⟨Z1873,(R (R Z5449 u22 22) u112 112),Z1873,Z1873⟩,⟨(R u56 Z2635 56),(R Z6587 u118 118),(R u56 Z2635 56),(R u56 Z2635 56)⟩⟩,⟨⟨Z349,Z3674,(R Z7667 u88 88),Z349⟩,⟨(R u93 Z1287 93),(R (R (R Z5097 u22 22) u78 78) u112 112),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2041,(R Z5675 u112 112),Z2041,Z2041⟩,⟨(R u56 Z2849 56),Z6812,(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨(R u76 Z606 76),Z3878,(R Z7767 u92 92),(R u76 Z606 76)⟩,⟨Z1417,Z5194,Z1417,Z1417⟩,⟨(R u107 Z2227 107),Z6002,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u107 Z3031 107),Z7022,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3258,(R (R Z7424 u88 88) u92 92),(R u65 Z62 65)⟩,⟨(R Z988 u81 81),Z4644,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1731,Z5301,Z1731,Z1731⟩,⟨(R u49 Z2495 49),Z6426,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z247,Z3498,Z7538,Z247⟩,⟨Z1154,(R Z4866 u32 32),Z1154,Z1154⟩,⟨Z1890,(R Z5506 u22 22),Z1890,Z1890⟩,⟨(R Z2677 u120 120),Z6650,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z366,Z3718,(R (R Z7684 u88 88) u118 118),Z366⟩,⟨Z1318,(R Z5118 u78 78),Z1318,Z1318⟩,⟨(R u56 Z2059 56),(R Z5767 u32 32),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨Z2893,Z6850,Z2893,Z2893⟩⟩,⟨⟨(R u16 Z674 16),(R Z4124 u78 78),Z7795,(R u16 Z674 16)⟩,⟨(R u93 Z1504 93),(R Z5213 u22 22),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u43 Z2244 43),Z6078,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3077,(R Z7132 u92 92),Z3077,Z3077⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3291,Z7441,(R u65 Z115 65)⟩,⟨Z1004,(R Z4756 u78 78),Z1004,Z1004⟩,⟨Z1779,Z5339,Z1779,Z1779⟩,⟨Z2522,(R (R Z6480 u88 88) u118 118),Z2522,Z2522⟩⟩,⟨⟨(R Z295 u78 78),Z3553,(R Z7596 u92 92),(R Z295 u78 78)⟩,⟨Z1174,(R Z5059 u78 78),Z1174,Z1174⟩,⟨Z1964,(R Z5550 u32 32),Z1964,Z1964⟩,⟨(R u56 Z2737 56),(R Z6696 u118 118),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z3800,Z7717,(R (R Z405 u80 80) u88 88)⟩,⟨Z1343,(R (R Z5149 u32 32) u78 78),Z1343,Z1343⟩,⟨(R (R Z2101 u112 112) u120 120),Z5789,(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,⟨Z2963,Z6892,Z2963,Z2963⟩⟩,⟨⟨(R u16 Z779 16),(R Z4180 u78 78),(R Z7837 u118 118),(R u16 Z779 16)⟩,⟨(R (R Z1545 u22 22) u32 32),Z5232,(R (R Z1545 u22 22) u32 32),(R (R Z1545 u22 22) u32 32)⟩,⟨(R u45 Z2308 45),Z6160,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u45 Z3108 45),(R Z7227 u88 88),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3351,Z7463,(R Z166 u12 12)⟩,⟨(R (R Z1041 u88 88) u92 92),Z4775,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1838,(R Z5398 u112 112),Z1838,Z1838⟩,⟨Z2575,(R Z6540 u92 92),Z2575,Z2575⟩⟩,⟨⟨Z330,Z3608,(R (R Z7643 u88 88) u92 92),Z330⟩,⟨Z1207,(R Z5079 u78 78),Z1207,Z1207⟩,⟨(R Z1994 u118 118),(R Z5620 u112 112),(R Z1994 u118 118),(R Z1994 u118 118)⟩,⟨Z2831,Z6758,Z2831,Z2831⟩⟩,⟨⟨(R u76 Z499 76),Z3845,(R Z7739 u92 92),(R u76 Z499 76)⟩,⟨Z1374,(R Z5171 u78 78),Z1374,Z1374⟩,⟨Z2200,Z5860,Z2200,Z2200⟩,⟨Z2989,(R Z6976 u88 88),Z2989,Z2989⟩⟩,⟨⟨Z920,Z4244,Z920,Z920⟩,⟨(R (R Z1594 u29 29) u32 32),Z5251,(R (R Z1594 u29 29) u32 32),(R (R Z1594 u29 29) u32 32)⟩,⟨(R u109 Z2324 109),(R Z6312 u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3176,(R Z7255 u92 92),Z3176,Z3176⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3232,(R Z7399 u88 88),(R u65 Z32 65)⟩,⟨Z968,(R Z4556 u32 32),Z968,Z968⟩,⟨Z1655,Z5286,Z1655,Z1655⟩,⟨Z2382,(R Z6386 u118 118),Z2382,Z2382⟩⟩,⟨⟨(R u1 Z200 1),Z3460,(R Z7509 u88 88),(R u1 Z200 1)⟩,⟨(R Z1142 u88 88),(R Z4821 u112 112),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1877,(R (R (R Z5468 u22 22) u32 32) u112 112),Z1877,Z1877⟩,⟨(R u56 Z2647 56),Z6597,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z353,Z3682,(R Z7672 u88 88),Z353⟩,⟨(R Z1304 u81 81),(R Z5102 u78 78),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2047,(R Z5699 u112 112),Z2047,Z2047⟩,⟨(R u56 Z2853 56),(R Z6824 u88 88),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R (R u76 Z615 76) u92 92),Z3883,Z7775,(R (R u76 Z615 76) u92 92)⟩,⟨(R Z1435 u32 32),Z5199,(R Z1435 u32 32),(R Z1435 u32 32)⟩,⟨(R u107 Z2232 107),(R Z6014 u118 118),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3041 107),(R Z7033 u118 118),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3263,(R Z7429 u88 88),(R u65 Z66 65)⟩,⟨Z992,Z4692,Z992,Z992⟩,⟨Z1755,(R Z5306 u112 112),Z1755,Z1755⟩,⟨(R u49 Z2505 49),Z6446,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z270 u22 22),Z3510,Z7556,(R Z270 u22 22)⟩,⟨Z1158,Z4876,Z1158,Z1158⟩,⟨(R u109 Z1918 109),(R Z5516 u112 112),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2681,Z6664,Z2681,Z2681⟩⟩,⟨⟨Z372,Z3735,(R Z7691 u92 92),Z372⟩,⟨Z1322,(R Z5125 u78 78),Z1322,Z1322⟩,⟨(R u56 Z2065 56),(R Z5772 u32 32),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u113 Z2921 113),Z6855,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z688,(R Z4140 u78 78),(R Z7814 u118 118),Z688⟩,⟨(R u93 Z1509 93),(R (R Z5217 u22 22) u112 112),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u43 Z2250 43),Z6096,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3083,Z7144,Z3083,Z3083⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z3311 u112 112) u120 120),(R Z7447 u92 92),(R u65 Z125 65)⟩,⟨Z1008,(R Z4761 u78 78),Z1008,Z1008⟩,⟨Z1784,(R Z5358 u112 112),Z1784,Z1784⟩,⟨(R u49 Z2528 49),(R Z6488 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z300,Z3572,Z7611,Z300⟩,⟨Z1188,(R Z5064 u78 78),Z1188,Z1188⟩,⟨Z1969,(R Z5572 u112 112),Z1969,Z1969⟩,⟨(R Z2759 u22 22),Z6710,(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u65 Z437 65),Z3816,Z7724,(R u65 Z437 65)⟩,⟨Z1353,(R (R Z5154 u32 32) u78 78),Z1353,Z1353⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5808 u112 112),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2973,Z6911,Z2973,Z2973⟩⟩,⟨⟨(R (R u16 (R Z798 u12 12) 16) u32 32),(R Z4196 u22 22),(R Z7843 u118 118),(R (R u16 (R Z798 u12 12) 16) u32 32)⟩,⟨(R u93 Z1550 93),(R Z5237 u32 32),(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R u45 Z2312 45),(R Z6188 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 Z3134 109),(R Z7233 u88 88),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨Z174,Z3359,(R Z7475 u118 118),Z174⟩,⟨(R Z1065 u22 22),(R Z4779 u112 112),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1853,(R Z5410 u112 112),Z1853,Z1853⟩,⟨(R u49 Z2591 49),(R Z6552 u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z334,Z3633,(R (R (R Z7648 u88 88) u92 92) u118 118),Z334⟩,⟨(R (R Z1222 u22 22) u32 32),(R (R Z5083 u78 78) u112 112),(R (R Z1222 u22 22) u32 32),(R (R Z1222 u22 22) u32 32)⟩,⟨Z2017,(R Z5644 u112 112),Z2017,Z2017⟩,⟨(R Z2835 u120 120),(R Z6783 u92 92),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z512,Z3859,(R Z7747 u92 92),Z512⟩,⟨Z1383,(R Z5176 u78 78),Z1383,Z1383⟩,⟨Z2204,(R Z5868 u112 112),Z2204,Z2204⟩,⟨Z2993,Z6990,Z2993,Z2993⟩⟩,⟨⟨Z924,(R Z4296 u112 112),Z924,Z924⟩,⟨(R u93 Z1602 93),Z5256,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u109 Z2328 109),Z6330,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3181,(R Z7261 u118 118),Z3181,Z3181⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3191,(R Z7279 u118 118),(R u1 Z9 1)⟩,⟨(R Z932 u81 81),Z4376,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u93 Z1609 93),(R Z5271 u32 32),(R u93 Z1609 93),(R u93 Z1609 93)⟩,⟨(R u45 Z2333 45),Z6344,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z180,Z3380,Z7482,Z180⟩,⟨Z1072,(R Z4794 u112 112),Z1072,Z1072⟩,⟨Z1862,(R Z5418 u22 22),Z1862,Z1862⟩,⟨(R u113 Z2612 113),(R Z6564 u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z342,Z3652,(R Z7654 u88 88),Z342⟩,⟨Z1278,(R (R Z5089 u22 22) u78 78),Z1278,Z1278⟩,⟨Z2025,(R Z5664 u32 32),Z2025,Z2025⟩,⟨(R u56 Z2841 56),(R Z6794 u88 88),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u107 (R u76 Z548 76) 107),Z3866,(R Z7758 u92 92),(R u107 (R u76 Z548 76) 107)⟩,⟨Z1404,(R Z5182 u78 78),Z1404,Z1404⟩,⟨(R u43 Z2214 43),Z5976,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2998,Z7002,Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3238,Z7406,(R u1 Z39 1)⟩,⟨Z980,(R (R Z4571 u32 32) u112 112),Z980,Z980⟩,⟨(R (R (R Z1676 u80 80) u88 88) u92 92),Z5292,(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (R Z1676 u80 80) u88 88) u92 92)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6402 u88 88),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3472,(R Z7525 u92 92),(R u65 Z227 65)⟩,⟨(R (R Z1147 u88 88) u118 118),Z4848,(R (R Z1147 u88 88) u118 118),(R (R Z1147 u88 88) u118 118)⟩,⟨Z1883,(R Z5478 u22 22),Z1883,Z1883⟩,⟨Z2664,Z6608,Z2664,Z2664⟩⟩,⟨⟨(R u16 Z358 16),Z3707,(R Z7677 u88 88),(R u16 Z358 16)⟩,⟨Z1311,(R Z5109 u78 78),Z1311,Z1311⟩,⟨(R u56 Z2052 56),(R Z5755 u32 32),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u56 Z2859 56),Z6833,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u45 Z633 45),Z3984,Z7784,(R u45 Z633 45)⟩,⟨(R u93 Z1495 93),Z5205,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u107 Z2237 107),Z6050,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3052,Z7098,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u56 Z3269 56),(R Z7434 u92 92),(R u65 Z71 65)⟩,⟨Z997,Z4728,Z997,Z997⟩,⟨Z1771,(R Z5321 u22 22),Z1771,Z1771⟩,⟨(R u113 Z2511 113),(R Z6464 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z277,Z3536,Z7565,Z277⟩,⟨Z1165,(R Z4896 u112 112),Z1165,Z1165⟩,⟨(R u109 Z1936 109),(R Z5542 u32 32),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u49 Z2700 49),Z6680,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z386,Z3760,(R Z7701 u118 118),Z386⟩,⟨Z1327,(R Z5131 u78 78),Z1327,Z1327⟩,⟨Z2076,(R Z5778 u32 32),Z2076,Z2076⟩,⟨Z2946,(R Z6870 u118 118),Z2946,Z2946⟩⟩,⟨⟨Z764,(R Z4156 u78 78),Z7826,Z764⟩,⟨(R u93 Z1516 93),Z5223,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u107 (R u76 Z2277 76) 107),(R Z6132 u92 92),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨Z3099,Z7193,Z3099,Z3099⟩⟩⟩,⟨⟨⟨Z139,(R (R Z3316 u112 112) u120 120),(R Z7452 u92 92),Z139⟩,⟨Z1025,(R Z4767 u78 78),Z1025,Z1025⟩,⟨(R u107 Z1818 107),(R Z5376 u32 32),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2550 113),(R Z6518 u118 118),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z320,Z3583,(R Z7634 u88 88),Z320⟩,⟨Z1193,(R Z5070 u78 78),Z1193,Z1193⟩,⟨Z1982,(R Z5593 u112 112),Z1982,Z1982⟩,⟨(R u56 Z2797 56),Z6722,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z459,Z3827,Z7730,Z459⟩,⟨Z1360,(R (R Z5160 u78 78) u112 112),Z1360,Z1360⟩,⟨Z2176,(R Z5830 u112 112),Z2176,Z2176⟩,⟨Z2982,Z6938,Z2982,Z2982⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4215 u32 32),(R Z7851 u118 118),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1560,(R Z5242 u112 112),Z1560,Z1560⟩,⟨(R u109 Z2317 109),Z6222,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 Z3145 109),(R Z7238 u92 92),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3205 u118 118),Z7285,(R u65 Z21 65)⟩,⟨Z941,Z4412,Z941,Z941⟩,⟨(R u93 Z1613 93),(R Z5276 u32 32),(R u93 Z1613 93),(R u93 Z1613 93)⟩,⟨(R u45 Z2337 45),(R Z6356 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u76 Z184 76),Z3395,Z7492,(R u76 Z184 76)⟩,⟨(R u93 Z1082 93),(R (R Z4803 u22 22) u32 32),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1867,(R (R Z5433 u22 22) u32 32),Z1867,Z1867⟩,⟨(R u113 Z2617 113),Z6584,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z346,Z3668,(R Z7659 u88 88),Z346⟩,⟨Z1283,(R (R Z5094 u22 22) u78 78),Z1283,Z1283⟩,⟨Z2034,(R Z5669 u32 32),Z2034,Z2034⟩,⟨(R u56 Z2845 56),Z6801,(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨(R u107 Z557 107),Z3875,(R (R Z7763 u92 92) u118 118),(R u107 Z557 107)⟩,⟨(R Z1410 u92 92),(R Z5191 u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2224 43),(R Z5992 u92 92),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u43 Z3016 43),Z7007,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3246,(R Z7413 u92 92),(R u1 Z43 1)⟩,⟨(R Z984 u81 81),(R Z4588 u32 32),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5297,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2456,Z6414,Z2456,Z2456⟩⟩,⟨⟨(R u65 Z237 65),Z3493,Z7534,(R u65 Z237 65)⟩,⟨Z1151,(R Z4862 u32 32),Z1151,Z1151⟩,⟨Z1887,(R (R Z5500 u22 22) u112 112),Z1887,Z1887⟩,⟨Z2674,(R Z6638 u118 118),Z2674,Z2674⟩⟩,⟨⟨Z363,Z3713,(R Z7681 u88 88),Z363⟩,⟨Z1315,(R Z5114 u78 78),Z1315,Z1315⟩,⟨Z2056,(R Z5762 u32 32),Z2056,Z2056⟩,⟨(R u56 Z2864 56),(R Z6843 u92 92),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4029 u112 112),(R Z7791 u118 118),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1499 93),(R Z5209 u22 22),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u107 Z2241 107),Z6066,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3074,(R Z7117 u88 88),Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3276,Z7438,(R u1 Z91 1)⟩,⟨Z1001,(R (R Z4753 u22 22) u78 78),Z1001,Z1001⟩,⟨Z1775,(R Z5330 u32 32),Z1775,Z1775⟩,⟨(R u113 Z2516 113),(R Z6474 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z289,Z3546,Z7586,Z289⟩,⟨Z1170,Z4903,Z1170,Z1170⟩,⟨Z1956,(R (R Z5546 u32 32) u112 112),Z1956,Z1956⟩,⟨(R u113 Z2726 113),(R Z6690 u118 118),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z402 u88 88),Z3765,Z7710,(R Z402 u88 88)⟩,⟨Z1340,(R Z5136 u78 78),Z1340,Z1340⟩,⟨(R (R Z2096 u112 112) u120 120),(R Z5786 u32 32),(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,⟨Z2959,Z6877,Z2959,Z2959⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4169 u78 78) u112 112),(R Z7833 u118 118),(R Z774 u80 80)⟩,⟨Z1538,Z5228,Z1538,Z1538⟩,⟨(R u45 Z2300 45),Z6152,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3103 u92 92),(R Z7205 u92 92),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3324,Z7458,(R Z163 u12 12)⟩,⟨(R Z1038 u88 88),Z4771,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u107 Z1830 107),(R Z5381 u32 32),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2557 113),Z6532,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z325,Z3601,(R Z7640 u88 88),Z325⟩,⟨(R Z1197 u88 88),(R Z5074 u78 78),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1991,(R (R Z5612 u32 32) u112 112),Z1991,Z1991⟩,⟨Z2828,Z6739,Z2828,Z2828⟩⟩,⟨⟨(R Z485 u12 12),Z3831,(R Z7736 u92 92),(R Z485 u12 12)⟩,⟨Z1365,(R Z5166 u78 78),Z1365,Z1365⟩,⟨Z2180,(R Z5854 u112 112),Z2180,Z2180⟩,⟨Z2986,(R Z6949 u92 92),Z2986,Z2986⟩⟩,⟨⟨(R Z906 u22 22),Z4228,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1590,(R Z5248 u32 32),Z1590,Z1590⟩,⟨(R u109 Z2321 109),Z6306,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3158,(R Z7248 u92 92),Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3209 u118 118),(R Z7289 u118 118),(R u65 Z27 65)⟩,⟨Z959,(R Z4476 u32 32),Z959,Z959⟩,⟨Z1617,Z5282,Z1617,Z1617⟩,⟨(R u109 Z2361 109),Z6372,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z190,Z3451,(R Z7506 u88 88),Z190⟩,⟨Z1127,(R (R Z4808 u22 22) u112 112),Z1127,Z1127⟩,⟨Z1874,(R (R Z5464 u22 22) u32 32),Z1874,Z1874⟩,⟨(R u56 Z2640 56),(R Z6588 u118 118),(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨Z350,Z3675,(R Z7668 u88 88),Z350⟩,⟨(R u93 Z1292 93),(R (R Z5099 u22 22) u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2043,(R Z5682 u112 112),Z2043,Z2043⟩,⟨(R u56 Z2850 56),(R (R Z6819 u88 88) u92 92),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R (R (R u76 Z612 76) u80 80) u92 92),Z3880,(R Z7768 u92 92),(R (R (R u76 Z612 76) u80 80) u92 92)⟩,⟨Z1422,Z5195,Z1422,Z1422⟩,⟨(R u107 Z2228 107),Z6006,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3033 107),Z7024,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3260,(R Z7425 u88 88),(R u65 Z63 65)⟩,⟨Z989,Z4648,Z989,Z989⟩,⟨Z1742,Z5302,Z1742,Z1742⟩,⟨(R u49 Z2496 49),Z6430,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z262,Z3500,Z7541,Z262⟩,⟨Z1155,(R Z4867 u32 32),Z1155,Z1155⟩,⟨(R u45 Z1892 45),(R Z5508 u22 22),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2678,Z6652,Z2678,Z2678⟩⟩,⟨⟨(R u16 Z367 16),Z3719,(R Z7686 u88 88),(R u16 Z367 16)⟩,⟨Z1319,(R Z5121 u78 78),Z1319,Z1319⟩,⟨Z2060,(R Z5768 u32 32),Z2060,Z2060⟩,⟨(R u49 Z2898 49),Z6851,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u16 Z682 16),(R Z4128 u78 78),Z7796,(R u16 Z682 16)⟩,⟨(R u93 Z1505 93),(R Z5214 u22 22),(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u43 Z2245 43),Z6082,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3078,(R Z7134 u92 92),Z3078,Z3078⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3294,Z7442,(R u65 Z116 65)⟩,⟨Z1005,(R (R Z4758 u32 32) u78 78),Z1005,Z1005⟩,⟨Z1780,(R Z5342 u32 32),Z1780,Z1780⟩,⟨(R u49 Z2525 49),(R Z6482 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3555,(R Z7601 u118 118),(R Z297 u78 78)⟩,⟨Z1185,(R Z5060 u78 78),Z1185,Z1185⟩,⟨Z1965,(R Z5554 u112 112),Z1965,Z1965⟩,⟨(R u56 Z2745 56),(R Z6698 u118 118),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z406,Z3810,Z7721,Z406⟩,⟨Z1350,(R (R Z5150 u32 32) u78 78),Z1350,Z1350⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5791 u112 112),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2965,Z6895,Z2965,Z2965⟩⟩,⟨⟨(R u16 Z781 16),(R Z4184 u78 78),(R Z7839 u118 118),(R u16 Z781 16)⟩,⟨(R u93 Z1546 93),Z5233,(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨(R u45 Z2309 45),Z6164,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u45 Z3113 45),(R (R Z7228 u88 88) u92 92),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3352,Z7467,(R Z167 u12 12)⟩,⟨Z1042,Z4776,Z1042,Z1042⟩,⟨Z1847,Z5402,Z1847,Z1847⟩,⟨(R u49 Z2579 49),(R Z6542 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z331,Z3613,(R (R Z7644 u88 88) u92 92),Z331⟩,⟨(R u56 Z1208 56),(R Z5080 u78 78),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R Z1995 u118 118),(R Z5627 u112 112),(R Z1995 u118 118),(R Z1995 u118 118)⟩,⟨Z2832,Z6779,Z2832,Z2832⟩⟩,⟨⟨(R u76 Z500 76),Z3847,(R Z7740 u92 92),(R u76 Z500 76)⟩,⟨Z1377,(R Z5172 u78 78),Z1377,Z1377⟩,⟨Z2201,Z5861,Z2201,Z2201⟩,⟨Z2990,(R Z6981 u88 88),Z2990,Z2990⟩⟩,⟨⟨Z921,Z4248,Z921,Z921⟩,⟨(R u93 Z1599 93),Z5252,(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u109 Z2325 109),Z6314,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3178,(R Z7256 u92 92),Z3178,Z3178⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3234,Z7400,(R (R u65 Z34 65) u81 81)⟩,⟨Z970,(R Z4560 u32 32),Z970,Z970⟩,⟨(R (R (R Z1672 u80 80) u88 88) u92 92),(R Z5287 u112 112),(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R (R Z1672 u80 80) u88 88) u92 92)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6388 u118 118),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3462,(R Z7511 u88 88),(R u1 Z206 1)⟩,⟨(R (R Z1143 u88 88) u118 118),(R Z4828 u32 32),(R (R Z1143 u88 88) u118 118),(R (R Z1143 u88 88) u118 118)⟩,⟨Z1879,(R (R Z5470 u22 22) u32 32),Z1879,Z1879⟩,⟨Z2648,Z6598,Z2648,Z2648⟩⟩,⟨⟨Z354,Z3683,(R Z7673 u88 88),Z354⟩,⟨Z1307,(R Z5103 u78 78),Z1307,Z1307⟩,⟨Z2048,(R Z5700 u112 112),Z2048,Z2048⟩,⟨(R u56 Z2854 56),(R (R Z6825 u88 88) u118 118),(R u56 Z2854 56),(R u56 Z2854 56)⟩⟩,⟨⟨(R (R (R u76 Z616 76) u80 80) u92 92),Z3884,(R Z7778 u118 118),(R (R (R u76 Z616 76) u80 80) u92 92)⟩,⟨(R (R Z1438 u12 12) u32 32),Z5200,(R (R Z1438 u12 12) u32 32),(R (R Z1438 u12 12) u32 32)⟩,⟨(R u107 Z2233 107),(R Z6016 u118 118),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3042 107),Z7035,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3264,(R (R Z7430 u88 88) u118 118),(R u65 Z67 65)⟩,⟨Z993,(R Z4700 u112 112),Z993,Z993⟩,⟨Z1756,Z5310,Z1756,Z1756⟩,⟨(R u113 Z2506 113),(R Z6452 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z271 u22 22),Z3517,(R Z7557 u118 118),(R Z271 u22 22)⟩,⟨Z1159,(R Z4878 u112 112),Z1159,Z1159⟩,⟨(R u109 Z1924 109),(R Z5522 u32 32),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2682 49),Z6672,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u16 Z373 16),Z3739,(R Z7692 u92 92),(R u16 Z373 16)⟩,⟨Z1323,(R Z5126 u78 78),Z1323,Z1323⟩,⟨(R u56 Z2066 56),(R Z5773 u32 32),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u113 Z2924 113),Z6857,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z696,(R Z4144 u78 78),(R Z7819 u118 118),Z696⟩,⟨(R u93 Z1510 93),(R Z5219 u22 22),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u107 Z2270 107),Z6112,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3089,Z7162,Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3312 u120 120),(R Z7448 u92 92),(R u65 Z126 65)⟩,⟨Z1009,(R Z4762 u78 78),Z1009,Z1009⟩,⟨(R u43 Z1789 43),Z5362,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2529 49),(R Z6490 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z308,Z3575,Z7626,Z308⟩,⟨Z1189,(R Z5065 u78 78),Z1189,Z1189⟩,⟨Z1970,(R Z5578 u112 112),Z1970,Z1970⟩,⟨Z2787,Z6712,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z440 65),Z3817,Z7725,(R u65 Z440 65)⟩,⟨(R Z1354 u92 92),(R (R Z5155 u32 32) u78 78),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5810 u112 112),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2975,Z6912,Z2975,Z2975⟩⟩,⟨⟨(R (R u16 (R Z802 u12 12) 16) u32 32),Z4200,(R Z7845 u118 118),(R (R u16 (R Z802 u12 12) 16) u32 32)⟩,⟨(R u93 Z1552 93),Z5238,(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨(R u109 Z2313 109),Z6190,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 Z3137 109),(R (R Z7234 u88 88) u118 118),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3372,Z7476,(R u76 Z175 76)⟩,⟨(R (R Z1067 u22 22) u29 29),Z4781,(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,⟨Z1857,(R Z5411 u112 112),Z1857,Z1857⟩,⟨(R u113 Z2602 113),(R (R Z6554 u92 92) u118 118),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z335,Z3635,(R (R Z7649 u88 88) u92 92),Z335⟩,⟨Z1254,(R Z5085 u78 78),Z1254,Z1254⟩,⟨Z2018,(R Z5645 u112 112),Z2018,Z2018⟩,⟨(R Z2836 u120 120),Z6784,(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R u43 Z531 43),Z3860,(R Z7754 u92 92),(R u43 Z531 43)⟩,⟨Z1385,(R Z5177 u78 78),Z1385,Z1385⟩,⟨Z2205,(R Z5906 u88 88),Z2205,Z2205⟩,⟨Z2994,Z6991,Z2994,Z2994⟩⟩,⟨⟨Z926,(R (R Z4332 u22 22) u32 32),Z926,Z926⟩,⟨Z1603,Z5257,Z1603,Z1603⟩,⟨Z2329,Z6332,Z2329,Z2329⟩,⟨Z3182,Z7263,Z3182,Z3182⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41049 ok41049)
