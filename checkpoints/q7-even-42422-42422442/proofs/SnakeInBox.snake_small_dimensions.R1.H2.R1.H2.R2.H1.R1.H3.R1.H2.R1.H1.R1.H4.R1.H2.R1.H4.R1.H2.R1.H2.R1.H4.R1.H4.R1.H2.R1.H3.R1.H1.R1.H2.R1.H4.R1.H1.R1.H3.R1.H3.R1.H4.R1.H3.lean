import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s17310 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9150666030031676768320) (lf 90117) (lf 90117)) (node (lf 1466515) (lf 1153052362060709992) (lf 1466515) (lf 1466515)) (lf 16712081641) (lf 3416479)) (node (node (lf 1207006482449645572) (lf 738678309214519308) (lf 1207006482449645572) (lf 1207006482449645572)) (lf 4362592311) (lf 132507057660081) (lf 109962102210632)) (node (node (lf 10330573011789929414664) (lf 96767761154096) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 8560262138234951729288) (lf 3162371) (lf 83569326850072)) (node (node (lf 15637815433) (lf 936856486041649194) (lf 15637815433) (lf 15637815433)) (lf 1558312546783019034) (lf 3350935) (lf 927847081589604398))) (node (node (node (lf 2483134469) (lf 8322187340) (lf 2483134469) (lf 2483134469)) (lf 93696104703966975552176150) (lf 62129722662989) (lf 107212585271320)) (node (node (lf 5301985295) (lf 1044949472155336716) (lf 5301985295) (lf 5301985295)) (lf 141300197744825) (lf 68727597867093) (lf 131954482479188)) (node (node (lf 1319053) (lf 13959954492) (lf 1319053) (lf 1319053)) (lf 114912858267791) (lf 3178773) (lf 11543511086)) (node (node (lf 97318390292621) (lf 1153055656837546032) (lf 97318390292621) (lf 97318390292621)) (lf 1925351) (lf 3457357) (lf 131948912214062))) (node (node (node (lf 2617368583) (lf 720652915320127496) (lf 2617368583) (lf 2617368583)) (lf 66524279136281) (lf 7449960527) (lf 6442999854)) (node (node (lf 1543675923) (lf 1153011674090078222) (lf 1543675923) (lf 1543675923)) (lf 46734143692805) (lf 2039929) (lf 94568201224216)) (node (node (lf 160531180961796) (lf 1099008062188847212) (lf 160531180961796) (lf 160531180961796)) (lf 974937) (lf 3195173) (lf 105564659679296)) (node (node (lf 61026184060971) (lf 114362363183164) (lf 61026184060971) (lf 61026184060971)) (lf 6778560549) (lf 3539297) (lf 9150485880549023481910))) (node (node (node (lf 110511187370119) (lf 1153011673687425032) (lf 110511187370119) (lf 110511187370119)) (lf 16711688377) (lf 62129856913457) (lf 1080963977066709046)) (node (node (lf 1237015) (lf 140748226986004) (lf 1237015) (lf 1237015)) (lf 1646665) (lf 1711436586065756268) (lf 819738701508034584)) (node (node (lf 15503646887) (lf 1062963872275464228) (lf 15503646887) (lf 15503646887)) (lf 8120901717) (lf 3309873) (lf 131952938975328)) (node (node (lf 62126769446959) (lf 140751448555582) (lf 62126769446959) (lf 62126769446959)) (lf 16040927463) (lf 3375473) (lf 900825485033406528)))) (node (node (node (node (lf 1106053) (lf 927851480844189768) (lf 1106053) (lf 1106053)) (node (lf 12013838485) (lf 1153055660998295662) (lf 12013838485) (lf 12013838485)) (lf 7449976939) (lf 3408255)) (node (node (lf 1171471) (lf 1071944681640542220) (lf 1171471) (lf 1171471)) (lf 4228309039) (lf 141303419117745) (lf 113262784528460)) (node (node (lf 88520954912905) (lf 1062946279820984368) (lf 88520954912905) (lf 88520954912905)) (lf 59928551710789) (lf 3285391) (lf 1080947480969609240)) (node (node (lf 1044931881714614408) (lf 1062946276330930224) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 2883681) (lf 3522881) (lf 1116998268757737518))) (node (node (node (lf 4630814725) (lf 113258019946574) (lf 4630814725) (lf 4630814725)) (lf 135802505339063) (lf 132507057873069) (lf 105564659515427)) (node (node (lf 13825597578) (lf 738678309348737038) (lf 13825597578) (lf 13825597578)) (lf 141300197695649) (lf 136355885498596) (lf 131952334995552)) (node (node (lf 157234323734542) (lf 114361961283646) (lf 157234323734542) (lf 157234323734542)) (lf 130855776862350) (lf 3375385) (lf 864791195556511798)) (node (node (lf 130303739125901) (lf 882806686598266936) (lf 130303739125901) (lf 130303739125901)) (lf 1925315) (lf 3391829) (lf 8322285614))) (node (node (node (lf 9597689991) (lf 936826796945555464) (lf 9597689991) (lf 9597689991)) (lf 1405189058262908952) (lf 110620845065368920025317422) (lf 136352529055790)) (node (node (lf 1220629) (lf 1062927584633257998) (lf 1220629) (lf 1220629)) (lf 125357748953282) (lf 13872496543863466033208) (lf 94568201551896)) (node (node (lf 1417381) (lf 140753864228980) (lf 1417381) (lf 1417381)) (lf 974871) (lf 3326245) (lf 105564660006976)) (node (node (lf 61026184060943) (lf 129756331606076) (lf 61026184060943) (lf 61026184060943)) (lf 16443613413) (lf 3309923) (lf 1080963973643862070))) (node (node (node (lf 13490135177) (lf 1062924286098374664) (lf 13490135177) (lf 13490135177)) (lf 16711688377) (lf 1657386792662138928) (lf 900827140743299136)) (node (node (lf 3691192343) (lf 936856484565254164) (lf 3691192343) (lf 3691192343)) (lf 12101460469257547055112) (lf 210014909153390) (lf 864774696976515096)) (node (node (lf 11208532105) (lf 1153052357497307172) (lf 11208532105) (lf 11208532105)) (lf 6510288921) (lf 3359031) (lf 131952939073648)) (node (node (lf 12953460909) (lf 140751448604740) (lf 12953460909) (lf 12953460909)) (lf 1908841) (lf 3424627) (lf 1080969471202000960)))) (node (node (node (node (lf 1597575) (lf 1080973869248675912) (lf 1597575) (lf 1597575)) (lf 134152768077988) (lf 16040960235) (lf 3539327)) (node (node (lf 122887) (lf 1153012773467504652) (lf 122887) (lf 122887)) (lf 12953575607) (lf 9445818463007429755056) (lf 13087244364)) (node (node (lf 7969822190145161576596) (lf 114361155977266) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1495254455082893324) (lf 3293449) (lf 1080947481775046680)) (node (node (lf 1342097980609806346) (lf 1153029268558086192) (lf 1342097980609806346) (lf 1342097980609806346)) (lf 876647) (lf 3260741) (lf 109957605818414))) (node (node (node (lf 13221568645) (lf 1117024657037197396) (lf 13221568645) (lf 13221568645)) (lf 7010591510958326464662) (lf 131957302050988) (lf 136350985551907)) (node (node (lf 3288457229) (lf 882793497424855054) (lf 3288457229) (lf 3288457229)) (lf 1153027620231119008) (lf 974963) (lf 10939760736)) (node (node (lf 303139) (lf 127557308776552) (lf 303139) (lf 303139)) (lf 16107839688) (lf 3522841) (lf 100067101540406)) (node (node (lf 130303739076749) (lf 1153025970560024632) (lf 130303739076749) (lf 130303739076749)) (lf 1876069) (lf 3391835) (lf 864791189650931766))) (node (node (node (lf 11208351879) (lf 792721504474628104) (lf 11208351879) (lf 11208351879)) (lf 16711622839) (lf 131957436268774) (lf 900819985864613942)) (node (node (lf 10182981044251920580612) (lf 9002893891570336563214) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 1630279) (lf 9187586568371679461560) (lf 927825091356901400)) (node (node (lf 11611185285) (lf 8560118002699601379364) (lf 11611185285) (lf 11611185285)) (lf 1777815) (lf 3309863) (lf 11543511116)) (node (node (lf 61027123585067) (lf 1071986461069115452) (lf 61027123585067) (lf 61027123585067)) (lf 16443547813) (lf 3342697) (lf 100062001266742))) (node (node (node (lf 2885787659) (lf 1153029265873731592) (lf 2885787659) (lf 2885787659)) (lf 1556658) (lf 141303419363561) (lf 107215269298240)) (node (node (lf 10268893331) (lf 114360216453156) (lf 10268893331) (lf 10268893331)) (lf 119311039013061) (lf 1720442135784570942) (lf 900803493995544600)) (node (node (lf 12416508041) (lf 140748628918310) (lf 12416508041) (lf 12416508041)) (lf 16711885001) (lf 3227961) (lf 100060658843694)) (node (node (lf 131954281685164) (lf 1071984268622545000) (lf 131954281685164) (lf 131954281685164)) (lf 13282160193960349040712) (lf 3424633) (lf 927847084676726848)))) (node (node (node (node (lf 872488965) (lf 1117002667073142856) (lf 872488965) (lf 872488965)) (lf 1499191) (lf 1941613) (lf 83569326710808)) (node (node (lf 5301985295) (lf 1062926485121630220) (lf 5301985295) (lf 5301985295)) (lf 35738222010417) (lf 16443662515) (lf 1117005970372755534)) (node (node (lf 221203) (lf 1062950677867495480) (lf 221203) (lf 221203)) (lf 1504245711217672206) (lf 3326221) (lf 109962706092078)) (node (node (lf 11611234443) (lf 140751448440880) (lf 11611234443) (lf 11611234443)) (lf 1925349) (lf 3408201) (lf 6443073582))) (node (node (node (lf 13221798021) (lf 131949717749856) (lf 13221798021) (lf 13221798021)) (lf 9076653869361651826838) (lf 7584211051) (lf 109964249595950)) (node (node (lf 149536802717708) (lf 1071944681774759950) (lf 149536802717708) (lf 149536802717708)) (lf 1614019) (lf 16712130791) (lf 136352529088632)) (node (node (lf 1351843) (lf 17181573280) (lf 1351843) (lf 1351843)) (lf 12544308436063486623812) (lf 3473695) (lf 100067101868086)) (node (node (lf 1062944631225090188) (lf 1153051259327840312) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 7047258149) (lf 3440993) (lf 900819986133090358))) (node (node (node (lf 1677795333) (lf 1062937482117349384) (lf 1677795333) (lf 1677795333)) (lf 16711622839) (lf 131407344877774) (lf 100066497658934)) (node (node (lf 1220755) (lf 1153051256509267982) (lf 1220755) (lf 1220755)) (lf 13893181639) (lf 8389615731) (lf 1116976278525034520)) (node (node (lf 10847144912193109418018) (lf 936853187104063524) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 135254427353238) (lf 3309867) (lf 11543511124)) (node (node (lf 61026049777679) (lf 936856487383826494) (lf 61026049777679) (lf 61026049777679)) (lf 7047274535) (lf 3342701) (lf 1116992771199860790))) (node (node (node (lf 11476787339) (lf 1153051256106614792) (lf 11476787339) (lf 11476787339)) (lf 21207416893) (lf 132507191877809) (lf 1116999922857476160)) (node (node (lf 12282159239) (lf 114360350670886) (lf 12282159239) (lf 12282159239)) (lf 128107132035209) (lf 17249009856) (lf 83569326784536)) (node (node (lf 12416491657) (lf 936845490925207594) (lf 12416491657) (lf 12416491657)) (lf 679963) (lf 3195197) (lf 1116992771199516718)) (node (node (lf 11289920813158002606098) (lf 140753327751276) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 16712016103) (lf 3187075) (lf 105561438453824))))) (node (node (node (node (node (lf 90119) (lf 1080969472007602240) (lf 90119) (lf 90119)) (node (lf 1990835) (lf 1153055660595642472) (lf 1990835) (lf 1990835)) (lf 16175145161) (lf 3506557)) (node (node (lf 11610988683) (lf 747685508469276684) (lf 11610988683) (lf 11610988683)) (lf 4362592303) (lf 141303419314385) (lf 109964249792584)) (node (node (lf 10330573028832560988180) (lf 882802294725836848) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 8560262142083443769480) (lf 3227907) (lf 1080947480969510936)) (node (node (lf 15637880969) (lf 7010591507102250238000) (lf 15637880969) (lf 15637880969)) (lf 23623114840) (lf 3375425) (lf 105558753935406))) (node (node (node (lf 4630618117) (lf 131948912312396) (lf 4630618117) (lf 4630618117)) (lf 93696104730989123407757334) (lf 68727060930637) (lf 11543101475)) (node (node (lf 9597698182) (lf 1062963870664851468) (lf 9597698182) (lf 9597698182)) (lf 106115691323553) (lf 68727329300565) (lf 136352529055828)) (node (node (lf 10738630796) (lf 129753110380604) (lf 10738630796) (lf 10738630796)) (lf 131405666967695) (lf 3195157) (lf 131952938975278)) (node (node (lf 130304007577771) (lf 1062947375842558002) (lf 130304007577771) (lf 130304007577771)) (lf 1990887) (lf 3359055) (lf 8322187310))) (node (node (node (lf 4764852231) (lf 936825697433911304) (lf 4764852231) (lf 4764852231)) (lf 66524816023577) (lf 7449960495) (lf 13087014958)) (node (node (lf 3422724115) (lf 936845489046159374) (lf 3422724115) (lf 3422724115)) (lf 55531042086981) (lf 66528306077753) (lf 94568201322520)) (node (node (lf 160535408844834) (lf 140753327358060) (lf 160535408844834) (lf 160535408844834)) (lf 729111) (lf 3227941) (lf 105564659777600)) (node (node (lf 26941189316623) (lf 1062957271447273532) (lf 26941189316623) (lf 26941189316623)) (lf 15906709733) (lf 3195235) (lf 900819989354315830))) (node (node (node (lf 13490004103) (lf 936845488643506184) (lf 13490004103) (lf 13490004103)) (lf 1515673) (lf 62129722695729) (lf 1080963973643788342)) (node (node (lf 1677910035) (lf 936845489448812564) (lf 1677910035) (lf 1677910035)) (lf 57729259987013) (lf 1711436586065756220) (lf 8855256894083166552088)) (node (node (lf 127005875298439) (lf 140751448342564) (lf 127005875298439) (lf 127005875298439)) (lf 5973385241) (lf 3326257) (lf 136350985551968)) (node (node (lf 7583703087) (lf 1153051259730493502) (lf 7583703087) (lf 7583703087)) (lf 15638257831) (lf 3457393) (lf 927847081589702720)))) (node (node (node (node (lf 1138821) (lf 109957605916744) (lf 1138821) (lf 1138821)) (lf 16443138213) (lf 7315742763) (lf 3441023)) (node (node (lf 122891) (lf 140748226920460) (lf 122891) (lf 122891)) (lf 4228309039) (lf 9445818464107210014896) (lf 13087014988)) (node (node (lf 119307817394313) (lf 1071953479075741744) (lf 119307817394313) (lf 119307817394313)) (lf 59928551661581) (lf 3293443) (lf 1116976278525444120)) (node (node (lf 1044936279761125512) (lf 140749300006960) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 23623114840) (lf 3547567) (lf 105561438289966))) (node (node (node (lf 9463472261) (lf 131948912312404) (lf 9463472261) (lf 9463472261)) (lf 105015642841255) (lf 132507057823917) (lf 105564659540032)) (node (node (lf 13825597574) (lf 792721504877281294) (lf 13825597574) (lf 13825597574)) (lf 141300197630113) (lf 2023543) (lf 131948912312387)) (node (node (lf 157234323701774) (lf 140750240350270) (lf 157234323701774) (lf 157234323701774)) (lf 132505178595529) (lf 3408153) (lf 900819992575541302)) (node (node (lf 97318390243469) (lf 114361557811256) (lf 97318390243469) (lf 97318390243469)) (lf 1990851) (lf 3473749) (lf 131949717749806))) (node (node (node (lf 11208302727) (lf 1152999579059339272) (lf 11208302727) (lf 11208302727)) (lf 12953526455) (lf 132507192090831) (lf 10939760686)) (node (node (lf 46730922074131) (lf 140747018305550) (lf 46730922074131) (lf 46730922074131)) (lf 109964384813188) (lf 13872496543862660726840) (lf 819738698689396760)) (node (node (lf 15369347237) (lf 936842191987621924) (lf 15369347237) (lf 15369347237)) (lf 12618104419557378146326) (lf 3162407) (lf 109962706190408)) (node (node (lf 34637770743847) (lf 17181573180) (lf 34637770743847) (lf 34637770743847)) (lf 15906676933) (lf 3178857) (lf 1116992771199696950))) (node (node (node (lf 900803497552822404) (lf 140746615652360) (lf 900803497552822404) (lf 900803497552822404)) (lf 16711622809) (lf 1657386792527921200) (lf 107215269232704)) (node (node (lf 188435) (lf 140751448211476) (lf 188435) (lf 188435)) (lf 12101532535098123534344) (lf 210014909153342) (lf 864774697781821464)) (node (node (lf 15637733541) (lf 936845490656772134) (lf 15637733541) (lf 15637733541)) (lf 8120901705) (lf 3424567) (lf 136350985584760)) (node (node (lf 16174686381) (lf 1153051260133146692) (lf 16174686381) (lf 16174686381)) (lf 66528037642343) (lf 3252619) (lf 105561438388288)))) (node (node (node (node (lf 1335435) (lf 1117002666804510792) (lf 1335435) (lf 1335435)) (lf 134152768077972) (lf 15906726059) (lf 89620398587928)) (node (node (lf 5301723143) (lf 936845488911941644) (lf 5301723143) (lf 5301723143)) (lf 12886466742) (lf 7986913395) (lf 113262784577614)) (node (node (lf 7969822186296669536392) (lf 140749435043890) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12249124496039062568972) (lf 3178765) (lf 1116976278794076184)) (node (node (lf 1342130966160039970) (lf 1044949474571255856) (lf 1342130966160039970) (lf 1342130966160039970)) (lf 942183) (lf 3293509) (lf 1117002666804314158))) (node (node (node (lf 11074117765) (lf 131949717749844) (lf 11074117765) (lf 11074117765)) (lf 9076653869361651925158) (lf 130307833233580) (lf 136350985551939)) (node (node (lf 3288457225) (lf 114359947870222) (lf 3288457225) (lf 3288457225)) (lf 1153027619828400288) (lf 974951) (lf 13087244384)) (node (node (lf 319523) (lf 129756332032108) (lf 319523) (lf 319523)) (lf 696403) (lf 3359007) (lf 100067101638710)) (node (node (lf 792728653582860428) (lf 936856486981173304) (lf 792728653582860428) (lf 792728653582860428)) (lf 7315726437) (lf 3318163) (lf 864791190456238134))) (node (node (node (lf 13355835527) (lf 87970057519112) (lf 13355835527) (lf 13355835527)) (lf 12953526455) (lf 1080995317913796814) (lf 927848737836482614)) (node (node (lf 1243039678052057092) (lf 1044949472289554446) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 5302198343) (lf 9445854497302006923448) (lf 83568521232408)) (node (node (lf 15369347237) (lf 114360215633956) (lf 15369347237) (lf 15369347237)) (lf 2023623) (lf 3162411) (lf 136350985551948)) (node (node (lf 61026049810447) (lf 140753326932028) (lf 61026049810447) (lf 61026049810447)) (lf 15369543845) (lf 3195245) (lf 1080963973643927606))) (node (node (node (lf 2885804043) (lf 1062963870396416008) (lf 2885804043) (lf 2885804043)) (lf 1556650) (lf 132507192074449) (lf 105564055797824)) (node (node (lf 10268893319) (lf 1098968479770247204) (lf 10268893319) (lf 10268893319)) (lf 128107132035269) (lf 141303956250817) (lf 900803494800850968)) (node (node (lf 15637733513) (lf 936856485773213734) (lf 15637733513) (lf 15637733513)) (lf 14564270233) (lf 3277113) (lf 100061195714606)) (node (node (lf 1466419) (lf 140753059315816) (lf 1466419) (lf 1466419)) (lf 13282196222757368004680) (lf 3449251) (lf 105559559405632)))) (node (node (node (node (lf 1409359877) (lf 6443139148) (lf 1409359877) (lf 1409359877)) (lf 31339772796967) (lf 62129722712141) (lf 107212585041944)) (node (node (lf 5301723147) (lf 140746884087820) (lf 5301723147) (lf 5301723147)) (lf 1441187619047702584) (lf 135256306770098) (lf 113262784905294)) (node (node (lf 221195) (lf 140749837697080) (lf 221195) (lf 221195)) (lf 1504262753983479822) (lf 3375377) (lf 11543347246)) (node (node (lf 15772000427) (lf 1153049059767681072) (lf 15772000427) (lf 15772000427)) (lf 1990885) (lf 3424585) (lf 8322121774))) (node (node (node (lf 1105927) (lf 136347764326496) (lf 1105927) (lf 1105927)) (lf 1515577) (lf 7584211047) (lf 13086851118)) (node (node (lf 149536802717704) (lf 1098966279539032078) (lf 149536802717704) (lf 149536802717704)) (lf 1630403) (lf 16712130743) (lf 94568200912920)) (node (node (lf 1368227) (lf 1062977066146562152) (lf 1368227) (lf 1368227)) (lf 12544182333624451366932) (lf 3490079) (lf 900825490133680192)) (node (node (lf 1062946280693858444) (lf 114361960480828) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 7315693637) (lf 3473761) (lf 900819986669961270))) (node (node (node (lf 4899151881) (lf 1071944681372106760) (lf 4899151881) (lf 4899151881)) (lf 136901614297241) (lf 1974385) (lf 100062001127478)) (node (node (lf 10268876933) (lf 1153055654555844622) (lf 10268876933) (lf 10268876933)) (lf 15503794375) (lf 8389615723) (lf 83571205586968)) (node (node (lf 10847144907794593103878) (lf 1153025969217847332) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1777753) (lf 3457327) (lf 131952938975316)) (node (node (lf 91277957943850287122137102) (lf 1153029269497610302) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 7449927751) (lf 3162479) (lf 100063880413238))) (node (node (node (lf 1155085) (lf 1153055654153191432) (lf 1155085) (lf 1155085)) (lf 1564735) (lf 141303419347177) (lf 105561438289955)) (node (node (lf 1253401) (lf 140748629737510) (lf 1253401) (lf 1253401)) (lf 8560262142083443769540) (lf 17248944320) (lf 1080947480969445400)) (node (node (lf 15637717129) (lf 114360618287146) (lf 15637717129) (lf 15637717129)) (lf 1007691) (lf 3244349) (lf 100063880069166)) (node (node (lf 1499315) (lf 140753461969006) (lf 1499315) (lf 1499315)) (lf 16175145189) (lf 3219847) (lf 1080969471202164800))))) (node (node (node (node (node (lf 155659) (lf 1116998269026631744) (lf 155659) (lf 155659)) (node (lf 12416606357) (lf 1153052362329145452) (lf 12416606357) (lf 12416606357)) (lf 16712016073) (lf 3359103)) (node (node (lf 11610988677) (lf 792721504743063564) (lf 11610988677) (lf 11610988677)) (lf 4362592303) (lf 141303419314353) (lf 1117002671837872200)) (node (node (lf 10330573028832560988168) (lf 114361021759536) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 8560262142083443753096) (lf 3252619) (lf 1116976278525345816)) (node (node (lf 828759099600830600) (lf 1153022671488221232) (lf 828759099600830600) (lf 828759099600830600)) (lf 23623114840) (lf 3440961) (lf 105559559241774))) (node (node (node (lf 2483200005) (lf 8322285644) (lf 2483200005) (lf 2483200005)) (lf 93696104730988573316399126) (lf 13429788193594314408036) (lf 100067101294627)) (node (node (lf 113259295359110) (lf 1153051256375050252) (lf 113259295359110) (lf 113259295359110)) (lf 141300197744817) (lf 16712114419) (lf 13087244372)) (node (node (lf 157231907782670) (lf 134151156957244) (lf 157231907782670) (lf 157231907782670)) (lf 130855844044998) (lf 3227925) (lf 136350985551918)) (node (node (lf 95119232770189) (lf 140749434224690) (lf 95119232770189) (lf 95119232770189)) (lf 1892547) (lf 3457359) (lf 131948912312366))) (node (node (node (lf 2617434119) (lf 1152998479547695112) (lf 2617434119) (lf 2617434119)) (lf 1405158271937331224) (lf 7449927759) (lf 131954482479150)) (node (node (lf 12013707411) (lf 1153018271159943182) (lf 12013707411) (lf 12013707411)) (lf 46734412128261) (lf 66528305946681) (lf 1080958478770372632)) (node (node (lf 1315106069256880132) (lf 1099009161700474990) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 974919) (lf 3260709) (lf 1080969475228827712)) (node (node (lf 61026184060967) (lf 140750642249788) (lf 61026184060967) (lf 61026184060967)) (lf 16443580645) (lf 3228003) (lf 100061195894838))) (node (node (node (lf 10268778629) (lf 1153018270757289992) (lf 10268778629) (lf 10268778629)) (lf 2039993) (lf 13577312605488510992432) (lf 1080971125167358006)) (node (node (lf 204823) (lf 1062930883168141332) (lf 204823) (lf 204823)) (lf 57729259970569) (lf 1711436586065690684) (lf 9150404799263056248856)) (node (node (lf 1035927981061849222) (lf 1153049058962374692) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 6510288969) (lf 3162419) (lf 11543740512)) (node (node (lf 7583834161) (lf 1044949475913433156) (lf 7583834161) (lf 7583834161)) (lf 16040911015) (lf 3482023) (lf 105558754033728)))) (node (node (node (node (lf 1597573) (lf 1117002666804412488) (lf 1597573) (lf 1597573)) (lf 16443187349) (lf 8255299691) (lf 3473791)) (node (node (lf 3154239499) (lf 936838891842076684) (lf 3154239499) (lf 3154239499)) (lf 516151) (lf 8892402629997261095088) (lf 131954482479180)) (node (node (lf 6789122479188201341064) (lf 1098975076840013872) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1495254455082893380) (lf 3350935) (lf 83571205996568)) (node (node (lf 1044936280432230536) (lf 8707718983484380266544) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 843877) (lf 3195205) (lf 927851479636181038))) (node (node (node (lf 10000343173) (lf 136347495694420) (lf 10000343173) (lf 10000343173)) (lf 105015642841239) (lf 131957302051044) (lf 11543511075)) (node (node (lf 113259295359110) (lf 828750301896310798) (lf 113259295359110) (lf 113259295359110)) (lf 869299194036617376) (lf 991351) (lf 131954482479200)) (node (node (lf 12953329817) (lf 114362363936836) (lf 12953329817) (lf 12953329817)) (lf 14027440328) (lf 3424537) (lf 100067101474870)) (node (node (lf 130304007577765) (lf 1062950674377441336) (lf 130304007577765) (lf 130304007577765)) (lf 1990819) (lf 3359063) (lf 136347764326446))) (node (node (node (lf 13355786375) (lf 738678308946083848) (lf 13355786375) (lf 13355786375)) (lf 1515703) (lf 132507192058063) (lf 13087244334)) (node (node (lf 46730922074117) (lf 8781505941087655018510) (lf 46730922074117) (lf 46730922074117)) (lf 1026930679425286276) (lf 9445854497302812360888) (lf 864774695634190360)) (node (node (lf 1351813) (lf 936845490522554404) (lf 1351813) (lf 1351813)) (lf 1777863) (lf 3211559) (lf 109962706288712)) (node (node (lf 25841409253391) (lf 1062977062656868412) (lf 25841409253391) (lf 25841409253391)) (lf 15906676901) (lf 3211625) (lf 927841585239539766))) (node (node (node (lf 1138699) (lf 936853185225015304) (lf 1138699) (lf 1138699)) (lf 12819259563) (lf 141303419363565) (lf 927847081589604387)) (node (node (lf 188423) (lf 792723705108496420) (lf 188423) (lf 188423)) (lf 12101532535098123517960) (lf 210014909087806) (lf 8855301930079440338968)) (node (node (lf 11879637129) (lf 114360349851686) (lf 11879637129) (lf 11879637129)) (lf 5973286937) (lf 3506487) (lf 864791188308672558)) (node (node (lf 132504104607917) (lf 1153055658179723332) (lf 132504104607917) (lf 132504104607917)) (lf 66528037642313) (lf 3375481) (lf 927847082797678656)))) (node (node (node (node (lf 1597579) (lf 109959485063240) (lf 1597579) (lf 1597579)) (lf 134152365310100) (lf 16040943787) (lf 927848735823216664)) (node (node (lf 385039) (lf 1153018271025725452) (lf 385039) (lf 385039)) (lf 1581121) (lf 111830139851395719213236274) (lf 113262784675918)) (node (node (lf 7969822190145161576584) (lf 101165807665208) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1495254455082844172) (lf 3244301) (lf 100067101294638)) (node (node (lf 10994736874783047434250) (lf 1062963873080770608) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 106994141370981130044981282) (lf 3342661) (lf 109959484866606))) (node (node (node (lf 13221601413) (lf 136347764326484) (lf 13221601413) (lf 13221601413)) (lf 9076653869361651925142) (lf 131957302001836) (lf 107214597963822)) (node (node (lf 3288440841) (lf 1044923084010487822) (lf 3288440841) (lf 3288440841)) (lf 565315) (lf 974903) (lf 1117024662070427760)) (node (node (lf 352291) (lf 130855843659886) (lf 352291) (lf 352291)) (lf 942163) (lf 3408159) (lf 1080963977670688822)) (node (node (lf 1062946280693907620) (lf 1153029269094957112) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 7852597349) (lf 3375457) (lf 8855301946572114755638))) (node (node (node (lf 1122313) (lf 882793497022201864) (lf 1122313) (lf 1122313)) (lf 136902151184567) (lf 131957436268750) (lf 107214598209590)) (node (node (lf 10268876947) (lf 1071971070053826574) (lf 10268876947) (lf 10268876947)) (lf 6912811079) (lf 9445854496202495295672) (lf 83569326538776)) (node (node (lf 1368103) (lf 1062939679261163556) (lf 1368103) (lf 1368103)) (lf 1630359) (lf 3195179) (lf 113261241172046)) (node (node (lf 34637770711055) (lf 140753461166140) (lf 34637770711055) (lf 34637770711055)) (lf 7449944167) (lf 3244397) (lf 1116992771199762486))) (node (node (node (lf 9597722763) (lf 140751448113160) (lf 9597722763) (lf 9597722763)) (lf 1458346) (lf 141303419363537) (lf 107215269396544)) (node (node (lf 12282175639) (lf 140748495519780) (lf 12282175639) (lf 12282175639)) (lf 114912455598217) (lf 17249009904) (lf 900803496679899160)) (node (node (lf 11879620745) (lf 1153029267886997542) (lf 11879620745) (lf 11879620745)) (lf 16711884953) (lf 3326265) (lf 100062001020974)) (node (node (lf 1378131176212152338) (lf 1071986467645800556) (lf 1378131176212152338) (lf 1378131176212152338)) (lf 16175145191) (lf 3506553) (lf 1080969471202066496)))) (node (node (node (node (lf 2483101701) (lf 131948912214092) (lf 2483101701) (lf 2483101701)) (lf 34638441930791) (lf 68726792478797) (lf 1080953530968047640)) (node (node (lf 3154239495) (lf 936853185493450764) (lf 3154239495) (lf 3154239495)) (lf 1441187619047669808) (lf 2007157) (lf 10939531348)) (node (node (lf 10805747853) (lf 104464342564924) (lf 10805747853) (lf 10805747853)) (lf 1504262753983447054) (lf 3457297) (lf 113261241024558)) (node (node (lf 1053936882281627786) (lf 1153051258790969392) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 1876163) (lf 3375437) (lf 113258019799086))) (node (node (node (lf 1006706695) (lf 1117024657305698416) (lf 1006706695) (lf 1006706695)) (lf 35737953558553) (lf 7584211023) (lf 113262784528430)) (node (node (lf 149536802701320) (lf 140748226936846) (lf 149536802701320) (lf 149536802701320)) (lf 1613893) (lf 16577880247) (lf 819749700382408728)) (node (node (lf 1400995) (lf 1099005863165591656) (lf 1400995) (lf 1400995)) (lf 12544308436063486623764) (lf 3522847) (lf 105564659613760)) (node (node (lf 26941189349415) (lf 1062953972912341052) (lf 26941189349415) (lf 26941189349415)) (lf 7315693605) (lf 3490145) (lf 900819987475267638))) (node (node (node (lf 9740205143286557491204) (lf 1098966279136378888) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 1581241) (lf 62129856946281) (lf 107214598307894)) (node (node (lf 1253525) (lf 87970862825492) (lf 1253525) (lf 1253525)) (lf 15503843527) (lf 1007723) (lf 819738700165857304)) (node (node (lf 10847144912192639614982) (lf 936856485638996004) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 6510288981) (lf 3178801) (lf 136350985551956)) (node (node (lf 1450033) (lf 1044949475510779966) (lf 1450033) (lf 1450033)) (lf 7449927719) (lf 3211631) (lf 9150666024534118629430))) (node (node (node (lf 5167489035) (lf 720654015100207116) (lf 5167489035) (lf 5167489035)) (lf 35738356211759) (lf 132507057856721) (lf 105561438314560)) (node (node (lf 31337759301653) (lf 114360619106346) (lf 31337759301653) (lf 31337759301653)) (lf 7969930299079227113608) (lf 141303889133760) (lf 83571205832728)) (node (node (lf 12416589961) (lf 1062942977796046890) (lf 12416589961) (lf 12416589961)) (lf 614427) (lf 3277117) (lf 900825483422728238)) (node (node (lf 12282388627) (lf 140753864622196) (lf 12282388627) (lf 12282388627)) (lf 15638241481) (lf 3375485) (lf 1116998268757999680))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 109957605851208) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16443187379) (lf 1153055660864077932) (lf 16443187379) (lf 16443187379)) (lf 1925227) (lf 3383707)) (node (node (lf 94567463469188) (lf 114359947853836) (lf 94567463469188) (lf 94567463469188)) (lf 532543) (lf 132506789224625) (lf 109964250021960)) (node (node (lf 88520954929289) (lf 1044931881311469616) (lf 88520954929289) (lf 88520954929289)) (lf 5302231115) (lf 3260675) (lf 83571205898264)) (node (node (lf 1044936280432230564) (lf 114361020940336) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 23623114840) (lf 3506497) (lf 1080969471201902638))) (node (node (node (lf 4630683653) (lf 1117024657037197388) (lf 4630683653) (lf 4630683653)) (lf 105015777091735) (lf 13429734148749317144652) (lf 100067101401142)) (node (node (lf 113259295359110) (lf 1153055654421626892) (lf 113259295359110) (lf 113259295359110)) (lf 141300197744801) (lf 16712114405) (lf 131948912312355)) (node (node (lf 157234323734550) (lf 17181179964) (lf 157234323734550) (lf 157234323734550)) (lf 114363102445710) (lf 3277077) (lf 11543740462)) (node (node (lf 130303739125925) (lf 855785088431390776) (lf 130303739125925) (lf 130303739125925)) (lf 1990891) (lf 3375445) (lf 136347495694382))) (node (node (node (lf 4765048839) (lf 720654014831771656) (lf 4765048839) (lf 4765048839)) (lf 1405189058732695606) (lf 7449731119) (lf 136347495284771)) (node (node (lf 97866602414227) (lf 114358739238926) (lf 97866602414227) (lf 97866602414227)) (lf 97926681079912863791333380) (lf 13872496543863466164312) (lf 1116987275789402136)) (node (node (lf 1315106069256880132) (lf 140753461575790) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 581655) (lf 3309861) (lf 1116998272247857216)) (node (node (lf 34637904994319) (lf 127557308317756) (lf 34637904994319) (lf 34637904994319)) (lf 15638241477) (lf 3260771) (lf 100062001201206))) (node (node (node (lf 13490004101) (lf 114358336585736) (lf 13490004101) (lf 13490004101)) (lf 16711622809) (lf 1657386792662171696) (lf 107214598537270)) (node (node (lf 1677910023) (lf 140747420958740) (lf 1677910023) (lf 1677910023)) (lf 12101532535098123534404) (lf 1711436585663037500) (lf 819738703387082776)) (node (node (lf 11879637157) (lf 1153051257985663012) (lf 11879637157) (lf 11879637157)) (lf 8120967257) (lf 3277107) (lf 1117024660526923888)) (node (node (lf 1369155863667154990) (lf 1062963874422947908) (lf 1369155863667154990) (lf 1369155863667154990)) (lf 9076870068535266164902) (lf 3539313) (lf 105559559340096)))) (node (node (node (node (lf 1138823) (lf 109959484964936) (lf 1138823) (lf 1138823)) (lf 101167016476820) (lf 7449960491) (lf 3506559)) (node (node (lf 5301723147) (lf 1153011673955860492) (lf 5301723147) (lf 5301723147)) (lf 516143) (lf 9445818464106941382832) (lf 136352529055820)) (node (node (lf 7969714099905612644488) (lf 140749300826160) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1495237412451287052) (lf 3547567) (lf 9150666008041444212760)) (node (node (lf 1044936280432214152) (lf 936856486444302384) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 876645) (lf 3227973) (lf 109956800512046))) (node (node (node (lf 11074084997) (lf 8322285652) (lf 11074084997) (lf 11074084997)) (lf 135802505322675) (lf 1080994218402152620) (lf 11543511107)) (node (node (lf 1006739465) (lf 87970460172302) (lf 1006739465) (lf 1006739465)) (lf 1153027620231119024) (lf 8121147447) (lf 136352529055840)) (node (node (lf 12886220952) (lf 140750643003460) (lf 12886220952) (lf 12886220952)) (lf 16107839694) (lf 3490073) (lf 927841590339813430)) (node (node (lf 130304007577741) (lf 140749836877880) (lf 130304007577741) (lf 130304007577741)) (lf 8929278100447367282850) (lf 3424599) (lf 864791189114060854))) (node (node (node (lf 10134610055) (lf 747685508200841224) (lf 10134610055) (lf 10134610055)) (lf 12416639129) (lf 1080995317913796814) (lf 900819985864507427)) (node (node (lf 1243006692703223812) (lf 936856484162600974) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 125357547602052) (lf 9445854497302812229816) (lf 900803493190025240)) (node (node (lf 1876133) (lf 1153018272636338212) (lf 1876133) (lf 1876133)) (lf 2023641) (lf 3227943) (lf 109962706518088)) (node (node (lf 61026049810471) (lf 140753058463804) (lf 61026049810471) (lf 61026049810471)) (lf 16443547845) (lf 3228009) (lf 9150512902146787754038))) (node (node (node (lf 1006739467) (lf 936856483759947784) (lf 1006739467) (lf 1006739467)) (lf 12752142506) (lf 132507192107217) (lf 927848738507571264)) (node (node (lf 450583) (lf 801730904363253796) (lf 450583) (lf 450583)) (lf 114912455614661) (lf 210014640652350) (lf 864774699660869656)) (node (node (lf 15637815463) (lf 1062940778772791334) (lf 15637815463) (lf 15637815463)) (lf 8120901657) (lf 3211577) (lf 900819985864507438)) (node (node (lf 16174817457) (lf 1062977069367787624) (lf 16174817457) (lf 16174817457)) (lf 13282196226605860044900) (lf 3408249) (lf 9150512907644345892928)))) (node (node (node (node (lf 7158066364012550996100) (lf 1080973870054113352) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 134152767963284) (lf 130857723322538) (lf 83569326448664)) (node (node (lf 647183) (lf 114358605021196) (lf 647183) (lf 647183)) (lf 35738356260921) (lf 16577896691) (lf 1080977173353726030)) (node (node (lf 7969822190145161560200) (lf 114361558630456) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1695823) (lf 3293453) (lf 105564659515438)) (node (node (lf 1342130965958639626) (lf 1071971072335527984) (lf 1342130965958639626) (lf 1342130965958639626)) (lf 1892581) (lf 3211591) (lf 5637767214))) (node (node (node (lf 13221666949) (lf 1117024657037197408) (lf 13221666949) (lf 13221666949)) (lf 9076626847213796245654) (lf 1957999) (lf 107215269134382)) (node (node (lf 149534520999944) (lf 1062937482520002574) (lf 149534520999944) (lf 149534520999944)) (lf 581699) (lf 16712130803) (lf 131954482577520)) (node (node (lf 417827) (lf 134154378543220) (lf 417827) (lf 417827)) (lf 64327135043605) (lf 3440927) (lf 1116992774689718326)) (node (node (lf 1062946280693907596) (lf 140751448506424) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 7047258181) (lf 3408225) (lf 864791192335286326))) (node (node (node (lf 1677795335) (lf 114359947821064) (lf 1677795335) (lf 1677795335)) (lf 12416639129) (lf 131957436235982) (lf 100062001020963)) (node (node (lf 10268876947) (lf 140751448162318) (lf 10268876947) (lf 10268876947)) (lf 98531217785703672605851654) (lf 1024123) (lf 1080947480969199640)) (node (node (lf 10846928735012479320070) (lf 140748494700580) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 2023575) (lf 3244331) (lf 1117005968829251662)) (node (node (lf 61027123585063) (lf 140753863868476) (lf 61027123585063) (lf 61027123585063)) (lf 7047274567) (lf 3309933) (lf 1080963973644025910))) (node (node (node (lf 11476770955) (lf 1153049057083326472) (lf 11476770955) (lf 11476770955)) (lf 21206925373) (lf 141303419363505) (lf 1080971125838446656)) (node (node (lf 12282159251) (lf 792724804620124198) (lf 12282159251) (lf 12282159251)) (lf 128106595131529) (lf 141303889133760) (lf 83568521478168)) (node (node (lf 15637815461) (lf 140751448358950) (lf 15637815461) (lf 15637815461)) (lf 136354006106264) (lf 3178813) (lf 1080963973643681838)) (node (node (lf 1378164161762451490) (lf 1099008065410072684) (lf 1378164161762451490) (lf 1378164161762451490)) (lf 136904835915977) (lf 3539321) (lf 1116998268757901376)))) (node (node (node (node (lf 1409392645) (lf 136347495596108) (lf 1409392645) (lf 1409392645)) (lf 93696104730989123407855638) (lf 68727060930661) (lf 1116999920173121560)) (node (node (lf 5301723143) (lf 936856484028383244) (lf 5301723143) (lf 5301723143)) (lf 106115691389089) (lf 68727329415253) (lf 13087014996)) (node (node (lf 1319061) (lf 107762877497404) (lf 1319061) (lf 1319061)) (lf 12322920480632667160590) (lf 3522833) (lf 11543412782)) (node (node (lf 97318390292645) (lf 1153052358302613552) (lf 97318390292645) (lf 97318390292645)) (lf 1876131) (lf 3391821) (lf 6443139118))) (node (node (node (lf 2617319431) (lf 17180549180) (lf 2617319431) (lf 2617319431)) (lf 66524816023607) (lf 7584210991) (lf 6442827811)) (node (node (lf 1204243) (lf 936838891976294414) (lf 1204243) (lf 1204243)) (lf 46734412161093) (lf 16577781943) (lf 864785696656195608)) (node (node (lf 1466531) (lf 140753058922600) (lf 1466531) (lf 1466531)) (lf 729159) (lf 3178789) (lf 927847087897952320)) (node (node (lf 26941189349391) (lf 140750239547452) (lf 26941189349391) (lf 26941189349391)) (lf 7852564517) (lf 3514795) (lf 8855337975369133785142))) (node (node (node (lf 10268778631) (lf 140748226887688) (lf 10268778631) (lf 10268778631)) (lf 12953526425) (lf 62129856946225) (lf 1080963973643681827)) (node (node (lf 1220741) (lf 114359947919380) (lf 1220741) (lf 1220741)) (lf 13893165191) (lf 68727329366077) (lf 819738700702728216)) (node (node (lf 12282290311) (lf 1153029267752779812) (lf 12282290311) (lf 12282290311)) (lf 5973385289) (lf 3211569) (lf 11543740500)) (node (node (lf 4362477615) (lf 1062963874020294718) (lf 4362477615) (lf 4362477615)) (lf 6912794663) (lf 3285391) (lf 1080963974449463350))) (node (node (node (lf 5167489029) (lf 1152999579327774732) (lf 5167489029) (lf 5167489029)) (lf 4362592311) (lf 141303419347153) (lf 107215269625920)) (node (node (lf 31337759285257) (lf 140748898172970) (lf 31337759285257) (lf 31337759285257)) (lf 8560226109437932765320) (lf 141303889133760) (lf 927825092565123096)) (node (node (lf 15637881009) (lf 140748897353770) (lf 15637881009) (lf 15637881009)) (lf 1007643) (lf 3326269) (lf 105558217064494)) (node (node (lf 16308953267) (lf 1153051262549065832) (lf 16308953267) (lf 16308953267)) (lf 136905372803273) (lf 3391869) (lf 105561438552128))))))
set_option maxRecDepth 524288 in
private def p17310 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x5ac11b45f387d2063a2f8c1fb046117ae1a984d08bd310fc14584ee8bcb101417f45df89ae2aba2edc14f029a0b3a2e9c2d905f5174624e84e08b9303dc00b4145878205122e3c3b3147d17160998a5288a7077c2294193826a064a2e1c1310b89055e099815683f304dc0fc41f7826e07da0fac13703e9056e099815a82b304cc0ac4195826a06520c8c1350321065e09a8196858f0ad416341438262050a19ec33306790ce619983388a0717ac28145718bd615c2283c5fb0a0d16362fd858c8af317ec2bc45238bf6148a2a0c5fb0a8116ce2fd85d28b4317942d0451d8bca147224ac5f309290d2e2f9834a8b6317cc2f843818c020e022cfc6010b3d16062c085d08b2b16042ca45118b6614422b9c5df0ae5149e2ef85268a0317e428045af8bf2176a24ac5e909290e562e383948b2f17241ca45078b860e521c0c5b107010d2e2d7834a85af165c16b40078a0e001a281c503000d2bae1ec815d82660572508c4af14210f8e09d83e283a704d40e94a47827a291a527c259149d0b2615c82c882cb04ec0b242cb85720b2a166c2b90599067609e819c95d3005c06a80f1021d2b9e1b883ff09a12b960928acd86fa0c62296c3690a5a0412298c3690a62283a296c52d0be616e41c145318a621702509c49d09a116661698a1305d216642cf4a5581ca049a303ca550539166e2f9859a8c0b181c30284ea95032a041a1834115992b8e25784ca86770ccc19d4ae1812e1cfa56fc28f0e2d142e00385b30a152b760728102941b0a345064adb8666032419e4ad9895612bc1ac80f50e512b5e1448a0c8b1702f428fc58b0a3d168e30385a28acf04f42b345e194ee17822f1c5e50bc517fe142829c8ab717942ad4233846617fa561cac3099114ce14785330c0e2b562da838695a70d541a9823495a3135c55845338a6618140938acf86fe13aa119c6010bdd08c6118835704652aae55584c6959b0ff40934acb8666128419e4aa981ea093c5544ac9824e295e52b829c958f07ec1278212958b131c274845d09c12b0e50c85ee95830d9c52f4abf86660afc19c45698c0e15a255dc103157614a255eca770bd916b630385ad06952aee30385330c0a283455cc37f14dd16262c58588956f077c14e4ab58c1a16962f285a48b7f0a342df4ab384be0432558c4eb14f329e41c34aaf851e2a0a556c29105592aae1a282ea955303740884aa789ae29ba54cc347020116fe26b8a99141916f61b283848b0f160c2c386070b7e14cc2de8a8d024d2a961c180e515471704093853d8b1614f22b5c5f30ad52a862dc8a9f8be614b254ec423140d2a6e25c84b7075d2a6608b8a6e94b329640934a978b0e16fc2de838694ab29543024a958b6a0e22549c5bf0b792a4611e829c951f10dc2344a8d86860e1a545c23b09a52a2625284a7075d07860f0829c950f07ec1374a8586ea0442541c43f09d92a061c385b514c3181c299860514c116a61b183330b5129fe1b883ff09a529f607880f3002d29ee26b8a0f14de29e62da8a778c0e181253ac1fb04a208d2539c4b5050213aa538c5b5141d29be25a828d09d529b627586050c0e160c14d4a6b8b6e0e1a06ac0db01aa005a534c6010bfd1666300859894cf0ccc1ae833d14cb286c5074a6389ae292c27585ff0c0218222d4c33d020614ae2d486010a55298622b812694bf138c1c38a17942e17fa52ec0f50221296e0fd82348a7716fc29d45f58b7a16fc2fa4a598536295e2998a558c0e160a525c4d709c5051601481449473090c1b781048aab1054228452f8bea16fc297454b843a0f7452543e387c628e21c7c72905161c5a1c6c4110371074e20781d300e60652036c06d0145073602081cd02620e3c0ad838d0722050c5228a52871f04c42a5854d0bf217ec29f855502860e3c529404f809e0d622bec5df0af9294e03981cd0329294629385df0a89293e25d8a4d86e210142684a4b8262075c0ac4a49852e09da523c079033929162a9853e8b2716cc2c94a438a9e14fa2a1c5430bd615ec13c4a3f88ba28fa520c131077e050a51fc409084928f622d842c947700840a0c13102812886010814782620ee40a344d5806e2882266c4cd069e13522e7c5eb0b9d28e60288164946f0a640f345018a02001a238c3e108e21142292c5250bd615ea51ac3d508c20fba519c5210acb17e42b24531820a143e2878530859f0ae416745d9853209da286c50d0bb1153e2fc854a8a0b14142a741938816064a2aec1e70a9617e42ae4a318a9a17ec2aa456788260672284c5090acd0f4e0f7871680730ae401c83d30599154e2fc85528a2f16cc28b4a2f8a2a163e2f5858e8bab1754516c5eb0a8528ae02880a28b8b0ef401281468a27144c04044358a0a17141ca443188620e6421a4a29826a01040e6815a944f146c055c6070a6502a6054800f015528265048a02944b00fc1ec815a9413281c22e8a0882a3054406f8216878b12641e284a894470a742f885f30b09114e0f18744860b105422942ff860a0d3417f4a2185720f3c1674a1f86e6044a50ec3730229286e2db8a198c0216a250bc6010b6d28563eb84230fb5284e183830e88af0d24275445588ae0e8422a43fd89d6045e29d85bf0c1d043608b83510219052e0a583fd030d28461b782410991283e1ae8386941b03bc093438386d20e0a505c1310289) (q (ReplayFast.packedGroup 6 0x108c27384e106fe0dec092831104ee01bc0488b2e8e870dfc2c7456f941e16dc1708748829f283c2da8a770666023c3a3825d093a128424f84a3029e29ec39b86250c4e091c202856f09a2135c25580e50b5a13a41ed84390a0d18ae50785b5015616ec2f185b70b3e1d4c211874308d510ee02a80ff0c550b4616882d915ca1d5a16bc097016d088604b8124829f128c24f84a1093a283c2dd85e30b722a7c155833305ae1cdc0748103066e053c1f4822109be11ac0f18724844326a417989aa829f16e454f80e90206032410b814f029a041402a85b50b4602ac110834515ca1d5c16c82cf06010b5e2dc8a9f0b6a29dc15582e1080a134425582210c4a189c26b84e9087a10e421d850701ca04142d6805705ad08862dc8a9f0b6a15a40748103020a032402a8213031a07cc0aa8220951f063c180820b15a51d2626b858f94d2286419c833d09c6138401382770846107c2bd858f058d1d1e3a386c106d21d623a3c36306ba1b0a3a1c0b501662be41884741941616542a4473f88021332169c09705a51afe35f81248e77098c08647178b621322291c2d90649114e1bd831087d7017c0798452871f00d4165435786ea100413584d285fb0d7415f8a6a848b01440b240eb88a60d5c269408f8e861d041ae82fd0e76283c3a4838f0e8e128458082c115e60ccc39f82e3011e03ec25685b90b6216d426485ad01de03ac12280cf0a4615ba1c7c74305fa1cec1f5874108022a640478375141e16dc50c835d071e134424e871706711d1625a8afc87d7023c06e83ea8e7b02240598a8f06510fae04782fd0e761d143a0874907d6019439e843106620b2c21182bf13cd2aae2cd85b115551ca627d84d287d71d043a1835d05fa1cec3a283850b721d242d8808f07d6114c3a383ed09421ca2229c37504d6044a1f5c7430e82023c07a845285fb023c3a183eb00d20bf256cc20f078a085a39fc5b90b621ca625684c6871f12ec1c78b108c5718ac19d46bf868e0c6217ec7410e92023c1b9835d0e7a0e142da85b90b4616c435f87290e8e128458082bd15b20bf4180832b07d21cfc2638097060e0d1418c4ad985b22b8457a47298b6e286404783ff04ce1ca2315c2bd060118a61ae84db870a136655c85b4886b03cc57443eb8e861d043a28adf0e8e0d741c285b90b6216dc534808f06e618ac314874909fe1284580873d0862108c16189f909c2139c19784d909b60b6413b8ad90af6131c1f5843496130c7418d834715f30df40924adf8e861d141ae83850b6e29a43a4873d0846101458a808f093a099c5994a9984ce023a394cb09143d1afe06e808e8bcb012c0c344f780b62c7218acac30679023e35f808f06c61d02047c7410e920c543a186bf0bca039427b852b019a032c06483850b6e170450c851f0672023c39d8717857e1cf2047c45b025e18ac314812300f6023c05b873f011215d61958b1889ef1afc072845b0942128c27b873b0e860e142968a7b0b72091c2cd8a9f0aea2b7c176858115a212cc1f745e58e861afc02d873b09ee17943a3840300aa0e145808af30b6a16e415e80ff0156168c2d882ff09920cac1a28ae50e7d179635f805b0e76100c02a837104ca1d0c1c285b50b6e168c50c83390bca0af419583010e7e1cf404b8af489ef12742508747149e1d0c229ca7b0e510c56097831509ee1c5c0f88453121d14ae295833c862b0c543a142ed85da0bac19b8a98862b1afc3a483850b722a7c18a812f01ca04040648b2102462c7c57c4b3389f61332598c31106f6138218ac7430e9204bc35f83850b7216c418a874709fe2bcc2fd80ff0e522ca6126891a862b0e142db8a690b3e16d4055874504ca0c52584c37106aa0d5c1808b0909a10c5635f805b0e7610141b8805900ae03945948055012e02bc39f873d05b2108c18082bd06292ca6315862916520494268837f0232046c24e84e304ee2cbe2be80068ac30d1c08243e782c212fc1f340938976134a047c0b7017a024c047809903ce142c2b04b2d809201aa572c0e5012e2b92595c60b01d20d2a594c4bb0e52135c5914adb893a2b6a24dc4bd03fe126a55cc0ab14ee283655c8a0c961f112c19245b38b661732571c4d7095a13a21fec095051e0ff40954a6f94de2af4508452f961e14bc571450f805a01aa1d1c50f0c2107f61d184a881ef03dc0fe4b27961e14bc5084b25883e1382591c28d160e29ba590c4d709821afc1b180e50b6a16dc2dc8a7714d22a7c55381050e52293c123849d0ade138c2bc8276963f00ac043800f00d52c761b483ed05da0bac1a3834502020cdc2634b1b895a13aa571c24115c52c6616c8326962f0afc5804b1589ae138257ac2d105b22bd2589c165030d2c462558ad0961312745844b0f81d209040824b0d895a2b42169c2d30631284e1f785070b9917961b885e506060af41a98a1306712bd657a873e961700c41654aab89420fb45554b09857a0ce22e4c0f90b912c1e3078b058a7604aa581c0ab15a92c062508a1b941e286c19c4a6b867628645354aff895a2bf626b84ea95f7108c23345eb86e210142f5830095f31cf43a487450862108c42c4af787d213420fec1fd018d2bd6183831895e71284578c38514360cf2577c3e502c92bb6516814094a7142c2cb4a3f878e0b32295c52b0201180628085208bf7128450845f98412) (ReplayFast.packedGroup 6 0xdde0f180ba86a70a3c38f422580ee067202cc08f09c601620c6c3d10951016602c86c10d861b2453d86bc80b3089402c87590eca1ccc3b184d7094229ba02cc2250e8e01640c6875f0eba1cc425783ec831b0394047835306ee1ce43b58241095e0a342b685310a66088c02a805b07a605543a7840304ba06321bbc0e50666283c2da85b70b7229dc4a88a690b62128458084ad09ae13a452585ad098e0f6c13b83b705c60fc42e7857a86a71da439a876704a717ec2fa8a0e844b023c02c82250d821b0c36486c509e629ec12986bc844b023c02c874706a6138c112425384aa0a440f782ae844b13dc04782530ec21ccc3a6876501ca016c130828d096a135c2798721012a16a429b85390a7615ac28e860f09e2100426684a7086e02ec0ee81c5044a07cc2458275082610ca129c08f06ee094c279805b0b7a09a42da85c10156147c072808f0e4616442cb82ae8b2307742c880ba8e4703942d48a7b0e4d0d4e047805906a6095425d872f0eb61c8c3b0472f89e629fa391c4bb04aa0dc431580e509e6283c2da80ab0e4614be147858e86a71d1c1a984f78ebe1d6439884b507db0a345684353811e1d1c02c83ed0ec21ccc14680e506a60cac3aa8751012e0c1c09585390b4a0c6c223872087db01641f6837686a70ffc279837104c229fc266835305f60c0c1e784d980620b3a1f6c3ff011e13cc1b88269070e29fc26685b50b6e17041a9849d143229a428f8339057a0c0417d805506562ae439c872f0e5a135c04b84e1061602da1bbc76914f61cd216ac11709dd016602c808f0d861d9416a84e30e650b56072814f89ae12d41fe872081c3025405d40598e92023c02c814f06ee038412a89a881c30b54070838285ab283c2da80ab14ee136450785b514ee29ec2ef871484a71cac53d874e829f1d1c16a814f0d821b2450784a10b6a16dc2dc8a7714d216c420f414f811e01643a3852f09ee1d2c1c180e500b60fb42dc85b10b362a7c12982eb02020d1406484c7093a053a27bc74700b2283c2dc85b10b362a7c27b874f141e16e42d8859b153e13dc2db85b5094202ac0728743024a025438c452f8ea61d2c398805b07da14ba3a9ca0f0b7216c42cd8a9f0ea613dc3a747538b6217ec395805b15550b5602c874705aa1d2636086c9141e16d453b85df0d750b5604784e305a9189e04784e38522127e0fd827085ab0e0c2da80ab14ee1d24072808f070616d44a88269066616e454f85b714d2167c53b80ab09c612ac2d682b7141a1ce4312872b09ae016c16a84e90a62040421c80cd01961d4c24f84a3072a15cc12344e381ca0e0c2dc8a9f0b3616dc53485b514ee02ac50687390e56135c02d85310c4e138c13b857b0ae2091a313c49d15ee0bb22d4c2890b1f025409544e7849626a2070c5b514ee02ac3a4405981c20dc43a3808f04ba163c36187590eca1d8c02c89a90e65016607284a10c5e0b841208a11164e16a42f685ef00b2032c3a180ab0b3e29a456b84e70ea1163e3a380e106e20b8431386c10d921b1c50784a109ae163a313c74701c2023c12e837106a20d3c4c6862693530d441a7898d8522296a2c7c58f0b6d189e1c185b5015629dc3a48951070616d453b80ab141a189a4a8cab90e6d189e0728a0f0b6e29a42cf85b501561ce4312862709422c04579802701961d4a2b6c56d0ad614ec3abc60b14191d2650687308b2f09ec0958591812a1c5221dc3c908220eba070c0e10d821d641c185b514ee1d7c2ef871e829f07ec10940e1811e1d1c12e80e10eca283c2db8a190b6a29dc055814f06720cf415e80c9087613642b7c29103f60abc1188167041d1366506873888770a9c506873903f608c4569820f02d605a4180414f8eca283c24e84d90e72053c14881fb055e0b4611881670421053e24e845b149e13d2070c74701c21b0c1708a7b0d7a283c2db814f0e910aae2cb8593058d053e24e84a1149e1b1a070c14f01c20aac26b8751084613842fe8a770bbe1c82155c49d0942293c3b140e1811e1d1c07082ab05a1107e26b84ad15890b4650785b714320cf40658339004e0ad4534859f0b6a02ac17080e50add0aae250849d141e16e454f874704ba116c072898d05a103860a7808f0e8e097422d84f5011e0a9c1558a0f0b6e29a450c85b514ee086417084c1097610ec19c833d09ae0af401384e10846107c16385910b2615cc2a385c3048e293c2028a8f00aa14c40708349047213a40b4845d12a115be3a18125012a15bc273c62309cd15be04a871a8a271404289443b893a293a0a7c08f0e8e09740a7843b0ade1cca315c40509a515be2b782e1154e1d24304456f893a12842b7876287470e8c082443b941e16dc5348a190b3e16d4055814f011e1d1c12e80e5135210ec19c833d056a009c065862b0c4a1d4e273872c8c57283c2db8a19067a032c19c8027056a03942dc85b114d2167c2da80ab0bf61d5a21dc0e5141e16e454f845b093a1284168c9b505a204040648337042e10c43a985db084627aa168ca0f0b6a02ac2d182d101ca16dc50c843b07d218aa4dac49d141e16e454f810301920cdc10b85db136926a650785b705c21d244c6c49d0adf1014266414f811e0aac153814f0e6603a422d84d7154e0a342df8b230c120df42cf84310ea2108c18880b11319053e3a3814f0add1d5e318875309cf))) (q (q (ReplayFast.packedGroup 6 0x116c07e466186c20dac40540fd8cc2034c07e4723893a299a07ec66101fa1c8c386866104820dbc07e80c90ead1c8e0648723154e182450c875315961c02391c0ef095e0324120872313d614a405585a90f3d1d5e1468aba8e7701dc04340fd8cc203f439d870d01de12bc4da86d487930f24254473b81de0a3439d825d0ad51cee29b87568ad7090425785b10ad6284410f849d03e6084a332c29f124d198607e866109c61b82330c0fd0cc2138c3ed466181ca03f427184ad09ae15e61fe877481fb034c07e42ed85da063a292c429075d0bb62f2806a81fb03f4256836709c61b7c07285330ee503f629280fd06ce138c1c285b5015612b42bc82ed0f8503f62568af3162e03f2176c05b05d914962718524806701dc01980868a4b12b41b383870b6a29dc29286df0e862e0a292c52506ce0e1c2da80ab16ea1dea2c7c20b134915e65ba86ca8a4b0b8407e8af2869703942c740fd8942125416183330a4a0d9c1c385b90b62131c26485b714d203f41a583d707e217342bc827714950bb61b383850b722a7c2cd8a1b057e0bb417484c3068e14b21c0c6610cca005a0a5c14b1006052c3fd84ad06ce0e04568452589ae0d9c1c38495158216dc1628a1906122b2c08c82770a4a033a1c0c28f0f0d052e40b83810295139e09680dd15650e06096838109ce2aa22c5c2bf13d108e611c82ac87030374555812d04be130427a82b303ba0e043eb8aa7105618241b084a114320ce415f873b10210e0606e810d00aa01ec1b383870b161702184ca6914320d84250833906120e0250dc2bf1435052e0a58709102e03942568b8f89ae0ff43d2483394ee2bfa0a5c14b102e0d9c1c385b50b6e29dc50c883301922b2c57f828f0f4120ce26084f50adf092c2b74309861213820a5c81706ce0e1c2dc8a9f0296032457987030fa6094e1208adc829709741b383870b6a02ac0a587d30b521e820a5c367070e16d40558b1702961b8c2d486d68297130412987bf0e6a07a40a48b6b15b20e5c0a58b5902cb012c0b2481790722e3c3888b91025a20cc5548373102e2c9c15f833112592e4606987de971f20e45c6c3830b6a29dc41c84ad17060a3c3d54b8b8272083a5c4c28f0eed2e1e1bf8b85812a04a25c1cb5309d52dd6147809515620dfc0944b27871e2dd41654a57812a0a0c52b812a959302ac53b8b828bef09fc0728243164e28442f685f7015616245644a59850e29641bf8a6c959304ac059829c957703a455d4605895a0a1c14e8ac90b060dfc3024b83850e2e0658d837f14a92dfe05c851b16fb02ac53b812906fe2c6a5bdc30b131d08ce11984e096f3037439d4b77810a2dd606f8122886b0d4421a40c7840203c4063438186660e0218dc4ef156a0c6a030c0f300c2043a39dc0690e752dce06e82630221298e256828714c52d96534859f09422bcc0648b6496e30afc3b349a9895a26a2593c36f164d2c5e1b28b16964703bc591442f882610ba5acc25d16b12cee1478b3a8bd312d42f44b018772050a382c7530e0916a607785a8892b0d745804335866a12525b7c4d714e50516098814494d70d745354b6d89ae0a1c5404b6b842e083c24c84a886ef016c1bb4b6989e60aca5b3c34f046d2d96270837b062201ec09149f184f60ab24f7c9ef1326117c4f84b6388a20ca221ec43d088e19125b0c2b905760dcc1804b5f8692049a5aec1ef05651d261838749141d2d6e1ba82bb097603d41ac442f834610ba5acc14903d2063a5abc66b057e19c25aac1490421174e19585d28e3b025c04a871c95e70d9c5794b5386fe2a92326c3cb059d192e325864d075d06a603b81a8944b04cc512423982da08e2528ca51019d2d465a48a0a969f290c0ab4b4d83f60a4a5a5c0cf14a228ea5a4c5110a8d0826104811d03652d1e05f856503e92d162a4850d08492d0e3c584470fe12d0621e879c967f025c3c04b3d8812109a59dc287051a1db20f3c46103cd2ce652181d8966f0374097416382c608da59ac03f15e92cce01f815c815b01e40564b219486050a58fc24d05252c76207819496331184588c3d507e12636028898c83b301040ec8af495f307b427a4af78a0a056a57ac3dd02b52a6622d8a9895d30104570c3d902b52b7e20a83e508b1115622d8454948b29140ca4ad780a202b2569c01d14152b1620981a3148d2b0e1de8abd0baa109a4a8c3d50772254455ec02114152aae09681229547111c2764a99882210b2547c437065129be19f834715460e121e3c031078e0bdc1664a5b8bc616ea527c51f0b8109161f28244943b0d9c1c346c588061b121bcc0b311790ade24883230915034e1b384da8037006c52a812b06f2046c08c803d0696034c15b86008e931d242db49eb86de040a4dac4d707f926a626b84c9157a13a24c6c075014d25461f8887d8b021522423c35106aa0c02416c3b91416290c0ad476b896a2b423b4c323065d0c6e183831a8ecf128456183388eb702cc45d475386ce1d4a01bc037059d1d4e1b0836f0e011d3e1ae836306be1bca382c70506d220b23a4c59f06211d1e15f833a8e870a3414787728beb13242fa8384835306a42b3473983d206ea391c36109420c52364c87d108e02d445546c585b20cac181459784fe2a5c14d459180d2095c07a8a1c8a63095425d872e89ef128426443ed887e13ba1e9c079002d) (ReplayFast.packedGroup 6 0x6c07d80dd074e23841ad81fb03ea244c25080c30671006e30b860f152628740fd8913026e006c3a987010b321b0a0fac0071035033e0ef80ba8187009c06181f51466033a1d3c24f14b90c661e08a0a861f0d9c5648ad481c3077c070430986ce17d214dc28304fe1dea092c0e50249087e1418ab6829b0d9c11f8596801f098c39c4007843e182c00380fb001e053411f86570cb61ef41b587d106121f6a0a6c00f1232182a007c60b053608ec00380f5001e130406e81fb1006083c1e8814d029213e41d384a9097a09d411b873b02d2291c0b3830703be1c82183c89510ca02bc462429b800e23443058287095a087c14d830703ca198426485ed0bde29dc5be859f15fe13ac058827906f61374229857f061e14341dd8424860f12b430283430631087e003860b01f61c5c25683e3060e037410f823f098a1f6c32b865b06121f4210fc49d043e135c30b84a114da182430887d109be167c2c485bf16460a741be80b10621087e3ed80ef043e07cc10a81490ec90c1e305871707c6001c1b989b1047e1f6c419830700d2285436287cc9363182c38b891987c6130400784f9000e098c14989b091a31274401c0dd158d1c5e38b80068ecf07943d2460d812a0a3c5be460b801e1ffc30587b3154e183c29d860c8c17001c305871781ba095a305c00f0ffe1f841b5860b0f661fcc15f84a10672169c055860d8b521e12305c00f0fc20dac3ff87f3057e128419c85a714ee16ae57f858584f6127a14dc287095a296414d83430e2e161212bc0f500d2095c50f4521812a1482173c36b057e0ce426182e68a43025c368431994461322183c097060e0a1c30b860d0c1e169429d8319068e04aa280c1df01710c2625084ad050e135c2d58a630c2e18243058a19061216c44dc83390232046c2648027019e0c2c14c852116fe0244280461994ee185e1438afe8bef07ec5aa45ab850e20ca169c30705a516862cf8a691661149e28d80ba883b07ec12682128067052401943c58b0a0a7218ac41d14a5049e121836f095a0a1c401404381061722003c3c50e1a0f1430c8617001e1bac36187530e020ccc25085990dc212bc11f827f01de132418a87670bda009c05585ad024e04ac02181190236001c29380ce8b3312840fd84ad050e2bfc304860b143216c44dc84c9019208ec294c149041d0f16294824301ca16642d083c50eea1e7c25085f6878b090c07283c48b430f143d445998a52090c00784c1025e162e27c8b288a53003c29482410f6608ec3ff81fb07362bfc3048a19011e05243f9820f019226e22a8c275169a09ca294c00f0ffe0dbc2568529099217b453b839b15fd14a625087f287c70a0c13f87748207142c2a8401b848603941b784ad050e135c27583a10c16183c2f685290a76132451c81030942006a1e2c1df14ad0e860558a7717010e6e147878486ab0e5c1d04209830a0f8c0c74203874a0aec1d48b62801f0824096800f04be0acc101882f03de0d5459388150662162a1aac12d16f1080e104812d04be037400782b309ce0a54101814b06aa12740ba821686ab108c096825f1231080e104800f025a097c5ae400f8412037455584e70056015412f800f105e0d8409684c109ea080c10b807b16f2052440a8087057e01d42cc8829054a0d341aa8b72854b0ca423a83268407130427a800f041220bc24e8202841b01d44c1420381ba2aac03d825f06c204b40f78b79055a205413d82bf0672169c2d58a770b422c6c1bd830e801f082412f84c109ea082406e8aab09ce13041cd82a50522003c10b82030056021c03a820d09421d62106c75900d2176c390874d012a0afc468400f81ba0e6c55584c1001e083410581a504e908365b5820f08560832101c05f02922dac56c8a10801f130406e839b0522139c555802b010e1cec00782750406082c1e284a914230e5c5894985834610c24c1c04901450e6e09682ad021a2aac1cd827290bf09740f482b29023016c42f420984ba082210fc56d051a087a401c4c90bda02ac53b8acf14a90826104880303d21d92401c2090e1a0a5407e845b0982284427187db0482200c15387a903c60a244c14803930a078c3d447398292085a34ec2ed00c6063a2f2c0e507f90f26147828d0ee9083613681b484130834250869f0d3a1c0424e83c91022108c22d82950982097410485e5023a1ce22f2c25d05a2200c3e8420981be036421881e916aa052450882090332104c00b842d07861792508c4f5056527ae1798a3e93730d84565420d8792083408e829513721ce602c81490e7126e6408842308b6130421884f503d209744f5420d841a204422d84c109ea2522106c3c91022108c106845b098213d448cc91905610e861d0842c86f3217c1bc890e90230a5407e42d185222ab40fd82d08f0f137c4ff43a787320e9c25443c984ba1e1c40883c8934b06b42184811852a085c0a480588f0f09742608787045e12741e4829501fa108c40889b913d60a8c4f184e3134927ae48c82ae8bcb17945ac4817830e05940c743c984ba205a1cdc02b03421cea117c39b079108860728220845b08bc1168358936b2bb42bd49a5934a0a3437049a584820a3c3ba491984f620ce41985fd1629205e408829501fa108c3c382b30246250c0d7843090231e1c26084f487370e6c1d3842c9007090448c4787852a)) (q (ReplayFast.packedGroup 6 0x17042c4808d0fba090c36285ff0eed02363eb80f10b82147c2dc8a9f0b6e286418a86e306d201843da86630cbe1f4c1c086c50eee0e4c0648af106760cf424e80e301ce29343df80bb05fa016c160808d0a2602f21c9c73502920e043e987d7062a1b8c1b48061042e1f2424e8a1b0f7e0dc41c943818fae03c42da8a7700c21ed4255846915f90cf6080833d00b6127452687be862b0e043eb8061029a1f745c480f10b6e29a450c85b50f920c543e94393880a1ca21c0c7c90fae01843da80f10b6e170428f85b9153e286400d87dd0fa60e04091807b05361dda1c0c2650192037437180e506d20cf417e833b020212743df82bd0a010c563eb835d0cc6197c27d845709ae2a0455880910116046425584b109661aec24e833909c20b141dd831482232a7c1e240f1941e1f4a030c7d700c21b8c1b483870b6a15fc3bb40618fa61f2403087bf057e0cc40968b271259018606e8373025a01840918735010602141c080f104be04420fcc435022900160028003043607e41c9815c8dcf0f7420781cf0dcd17162e289610356228a2e2c1af035a22321c8c54f0aa628a41c885c491a3234c42482e5119d161e0a6800681af03c406b8586910b059c1564239825a08e2362c1df0d89139e44280af10a10d3e517808083e307c40f2890e847303d412f8aa909ce0d3c11c47878f0e280a462c9d70986273a432c741058d211e1ba826b0c5520ce00e8b330fa3290c505479d877a2af23a3c74712c20eec4ae474787820ef44f34743838a112239dc4d715051ce61b38b0c8e4712ec53a4719825a014c38b8b77010629f238bc0dd0b0f099c54245838b062a5c2c38a7706822b3a383c4a707861332155c2b50555102e20581968e03175450546fd9672282a373c15b000606520fac2870afe07d236fc015001a021a36ec46108c6281236bc30b158502e61c48a4f01711b4e2a08a0a8d8b07943bb434786860d1c17541278942049a35fc41304e51aee1ba84ce8c0301040e1815a844712d411140d18c0203421f6c28507d9078613e81e0867f0cfc54a4661825604a41a3834906fa0dfc18f8ab509e10c761d0831d0b6a137200cc01907660c2c17282c68427198410986ba8cc3053433080d30e29084e109830f011d084e22284e30e2906360c682128cc3164438f866109421c9a330c71f0e420d8438c8a1b0e351866143845794ee02ac22b44dd951a04aa19fc5a30156137218ec5391606169419f831c8c1b0d7419e460b86ba0ce2302c35f0e8d01861b980608a570d8c295457f851e02ac5c3857e8bf301e451545f5850e298222bc12902560dfc22b45ef81ba096a2c6c58d0711096e1ba80f504b617b608984bb03f6083c0b482368b57135c2bf85b48b332ae454a4597941e16361d085b4898f0da4072828f0142131a277c0ab14ee13b4277837f16bd162e53b8a948b0b0964268457f94ee02ac14784570a5d15be1fb84d28ad32a8408044e589ae13921a8c25106a114ce551860f01422c12280c0550bd5131e581812a893f2a4c1c1444586d2136a1a8c4bb0422133426783510bf1107e1478aa287af004400a82bb01460c9a1d0c5a30156025c0958129068e2b3219ac0e502550c262798261055d0b9e1b383a115a9026e04d844514a50a6e04a850084af0dcc4238112829b03f459b80fd025e131c19a814d047f0d9c20f414d86ce1e6c1c385b90b3616dc50c85b514ee0534401849f093a09ec25684eb06120dfc53782570f460b9c3ca414d86ce107c14d83670ef608fc0a683d7070d132e1478afe898f0d9c1c385b5066a18343c5433586ce0e1c26385b483e707cc19a44c794ee16ac1b384ad16762b420c6c18d041d12be09f8b8a87af12bc07785b50b7202ac2b485b10256088c265827900820f6457b857a84630d9c1c386190b6903f614a812d0462116c07e83d70dfa0a5407e80d30dba12b41b3858515a112563738ad1051e1b2a1ebc231025a116c07284ad06ce14cc072829501fa1e5c3cd8367070e16e42d885b7143216d425083d7098d0e9e04b85a301560dfc1bd86be846304b41b38231074e1b5c20fc60d15a90e9e118836701ca0e9c25680d30a661dda1d3c23106ce130420f838709ea16d42db8a7714320e9c2b780c915961e8220fcb8d046304b41b384c1092a08c41c384f50b6a16dc2dc8a77143229a42d8857f083e128406986de8aff15bc0648acb0bbe1b4a118c495025a130411880d30dcd08c614881fb049613d4118856f055e059c06482110e461c1a24ac4e3092a138c0728367095a034c299877a892b0d9c1c385b90b6216dc53485b514ee107c1b383870b6a29dc250874315fd0f5e1b38333159612542d68027076e0f5c17183f1058e13de2c685cc89bb025c58440f781b203da05dc05b01750f461e8891a89930ef40a144c5847e090c370446985061dda1e8c3d1121d031e06b80c688a7296c23443e3827e04f413743a7895a0a3c5c1405381ba2aaa027c053009d0dae256830886b70d8427b410d86d62dc200dc35b00360e9c1268295098213e41e8890f03f60374107817502190f4614c892680370e9c121828700361c3436d83d10b6a02545be43d1941e1c1a1d3c4c1052a162a1adc295050e130427c8293125507d62c18ab68187025c3ce401b852a130414384f912560a4c10c86170c1e2a4c50e86091432) (ReplayFast.packedGroup 6 0xd44f5409b813e026a225c6c909ce02cc27744178162212a0cdc44b0336105a1e2c2bb078903e607c815f046d181e0a48208825304a430c45f78502181a2c2c4bb0b0912fe193809687f709342fb43af87f608420b1c19b03320ebc00b84bf02c51d7e0ef87a68ea712e425b85128ba70ffc15e85d28c7b07ac31e473b87fe0dc42e94129839204a237bc295167512f60a48b5507f72b6c107416182c2061a1cbc39707f6205a19bc8dd123e0cdc4924469850211a211ac4bd046918f6200863c8a57250c0d7888a895f118c49842a9855224721e2c329012d0d0e2818557081509861e284cc847312bc130881f10360d0c06982390f890d0e295881a84c312bc40d8a9514ee2ae43e2826106860a441588797104213cc2ef881c8687206c1a187e5025a14ae37b8369070e16d42bf8796895f1f941a1c8210f2e0a1440d857f0b6a12bc1c3860f068614aa303ca73047a181a39ac43f16810c9615d8325012d1ca6100827083fb0e5c0fe456b887e178457d444f889e283a2b0ca77152612ba129ca9f0ad60324129436d86da166c54f856105d102b6024832301591c9e22e8b3c8e0b0eec01182c68e03241442b80b5110d18de03886368dc7135c5914227844e0d6222cc459110d1b7e382875306ba0d8c38546c5942e138235dc36706ba20d2122c24512e1109e1de8701084d1a6e0e2869a8d3b071434e422b84562bba1dfc3bf14151a7610d869b87ba056234cc1c1163913de27b83f08d2f00c432646958982122427e4677838a2cd2333c43f15f5198e31c84fc8cbf12241984399872e0e64228407580ea28aa1afc35f157d0a8e40687930546204a291c6190b690a8e2918a0e82270a8c09782a3052607ec15182930cbe03d408f827500f211045158b670225197e1518b1e871b11442aa838c8cab00740a08b4900b9194e1ee88328c971504324c01d0281190e2048ac28c6f103c0e786368c7312ec1494637966a28c40ca463583be1d9a061c0950185149e0ef857f012a149a184c3090c92190c04b820307ae0cac31c83a907560aec00a83a5073a004405183290b7a10dc2da8a7715c6192a184c643012e080c1eb832b0c720d9415d801500220e142da86530c6e028c55c83290c6a11e414883088ca7190c101809707ae0cac31c8365070a16d404b82bb002a004409480a3151d19161b38a7915c518f60a488168407080c31dc0150022028a310c6210cee078c31b462183ca077c32245ff80ea0c8c56b45b387660f542e385b307e1160e23c87688a630a1c2c1421384261c821b7c0290a61094e1b78252888301e44c142038406025a04dc441013515ae074856a8bab002434e43d787ae025a299c36915b9137628d851d015616ec26e453187822192278c3bd14151166499830b12590dae1de8ad285a70a1439d42d1851e14ca12fc65f0d6503f60a48ad8814b27cc4fc845d13f5025e22c83ab05a613041ce84a909e203f41b5801500220294329825f0022005405283ab05a613041ce84a909e203f41b3836b05720b441c285b9153e14c435286210cce025c1298337116114c616984f1075613041ce84a901fa0b4425080d30ca9097e169836b09820e74006801501ba014c12f808716d60694139827b0b1a18f222cc45909e318f4169445985a613041b5801500220534052809709f222f221ec4a113510b4e2ea82d3087a19d429884d706d6116413d82910c86197405080ef096a2c1c278445985a617541b583a9002a0e9400880a5012e190c22c828f11991756169836b088e190a298c2d30d6510f6169866306d610f4359828709ae2d6c2ff861a887b197407782870d66135c2ea42d38cc60dac21e83a907560e941ce82d3063a192a169c09709ae16341c48b23063a0a1c2da85a30c760b4c31b86350a6218e231dc31d0c75113e2e0851f016d10f61978011002a02941b583a9074a113c04b843d11a91a4e1db8a128d130dc4180427d83be09f4548431d8142111c147831c81cf0284073466f8b6a29dc5b7466386d61abc19f84470c91197e250869e8ca7025c45d463d800e1a2a315c37104d218aa30ac35d143517fe07285d58a66190a2b6c069080a2d82295c53b0a5d0dae31e836b0c2a1a54292c369070e148e2bf85b486d71a5434d85230d320dac118866e8a471a6c2918b5b0ca5148e349835d0a450dae34d852b0476149434c86930d2a12841b5452b8d2a149434c80fd06ce14ac06481230ada135c25686df03da27c4558456d8a4a1a64344869309420eac1ce84a907521a5c2168423065e27da295c5250d321a4c57986948a4b1a6c349869514f6194c5ad8615070616d42bf863c8a4718f4145876a884b10241de84250baa2b4a289c42b0a49140605888ca89df02c442044c384f61ce2257c38709230d0457e448f84be0e4a234c0e900b60db411e81118222041222bc2bf132108e6148823887db1d7c1f68764887704a4538422381de15b411143ed941e16d42bf872685a3092c168413b827604e40c343c5897212dc248843b091d0e4e06e84ae87030324295433d8656148a18ac2f505950b0619b892e84d7252449f84c31235090e170806a82530a1c277411586ea09ac08a40f1895a0fb2073c28f0251038e0468a27053502361418b8480c31f7c03087b5011a1f743eb84690e71023613283150dc601843da87d701e2)))) (q (q (q (ReplayFast.packedGroup 6 0x92c2f88885075d0db6016821684c313cc39783ff04c108d62518b24831b08d40c6436b827e04e4108436588ba265a1acc265042d08d60ff823486af05241cb8b6a869f1274196c0c9042d09a62628268862b00c418a4039876600e20b1c13d02c50c86132863c86330db42dc42d594ee0b5218bc5fd0ac2180a182c4a509350b3644a82cd13390bb620b884485c721c4422830b10f10b361858990858323841608948858f236c05889a0855f0abc38742b780361c3a114c42309c9089e1148226855f001c37d42a190a2240c1728906853f12d45958b6e84d31bac12087b2844b271c43382e51381082615d84be83a311cc0e84107820e24020f7c1cb022626f20f3c2e10661075e4de8113124507461f081be838b0f842aa41a7830e0f9440b4107820e22ba0d2c2ed031d024e12c809282f3172411b410b8aa61b9a084c677038a1572083c0b310a503060e28af480e30b84166406f90fa2c62036c02900d9011620a804480db28b418c40458342089200cc0190242249a01cc45d1621006600c8039138a01c401c89c50bb6226c435804500de255c44d806d10d5011601c89c500320114038c2f5139501164e98039138a226c00c85db10d601bc4ab886b05c2272c17989cf015e232c2c189d508ba254201cc019008a0b8406081071136262c01c89d313960be44e783b7015a25fc03880b1119604244ea86990aae173c58c40ad879a104c0d3843280730b8414f83bb09ce164c01c80b10bae272c03888cb015a25fa083c0c102ea0112060c045113600641708957078203044e981071316272c17c89cf144215242c080b11632232c4ea810988de1da2083c89b0032011406089d312ae272c240898512fe041c4ea81450a7e153c2a986e702da25c2083c58302da232c4b880d1872214fc0a24039804600e2060c9570782008c170874109cd02b617c80ad139e1b244ea4045913621ac022806f816a262a022c04500de272c24089a480df0114435889b0046006417089d30616139c2ca8519015e020446580711396249c4bf85830226059c0cf89d5137e25c40eb871a808b21ac44d801905c2255c02289d300db272c037806d139e13bc29f8553015e232c2c18ac5124e27544bf8113081e26fc0e8819480db12041e1842f12fe02bc19788cb064605bc134404592ae0c2c1b7401983de08240f780191316226c15782a1056e116c4e5847d08de273c4ea83b7008a14542e78505139e0f540bc8169135e0fbc4b8869d0b1e2312022c02f0162232c596832d02d20c5c1908971038a03ec01180b1119601241db81a5107e249c084810b020e239c1ac84ab00da01f41c485b514ee011458c85cb0b02153c2d785630d361c140f3840d14e5011609982b506ca0b8c15f85ad008a0304068406d8162232c0368080856f0a84157889b03de00644c582b70a7e151c2a98517139611bc4ea80b111960c1403e8699058d0c1601180b11196020403882c7888225fa15bc9570782008c50542af913607bc00c89cb05420abc4c5832d0a0205ec15b42af8542226c00c895713a60c2c4c5845b13960cb405888cb0646190c4ea41ef8032262c3da889a80330a840f7801880730d3c16340198542116c00c89d3139611e44ea840902ea255c01c82099616271201cc6d71135006644d82a10412116c4e5848708f2275400c83170659006620489cf07aa0ecc43581a50032271401c895706d610944a8853f0a9216f42d785810b6a11241f781bd94ee132a00cc3d507660b9427b801880df01c403781bd12fd0a8619889ca853f0c2c4e582f5138909a64ea863712e1091610e8aea8413274c0f7c48113950706170832c837b2b1446541a5834a07bc4c581bd0eee082418281c103be0a7a0dec1ef037a0a444df82af04aa0a3c14f41bd83de06f44df82af04d20914144829f8f32001c3d341bd83de249c096898b04f60a7c150835708021cfc24e839b037a25fc04a88cb0152110415b8079031e069c2b3439b8eea2ae42fe8a4b0f510d5e4c582450ece09043d38095037a232c4bf87630882181a0f7c1ef0412249c08988cb012a07bc3bb82090f32001c3d383058c720d5a0dfc323060906960d281bf131618d43fd81e30f0906fe0d28209124e044c0df88ca841326fc143839a837f069404a87770f32001c3d389cb0c72211c19841a58862249c332898b037e09a415782910c56232c3cb81bd12fe110410481a7034a1e4a3cbc7a50f2e048444d462b84d2262c05989cb10d60cc417c81490c5612e440b466583d210c218dc095167d09163e380070fb107063f380070ff906fe0df8007063506fe41181e30f3106f60de81bf03820912218c4310cca274a3dfc3b90fa11ed605a886a8f2f02c405a89cb119621ac198876905f2275423089ce8f27226c0db898b016202d4465844110d5199633283ec8eef04bc49347678df2001c38546658ec2108c3a842ed80560bb216ac28b0e890a9e14780e7088e0b52150c2a1054d0aa657c82b085430aa41508664854f24544d782a7134d0c6e41b81e30f4d0aa615489be8133111c04c831a8ecb07b427982ae8e8707b45b44509945a2c02122c9d5048a232a25ec1fb09790e5628484430729195601f86548e4f144c0f58149033206d22d9c45d0b65088e14682228e0b0f743a146c987661c9a277c01d028d139e1858704813f) (ReplayFast.packedGroup 6 0x34a079c09705721cea075c369050e127c5a9860f09da10dc1e280890a460e2a069c0150c360fbc184409d94ee0b4a047c4d70bed021e53d8060802b0f5c04780dd002a021c2b68330810f07ac04380f2802b099c1d48015073a10b4237847f08fa0f144c1809a811f0374133808707520e74219809d011e0f5a04ec3a9002a067402c408f873a0ea4219856d0662100404383a9002a067421e808f02ea026e1ba80ea811f06dc01e408796b6003400a83a504060c84043405380a600f202cc1b9007b034c096809b00b20d740a7808f070e16d414384db0a6200f411d829d02521c5201ec09b029e023c143805906ba0e1c2da8a7709d612ac01e849d0bea0df40fb84db0206027439681310bb6085a098c12300f60fb424e805906ba0e1c2db859f05820cdc27d84df15ce0c4c15f872a813b01641ae84db093a07dc1c385b71432032406e833b0d7a0af41db80550bd6016c395409b807a12740a7808f050e01641ae83870b6a29dc27584ab03ee10ec21b86190112026c1288585099e100427d409b869a0ca438e403d829e023c143805906ba0e1c2da8a7709d612c425983450bea046408d85b90b3616dc5348a190c32136c21d81030c1a0ce4064802707da1384091803d026204dc31281fb04ea00cc477403d88120eec15a835d14a6026c283803d013a1774224845d03e20bac15541f780b20d740a7808f070e16dc5348a190b6a186421d8287020607dc24e860d0672009c15a83ed09ae006c5b68ad109c218c408d8119096612c41dd840914a6027410941f780b20d740a7808f09b6088c0fb86bd061e0eba0fbc14f011e040c00d814f011e01641ae838704461b1c0fd85b514ee0a1c5c184b1096618cc31884db0876040c1f684f91292244c25181f7072a084a111c059029e023c081835d0036200c1d741038206088c40183ed093a01641ae83870b6e286419c84d714d213841dd82b50c1a009c0a7808f0b6a0a1c21d86190afe2db456884090116024408c84b30962188c5294223829e04ba0f8c35d08a5053e2718103820618a402c410380b2283c2da857f0e29016602c86c302061d8c1ba826701ba053c39980f50bd9053e1f680ef029d040e003875080b301643998103025b135c1f6405981f601643134103896a08a202cc29507da023c361862d0c5e135c02c87330bee011c0694059811e04bc00d80590ec5011e26b8363066608f4111829f0eae16fc591804707be032c066811b0206180202cc6c300b2023c096824b0e9904b602c808f050e034c0f8825109762b9c24e872106e2135c36180e505a214bc3aa85d30259092e02d85270e4107c6047876109f607c202cc29500b2095436180d306c60a4415883ed09e61d8439085df0c122864125425391b6137c46c4117883e045c330424780b60c642de42298bca1c82069c75901a6166439840d381a61b041b48229070d034e06985ef0eb9034e069873106a60b9c360814d0b221d2c2de82298b6a15fc38f41e983ba07a44f7421384261c920f6c99306ca26520f4c46113e9076e06483b6834b135c18b84e0825b14d429e8a190c22124419c4043810a010a029c4e300a503ce0a481ba81330a2c04c40db83c6199a029c0db00a6126c3ed405381b6094c07984d70eea0a3c04a80530dc20cd429e86110bbe01840f68095051e0cd429e86110a6e166c32b865b0cba1964260825d083e179427687cd06820d1425984b1088609840d287bc81e7036c129825d052a04b41b483870b72166c079806109e61d9413d8ad109560d1453f85250ede016c3b882e9057e1dca0d2c05b05d61a4c17440f386d20e1c2dc8a9f0b6e29a426b84c101e61dc4211822909c209dc24e857b0ae2091c0a4832d0a65055606680cb0a0504b6096806100a60552096c25d0e8604b41f786ca82ab1b2c079c4d70b162aba06dc59901b6094c35986b10e321c34146825d0f5202542d4853903d2052428e855b034a20e40f1843f06ee076c40a8155080a061a06dc0db04a603cc07d81a584ba1d9427981ed0c7a10040a4843116b217540d2850f04da14a2079c59901b60a5426b84b50bca2ae42df8b230c8218fc3d287990f3e16742fe837d0232046c0488423055a08a206dc59904a6097406d8743025a03ca06dc59904a6014c14686d50df21c2406d874481e72a9c307853b0b521b5206dc1e30ad5035e1af834f05f9014e12e812d01b6014c38b848f01ae1d0c04180f30406005a156c30d04ee0b1459742a9860e0bb405980b510fd094e15482530fb20acc38580e91076135c25a83fd0f4d094e15484ad0566094c3ed86e109ae03942bc425384ba0aa41598767000e1e6414482530b510aa615482b30dbe0e1c2da83e1088a0e5a154c14d0552097442f84f503da0ab413d82e685530acc36f84ad092a0acc20684c3029a097415442b383d20374096825d05660d5c27a449b87de1dea229c4230d8a0e120d2c1a50365094e1298536887b0aec04b863b0549031610b80c5042110c625c83710add10be1cc832885530aa415640db810a036c555436186c210f220bc825000e20ea20ac8a509be229a206c0d30e250fbe2bf8a94846712b426b84a104660d6a1f0c57f0ef10f0e429885d09be21621dbc36901ca15a41c143b389b601821d7c4db0e6d0e6e229838684c30cac130439789b61b92125c1fb0522)) (q (ReplayFast.packedGroup 6 0x9b44d14045924605044348167018225bc4d6803f00d62744022897d035625540ac89cd013e232408989bd039608740ab81bf8c96153204fc0d11386027c4e4416782fe050443481ab12aa248c03589d1008a25f4060896f139a0566277853f0a9e0e4451281ef11910506491806b13a201144be80c112de06ac4aa818102fa27341ec83b9028226f408981cd119105064d68955039608745908158818301ac4e8816d10d2272423c816701822324057810b9132048449140c187ca17fc0df805880d705240a0896f01820674035820d021621a20a0c06b018201d40ce410b818206744c489c912aa19dc52182aa818303041ee83d502810306085889912aa074c4e6816f02fe25bc060854d0a8228ea060c9ad00d603044aa41d383a621a44e48955077213bc2a4858103ae0fcc170865f13a5075e02989c90d2a274a085c1d310d227244aa80530556068429f854912fa1604085896f02de27341dc83d50366274c0eb83f3098213f20ebc2e105ca0e3c4e141d3830227344aa83b900d6050c29f816d12de042c220897c828327340b7896e827305044aa40c18a96075a035c8c903a6262403580b310d101ae0e9898903b225544e4806b0076012c4b780c10a9a15040a289c3013e2c044e6406b93920ab40ec802b03a626244aa8295139a0a7c03581390056255404e8077002e02fc07d80bb11ca00940a3802514a10ab64e481d3131225541568173139a0ee418a89c3028a15242c081e716310ab60e98989119225544b78041018215342a0814513860bd4198429f85c20bd41dc8b191386173401486d283a7076446482ad10d206844be81d30aae14140b6829e855b015446481d912aa21a44e481a112fa074c2ab8a2d055713bc4e6809f028a270a0ecc8c911320aac0ce818111320aac0ce816d12aa273444c802112de1efc0ec42ab815e21a214fc1d912dd0a5624189d2852721bc1858872852306cc0c7428f851e28044ff845f13350a3e36e899d08ba118c4cf41ff84a2034c0ff8210851b21b44ec82e513b90a2e37787b7088a1ffa09cc139027a027208bc28f022d0a1600e86fc84c3047447a409b84ce026a12fc0bd0a3a16ec1c4425d8b4a0c7a02fc05f002d0966041801684ab121c23e819c82070dac081416187f20582125c0530525066e0da819a826309340fc4013802604c208bc0a1088e045a109c44d042508a6435887b09be21e2111c905116602cc42b415382a6067206fc0df01b2005a04bc0d901be025a109c2dd07ea0f9a104c1fb049e083a0b0c25902c1080e4828887016222ca0f6c46b14b60e2a0f4c1ed03d2118c4f7412d94ca182a043c053025e021a06aca87026e0352043c0530dda011c38884fb056e021c381812314f603240308a6703f612741a84087825a021c381412d8406187407b830503f6094413a8209094e0034042812c841300cc10842038406014c3764203856e1c3c0a682ae8297053c02340ff8fd2052c400403d81fe00f2006c00d0079066e0cd803c83f312f401e400f801e00f2098c131007904b6096803c825304a401e41f787f600f20f8c52b007907ae1c6803c81fb03f401e40f381e600f20ddc5c5007906e65bb803c836f2d5401e415182a200f20d8c1b1007906b60d6803c835706ac01e41af835e00f2042c0850079067e0cf803c8347068c01e41a1834200f2041c083007905260a4803c836b10a401e41b383d600f20cec1bb00790666215803c82a7054c01e413f836600f209bc1990079049e09f813901ba099c107404780a6067438487fb0d4e1aac41c84d7024e01842fb80471055049e41c819d0e1200f40fd87fb0aa220ac0cc8127106e12ec12887a509f6067401e86a9025e02545bb88bd145604da0cec17900c203bc25a8b8f107105e606e8163807a07ec07f414f87de1e82081c10309a1042e2a7810a81ff0524126820e808703fc5a8805c801b00340214137801a05e2098c00d0e4d04b60068162825300343a94103801a2a6a079c00d0a2503c600681f881d7003421a40d5801a1722069c00d151102ee00680d4802f003400b409d836a00f204cc4b50131025e006813d07a5005602984f8801b003404b8053002a027433f86790ce219ac25086150cd2080c069833c813b0c2404b82b9057602ec04e86a50d22077c31d832904120a942ba847908ae1a1a04ec09d002a0d9c1c385b514ee0a1457f40d3886e191400a40bb87520e942288015013a0d9c1c285b514ee02ec07886b6817700340298015013a0d9c1c285b514ee13fc1ce83a9085a0eac254862101760b4c35040bb86ce0e142da8a77057212844f68a0701760b4c34640bb878a022418580b8813b005400686a30d720d7405d86b5070a02742da40bb802a0034351835d0d1e1ae41d5839d0952025c01e81df070e16d42e08a770a3e034c1e2833d01121a1417e80bb0192003c30f40d3886e135c14284ec802b0034029869f0d5e097c1d5839d09521a2c00a84f9012e0ae44f682bf13fa0cac34140158d160034357825f0d66014c1d5839d09520ea4356842d09fe2a72008c2c7114d003606980eb00a6080c0798683002a0034008806b020604bc40841038cea016c08184890612077c097885082070c9443a84770612077c43140eb840603cc02980eb0cd2034c02d8015001a004403582b9025e2d5c42a40eb81d6) (ReplayFast.packedGroup 6 0x221c0c0816d0f3a24c447c853f0a9e11041ec801711660104574815d043202ea018c017033e02b44828701126605ec257402d802e00b4101819f002e00b410181a3127224cc023888711e200844908477126a10240188937084e116426a812280630ef426f8b45077d00b60238017110e24840168905158a24cc0cf88f1006224d42048939090a24c43ce8ac30246152422c850d09aa171c26f8936806311dc49c402d805a005c0a481dd008e06742368938805b011c0ee80170e0201bc0168935009200c2037c0ad02f6053a018c01703ba1c040ce8071006201ba016c1dd0e0200b409140178342241449080170532245c0f48938802f005c1068077002e068401980bf10ae011c48280a901460b7c0288b0f11f2062449c810908e224d205fc1a1120a06a4499845b041e071425740178342005c4598905044600cc0d488f11266132429f85410a9e157c05f88f900822ba40ab89310306245c10d821d122209b449440bf924205c40b98917095e28da00bc077116604f40d489330342241411181c30392071c015803311f224d449488f102e2012c0b9822b034e132400b891104322d1c29f40bb9166080c44380af10ae05b447c81d5049624a2038c243026e03ec4788887027a005c05f80710176237a038c021169500c638088f1110e0f2c01881f9078e01c44a8893083f311841e3893083d3099400a41cb83f2011a037c8f1127224b423d846d028a0f04498806f1269053e0f4848d008d03c60a780f082bf011c0cd815e82c3072c023415f84ae0a2c16d40f78292058407b82650802061c0af8139027e067420981ff01e50be60d9804681e303c416d42f780860a2c00f42f58cde0e0a179c14901ae010c18984d085e30a2c19340e791a2039a069c3e301a507fe1d681fe85df105444d42e1806a0b3a164c2e105910b2e17082ca803f0c0c00f42db85f6007a12bc32b003d093e179801e846f0bd400f420985de007a0fcc403003d066e1ff801e80cf019c00f414f87ee007a0a5c2f7003d03fe17c801e81eb0bc400f40f185b6007a021c371003d00960128042810f0e4c0784061847a2dbc07483a2808f021c03081f9008e053c1188830810f066c030c14f01fe07e4023808706d20e1c2db8a19050e1dac0988060810f021c0a5814f01fe07e40a7804706ba08c41438ad10ed612ac03080f51006037412781fb093a082411b88270bb605ac30a816904ae007a0fcc14f008e20f411f87aa829f011c0a7804706ba0ecc1288047141e16dc50c835d03f106362608af30e72032413d818c8627101400f405f8366052402f8137027d028622380a085ff242c42d80b511110b9617f801f05ca218a16cc89f1086228417f82d8861f23b442680b311510c2642e875b12190c1e1b9801e8003241449a893111fa0004478420f926624d422f890484030804107428d851a039a032c689003d017e032805e85cb263c1728992860b219c46380af112d0c06180801e85fb00541e842ed87b220b2112c2ff044a007a175c54302890b66172801e80c7018c00f428b85b2007a029c053051503fe02980fe84d3014c13442e980a60c6a173c0530cc50b760298b3a85a3014c33642c780a619f2162c0530cf50b0602986728577014c3f142b980a61eba15bc0530fcd0ace02987ee8563014c3c042af80a61fb2156c0530dd10aae02987b0854f014c3f942a380a61fda14fc0530fe10a5602987fe8523014c3fc425d80a6201212dc0530fd5096602986ee848b014c375423580a613ea109c05309f907d6029878a83df014c3bf41d980a61e0a0ebc0530f09074e029876c839b014c36641b780a61ff20cdc0530fe9059e02987b282b3137c4a14117878611fc42b40e785fe007a034c069003d028608b837f0142045c07382a706f614e41a2825c828305240c7412f80a61e2206ac3cd08590306055802f85060d2a00fc0c1003e050401782a2803f014c00f84fb066224e2069c0d50e45007e02980c1003e04ba060c05301820fbc3be401f80a60504060815906ba283c2da85b7015629dc2cf8a69141a059c26b819b01a6193c328828716da10ec30c802f01ba2b441be8119023613ec03083310f7212cc2588235087223ac04884230622007c529419b828217bc15141678182056450785b514ee02ac0a08a0d103217bc3e14159818205640a085ef1019034e26d87c0805f03040b385ef005e1bd4378828706ba283c56885b5069202ac29786ce805f00bc40780e5141e16d4055852f0f2900be12881fb09ae0734340878f022e00bc0cd821301a606da0e6c3830b6e28641b481308397100413281490521059e0608159141e16d40558a77141a15fc3b741598b321eea0a0c0c1046208fc3ca40c180a603043f0410b80a604ba060c10b01821bca09cc08504b1042e06e8815100e135c003881304b61ef407784b507fa1e42060c0c10f7a08f40fa87908183202c07d874f0f2215fc2d38130805f20241f7878c805700ac017819c80030ee451a85cb0b9a154c2a086990002051a058c14906b1027e0298b4280d7229446c80af10f1017e063805e808b01144c4806b119202c4085406b80d627444e489d308ea1da2022c045119201ac4e88583139101160228899018225bc02080af10d205d444c895500b200840c0817d139a26b409c853f0a9e091457589bd0436))) (q (q (ReplayFast.packedGroup 6 0x1ae02a8160805b003c3cf81df011d005e05082650292005c06c8200802f00dc13282f90292058409d81870096003c07d8139033a1a5c00b80bf021606e200bc03704ca0be409d814902c2061c0258035094a067404080930086005c0164035801e03ec0a880c5048604e40218035033a01ac081401382c200dc13282f90292061c025813b01620bcc06f84b9096e004a050c0a10036003c3ec87d5070616dc2e08a190b12052417c80150ef21f643e5800f03be131c10f89990f9e08ec06b806e8143003c07d824d008e0be408582fc808f00dc12882f90276011a02fc06f0151006e00780fb0216006a00bc2f9006e09940a484d3007a0672007c017001e031c09380dd00bd003e06e826301fa052417c800f030e063c0fe816302c9017e1f581610272017a027c3ef0f4501061e48167052a1d14307853b01de14bc0eb4017802e09141f781cc802f042c00b8001000a028436a806f03be149c17c890f00aa013c15040178216010400b86130b320be402386ca802f077c00b82f9121d0106085800101c201bc14380410712077c2da83a10da1038608582f901c2077c00b890e81c316f42da8a770db2185c36d4041821602a429088ab008222f200bc283012a000426e804101c20a6c02a807b002d035602a8030817f063c0c3804b0485028636a80a10dfd00d601a8152816b02d415b40bb8086057a05ac007036d00a6497890f11f623d449f88bd038600a417640b388b6079a023c0f7008d00c60188046813b116c197405f80be011a04dc45b01a9025e12a8046812704a402340138026011a043c45b03d50206079804680f30a94023407788b60d52038c45b045d01ae0da8046809f120c023403d88fe011a01cc473008d00de2008046806b0664023402d808603c200cc10b00010016002824f003200d40d9802c8033042c01b801905c200f404e8005049e08dc0a4804f078601ac49e894111e613bc2a485810072251423a839880d7001411b824f013a00f40858037009e01ac0238257091202a408384df00e22422035c10b006e014622d8234809f042c11a825708ea02a403b403780320b841d8803d013a05244a188f51292249c0a184df0a8500d601b801905c20e7c0418035007a0014127823701ea03ac0878087022a0814109806b127d00de00c803d021604740074019806e052404e819d036600141978149013a01641048081085e00141d8803d049e08dc07a814900f2028c028804f03160814035801904e20b9c4b24081807a020201bc03d006e0206091800f021500f60408499007a09c2040c3cf05c202ec002824f046e1354091810b046a026c254403d829202741e782e100b204f405d8005049e03d4125813704da08d404984a9092e00f412680f901bd01ae002820901ea0524035824b044e0842035c08100d6011c04e8005046e0524137823512ce11742318969129e1da40d080b481030ee400cc081000a093c104823701ea052405980190106068405180510316025c1374019800a02a4191806b0102027412780f5029209c402c80790146011c089804f05ce006450481430a8a15f40ac8278816701ac040809d000a08dc05f8235003202cc2a18142817f068413a408180d60274002824f046e05240ce832f042a011c08e8081064608d41474081846a0de2035c09d000a093c11b814904ae02ec05483b1079e085405f806b0102122413080b48103067408e830e80d708540358081042a11e4244814301ba152408585810072251a035c081091201ac08e89428103116c0ce811d06f20c2423a8a410a9216041f883d5010102fe05f819d023a041c184830f148215142be827909be24ea05fc45b08f212244b289cf0f0e27fc43b8425140102ee04e814905c206cc0ce40b591822184057888e816708a417780af04a50276002809d04ae0f2c104864d0012002c051842d014f1044194409d800a08dc197848108fe1934004800b006a029c15440819172216c059890a800b079c0408004812f089c1254005829200141648199033902060d981e680ef030c45a88b90b6622da038c11709be02cc45b406f84ae011a020c489008d00c60cd825705ed00b613180690281005e0a4801680430a3c2458046802f112c09f80791456112c09f80010312074417f802111ee0f744768901033a11f4023818504760fa420c801708d6179c2c486490a7e15142a7857d166a2ccc0f082768043112c09f80010312074417f819d08fa011c00b80b503c6220444181bf1669005e0a48017089605242fc813e802f048c427885110820004225819d027e0624426847d03a2011c17f81e307ba28ec29f854f02b600ec04b400386de23d2000c939046a052400181b3013a005c49c846d0002130400a40178292000c0d9809d08f624e2002c0350595000e016800308b624e413282128007005c01680310006068c48288f1110e28ec2a2857d1242176448b4003805a00c44788017110e24cc3ce85450afa00b449989210006108c13c4003802e151c28b85450afa14fc2b2854f005a00c4478819d110e0084040804111f2000c498817f122e0014488892104da292449440038a8e010447c8517002e00b4018888711e2008404080030a7e153c5708aeb0432092c14489288083005c09188870082215c05788b300a2025a020c02d0062005c0ce893311e2) (ReplayFast.packedGroup 6 0x278c35f8012808f05e4021c003002200c40038029021600044a1890f003e01ac0d18273008609d4116824a8083000c44b830b138100d600c8998804b000c5bd8994803f01ac037401b860e01a400f4011800600440038047052a08fc0fa4011803617bc0208011004a074c553860f1526283c0ec402580be000a00dc003003609640e6805f0489007e00f80050601006e07d810b0035008e24e80b08037000c00d84c1000e02d429281f48037006c03380008037000c0728023051600640008047008600d402a80ff009200a426b8943004a099400c801b09a6022425d86e302cd0096001802906d20e1429685b7047629a42e880248093006407d829500a614b425d8a8a808f000c003825c806b0004189804e804701ac00040038046000c143801902f2092c4f0800500d605244ed836f12b5000e0858001000a01ac00c892f0292000a011c2b70472283c1ae85b71432008c09882b880470adc1c485b514ee008a012c0190999008e02381ee8037029c009c7070049001e0038077002601243d34007800e004e03280150036004c01485870046246c4a18035055a012c12081f7055500d6025826b01ba03f2011ca1d0b6e00a45b240138026006e1f78231050e0e242dd85e30b6e167c2da8a77005200c400d801707aa2db430c8afd006a06941be811b0232024424983b5061a0c4415a80230c8e294a02fc3890b76178c02f406580ca01de05a8077025e01e40ec4077816a01dc50e81bd0b6901e650e85b70052128457985a1019201ec0a6812280ef02d415185ab141d0196024824d00ca01dc13186d480ef01943ba84d7006217da032c23b00620e242e08589053a093437b404f80d60192024c031005e01242f0804e80e326644b1887502de194c4bb406580ce0014145806480df0a2c033400d814a0032035c0b30019019e04e800c80c7026c006406183da003202fc0db0019016e1cd800c80af1cd40064051810e0032027c2d30019013603b800c809701c4006404995f60032023c5e9001900f654c800c80731cf4006403788aa003201ac439001900c60f2800c805f10fc006402d88420032015c41b001900a6211800c804b28f4006402188ca003200dc46700190066028800c802f11ac006400f81f6042a006c019001e0da401083870b6a02ac006849d002e006c13d858d154a2d4c19a811b14be0254048802503de003c00c800d093a04b415a8a6701f6042c00b8615000209dc037857b05a20552012c00f00320da41c385b50156006c13d8335012a005c0ec401b8032005c00d83ef03b1006e00c8021002e09c40fd801b14f60ae200dc00f0032003424e80fb0216299c0648271040e082c394812300f604b41f186150586000409c806f0152006c01d88a9089e00944564021801e03ec0858019001a127400b8021071216d42dc85c1000202ac2d1851f058a0b1c1488a67025a032c30a80c9019a0b0c0378123053e01ec2cb82d704420cfc1d38ae50e9209ec02b811b08120f6c1a2827103e6294a010c01704b5006600b80b50042006400684a70052136405d4029802e0a9c14a82b7001a12741af80470b4e059c16a81d68043005c0148021054d00a6042807b002e0abc00c8055016a0b5c28d83a104f6034c16e402180320154006849d001e03ec085812301ca0e0200cc161002e02d2006c017001a0b0400780fb02920be400c81b704ca00dc0b08151017e018c01a4019801a0be400780fb0982005400c81f704d100662568017001a0a9c15b829504660d840868419086e072c010400d82920064006802f001e016c1b483870b722a7c2cd80290476085c0648101068e0be42f94029801e016c00b802a8033003c07d8019001a00bc00782f9005a016c00b80290292025c0c3823b005714b412380e905720afc155402980560034002800f01f60be4016805b06d20e1c2e0851f00f6021405b8243011200ec0188039029204840144031801a003c07d8085048601341b483870b82147c02d807b016e022419481c0805700340e0800f01f60be401e802b048601340248078805f0034007805b03b61072016c00f01f6012c0b4817106da090a00dc01705d1004e1f7812e80230fbc0fa400d801a004c00882f106fe003c1b483870b6a02ac0448124802300440064013801a01bc008c017001e135c0fa84c7053d003617c803100de017c0098015002e003c1b483870b6a29dc00d84ad09d2027c017800f06d2005c1c385b90b6216d453b8b1b04f60f8c256831d03b217ec250835b03a6004411d800d03f60632009c06f005a005c017800f06d2005c1c385b714320c7400981d88063003c07d8018805f0fbc158402d802e0aec18e81ee8037005c007812f098e0aca00bc017005a013c0168067001e0da41c385b7143216d40558017003600bc3d680610c3200c40614067801e00b41b483870b6a02ac00b802f0f3500c601880bb00ce0af42ed82cf14d60f3c064835880c31854302849d019202c2016c017003620ec01680470fb500b600b800f005a018441783630f520a04412800f01d208f404c81df105211a406a811080c300b400780e9047a0da41c385b9153e01ac082402d801e005c00d80fb10761b7c1c385c10b1209f43d640178036003c00b802d00c21d7c0474061802e0bd4007402d802e003c17a8017001e00b41b1800f00c2)) (q (ReplayFast.packedGroup 5 0x250a002c003002e00141858013125d005e009888a801f0024000800f003200560088031121e004e009810a801f000403d8009051606ac0d0800b8022001c018801b0216002c02a804f002a105c0f8893f11ea23fc05c84ef00e614fc2a9840a8017001c008803104be02f438687a90182146a004c00101fe093c004800b000e004400183e900620c4c00a8417071216ec2f1801708320c2c16682e3125e05bc0bb810b12ea257c07d86548017000407f80090022001c00183e900620c4c00a84170d76225442280b900b601840b78177005a2244142888e80130044003807b07d200c41458313082e0e2405c825f0b76178c01c40018292000408f800b057a0024001800700021ea43d18587025a008c3d6400b800e004401880250012003c01081af004e002c0b6802a801700240078021004e001c0d1802904f2002c2bb8981072225ca015c16f01ce0b64057800b10dd009e0078021034606bc4e08953118e0c144bd816d01a225b2010c003001200844e08953118e0114045802b008206844bd819500da155a010c0030e8e0004004802112ba233c4f380910116009c44f807f015e282c149853f030205b42a789e515c225ca013c003005604740d088e9130229142e140218012002e00382790af615dc5168553028a002a007c0110002044c00480211382254c4dd827f001e0894433816f12da00fc5a78144801f00440018001022626ec13f8953138205f44d58587028a15142b9800f0491008600380110002044c00482790af615dc5168553001605144ec8021052e05f44d94021828a1924437400b92ba002c44681bb0342064c4a5400b800601f4185819112c2068c4a540098022001c00082830012002c0108027022625644ec82eb1375009e0088007006200964c3898f05d62532010c01105060004010811302ee05d4146402180220004018898f056a008444980e3010604740d880750066046c08c80a311c626544b589790076009c09983428043000c0088031131e0ad404a828300fa01fc01280ad12f204d40108539011a04ac08c80ed0a1615640cb840700c500860018011006200940568979131e0c2c28e85e3019e015417283e902d600840e7896a8017002404a8029002200c4461817702ea039a004c095029200a400882830002002409080428013002c00480a28017002c326400980121932021c003000e05240ce811312b226ec44e89df00fe150c27840298022001c01888c3117e231c0148279030215ec28488d28053001c46388bf109209e400e89b4803f00c400840078032001a009c01f00d6006a003c003000e010c133804700060044014824b0dee) (ReplayFast.packedGroup 3 0x300d60002001c019001e0024008800500ce0524003897713f2000c4b181dd0992151c288803713f600340a5817f00e221d44db800b003a00fc02e4007801e004400280670292004c02c898d000e235a009c06715be05bc006400f8012001403383cb007a003c4fd4009800a019c0a4896313d2272c0a285450afa0022008c005003e019c01a4007800e030a007c00700ad002e11e80108013001c13c4003805a000a002c003001e0024000828b003200140268015035a068c028800b003601f403f810b127e23d447f8947028e103c29f8553005e0652002c001001e006400480050026)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17310 : (runProg 6 (evenMask 217) (s17310,get4 s17310 0) p17310).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h15 h16 h22 h40 h63 h64 h78 h79 h84 h87 h90 h93 h110 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u26 := (R u90 Z1307 90)
  have u29 := (R u93 Z1466 93)
  have u94 := (R u93 (R u90 (R u78 Z1551 78) 90) 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u110 (R u109 Z2313 109) 110)
  have u105 := (R u110 (R u109 Z2314 109) 110)
  have u101 := (R u110 (R u109 Z2315 109) 110)
  have u125 := (R u110 (R u109 Z2316 109) 110)
  have u77 := (R u110 (R u109 Z2317 109) 110)
  have u46 := (R u110 Z2329 110)
  have u112 := (R u110 (R u109 (R u78 Z2359 78) 109) 110)
  have u106 := (R u110 (R u109 (R u78 Z2362 78) 109) 110)
  have u102 := (R u110 (R u109 (R u78 Z2364 78) 109) 110)
  have u126 := (R u110 (R u109 (R u78 Z2365 78) 109) 110)
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s17310 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5783,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u93 (R u90 Z1286 90) 93),(R Z7847 u64 64),(R u93 (R u90 Z1286 90) 93),(R u93 (R u90 Z1286 90) 93)⟩,(R u84 Z2672 84),Z3875⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R Z6917 u16 16),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,(R u63 Z1579 63),Z2882,(R Z4598 u106 106)⟩,⟨⟨(R Z587 u16 16),(R (R Z7334 u16 16) u94 94),(R Z587 u16 16),(R Z587 u16 16)⟩,Z1887,Z3317,(R (R Z5042 u106 106) u112 112)⟩,⟨⟨(R u84 Z1034 84),(R Z7612 u40 40),(R u84 Z1034 84),(R u84 Z1034 84)⟩,(R (R (R u45 Z2312 45) u46 46) u47 47),Z3613,(R Z5544 u87 87)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5826 u102 102) u106 106) u126 126),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1384,Z2746,(R Z4116 u126 126)⟩,⟨⟨(R u15 Z320 15),(R Z7022 u40 40),(R u15 Z320 15),(R u15 Z320 15)⟩,Z1658,Z2958,(R Z4680 u106 106)⟩,⟨⟨(R u110 (R u78 Z712 78) 110),(R (R (R Z7364 u16 16) u40 40) u94 94),(R u110 (R u78 Z712 78) 110),(R u110 (R u78 Z712 78) 110)⟩,Z2029,Z3412,(R (R (R Z5426 u22 22) u87 87) u112 112)⟩,⟨⟨Z1124,(R Z7687 u64 64),Z1124,Z1124⟩,(R u113 Z2511 113),Z3675,(R (R Z5573 u87 87) u106 106)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z6715 u16 16),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1423,(R u63 Z2801 63),(R (R Z4403 u87 87) u112 112)⟩,⟨⟨(R u1 Z408 1),(R Z7081 u64 64),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1746,Z3052,(R (R Z4960 u22 22) u106 106)⟩,⟨⟨(R (R (R Z904 u20 20) u22 22) u26 26),(R Z7393 u16 16),(R (R (R Z904 u20 20) u22 22) u26 26),(R (R (R Z904 u20 20) u22 22) u26 26)⟩,(R u43 Z2213 43),Z3489,(R (R Z5467 u22 22) u106 106)⟩,⟨⟨Z1152,(R (R Z7776 u40 40) u94 94),Z1152,Z1152⟩,(R u49 Z2532 49),Z3764,Z5677⟩⟩,⟨⟨⟨Z176,(R Z6792 u64 64),Z176,Z176⟩,(R u90 Z1452 90),Z2847,Z4498⟩,⟨⟨Z512,(R (R Z7187 u16 16) u64 64),Z512,Z512⟩,Z1837,(R (R Z3179 u46 46) u64 64),(R Z4997 u112 112)⟩,⟨⟨(R u84 Z971 84),(R Z7475 u40 40),(R u84 Z971 84),(R u84 Z971 84)⟩,(R u43 Z2245 43),Z3550,(R (R Z5499 u22 22) u112 112)⟩,⟨⟨Z1210,(R (R Z7807 u40 40) u64 64),Z1210,Z1210⟩,(R u113 Z2602 113),Z3826,(R Z5756 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5797 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u90 Z1341 90),(R Z7852 u64 64),(R u90 Z1341 90),(R u90 Z1341 90)⟩,(R u49 Z2682 49),Z3882⟩,⟨⟨Z300,(R Z6929 u16 16),Z300,Z300⟩,(R u15 Z1589 15),Z2886,(R Z4624 u102 102)⟩,⟨⟨Z602,(R Z7339 u16 16),Z602,Z602⟩,Z1949,Z3324,(R Z5047 u112 112)⟩,⟨⟨(R u84 Z1038 84),(R Z7656 u94 94),(R u84 Z1038 84),(R u84 Z1038 84)⟩,(R (R (R (R (R Z2459 u16 16) u40 40) u46 46) u47 47) u64 64),Z3619,(R Z5548 u87 87)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5845 u112 112) u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1393,Z2764,(R Z4329 u22 22)⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),(R Z7053 u16 16),(R (R (R Z350 u72 72) u79 79) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,Z1670,(R (R Z2993 u106 106) u126 126),(R Z4694 u112 112)⟩,⟨⟨(R (R (R u15 Z748 15) u16 16) u47 47),(R (R Z7371 u16 16) u40 40),(R (R (R u15 Z748 15) u16 16) u47 47),(R (R (R u15 Z748 15) u16 16) u47 47)⟩,(R (R Z2048 u101 101) u111 111),Z3432,(R Z5444 u22 22)⟩,⟨⟨Z1131,(R Z7734 u94 94),Z1131,Z1131⟩,(R u113 Z2516 113),Z3708,(R (R (R Z5579 u87 87) u112 112) u126 126)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z6742 u40 40),(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z1437 u20 20) u26 26),Z2810,(R Z4412 u87 87)⟩,⟨⟨Z459,(R Z7141 u94 94),Z459,Z459⟩,(R (R Z1778 u102 102) u106 106),(R Z3075 u64 64),(R (R Z4964 u22 22) u126 126)⟩,⟨⟨(R u90 (R u84 Z920 84) 90),(R (R Z7397 u16 16) u64 64),(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,(R u43 Z2224 43),Z3496,(R (R Z5471 u22 22) u126 126)⟩,⟨⟨Z1158,(R (R Z7783 u40 40) u94 94),Z1158,Z1158⟩,(R u113 Z2553 113),Z3773,(R Z5683 u102 102)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z6852 u94 94),(R u84 Z187 84),(R u84 Z187 84)⟩,(R u84 Z1457 84),(R (R Z2865 u40 40) u64 64),Z4556⟩,⟨⟨(R u43 Z522 43),(R Z7272 u40 40),(R u43 Z522 43),(R u43 Z522 43)⟩,(R Z1859 u40 40),(R (R u63 (R Z3232 u47 47) 63) u64 64),(R Z5015 u106 106)⟩,⟨⟨(R u84 Z1018 84),(R Z7487 u64 64),(R u84 Z1018 84),(R u84 Z1018 84)⟩,(R u43 Z2249 43),Z3572,(R (R Z5504 u22 22) u126 126)⟩,⟨⟨(R u84 Z1238 84),(R (R Z7822 u40 40) u64 64),(R u84 Z1238 84),(R u84 Z1238 84)⟩,Z2628,Z3837,(R Z5764 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5807 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R u90 Z1355 90) u94 94),(R u113 Z2708 113),Z3886⟩,⟨⟨(R u15 (R u8 Z305 8) 15),(R Z6958 u64 64),(R u15 (R u8 Z305 8) 15),(R u15 (R u8 Z305 8) 15)⟩,(R u93 Z1599 93),Z2892,(R (R Z4644 u102 102) u126 126)⟩,⟨⟨Z614,(R (R Z7347 u16 16) u40 40),Z614,Z614⟩,(R (R Z1967 u40 40) u46 46),Z3357,(R Z5052 u126 126)⟩,⟨⟨(R (R Z1063 u22 22) u29 29),(R Z7672 u64 64),(R (R Z1063 u22 22) u29 29),(R (R Z1063 u22 22) u29 29)⟩,(R u49 Z2495 49),Z3637,(R (R Z5554 u87 87) u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5857 u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1407,(R (R Z2784 u102 102) u126 126),(R Z4357 u22 22)⟩,⟨⟨(R u8 Z356 8),(R Z7061 u16 16),(R u8 Z356 8),(R u8 Z356 8)⟩,(R Z1674 u94 94),(R u63 (R u43 Z3011 43) 63),(R (R Z4702 u112 112) u126 126)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z7383 u16 16) u40 40),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R (R (R Z2101 u72 72) u102 102) u112 112),Z3439,(R (R Z5448 u22 22) u106 106)⟩,⟨⟨Z1140,(R Z7747 u64 64),Z1140,Z1140⟩,Z2522,Z3735,(R Z5666 u106 106)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6767 u16 16),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u90 Z1443 90),(R (R Z2835 u87 87) u127 127),Z4479⟩,⟨⟨(R Z481 u14 14),Z7156,(R Z481 u14 14),(R Z481 u14 14)⟩,Z1784,Z3102,(R Z4972 u87 87)⟩,⟨⟨(R u90 Z926 90),Z7448,(R u90 Z926 90),(R u90 Z926 90)⟩,(R u107 Z2230 107),Z3505,(R (R (R Z5483 u22 22) u102 102) u112 112)⟩,⟨⟨Z1163,(R Z7791 u94 94),Z1163,Z1163⟩,(R u113 Z2557 113),Z3800,(R (R Z5693 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z6868 u64 64),(R u1 Z200 1),(R u1 Z200 1)⟩,(R (R (R u93 (R Z1515 u77 77) 93) u94 94) u125 125),Z2871,(R Z4568 u106 106)⟩,⟨⟨(R u107 Z542 107),(R (R Z7301 u16 16) u40 40),(R u107 Z542 107),(R u107 Z542 107)⟩,Z1874,(R u63 (R Z3237 u47 47) 63),(R Z5023 u106 106)⟩,⟨⟨(R u84 Z1023 84),(R (R Z7538 u64 64) u94 94),(R u84 Z1023 84),(R u84 Z1023 84)⟩,(R u107 Z2276 107),Z3583,(R (R Z5524 u87 87) u102 102)⟩,⟨⟨(R (R Z1251 u72 72) u87 87),(R Z7834 u40 40),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,(R Z2651 u20 20),Z3860,(R Z5772 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5814 u126 126),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1360,Z2734,(R Z4103 u112 112)⟩,⟨⟨(R u8 Z310 8),(R Z7005 u94 94),(R u8 Z310 8),(R u8 Z310 8)⟩,Z1636,(R u113 Z2928 113),Z4664⟩,⟨⟨(R u45 (R u15 Z631 15) 45),(R Z7358 u16 16),(R u45 (R u15 Z631 15) 45),(R u45 (R u15 Z631 15) 45)⟩,(R (R Z2018 u40 40) u47 47),Z3380,(R (R Z5422 u22 22) u87 87)⟩,⟨⟨(R u93 Z1076 93),(R (R Z7677 u40 40) u64 64),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u113 Z2507 113),Z3653,(R (R (R Z5561 u87 87) u102 102) u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5864 u112 112) u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1411,(R u63 Z2789 63),(R Z4388 u87 87)⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),(R Z7065 u16 16),(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,(R u113 (R u65 Z1714 65) 113),(R u107 Z3033 107),(R Z4724 u126 126)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z7387 u16 16) u40 40) u64 64),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R Z2176 u46 46),Z3464,(R (R Z5452 u22 22) u126 126)⟩,⟨⟨(R Z1146 u94 94),(R Z7765 u64 64),(R Z1146 u94 94),(R Z1146 u94 94)⟩,(R u49 Z2526 49),Z3760,(R Z5672 u102 102)⟩⟩,⟨⟨⟨(R u8 Z152 8),(R Z6775 u16 16),(R u8 Z152 8),(R u8 Z152 8)⟩,(R u84 Z1448 84),(R (R Z2839 u87 87) u127 127),(R Z4494 u112 112)⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z7169 u64 64),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,(R u107 Z1815 107),(R u45 Z3111 45),(R Z4976 u87 87)⟩,⟨⟨(R Z958 u20 20),(R Z7462 u40 40),(R Z958 u20 20),(R Z958 u20 20)⟩,(R (R u107 (R Z2241 u105 105) 107) u111 111),Z3524,(R (R (R Z5494 u22 22) u106 106) u112 112)⟩,⟨⟨Z1167,(R Z7797 u40 40),Z1167,Z1167⟩,(R u49 Z2579 49),Z3817,(R Z5699 u112 112)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z6880 u64 64),(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29),Z2876,Z4580⟩,⟨⟨(R u107 Z558 107),(R (R Z7314 u16 16) u40 40),(R u107 Z558 107),(R u107 Z558 107)⟩,Z1882,(R (R (R Z3313 u112 112) u126 126) u127 127),(R (R Z5031 u102 102) u112 112)⟩,⟨⟨(R u84 Z1029 84),(R Z7572 u40 40),(R u84 Z1029 84),(R u84 Z1029 84)⟩,(R u45 Z2308 45),Z3599,(R Z5529 u87 87)⟩,⟨⟨(R Z1278 u26 26),(R (R Z7839 u40 40) u64 64),(R Z1278 u26 26),(R Z1278 u26 26)⟩,(R u84 Z2663 84),Z3866,(R (R Z5777 u106 106) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5784 u126 126),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u93 (R u90 Z1287 90) 93),(R Z7848 u64 64),(R u93 (R u90 Z1287 90) 93),(R u93 (R u90 Z1287 90) 93)⟩,(R u84 Z2673 84),Z3878⟩,⟨⟨(R u78 Z281 78),(R Z6918 u16 16),(R u78 Z281 78),(R u78 Z281 78)⟩,(R u15 Z1580 15),Z2883,(R Z4604 u112 112)⟩,⟨⟨(R Z588 u16 16),(R Z7336 u16 16),(R Z588 u16 16),(R Z588 u16 16)⟩,Z1888,Z3321,(R Z5043 u106 106)⟩,⟨⟨(R u84 Z1035 84),Z7644,(R u84 Z1035 84),(R u84 Z1035 84)⟩,(R (R (R (R Z2456 u40 40) u46 46) u47 47) u64 64),Z3614,(R (R Z5545 u87 87) u106 106)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5828 u102 102) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1385,Z2748,(R (R Z4313 u22 22) u87 87)⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),(R Z7023 u40 40),(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,Z1659,Z2963,(R Z4684 u106 106)⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u94 94),(R (R Z7366 u16 16) u94 94),(R (R u78 (R Z718 u77 77) 78) u94 94),(R (R u78 (R Z718 u77 77) 78) u94 94)⟩,Z2032,Z3413,(R (R Z5427 u22 22) u87 87)⟩,⟨⟨Z1125,(R Z7701 u94 94),Z1125,Z1125⟩,(R u113 Z2512 113),Z3680,(R (R (R Z5575 u87 87) u106 106) u126 126)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z6725 u40 40),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1432,(R u63 Z2802 63),(R (R Z4404 u87 87) u112 112)⟩,⟨⟨(R u1 Z414 1),(R Z7112 u40 40),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1748,Z3067,(R (R Z4961 u22 22) u112 112)⟩,⟨⟨(R (R (R Z905 u20 20) u22 22) u26 26),(R (R Z7394 u16 16) u64 64),(R (R (R Z905 u20 20) u22 22) u26 26),(R (R (R Z905 u20 20) u22 22) u26 26)⟩,(R u43 Z2214 43),Z3491,(R (R Z5468 u22 22) u112 112)⟩,⟨⟨Z1154,(R Z7778 u94 94),Z1154,Z1154⟩,(R u113 Z2549 113),Z3767,(R Z5678 u126 126)⟩⟩,⟨⟨⟨(R u84 Z177 84),(R Z6823 u40 40),(R u84 Z177 84),(R u84 Z177 84)⟩,(R u90 (R u84 Z1453 84) 90),Z2853,Z4499⟩,⟨⟨(R u43 Z516 43),(R Z7232 u40 40),(R u43 Z516 43),(R u43 Z516 43)⟩,Z1840,(R (R Z3181 u46 46) u64 64),Z4998⟩,⟨⟨Z982,(R (R Z7478 u40 40) u64 64),Z982,Z982⟩,(R u43 Z2246 43),Z3551,(R (R Z5500 u22 22) u112 112)⟩,⟨⟨(R u8 Z1211 8),(R Z7814 u64 64),(R u8 Z1211 8),(R u8 Z1211 8)⟩,(R u113 Z2605 113),Z3829,(R Z5761 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5802 u106 106) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u90 Z1342 90),(R u49 Z2688 49),Z3883⟩,⟨⟨(R u15 (R u8 Z302 8) 15),(R (R Z6931 u16 16) u64 64),(R u15 (R u8 Z302 8) 15),(R u15 (R u8 Z302 8) 15)⟩,(R u63 Z1590 63),Z2888,(R (R Z4632 u102 102) u112 112)⟩,⟨⟨Z609,(R Z7340 u16 16),Z609,Z609⟩,Z1962,Z3325,(R Z5048 u112 112)⟩,⟨⟨(R u84 Z1039 84),(R (R Z7659 u64 64) u94 94),(R u84 Z1039 84),(R u84 Z1039 84)⟩,(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64),Z3620,(R (R Z5549 u87 87) u126 126)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5853 u106 106) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1397,Z2773,(R Z4331 u22 22)⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),(R Z7056 u16 16),(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,Z1671,Z2999,(R Z4695 u112 112)⟩,⟨⟨(R (R (R u15 Z749 15) u16 16) u47 47),(R (R Z7376 u16 16) u64 64),(R (R (R u15 Z749 15) u16 16) u47 47),(R (R (R u15 Z749 15) u16 16) u47 47)⟩,Z2081,Z3433,(R Z5445 u22 22)⟩,⟨⟨Z1133,(R (R Z7735 u40 40) u94 94),Z1133,Z1133⟩,(R u113 Z2518 113),Z3712,(R (R Z5582 u87 87) u126 126)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6747 u64 64),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u90 Z1440 90),Z2816,(R (R Z4414 u87 87) u126 126)⟩,⟨⟨Z463,(R (R Z7144 u64 64) u94 94),Z463,Z463⟩,(R (R Z1779 u102 102) u106 106),(R Z3077 u64 64),(R Z4967 u87 87)⟩,⟨⟨(R u84 Z922 84),(R Z7417 u40 40),(R u84 Z922 84),(R u84 Z922 84)⟩,(R (R u43 Z2225 43) u47 47),Z3498,(R (R Z5475 u22 22) u106 106)⟩,⟨⟨Z1159,(R (R (R Z7786 u40 40) u64 64) u94 94),Z1159,Z1159⟩,(R u113 Z2554 113),Z3793,(R Z5684 u102 102)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z6855 u64 64) u94 94),(R Z189 u72 72),(R Z189 u72 72)⟩,(R u84 Z1459 84),(R (R Z2866 u40 40) u64 64),(R Z4560 u102 102)⟩,⟨⟨(R u43 (R u15 Z525 15) 43),(R (R Z7282 u40 40) u64 64),(R u43 (R u15 Z525 15) 43),(R u43 (R u15 Z525 15) 43)⟩,(R Z1862 u40 40),(R (R u63 (R Z3234 u47 47) 63) u64 64),(R Z5016 u112 112)⟩,⟨⟨(R u84 Z1019 84),(R Z7506 u40 40),(R u84 Z1019 84),(R u84 Z1019 84)⟩,(R u43 Z2250 43),Z3575,(R (R Z5506 u22 22) u126 126)⟩,⟨⟨(R u84 Z1240 84),(R Z7829 u64 64),(R u84 Z1240 84),(R u84 Z1240 84)⟩,Z2633,Z3854,(R (R Z5766 u102 102) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5808 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R u90 Z1356 90) u94 94),(R u113 Z2714 113),(R Z4066 u87 87)⟩,⟨⟨(R u8 Z307 8),(R Z6976 u40 40),(R u8 Z307 8),(R u8 Z307 8)⟩,(R (R (R Z1623 u79 79) u87 87) u127 127),(R u49 Z2895 49),(R Z4652 u106 106)⟩,⟨⟨Z615,(R (R Z7352 u16 16) u64 64),Z615,Z615⟩,(R Z1968 u46 46),Z3372,(R Z5054 u126 126)⟩,⟨⟨(R (R Z1064 u22 22) u29 29),(R Z7673 u40 40),(R (R Z1064 u22 22) u29 29),(R (R Z1064 u22 22) u29 29)⟩,(R u49 Z2496 49),Z3639,(R Z5556 u87 87)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5858 u106 106) u126 126),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1408,(R (R Z2785 u102 102) u126 126),(R Z4359 u22 22)⟩,⟨⟨(R u8 Z359 8),(R (R Z7062 u16 16) u40 40),(R u8 Z359 8),(R u8 Z359 8)⟩,(R Z1677 u94 94),(R u63 (R u43 Z3016 43) 63),(R (R Z4704 u112 112) u126 126)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z7384 u16 16) u40 40),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u45 (R u43 Z2103 43) 45),Z3460,(R (R Z5449 u22 22) u112 112)⟩,⟨⟨(R Z1142 u94 94),(R Z7748 u40 40),(R Z1142 u94 94),(R Z1142 u94 94)⟩,(R u49 Z2523 49),Z3756,(R Z5667 u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z6770 u16 16) u94 94),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u84 Z1444 84),(R Z2836 u87 87),Z4488⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z7158 u40 40),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,(R u43 Z1789 43),Z3103,(R (R Z4973 u87 87) u106 106)⟩,⟨⟨(R u90 Z927 90),(R (R Z7455 u40 40) u94 94),(R u90 Z927 90),(R u90 Z927 90)⟩,(R u107 Z2238 107),Z3517,(R (R Z5485 u22 22) u102 102)⟩,⟨⟨Z1164,(R (R Z7793 u64 64) u94 94),Z1164,Z1164⟩,(R u113 Z2558 113),Z3811,(R Z5694 u106 106)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z6870 u40 40),(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R (R u93 (R Z1516 u77 77) 93) u94 94) u125 125),Z2872,(R Z4570 u112 112)⟩,⟨⟨(R u107 Z547 107),(R Z7305 u16 16),(R u107 Z547 107),(R u107 Z547 107)⟩,Z1875,Z3308,(R Z5024 u112 112)⟩,⟨⟨(R u84 Z1025 84),(R Z7546 u40 40),(R u84 Z1025 84),(R u84 Z1025 84)⟩,(R u107 Z2277 107),Z3585,(R (R Z5526 u87 87) u106 106)⟩,⟨⟨Z1254,(R (R Z7836 u40 40) u64 64),Z1254,Z1254⟩,(R Z2652 u20 20),Z3861,(R (R Z5774 u106 106) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R (R Z5823 u102 102) u106 106) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1362,Z2737,(R Z4104 u112 112)⟩,⟨⟨(R u15 Z315 15),(R (R Z7008 u64 64) u94 94),(R u15 Z315 15),(R u15 Z315 15)⟩,(R (R Z1648 u16 16) u64 64),(R (R Z2942 u105 105) u125 125),(R Z4668 u126 126)⟩,⟨⟨(R u45 (R u15 Z633 15) 45),(R (R Z7361 u16 16) u64 64),(R u45 (R u15 Z633 15) 45),(R u45 (R u15 Z633 15) 45)⟩,(R (R Z2020 u40 40) u47 47),Z3392,(R (R (R Z5423 u22 22) u87 87) u102 102)⟩,⟨⟨(R u93 Z1077 93),(R Z7681 u64 64),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u113 Z2508 113),Z3654,(R (R (R Z5564 u87 87) u102 102) u126 126)⟩⟩,⟨⟨⟨Z88,(R (R Z5866 u112 112) u126 126),Z88,Z88⟩,Z1413,(R u63 Z2792 63),(R (R Z4392 u87 87) u102 102)⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),(R Z7066 u16 16),(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,(R u113 (R u65 Z1720 65) 113),(R u107 Z3035 107),(R (R Z4952 u22 22) u87 87)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z7388 u16 16),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R Z2177 u46 46),Z3465,(R Z5464 u22 22)⟩,⟨⟨(R Z1147 u94 94),(R (R Z7770 u40 40) u94 94),(R Z1147 u94 94),(R Z1147 u94 94)⟩,(R u49 Z2528 49),Z3761,(R Z5674 u106 106)⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z6776 u16 16),(R u8 Z159 8),(R u8 Z159 8)⟩,Z1449,Z2840,(R Z4495 u112 112)⟩,⟨⟨(R u78 Z496 78),(R Z7172 u64 64),(R u78 Z496 78),(R u78 Z496 78)⟩,(R u107 Z1818 107),(R u45 Z3113 45),(R (R Z4977 u87 87) u126 126)⟩,⟨⟨(R Z959 u20 20),(R Z7467 u64 64),(R Z959 u20 20),(R Z959 u20 20)⟩,Z2242,Z3540,(R (R Z5495 u22 22) u106 106)⟩,⟨⟨Z1173,(R Z7802 u64 64),Z1173,Z1173⟩,(R u49 Z2587 49),Z3818,(R (R Z5700 u112 112) u126 126)⟩⟩,⟨⟨⟨Z247,(R Z6883 u64 64),Z247,Z247⟩,Z1572,Z2877,(R Z4581 u126 126)⟩,⟨⟨Z565,(R (R Z7319 u16 16) u64 64),Z565,Z565⟩,Z1884,(R (R (R Z3314 u112 112) u126 126) u127 127),(R Z5032 u102 102)⟩,⟨⟨(R u84 Z1031 84),(R (R Z7599 u40 40) u94 94),(R u84 Z1031 84),(R u84 Z1031 84)⟩,(R u45 Z2309 45),Z3601,(R (R Z5530 u87 87) u126 126)⟩,⟨⟨(R u93 (R u90 Z1281 90) 93),(R (R Z7841 u40 40) u64 64),(R u93 (R u90 Z1281 90) 93),(R u93 (R u90 Z1281 90) 93)⟩,(R u84 Z2667 84),Z3868,(R Z5779 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5786 u126 126),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u90 Z1336 90),(R Z7850 u64 64),(R u90 Z1336 90),(R u90 Z1336 90)⟩,(R u84 Z2674 84),Z3880⟩,⟨⟨(R u78 Z290 78),(R Z6920 u16 16),(R u78 Z290 78),(R u78 Z290 78)⟩,(R u63 Z1581 63),Z2884,Z4612⟩,⟨⟨(R Z590 u16 16),(R (R Z7337 u16 16) u40 40),(R Z590 u16 16),(R Z590 u16 16)⟩,Z1889,Z3322,(R Z5044 u106 106)⟩,⟨⟨(R u84 Z1036 84),(R Z7651 u64 64),(R u84 Z1036 84),(R u84 Z1036 84)⟩,(R (R (R (R Z2457 u16 16) u40 40) u46 46) u47 47),Z3616,(R (R Z5546 u87 87) u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5830 u102 102) u112 112) u126 126),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1386,(R Z2756 u22 22),(R Z4321 u22 22)⟩,⟨⟨(R (R Z348 u72 72) u79 79),(R Z7033 u64 64),(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,Z1660,(R u90 Z2976 90),(R (R Z4688 u106 106) u126 126)⟩,⟨⟨(R (R (R u15 Z746 15) u16 16) u47 47),(R (R Z7368 u16 16) u94 94),(R (R (R u15 Z746 15) u16 16) u47 47),(R (R (R u15 Z746 15) u16 16) u47 47)⟩,(R (R Z2043 u101 101) u111 111),Z3415,(R (R Z5428 u22 22) u87 87)⟩,⟨⟨Z1127,(R (R Z7704 u64 64) u94 94),Z1127,Z1127⟩,(R u113 Z2513 113),Z3684,(R (R Z5577 u87 87) u112 112)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z6730 u64 64),(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1434 u20 20) u26 26),(R u63 Z2804 63),(R Z4408 u87 87)⟩,⟨⟨(R u65 Z440 65),(R Z7117 u64 64),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1749,Z3068,(R Z4962 u22 22)⟩,⟨⟨(R (R Z906 u20 20) u22 22),(R Z7395 u16 16),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,(R u43 Z2222 43),Z3493,(R Z5469 u22 22)⟩,⟨⟨Z1155,(R (R Z7781 u64 64) u94 94),Z1155,Z1155⟩,(R u113 Z2550 113),Z3769,(R (R Z5681 u102 102) u106 106)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z6828 u64 64),(R u84 Z181 84),(R u84 Z181 84)⟩,(R u90 (R u84 Z1454 84) 90),(R Z2863 u40 40),Z4500⟩,⟨⟨(R u43 (R u15 Z519 15) 43),(R Z7261 u94 94),(R u43 (R u15 Z519 15) 43),(R u43 (R u15 Z519 15) 43)⟩,Z1853,(R (R Z3182 u46 46) u64 64),Z4999⟩,⟨⟨(R Z988 u87 87),(R Z7482 u64 64),(R Z988 u87 87),(R Z988 u87 87)⟩,(R u43 Z2247 43),Z3553,(R (R (R Z5501 u22 22) u112 112) u126 126)⟩,⟨⟨(R u8 Z1221 8),(R Z7818 u40 40),(R u8 Z1221 8),(R u8 Z1221 8)⟩,(R u113 Z2614 113),Z3830,(R (R Z5762 u102 102) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5804 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u90 Z1349 90),(R u49 Z2692 49),Z3884⟩,⟨⟨(R u8 Z303 8),(R Z6940 u40 40),(R u8 Z303 8),(R u8 Z303 8)⟩,(R u63 (R u15 Z1591 15) 63),Z2889,(R Z4636 u102 102)⟩,⟨⟨Z612,(R Z7341 u16 16),Z612,Z612⟩,(R (R Z1964 u40 40) u46 46),Z3328,(R (R Z5049 u112 112) u126 126)⟩,⟨⟨(R u84 Z1040 84),Z7663,(R u84 Z1040 84),(R u84 Z1040 84)⟩,(R u49 Z2490 49),Z3633,(R Z5552 u87 87)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5854 u106 106) u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1398,(R (R Z2781 u102 102) u126 126),(R (R Z4349 u22 22) u112 112)⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R Z7058 u16 16),(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,(R Z1672 u94 94),(R u63 (R u43 Z3005 43) 63),(R Z4696 u112 112)⟩,⟨⟨(R u78 Z815 78),(R (R Z7377 u16 16) u40 40),(R u78 Z815 78),(R u78 Z815 78)⟩,(R (R (R Z2097 u72 72) u102 102) u112 112),Z3434,(R (R Z5446 u22 22) u102 102)⟩,⟨⟨Z1134,(R Z7737 u94 94),Z1134,Z1134⟩,(R u113 Z2519 113),Z3716,(R (R Z5584 u87 87) u126 126)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z6764 u16 16),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u90 (R u84 Z1441 84) 90),Z2819,(R (R Z4416 u87 87) u126 126)⟩,⟨⟨Z474,Z7149,Z474,Z474⟩,(R Z1780 u102 102),Z3100,(R Z4969 u87 87)⟩,⟨⟨(R u90 (R u84 Z923 84) 90),(R Z7428 u40 40),(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,(R u107 Z2228 107),Z3500,(R (R Z5476 u22 22) u112 112)⟩,⟨⟨Z1160,(R Z7787 u94 94),Z1160,Z1160⟩,(R u113 Z2555 113),Z3794,(R Z5688 u112 112)⟩⟩,⟨⟨⟨Z194,(R Z6857 u40 40),Z194,Z194⟩,(R u93 Z1503 93),Z2868,Z4561⟩,⟨⟨(R u43 (R u15 Z530 15) 43),(R Z7295 u16 16),(R u43 (R u15 Z530 15) 43),(R u43 (R u15 Z530 15) 43)⟩,(R Z1863 u40 40),(R (R u63 (R Z3235 u47 47) 63) u64 64),Z5017⟩,⟨⟨(R u84 Z1021 84),(R (R Z7533 u40 40) u94 94),(R u84 Z1021 84),(R u84 Z1021 84)⟩,(R u43 Z2251 43),Z3578,(R Z5522 u87 87)⟩,⟨⟨Z1242,(R Z7832 u64 64),Z1242,Z1242⟩,Z2645,Z3858,(R Z5769 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5809 u112 112) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R u90 Z1358 90) u94 94),(R u113 Z2720 113),Z4096⟩,⟨⟨(R u15 (R u8 Z308 8) 15),(R Z6981 u64 64),(R u15 (R u8 Z308 8) 15),(R u15 (R u8 Z308 8) 15)⟩,Z1625,Z2916,(R Z4656 u112 112)⟩,⟨⟨Z616,(R (R Z7353 u16 16) u94 94),Z616,Z616⟩,(R (R Z1969 u40 40) u46 46),Z3375,(R (R Z5419 u22 22) u87 87)⟩,⟨⟨(R Z1065 u22 22),(R Z7674 u40 40),(R Z1065 u22 22),(R Z1065 u22 22)⟩,(R u49 Z2505 49),Z3641,(R (R Z5557 u87 87) u126 126)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5860 u106 106) u126 126),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1409,(R (R Z2786 u102 102) u126 126),(R Z4376 u87 87)⟩,⟨⟨(R u8 Z365 8),(R Z7063 u16 16),(R u8 Z365 8),(R u8 Z365 8)⟩,(R u49 (R u1 Z1688 1) 49),(R u63 (R u43 Z3018 43) 63),Z4712⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z7385 u16 16) u40 40),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u45 (R u43 Z2114 43) 45),Z3462,(R Z5450 u22 22)⟩,⟨⟨(R Z1143 u94 94),(R Z7753 u64 64),(R Z1143 u94 94),(R Z1143 u94 94)⟩,(R u49 Z2524 49),Z3758,Z5668⟩⟩,⟨⟨⟨Z141,(R Z6772 u16 16),Z141,Z141⟩,Z1446,(R (R Z2837 u87 87) u127 127),(R Z4492 u106 106)⟩,⟨⟨(R u78 Z486 78),(R Z7160 u40 40),(R u78 Z486 78),(R u78 Z486 78)⟩,(R u43 Z1792 43),Z3104,(R (R Z4974 u87 87) u112 112)⟩,⟨⟨Z936,(R Z7457 u94 94),Z936,Z936⟩,(R u107 Z2239 107),Z3519,(R (R Z5489 u22 22) u112 112)⟩,⟨⟨Z1165,(R (R Z7795 u64 64) u94 94),Z1165,Z1165⟩,(R u49 Z2576 49),Z3813,(R Z5695 u106 106)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z6873 u40 40) u64 64),(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R (R u93 (R Z1517 u77 77) 93) u94 94) u125 125),Z2874,(R Z4572 u112 112)⟩,⟨⟨(R u107 Z548 107),(R (R Z7306 u16 16) u64 64),(R u107 Z548 107),(R u107 Z548 107)⟩,Z1876,(R (R (R Z3311 u112 112) u126 126) u127 127),(R Z5027 u126 126)⟩,⟨⟨(R u84 Z1027 84),(R Z7551 u64 64),(R u84 Z1027 84),(R u84 Z1027 84)⟩,(R u107 Z2278 107),Z3587,(R (R Z5527 u87 87) u112 112)⟩,⟨⟨(R (R Z1275 u26 26) u29 29),(R Z7837 u40 40),(R (R Z1275 u26 26) u29 29),(R (R Z1275 u26 26) u29 29)⟩,(R u84 Z2661 84),Z3863,(R Z5775 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5824 u102 102) u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1365,Z2742,Z4106⟩,⟨⟨(R u15 Z317 15),(R Z7010 u40 40),(R u15 Z317 15),(R u15 Z317 15)⟩,(R (R Z1650 u16 16) u64 64),Z2946,(R (R Z4674 u106 106) u112 112)⟩,⟨⟨(R u78 Z708 78),(R (R Z7362 u16 16) u94 94),(R u78 Z708 78),(R u78 Z708 78)⟩,(R (R Z2021 u40 40) u47 47),Z3395,(R (R Z5424 u22 22) u87 87)⟩,⟨⟨(R Z1091 u87 87),(R Z7684 u64 64),(R Z1091 u87 87),(R Z1091 u87 87)⟩,(R u113 Z2509 113),Z3671,(R (R Z5570 u87 87) u126 126)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5869 u126 126),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1419,(R u63 Z2795 63),(R Z4396 u87 87)⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),(R (R Z7067 u16 16) u64 64),(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,Z1731,(R u107 Z3041 107),(R Z4954 u22 22)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z7390 u16 16),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R Z2178 u46 46),Z3467,(R (R Z5465 u22 22) u102 102)⟩,⟨⟨Z1149,(R Z7772 u94 94),Z1149,Z1149⟩,(R u49 Z2529 49),Z3762,(R Z5675 u112 112)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z6777 u16 16),(R Z165 u20 20),(R Z165 u20 20)⟩,(R u90 (R u84 Z1450 84) 90),Z2841,(R Z4496 u112 112)⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R (R Z7179 u16 16) u94 94),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,(R u107 Z1827 107),(R u63 (R u45 Z3119 45) 63),(R Z4994 u102 102)⟩,⟨⟨(R Z960 u20 20),(R Z7468 u40 40),(R Z960 u20 20),(R Z960 u20 20)⟩,(R u43 Z2243 43),Z3545,(R (R Z5496 u22 22) u106 106)⟩,⟨⟨Z1201,(R Z7803 u40 40),Z1201,Z1201⟩,(R u49 Z2588 49),Z3820,Z5702⟩⟩,⟨⟨⟨(R u8 Z251 8),(R Z6885 u16 16),(R u8 Z251 8),(R u8 Z251 8)⟩,Z1577,Z2878,(R Z4583 u126 126)⟩,⟨⟨Z568,(R (R Z7326 u16 16) u40 40),Z568,Z568⟩,Z1885,(R (R Z3315 u112 112) u127 127),(R (R Z5034 u102 102) u126 126)⟩,⟨⟨(R u84 Z1032 84),(R Z7601 u94 94),(R u84 Z1032 84),(R u84 Z1032 84)⟩,(R u45 Z2310 45),Z3602,(R Z5542 u87 87)⟩,⟨⟨(R u90 Z1283 90),(R (R Z7842 u40 40) u64 64),(R u90 Z1283 90),(R u90 Z1283 90)⟩,(R u84 Z2670 84),Z3873,(R Z5780 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5791 u102 102) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u90 Z1337 90),(R Z7851 u64 64),(R u90 Z1337 90),(R u90 Z1337 90)⟩,Z2681,Z3881⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R Z6926 u16 16) u40 40),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,(R u63 (R u15 Z1582 15) 63),Z2885,(R Z4616 u126 126)⟩,⟨⟨Z596,(R Z7338 u16 16),Z596,Z596⟩,(R u45 Z1892 45),Z3323,(R (R Z5045 u106 106) u126 126)⟩,⟨⟨(R u84 Z1037 84),(R (R Z7654 u40 40) u94 94),(R u84 Z1037 84),(R u84 Z1037 84)⟩,(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),Z3618,(R Z5547 u87 87)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5832 u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1392,(R Z2757 u22 22),(R Z4323 u22 22)⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z7036 u64 64),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,Z1661,(R u90 Z2987 90),(R Z4693 u112 112)⟩,⟨⟨(R (R (R u15 Z747 15) u16 16) u47 47),(R (R (R Z7369 u16 16) u64 64) u94 94),(R (R (R u15 Z747 15) u16 16) u47 47),(R (R (R u15 Z747 15) u16 16) u47 47)⟩,(R (R Z2044 u101 101) u111 111),Z3417,(R (R (R Z5429 u22 22) u87 87) u126 126)⟩,⟨⟨Z1128,(R Z7733 u94 94),Z1128,Z1128⟩,(R u113 Z2515 113),Z3707,(R (R Z5578 u87 87) u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z6732 u16 16),(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1435 u20 20) u26 26),(R u63 Z2807 63),(R Z4409 u87 87)⟩,⟨⟨(R (R Z455 u77 77) u105 105),(R (R Z7139 u40 40) u94 94),(R (R Z455 u77 77) u105 105),(R (R Z455 u77 77) u105 105)⟩,Z1754,(R Z3073 u64 64),(R Z4963 u22 22)⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R (R Z7396 u16 16) u64 64),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,(R u43 Z2223 43),Z3495,(R Z5470 u22 22)⟩,⟨⟨Z1156,(R (R Z7782 u40 40) u94 94),Z1156,Z1156⟩,(R u113 Z2551 113),Z3771,(R (R Z5682 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z6850 u40 40) u94 94),(R u84 Z183 84),(R u84 Z183 84)⟩,(R u90 Z1455 90),(R (R Z2864 u40 40) u64 64),(R Z4508 u126 126)⟩,⟨⟨(R u43 Z521 43),(R (R Z7264 u64 64) u94 94),(R u43 Z521 43),(R u43 Z521 43)⟩,(R Z1858 u40 40),(R (R Z3184 u46 46) u64 64),(R Z5000 u126 126)⟩,⟨⟨(R u84 Z1016 84),(R Z7485 u64 64),(R u84 Z1016 84),(R u84 Z1016 84)⟩,(R u43 Z2248 43),Z3559,(R Z5503 u22 22)⟩,⟨⟨(R (R Z1223 u20 20) u22 22),(R Z7819 u40 40),(R (R Z1223 u20 20) u22 22),(R (R Z1223 u20 20) u22 22)⟩,Z2626,Z3832,(R (R Z5763 u102 102) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5805 u106 106) u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R u90 Z1354 90) u94 94),(R u49 Z2694 49),Z3885⟩,⟨⟨(R u8 Z304 8),(R Z6945 u64 64),(R u8 Z304 8),(R u8 Z304 8)⟩,(R u63 (R u15 Z1592 15) 63),Z2891,(R Z4640 u102 102)⟩,⟨⟨Z613,(R (R Z7342 u16 16) u64 64),Z613,Z613⟩,(R (R Z1965 u40 40) u46 46),Z3339,Z5051⟩,⟨⟨(R u84 Z1041 84),(R Z7667 u40 40),(R u84 Z1041 84),(R u84 Z1041 84)⟩,(R u49 Z2491 49),Z3635,(R (R Z5553 u87 87) u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5855 u106 106) u112 112) u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1399,(R Z2783 u102 102),(R (R Z4351 u22 22) u112 112)⟩,⟨⟨(R u8 Z354 8),(R (R Z7059 u16 16) u94 94),(R u8 Z354 8),(R u8 Z354 8)⟩,(R Z1673 u94 94),(R u43 Z3009 43),(R Z4700 u112 112)⟩,⟨⟨(R (R (R Z828 u72 72) u79 79) u112 112),(R (R Z7382 u16 16) u64 64),(R (R (R Z828 u72 72) u79 79) u112 112),(R (R (R Z828 u72 72) u79 79) u112 112)⟩,(R (R (R Z2099 u72 72) u102 102) u112 112),Z3437,(R Z5447 u22 22)⟩,⟨⟨Z1137,(R (R Z7740 u64 64) u94 94),Z1137,Z1137⟩,(R u113 Z2521 113),Z3719,(R Z5664 u102 102)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z6765 u16 16),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u90 Z1442 90),(R Z2834 u127 127),Z4477⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z7152 u40 40),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,(R (R Z1782 u102 102) u106 106),Z3101,(R Z4970 u87 87)⟩,⟨⟨(R u90 (R u84 Z924 84) 90),(R Z7433 u64 64),(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,(R u107 Z2229 107),Z3501,(R (R Z5479 u22 22) u126 126)⟩,⟨⟨Z1161,(R (R Z7790 u64 64) u94 94),Z1161,Z1161⟩,(R u113 Z2556 113),Z3795,Z5690⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z6863 u40 40),(R u1 Z195 1),(R u1 Z195 1)⟩,(R (R u93 (R Z1513 u77 77) 93) u94 94),Z2869,Z4564⟩,⟨⟨(R u43 (R u15 Z531 15) 43),(R Z7296 u16 16),(R u43 (R u15 Z531 15) 43),(R u43 (R u15 Z531 15) 43)⟩,Z1864,(R (R u63 (R Z3236 u47 47) 63) u64 64),(R Z5019 u126 126)⟩,⟨⟨(R u84 Z1022 84),(R Z7535 u94 94),(R u84 Z1022 84),(R u84 Z1022 84)⟩,(R u43 Z2252 43),Z3582,(R Z5523 u87 87)⟩,⟨⟨(R u84 Z1245 84),(R Z7833 u40 40),(R u84 Z1245 84),(R u84 Z1245 84)⟩,(R Z2650 u20 20),Z3859,Z5771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5812 u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,(R (R u90 Z1359 90) u94 94),(R (R Z2731 u101 101) u125 125),(R Z4101 u112 112)⟩,⟨⟨(R u15 (R u8 Z309 8) 15),(R (R Z7003 u40 40) u94 94),(R u15 (R u8 Z309 8) 15),(R u15 (R u8 Z309 8) 15)⟩,Z1626,(R u113 Z2921 113),Z4660⟩,⟨⟨Z617,(R (R Z7356 u16 16) u40 40),Z617,Z617⟩,Z1996,Z3378,(R (R Z5421 u22 22) u87 87)⟩,⟨⟨(R (R Z1067 u22 22) u29 29),(R Z7675 u40 40),(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,(R u113 Z2506 113),Z3644,(R (R (R Z5560 u87 87) u102 102) u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5863 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1410,Z2787,(R Z4384 u87 87)⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),(R Z7064 u16 16),(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,(R u49 (R u1 Z1694 1) 49),(R u107 Z3028 107),(R Z4716 u126 126)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z7386 u16 16) u40 40),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z2175,Z3463,(R Z5451 u22 22)⟩,⟨⟨(R Z1145 u94 94),(R (R Z7758 u40 40) u64 64),(R Z1145 u94 94),(R Z1145 u94 94)⟩,(R u49 Z2525 49),Z3759,(R Z5670 u126 126)⟩⟩,⟨⟨⟨(R u8 Z146 8),(R (R Z6773 u16 16) u40 40),(R u8 Z146 8),(R u8 Z146 8)⟩,(R u84 Z1447 84),(R (R Z2838 u87 87) u127 127),(R Z4493 u112 112)⟩,⟨⟨(R u90 Z488 90),(R (R Z7162 u40 40) u64 64),(R u90 Z488 90),(R u90 Z488 90)⟩,Z1807,(R u63 (R u45 Z3108 45) 63),(R Z4975 u87 87)⟩,⟨⟨(R Z957 u20 20),(R (R Z7460 u64 64) u94 94),(R Z957 u20 20),(R Z957 u20 20)⟩,(R u107 Z2240 107),Z3521,(R Z5491 u22 22)⟩,⟨⟨Z1166,(R (R Z7796 u64 64) u94 94),Z1166,Z1166⟩,(R u49 Z2578 49),Z3816,(R Z5698 u112 112)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z6877 u64 64),(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29),Z2875,Z4576⟩,⟨⟨(R u107 Z554 107),(R Z7308 u16 16),(R u107 Z554 107),(R u107 Z554 107)⟩,Z1879,(R (R Z3312 u126 126) u127 127),(R (R Z5030 u102 102) u106 106)⟩,⟨⟨(R u84 Z1028 84),(R (R Z7556 u40 40) u64 64),(R u84 Z1028 84),(R u84 Z1028 84)⟩,(R (R Z2294 u106 106) u112 112),Z3598,(R Z5528 u87 87)⟩,⟨⟨(R (R Z1276 u26 26) u29 29),(R Z7838 u40 40),(R (R Z1276 u26 26) u29 29),(R (R Z1276 u26 26) u29 29)⟩,Z2662,Z3864,(R Z5776 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z5825 u102 102) u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1383,Z2745,Z4112⟩,⟨⟨(R u15 Z318 15),(R Z7016 u40 40),(R u15 Z318 15),(R u15 Z318 15)⟩,Z1657,Z2952,(R (R Z4676 u106 106) u112 112)⟩,⟨⟨(R u110 (R u78 Z710 78) 110),(R (R Z7363 u16 16) u94 94),(R u110 (R u78 Z710 78) 110),(R u110 (R u78 Z710 78) 110)⟩,(R Z2022 u47 47),Z3399,(R (R (R Z5425 u22 22) u87 87) u106 106)⟩,⟨⟨Z1122,(R Z7686 u64 64),Z1122,Z1122⟩,(R u113 Z2510 113),Z3672,(R (R (R Z5572 u87 87) u106 106) u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z6597 u64 64) u94 94),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1420,(R u63 Z2796 63),(R (R Z4401 u87 87) u112 112)⟩,⟨⟨Z406,(R Z7076 u40 40),Z406,Z406⟩,Z1742,(R u107 Z3045 107),(R Z4956 u22 22)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z7391 u16 16) u64 64),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u43 Z2212 43),Z3488,(R Z5466 u22 22)⟩,⟨⟨Z1151,(R (R Z7775 u64 64) u94 94),Z1151,Z1151⟩,(R u49 Z2531 49),Z3763,Z5676⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R Z6778 u16 16) u64 64),(R u84 Z175 84),(R u84 Z175 84)⟩,(R u90 Z1451 90),Z2844,Z4497⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (R Z7182 u16 16) u40 40),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,(R u107 Z1828 107),Z3176,(R Z4996 u106 106)⟩,⟨⟨(R u84 Z970 84),(R Z7473 u64 64),(R u84 Z970 84),(R u84 Z970 84)⟩,(R u43 Z2244 43),Z3546,(R (R (R Z5497 u22 22) u106 106) u126 126)⟩,⟨⟨(R u8 Z1209 8),(R Z7804 u40 40),(R u8 Z1209 8),(R u8 Z1209 8)⟩,(R u49 Z2591 49),Z3823,(R Z5703 u126 126)⟩⟩,⟨⟨⟨(R u8 Z260 8),(R Z6900 u64 64),(R u8 Z260 8),(R u8 Z260 8)⟩,(R u15 Z1578 15),Z2880,(R Z4584 u126 126)⟩,⟨⟨Z579,(R (R Z7331 u16 16) u64 64),Z579,Z579⟩,Z1886,(R (R Z3316 u112 112) u126 126),(R Z5037 u112 112)⟩,⟨⟨(R u84 Z1033 84),(R (R Z7604 u64 64) u94 94),(R u84 Z1033 84),(R u84 Z1033 84)⟩,(R u45 Z2311 45),Z3604,(R (R Z5543 u87 87) u102 102)⟩,⟨⟨(R u90 Z1284 90),(R Z7845 u64 64),(R u90 Z1284 90),(R u90 Z1284 90)⟩,Z2671,Z3874,(R (R Z5781 u112 112) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17310 ok17310)
