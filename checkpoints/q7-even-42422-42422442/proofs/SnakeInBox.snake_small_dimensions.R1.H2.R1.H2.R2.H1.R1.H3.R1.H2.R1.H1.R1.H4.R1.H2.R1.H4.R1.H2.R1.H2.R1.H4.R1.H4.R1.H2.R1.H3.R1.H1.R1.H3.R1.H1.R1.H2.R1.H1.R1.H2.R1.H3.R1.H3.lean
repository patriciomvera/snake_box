import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s30470 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227943) (lf 57349) (lf 57349)) (node (lf 10551960982613777367054) (lf 138548129792016) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 57729796874249) (lf 139650862661696) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990819) (lf 8560226089090658467876) (lf 1990819) (lf 1990819))) (node (node (lf 84122371432583) (lf 3391835) (lf 84122371432583) (lf 84122371432583)) (node (lf 26940786663433) (lf 9371873814539030609944) (lf 26940786663433) (lf 26940786663433)) (node (lf 61028331806735) (lf 1071972718918615048) (lf 61028331806735) (lf 61028331806735)) (lf 1639378441399517284)) (node (node (lf 9961593089371192508422) (lf 864780748853870616) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 167130062790696) (lf 954876376337989660) (lf 167130062790696) (lf 167130062790696)) (node (lf 134704470204565) (lf 122609505796144) (lf 134704470204565) (lf 134704470204565)) (lf 68727329300565)) (node (node (lf 83417800140907063963435012) (lf 15033983072) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1126002723126591642) (lf 7527172394363048755240) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1810587) (lf 10738565132) (lf 1810587) (lf 1810587)) (lf 2089213))) (node (node (node (lf 1597579) (lf 3162419) (lf 1597579) (lf 1597579)) (node (lf 106113677861009) (lf 954846689523630104) (lf 106113677861009) (lf 106113677861009)) (node (lf 128107668906121) (lf 138553498501216) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638241445) (lf 1044949469739221040) (lf 15638241445) (lf 15638241445))) (node (node (lf 7379454313395251101828) (lf 3309929) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104447402149) (lf 1144001175226662940) (lf 128104447402149) (lf 128104447402149)) (node (lf 53331750412365) (lf 1098994317085540366) (lf 53331750412365) (lf 53331750412365)) (lf 130307497500845)) (node (node (lf 1187857) (lf 138551552344092) (lf 1187857) (lf 1187857)) (node (lf 8929061900174174208146) (lf 918828892587393054) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 974871) (lf 15839420524) (lf 974871) (lf 974871)) (lf 1040503)) (node (node (lf 1677910023) (lf 918844288233209928) (lf 1677910023) (lf 1677910023)) (node (lf 140200551866527) (lf 16912842876) (lf 140200551866527) (lf 140200551866527)) (node (lf 6241820749) (lf 9529851918) (lf 6241820749) (lf 6241820749)) (lf 3293443))) (node (node (node (lf 11074084997) (lf 3375425) (lf 11074084997) (lf 11074084997)) (node (lf 1351717) (lf 11543969816) (lf 1351717) (lf 1351717)) (node (lf 15772278987) (lf 8265060184905422045248) (lf 15772278987) (lf 15772278987)) (node (lf 15638257831) (lf 130857722298476) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476787339) (lf 3473785) (lf 11476787339) (lf 11476787339)) (node (lf 129205167038635) (lf 927840484519739420) (lf 129205167038635) (lf 129205167038635)) (node (lf 15101206735) (lf 1728672) (lf 15101206735) (lf 15101206735)) (lf 17114718439)) (node (node (lf 88520417992845) (lf 1409059) (lf 88520417992845) (lf 88520417992845)) (node (lf 134702322458773) (lf 7379562407478526738462) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798002143725928598) (lf 720654014831771656) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 16980599027)) (node (node (lf 84122774184073) (lf 7822104113566684741648) (lf 84122774184073) (lf 84122774184073)) (node (lf 55530505183301) (lf 8264979113515059462196) (lf 55530505183301) (lf 55530505183301)) (node (lf 778271) (lf 11007164452) (lf 778271) (lf 778271)) (lf 3293455))) (node (node (node (lf 13355786375) (lf 3391821) (lf 13355786375) (lf 13355786375)) (node (lf 8412526040113556504708) (lf 138548666662936) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 112713566560397) (lf 9372081013107238862932) (lf 112713566560397) (lf 112713566560397)) (lf 1925227)) (node (node (lf 95117487743109) (lf 3539327) (lf 95117487743109) (lf 95117487743109)) (node (lf 11476983951) (lf 918836583665713180) (lf 11476983951) (lf 11476983951)) (node (lf 942163) (lf 122606686961702) (lf 942163) (lf 942163)) (lf 16846332147)) (node (node (lf 1543675923) (lf 12483584058) (lf 1543675923) (lf 1543675923)) (node (lf 335897) (lf 113260972589096) (lf 335897) (lf 335897)) (node (lf 15101272217) (lf 8560036922513145774088) (lf 15101272217) (lf 15101272217)) (lf 1711436585663037532)) (node (node (lf 10671579275) (lf 92368640737296) (lf 10671579275) (lf 10671579275)) (node (lf 8412670172895966150788) (lf 9371954894725486215220) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 942181) (lf 1062963872007028816) (lf 942181) (lf 942181)) (lf 3490077)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162411) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88521357582479) (lf 9371810759746200797200) (lf 88521357582479) (lf 88521357582479)) (node (lf 99135754527527676485877768) (lf 139651399532616) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7315726437) (lf 114360350015526) (lf 7315726437) (lf 7315726437))) (node (node (lf 110511187370119) (lf 3408225) (lf 110511187370119) (lf 110511187370119)) (node (lf 57727112241161) (lf 9372080980121890029592) (lf 57727112241161) (lf 57727112241161)) (node (lf 100949364644900102929465414) (lf 1004393985764278284) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16980484331)) (node (node (lf 87420906365063) (lf 918841536568459288) (lf 87420906365063) (lf 87420906365063)) (node (lf 1369129474381381648) (lf 1135023662652096540) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 9002984002601856041108) (lf 1071972721737187378) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 134706483601589)) (node (node (lf 117110136283283) (lf 16913031292) (lf 117110136283283) (lf 117110136283283)) (node (lf 69823350956091) (lf 8265069178910537269288) (lf 69823350956091) (lf 69823350956091)) (node (lf 1728715) (lf 855760899175481356) (lf 1728715) (lf 1728715)) (lf 2089153))) (node (node (node (lf 1089541) (lf 3309875) (lf 1089541) (lf 1089541)) (node (lf 1008894837821472912) (lf 6641539518842936737816) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8560262138234951729288) (lf 8265006138411358617658) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443547845) (lf 107764890763326) (lf 16443547845) (lf 16443547845))) (node (node (lf 1138699) (lf 3244397) (lf 1138699) (lf 1138699)) (node (lf 127554691580068) (lf 900812289282998300) (lf 127554691580068) (lf 127554691580068)) (node (lf 53331750412305) (lf 1004396185324437524) (lf 53331750412305) (lf 53331750412305)) (lf 69826438324303)) (node (node (lf 26939175854089) (lf 13087522846) (lf 26939175854089) (lf 26939175854089)) (node (lf 3557187605) (lf 7379508364282998194206) (lf 3557187605) (lf 3557187605)) (node (lf 1777863) (lf 16376291444) (lf 1777863) (lf 1777863)) (lf 139654554599654)) (node (node (lf 10268893331) (lf 954875282128011340) (lf 10268893331) (lf 10268893331)) (node (lf 4362592305) (lf 1144030865128407124) (lf 4362592305) (lf 4362592305)) (node (lf 6241755165) (lf 129751902421006) (lf 6241755165) (lf 6241755165)) (lf 3178761))) (node (node (node (lf 13221601413) (lf 3547567) (lf 13221601413) (lf 13221601413)) (node (lf 88255274414891845003001860) (lf 7084360455804573614104) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1679437) (lf 8265069192104676802624) (lf 1679437) (lf 1679437)) (lf 16577781927)) (node (node (lf 7453250302387237781643) (lf 3375485) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8633913990596238000266) (lf 1144013269854748700) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14027432137) (lf 114359947386960) (lf 14027432137) (lf 14027432137)) (lf 16040960209)) (node (node (lf 114909770817679) (lf 116561320181844) (lf 114909770817679) (lf 114909770817679)) (node (lf 1098977826827436180) (lf 8265006123018195828766) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 729173) (lf 738678308946083848) (lf 729173) (lf 729173)) (lf 17114816747)) (node (node (lf 119307817394313) (lf 810727101253779472) (lf 119307817394313) (lf 119307817394313)) (node (lf 97926681115943859833552900) (lf 7527136372163099492404) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1826975) (lf 1310768) (lf 1826975) (lf 1826975)) (lf 3178773))) (node (node (node (lf 13356032135) (lf 3408207) (lf 13356032135) (lf 13356032135)) (node (lf 10847144904496058220550) (lf 9297996766251510611992) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 121510062301325) (lf 1004392885984198664) (lf 121510062301325) (lf 121510062301325)) (lf 7449960523)) (node (node (lf 774698310208405636) (lf 13087408144) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16040419471) (lf 900825483422728220) (lf 16040419471) (lf 16040419471)) (node (lf 1990867) (lf 1004417077253636134) (lf 1990867) (lf 1990867)) (lf 16846315699)) (node (node (lf 10403094675) (lf 12886237248) (lf 10403094675) (lf 10403094675)) (node (lf 11585104751532957909018) (lf 139649252048936) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1007709) (lf 104462731952136) (lf 1007709) (lf 1007709)) (lf 2089087)) (node (node (lf 837756402512576650) (lf 1135001673762045968) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 13893181639) (lf 112162668904506) (lf 13893181639) (lf 13893181639)) (node (lf 1892581) (lf 7674593222366639472676) (lf 1892581) (lf 1892581)) (lf 3440927)))) (node (node (node (node (lf 1335429) (lf 3309867) (lf 1335429) (lf 1335429)) (node (lf 8191210140627843104910) (lf 756688302966538264) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 114912455614601) (lf 139651667968076) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315693637) (lf 8560226090190170095654) (lf 7315693637) (lf 7315693637))) (node (node (lf 92919001325701) (lf 3514795) (lf 92919001325701) (lf 92919001325701)) (node (lf 2751766537) (lf 837756396002066460) (lf 2751766537) (lf 2751766537)) (node (lf 131405532684431) (lf 1044957718492545036) (lf 131405532684431) (lf 131405532684431)) (lf 130307900154029)) (node (node (lf 113810124972175) (lf 1143997876691820568) (lf 113810124972175) (lf 113810124972175)) (node (lf 11289920812058490978322) (lf 1144052852273938460) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 729111) (lf 14161576004) (lf 729111) (lf 729111)) (lf 134705544077493)) (node (node (lf 117110136283269) (lf 17047249022) (lf 117110136283269) (lf 117110136283269)) (node (lf 1432213955031851066) (lf 1144013272942362676) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 1663131) (lf 129751768203276) (lf 1663131) (lf 1663131)) (lf 1843393))) (node (node (node (lf 1409392645) (lf 3522875) (lf 1409392645) (lf 1409392645)) (node (lf 303139) (lf 9297870665461944008728) (lf 303139) (lf 303139)) (node (lf 5302231115) (lf 9371900854828492554298) (lf 5302231115) (lf 5302231115)) (node (lf 1892455) (lf 134153170223166) (lf 1892455) (lf 1892455))) (node (node (lf 2885804043) (lf 3285391) (lf 2885804043) (lf 2885804043)) (node (lf 1400875) (lf 1008898681950502940) (lf 1400875) (lf 1400875)) (node (lf 53331750363153) (lf 1062972117538930708) (lf 53331750363153) (lf 53331750363153)) (lf 1648386740300103758)) (node (node (lf 44531361882121) (lf 837761893560287267) (lf 44531361882121) (lf 44531361882121)) (node (lf 64324987412501) (lf 116558836432926) (lf 64324987412501) (lf 64324987412501)) (node (lf 2023635) (lf 1099005867393450088) (lf 2023635) (lf 2023635)) (lf 1693418338862825560)) (node (node (lf 10671546503) (lf 1135023667417153620) (lf 10671546503) (lf 10671546503)) (node (lf 1597507) (lf 112162266251316) (lf 1597507) (lf 1597507)) (node (lf 16980386013) (lf 9932505108) (lf 16980386013) (lf 16980386013)) (lf 3178765))) (node (node (node (lf 7231862348606289805445) (lf 3293509) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 99517145063557) (lf 9371756720948718764056) (lf 99517145063557) (lf 99517145063557)) (node (lf 59928820162629) (lf 9371900858127027437632) (lf 59928820162629) (lf 59928820162629)) (lf 7047028777)) (node (node (lf 42333143965709) (lf 3506557) (lf 42333143965709) (lf 42333143965709)) (node (lf 130303739076749) (lf 13690830876) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027432081) (lf 129756533358700) (lf 14027432081) (lf 14027432081)) (lf 1941737)) (node (node (lf 114909770817673) (lf 12080144436) (lf 114909770817673) (lf 114909770817673)) (node (lf 4362510361) (lf 9372080983420424912926) (lf 4362510361) (lf 4362510361)) (node (lf 6510288921) (lf 936836692550746120) (lf 6510288921) (lf 6510288921)) (lf 9372081034555501134010)) (node (node (lf 972861642219094152) (lf 927820693310242832) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 125908377215173) (lf 9371810779537410097204) (lf 125908377215173) (lf 125908377215173)) (node (lf 1585320401457348688) (lf 11946688562) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3293463))) (node (node (node (lf 22541666230281) (lf 3391829) (lf 22541666230281) (lf 22541666230281)) (node (lf 15503515783) (lf 7600923333064909127704) (lf 15503515783) (lf 15503515783)) (node (lf 130305886822541) (lf 122604673695752) (lf 130305886822541) (lf 130305886822541)) (lf 15906726091)) (node (node (lf 918828891447050372) (lf 1135014318145765392) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16040583311) (lf 1135012667535654940) (lf 16040583311) (lf 16040583311)) (node (lf 64327135043605) (lf 1004410480452206634) (lf 64327135043605) (lf 64327135043605)) (lf 7852679253)) (node (node (lf 7748434236364146507923) (lf 13691805772) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015911211163) (lf 9297996775047603634216) (lf 105015911211163) (lf 105015911211163)) (node (lf 1007691) (lf 129751499767816) (lf 1007691) (lf 1007691)) (lf 14093884494345342271550)) (node (node (lf 1279072873654468620) (lf 9297969740255699828752) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 13893165191) (lf 138550948364346) (lf 13893165191) (lf 13893165191)) (node (lf 1876131) (lf 1044925280483147812) (lf 1876131) (lf 1876131)) (lf 3178789)))) (node (node (node (node (lf 1335431) (lf 3244337) (lf 1335431) (lf 1335431)) (node (lf 106113677910169) (lf 864774695634042904) (lf 106113677910169) (lf 106113677910169)) (node (lf 128107668906181) (lf 139651802185806) (lf 128107668906181) (lf 128107668906181)) (node (lf 6778560549) (lf 13959299120) (lf 6778560549) (lf 6778560549))) (node (node (lf 110512261177481) (lf 3309923) (lf 110512261177481) (lf 110512261177481)) (node (lf 7046832169) (lf 927828389891653660) (lf 7046832169) (lf 7046832169)) (node (lf 8781650092566125265038) (lf 122605076348942) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16980484301)) (node (node (lf 10671480967) (lf 1335324) (lf 10671480967) (lf 10671480967)) (node (lf 133603213598867) (lf 8264898036627138740254) (lf 133603213598867) (lf 133603213598867)) (node (lf 778311) (lf 14966980688) (lf 778311) (lf 778311)) (lf 1103514964915290292)) (node (node (lf 954862087049461892) (lf 927847087293972544) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12953575583) (lf 13691617356) (lf 12953575583) (lf 12953575583)) (node (lf 6510321749) (lf 10738581518) (lf 6510321749) (lf 6510321749)) (lf 3227907))) (node (node (node (lf 4630683653) (lf 3277119) (lf 4630683653) (lf 4630683653)) (node (lf 1351843) (lf 7084306412609045069848) (lf 1351843) (lf 1351843)) (node (lf 99740291179273090748661770) (lf 7822320312737077985344) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449927719) (lf 127557308317776) (lf 7449927719) (lf 7449927719))) (node (node (lf 10403029131) (lf 3375481) (lf 10403029131) (lf 10403029131)) (node (lf 12550774955) (lf 837768490630152220) (lf 12550774955) (lf 12550774955)) (node (lf 114912858316945) (lf 10738098224) (lf 114912858316945) (lf 114912858316945)) (lf 16040911055)) (node (node (lf 10035389090457605750796) (lf 1144006672784883747) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 64324987297813) (lf 7084387480700872769566) (lf 64324987297813) (lf 64324987297813)) (node (lf 1826967) (lf 720652915320127496) (lf 1826967) (lf 1826967)) (lf 8389615675)) (node (node (lf 1677910025) (lf 684626310076760080) (lf 1677910025) (lf 1677910025)) (node (lf 1630403) (lf 138550545711156) (lf 1630403) (lf 1630403)) (node (lf 1826911) (lf 114359142055956) (lf 1826911) (lf 1826911)) (lf 3326221))) (node (node (node (lf 2617368583) (lf 3457353) (lf 2617368583) (lf 2617368583)) (node (lf 125905692565637) (lf 112160387203096) (lf 125905692565637) (lf 125905692565637)) (node (lf 100344827939109294114947140) (lf 9372081006510169096264) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 15638241481)) (node (node (lf 9887797112474236461060) (lf 3408255) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 129753983303820) (lf 16912449564) (lf 129753983303820) (lf 129753983303820)) (node (lf 15101206673) (lf 950357388916310052) (lf 15101206673) (lf 15101206673)) (lf 130857723298000)) (node (node (lf 936836693155233932) (lf 918841538447507508) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 434201) (lf 102265856147496) (lf 434201) (lf 434201)) (node (lf 15101272277) (lf 90169080578056) (lf 15101272277) (lf 15101272277)) (lf 1711436586065756268)) (node (node (lf 2080612379) (lf 774706006990241808) (lf 2080612379) (lf 2080612379)) (node (lf 8412670172896167502018) (lf 9371873829932193398836) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15101206689) (lf 15570567272) (lf 15101206689) (lf 15101206689)) (lf 3375389))) (node (node (node (lf 79790579942186610048679940) (lf 3539285) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 2751782949) (lf 9371810764144247308312) (lf 2751782949) (lf 2751782949)) (node (lf 8707854109071898132620) (lf 936823494854443016) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16846250155)) (node (node (lf 43432789811215) (lf 107213927677976) (lf 43432789811215) (lf 43432789811215)) (node (lf 130854635782286) (lf 1144024264971190300) (lf 130854635782286) (lf 130854635782286)) (node (lf 134704738771141) (lf 679984) (lf 134704738771141) (lf 134704738771141)) (lf 8389566549)) (node (node (lf 29139004497941) (lf 14228676692) (lf 29139004497941) (lf 29139004497941)) (node (lf 855786745484361882) (lf 7822284270745919422504) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1827037) (lf 78074720927756) (lf 1827037) (lf 1827037)) (lf 17114783983)) (node (node (lf 34636696870935) (lf 112159850332176) (lf 34636696870935) (lf 34636696870935)) (node (lf 40136939708425) (lf 113262583201856) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892515) (lf 114360215797796) (lf 1892515) (lf 1892515)) (lf 3309861))))) (node (node (node (node (node (lf 90117) (lf 3260711) (lf 90117) (lf 90117)) (node (lf 88521357615255) (lf 139647641436176) (lf 88521357615255) (lf 88521357615255)) (node (lf 99135754527527676485877828) (lf 116561655005256) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1597603) (lf 11140464678) (lf 1597603) (lf 1597603))) (node (node (lf 92918464454791) (lf 3490139) (lf 92918464454791) (lf 92918464454791)) (node (lf 57727649128487) (lf 8265096191712208519192) (lf 57727649128487) (lf 57727649128487)) (node (lf 61028197556295) (lf 1099000913752653832) (lf 61028197556295) (lf 61028197556295)) (lf 1639370194860933196)) (node (node (lf 87420906365067) (lf 878307490654584856) (lf 87420906365067) (lf 87420906365067)) (node (lf 167129056083984) (lf 1008919572671741980) (lf 167129056083984) (lf 167129056083984)) (node (lf 9003002018649834406084) (lf 127558314950704) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 68727329169461)) (node (node (lf 83418980840614172431630340) (lf 16912449571) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9224227823600260169882) (lf 9371846801737359360040) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827019) (lf 855771899526365196) (lf 1827019) (lf 1827019)) (lf 17114833121))) (node (node (node (lf 1335443) (lf 3195187) (lf 1335443) (lf 1335443)) (node (lf 123705863905425) (lf 1008889885857382424) (lf 123705863905425) (lf 123705863905425)) (node (lf 8560262142083443769540) (lf 139653010145376) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16443613413) (lf 104465550524466) (lf 16443613413) (lf 16443613413))) (node (node (lf 7379454317793297612932) (lf 3342697) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 128104447402121) (lf 810740295393411100) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535523155985) (lf 116009215361044) (lf 44535523155985) (lf 44535523155985)) (lf 139104127393965)) (node (node (lf 9346855575561) (lf 139648916504604) (lf 9346855575561) (lf 9346855575561)) (node (lf 1089973376418857106) (lf 927836091842150430) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 103367511432038938879508502) (lf 15839518828) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 8523800691)) (node (node (lf 2080563219) (lf 927851487487967304) (lf 2080563219) (lf 2080563219)) (node (lf 17114325151) (lf 17047060606) (lf 17114325151) (lf 17114325151)) (node (lf 8389369941) (lf 855761998687109134) (lf 8389369941) (lf 8389369941)) (lf 3318163))) (node (node (node (lf 13221568645) (lf 3408193) (lf 13221568645) (lf 13221568645)) (node (lf 10773132748219717271556) (lf 954857689203769368) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 13893197963) (lf 9298077853035035983936) (lf 13893197963) (lf 13893197963)) (node (lf 16577847527) (lf 134156257230956) (lf 16577847527) (lf 16577847527))) (node (node (lf 13624270987) (lf 3506553) (lf 13624270987) (lf 13624270987)) (node (lf 12550758539) (lf 954862082686615580) (lf 12550758539) (lf 12550758539)) (node (lf 123709085573265) (lf 1826976) (lf 123709085573265) (lf 123709085573265)) (lf 17114718415)) (node (node (lf 114908697059469) (lf 1409091) (lf 114908697059469) (lf 114908697059469)) (node (lf 99517749035156) (lf 7527136360068471586846) (lf 99517749035156) (lf 99517749035156)) (node (lf 1777753) (lf 639585917098639368) (lf 1777753) (lf 1777753)) (lf 16980599019)) (node (node (lf 88520954929289) (lf 9371630615761105649680) (lf 88520954929289) (lf 88520954929289)) (node (lf 42336097181701) (lf 9297996781644673400884) (lf 42336097181701) (lf 42336097181701)) (node (lf 1843423) (lf 1044925284241702948) (lf 1843423) (lf 1843423)) (lf 3490065))) (node (node (node (lf 11208351879) (lf 3457357) (lf 11208351879) (lf 11208351879)) (node (lf 1368103) (lf 139648178307096) (lf 1368103) (lf 1368103)) (node (lf 121510062301381) (lf 950340894362599432) (lf 121510062301381) (lf 121510062301381)) (lf 7449976939)) (node (node (lf 112709673787525) (lf 112163272884259) (lf 112709673787525) (lf 112709673787525)) (node (lf 16040419495) (lf 954865381221548060) (lf 16040419495) (lf 16040419495)) (node (lf 679955) (lf 950357389050527782) (lf 679955) (lf 679955)) (lf 16443662515)) (node (node (lf 3422724115) (lf 12482797626) (lf 3422724115) (lf 3422724115)) (node (lf 1531963) (lf 116559507521576) (lf 1531963) (lf 1531963)) (node (lf 14564270233) (lf 9127198728) (lf 14564270233) (lf 14564270233)) (lf 16980599029)) (node (node (lf 12550660251) (lf 7084306408210998558736) (lf 12550660251) (lf 12550660251)) (node (lf 1630279) (lf 9372080995515052818484) (lf 1630279) (lf 1630279)) (node (lf 876647) (lf 1098992669026058320) (lf 876647) (lf 876647)) (lf 3522845)))) (node (node (node (node (lf 1106053) (lf 3195179) (lf 1106053) (lf 1106053)) (node (lf 105014166282383) (lf 7527172381168909221904) (lf 105014166282383) (lf 105014166282383)) (node (lf 99135754527527676485861384) (lf 116561923440716) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047258181) (lf 127554489745446) (lf 7047258181) (lf 7047258181))) (node (node (lf 110512261111943) (lf 3440993) (lf 110512261111943) (lf 110512261111943)) (node (lf 3288670245) (lf 756691601501437980) (lf 3288670245) (lf 3288670245)) (node (lf 100948774286038799349235726) (lf 14161117196) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 15906726093)) (node (node (lf 9731956871) (lf 954870333587488792) (lf 9731956871) (lf 9731956871)) (node (lf 1466419) (lf 1144030862041055260) (lf 1466419) (lf 1466419)) (node (lf 9003002017000365523092) (lf 14161526846) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 139104664461525)) (node (node (lf 99516071190661) (lf 17046683683) (lf 99516071190661) (lf 99516071190661)) (node (lf 69823350956063) (lf 9371873823335123632168) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056403) (lf 936825693676109836) (lf 2056403) (lf 2056403)) (lf 17114603713))) (node (node (node (lf 872488965) (lf 3359035) (lf 872488965) (lf 872488965)) (node (lf 1008911880453079192) (lf 86871619387416) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8560262142083443769480) (lf 9371810782835944980538) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443547813) (lf 114361960628286) (lf 16443547813) (lf 16443547813))) (node (node (lf 1006739467) (lf 3309933) (lf 1006739467) (lf 1006739467)) (node (lf 1044928033423917192) (lf 918826688060915740) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 53331750395977) (lf 14161182740) (lf 53331750395977) (lf 53331750395977)) (lf 69826438291535)) (node (node (lf 44531361898505) (lf 864780749256523806) (lf 44531361898505) (lf 44531361898505)) (node (lf 7852171315) (lf 102265185058846) (lf 7852171315) (lf 7852171315)) (node (lf 2023641) (lf 1062972120760156228) (lf 2023641) (lf 2023641)) (lf 974953)) (node (node (lf 10671562903) (lf 954875284275494988) (lf 10671562903) (lf 10671562903)) (node (lf 175926223028272) (lf 102266661453876) (lf 175926223028272) (lf 175926223028272)) (node (lf 8389369885) (lf 10738630676) (lf 8389369885) (lf 8389369885)) (lf 3211529))) (node (node (node (lf 11074183301) (lf 3178821) (lf 11074183301) (lf 11074183301)) (node (lf 99517413531813) (lf 7527082313574408159256) (lf 99517413531813) (lf 99517413531813)) (node (lf 59928551710789) (lf 9298086860234290741312) (lf 59928551710789) (lf 59928551710789)) (lf 15503777959)) (node (node (lf 1155085) (lf 3391869) (lf 1155085) (lf 1155085)) (node (lf 95119232770189) (lf 12482723868) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724066449) (lf 116012436684880) (lf 114912724066449) (lf 114912724066449)) (lf 1958121)) (node (node (lf 88520417976457) (lf 139649520787582) (lf 88520417976457) (lf 88520417976457)) (node (lf 1098977826827436180) (lf 9298023791147809767454) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 5973385241) (lf 87970057420808) (lf 5973385241) (lf 5973385241)) (lf 17114816699)) (node (node (lf 720660063086346376) (lf 9663905808) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 117111747322053) (lf 7822284277342989189172) (lf 117111747322053) (lf 117111747322053)) (node (lf 1843297) (lf 104464342564912) (lf 1843297) (lf 1843297)) (lf 3227925))) (node (node (node (lf 7305658333200028598407) (lf 3440975) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10847144904496058220550) (lf 9371783742546483036184) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 130306155323533) (lf 950350789967396872) (lf 130306155323533) (lf 130306155323533)) (lf 7449960491)) (node (node (lf 918813498284261508) (lf 864780748316999696) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12819161231) (lf 918839882200645660) (lf 12819161231) (lf 12819161231)) (node (lf 1728659) (lf 1044951123167608870) (lf 1728659) (lf 1728659)) (lf 9224480056519836713138)) (node (node (lf 12013707411) (lf 12885450816) (lf 12013707411) (lf 12013707411)) (node (lf 11585104751532957843482) (lf 7084387486198430908456) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 761883) (lf 107761266884616) (lf 761883) (lf 761883)) (lf 14093884496544902529118)) (node (node (lf 1279038238836817932) (lf 1144008873016803344) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15503794375) (lf 113262180548666) (lf 15503794375) (lf 15503794375)) (node (lf 1925349) (lf 8560036937906308562980) (lf 1925349) (lf 1925349)) (lf 3473695)))) (node (node (node (node (lf 1597573) (lf 3326251) (lf 1597573) (lf 1597573)) (node (lf 8191210140627843072142) (lf 810731499300290584) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 128106595147913) (lf 116562057658446) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315693605) (lf 129753781469226) (lf 7315693605) (lf 7315693605))) (node (node (lf 110511187370117) (lf 3539297) (lf 110511187370117) (lf 110511187370117)) (node (lf 7046766629) (lf 864777994168942620) (lf 7046766629) (lf 7046766629)) (node (lf 8781650092566125297862) (lf 1071979316256817164) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16980484325)) (node (node (lf 13892722831) (lf 1143997876692082712) (lf 13892722831) (lf 13892722831)) (node (lf 102816485367955) (lf 92369580261406) (lf 102816485367955) (lf 102816485367955)) (node (lf 680007) (lf 14966882372) (lf 680007) (lf 680007)) (lf 1135041812513980628)) (node (node (lf 810731505810817156) (lf 1008913531397734458) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1432213954964701214) (lf 12483657786) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 2056347) (lf 7674728317161321299980) (lf 2056347) (lf 2056347)) (lf 139654889996480))) (node (node (node (lf 2483134469) (lf 3162431) (lf 2483134469) (lf 2483134469)) (node (lf 319523) (lf 9371657641756916432920) (lf 319523) (lf 319523)) (node (lf 7181279307) (lf 9372080998813587701818) (lf 7181279307) (lf 7181279307)) (node (lf 7449944167) (lf 114362363281476) (lf 7449944167) (lf 7449944167))) (node (node (lf 2885902347) (lf 3342703) (lf 2885902347) (lf 2885902347)) (node (lf 1342104577679573002) (lf 1409052) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 114912858317001) (lf 116009618112550) (lf 114912858317001) (lf 114912858317001)) (lf 17114718443)) (node (node (lf 44533509398541) (lf 837761894164414504) (lf 44533509398541) (lf 44533509398541)) (node (lf 3557072917) (lf 123155906297886) (lf 3557072917) (lf 3557072917)) (node (lf 1728663) (lf 1099008065611399276) (lf 1728663) (lf 1728663)) (lf 2056315)) (node (node (lf 711652314142883974) (lf 1144030866671910996) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 565315) (lf 113261777895476) (lf 565315) (lf 565315)) (node (lf 14832804045) (lf 97866467393556) (lf 14832804045) (lf 14832804045)) (lf 3195149))) (node (node (node (lf 1105927) (lf 3375433) (lf 1105927) (lf 1105927)) (node (lf 125906229469349) (lf 102264782405656) (lf 125906229469349) (lf 125906229469349)) (node (lf 44535388872717) (lf 9371954901322555981888) (lf 44535388872717) (lf 44535388872717)) (lf 13282128667113555558440)) (node (node (lf 9887797105876965343236) (lf 3539325) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 95119165653132) (lf 13825064988) (lf 95119165653132) (lf 95119165653132)) (node (lf 15101206729) (lf 130856850292846) (lf 15101206729) (lf 15101206729)) (lf 15906709713)) (node (node (lf 720655664502898824) (lf 13087703092) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 532533) (lf 11544100904) (lf 532533) (lf 532533)) (node (lf 729161) (lf 1044923083607834632) (lf 729161) (lf 729161)) (lf 2072701)) (node (node (lf 972865490711134344) (lf 954842291477118992) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 117111478853765) (lf 9371846808334429126708) (lf 117111478853765) (lf 117111478853765)) (node (lf 1585320401457315920) (lf 12751994942) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3375385))) (node (node (node (lf 40133852274697) (lf 3424597) (lf 40133852274697) (lf 40133852274697)) (node (lf 1035920284480454790) (lf 7822284261949826400280) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8707854109071898132676) (lf 950357387037261832) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 15906726059)) (node (node (lf 918828891648401540) (lf 1144021517400522768) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 104465014505614) (lf 1144019866924613660) (lf 104465014505614) (lf 104465014505614)) (node (lf 102762974726248130400632900) (lf 1004417077522071594) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 68727329415253)) (node (node (lf 1220629) (lf 13826023502) (lf 1220629) (lf 1220629)) (node (lf 138001528610987) (lf 9371783751342576058408) (lf 138001528610987) (lf 138001528610987)) (node (lf 614427) (lf 9002866866674037407752) (lf 614427) (lf 614427)) (lf 17114816759)) (node (node (lf 10478164980977407000588) (lf 9371756716550672252944) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8486430125394151096454) (lf 139650460008506) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925351) (lf 97867541135396) (lf 1925351) (lf 1925351)) (lf 3195173)))) (node (node (node (node (lf 1597575) (lf 3260721) (lf 1597575) (lf 1597575)) (node (lf 123705863954585) (lf 900803493189877784) (lf 123705863954585) (lf 123705863954585)) (node (lf 119310502109321) (lf 123159530176596) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906709733) (lf 15570108464) (lf 15906709733) (lf 15906709733))) (node (node (lf 110512261243017) (lf 3342691) (lf 110512261243017) (lf 110512261243017)) (node (lf 57727649128457) (lf 954849988058529820) (lf 57727649128457) (lf 57727649128457)) (node (lf 8781650092016033906830) (lf 14161133582) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16980484269)) (node (node (lf 13892706439) (lf 1597468) (lf 13892706439) (lf 13892706439)) (node (lf 837768498751226002) (lf 9297915704756752678942) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 778263) (lf 15570985064) (lf 778263) (lf 778263)) (lf 9298262528114529304756)) (node (node (lf 954862087250813060) (lf 954868685058244672) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 140200686117023) (lf 13825835086) (lf 140200686117023) (lf 140200686117023)) (node (lf 6510321741) (lf 936836692953399310) (lf 6510321741) (lf 6510321741)) (lf 3252619))) (node (node (node (lf 4630814725) (lf 3309887) (lf 4630814725) (lf 4630814725)) (node (lf 1368227) (lf 7822176175558769311768) (lf 1368227) (lf 1368227)) (node (lf 13893214411) (lf 8265042170506912530496) (lf 13893214411) (lf 13893214411)) (node (lf 16040927463) (lf 129756331606096) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476770955) (lf 3408249) (lf 11476770955) (lf 11476770955)) (node (lf 11611234443) (lf 864790088797028380) (lf 11611234443) (lf 11611234443)) (node (lf 123709085573321) (lf 14161281072) (lf 123709085573321) (lf 123709085573321)) (lf 1958119)) (node (node (lf 10035389090457605750792) (lf 1144006672785104936) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 99517816152213) (lf 8264979101420431556638) (lf 99517816152213) (lf 99517816152213)) (node (lf 2023623) (lf 630578717843881992) (lf 2023623) (lf 2023623)) (lf 8523833459)) (node (node (lf 1677893641) (lf 6198790635077291409424) (lf 1677893641) (lf 1677893641)) (node (lf 1663171) (lf 139650057355316) (lf 1663171) (lf 1663171)) (node (lf 794719) (lf 129752305074196) (lf 794719) (lf 794719)) (lf 3162383))) (node (node (node (lf 9597689991) (lf 3490121) (lf 9597689991) (lf 9597689991)) (node (lf 6641602578041397330052) (lf 113259898847256) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 100344237589254090412032012) (lf 8265069198701746569292) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 15638241449)) (node (node (lf 95117487743115) (lf 3441023) (lf 95117487743115) (lf 95117487743115)) (node (lf 1062944631225090188) (lf 17046683676) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8265082710607389065360) (lf 14161313828) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 7852679219)) (node (node (lf 936836693155233928) (lf 954870335466537012) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 4362412057) (lf 105564391079976) (lf 4362412057) (lf 4362412057)) (node (lf 14564368585) (lf 8560027915313891016712) (lf 14564368585) (lf 14564368585)) (lf 1711436586065756252)) (node (node (lf 3959660571) (lf 86871082516496) (lf 3959660571) (lf 3959660571)) (node (lf 7822338331541218279556) (lf 8265096207105371308084) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8302034753247350751392) (lf 15839002732) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3391773))) (node (node (node (lf 79791760605864921497911300) (lf 3359063) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 22542605918217) (lf 7822338305145354944536) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707854107422429315212) (lf 1004417075240370184) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 15772246187)) (node (node (lf 43432789794827) (lf 13087473688) (lf 43432789794827) (lf 43432789794827)) (node (lf 130854635749518) (lf 954875276826345500) (lf 130854635749518) (lf 130854635749518)) (node (lf 119311307415701) (lf 1728560) (lf 119311307415701) (lf 119311307415701)) (lf 8389566517)) (node (node (lf 46731190542357) (lf 15033172003) (lf 46731190542357) (lf 46731190542357)) (node (lf 1126004372998078634) (lf 8265006128515753967656) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1810643) (lf 7010402336126691033100) (lf 1810643) (lf 1810643)) (lf 17114718399)) (node (node (lf 10551960965571011592206) (lf 113259361976336) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 57729796874309) (lf 116561118134336) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925315) (lf 127554355527716) (lf 1925315) (lf 1925315)) (lf 3326245))))) (node (node (node (node (node (lf 90119) (lf 3309863) (lf 90119) (lf 90119)) (node (lf 88521357615247) (lf 7379562399781945344016) (lf 88521357615247) (lf 88521357615247)) (node (lf 99135164195684672269221896) (lf 123158724870216) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 8929278100447367282850) (lf 936839987327270950) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 110510650499207) (lf 3318163) (lf 110510650499207) (lf 110510650499207)) (node (lf 2751782921) (lf 9298167903037351002136) (lf 2751782921) (lf 2751782921)) (node (lf 61028197556239) (lf 1004380791624548364) (lf 61028197556239) (lf 61028197556239)) (lf 1639378441399517260)) (node (node (lf 9731956875) (lf 918817891967852568) (lf 9731956875) (lf 9731956875)) (node (lf 167130062790672) (lf 1135020364117164060) (lf 167130062790672) (lf 167130062790672)) (node (lf 8117540287063797563540) (lf 130856849883184) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 139104664576213)) (node (node (lf 99516071190675) (lf 16912769148) (lf 99516071190675) (lf 99516071190675)) (node (lf 1564735) (lf 7822338313941447966760) (lf 1564735) (lf 1564735)) (node (lf 2056415) (lf 936836692819181580) (lf 2056415) (lf 2056415)) (lf 17114833089))) (node (node (node (lf 1597587) (lf 3227955) (lf 1597587) (lf 1597587)) (node (lf 123708011454617) (lf 1134990677302804504) (lf 123708011454617) (lf 123708011454617)) (node (lf 7969930299079227113608) (lf 139654889193596) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906676933) (lf 129754318340146) (lf 15906676933) (lf 15906676933))) (node (node (lf 7379454317793767399558) (lf 3178861) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 128104447385737) (lf 11274616860) (lf 128104447385737) (lf 128104447385737)) (node (lf 53331750412361) (lf 950349691261059092) (lf 53331750412361) (lf 53331750412361)) (lf 9298226494919463764140)) (node (node (lf 26939175854093) (lf 139651063988252) (lf 26939175854093) (lf 26939175854093)) (node (lf 1482805) (lf 98966650126366) (lf 1482805) (lf 1482805)) (node (lf 1777875) (lf 15973638254) (lf 1777875) (lf 1777875)) (lf 17114783987)) (node (node (lf 2080563207) (lf 1144024269602144328) (lf 2080563207) (lf 2080563207)) (node (lf 1144019871287689374) (lf 954875282731991116) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 6241820701) (lf 936826793187737614) (lf 6241820701) (lf 6241820701)) (lf 3326211))) (node (node (node (lf 10000375941) (lf 3506497) (lf 10000375941) (lf 10000375941)) (node (lf 10773348927599102173218) (lf 1144008873553674264) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 15772246155) (lf 9371864829330008408128) (lf 15772246155) (lf 15772246155)) (node (lf 16040911047) (lf 9003083069142965534782) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476885643) (lf 3187075) (lf 11476885643) (lf 11476885643)) (node (lf 15772115115) (lf 1008905279020367900) (lf 15772115115) (lf 15772115115)) (node (lf 14027448465) (lf 116011228725310) (lf 14027448465) (lf 14027448465)) (lf 16040960233)) (node (node (lf 88520417992841) (lf 1597612) (lf 88520417992841) (lf 88520417992841)) (node (lf 134152566751396) (lf 7600923336363444011038) (lf 134152566751396) (lf 134152566751396)) (node (lf 6510288981) (lf 78074452492296) (lf 6510288981) (lf 6510288981)) (lf 16980598971)) (node (node (lf 88520954912905) (lf 711647907975233552) (lf 88520954912905) (lf 88520954912905)) (node (lf 97926681079912863791333380) (lf 9371783757939645825076) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1827023) (lf 11141382182) (lf 1827023) (lf 1827023)) (lf 3522833))) (node (node (node (lf 13355835527) (lf 3490125) (lf 13355835527) (lf 13355835527)) (node (lf 1324080283297005574) (lf 7527109335172172431384) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 130306155323589) (lf 1004384089891045384) (lf 130306155323589) (lf 130306155323589)) (lf 7315742795)) (node (node (lf 112711552868493) (lf 107212047613968) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819193999) (lf 1135009369000722460) (lf 12819193999) (lf 12819193999)) (node (lf 1745107) (lf 14161330214) (lf 1745107) (lf 1745107)) (lf 16846348531)) (node (node (lf 82814444134824463330082835) (lf 13087752250) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 34638576115755) (lf 123156577386536) (lf 34638576115755) (lf 34638576115755)) (node (lf 1008925627771322520) (lf 855758700152225800) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 16980549869)) (node (node (lf 12550627475) (lf 7600815242275805528080) (lf 12550627475) (lf 12550627475)) (node (lf 5302198343) (lf 105565599039546) (lf 5302198343) (lf 5302198343)) (node (lf 942187) (lf 747687701318516772) (lf 942187) (lf 942187)) (lf 3359007)))) (node (node (node (node (lf 1138821) (lf 3244331) (lf 1138821) (lf 1138821)) (node (lf 8191075032088930599054) (lf 9298167898639304491024) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 128106595147973) (lf 123158993305676) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047258149) (lf 129753513033766) (lf 7047258149) (lf 7047258149))) (node (node (lf 84122371432581) (lf 3473761) (lf 84122371432581) (lf 84122371432581)) (node (lf 26940786647049) (lf 810734797835190300) (lf 26940786647049) (lf 26940786647049)) (node (lf 100949364644900102929465358) (lf 14966423564) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 15906726061)) (node (node (lf 113809185431687) (lf 1008913529116033048) (lf 113809185431687) (lf 113809185431687)) (node (lf 11289668610479358230546) (lf 1135030259721961500) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 729159) (lf 14966833214) (lf 729159) (lf 729159)) (lf 139104664461493)) (node (node (lf 117108257235077) (lf 17046986878) (lf 117108257235077) (lf 117108257235077)) (node (lf 69823216705567) (lf 9372080988917983051816) (lf 69823216705567) (lf 69823216705567)) (node (lf 1728667) (lf 104463000387596) (lf 1728667) (lf 1728667)) (lf 2072801))) (node (node (node (lf 2483101701) (lf 3391803) (lf 2483101701) (lf 2483101701)) (node (lf 1008911880453079184) (lf 6862900447727854010392) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8560262142083443753096) (lf 9298086856935755857978) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15369543845) (lf 129755123646526) (lf 15369543845) (lf 15369543845))) (node (node (lf 2885787659) (lf 3342701) (lf 2885787659) (lf 2885787659)) (node (lf 127554691580040) (lf 927833887449874460) (lf 127554691580040) (lf 127554691580040)) (node (lf 44535388905489) (lf 1044957719029415956) (lf 44535388905489) (lf 44535388905489)) (lf 1648386740300103782)) (node (node (lf 44533509398543) (lf 954870333990141982) (lf 44533509398543) (lf 44533509398543)) (node (lf 29140480991253) (lf 105563719991326) (lf 29140480991253) (lf 29140480991253)) (node (lf 1777815) (lf 1098994320709419076) (lf 1777815) (lf 1777815)) (lf 958569)) (node (node (lf 10268893319) (lf 1135019269370642508) (lf 10268893319) (lf 10268893319)) (node (lf 12953575585) (lf 105565196386356) (lf 12953575585) (lf 12953575585)) (node (lf 15101305045) (lf 90169885884436) (lf 15101305045) (lf 15101305045)) (lf 3227913))) (node (node (node (lf 13221666949) (lf 3195205) (lf 13221666949) (lf 13221666949)) (node (lf 95119098552453) (lf 7822230218754297856024) (lf 95119098552453) (lf 95119098552453)) (node (lf 42336231399437) (lf 9371873836529263165504) (lf 42336231399437) (lf 42336231399437)) (lf 9076870068535266164902)) (node (node (lf 15944059559947) (lf 3416479) (lf 15944059559947) (lf 15944059559947)) (node (lf 130303739125925) (lf 12885426204) (lf 130303739125925) (lf 130303739125925)) (node (lf 15101206733) (lf 122609506451536) (lf 15101206733) (lf 15101206733)) (lf 16040927441)) (node (node (lf 114908697043081) (lf 12080021539) (lf 114908697043081) (lf 114908697043081)) (node (lf 134152566636692) (lf 9371810767442782191646) (lf 134152566636692) (lf 134152566636692)) (node (lf 6510288969) (lf 10738532360) (lf 6510288969) (lf 6510288969)) (lf 16846315707)) (node (node (lf 7969714099905612644488) (lf 864770297587531792) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 125907840344261) (lf 8265006135112823734324) (lf 125907840344261) (lf 125907840344261)) (node (lf 12986944728738600517712) (lf 114359947362352) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3277077))) (node (node (node (lf 1122313) (lf 3457359) (lf 1122313) (lf 1122313)) (node (lf 11342766215) (lf 7379562404179991855128) (lf 11342766215) (lf 11342766215)) (node (lf 130306960629957) (lf 1004393985495842824) (lf 130306960629957) (lf 130306960629957)) (lf 16040960235)) (node (node (lf 7527046280383705464964) (lf 878307490117713936) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040583335) (lf 927847081589604380) (lf 16040583335) (lf 16040583335)) (node (lf 1744981) (lf 14161362986) (lf 1744981) (lf 1744981)) (lf 2007157)) (node (node (lf 12013723795) (lf 13087801408) (lf 12013723795) (lf 12013723795)) (node (lf 11585104749883086422042) (lf 7600896320263237877800) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 680011) (lf 114358336749576) (lf 680011) (lf 680011)) (lf 14093884496544902398014)) (node (node (lf 10478164980977407000588) (lf 98965710602256) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 13490512007) (lf 116560715481146) (lf 13490512007) (lf 13490512007)) (node (lf 1990885) (lf 11006246948) (lf 1990885) (lf 1990885)) (lf 3490079)))) (node (node (node (node (lf 1138823) (lf 3178801) (lf 1138823) (lf 1138823)) (node (lf 8191210140077751713934) (lf 10200776728) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 128107132035269) (lf 123159127523406) (lf 128107132035269) (lf 128107132035269)) (node (lf 7852564549) (lf 12751192112) (lf 7852564549) (lf 7852564549))) (node (node (lf 92919001391241) (lf 3162467) (lf 92919001391241) (lf 92919001391241)) (node (lf 57727112224777) (lf 900806791724777500) (lf 57727112224777) (lf 57727112224777)) (node (lf 8191291231262545068174) (lf 116009215311886) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 15906676941)) (node (node (lf 10671480971) (lf 1144021517937393688) (lf 10671480971) (lf 10671480971)) (node (lf 133603213615283) (lf 6862945487022662680606) (lf 133603213615283) (lf 133603213615283)) (node (lf 974931) (lf 13959323728) (lf 974931) (lf 974931)) (lf 1135041812513980596)) (node (node (lf 954846693886673028) (lf 900825489529700416) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12953575611) (lf 12886310976) (lf 12953575611) (lf 12953575611)) (node (lf 9224371956932425629850) (lf 81373390077966) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3162371))) (node (node (node (lf 4630618117) (lf 3211583) (lf 4630618117) (lf 4630618117)) (node (lf 352291) (lf 6641584554839210524696) (lf 352291) (lf 352291)) (node (lf 5167996939) (lf 7527172407557188288576) (lf 5167996939) (lf 5167996939)) (node (lf 7047274535) (lf 127556503011396) (lf 7047274535) (lf 7047274535))) (node (node (lf 5033517067) (lf 3482023) (lf 5033517067) (lf 5033517067)) (node (lf 1342130966965346338) (lf 139649520484380) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 123709085573325) (lf 122606687879206) (lf 123709085573325) (lf 123709085573325)) (lf 1958123)) (node (node (lf 44533509398537) (lf 918841537642201128) (lf 44533509398537) (lf 44533509398537)) (node (lf 7852171301) (lf 138549069316126) (lf 7852171301) (lf 7852171301)) (node (lf 1827015) (lf 1099008066416705644) (lf 1827015) (lf 1827015)) (lf 8523849851)) (node (node (lf 1253401) (lf 1144037463741677664) (lf 1253401) (lf 1253401)) (node (lf 614467) (lf 116560312827956) (lf 614467) (lf 614467)) (node (lf 16980353237) (lf 7674647256766074994708) (lf 16980353237) (lf 16980353237)) (lf 3244301))) (node (node (node (lf 1006706695) (lf 3408201) (lf 1006706695) (lf 1006706695)) (node (lf 99517413499013) (lf 105563317338136) (lf 99517413499013) (lf 99517413499013)) (node (lf 59928820162573) (lf 9372081002112122585152) (lf 59928820162573) (lf 59928820162573)) (lf 15638257865)) (node (node (lf 9887797112474236461066) (lf 3359103) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 129753983303844) (lf 14227767324) (lf 129753983303844) (lf 129753983303844)) (node (lf 123709085524113) (lf 1004393987374891044) (lf 123709085524113) (lf 123709085524113)) (lf 1941713)) (node (node (lf 7674566190327676371080) (lf 837768497676632116) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 3557105689) (lf 98967321215016) (lf 3557105689) (lf 3557105689)) (node (lf 5973286937) (lf 6125057697579801018376) (lf 5973286937) (lf 5973286937)) (lf 68727732084845)) (node (node (lf 972865490711117960) (lf 1134986279256293392) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 125908377247941) (lf 9298077846437966217268) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101304993) (lf 13154648132) (lf 15101304993) (lf 15101304993)) (lf 3408153))) (node (node (node (lf 40134926016521) (lf 3473749) (lf 40134926016521) (lf 40134926016521)) (node (lf 1384489) (lf 8265006119719660945432) (lf 1384489) (lf 1384489)) (node (lf 8117504253868195217548) (lf 14161084424) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16846282987)) (node (node (lf 1171471) (lf 107212584484888) (lf 1171471) (lf 1171471)) (node (lf 130854635782310) (lf 954873077803057180) (lf 130854635782310) (lf 130854635782310)) (node (lf 102762089264516544363790356) (lf 1044957720505810986) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 68727329415221)) (node (node (lf 15944596496403) (lf 14227767331) (lf 15944596496403) (lf 15944596496403)) (node (lf 102816351084699) (lf 7379562412976084877352) (lf 102816351084699) (lf 102816351084699)) (node (lf 1007643) (lf 720654015100207116) (lf 1007643) (lf 1007643)) (lf 17114816751)) (node (node (lf 1279072873654419468) (lf 102264245534736) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1646665) (lf 109964048269376) (lf 1646665) (lf 1646665)) (node (lf 1990887) (lf 7674647265562168016932) (lf 1990887) (lf 1990887)) (lf 3227941)))) (node (node (node (node (lf 1204363) (lf 3309873) (lf 1204363) (lf 1204363)) (node (lf 106113677910161) (lf 918817891967795224) (lf 106113677910161) (lf 106113677910161)) (node (lf 128106595131529) (lf 138552693194836) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443580645) (lf 15838576688) (lf 16443580645) (lf 16443580645))) (node (node (lf 6198790635083801870468) (lf 3178857) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7046766601) (lf 1008893184392282140) (lf 7046766601) (lf 7046766601)) (node (lf 1712209) (lf 14966439950) (lf 1712209) (lf 1712209)) (lf 15906480301)) (node (node (lf 13892837519) (lf 105564055535644) (lf 13892837519) (lf 13892837519)) (node (lf 1089973376486105250) (lf 9371702681051725103134) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 974919) (lf 15571083368) (lf 974919) (lf 974919)) (lf 1135041811574325428)) (node (node (lf 1237015) (lf 1008911880586788928) (lf 1237015) (lf 1237015)) (node (lf 12819325087) (lf 14228488276) (lf 12819325087) (lf 12819325087)) (node (lf 8389402717) (lf 90169483231246) (lf 8389402717) (lf 8389402717)) (lf 3260675))) (node (node (node (lf 9463472261) (lf 3326271) (lf 9463472261) (lf 9463472261)) (node (lf 1400995) (lf 8264898033328603856920) (lf 1400995) (lf 1400995)) (node (lf 15772262603) (lf 9298059838636526469184) (lf 15772262603) (lf 15772262603)) (node (lf 16577798375) (lf 134154378182736) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624254603) (lf 3424633) (lf 13624254603) (lf 13624254603)) (node (lf 15772000427) (lf 900818886352863260) (lf 15772000427) (lf 15772000427)) (node (lf 14027448521) (lf 14966587440) (lf 14027448521) (lf 14027448521)) (lf 2089199)) (node (node (lf 10035389090457605734408) (lf 1144021519011135528) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 134702322573477) (lf 9297996769550045495326) (lf 134702322573477) (lf 134702322573477)) (node (lf 1630359) (lf 76974940848136) (lf 1630359) (lf 1630359)) (lf 8523833403)) (node (node (lf 10330573011789929414664) (lf 83572547584016) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1613893) (lf 7600896326860307644468) (lf 1613893) (lf 1613893)) (node (lf 778319) (lf 134150351650836) (lf 778319) (lf 778319)) (lf 3211535))) (node (node (node (lf 10134560903) (lf 3293515) (lf 10134560903) (lf 10134560903)) (node (lf 8412490009117514285188) (lf 116558433779736) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 100344827939109294114947084) (lf 9372081008709192351820) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 15638012073)) (node (node (lf 112709673787531) (lf 3473791) (lf 112709673787531) (lf 112709673787531)) (node (lf 129753983254668) (lf 864793387331960860) (lf 129753983254668) (lf 129753983254668)) (node (lf 696403) (lf 14966620196) (lf 696403) (lf 696403)) (lf 8255332403)) (node (node (lf 936836693155217544) (lf 1135014320561684532) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 532521) (lf 109962437656616) (lf 532521) (lf 532521)) (node (lf 14564368537) (lf 747672308155727880) (lf 14564368537) (lf 14564368537)) (lf 1711436586065690716)) (node (node (lf 3959676955) (lf 7084261372214724771856) (lf 3959676955) (lf 3959676955)) (node (lf 8412634141899923931268) (lf 9371900851529957670964) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 843877) (lf 16375873652) (lf 843877) (lf 843877)) (lf 3440925))) (node (node (node (lf 79791760605869320014209030) (lf 3424599) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57727112241189) (lf 8265060162915189489688) (lf 57727112241189) (lf 57727112241189)) (node (lf 8707854109071898083468) (lf 1062965519663857672) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 9224444023324234301610)) (node (node (lf 43432789794823) (lf 837753097467224088) (lf 43432789794823) (lf 43432789794823)) (node (lf 35737416572945) (lf 1135019264605519900) (lf 35737416572945) (lf 35737416572945)) (node (lf 134705007206597) (lf 1826864) (lf 134705007206597) (lf 134705007206597)) (lf 7852564565)) (node (node (lf 46731190509573) (lf 15033720928) (lf 46731190509573) (lf 46731190509573)) (node (lf 1126004372998078618) (lf 9298023796645367906344) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1810635) (lf 7674485122781442850828) (lf 1810635) (lf 1810635)) (lf 140204578889919)) (node (node (lf 10551960982613777399830) (lf 116557896908816) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 44535120437257) (lf 123158187999296) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925283) (lf 129753378816036) (lf 1925283) (lf 1925283)) (lf 3162407))))) (node (node (node (node (node (lf 155655) (lf 3326247) (lf 155655) (lf 155655)) (node (lf 105014166282395) (lf 7600923328666862616592) (lf 105014166282395) (lf 105014166282395)) (node (lf 99135754527523827993837576) (lf 138551887888456) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1876069) (lf 1044926379994775590) (lf 1876069) (lf 1876069))) (node (node (lf 92919001325703) (lf 3375457) (lf 92919001325703) (lf 92919001325703)) (node (lf 7046766631) (lf 9371954879332323426328) (lf 7046766631) (lf 7046766631)) (node (lf 61028197523471) (lf 122606285062156) (lf 61028197523471) (lf 61028197523471)) (lf 1639378441399468108)) (node (node (lf 113809185431691) (lf 918817891968114712) (lf 113809185431691) (lf 113809185431691)) (node (lf 1369129474381381648) (lf 1144027563506122780) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 9003002018649834406036) (lf 14161428530) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 139104664576181)) (node (node (lf 117108257235091) (lf 16912449603) (lf 117108257235091) (lf 117108257235091)) (node (lf 35738356244511) (lf 8265060171711282511912) (lf 35738356244511) (lf 35738356244511)) (node (lf 1826971) (lf 9395634188) (lf 1826971) (lf 1826971)) (lf 2089185))) (node (node (node (lf 7158066364012550996100) (lf 3277107) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 864779649745617040) (lf 1143997876691763224) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 8560226109437932765320) (lf 7379562422871689527354) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906676901) (lf 134152364916786) (lf 15906676901) (lf 15906676901))) (node (node (lf 7379454317793767399556) (lf 3195245) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 92919873962120) (lf 864783491727163420) (lf 92919873962120) (lf 92919873962120)) (node (lf 44535523123217) (lf 950350790772703252) (lf 44535523123217) (lf 44535523123217)) (lf 1957999)) (node (node (lf 44531361898509) (lf 10940039198) (lf 44531361898509) (lf 44531361898509)) (node (lf 3557187621) (lf 6862999530218191224862) (lf 3557187621) (lf 3557187621)) (node (lf 1827033) (lf 15973736558) (lf 1827033) (lf 1827033)) (lf 17114783975)) (node (node (lf 10256524826167014998022) (lf 927853686511222860) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1581121) (lf 1135019267827138636) (lf 1581121) (lf 1581121)) (node (lf 8389369933) (lf 114358739402766) (lf 8389369933) (lf 8389369933)) (lf 3350935))) (node (node (node (lf 11074117765) (lf 3522881) (lf 11074117765) (lf 11074117765)) (node (lf 10773348921001831055364) (lf 98966247473176) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8634004080183119200394) (lf 7822347334334842257472) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16040911015)) (node (node (lf 13624500363) (lf 3219847) (lf 13624500363) (lf 13624500363)) (node (lf 15771984011) (lf 1135006070465789980) (lf 15771984011) (lf 15771984011)) (node (lf 123709085556937) (lf 122608298491966) (lf 123709085556937) (lf 123709085556937)) (lf 1958125)) (node (node (lf 114908697059465) (lf 112163273670732) (lf 114908697059465) (lf 114908697059465)) (node (lf 134152566751380) (lf 7822284265248361283614) (lf 134152566751380) (lf 134152566751380)) (node (lf 5973385289) (lf 7010402333927667777544) (lf 5973385289) (lf 5973385289)) (lf 17114816755)) (node (node (lf 119307817394325) (lf 756683904920027152) (lf 119307817394325) (lf 119307817394325)) (node (lf 97926681115941660810297348) (lf 7379562419573154644020) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 2089183) (lf 11409817642) (lf 2089183) (lf 2089183)) (lf 3391763))) (node (node (node (lf 11208417415) (lf 3359055) (lf 11208417415) (lf 11208417415)) (node (lf 1324114368224616482) (lf 8264979098121896673304) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 114912724033677) (lf 116009215262728) (lf 114912724033677) (lf 114912724033677)) (lf 7315742763)) (node (node (lf 112711552835717) (lf 878294295977984016) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040583339) (lf 1144016568389681180) (lf 16040583339) (lf 16040583339)) (node (lf 1728707) (lf 14966636582) (lf 1728707) (lf 1728707)) (lf 16577880243)) (node (node (lf 10134659219) (lf 12885426211) (lf 10134659219) (lf 10134659219)) (node (lf 32439015923739) (lf 138549740404776) (lf 32439015923739) (lf 32439015923739)) (node (lf 761931) (lf 1044909887320358920) (lf 761931) (lf 761931)) (lf 1139548161054703836)) (node (node (lf 12550627467) (lf 11543904272) (lf 12550627467) (lf 12550627467)) (node (lf 6912794631) (lf 109963645616186) (lf 6912794631) (lf 6912794631)) (node (lf 106994141370981130044981282) (lf 91270471270436) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408159)))) (node (node (node (node (lf 1204357) (lf 3260715) (lf 1204357) (lf 1204357)) (node (lf 8191210140627843104918) (lf 9372080975723843518480) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 110514274869385) (lf 138552156323916) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852630117) (lf 9002866883166711824422) (lf 7852630117) (lf 7852630117))) (node (node (lf 92918464454789) (lf 3490145) (lf 92918464454789) (lf 92918464454789)) (node (lf 57727649128485) (lf 10603446300) (lf 57727649128485) (lf 57727649128485)) (node (lf 100949364644900102929432590) (lf 936825693877698572) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 139104127639725)) (node (node (lf 10671497359) (lf 1135014318682636312) (lf 10671497359) (lf 10671497359)) (node (lf 11289920815357093109794) (lf 1144037459110920220) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 974937) (lf 13154017348) (lf 974937) (lf 974937)) (lf 139104664330421)) (node (node (lf 117110136316053) (lf 17046683715) (lf 117110136316053) (lf 117110136316053)) (node (lf 1432179870104240158) (lf 12081004596) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 2056395) (lf 114358605185036) (lf 2056395) (lf 2056395)) (lf 2072769))) (node (node (node (lf 4630585349) (lf 3506491) (lf 4630585349) (lf 4630585349)) (node (lf 1008911880453030032) (lf 7084261376612771282968) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1663051) (lf 8265096210403906191418) (lf 1663051) (lf 1663051)) (node (lf 9003074085041038983332) (lf 130854635290686) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 5033271307) (lf 3162479) (lf 5033271307) (lf 5033271307)) (node (lf 127554691563656) (lf 954855485616750620) (lf 127554691563656) (lf 127554691563656)) (node (lf 53331750395921) (lf 1062965520469164052) (lf 53331750395921) (lf 53331750395921)) (lf 1648378493627318350)) (node (node (lf 26939175837705) (lf 13087604776) (lf 26939175837705) (lf 26939175837705)) (node (lf 64324987412517) (lf 112160789856286) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728711) (lf 1062977070374420584) (lf 1728711) (lf 1728711)) (lf 860249)) (node (node (lf 10671546515) (lf 1144026468625399884) (lf 10671546515) (lf 10671546515)) (node (lf 12953567392) (lf 109963242962996) (lf 12953567392) (lf 12953567392)) (node (lf 15101305037) (lf 7674584206371291693076) (lf 15101305037) (lf 15101305037)) (lf 3293449))) (node (node (node (lf 13221798021) (lf 3227973) (lf 13221798021) (lf 13221798021)) (node (lf 125905692598437) (lf 8264952076524132401176) (lf 125905692598437) (lf 125905692598437)) (node (lf 59928551710733) (lf 9298113881832055013440) (lf 59928551710733) (lf 59928551710733)) (lf 1908841)) (node (node (lf 15944059559941) (lf 3441021) (lf 15944059559941) (lf 15944059559941)) (node (lf 130303739125901) (lf 13422362652) (lf 130303739125901) (lf 130303739125901)) (node (lf 123709085556881) (lf 127554087092307) (lf 123709085556881) (lf 123709085556881)) (lf 1958097)) (node (node (lf 114909770817677) (lf 12080930868) (lf 114909770817677) (lf 114909770817677)) (node (lf 4362510377) (lf 9298059819944828796958) (lf 4362510377) (lf 4362510377)) (node (lf 794713) (lf 855771899257929736) (lf 794713) (lf 794713)) (lf 16846250171)) (node (node (lf 972865490711134356) (lf 900799095143366672) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 112713432342661) (lf 9298023803242437673012) (lf 112713432342661) (lf 112713432342661)) (node (lf 1585320401457348696) (lf 127554087092272) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3293461))) (node (node (node (lf 40133315338247) (lf 3375445) (lf 40133315338247) (lf 40133315338247)) (node (lf 15503532199) (lf 7527136356769936703512) (lf 15503532199) (lf 15503532199)) (node (lf 121509793800333) (lf 1004396184519131144) (lf 121509793800333) (lf 121509793800333)) (lf 16846266603)) (node (node (lf 918828891648401546) (lf 900827137522073616) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16040386703) (lf 1008911876090232860) (lf 16040386703) (lf 16040386703)) (node (lf 51132995510293) (lf 14966669354) (lf 51132995510293) (lf 51132995510293)) (lf 8389566579)) (node (node (lf 12013756563) (lf 13423370312) (lf 12013756563) (lf 12013756563)) (node (lf 105015911276715) (lf 7822257249148155150376) (lf 105015911276715) (lf 105015911276715)) (node (lf 679963) (lf 127552476479496) (lf 679963) (lf 679963)) (lf 14093884496544365527102)) (node (node (lf 1279072873654468628) (lf 6862999522521609830416) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 15503843527) (lf 123157785346106) (lf 15503843527) (lf 15503843527)) (node (lf 1876163) (lf 936838887815643172) (lf 1876163) (lf 1876163)) (lf 3522847)))) (node (node (node (node (lf 1204359) (lf 3211569) (lf 1204359) (lf 1204359)) (node (lf 88521357598865) (lf 837753097467166744) (lf 88521357598865) (lf 88521357598865)) (node (lf 114912455598217) (lf 138552290541646) (lf 114912455598217) (lf 114912455598217)) (node (lf 7852564517) (lf 13153894448) (lf 7852564517) (lf 7852564517))) (node (node (lf 110511187435657) (lf 3228003) (lf 110511187435657) (lf 110511187435657)) (node (lf 3288670217) (lf 918821190502694940) (lf 3288670217) (lf 3288670217)) (node (lf 8781650092566125297806) (lf 122606285078542) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 15906676909)) (node (node (lf 13892706443) (lf 107214463729692) (lf 13892706443) (lf 13892706443)) (node (lf 133602810945683) (lf 7084306415907579953182) (lf 133602810945683) (lf 133602810945683)) (node (lf 679959) (lf 14161674320) (lf 679959) (lf 679959)) (lf 1135041812513849524)) (node (node (lf 954862087250813074) (lf 918839888039215168) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 106115691405471) (lf 13423181896) (lf 106115691405471) (lf 106115691405471)) (node (lf 1810525) (lf 87970460073998) (lf 1810525) (lf 1810525)) (lf 3195139))) (node (node (node (lf 2483200005) (lf 3244351) (lf 2483200005) (lf 2483200005)) (node (lf 417827) (lf 92369177608216) (lf 417827) (lf 417827)) (node (lf 5302214667) (lf 7600959383852160712768) (lf 5302214667) (lf 5302214667)) (node (lf 7449927751) (lf 129755526299716) (lf 7449927751) (lf 7449927751))) (node (node (lf 9597722763) (lf 3252619) (lf 9597722763) (lf 9597722763)) (node (lf 1342130965958639626) (lf 12080021532) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 14027448525) (lf 122606956314666) (lf 14027448525) (lf 14027448525)) (lf 17114718439)) (node (node (lf 10035389073414974177288) (lf 1008913530189774888) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 7852171285) (lf 139648580960286) (lf 7852171285) (lf 7852171285)) (node (lf 2023647) (lf 5239505895649074839560) (lf 2023647) (lf 2023647)) (lf 8389615723)) (node (node (lf 1677910037) (lf 1144052856904466556) (lf 1677910037) (lf 1677910037)) (node (lf 1614019) (lf 123157382692916) (lf 1614019) (lf 1614019)) (node (lf 16980353229) (lf 104463537258516) (lf 16980353229) (lf 16980353229)) (lf 3293453))) (node (node (node (lf 2617319431) (lf 3424585) (lf 2617319431) (lf 2617319431)) (node (lf 125906229502117) (lf 109961363914776) (lf 125906229502117) (lf 125906229502117)) (node (lf 59928551661581) (lf 8265069196502723313736) (lf 59928551661581) (lf 59928551661581)) (lf 15638257833)) (node (node (lf 9887797112474035109892) (lf 3383707) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1062944631225090188) (lf 15033171996) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027399313) (lf 122606552743972) (lf 14027399313) (lf 14027399313)) (lf 1908945)) (node (node (lf 936828446616682632) (lf 864790095440904244) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 434217) (lf 7084360464600666636328) (lf 434217) (lf 434217)) (node (lf 729113) (lf 738665108900970504) (lf 729113) (lf 729113)) (lf 14020088513050675347548)) (node (node (lf 1269787) (lf 1143993478645252112) (lf 1269787) (lf 1269787)) (node (lf 117111747289221) (lf 9371864822732938641460) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101272225) (lf 13959954512) (lf 15101272225) (lf 15101272225)) (lf 3424537))) (node (node (node (lf 40134926082057) (lf 3490133) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786663461) (lf 9298023787849274884120) (lf 26940786663461) (lf 26940786663461)) (node (lf 8707800064226900869260) (lf 14966390792) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16040943787)) (node (node (lf 43431850270727) (lf 94568939978776) (lf 43431850270727) (lf 43431850270727)) (node (lf 130853293572238) (lf 1135017065582231580) (lf 130853293572238) (lf 130853293572238)) (node (lf 102762974726248130400632852) (lf 1099000916034355242) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8389566565)) (node (node (lf 46731190509587) (lf 14227767363) (lf 46731190509587) (lf 46731190509587)) (node (lf 138001260109995) (lf 7527136365566029725736) (lf 138001260109995) (lf 138001260109995)) (node (lf 104576584825608356753915930) (lf 639588116121894924) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 17114816703)) (node (node (lf 1302559) (lf 105562780467216) (lf 1302559) (lf 1302559)) (node (lf 57729259987013) (lf 112163071557696) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892547) (lf 104464611000356) (lf 1892547) (lf 1892547)) (lf 3260709)))) (node (node (node (node (lf 1335435) (lf 3326257) (lf 1335435) (lf 1335435)) (node (lf 123705863954577) (lf 927825091356753944) (lf 123705863954577) (lf 123705863954577)) (node (lf 128107132035209) (lf 139652204838996) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638241477) (lf 1098982770468175920) (lf 15638241477) (lf 15638241477))) (node (node (lf 7379382255801213173892) (lf 3211625) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 92919941079177) (lf 1134993975837704220) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535523156041) (lf 1004417075643023374) (lf 44535523156041) (lf 44535523156041)) (lf 139104127590573)) (node (node (lf 7600770206283894702214) (lf 107215269134364) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1089970077883973778) (lf 11544018974) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 581655) (lf 15838576723) (lf 581655) (lf 581655)) (lf 2023543)) (node (node (lf 2080579607) (lf 1144019869408149568) (lf 2080579607) (lf 2080579607)) (node (lf 17114325179) (lf 15033794656) (lf 17114325179) (lf 17114325179)) (node (lf 6510321693) (lf 91268994875406) (lf 6510321693) (lf 6510321693)) (lf 3285391))) (node (node (node (lf 10000343173) (lf 3350935) (lf 10000343173) (lf 10000343173)) (node (lf 1466531) (lf 810742501127651352) (lf 1466531) (lf 1466531)) (node (lf 13758980235) (lf 9371846814931498893376) (lf 13758980235) (lf 13758980235)) (node (lf 15638257863) (lf 129757942218856) (lf 15638257863) (lf 15638257863))) (node (node (lf 10403045515) (lf 3449251) (lf 10403045515) (lf 10403045515)) (node (lf 102815948431499) (lf 918833285130780700) (lf 102815948431499) (lf 102815948431499)) (node (lf 114912858284177) (lf 1310803) (lf 114912858284177) (lf 114912858284177)) (lf 1958095)) (node (node (lf 79724190736521) (lf 98967590559796) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702322573461) (lf 9371783745845017919518) (lf 134702322573461) (lf 134702322573461)) (node (lf 2023575) (lf 7010393326728413020168) (lf 2023575) (lf 2023575)) (lf 17114833147)) (node (node (lf 88520954929301) (lf 7084234350616960499728) (lf 88520954929301) (lf 88520954929301)) (node (lf 46734412161093) (lf 7822257255745224917044) (lf 46734412161093) (lf 46734412161093)) (node (lf 1040479) (lf 90170691289124) (lf 1040479) (lf 1040479)) (lf 3244303))) (node (node (node (lf 11208302727) (lf 3375437) (lf 11208302727) (lf 11208302727)) (node (lf 8412526037914533249156) (lf 123155503644696) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 130305886871749) (lf 9371954912317672259668) (lf 130305886871749) (lf 130305886871749)) (lf 1049465172316979368)) (node (node (lf 112711552835723) (lf 3506559) (lf 112711552835723) (lf 112711552835723)) (node (lf 12819194023) (lf 900822184887795740) (lf 12819194023) (lf 12819194023)) (node (lf 680003) (lf 1044957720103157796) (lf 680003) (lf 680003)) (lf 16577896691)) (node (node (lf 1204243) (lf 12482723875) (lf 1204243) (lf 1204243)) (node (lf 532505) (lf 112161460944936) (lf 532505) (lf 532505)) (node (lf 15101272265) (lf 91268592222216) (lf 15101272265) (lf 15101272265)) (lf 14020088513050675347548)) (node (node (lf 10671579283) (lf 9297870661063897497616) (lf 10671579283) (lf 10671579283)) (node (lf 8412670170696942895236) (lf 9298167918430513791028) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 876645) (lf 936856485370658884) (lf 876645) (lf 876645)) (lf 3473693))) (node (node (node (lf 79791760605869320014209028) (lf 3359067) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 3288670247) (lf 9371864807339775852568) (lf 3288670247) (lf 3288670247)) (node (lf 1695823) (lf 1062972116733624328) (lf 1695823) (lf 1695823)) (lf 1941613)) (node (node (lf 9961376916589078724614) (lf 837753098071392280) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1369129474381381648) (lf 1144026463994478620) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 121510330671253) (lf 122608700391472) (lf 121510330671253) (lf 121510330671253)) (lf 7852433461)) (node (node (lf 46732801187861) (lf 15033172035) (lf 46732801187861) (lf 46732801187861)) (node (lf 1126004372998013082) (lf 9371810772940340330536) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 2056413) (lf 87970325856268) (lf 2056413) (lf 2056413)) (lf 9408965512754617893054)) (node (node (lf 10551960982613777399822) (lf 123154966773776) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 57729259970569) (lf 138551351017536) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990851) (lf 134151425392676) (lf 1990851) (lf 1990851)) (lf 3211559))))))
set_option maxRecDepth 524288 in
private def p30470 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf461e885029dab13942da870f1da9396627285b51ee90a76703829d1cb13f0e5a9835d17293f0625e8e8c9f7f1a642db87669f7b05ec0f74fbb89ca3dd27dcc8cb10853ede1c6837b8b7e0dea7dac7351f5d3e6626e817b1f313ece7d883470e121c443024fb1832206240134faf8df63e127d6c1db1e313eae2da87669f5303440f64fa78b2211ea7bbc5bb0b3a1cd47bb4f278df63c9a7d2c7e1112223427d1c7391f431bec3ad4f6d9eda1cc21bdc37b03f93e7e2ae81ce9f3b15fc2c0837c9f3713747ccc6f909ed3e5e2d585570df23ce2787cf0f07553e5609283aa9f2705cc0f74f918aba3d5a7c7c0f51e993e3604b8e7e9f1739ec45d4f89811a02040134f878e423c827c2c5bb0a9e167478a482d919a20b27c1c3e510f7235c43d85229f031c9439386048a0f157428348479092211a7bfc8dd10db22d44364f7d8d32134423c4e4f9c9e3dee2b981f09ef3153c2cf85ce9eef1db479a85ce9eeb063c2834f7389d216527b8ce4d004d3dbe26284989edb14742044f1982f207ba783c1ef1e0e3c6272ac5c91ca93dae2a684b10b9939561cb8e549e63167c7984f3b821e08ba447c6a705f11f96420884511ae22443f2888f1e7607f277bc4e51ded1fbe798819f112607f442487ee9ed316bc26785da9ecf222c3ebc8bf0fad3d9646b8f189e1f3c3c46a4f638b920e7472a4f618b923d7e1ce8f049ebb1d243a386049eb713a43a386ea9eb3171c3a583a10efd3d5e27285b30a0d3d5627285069ea70f2c2814f51819607c27a7c1f11e9b032c0a94f4b89ca140a7a4c891111d3d1e0ed81ee9e8b07bc7a1cf110fa93d060cf8f2c814f0e141d540a5814a002c0534f3f8fca235c79ec84107553cee28885ce9e7305ec78bc4dd1e2d1ade39c875a8d671acc35b86049e6f16fc79b4f198b7e3c6279bc5cf110e235c78cc7e511aa3c6278dc5ab1e353c760f08103041921c678e88709e6b221c799c8d711a93c6e1c58f1a9e4f07bc79387e09e6315442e74f2f87d210aa465c8cd11953cb62e0838703ba07f2795c8cf10e613da794c8771e4f2244468875a9e4b01cc69c485590e2233442a4873917e21ca791c4dd0a8a13dc73e8e509e4316fc39a8f0d0eda3c7e4658f1d919a236278dc5bf0e6a3c3446588cd0fce236478cc1fd0a421db278bc4f710e622fc3ee81ee9e2b1d6c2e78e719ce2232a789c5750eb51fb644887ec9e2323343ed4f0f91ae2102786c7350eb53c2e0f78f098fca3c1e46b87d89e0b06ac72a4445888a1652752c5c31d49091e01d82469e0716cc1e585049cbf110c72f4f018c9619242a04ee58476192c7724eff857a181277ec81906053a2e30f8e8b0cbd22b63f988c7102e0c0a133c8ad0fe503ce31c826681df03bc00680f29d5f08fc7574efb8c521c5277cc66b1df13abe0b5833f1d5d3be605882b69def16b42834267846209e413343c98766115c1e44ef590121fc2428c88510a13bce3fe87f09de311bc2ca4eef87da009a776c3b309e20f1a775c3871649392e11f8e4a9dd3198c3404ee78ab61502772c06904e53a0e0268e8283cf079c0f280269dc70e541bc47b3918e1eca3cac79500113b86119863904cd3b7e40a83009dbb049417f47978f2e002276dcebd060d0f861db847107c13b661d9861509e20f2276bc7cb116e1ed276ac55b0a0d3b4e236845f0b293b463e48821918a2082767c58f08f13b3641288b710193b2e33186330d02179c45288c511293b261db83e09d8f01a42a04ec5915a229a761c7b3115b231c40b47a78f4e22b23fec8c50ff9226e11c804f0c5a097a400c8a50d051e6e3cd88008c8b179c3d3889a89230ee403284910c8a0fca337c66f0ce21652760c3a906013afe1808ebd8ffa231440a4ebb902a0c0a75cc7ff1017231c405482782c60c323cfc79f104d1ec640487b09d6f0edc027862d07b93ad61db804f0c5a0f7a411c23304cd1f3e0c187a38f461f3a404c8c5101111f6463882288ef11f42be84769d6710fc23c47b7910a1eda758c7b5109f22dc4274eaf8dc60c82756c239009e18b412e4eab91521fd645b87f4859319ec06382c89d530ba436c48978f36225c2f34ea7901223144524ea58b5a15642ed4269846a01641344ea391ae1f92750c6e3067a1c6274fc35d06be28da74ec36114a93a6e06385949d331b8c30e87129d2f149c29280bf0186165274ac8c110b322d442c4e938b86157c26a85da9d23170c27285590a81356e14182771ab53a3e2e184b508761252746c5c51cc13a2e20c840d0a813a261c08e878e9e1d343024e858d3e0854216c1e1004d109e2168529084d3a0e1db85010c520f82740c56303a139fe2b181d29cfb222473dc8cd10e139e62d284f503da39de43988bf0fb939d62cf81ed0b9a39ce3ed8e71919a2222737c43108b539b6221849a8efb171c2a0877d0b2939ae0c781d08a37148428d876c9cd317141f4843b09661252733c2b905f139963a28e6385720dfa730c3e90931397e1f485c30976125272ec7450ecd396e21d84729cb335741438d669caf17040ee873d03fe0dee3b687ed1122237a0eac1db06d1072e0ea852d03950de61bd859306f11a7e0d781df04291a3e347869f0c0939560f1820e9ca7026c2144e518b7615142cc85ce9c9f166c257845a9c9b02e405e85949c9705ac18f4e498462091a723c04501d5) (ReplayFast.packedGroup 6 0x23644658fdc9e531cd42d586f91e523e6244fc881113d41ce39a87210ed541c61bb8594a0df078c10a506d807e027a835c03d08e941a62fa871290d71fa44358d5aa0cf1cf4832c7210ed93ffe3768ffea0c70efc82950618e423dda82fc3e50915417602183daa0b7026432e815d02b6109c02480b701e141660898496a0af067c0ec81faa0ab1afc24b50538b321be472890519cfa13ca827c59f0b9e07644438ea303f53c2678481faa09b3cd42e7504b9cf622242e75049842214fc2c9877e90eb218c43a504789ea39ec822c8890b99410e0d78026a0831c8481fc7350ed940f62c8849aa07718a41ee471d8876124a38bc71d0bda1c5a81cce4904ce0c2281bc431091540d62b9848aa04f18347245021835e05c242ac855080940362858fef9d6e0d323e8c7a10fa13fb630f83dc9fbb16ac35b4f798e6214742014f6f9d46221c2e947a38f4620727b5c43109113ce678888ae9e47193c1574f199e963d540c883dc88b311642b8875c9dd301341ee47b58f6a034a74ec25304a23b223dac7990f693a160b98f569cf300fc02185049ceb01842a04e578dda19fc3ab4d5b8b7a409a46bc55d204123362d28fdc918f169479c47e58b761f92462c5c91d0922fe26e8e78917b16ec73a48b78ac6403245ac1dd1fdd22ce2a38fec9163166479148af8b563c62453c38d1cad228e2e28f6e913316ec7b542478c32091a44ac5bb1ef122463048ee8879318441e4488586ba3a72441c2811ab5209e11b88269093157473541ff8b8207fa132c23304c9174e2dd85d2862308dc188430f846e0c3a186c23706190ade11a82b6856708d415942b5846a0ad21e2c3b307890f1e1d983c6848b08c4122448b8b7a122a27bc4dd09ed13ce26e84f28ba316ec2e8476d8b7e1db20fdc5c103f508062e082008edf16fc3b7476b8b7e1daa247c5bd091d12262de8488891b16f4246424984620922121c231048520c642488308aef22442bb47c391221f0a3f0c8910fc1216e448885a8f3322dc3cc47cb916e1f2a3d6c8b70f591e5e4638796909b231c42647f3918e1fca440c8c7114d218e45a88628a4722fc291487f917e22f23d2c8cd0f490596466816490c3233443047c791ae1f1a415c8d7105520fe41f88b290fb20fc4514439910a10e20d3c885034d1f0644287c08f5f22143d74839916220e23e6c8b10f99179e46285e68f2b23143ca485d918a22ba419c8c510651eee46287ba8bcf22542f347d19132179a2bbc8830aed1f1e43f85768f4b22042bb452390fa148a21cc85d0871069e3e881a682cb1f1c0b240098f4a00223cec79d00111e663cc8008a0671c847dbc73d03ba3eda818c63504d708cc13541fd8b8207f22e6c5bb0b993d4e2ad85b31ea540be0d5820e8ee316fc3b843d18b6a0f427b4c5c31ed1398625e8e609db300e476c4ef9846a3be2750c62b1d4139b62e28e6c84c308e4130425f8472097a1ecc3b707b10f7e1db83de8dd713a4375417189d605c212ec23904b9096e11c825a84e708ec13945db8b86176a285c4e50a15141627285048a13139428444478776111a1edc3b707b50f761db83dc892b171424a43f387720fca24bc5c5092d124e2e284928933171424c449b8b8a126a3bfc5c70efd0c8611f8320864708fc191431f847e0c7a18dc23f06350c7611f831c84271724109420d8b920832107c5c9041d08462e48210898f157c2634f5b8e4a3d6a164c23d05911a7e2e4869ea05b06a40e64fed895a3fb2815c117004d40a6021809c842b172410a502783f615cc2455025887611e21e8c4e50e160f42811c63d0cbd40860e781d3030e3e2278ec5c91e39407e33f84769e571c0c79544c78b8616bc26385daa03b16ac80a501b8b563d1a807c703201d4066468886591222192795c4dd0b563caa80bc87711a140560ec81eea0271cd42d5875a9e2b16ec78a4f2b8eb605fc7954f318b763cc2084c1030212009a808c6bd1eb13e662ab85ab1f31403e2d58fdc8b9f16ec2e7500d89ae025c0e6900b8a7a10aa804c7391f09401e10d81ce9e0b170c10d8f04a00b22ec39850038b82067c0fe50018b4a05ec7a34fff82e63d523a1c173039d1d063a187410c093ff62c085930ecd215e45f88568d131a4c3444ffb91263d1c3f1c8490fc51a2634486049cc31afc73048d591ae16fc46a876c904b22dc4124ff98b3e1cf47fbc1db071a3cde79b85110a1e0dea7fac21703561724087815b041a020404681df08593fce10b81ab0b920444262820d0b221afc24b4ff1835617242c0810f04193fbe2a7873d071a3cda7f6c65100ea0efc2054e598aba39627f5c0cb08b93fa643388529fcf04e414b81369cc317247304fe581c6009a730c11d1cc113d626e84f49fc73c444214fe187ca10227d4c5a91f513c5e2d28f169fbf05fc0f74fdd82fe3c5a3d0c009110a1e827edc59f03b21fbe2e087ee9cb31c3c72c450789ca16d42834fd986ba2d4a7ebc0971fab135c0ad4fd393ce03445cc4fd189ba05cc27b4fcf91121f6e46687db03e13f360b980cb03d93f2e2b1809702ba056c05b80f1009201142128fc98a7a073243bc89110ed1f1642487c4869f0d6c1a78a3e90cf235c4334f5f8b86086c7af4fc7899211da7e2c33103dd3dd626e854902fe1bfc2d284f69ea713947a94f0389ca3c0a281c6510aa601d41f284a70811)) (q (ReplayFast.packedGroup 6 0xa6466f5213805a3922905c61324163aac34152118c664832907c0ad240948363069199241700cc72452099d6e0f7402182aea40f105c75b52058cd60c0c901d139056d480602c92009d870c0c76180d2a40318d48ffc3031d7a09aa8fec5dd0bc61a0a8fdc0ad056d45c61cc91709ed315841118f689edf03e42548f6f03fd47e61f284a5091526a64d589a9004d45c610e9170a38b08841d74df58dc60c7a6dac03d027e47126d7cdaf1b6a0ccc6fa4daf864e0ca46d751f78d720fbc24946958b6610ec25b869507aa11ca8fac41d0c3e010c1ef51f389ee39dc7d448b7812e22dc0e686590a7a3b2421251f18a9a12942e640bf82d202fc01351b98a9a46e28f7c54d0ba53b2e3048ecaa3db1574046818d039947ae021861f083a0f728eac2cb008e03c28cac35706b228da6aec5b50b6e3b226abc4ab232935566ab828f05060a6c6aa4d579aae0a5413e8d5c9aaf47546ab51e9801e03aa8f3c34d23cb05ac19151e38016005c0ca51e192c225947c051df838a02727e9cfd3156547763e28892a3b7086410751d981a204f28ebc1db119941167889044a3ab0a246f251d3a22a3eb20face4d234603a20f5c1eb0ad607d28e8c63d0e51473e2a785cea39b12342b385cca397197489951c98b3617328e3c049238b02dc0754e4f91122184788859f1c9d470e17082aaa38302ec07551bf847608e415551bd8096142a8ddc04b009e14125eac59d0b362f528dcc59d0b9915b63f5886d0fd2170407c83e50a4615b424551b59e9646d47aa51b78b66142a8dac04d032546ce2bf858106fd46c615c82d4a35f135c32e842aa35b09bc32651ab8886009a8d4c499092e14f42c88214a34f1ca431e842a9e07156c78146718ce2111a8d2c55b0855468e02280490a0904268c48108a1330dfc84c837882130424216d189042608440d8842ca34304140858026a33f023c0418026a297011c8a5519d8aa2173a8cdc09902b54666329919790fa1fea8b6c21d22d946561df85991cde218482251938e7a45328c8c58f08e5463e0f18210a31b14b429e8428a317132c213410d87e2043424a515f8132457a8c4c1df035e083a8c3c7031161412e2cc904aa30b135c0ae502183be40828c1c2b905b14606351847aa2ff194c03d88a18f5e22828bec8891e6145ee01e80ea9ef73dec22e517985720de286fc55f21bd45de1fb84f2a2eb079418f51738dd20c7a821c1b1208545c60878210a2df1c8456d516d873245ae0878212a2d3157c26a842aa2cf0e641094f838b7a3e0a8b2c0d10b5207c28b1c7390eb9458637d9008a2bf197426b8426a2bb1c84612515b8d360b72130c04b0c560982541c54f1505456634d82d4a2af013476451558ad2173a8a9c6a305b92a0e2a485571505454631f863d0a81453e2cc84f6a28345046ee514da24e17328a5c62705a209828a4c3bf09e9451e80b8f0ca28b1c8453151438e42308a43ac3bf10e945066e8832f1b8144fe1ca8e62a27b0ae4169513b8df22ee289cc80b102d44de0ed85ab03e144d66ba8d41025e365a899c3e9097a10aa898c54f117944be2cf854f21b140562cf9014a227167c8898894a23344645ce510da21a108a753c6670c1e1a0c75382b6a25b076c0f8512b90120ada88cd12922313d167a281bca2531e445ca512791aa221a73ece7d1ee9066e2db869908e5065e0cd800f032d449625780d11179448e2d291131ca144665ca878f2231448637c875aa23f13440ab5119a2322aca88ec0c1004d446e08e849aa2332e7c5d08a41222f39444448e7b1f3144567398f30a22722247889014a2231b8c38c510f896e125a886c0431d91442e1dd8594a2131be47c251078b321732882c53f0429440e31d861d0c09440613682a6a1ff188c87ec66d0c0943ee33b86048ae703e42b9848ca1f30b141bf50f781f207ea87ac84f078943ce31283dca1e307640fe4e9588063a5439850ef87e61502876c0f920bd21d62d08e6f10ea13ca875c4f31f173e2c39850e98e721f1a873c7d91d46219c84fd09f03f5364e1df8d928fb71f6c43450e583f614843b550e38bea1c52870c09b09a619742b090df084e3a0c85550df8cba134c215483186d220c446950dd8a921be478b50dba02a436673985cea1af3d242e750d58dc21c52869c6990d260f72868c74b0efd433e29d842aa19b0fa424950cb9e3a235a7bcc5b31eae141437683bd1ef1432643f88571ef139b63618e6ca18f10c43e350c58a5614fc0e650c38a7e073a860c59108f13dae1f28f6aa08f16642a284ab077e411a825d04b09ed42fe1ef862508f142f610a90bb822a04640135055896e10ec82a50b9a11a1d9a72dc4b71cb520062f38800a16f19943e34f6d80ea19447b650b58d7e228a859c26d00d542c604a81caa15f02540e950ad83ae0852855c5290a7a0742854c19d03f5429e32e84d7084e0abc02690a58c5a3b22851c3431d320d32446c86d111942860d581d2a13f147c24545738ae607ea84ec05f0551426e02483dca1331ba472550978d7a1dfa84ac3e501f221ac42b8408a127215c20250918dda13ca847c5550dda142c1de872d081542362c7847aa117176411750898086027a843c0f50429421643187dea107016c04f5081813e41fe00b8192a0fb21b43f54fd18dda3f4283dc47300920f7a83cc5710ed541de161837ea0eb) (ReplayFast.packedGroup 6 0x19f265ec145244131be6378cbc9a0317dc138802699ff19041394cf780be016c17b4cf58d1a1812679c68f057a0b52678c69b0ecd33be0ed8f9698f731ec2e385c919d32cb4670cc0119ab0e345f245e18bc20c42656ccad19ae09e46704cad84fe0a2c66a4c9f8c82326602f82729923199c15b4c8d8cd644aa637c27f196931b66368ce118e209ec66b4c6d98da09dc1408c6898db31b41468cd49713198c3414a8b8db205440e8402998de00a40658a8b17120b4c12585850b0e44fc6488d0c98df2a2c1d68cc2971331bc54580291a1a0b9416f82e7075a32f464b8cb519a6049402c8b8898df31bc2e48b13193231bc6464c99951616142c3913f18de2d62648c5c916b22c4c646c5c7071a2da2637c38505762a2c12583af191a31bc66e4c8d8b8a172417082a7028a4862637c3250052485c3f988171516092c06582dd074e323417186d1055e324476e8d051a0618cc34e86970daa483463783f500860f72649c121045132461808c98991b0aa436282fa99130ea467e4c85847e09b48f285ff004d316e13782a89873153461c4a8b8052032c5458c5a98f7172463d8c7f87160e245954c7b8b8e17245f98387166d31be66b8d011a0633fc1fd921098b7171c2e1915b0f252a2e545824b04aa08e401480cb0b0e1614637838106760c4c66185870b06170c29c85c90a4e08ac1168c5b03a20514064892f004d31be15c8a8a98b7170c29c85c90a4e08ac116808103a1315e00d86049633166445a4a8b84962a2c2e385c9074a3432545c5c70b9234ac2e385c915162c5c1c68b7e9517171c2e4838707122c72428c5c70b920e92364c5c70b861e4a31bc79b1045185e36d8825062116e62d587391fed02d602b9126816702c415b4029951640c467e802901660c9401682430fe6205c05a8303025232741748d26816b0b546938303026a1b2468c40b3805233f48188a8b064a02cc16a82d31a4e02d43628d1c816b31dc2e285c90d9216e405b80b48b73183412287f3102e16e418140b3805240c419280b3059e324c3628c910c1a09143f887fd0c2e0b8c64446178c6a09ac02c82e9190902ce0148cfd20620c9430b87f3102e02ca30bc2450c26348a059c3010752349c1738d0c805333f481883250b8a17246468c7f005202ec0598c6f0c2e047c02d8c768c2f0c948188cfd191a31fc01482cf0602185c1d48ce705be343230bcd23193a184c69a8ef3048916e664e812d1a3102ce19280bb18fe31bc192802d04861fc43fe85c50b920c0c0948c9d023e0b84029921e80530c948188cfd191a31fc54582d500521fc43fc87fd101221744288617016616e42e285c90c6e0c0c0908129026a327c05b811f00a6018c8938ce88d6319ac15b463798de1ac22dcc06d0a6a149c21286d3085102ce689803b0c3219fc63f80b30b720f142dc85c50b860c0c09086b10c6e129c258869d18b51ac62e285c308d6136a31bc5c50b9218da2dcc5c50b86172422483030242136c2dc863799e631ec3358ef9056e327c05492188b7317142e184af094612b462b40b5827e4862059cd1307ea0f1c1e284dd0b421124677866b1df20ad415b80b5016616e429a8527060618dc24e8b19084518de22e885f10ce1f1c39e86b10d5a18dc2454b19895e197458c461780520c9402484710c4a0f741fa8ca90c2d00a619282430052091230bc625009211c41ee86170cd61fc440482b7015203ac637c1210605185e67a8c6f0c2d32a6306863323320912641c6330ca531be20a8cf3026a0c0a632c12101d5185e637841d19e900a630b860d0c32181c014802d006e344c23883dd18ca3a0c69891eb19053196632841d195931fe1188819102a1fd4404824704860914001802d006e181c2ef860d0c2e184c63f82cf056e33c46548cf708e214048ab4c7f98fe34ba69ac059224d34ae5b58b1519630e2c5b94c7f98fe32c469a8d2b0a0247d290fd12719cd480e02c826aa24f18e4135510781624812818ca8b19b93b7e02c903095172a2c1658c8c971318e48ff4a8b951632325b6c1d90b3e07b258cc5c50b862e242518b86955b07441154a8b99fa330c1258a8b155a2c642e289e116c2053c072814116be128464f4b198496170c5b24aad9516092c2e18aad16323b7c5b281dd071a07fc75188870b8a2d845b688a69dbf171c5b44b8b8a8a441a58cc24b0b8e2da412585c316ca0b4412585870b0a2c641c2837f16b12c662e28b190a420804751888716c22db628784a90ba52c662e28b1916da12a45c58b710b3a1cd489385d0971717145b684a90b0a15e43b3870f16de153c2cc8f6f0aea453258cc5870b0a15e4293838106760cf43b38f5516ce3ddc2a28b62955b092c2e48b12951733bc661824b0b0e16142e48edf0296480c0969223227e487c5568a8b0b92170c58c81db0b3e3f3c2e84aad8b8a171c2e180f917162e247fc8aaca447330c910c5c30b9208b290fc5c50b922c5407c8b6ca4070b442e185c9240608b276fccc319de487c1d380b105a2480c0948c7f0cce0adc4048edea4070e9c05892030cce348a90fc5c30b9208b4168824b04ae170c2e4814f01ca08ac29a85390a4e07440c79157084a348c63b8d191a260ff42288b80a43b1eb440c521b90fa201a90cc05b023d480e90182fea42f00cc1215215866637fa66fccdf1a060a4c66b4cdf8516))) (q (q (ReplayFast.packedGroup 6 0x1ada914c4bd245149a637c86fb1769499e12a82dca4cb19fc65a509da13a027a931c38d20cd48ce25e9232a4c3017c050444b919639ec2d385490df213cc2259234a0a312ac1df90510b99497e3158714a01b40347aa444b88961d5a806c55b20194976255914ca4b708e41a1525984a60d3292bc38d2325495673c81cca403067c7db4c7f870e2fca59fcc7f24022cfa7dccfb907553cbe2af84bb1e5d41f621880f903f641f424550039d463ccc8015253a49e376a801c38b20ca15d480152518bb23862927c5d91c7549367518f3303fe15d4832524b8cae196c7ae4c4f8e4230025e7cbcf0df61be45e54bcf979e1bfc62752499c5a384c1b28e24a48f0ee42738540a48b036c0708026a05b15740c3902c9d3b3a7415745f38626490a2f5c5eb0be6197a921c1a902e1430e29590c2a4833404139523f835a01aa818c6d122960aba7e4c5291f91355e04b90311aad48061c39200a47b10ac212861f1d9148ee02d803d014148e61cf86bd21a148de26985daa46b13742d087a480ff246c48c802680fb063c858400180fa000403f52338d7e4332918c7210b4e1bec79050e983ba43a2917c34d06861b8c1914927924e24a4013522d8136072a8c7c39d231d48961c49224a4571c841c58f20a4531afc74652278e4a0c7a912c7210b421be479052238426084429685810bb548861c48adaa43f14a42ed519b89ae466a90cc4c30bb614a429684950b22083290ac5a1229148061c48b3699530a3c65451df85064802831c54d20c5340611d8d00a3b700fc8ef5053866e4852271c54520a50596271816488730ed421c4f1b83b23c6a3b0c6290ec147560d591da848f02ec8ea42318462091a1e4c035079139560d58e54993b156464e4261868209821e8c55b07a1484639e838920c94836185836d05620b628ffc5491e55448e0bf91229e6f1cd41c58f369a570da4417882d0fda236469551ab8932125c1f891aa9cab086472a4ee789ca3b9a8f2c4a507ca12228cccea30b821ce479681dd0a2e1f1a807c061081e0fca637cc6f06993cae80785751e55455e0f1820ca25710c48fc4ff79c860cd46fe495d9fee256c37c895ca06317dc2f788830cbd3fde37f86fb13613bce46c88cb0ead3b761c283ae9d0715642d68f4a9ca70edc1dd85af099e11ca6aac3b70bfe17bc2ae85051e96063c38a488389ae344a13dcd5504f6220c6f5828d1ac1355e1db83b90ac610a2695c1dd1a4f0e343b68d1d8a4207f268cc4d103350dc61b88594934f158c1db83b90cba394a4d1c4b7033526864d084a10956268a4d0c9a7094a26820cdc3b70776066a689c3b70772025c2b184249a1b0edc1dd85b70d3211ea45bc563116d09ee6aa8d671be209ec7034d058b323f3c5c54d0384960aba4d2c9af134a0efc4d94cdd84960d12083c1070886125265ac2b905aa0cf41bc4c9d8b5a1412463c0d116411d8628083de8eb3152c46345698eb215a43b04c8983b23cda643c5690aea1fba63dc34d0c4631be1a186e30e25214630e865e805315e40148b9487c3012431283e08d93020c88046898d761ad4302458796f21be45be457999860e9c2e185c9045a00a4428857902960e9c5a98c6918de321a2bccd2b10a2344c0a5814f1a3215e469386cb05da0ab22bccd2b074e15e42c382df19ba0ab22c3c6a7093a15e436c8c7b10a2161c2c28381047e0c543648021016e0bdc13786891a391b2663d85850b0e0e04189823f10a21b24689814b02820abc65a8c888d9317142e4801b0d92050408f46c98b8a32722bcc49d18f621441d380290b8a161c2c285830af21b24368865b0cae1d9c3838d050702340c11f86050042004c1db847301da050464e4d05874e1b242c285790da21d9c38386570cb634ac63d85c5047a0b141728605193b3274240897299a719f43024cb780b247fa65ac5350a7242ca64bc05f013931ee1d385c70b920e9463d4c89808e009a643ccdf008e0974313862b1a0931be310804704b92ab60a5822c90a321446448aad192e321c6638cb505d631ba65ac2e505e20bac65b8cd3196a19ac31c91fb0c6f18dc4064cbd9dea485a556cc8910a20e9c64e8cbd155a34342c385851d060cec6ab4e83997a00a46348b5305d60a9a63dc3a718f5355e2e385c9074a0b941c04d318cd60ad263dcc7b1a1934be3d6880c9a270e9c9104cfd8f96203266ec5c30b92344c1164cad8aa6355a545c621195921466618d2b01ea0e9c4288a8b0c4e488401485c30b9233740208d1304b9337691086d502ad2ab62e185390b92149c5564a8b998603d41d392210052170c2e48cdd19fa0a2c5a9822b012a34ba428c3a710a248840148a8b0dae18840ab8cad854a32b2545d2210b8e170c29c85c90a4e341419e8341074a08ac6988a8a995b010412e4851874e48840148d2f02a23a0c428836f195a0bb464fc6d905470a8c64f4cad995a0bdc5a986cb05513a0e1d39221005234bc2e185c9068607141154d318b0a161c17383809a5f055c63486d7055e2d4a695cc891a1934761d386c89a27025411547f980f61ebc3fc4d058b0a15e43b386c899af161c2c28e6298af0af415d8d0118ae09ca63bc2bb004d31c6323827298d331a466b829118e131a614b828b18d100a663b802899cf107c0504c7784ea33f414c829704fe347463b8c9f19cd340e2c285830d6a) (ReplayFast.packedGroup 6 0x393422343d3a34603aa028c3d31cf2468c8dd80509da33cfc0fe4de383fe07c4643c0f517c3032c0ac4bdf893e3daa528c1831da20c4222dc431210a116a219c35308662ee2359c54f07161c840cf9003190e221c5ef837a88670d4c359843325da237c7a48bb713e7153c21a44338d660d4c21989f30ac22ec4526c5af2655292e2d1929e93e70d4c21989f3264e292c37c8f1b06be284a525c35f149927ce1af8a4a8d671acc1a98be10d660d4c52889f308662f5c263932717a61c5c5ee84cd1bc6129c9948bd894a31acc1a98a5117c32f842ce932115913e3e7c781fa94a31acc219835317ae3da41af8a50a3170f2c04b918aa65713342ed53298d7e487a993c4cd1d494c8e3cd9126a637168c35b46b386a61acc5dc527181ca0572359c3530d661e1c9388bab0e722edc9348f84a4e34c1c1af8a47176e15742a7859d086a221c4448ea31e2243b455b523782e6444a7dcc7391f721d6a90fc5af096a487c38e50ed83b207f40f7819d0e85435626a8ea4a12715842ed46b38e960d4c21990930dda2ec49348953129e1aca849c78706a62edc2a7859d086a48e44448f1106be291c7c290c30aea05cc0f78ab6a0fb079c2ca4fa1a126222a359d2390b6614ac39287271e960f54359868b8c0a1a2c5f1c43d058a19f25efc56b0b9d27c638b858f0afe43541ea89f09787163c2bf8f53079643544f8c62308e51f6e3998f848acf127426884b713fe43b460a44598ae2159c7d044358b3a173a219c43306a61f6c21a8bc317c60e1c390873d1f6e419428888df1e9211649388bde88b31f6c1a9843517860e1c2198be30e7a419446c8f1103ba4c6c96889f122ca2b1a21ac433074e1e4c21983530fb64c6c75285590b5a4b4424e92370982116456089c920fa2ae2219c35317721e1c1a985a726462b142a785cf110e2224751882b11964c9c0ee83870e72466479686b706d20dac219843503461bbc766c3111d9a0ada993c35326461f6c55c53238b4e17040ec8cbf26461ce4993854f0b9e221c4448f11119644ac0f853278f0e4c961a98bb6a6471f6c96cc353175544ae2d387c7089e1d7277dc5051df63d523edc3532632169c89587db25b2169c99047dba64644ac1a9931926363a942ac85ad093a48dc2608459159227249798ac088b3169c2e081d90fb61c841c5873525da0dec46c85171e2211643d2844f03e11f6e0ec89f317a61f6c5ec5323a2560d4c98c85a726364b4496c932183b22edc79b8bbaa5b32b142a785cf110e3ccc9768ac8a25744ac8f2c353156d116643088cb08b24b642b4512b86a64c642d381d90f0e2edc2a785cf110e222475188671e2207c406580d1225627b426b8159230a03d4523819f03f544ae4f68b8f175e44ac5d984c5250944ae895843123ca03d4353839f1ccd11662d384589f4b3e940f8531f8b961e4a873c0f90862439c0f8531da18648e23edc0d10fb64b9298dd31d26361c5c5da86fb1bb94c7698d8c1ca12f0e1484b531b8e2e4c6437c8ddca6330d4c5dc53178f0e2b6a466c5490dfe233298ac787183d4c4e04b924502b94c4615c91b2919b0764466530f86a60d7c523530d8dfe44ea985c35f14c140de2509036a6131b3c8684b6386ba2d8a983c38717554c161df85490b4213ca955c1ad2555472e04d91caa6070d745b240ed859603b2980ce7903a14bfe20392fd80da072a7e4cfc909254bee38687070c094be62a985a1077e13cc3968402a5cf10c407c92e6a1d7152487552f78e4207741c6873d20ca236446d882d10fe1cc41958368a5eb193c37687309fd70b54169867f1fd54bce07c843107164bb446e88df10da1fb4973851f04014bc633d8446a5df128c73752ed8716410283ec0f90862169c2e081dd070e1ce40ff907d0fce4bae28b87a4a5d31be477952e78946122a972c4ad086243b2971c721114d3bde2ac8ef68977157c1f484bb08494b8612b82d49ddf0ee47774bdd8df62f7296fc35917594b762ac91a3255d443625d83e90abe443479752db8d7e1b6283ec5c1086203e4251907d03f6144c3d287e6a5b30ef496bc6ed1d054b5626992d38cba1b62968c4d91d494b3e39a873918554b3635e82f6a59710c491a52c98716308a963c38717dd1a4e38586930ecd4b168198c52a58717c438ac6010e294b060239280a1c717a4871483190621ada95fc5ef0bfe1c5295ecf0104e517de2fb85ff0e52491a5eec6f917b94aee24d86cf0929461604b9184a14b013c85252b98096097a95bc24b0699479e8f38344a56b05ac19052b39d6e3a0a958c6df0e2a17a439452af8ab23bdc81d8c9ca55b105c73c83dca5570fb477352a9847208f416952a797de0e3461152a584960b4a806c70f20194a8e1b08b62a543092c16e4fed882a3fb294fc5491f354a76313825ea5371b843a8529987da022c214529784da0aaa94aca03071a27d2949c05b01393bce39a8ef2a5230124764528f833e43da779cef320814a36371925ea517188c312850aa1d31704874528987da10aa943c4a12391429e04c90a681db02ec076528582260562941c67f05b14a06315825ea4ff19fc16e527d8dda49ee1858346a4f30fc424d52018e42480282cc4c50d7e416293bc4ad07ca41f293ac2b905e949ce08d8026a4e3166c2e7509da13a0aba937c54f0b361bfc828526d980e01cc500526b9ce2)) (q (ReplayFast.packedGroup 6 0x45a27cdc3e5093e1012643d2d10f2b0fdc5fe879507ee42a45fb854f159a10d482888891cf616742a78563190e05cc7cd8bfaa0a3153c2ce8bfb0df241445fa532785f24c8603182729f1f18943118f4a8f2b4c541fb879517fa1f560ec87d507ee153c21a888711123a8c7888a55263a157404a90b103a605cc0ce8f8f16d94c765d6835716b51e561fb8bfd0f264c543ca90a9031e4c72854c7d5264d1e561fb879517ed321e4448f11110e3a8c2d581d91037025c99081cd01ea42a23eac3f710362ffa3e9c5a903b21f4c3ea8ea31e2207ec64381ec90374c540ec83f7103613647528f9717f5206e40d83f717f932e612591b0920b092c078481b920a4c540ec859f1e622224788881b1ea2067c4438ea303f603d446d481b8b960fdc40d8bf6920b0fdc5ff481b920a0d8c40d931490734914169481b83b2153c21a88871d46067c0fd80f51fb60fdc2e0836116b6206c8cd8bf49037153c21a8887095604843c98769103632e46e684c50dae2fe46e783e50e5621ea40dc307072220e440d4ccf83764052482c3f717ee4c541fb87958a9e10d444481d90b822f9439c90090f2a241439686d7199d4c9e1fb8a54a643135c7a88154a62f1bb4284479591123c440ec85c10e721e5489b531587ee2b3288ad115226d21c6820887114954ab63539072a2930f5c23a512b8df2402286ec4cb079611d274ec0990cba3a748af47ef8b3a1fba7f1c05b004d34ae1ae8aa48ccb135c212443389a205721fbc3f70cca0e2c89590dd08664c2c94f8c0f15b207642d48d2b140203441d58fe303e134ae94f8c0f0ac24b448588095183a05cc0e98549033a14f40fe87e71cf6452427a8c07077a13542124433a1ba44ac332838b07ee10cc9568d2b253e303c56c85a903b24c5450080d1174207c412582b905aa1f6436a924d025a375a98ac1d90ac242c404a84d902e6056c0ae85db01ea032c2cb924d0fb207b2979c24b05720aa436882d4a55b437433283f71a56158494f8bf1181e07748199211033a236456c81cf1e2216a47c948bf81a20efc45f529f8ac2293293bc12503e12f865f081f0a2ab3c3c9084b0996122bdc1df8afca2570fdc84250eda2aa419286ec665217f1da484bc3a70f2517ce0f285f2a10b0d745b3501da17e11d27cac0910316072a332c66507ee1e1c61244cf899e3a92332c6651cdb0fdc610466587ee30941fb8d2b1cda07741c386650b3e22543f2888711120eac889835d1d463c440b98b6703fe07c48588125140139b669583f70cca39b45f84ed7a46e430a695c3f72615199656c83f7874e0fdc33287690f252c060c18ed701a5274e0ee8d2a9373168c37c86b68ccb0fdc3328c230cca274c1fb8433160207644dc8173031e29ee86e8c1a93732c0433289d307ee10cc192931d137127062688476937316ac0ec92c717de27040f8835d03962d9404a89ff01a2303453d8c1b0df23f7446488d31d46211c4dc4a7b8aba3d5c3768a7a960319941fb8ad68ccb274c1fb83a70f2619945808e6da22605cc98e4cc9904e1f3e0b187ce960310cc2a78435111239ec2ce8b0102e6063c94f8ad496034c74332c433064a19942a784351126211c44488cb1e22221c751859d1596444c0b98b0117da1be43ad873306ba430c5ac90b113ea425c4dc4b0188660c943328acb222605cc4b0896503b2153c21a88871d4615741ae81cb039e2d640ce853d035206b403e809103f6009c4fa80f501f239b45f5413d896204f24e9c3f713a62bee1af8a5e93a7274c2d581d908660c942a784352226199444481731e2207c4065835f14a63a7c520824b1b920b4c1a183a906de374a4e9c35f142924162d58f11119607c43ae844f08aa33243d243d58e220f5428548e18e121baa332c54f086a2224465888710563a8c2ce81dd0cc9236e26881588f2b221c44488cb22550fde21985c10f2a1584482872125da236446d88df1e2239ec43f87ed203a293447084dd0a92168c37c929f09e61cc40b9835d039e06742918aa507ee48b456748e18ac24bb446c8f1111be1fb480e8f950ac24bb446c8f1111be1fb480e88e115f6136426089d325e62c0280ec38b0b5643b27cacea515a9378e2d38c0a94f716ac1c386b71382232475190ec93831f8c46987d910563a8c2d581d90ccb0e1c39c86b723323cb41b581ff06d21d743778665034602c476648e18ac216b40c788e0920b4c5c3ca8561149a1e5448285490df2076478b81730b4627043c38c1114f6280c06881f10fba1f8c43988d309e615a42288dd694f742c41ae8b68938315840ec84d90982134c0e7819d0f0e30445018c1924ee3022482c7950ac2293498a87950866063c75285ad0ac2238664e8f550c524ab40e547cf8f9e20a23cac35f1ed64bb4470884711be1fb446c8f11071642143ca9327099a24144e08a21137307642d581f11f2a07fa482ca2103b216ac6f1479588663dac84292ed11be1fb446c873507160c943ca890514423a942608a1d13724bcc50f49059ed6421497688d911963c4439a92d109b229ea3cac8cb1e2217040ec85ab03e240740fe81ff0eba02ac0188517034606943d28183076a113c3e489050f2942162d186f9245529ee53d85a7144207640f8875d08aa375a80fc78714c5400e78888cb03e215a4065901e9f730e1c7dc4f6b8f0e3cfe1af8a62888f) (ReplayFast.packedGroup 6 0x2d5c5b186ed12092d8e79888891cf6167c2ab8bfb163305ec27b491382aa4b7c7d5819f061a0554225891316322d5e7d588b102aa33847ed49138e1e3f52186c44b0f1a0c323e9c15517e91a4e0aa8a54861b055452a88b102aa0c347d586930fa62ff42ab88b102aa3cc44448e7b17f605ec90a8bf68fa722c41868fab0d2605545b146938aae067c0aa844b12260fd45ab8c4118a640cc6148be10e8a16d40cf870f1cba1a4c36a869b190e01b404790d30a1605cc3e981bc990f3c640ad815d1d2e426c07881910a152d5e0aa8359175a112c79888891e2216d480a81732019244e0cf81550896244c6298c3b206630a45f085b50e1e397436a8c86922705541ac8bad03b2067c79888871d4607ec07a844b0b6a139438789130e8a397401486d50d36056c0ac808f1c9a03c2489c19f1e622224788815508962d5c4894b6397fa067c45881d902aa3cc444388891d463c440fd80f517ea02645b18f0a97c30d645e64b6382f62fea5abc59f03b23e4c76a4b19a58a30a2186c15506192bee0bd904694ff113491a4a659eaa142c2ad8eb6922730fc8198c2692230f5c2854907905a0daa47ec6251d9122c60aa8acc8acf159c51c83571491159e1ac836116ad0c364428b5a82ab055418688b116c6112c3c685668f07012c0cc456786a642c491b8bb682ab1e0c0aa88b116c60c3404a90b102e6112c72c878d222607642a992c91846306c2d281ef0fb21f744338f33249a21cc83280f5242a15c40ad856718191e0e0aa830d08961e0c4588b63216205cc72c81d90aa6444c60d85a503de1f643ee8ea310e6485460687832336025496381ff01ea2c645cf436f81ca426a186c44b0f1a2d8c1af88b11f56298c1c58afb02aa23f46e99145112a221c799877111123c447fc859f03b209d40908dc903e20c34907836f1b8d23fe3098244861b22c40ec8895110e3a8c0fe81a3034a147c1af8fab20b603d44458857111239ec788859f06a6055488981f117c2374401880ab093a08dc1868cc910524be426889070f4123f647e81d9112a221c75181fd0346069428f835f20b603d44458857111239ec788859f06a63fe47a38911122607c45f08031015613443ce90d714fd23f61af8895110e416c1af88ff11fa076444a88871d4607f40d181a50a3e03d44458857111239ec788859f06a6444c0f88be1006202ac268879d14ca435e3e68a3503052c6607281528ec301343b04a238fca0eaa458c353156e112c3c68ad716c6112c58c8a231cb20554858817315aa411c4588ad10dda3f562db89049633288c2258e590f021e3456d8ad515ae2c645654a2388961e347ea835f14453f567d58adb0d66285275ec3031d7a099241fc83f100d32c61c38cb098ff05cc7a34b6396c6112c3c6930296c734ac0ec835d1d3e0554225859f112a221c444888b1d463c4473d885706a61e045b48b550716493472c81fd01ea2d8c28f8a3518fe2d7a7a7c50520763d5263fc4d117c128d625592f8908b435c42249058d3239722d8c35306ba0d7c51a415582aa1e3422541558b6231fc4828f4f02a9041601381051c9a054a0aac1550ac6025c8c541559faa4c92061c02703ce39342ca80c302a93f562f9844b1cb2355c4be88b7812e135c7ea88b702ba04140858fe51f9517ce0c285f2916f025c7ea810b09ae0574265931301c2061445b519b873e42d2466c8cd176d3d3e48285b11f56206c7a791e4a1db153c8764f4f812e112c72c8f4ea3173e3429e91ae9e9f2b6c56a838b1ca23d3c443481b912a222478888871d46167c91b81d90ac6206a028c563031a01428b4cf931ea943b642088451e663d248764f0b9e9a2db263fc5b1120a31fc5f781dd012e112c56b93251f1a072c72c819d02e6306c79685a51e1531fe2d88905012e112c7d5916918fe1c548894c7f812e462c2cc8ad51cb20d4c63f518b916a2b6a8b4cacb112a025c4438bf307163d3e92680f51fa931fe2a78c7f0b3e2ada63fc38703ba173c44388891d463c440ff8ab701ea3d3a5aec38b18fd24162d88905216205cc5679113180924161ae8b5c8b630d7c482844b0b623a4c52b50dd8dda3bda482c90515f542a612a82d2a0a30a0405a4905a61e0d7c8288904a0b73a8c92681ff03b2289a828c44b20a2221c7d590a914c6416c74f50b59ba642a61d48dc8a0b7493407a919a9e9f167c7a750518a9e225472885cf1442166c3878f531439400e11f823d06f13eae3c0844a990f1a6c82d44cb899649c25e1c70f1f5524161af8a568fab044c85a444b87ee112c5ff471582e6072a225d315089642a47b4871507ee2ff426881d90df2168c72884e311120ef4801471587ee42a45fd844b1ed20fdc5fe87150faa4c5238ac3f708963da4268871517ea16cc2ae807d031e3d5428283bd17fa1bb42a983f7086a222c482865116b5241642b887f0aa61cc428e92fe8e2b3c0c0c6818f0e291e5634e82dc8e2b3d4c8c587950c3a1c5245dc5c508761a548fb8e870b2a04340f347958aba16cc2728f030796025c5e18187084a14d47778e4d087e4372225c3f717ee1e5485485a7190e0fdc26c8787189e2fec37c844b17ea0efc875864f0ca22d6c04a82ad02b6057415780b705de22ec81886d891773e54482444b8a921be462785c1159a076482888bb08961cd46005051812e1cc43278f8d0a7a)))) (q (q (q (ReplayFast.packedGroup 6 0x6478489188033004400f8019124d435611092fd21aa25f2989c23904760a9a97ec88325f93c260ec8f0916d94bf604b8221205a4bf4070822123423f5a97fc59f16da3c4444485d0a5fb08848c252f79136097c3108428a593153c82751f18442025c0e54e93843e3a4a8eed18d0273477409c51cda39a47c2963ce7320354b160e981cf00b600fc05f52b9808249e6310825ea2cf06ac10c9166a4ab15740c69254863b1b8c18e5273835645b2822c5a701a2411489b527186824ae2935c4a916b949a67d88ef6a4b7155428f81b908113eee2ae8fba904709fc4114ccd9c4e0c9c6ff4ccb999633342ca4ed1a4763cd490848d58e6a0e2c0ec8ed10756148446a523b8a9e174a246c8671e66123286ec5ab1e22232c80d90dd0d6d48de3ec88c920363f7486ec17321b948667288e711fb9485605580d2a3e7017c14f80a2a3e336fc14c8dc2a39b0a2c1498dcea1df3c0487751af8356086473f519b90ce3a8c12d518d8b3612bc2e850798b7a166c863471b82d2064a38ac4e509d21c6a28ec4b10e29120e28984830f491236247848d0a3a41e2899c1112266087c2be8581092a462e29e820c89731afc25c514f8356086c10951458b3e173a7d5c1dd070e07fa3f5c11b1f5514364338ea30ae507063f581c110da14342474b5d8b3a174259fcb5d167d44ce10f9218a21f15148a74c298a8a30a2885c5472429436e09f923a9ef3154c7bc4c578476315a86cc5a523e507d627281f49edb154c7b64f378b3a3cda642c16b190915b6253856ca193154c86450d7887a19f2869c59d24d610d2868c59d1881349e0ee8f331d461cf4693509f8d3a11ea7b2c38b1ec908062548200a0ef12c48f7505b895217441008886a06b1b5c3688476a01b1a742648478a0170e7c86848d591aa21023b8cea31e661dbc3b885751a393f5634e91829ecf3d9c0de4fcf87760edc23d4da58e6a1d726becd7d025e36927e3c4eb09d20c7a7d5c43b24f108064338ea301f208040ff851f20691f4696f8a5481f703ec35587d09f43190c3944f8b99fe0bea7bec09b0cba3df278cc6591e3103b602380ec9efb158c8c681d09ee7428c1574f718b3a3e8a78cc6550c093c2e273910a9dab1a7423c4c37895230da74bc59d1e1939f634c8fc69ab703e42548d5a9b5f08fc92d4ce181123a0225cc1130972332621d8496990f1a8c3b34c538e72167421a8c419ce21d7237fd269183a1bfc5dc4c298b3213ca5f0c26d247d2d8e21d84b708f12d5e17e8b52933b026c740491f80da074248ec4c90db1241e21d910e91af12a407c88671d4615d42b8909e87af0f5c28248b1887648ca40dc11724e515ce07c85730a3e123a259c43b0966433238ac07302751c36254859b0b9a221c7518867089518a63028e871ee5112e218825b81f2427a0e0c7eb1d4621b444391cc83370fbc451415587d21f52061c155061a030c7b4870d0e2a02540cd8bcd06ae2dea0cdc30d0e2a096c0e0808d03360fd422580c30b6e134434c890708ee163c1ef86290ecd096e0cd8553116107060cd81551036055418680c3089616dc0cd85530e1a1c5404a81c10aba02340e78f570a0a06a49408df5076e1344483843b087e24720e0c25b02e6070446b425b811a0254072825b027e053406e855d039e3d5c282853d035237d41db8461092a24767c48957133212946d748d7819603743e9891f123a235a483c5b71ef924162528fa123e1206e0b9881b159922c6065890511611c3618680c31ed205545fe830d0e2a112c061819b02aa023472c83f50b6e134434c890708ee0f7c566870d0f0239745ab49078aa6032c566890583b2167c7e785ce8e2b0c340618f6902aa2ff406184d102ba0c340cd8553019622c438a87d29037154c40d48b7920e23623e9c59f21b22db2349cf8b09ed066e34980c3061a13443e9819b0ac6025c0e58f8d0a7a06a421283cf0331066e18687d30ac6025c22580c309a2066c34c86931ed205544828b630f022f844ce88b697c30554627830d0ac6025c22580c30b6e153c2cf8b570b9e397444586ed10fe1cc4327900b1f192d8e18687d30ac6025c482844b018613440cd869302aa247445b4693861a157406184d10fa6025c1e584250a7a3e32205c533035a3dc21e8c263020b1a9c17b40c38186112c0aa878d17f9030e0aa8bf707a204142e580c302aa49bc5fd43379cfa3942082c15517ee172c061840b0a9e0554255859b0b9a22244458f1110fe4c741e88fab189e2b340ec83370c9e112c0aa8b570e8a0c3404a902d0aba16d427291bf12da42c40e9818d0a7206b408243d182aa172c2058bac818705545fe8fab0fa60c34061809709ae158c0e581d30a7a48f40268424818705545fb840b061a220c26b844b0b6a014404b902d09ca158c0aa81d30a7214f40d6842b0caa0f445ab874512d2030a1e8c30d1106135c22585b500a20f4404b902d09ca158c0aa8af315762474349874101862b72349c7210b36153c92b869325ed206e2cf90da881705545fe88b10b3e206c2a985cf1116215c186844b1cb205545fd8bf7208e0efc255817321622d6c32892fd0815206e0aa8bfd11621f4c40d830c96af30047fc8be49227079c83b8026920b06a40c281cc8d27193c250913315d90cde398833703dd0c36349844b0f1a05545fe891308960c342db88b102aa) (ReplayFast.packedGroup 6 0xcac66653cf87324752766d17113f91ec639c85ab226e406c3ae8031015a034c3d88c90924f1cf439c89b68edb004c01280210036249a391c8871e6620ac0ed838906d20dac3b7876d015a19ac3918ecca79b004c0128021003601fa9e5c7451e154f262ae85049e1717240f18f0aa717153c9c552b98b5a35524ecc55d13b1344e15292b89343127468989a0a6ff3c449bf45858b1616142a04eab8cc6184c3408eab242504e609c85cca10f07c409b81d7210d4f1e2da8f4aa12b067c84a4cf58d2e33d29e2c66723f54f0e23380ea9fd3063c7814d39824a34e27cdc3e5077e10c47cd8fe9091541d682086f920e93e7e0c78f9ea783167c9dfc73d20ca3cd48e753bd9e2244da119c2330c7219129ddc23d0476043c1cc82f2a76f087c9b553b38f1a2e827e5c38b17452e9e08e905493a71cf44e94b238b2211ca590c2b106d92ad61de925a93d74ecc8c649e981a2463473981ea93b3063c28448418356085c7b144d58f222e5c9db89eb09aa2e543c683f689ab2acc26384d501de15843c684d31d4a176c2be858113b22e544f4884107562d5c04d8ab49083210c78888411e6641048328ba70aea45924f4c9fd26c227a24ecc385246640bc4ec8b21164603442518d84956b2ad4212923d009a07340d58b1e956b14f40e949eb972e4edc26a8b97156a1e1c4f54ab5898e2e640778787156a03446c0485f90be117226ac4c709aa3f2a9dcc1ab021e08328aac38922a94ede3c893b5972a15be1af8a408a4715b4291856f21ed231e46389d8a12b15540399094a1df3b1c87753b39ce64592784c6e31e114ec69d88def04fe37a29d8c279051638127a1cf430379420601f9080a75f02dc72350af844242ba9d6cde71abd4eae0fd88870a2217329d4c04d07b5459e2ae85c90356459c92a85f721754336010802503d23c2a25ec4bd21994e9e30e8713274b17d432f53a38b52439a90dc4671fd909a631a8653243609a29d0c36306454e7e2ae8f4a9ddb00e47764a0b88a604c4505539d87ea027a9cdc22301854e667568508a72f063c77b539587161dc228dc8d90fce1cf428d8f2ca37b013c8de5393845e08b40d5906ea723410c2a04f3d8716349c79e448f87ca129c2474ed189523b4227ac17b09e90c36115830ca71f08749b5538da25e40020d0c055034206f29c5c6f920954e260cf81d907160dea9c3c10f0212468c73c8152a70b08741d750719d6e43cc16e437586ea41c29c1c799106e0e4258cc5a516314e061de8404a6ff07648b252ef8b4a05ec0f6525b8b520344977508fa11e05cc0de872d24b54df67d88f54a6f7076479b53799d4643c2287c7d91e223ccc444876d0a1e173a9bbc1ab073a41ba9bac1d9071607c43ec8ea31e6643c4290903ea6e73e9478648758aa61be443a5371812207426facf931e0507961bc837f03ca37d298dc6a305b144ce0d582171e3a44cc7c4413b923e04ea053c0f5024a029c10a45778e72137437c857711a24c6a873c1d901a2128c873536f833a073a77ec7991df94db604a81d0827b01cc09e536b821e463a9b4c1dd0fdd42e62db86a3217146062db9180a6cf119c8e3534783564d1a938c62b24e14d960f1874b07420dfa98ac6390cd64c529b1c5b3079611ca24dc3a3023a1dfc2c78593093614f410a53618b461be47c34f0f8e6a3c3c8324fc79f8e392c37485949cff026c73f535fa1760b948c4535d855e0ab4128826d12254d6e09181bca6b302e40755357847e08f41c1535587ee276a6bfcd7f0246352a758ceb101ad4d4e0d68e74888f111c2ca4411882201841f95351847608f417b440b8352102a876d0ed0755405e37c8fdd202e292a9a7c1e10419406600783229bcf0a441428de686570cac19a8df29fbf16947ef4f7b8356086c8ab48658b5603446d288d10fc221947bd4f738122062c1288f728ebf117480c875e83ab1ce40ea534983c64d22830c54f20c1211642283aaa69b1bb4809534b9fba05cc18586ed06914d261ce8e64a68f086c2b0914f258a083a9a2c24b26870ac416b48318e7220c2826c54f209a4842882d1050efd24162a683e512094d0673c8f4ea67f16b473c92aea517037c0738026a39312848e49079110d3cee1078f3b0429334e945850b1eaa11c42ad909a998f139c27485890b16334a059c66701650f6620a83d8998b331c66285409b8f374c1b28dc6a67b208499452918c3e4a4299dc641266d4ce634e8476a66f3b9413980670a814cd61ca9178a66710748d74c3b9876129c6245331802a00340504e27859a2a2a6ffcdc11b9209dc6e243319c4e36b46ff83311be5389e7138db3065e36f2713c339065a389a997c1271afd4cb636f86e706954cae0b18182a6531b6c1884ef981623be408087c110214c764038813262b09ac00282b6a5fb471c6da8424a3af0e8c361811d235146be30f865ea30b158c777802701121092899c14721ab077c106444b90ce3a8c0ec844a88b716a477b8e8302e60ef422d81ea8987130c89950a782c60602784c33f1c95355e3c88bb68ccb05a40f444cb872a0eba00cc0190442025c2658665214e072a332c2210cca355c78481ad035249148c24fd78e06475a784c2211f19199600c8221012e132c2f880111d92025c2b18e7f0a7a199200cc221012e40b497e91851fae032c07a90d51cfe072c8d7819d02e6)) (q (ReplayFast.packedGroup 6 0x3ccc4a387330e961d142fb87a306ee0824447c721111e1daa4a3c1e3074e44fc88c492f8b2e269a484c39703c617fc012892f0e8a2422497c59712ba23ec4d2835912b5165e4a384cb043a0e5c0f18597128923e67a583410a09165e1db801300420ae48d9837911f2165c16a82d30d3a03aa47cc3b7002617fc01292bf063e064c1c1857f0a15165e19d833d0a150cfe47381e322e20cfc37683b700260094010801b0b2e156c4d64597867e1e3c4bc86f913110cfe4738397076e269c4a3855b13560cfc47c93111e960df68bc93111e12141219fc397075e156c1cb81e30a9e17244b983b700260094010801b043a26bc19f8f030a0a03ac2cb8f9d0b9e0cf4444886100fe23a44b884a90862034422e927f12890cfe0b9833f06820df43a585f7033a246c2a78f31111626441b0887f0fae1c8449781bd0e6226c60368f22935f156c1db8013004a008400d89ad9ea614240b9807f11d227a44b849ab876e004c0128193257e14224d3c8fb12f226962a7891b12b305ec82545cd8b9a1db2479c1ab11e517362e688e6928f16d49e545cd8b9a251c98f49498e6a44224a3c1e3073a39944a245cd8b9a251249ec3a103c648e429f8f3a8ad31be42b449358e6a3e12493c1d903fd249604b8e80922b01b43278fe0921f224c3e28136921719fc8c14909863e0df2473c3b112c9238e7ed87ef1241179e07286a32305143679c88888383167c0ec84a901f2070428693aa8b9b1d2c78583a1262116862cf8fbc8b3305cc3768c8e8763239c2d0859912e64f341d8878f0bce243c2cf81db0a9e0edc895900913e6242c37688891e2217340f7890902e646da2f3cf311112167c48a88e30942179a48acf1103b60edc1dd84d103e2032c4e084750cfe16cc4658f1103b607bc0bd91631361238e2cf88891e223eb446589ad12b21ce489b875d019619fc1b089352542251a2f3c59f11123c440ed81f1110e076c2f390790f12249a2f3c3b71a1e345422b86d51a3d17364658f110b3e076c39c913723921d7422b8d0e876323a49e685a10b3225cc1d888e30b9a2454485912b0bcd17362cf854f095217344448e7b1e220edc1dd89250f1e26247cc9045226e25244d580cb213d24962cf854f0b9a222478881db124a16dc3c289af1366034497749258b3e153c2e688891cf624f43c487a291c7167c2a784a90b9a222478883b70f1e2624804904520361bb40b9850b0b661e244d745e78f0a243a1d8c5a111f625cc39093cd0b3e153c25485cd110e3ccc39e876b0d561aa44448e7b124a26247cc89790b3e153c2e6888911963c441db83b12012411480d86f70dde1bb43ae81730d06142c45285b311c6179a49ec54f163240244d849258f1e16622d0d3cd11ce16643c485a11249239e4738980924b167c3b688b5132116862cc82190b420eba486c39b23a9239e3c885988f4726cc37c89b68b430e642ccc7a312da25cc49285a1279a076c44a859f11123c440f7817311ce24344bc88830b31239e1db85050a1216d437690091311168600980250042006c03f898111ce1e1c2d049378df24012473c78711cd24962b1855f0ab62604486c013004a008400d807f112a222478888fb200225e2473c8e706be2432473c78d06be26922d0c9a7110624940ed85a12422236478881db06ba24dc473916501d224d22d0c9a7110624942de89b50f1a03a495c89b7182216844d94925924a167c826835d127924964728ed1124924b610b81ab1259343610b81ab1f1916662cc81db112a44ac4448f1103e223a406580d1076e0eec4c4897123022512647c5ab20361f8c46986b693530d4c4a9492d874645aa479c21722d523c62e193d68f4725b44b987a312de23c49e645a18b4210c42bb48f180260094010801b11e21e1c3c6892d11e626947b492b9135a26bc4d4838926c1269648785ab134923ce2ff83630bf61e343a884d90b860edc0da88f30b5e394c86686d1043e37546ec83fb1bad24b6478835f0f0e1e3426c85a90862249c0ed85bd134a088c2b0939b2572176c2c0892d136615dc4db492d886216f490888d9246a4ee449649a5876e245448783890e4241d479092d7121523c63c38013004203a407581db11e226944d7873d071248441a988d912b20d744168935128e4d141b549a581d223a40ed91650fb21f7c79988632422496c4d2835f122a1e3495c48f18daa03a42fd85ef11e21e3435248f386be2422478c67f01d21a6c4938013004203ac0ed8f1f0b52323c47988f11a1a4842647c5a9086216f4253916501a21f6464787c69e3f30444d692110b56343678f8da481d30edc00983bb004203a23d1c96f12da25cc4c08d0d279a153494384a511123c440ed91651116215c73d83e50f4623a41a992f906ba0d7c4a98979125e23ec10b807c8f471db42a6928711123c442cd81db03e23d1c01891651126211c44588571cf6221c75184a507ca0e1c7a083531e5a0eac97c835d03460c0c3d181829a1b25c44b98981094a15349e681db0b3e174c4448f11119607c40658d0d1312167c39c912b0eba19fc7e785b312f14f761d1810f05f14ce626880e526714f6e2d98d54a7b3132434e9362a7af06ac9eac5610bed133e10f84cea7a7136410f8ea4a7a3172c11550058eb6232c80240e98b5e133423984750d3a03a2477c4a511dd3336097920e8657) (ReplayFast.packedGroup 6 0x8e405682b1046a032c2c6858909d2139c27284eb0c0a331c34888fd1956342c688803102c60ecc3d080531326009a413c82716a60a6414b8d1b151631d2413c275053e333463a48138266345a36dcd0b05da3492330c163195518de05683251956209c3cf880f05651856019828b0485143e14c8300846725bc1de80cb0c421624272857b0c6e11ec119850f18fa115c4ae825d174a012c2788c628a1f032c16c829716a508ce4b7824b18ea13942998525046605cc27881bb03a2290a119cced0c420a8463a82750c2a0ecc11c84e909ce08cc31d86050cc2339402b91fb0a1e203231bcced12de18541d980ad047213942998525120625c413a82a1049608cc0b984f103a2290c0dd88ed190218e431b86b084670a8413a8ced015a349433586b1102625cc6318c6b067608cc36d8c7292e702b405a8ce492e325bc6768973134225c45a949a1852e31d24b9c4f102e6149429981d109ca31d44778297147525be676823912de240c4b989a1015a3b6442588090d6234924d0c4530da6345a4c9c2eb019125ce4b78a8b19da25c60568239120618541d9823509d2139c6558d25067619ac68382b70db6203444b863119e925be545895d81960b624adc4c9085525661768cc6928f0514949494589ca14bc29284290856119c852478389ca13ac3c1492f808623f2484c3f50149240e31d84e909ce186c87e48fb80aa04a403d48f189ca13ac01f88f091eb00f427384eb016e3f8a478c1c5032923be65581bb18e923b663581bb194d23a669a88050f820402473ceb724e23d2a472c35d1625238e2568d92913f0ff45054373a0a636b419a8dbc816b19ac05a8eb9056d0dc61b983708ba743442e948839e6a41ca319c6f92609146630486331122227c32944838a32120a3f2c4af20891f262a289588f6b021c5f044f58a9613d23d1c559267d050e0a193668f3b18547764795808247ca1fbc75307ed031e06392f08ee7268c07440fb8d5203ea349c5490d2516c607287948acf16c42b3476f8b5a4b723b6c38b19a9123e3b58f7f091d1d5625791dc8cd307742ce8a228bf706ac8f6810887af01241f08471234a43ca14ec5b307ad09f614e827d1bde0a0c700427d84fa09dc710429d9c2238141478de8850b0a1414e8299052e3582142c27f050e0a146b345f78bee09e413f82871be117de2fb828b0526381a2fbcde5053237aa2b5cde108ae377a287c79b04c90ec61fa83f28307167c0ed83b1030627f42878b310a2b0e1c3f288950756221c4448ea31e2249dc7d5450f8762060c4fe81db0b3e15ac60f873d0712143c28a8c1309521744443882b1e660dac2fb866b0edd14562cf856b183e1cf41c4850f023a0e2439e83b1030627f40ed859f0b7645946058e69180615342589077229a221c28a882b1e661f1c2fb86690edd15ae1d8818313fa29742fd85cd18250ec60ed859f1e62221c4448ea31e223d047a381f11f5a2cc40ba856b183e1db43aa83b08edb3cc42cf88891e223eb40ed81f11e8e05d42b58c1f110e3a8c7a08b310bf645946098c0b096e475a24dc6c30935060e52e81db0b3e25d44bb876d1662225444388891d463c447968fab1e8e07c40d181a5015600c43ce87cd06a6060a3b6c76d125a307a3b6c59f20991d564fe875517f60e649c2475593fa16743aa904d183d1d561d188f30e470d7c52e46b387461b0c08e849b0ee644122fdc59f0952174444488cb06be1e0460e8fdd0e72458437b82090eb917de0ed873d07123d1c0f8836906d600c40b180cd06520adc67e81828b9b1b0c0d583a3023a126c10a85798a7640f22b5c73d0e4515a63c48c1e87631e0460e43a181ca1a7426893390db247d40ab437d815603f43da42098eaa222478888871056076c7a3913722ca00c406682090cce0db49958163267a1f22104c683114a22a440487cb056e4cac1b640cf8b4a033c0be81ec8383092c15340e9876226249e6897304120ec40e080e911ce25b41a9895303b222544448f110b3e25b40f880cb26f626442e581f707ee08b44438ea30742232c1db839f247214ac441896f0ad225c48318979128a0df44ec4569876e4f6c4e089790cfe15a21d0c1f727a2030c1fb8903251e23b2074c1c112da0e844c0897304120ec49e681c1273623a44c485ab21ce25c49cd80e883830ec42bc87890f2226044c88989038241841108edc83834f343c889810b3e082447381f712e6008400d811f11d2070482d83850ad5165e3538e668af3082447383b1279a1e443c488fb1302067c0ec88e3070a264444a88871e664b2407a898920e615ae35382f9057225122b2c24b21450ec61d8878f12d90ec63c688e70e8a08244b983bb09ce1e044c0854f135215e44c8872107161acc1d881d70ad615d40ec859520b6453447a88e50b6e26821d8c781130226a44a288e7041225cc4c8838b0a9e3dbc1d886b30d3623a447d89712306396444180cb12f232b44b743b19a3223a219fc4311fd50826104833f0f2225b219fc33f07430d7c47d433f8eda17240d5833f27aa08261048980867f1db419f820907423c144c0433f8eda06ac10485c9076217ec2f789930ac2491c8f088f084131db42e682091caa239a104c8e7099625cc19f821d0aca165c4848209125d159625488ee8413004c01281950dda0d1c2e58565072e153c2e485d3110e))) (q (q (ReplayFast.packedGroup 6 0x16ac10487330dba15bc36d81ef0fc6234c7d1456f8dba18dc1ec863104121d1c39f857f0b563e8c8ff88d10fc23eb480d8a7302e615ba36ec20917591b6e0bc8faf14e918c610486310e962f92318c6310e962eaa318c3d90c6e16ac3a3873f0e96164c399857f0c621b6c486878b16761bec0ec875b11a21f8443b8f75185e3e4c28c46db8c621d2c1ac878b14cd191e8b08ad68c6f18dc56b878b04122b3231bcab707b218c637d87da87b31cfc56c85930c620f64486864687b31cfc31b873f07b22cd2330c61f0c3a3d2a1ecc63107b244bc3a3873f0afe076480a8fdf02e6146460e46378c8e1e2c6104631841218dc330878b07b218c439f874b0cef167c8be8f111f5a2fc2339cc1709522802330c73f14c1191e10486378e7e2ffa318c73f1841178e2cf91d28ba7003c05045a18b3e22621ecc73f1771082639f83531772174c2c985a10d660f643bb902f042e0d4c0da87330bc608244f645e38b420f642c98777205e086c99245d38b26168435980e907b206ac3bb902f0436085c2bf83530e961d1c39f873312aa2ae45e089ef177a16ac935888911961d6c37c8bbf0a3206340c390bc8413167455b8bb31f0a22542a7912b0dee12a410485d28b430f641a9878723ca2c9439f873303b22edc7c288950dfe178c44443d98f0e1d2c1a983a70b262eac5db8ab7148e3cc40ed888711123a8c7888f410b422c945da83a31e7614b41ec46159dd64c1c593461382c600c43e793288bc715741ec456f8ab23bea28cc55d1df513be1a88a3689cf06ac10d820e87b316ac399857f1e22232c0f78fff0eb50ece9d18c16858f093c16982d50d4203aa12ec843075508de04a82ae81ef12d421d907b2049035e68e903e81a70e7485e40c981561edc06980d701ee05dc3d0403384160524116402b869a1d9463d400784ba0c940158033046e090c3f98817000e1b544098302800f097411b80c9000e348416383b30793115c68842c789ca0ecc2248455058e345a1d9d20b0cc63492003cd2104ba00ac06582dd064a00cc11b82430fe6205c3fd87a70192001c67682b3064a184c5a984e51a4a346c64d86630c2a32a49058d1107ea112482e91c2858f187c1ec42b3824a0c0a11bccdb00570b1c12e800719da2d4c1668d2104ba0b1c5a98257005608dc27284e9056508de2bd858b000e33b412e82c716a60b343b3833d0ea6032401580cb0b1213946928cab1a36341c395851911221cbc11b83f511523ad4427847b1a220f241d9845709de0fec76586dd0f1a1e3c3c08b8716ee30441d4914c85671c4c1594367824a32da163c25104a600ac064800719da08f427484e709d614bc29885330a4a0d9c0e88087053e009c32682c70c090d9e12584e50ade4462015c0cb0af60d9c2c485e308f6097406484e500560a946908cab1a4a344430886150062115c45288a9170a1ff442784f1078a34a41fa88510c822572015c0cb06ce178c12e80c91a4231d46558d251a2204bc015861108ae185445488ab109e1eb43db83c901a60364002817b00f10d9e12e800719da08f4065858909d2139c2bd867306ce0b3471386571e321b4c756847518ea344468b83fd08a62e0212ec27f04ba339230ac66308ae1a0a12ec25d0c2a190466d828f1a35185612e827504e6017c66d828d18e9097613a825d193226822f1c58909ca15ec8528eb5082a11e21b3c23d09d2139c33986270c090976320825d0536346a12ecc750bd209d40038ced047a139c275804100be31dc12e436585063b7a064c00719da0b8c064800719da19dc11e84e909ce0d94302825304ae18841198b5286cb339431d800719da0ba464d82411a3508ce13f829919d503260038ced047a032c119834d05ba03243188647064a0d9430a8cda86cb1fc43fe882319c9090609291de8467001c6768677047a0d34171836709d2139c8814007800e08fc11985e30c8e09041a680c9064a336c1b28d20848308cc1208637000d178e12080070466178c31bc33d0d9a0aca2f1c0cb048208cc15882d30d9a0d9e15485f716a50d9630a8ef527890ace694872d1a3500ce0198031194909066558233015a00c41208d171a4204cc333845501a61ee436587a71a36182434142418d8e08ca003c0071a0d08ce0038d0704820d9419e80ad056213946728d251a5209fc39680b51a3631d411991f51a21090666d8365064a001c1b38241064a02b427484eb242e0acc3f84367815a34246718cd90d6209dc65e42b390124e841594365800e341c192836506ce02b46928cdb0d623bd430a4367867a34a21b2c23b056213a427384e50e5a099468d8641054218841198cc70c0a344485286911d590996376834c848309dc6724007800e09041858342819313a427390fe800f336c31b8365104e1b6c413832519ca09fc33080c906ce1e7c994800702c6099465787ff10164f121b3c803101e208c2f191fa8193198413f82390c6e0d941b382b1019616342c484e709ca13ac2978d251a160b645598b53173a1d6412882f114820324336c7b5004d198611c832509d2139c3138d250cda181431888230ffe11f440591fb0bca19841884827815a1ac4406879b104e257667288ed84fe3b82413c0ad0d622044353863706ca209c12b825511da19044ae496f8bb21e4a4aec2b10196346c16c8299241e04cc36a8d1691db) (ReplayFast.packedGroup 6 0x1a961c186a50b3e1e1437f8a49105e2e7444a88890d723072524cf4911291bfe44a86ff1112232c7ee8c1c8d4b0e0c3528afb04322f1c2cf8895110e22244158ba90f1e29246308f850d722f725e3c59f1dba4efa5e0cff916612efe90683488d4b1a944ba838296bb01cc48246b991963c4439c901b0eb6269c0ed86b906d91a963c486a4947f4ca41b646a58706302c3c78a490d4a29747988887111220ac78881db183a402480d91370dda05cc0658a3f17392bee5988ff9183d294646585fc94931cf439c8c60947f1a7431146b985621ae24bac18317f51a9652e85e317690e0e56a838317d915a62688ff487071a942b48a3f070520061288974891b1ca45ca43838b96302c1c185f316623d84420839d27262e7408e80e9073a292480190ba8707302c40085cb0e2e2cc40f18f6110820e749c989fd01ea045408e80e9091a48e41c1884f17410e0e392874b26ae1af436082b90d3a49d41c18be32642489c302800f049e196c31782d727861b62524c69d12ef039c933497581220a9a400cb3126922e7237ad3491729123660f8c1d12ee25d45da8c1309522d74443848d0d561aa444488cb0e6a167c74b875d0dea200251fcc0b03b2167c44a88891e2207c40658fd51739253e99c889b0b6115a63528569181523e67a882d88d733c4446581f10eba032c94145698d7215a2447c4c925a51ae635c8c1d13e61cd483088871f5e0e147998bb520e617cc3538b9d05721a7493a82f9111e460c65c806301be490235cc3950d722e72473c6050d424b823f5c7eb20560be2447c0e721511a4634882bd05b11ae6351899322f20ae475082d48d4b302c35286b9111e2fb42e58c1d11ce078c1ce88f91e7524fe072918291f314fc808879291cf2fec2e5822b07ee2cc2451c0dd1fc9223e5f68a5d183a223c4bc92a311462e72447c5691662067c2a88ad5209e03d421a88871e661cd41ca8b9d0572223a451c3972006078c99a82b904960c4c16980e701be410c069485188ce0b72394c2b926c91ae652e835917691a963c78a5d06be2fea311d20d068d184e67a8cb88bfb076c0ea85ab1fba406c89b8fc50c2513be018816382c62942220c74320350d3e1a7835b9d6e23e21a8d0ef1e021ca21a7d1bb11ce4a04532431f8be24b0c41342c9847a08fc77140f1898a04440cc8ff3177e0b241a8834f09de0d6c078919f0d7e044426281570332241c24b91ab0882038418f86a50eca0dca18fc5ed0c460c7c19840f18be208f42fe8afb01e2052c16986c70eca241c35240f1802213148df81570d8a241c961869b01e10d6e262811103320b241a8835b09df08e48a5919f02ad0d6e1a8811105920664262835b0476467c818815686b70a9c4a7919e86a30b245df8ff30d7e044410e88a31dca1b4414284ef16a90d3e0c989af008a055a0cdc6b903350a162fb828500824a72164cbbf1fe630a41a8834f043a04440cc84c50986055c47b86bf120e125c7e088a30afa14a41f883ef10a246d40cb837314920d6c11e924517820b221adc2d516a60d6c51f48f7808e49e21a7c21d0296344c16e8b53069e2e521a8cc29177e08747f9811103322f1c0a5919f1a260b7449f88f706a22e525e3d313022213140ab8bbf043a3fcc0cc86bf235603849da493f8296467c16e893e95f708fc11c833094932aec5248bc9179a2f1c57d8bca9853131496d4c03895647ba5f0c15b007a05625e0c39d178113be2778b5a97831afc8d44bbf8d7e04442628497114616448c54bbd8dbe1ca25d9c5ed27492e9611090b0971703a40cc85c5022243325c2c28317092e1e02b863522fd2e1676d8ede83330eec0cc4b8185422cee3209320964f290c17a46af8f8220722eec5dd0bbe1aba58cc3b90776124c0744a8ba54e2cca53ac23d148506661dc819901d1290e35f80e90d1128ee34d91b0944716f49654199898a1252011c01100460662505d0bb085927be08e80e8938310ec8fb49b78c9e43224dad1510cbd26ce69387d8935f071401f8192935b04d40948d7c935717a483446c18d821c9c80549a9839e06a491749a782e649f24d2c7470dbe1dfa4d1c01d23d126861bc917306fd264e3a289738b6e321a19acdf712e60cd41998e311d5e36da4b9cdf7064e388a418c1db106125c62da8e5c92bb06b467049558e8a244a487c3150dd5200630788008cd32c4c5528b6516b216ac0ec873913e6221c4448ea310563c4446591370eba243c5ad83870cd246647d5836b024a113c3d8490f8b721e245b4490d911621fc4448e7b0a9a30a41ff87308e6f1cdc85b875c9133243c5c543838e960e0a448c59f1ff63942427c39d0a7e41bc07a852b03c61acc074874b26ae39545ca8b9b095249ac44987c506a62e3c2f990bb031604ec9b88b56904f3a0c7748ef6902739dc885480f867a4a023dfc7bf025a04d46a047bf9a9604ac6cb45e58f7e1ef4412880b0622179415b48039d3e2d6a3edc60d052a39223e7c5b708f11ee62d990248ad715ac6c2479f825202cc89c83028eb31c447aa473fa376468c16e472f83b616ac7d28fdc8dbb371c6e846db847608f417a46378a224de2104c789041118c606593428adb15b487b456f801641fa1ecd25f2565082631b83d90c6208242b78bad0b561d1c39f857f1f4647fc46887e1203605cc28c8bfa8adf18dc1ec863103b6)) (q (ReplayFast.packedGroup 6 0x415461644058e422fc45b391551f6e349c453819d0a22147c4298129025a26742028c068767116c756868906ba2d9c0c78c9d04363ae45d08ed51952397c1d94ead86a61a245dc4e4d8d123bac22d4d1da556079a344c25d08b6086c7568ed11656097422d86891d5a086c39085ab0b5a3eec3768f21070a239458f818f0b5a3eec15c8ed904960b4c870876e8d130974756845b04363bb212ec787184a116c10d8eb90f0e3bd43c3845b04361a2468e85ad1f761bb459b825d17e5388634e8a5c8a331b8c28c49b79c9a0f4a344c45b04363ae495c87870b5a3bd468e8fbb031e1c443848c9d06ba2cdc5b481d90d120ef43768c1121c2459460492090fba12b44db4689931a1a2413786570552092c5d14d1d8f0e296e1a98bba88b70d7c530835f08b6407c7688a528d17034471046899d0e1a243454865a2f20ae41898d1d05f1116e3c3930f06be116a309c39d03c63acc76f874d01d216b42ac84e522f20ae411f83130c26045485d83d323760b4a22dc45b14c63ab4515445b843e3c1c53189bd073a3acc52d8a5909460344432845b24ca2902783c39d1db22902780c39d1d65384687192b11c210ece1d98b3484bb48dc1c3825d0e5e3a8c09289269deb276c7568a029ddb0d4c5924eeb84362cd2771c35313d93b4676892109dbf16b427285c30b2a3b6e063837e9be3410c6f84ed98d3a0ae48bc8cb505aa0cec77b4e5f993a16b42ac83d30ede471c72f4ed585724a942388cb89da33ccc91b4ecd821e37a49c34eb984464b42710c72f09463882759c11d0d7e13048d44ead8b5607641c58f1b0e6a1bb477b81731e0d09761c390dd04b93a860658b629d231a64742c4c919fa4d8a727c4d11d6533f621f8f03079613240c3918486a310c47274051831e157427281e3035617cc8bc82b9190e034c988831500a21d641a88b268bdf17bc2ff8cfc9bcb04546f290ba9cef1af49ee4e739eba1dfa318c1db0b561ce489b836b0c621d721d9c3b3181d20c62d588309cd333744b9823f0e81395672a89fc9cc71bb47424e5593d60e0a729c0e9098a2c62639c2b918e5393e24f905e853b063414e4e4986f245d41bf4e218dda116a708c3f31d21381e78888cb1e2645922d0c5b312ca25840d5859f1eaa3d4c0c3818d17ce42f42d08e73020d38168c68e0113d222241de817311964d342844df183c60e746f8475ba31a27a44f58e01111205cc2ba83bd11964c5c3ad4e0181a2393c8c64df1a6ae42f26f7c187031a42ea083c58103ae45a2078c10701e137ae10b93b88cef19dc5dc4495892a03a22cccf030b323d4a6f4c23b047a0bca6f2cfb1053937862a3849f1f3537462b08dd097b716bc5ed4dd189b23fc42ed4dc7812a42826decd671191364e35f84b49acf16f48634d61a1aa03c2678c5810b2633c2656ccad068935062b191ca9a0b085c7fa810f093a44cc7a68d049a6b1a6c8c14d1f831609541a14d1d821646849228255227924fe34e893e9a3313c42034c81990228aa409c0d1102534261c48bee99fb290c1dd911b01d133ae16f82d69027204c0f546458d521aac3224ce38572095416a4ce18d963e2a66dc0e521713366065931a99ab0be417d82bb190933360c58ccc907302549898838999b09541a64cbda6922e8a220c8d91e22110207bc5af01ed32be1258cdd195b3f441a144b5896a1c72654c24b2279329e08e8cc8994b078c1ce8e62990f04749bb44f7a28e13da640d37b14c131f67518faa917f151c45f4bdd9e2220b45ee4c778a5614fc9b64c73a64e49d209dc52b027531ae0c5937098c716bc25a902498c30e8c630918901d2282a630c3a30936047429f82128897128c2254c5f85aa23dc16c4c2f85aa4b0416c4bbf8cfe2efa5eec8cb17b930a60bf9186982726f4515851514a52f8e3d8836c97bb07549a5901a97b7133476a4bcd86be29425e0c69d0db129762ec86d88e471c8c528497597da25d460d4a5182f22fea4d9cf11105a294235cc1f7044e0fda0bccad50d7205e44d98e5516611ae635c8c0b14ba2f345e089b2979b27f48c6937f11112f1e01582d4978305e45dac39523892bee8e082d4950706b40e949b397da1e3c52e817913661e2410c86b918162a0c93989fc950703448c68bc711124ef46304a5d8f22306a4d9cbed0f2226cc5e08c1a93671e443c48afb18bd217e4d9913682f31e440bc444b81a216a4218844b10bd165e2568d6c82f305e456a433f81a21d520bcc78f14ba2a0c2cb81e31d9a1ae419f8c0b02f20d645ed417982f22ed219fca5d0d72306c2cb833f15052f2e36a82dc867f302c798888910c20e5c0f185a922e227f42578b9d266a44fc18983150b160cfa4bcc26f19e90cfe15c900312f2184c08e90bb1826095419f46138572172483782f905e614b429f86bb0c264cda0bcc17913d1165e52e878918362a0c60e8395183e2cc479888871e6615440cf904f01ea2e742cb90729073092c364883895072a0c3c78c1c95072b545f68c1b0d72302c54187e513fa1e2457d8a5d043a1ce40ed85bb1816169c79888891e22232c89b875d089e32fc3d246b98f221ae25e4c58f0b2244fa5d4ccb9049600aa524c3471f9a0b621d6c3ad1c291ae622486b9183520be1cc83ae8dff0ac494146b987062b52318c67f0c611a96073825522b50e0e1c186a512e914560ed859f0a29) (q (ReplayFast.packedGroup 6 0x4ee4208459131a04ec5014459984a2eec6148c1e82774ddc07a8c8701d2225444488cb110e219c0d585c909ca15746f7813b2562150460c8c2517760f8c2548459091504ee7ab850918220ef470040a78d5a20fc277892d00fa27fc3c0807d173e01f42778c810b9a210c65781db182a30842de85ab014e034421891650e5e15dc3ef86ed1836218c55a89d8814f01f465793030496308439c85ab0b9a30542de81db03560e9c35b8c0d1192234441587e110b61f0c43b81f1203605cc4ce8c050aa6129c1f28b5512ea1be42bb84f3085e0ef406583a303561af434e82d708f60ac42bf858106d61dfc05383a902752d562ae88490b6601b49c08504908713bc64088431e22232c65781db22ca1ade03e8c21181a16ac4dc86b716aa306a48ec69d123932be03e8bee990301f49924b558dda2d52356c07d0d5a20fe03e8c228d5b1ca45cf41f58cd6015c31c826b107e1ab2077c0ef0b6607d2609c89511123c442cf8f4702e6232c03e83a7137240246098974983b02444624c138dda3e425aac5b31f752cc612582a893df0d741a98b54937b0714157493d9eae3ada277ca41137a24f4277859f209a294a4dec93d09de01f453381db06a61cf49088389149e23641ae8f11105a232c51e836b04960ac43189159150924f64f7893d09de3204987835d146e25c634d8cb8927b13bc3b4807d074e24469a4879291f31a6c4b844ef89de23e44f781f700fa0e9c11580c3182523e6277893d112a2224788859f1222076434d82b911f124f6277891100fa1e04543491180fa0e9c0fb822b07ee2982277c4ef0f02298a219c0e5086513be49e8a63261e24444f78a2b112a2224788888710560c945308a531cee076c39c90092256406c89b82b106da1bbc2774911a61e27bc51583a30a9e01f41d3822f0d7a1b6c6308a61137a294c3f290092256060c52c86ed032216cc48849ef80fa297a49ec07d074e28ac49e8a628fbb1b0435e8c72888316942d48c0a85fb453c4f7934680fb1e3417e844102c20e9c03e939b261501f617e844102c21c8403e8c1d140216943ee8bf10a363cf44538f11024a44b23eec2fd08820e2c0ec816100fa30742d293b30a9226241a98bb9130a0ae48428ca91972092c0658c7b02e607b43ec87dd0ee2493443986a701ea32bc17b831512f111062208b311669371e7108a4c96632cc45d48a81043606ac2b0844100fa307484281cf1402303c73f81731026301a5d4c21b253d2cc6220930a964f3a1c35cc26f164d110635c82fd088216ac3b4807d11ca3bb4598936118fa05cc58f8ba9167d11062b082fd00fa06ac10d8f5f0b56073c0b98c7d17da11049084c7d8a921be427b46b985fa01f439185490b561be427b817326c20e241af8e9f261e294c5d48a4085fb0bf435c8f6b074e4e6c3c38a028d731e1c17e8f3f14062a0459b42fd8f0e30943c38dc71ba231f45f98dc71ba215240ec86f91e2e05cc1a9807d0d720bf4471cbbb16d22e8c65c824b18f51ae66e38dd1074e048435c81d91ba6238c6084dd38a921be478b81730b4a45943ee887306ba18cc2798b6918120ef47be48e38a92076437c8f1702e60e9c09086b911c60d745b4899d013614f486f48e3874e048435c8353177617cc1fb8c0906ba2da4471853d1b263064253925091c70d4c5dd83a702421ae460483f7131a26442a481d90df23c5c0b9856103a231ac043802711c6037c5d14c7d8df216944dc8fb90e5e23240928c7c91c701f42ea85d91ba6304482e80d111c5374e21f901c9ba31e1c6128f3f1b8e1be459b85610436293460880d10e5e3d7c5f94dc78f0e307c03ec78d00f935fe84087a28bf7085c2fd4d3980924f0a616cb1923552e262f78ff4962703747274b01842e371a540c2171ba1270e3048b888bdf0ee42f747db805a1f6a487c74d121d235619e928c89eb169427a429d8aba0a72309c0492435058639a85ab0716410446c88cb0eba184c2e081d90e420dec28b87a5089e235446f87ed03fe049478881ef006202ac9c4816106a64d845804913a6264d7243ac21922cd1a2e2a9908e81f703f407d4689a006244a309c5ab26e9102e29c840a8a370e3428d44d5893e21d218fc23d26bd0976253909480fb097496884d504ba3a9426c807d03560c7c12e8f9f1dc501f612e8ea509b20c7c500807d063e1e1c4fa8ed106be270a03ec31f04ba0e9c1af861326aa030c77688e500fa28aa309c35f1d4a156430981ab1ef642847cf81471dc5184e75284d91379135612e831f26a90ece89a8d7f025234e218fc31f0242097475285ad0ab2293426986d507660d6c9d984058b5a156416e82d501760f4a1d9d319063f0ecc12e83a70f0e0c7c1d28b3f1ba50c7e12e8ea509a615645268405257204842d681ab24aa4abc0c78187063e372485d820d1b324d6422dc1251b0110161d9825d1d4a156452684c10f0e1014768835f14a510161af8c1115021a2c53543b384ba0fdc75285ad0ab2293426986d707663d7c2028fbb031e1c4464e920911c910161d98f5f04ba0fdc77643b384ba3a9436a83f7261e0ecc5158361163e32e458943b38b5a15645268ea5098203a436781210c26463c1ce918901de1b6c85d8e7914823f4c79284d484bb0974344845b1d72280212ec45b1d5a063c64e83bd0d12097472683b306ba1012429c0f501f2) (ReplayFast.packedGroup 6 0x221c751892701ea07640fe851f033a13bc07d8e591116215c4448e7b00a201f41d3822d1cfe279c5d18b9d172e08049ca8a3517361a9c4838b988aef03ec289827509160c9405788951126211c4448f11110e3a8c2cf805109de01f41d5857103b207f4493911303e206740b981250306025463b884924722e8479b88e28ae3122c28dc051163d144e7ec848b81f60ae427785f3015e22544448f11110e3a8c028807d074e122c0ec81fd124e067407a85131cb234d451d89710d36032c023823904ae2db40b9851b0186179c0cc80db029e052c8529245230a041c2b882f7247e1aec35a8a430a764bec48745719a020bb432f86d8820f32d4083451b845a28ec12b82391a6a011c4b882b90396073c2b19331014203ac67b89930e0e290a289c0af0916076444a80fb05722224788859f0a263d449524513891602bc289839f0fb9144e0ec835d210a3cdc5b4448b81f60144245897111c9122e07d82b909de17cc245844d049632e441c82370d8a394a245c05100fa0e9c11690b5073e1e4a226c05111c905f60ec8895110e3a8c1c581fd034a068c92688891e22167c88981f121da05f4092840981563bf21becb99146a2e5a1a4c0af1dae13ba083ccf11cc903ee05780fb020e0d241a98bab1ff21e045dd4349815e225444380fb1112232c788882b00a20d4c5d5861508b22ee207dc9ef04ea02bc44a888b10ae222478888871d46167c2a784ef020e076488981f102e6032c018834907163d949ca924d06a643b40fe873b01ea0494055894d12a2067428f81a3034a27b44928797012a2ebc3d587bd02ae01e4080849d0812241430580fa86930d243c08a5a869302bc44a88891e22167c08381d903e2032c8898173110e3a8c4f7854f00a213bc03e83a706a62eec5dc923907ee14ac116809503a2067429f904f21e203d41c2930902ad060e1d3822d26a9041e0288eec815f13bc0578107069232041be8182880735a46fb86d10d9638b47558e2e83070e2c0b081d900fa060c72c8caf0e7a349c28d87d9105a306c1b585a5056244b45cf80cb2549098604a85b70d32447c72e88a30d921ed413090aa86fb01f41a48c81015e041c0b08c2100fa25c45cf434980fa4c0a0c1c07d184102be0c180ae819302540e08cdd199a4adc6428185057620e2057cc81019201f4083883f184201f4028834903b2170419284ef0b5625ec4bf840317de0e1c39c9303012a122c60d85490df226e480b857710621cbc46488d102ee05f40578ea3105621dc7d58f2d06d613cc0d285e5089a0df4080448b870e13bc2768849033a3cb44d987e6880701f491c853f09161b041cf86bd0805122e04a8c77109205cc53d4459937217f2201cc73173d0d261d3822d07ee2832064c0c9030701f43c08c22820f01f40288b32819301f402883a7024208b47368b3280a313bc02881070b3e41340c1840308b20d244fa896512c2032223dc35d16b1100e20181830b3e413439084590692396444a888b10fe222473d859f0a9e25944b08bed1726092c656847b0dda4adc8f381730bda17d44f48e6917d111ee125854f0e62443c3278173055248bc95b826f062e33cc97d44598306167c82692d8880722540c188891196167c826807d074e2fc439a8e9720c24484376838512ea15742d08e0517d10d261ae81830b3e41345ac4183874e078c6439377073a03a408c818326921d149ab83490be625541bf82e110023f0a1a4c18326920d4c5c7418380fa42fa09dc69b1cb9041e028807d020e34246409303173e2fbc12581db0e7a484446c882d17ba0dac61082b122b1041e3b4807d074e24445cf40d39ac6048c6d040c99bd6077c087821703563c745808f950a5219b2053c1e301a5014627780a702761e0409d83a30b9a24b4028889511123c4444388670b3e06ac03e83a7019227d450089fb03b644ac6098739201225d44fc86ed0aba359c0838513042a03d481b40c980a204ec0c183a30b9a22544458857111239ec78888871056167c2a781ab00fa0e9c06481db1e8e44b41ae89eb02e6032c1c98ba1130a305c5b38c0f0952092c4ce8c0707ca2d544ba8459069211ec27889051362100a23dc0e909e60ef41d186bd0d3a0b5c90682bd0e661dfc81a862f1f0111662e680e9074606ac35e869d134a0b5c389865b05520abc13682e118390e4e44a88891e22167c89680cb1e8e05cc0ed88cb110e20ac609873920122e645af875d0dda092c5df40c9912a224c3e2888b10ae22244658e7b1e22221c433859f0a9e06ac0fb807d074e2fac4af896317e212a41ae8b5908b225d437c8a4b2242381c0b9817d0aea15c44ce81f117ce47e409280c9108a20ec1c944598356063c424899d00da2f9c84383e501a22d545f44183925a225444488cb030627b44fa8f711401060e1a9854f17722eac60987e5176104ee0288ba308b2060c09d8a031bd6075c4c8898d1a0904ee09d8895111239ec22c81831eea2eec788859f17e6076c896835d13d6032c5b48c110496454a0c1c1831861116609d8e5914b504ee03e909680a301443c0884124721ca45d0884f13cd014665e839d108204ec0288a02827708fc8bc894a80a304ec0288ba3112a2224465859f194a1ccc6129121183d01460f181ab190e03a42f980d326ee046407a839d0b9215746f28c6b182203443aa805116ad)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c1e37287508c6318c46b6812d1a890dde1bb86e906450bf617e82ae81b3010464b40d581aa000c06c46ff800e322a364cd3d026635b2362c6c51a7a04946a246c5825204bc6bc46b78506357a278cd291a2213c465546ad90124c5234ccebf20a11a3e3478d59053637ea347c28f051a35ba33cd197046119b61fa83dc8bcf0ffc2f34631826a04a46d34615829e376a133c2670b51040602a812b020117fe2b181a92579168602d85a08bfb04b465b83031d8a47f22f3c02f0c1623ec4508c828bcb00f40a68ce68b9b18d4329887d263916a60948302878b00d475883c48b43051c05045778c4a426a2b8c26f0d2e3a1a28dc9c7142201cc55444db87ea136a28cc7fd1d75145601e92928a272b349108aca89df26fc53680751471139e0b987a2891719e43a8447b8e421cd449b444d81862ce2201c0510b5216ac62141f38b4a292c43c88730fc6233c0f9857522410da62b0836884b717043d287e710d2096a1d6c5ab26e50da60d5900685fb00f484e42d780a22d6a130cdfd064e38920c1c29d1d0905f69628212820f041c6ab817c820f0d64083417d84c2041e16b8b9f030605f40bc82d7119a041a0bec18305ae041c17e817d176e15748a192a718460d5c5f78b651a4e274c81988a70fb20ca40ce83ad03d642bc09289fe82fb2a1c533873d03b20e3493188d9105a0dac1588369149e05f45428f1108060ca42d481eb19b229f217ec183020e0b5c226847b0e8a0e5415c82c905fa17fc72443ad875a372223dcc2303b22edc1ca82b923660de422c8173184216ac39a8f2688b3157422c42fd8e8a16d42ae82fc88b314647aa444d85ae297a0c1c2d70305102607288da85af1e3416b4403a4c6236478883291e8d0eae27289b6869f01445fa42d7820e1e441a78051172a032416b82010eda05f21c9ca55273627da16bc05118020764028835702c22d6c2b0939b17fe27dc2d5817d0df60e1480982b91192234479987e120e645940f886a717ee032c6e392750d3a0a8416b40778726278c03b8a04872701cc0388b7486933ea45fb410786921e440838bb6870f032c37f410786b2041a1bec17b10250d3e0288bac8693041c130c05125bd041e083878f04c10bf615c839522f2399466b8e490bda1b9c38289931eaa4f1c0c68d1d1dd10986083878d030508de0288be4820f041c5cf810700a244a2083c10703062ccc52f93cf0b02077c4be887502f2308c6108bb70b5605fc63e418380a22ff2083c79102c2041c0c1420180a22ffa083c201046e0e1408342378436158427385810bb61b3c36d82fc840315842e181ab17522a0410d84e50b5a3a9426086d509a610141a7824f104e4ac470893532141060e0288b2c82fb1bec07d416180a22952083c051179e03245ff80fb8b563e1a064c051180102be12582aa80a30d7c028407d8e1e23e2028c0c90f020144057889511123c440b088cb110e20ac03e838708b22e8203ec51b00a302bc44a88891e22167c0b08f4702e644b4065807d020e03ec277817d012a092c98981c104de014495b922f05ba1c1c012868e80a301f427780fb02fa092c11b809503824c4c057889511123c442cf81611e8e05cc63b912d0196032446588871056060c028838708b22624925405180a2032403e80fb02fa092c27780af112a2224788859f02c23d1c0b98c77225a032c11b80950382060c9898929249505f60648781015e058444a888911963c44443882b089a0e1c22c908482c30584277807d01f605f4057810700a2032444a824b046e2cac889817318ee2224788859f03b207c40658965012a0704989924b03071af43bf86d119d505f6083847a80fb0324057805100fa05f410085150f02060a100c4ef040209d4057889511123c442cf817d225a032c0ed810701f601444ed89eb163e0e4c597824b22a62cd2100c0af02fa113428a835d13c105f6028807d074e08b40be83f70192041c3c08bf082fb01440838b2a819302bc0be82011ff203245d14201819205860838b92819302bc44a888702fa08041c5924d01ea05849ca86a726a2167c82680fb09de041c028807d074e0e94130896505f60be413782bd216a4bec064822c8403058407d824b015e2254443817d09de09d4083888911963c444158051074e2fcc1c386310402025411b83a508050806057817d020e2fcc28a8a0282fb041c057859f00a205f48268b2a82fb014459b4161815e0804083835d09de03ec0b08e590b3e0d248268931126605f45b74349840202bc0ec8895110e3a8c083835d196207f40d281a3124e224c42388891e22167c5b98939127614548968f47075600c42044161820e02bc2cf820106ba0d24826816116e10d26100810706ba32c40578895110e22244658f1110562dcc22c8b8c84c3041c0578051167e2fcc8308bf08403041c057859f00a20d7458e904d1629041e03e84ef00a2041c05783a70916444c0b9820124720df41a4420180fa13bc02880fb04020e1408382611f96122e083807d09de014407d8201070a098458f437d98ee08b2130c5f3074e0ae465490b5045a20e40a08198820f3f64100838501f601f41d387dd0f261a6c0834201891613bc07d85f3015e22544458857111239ec4438ea30a2615dc72c87810ae207640fe89270a3e03d4100809503324c4c1308e9d06fa2e72100c0af112a) (ReplayFast.packedGroup 6 0x221c799855104962fc439081db0e7a1dac35381bd181e12bc0689125026e05cc07a869f245d06f61cc878f270a280479888930f8a222c3eb824b174e1a7433992a1111e032c93681bc8d531e3c09e833f0d5115c69dd85708d5304f453045718bde0e6410e8aa0890f1e246124397827a1e3c5d0433f86c22d9a09ec9f9072e400c2f786a9027a06e66528cb90ae24bca09ec9f90d52078c8b8878914822e8c4f988930f8a222c43f8889119621844438f330a9e09d41b181f70b3e0144390906120e60e3c41b8835107a20cc440881513ce250c4a083010dee3f4c5cc813d13c20cfc5cb81b9090e39845cd46f79282250c390873508922e9c5cd86f70eae270c39846f78dee1bbc32246a993f2167c3549335062632943a6873305720e5c80186ab05f227cc524888919c61d3c4658e568d571b1c9708a428d532904270c36116a5121e06884af0b3e16ec92d86ab0d5210c4243845d10f61844270889693f31e2454d830517e627cc4448e7b1f3205e44438f3307321cd483989f91f0a1a9c36d86ed15522e4a4fcc36116b10c162cf87391e622224465875d1e22221c4158551086a05cc4fc86ed222a076c2dd8051105a0d1c185836d015a1ec4648844f1012271440a830519f12a6e54e8a5285fb2aa437687570e6219fc32792a115360bf2554c24b068a0d340b581911492335226fc21d073245b426f91709543252c08780e104aa2f2c1b54a9d93e6221c444882b1e22232c4d38a409537092c16a92a10176223c32e917b1a05278625791d8905b15442cf81db0e721f948698f31086a44543768887111205cc06683471056232c185875d1d4e0db20eac73920ca2364788882d119607524d3c54f070f167c8048435134e0e1a45ec26f05c639ca09bc54f049604dc45e806d02e6340c97a834c837b154409b80f50d3e48bc0b981bd117a0674856438783b644dc39c875d070e0db24e3c6ed02e60d324e2c5ab138d26362ce89e091cb15744e2469991ca2cb21ddc2810d310a761dd829c8ee71dcc54d47d1a61e1f422f3c29b0bcd180e0bc898c81b30a7c06c4515827e14522bbc4710aed17be30185ee8fd71b6c3f5429d853a33f254dc29d1d210a261448b86850b09d414245698bde15a254ac0511a55292608e80e921751d3e12a834d008a0b4a1dcc74f21f10dae1dc8be10211075639a81db03aa3c346d2836b06161bb433f82b114912a1e2968f5487f313740bd84f510f60fe40de4a85893a12944cc8b88944723cc1c28995184e30fc6278b890e7a288a540cff917e1255653489552782289253ec69d01ca13443ef417d835605f48174a05940a2ff253dcaa100a22d324cecbf5133a2d6a536c9f713d62fda533c59d116a2c7a345c4b100e61a2a508c5451421296e5a480511539293e2c08fa6949731540288b10944712748a64a1182f610d69638434941b05e4505c1ab1f3d28160288ad693f7151461c49f98b3a3c5226fc5810a5a3b321dac3b509be271a4f7cacd13ee2fec3f2818f0aba3d5c5fb49e995de0fdc54e43d5831e0f52186c1f70619278662089f287ab16cc1ea49dd93e64024258807311161a2e42b87d70d15276e7ba8bac93a70efc24f8dde938f1ce40ed87c68a37271c28d80751435273e39e8a22938f06d4038851a938b07149a0486b83ba2b72395cb0500a2312a2decb4b00a22a7a291cb3f19d109761f284a70b7a155c0cf80f904ba21ac3958522936f422483549b380c23a3a4d8c5a31bc526969b08ad493270614921454b8a9605ec0de436982e60da24c8c5c3193a1e8c2078ee6931b2d1c0288a9a930b277402889c492ff2d040288a9492f7272c4bac05113ed11ee5028051139d06de26e85a30df213dc439847b036e2324468887b10ee45da451c8a308ed25c60da888492cb152c0bd8f432035258e0ec8b3892c328541ac8ab6852b352c6e782951b7d257e6e58d83025e353a45bc73d116d2556534838d146125464658872929b0e345654393872628ba4a5d189141524ee0288ace9273014455b4937831e3de2499c05123c921d602888749263014456849298f1a1e445ff4927887e037c5ed49258b96041c566491187ee243e0288a8e89ef152437c85a309ed23e602889ca91c7014456d48db8f1a21e2467c051156523360288a14914f04b40998d36826304c46bb48a1910a200a43cc05115b121d61c58a8e90e7168c8904869944e4d845104863895a2be242dc499092e14a42be85da909f152423d484787ea197a422c19f0aa2413a194c3291c7235b41ff8e32908721144218846892b06bc86a43b987720eec24a4845908a35e2423cda1024e3862422cd87025a363a421c133024a369a37fc6ff19f51b263648d631b0e04c470c47bd8dbe497a347c68f1bda358c14a8e1a8d8b18c43de8d628d0f0a8420f804124c11a161158dda8bbf1a142ef868681a71b140694841829645ea3dec7bd1c3120fe02e8e749077010494048398296376a418c5811645209e2bf8ece902715fc84647df8b0243023eec4611de109e69d68de704f23562194c3291c6a10046b5432987f60ff46b74327864e37cc1948dac864f0c9c1998db28f870fa497e40d381a6361a3dec12b1b411ee60e481c30a811d5600a800d01451bae75b87b91d691b263aa86c886370c6c37547978b924e423b6d04304291d5609a812f1b1d)) (q (ReplayFast.packedGroup 6 0x2ac41b882502ca1e6206bc789034e05e40f680d713e90446465859f0df23c3206bc78f022239444438f331d4607640fb8221075e0e1406b8bf283ef39444448e7b22121cd47cc8a6a827b04f40bc41a78f1e1e240fb81a702f207f47fc82c70df2283a0fec1db02f208841d783851ca23fe4443888911163a8c73d885703fa07fc0ce851f0a4203d47c6912b18b20a742688a3518b90a76728888b10ae21fc2a2815902b6032c03680950fa62e343288d190e6107de3c781a702f21e240fb41a78f1e1e240bc8023034e0a740bc8023166a008c11083af070a41d459b42c79ff24864507413d827a44ec90c8bb8853b44ac4ef41a7804644ac0d34201833e0fe20b2c30f02c907de7fc938d22562a220f6c0231655069e9c68a3082232a04619402380461e040d34023804604440eb80510919069e0eb8051034e30020dec05113b5069e0eb8051034e1bd401141a78ed2044209cc3f10f6904462e581d70f2503be7f480ee820b1cd40de40f18b3e1d6a037c4ab2371008e02881d717ca076c0eb859f00a2008c037813901e223ac44a89eb11120e3c4cb40f1820a04e4037802303ae04442e480f101df158c3b984c90b660f2c7a9829d08ea27c49ec80ee820b041409cc1a702721e0444a888900de076c0eb805117ee39845fd8c01139e2fe209cc05103ae04e42cf889511123c445ca88930f8a39ec44381a70a9e01bc0ed8111035611243c0838309ba07dc06581ed02e639846278f3307ea16ec600899d17f21cf425487c70ed612147f341f789921a6c73e8827077a42444b941a78046076c0eb83551ca901be08881a70aba01440eb81390b3e22544448f11172a01bc0ed81ab069e2eb48b08f4713d607c4100817317ee032c2da869b0a0a2d8c1de8bf9123e24120d3c06f0046075c163413983ae008c4ba406f80de04160eb8023022239642a784ed00a2041437689ef040104160eb9009040101be03781d701e3014401181db14d901be0eb805108920e0c0378781069101be0eb805113f611241c18b950d3a2e9c0eb8051004627dc1a78c4f180201440eb859f0b9e2e54258888b10ae221c79984dd03b604440da81f70b761cf43e3876b17f212142818f8316b6092c16e80cb226204e444c8177060201bc0d3881c8047044468681110a9e085c0eb8051095e03c41cb8023047608f44ca899713324a1c443886706a22f7c07a81048047044410b84af01e203a401184df8356432a1cbc1d700a225a41cb44af8222008c10b8a0a8047044468681d700a212bc26f8397047e17c411c860112ae008c38c833089bf044449684af03ae01445fd8111042e03c42a7836303ae167c02888f314462a146278bf7070a49bc8c98bd0895f075c0288969022224b41cb854f022206ac10b8f1d06c6075c2cf80511bd6313c2c085910b26077c5c58f89095e05cc0c58109070a41645118a8517ee464c8238c50895f044410b81ca872f15a4088438f9e2231fc781436b80a22fe21aac051069344ac5ff42c783b601445d6813d1ca9082657d82dc826f072c9178041026d075e088817f843220ba0b0cbbb22c2309209bc3991295044609b87d10f121e3c0b08111026e0e640bf81e303ae08242f783551742329415c90030e9a2d9c4d0801d001e0b1c593420983ae04dc5dc41d782c20d640bf813706922eec0b0813703ae078c1b183991e62224c3e288871e6607dc028906120e60e3c3538833102a2e3c65282b90afe1d3484c82f91df603d42ad8baf06c20c0428e41d79e62222473d8f9902f105fe0b081370cee05841ac817f02c2154409b81d7041204dc5d581750e6a3cc444488cb1e22221c799882b0aa2167c0ed87e5226e3f740668da50c1e41cc3318683114a20244108c91147d05fe0bf8349822204dc4f64209886a2eaa0ebc3591e6222244658f110aa2167c5e291170fca10d489b8fdd02f22f5c0b98b9101961bb42d985990a161a745b18bd3077a2d745ec417f82c204442f189f482c304dc0b0820902fe078c89f8a4082c31e3c53181611f6a29820dec89512a222220bfca530f1e05848b08a60827b05fc4484111822204dc3e84111826e044410e878f26d604f2088c137043a03c407481610732043c9dd84df06d605e426b84d102fe295c8238a5881e31314088853d035e03c2088c1111e3a35820b0c137148d04f68b881d71e622224788859f027a3eb44578bf0827b254c5d58bb909be28440bc413782c204dc9a48161026e1ca40de4137826e01445f283490f0204dc09e816100a22ffc79888891196221c415855103b6167c39c9115086a3f74065875d02e61bb433f86228693058409b8051037a04f4627869b0bde0e5c1a487230e1e16d45e18cf10e66300409b859f0b9601449df84af12d20e1408c81151e763ec454343499e62222473d8f1103b601443e4817b09ea4bbc37683bd019627dc85c8348872f17bc0b081bd0d36014409b813d189e043c1cb87230e1e16d45e18cf10e663004257cf31110e3ccc0b081370b3e172c02893bf0ed625a41c286a71e760be429681b105764df21cbcf31111239ec78881db0b7601443e484f525de1bb41de8c0119b61cf453f8bf6837b04dc98f416180a204dc5ca413d82c204de09e86a90f121e3c1cb8a61037204dc61241b98bde0b240dc413787321e3c9c28a011e62224c3e2888b10fe) (ReplayFast.packedGroup 6 0x4140c7855d044247c44d483af1d6e0e144ec86ed02c905d60b1817513e6221c751817703b227ac4fa4177820a08840d141638f12058c2dc8305148a27cc443888910563c4446589a682c705d444a888714a606947ed929517263a8c82b80f51fb60e146f4819900463ccc08283af03da0be417d82bd0576058c0d08beb0faa066c77286050e2205da0b1c5cb0e12058c0bbc24b04da05da0d0cea320ae03d47ed83851e6607b417d8bf309423a8c82b80f51fb60e146f4819903b2008c2e5873520f206841b0866912f24a820f6c6a720e62fca0d0c0cb029e052c97f81bb18f105de7d8834c82eb00c45f441659fba434c31b88c8827307b40ec8138819b008c59740318f1203340188bf0819b00c40668fb517e503360188165175500c63c4803102ca3fe40b0403183da008c59a8031019a0412018c165006204142d980230b32458459489dd145105960d0816502ea05940d0823482cb06840828165031e16cc2ae8505077a3c0c7dd87090dda0f540118031169e2254258888b21922e8432786510d3a2c6c125817683430594082818f1b5e3c0c2d98fbb0e121bb42ae8505004600c41ea9009112a222c42b887f077a172c5c9869d14862f9c2588f6d219219a4327824b05ba119c36c417785ba0b542338a750db10596018816502ee08d4534819f10a64b220bbc1a102cb00c40b28177034b172c01181210452294c76e8fda82ef04142d985991ff21e2444a90091116298c3458c0882cb008c0188b2b00461e244168a330a9e2254443888914ce20ac78888cb070d00c60b28bf102ee059401889f50a9e451444381a501ae3ed43c48bf2834b08842a79145110e3a8c08281a38aba063c9b78edd21e105de0f68165820a00c42ae854f02ee3fe40b2848682ef008c59a8105006203362ae854f02c900c60118031019a2cf40baca810f1230ca066c0cd00622254443835903da05d406bc0d70f122f120bac1ed1fb605d43c4929482eb008c2e583610cd22e4c072869d2541058e1b08668819b008c0188a2d0f120332018c031046a0684018c1631e6222244658f11110e20ac75185e303b6153c22487392012445421a86ef006205d40bb81a320ad05de2a78163086a05cc80486ed0bc61124011817706160d1c59241638046058c4aa87891511058e2a78449020a13b48a29161201210d444486ef1e22058c89b41a38f620db418888290f6e48520b1c0310e7222244658f11110e20ac0ed87b102c60db20bbc1db112a222478888cb110e20ac39c8be282cb434c731843482732eac529850d1e6104163c7800881af349c5d540cf85ba0b6412b8efe819b0cfc53540a9802e174a004c1790012448c0bc800918520682004c78902f200241008bba80131e2406b81790a8a167c0fe80cd0b9e2224788810503b2033c1648395015217cc4c38c25130626248ae81a316ce3dcc0888165180e1f4c0bb8009182e1afc09c81ff004d0026258888710ce3a8c2b9919b01f243dc21b8899034a243400486fd0de219120d1c1fd019a02a406b81790a8a167c2e788891e2204140ec80cf1116215c44383950be6068c35f829d180e48cc5e48ba0853b26242a2859f0b9e222c42b887f096222cc7b68ba1181e1bb415c874f0fd5068e4c1898703b23a8c0908c170ce6466c38690f70a0610dc60781a50346301c3d084c911562e842ef869d1c7507fe161811705f10596065829c822317cc04d865d055a0abc489826f04a63a1a082c1a101531e240fe80cd01ae05e42a2859f0b9e2224788811103b2033c4438ea305920e542f9836300a204145d1898b131e0ae499a938b062a05cc0bb86ab178e49d417c824b04aa018c07a9241209e07fc05481a5270504160828178822305e42a2859f0b9e22240118111166d04f60c58255061d03360668bab027a03360668bf1019a059411acff9090d03360b2817901ae03343c485450b3e173c444811117e503362a2859f0b9e222478881d9019e232c443886710563a8c26e85bb243210d439c83b50fca43a489b86ed0e021bcc0b981770e6e03341a3830b06da08d415b880d10221e6444b8439034a0f9c6ad430f869a395c16a416583420c3c0bc85450b3e173c4438023105622244658f1102c90c3e0118b1e83fb07f406b85cb0046048416341fd82f2151406b81fd1ca20c3c530817901ae39442a2830f2256294a19fcff914a50c3e44587d711123c444438ea303b205ec0cf905726b64bba0fec17903420c3c3b481fc861f05e42a2859f0b9e22240118e7b1f32041451942c78452132a0b2c3871655035e0bc816522461e3c0bc80d704021e245dd42019ca222240888bb882cb05e406b833700462c9206bc78902f2035c5018e51111204443c78a0081af035c3c48bb502f20b1c3c7832506c608040b28c24840305e41638e5111161f5c4448e7b110e1e3c2a285bb0e42044453084f504020cfc1de915f180d0b1e3c4878f02f21514011859f176a173c4448e7b058e28cc7cc8b50858f05e43c78105034104e608d8138853b32a45d041fd80462cdc515878502f64e2c59a41f7808200fc1a641a7872a0d1c92c834d062a0c4c12886892342020c136891305f60bcc31d90fa8343008c59a41659ca2222c3eb88891cf63c444438ea303b21514028898b131e298c0bd8fdb033e1f2482b92ef09ea06841c886f3006a))) (q (q (ReplayFast.packedGroup 6 0x32220bfca15151e4da45654175964a035c5dc41058aba226c8dd9281273d00263c7800881d305cc63d40bfa60a271c82340098f2206fc05f820101d200240dc810502ca0022082c1bf017e080405f8c21001206fc0ba8104801306fc0ff80bf0f1205fc3c481bf020e06fc0048023058d06fe05f8ad880131e2405f81d700120e5407481a7075e15742728bc9057245e466b91b308b2392c6aa8fc7037e063437381e70a8209b403282f282ff05fc10cc03115b1075e11a8ad882ff041c5864009817e2b640048c20817f1e4405f41779d6a11cc168901c827b022c94440f1810e2a0a05fc13d017e03c4018878903ae03a410c81a702fe05dc1c2822514be05cc6778c8f203605e461186ed0fb23ccc9568aa8844b1ce40ed824b06860d3418586ed1fba1cbc46480cb10562c849524219827a03c40188bee83af04f40788031017e1e245458bef02ef0b1461140f1872a075c05fc13d0f1208d43c4813d020e132c07481a70f1204f40828023045203c41ca8bbb12a6066c35392751cce2f2415c917919ae09b48d98459031a02fc7e340f1820a15740bb80f1004616ac7da88951f5e2cdc6088887111215d446b869d0b663c440f88ea1183105de7da8a02827b2b5c11282190f1204f40748adb02ee0e6456d87350b3a069c125916f0a9e473c443888911163ccc465887f20e61a9c4a482fd02f105de0bb8aca844b2b5c10c817f0b3a089456581a5277d08963c48ada843304f41ca81d781d2069c8bc92f319720c54137817d8daa1b1c58c8cf4827b04f456b4177834a418209ec78915b63ed455b4137869a05ac1a2411795ae05f454740e98f2203a40da8117026e08a409e81d716c903a608b813701d2089451b40e9822e04dc09e80e90432075c51e40e9822e04dc5b280e9045104f655281178f2204f408b81d7026e08641824117827a04dc11480e90f12045c0838b3318422fbc61192a70589045e09e8137045203a43c4839505920ae48bc89ff1666041c2f98175062a1aac63982f924ea26ac3a78d01016e045c8c18c150cfe1a742258c0c81d300c40828395057245e48d9817501d23c2422c413d8f2204f41b08a14827b04dc10c8a8f0f120a7456b839505721e2456d8ad90b3a1cd40bb888711123ccc46590730d4e49d463982f9062217cc0ba813d02f2340437c80b712161d5a188c357156d05f656d817d0b3a2b62187c19f0fd21f5c2a541378f2204da0eace79252504de09b8b6503aa04dc55242b780622a9209bc13709961e2415b830586c2297a15bc03115b22b6c76e906083ab132c018417d916a2b2a09bc79103aa132c15b803118422ccc5f78137070a0e6c611810720ea283209bc97d13022fbc8c4817d0a8615740bc90171fae05cc09b8bb6856f07544178a8e83ab1e4426582b700621e249538bef1842308c2d581d5020d0b162d581d4856f132c3c4829d95962b5c0bb88871a4e2b6a14ac43b257507f63c881fc84a7041c55242358062041a100c031184107fe3c581ec83fb2b2c3238ad883db172c08341a7803e004411c823d255203ac34e82d4834b0e3454741a38b22160423a82d108e5058e14a81631a920a6c6e141a188ca21420cdc883112906663f388d921c905de4f98ad882c70a54147828d1aa505866fb832d1c4504e61ac8a1482231e2408340e9a36615749cf8f551136013484c82d302c60b5206bc031072a035c01880cd020a008c2e583af04520ae449f8379022223540744111a27a46c40a5903081d346cc1268a650e36426206bc031072a00c406681050046172c80183af04522f2415c905906f203a406b8c2f0dc6438c67a40d785720de48d99003022242642b7816b01ad044615c91b30a16226c0b040d783ce49148de913c819b05dc09c810500621e241ca80cd0332063c6d7855d13b20d341a383b70222035a066c18f0aba03340ccc6ed126a2e8a0bbc139020a00c40bac18f1b5e15741ca82b9266a4c445da83151f7614143558cb511aa0be434e91c705a503361a680cd068d04e609c8175148104e601881d90b9605d43f78385108a03d408280230b3e1e241d782290332066c036813902e613840bb86a7233a221c79981a08337172c0ba802303b21fbc1c283af0452066c01841a1a0e62e8a0cdc19b0b3e46744448f11199d066e42280f5033207643f783852006167c082813902e60d845a981770d960ab415782e304a60de418a8a4282ef400c17d82f904de09b416182c51f660c5418983770c0a1c440d341758062172c0118165872a0b242658bc905724cd41149059062a03a4355886482c711c49ac41618a163d5489e91b10c4a156c1b741398aa2067c7b3919c81af0cec49e8508819b0cec9cc40318062008c59a80cd006208d2066cbf1006300c409c80d700464584592403182721ce40ed80d700620414011854f201226344f984350dda19fc443888902e620ac7889137019603344ec834d1d6e47c431188c6819b172c2a7843513e6222478891370b76221c0b990090dda1ce44c68023019a115c2278455138a32fc68a8d0f0452135c7f7413980462cac06bc0d70b72058c3c4816081af041409c855d02c600c401189f317d2221c4448f1101ae40540b9816501e227d20b2c5cb06ae2e9433441398272058e0ec803102c605d42dc816502ee27ac3c48a0282ef16e43c48c1082cb) (ReplayFast.packedGroup 6 0x4b40938d3a81bb04ac06e41319afa04d409841cd8a4e14e40e644098c76190417a43a19b9a36140928d9a853b0144569420d830e009a088c171004d03764d68d7d0246362a06bc349041901be11c84d1021e00241fc8565081203942d8821f02ae01bc06b80dd054a0e1c088877b0f25035e037810f09a203940ab8409042e087c2d88565001208e406b8755070e0e8c3c940d787f2039400d82bb021e1344072845707960e841fc801b0b62159411c82e7070d01be26883f901ca209c08781570b62115c11c85c90b6e01bc3e783490b1210f414e889b17861d9c1d08eb506aa190c06b429d821e102410b8009044b092c3e840dd89a208e400a801d01ba2c4c11281570b660a722d8c0470082055a2d1c6210db116760118a04853b026475a410d8c9a0ada018c5b30d2a131421d810d23ee1714163829d006245222ccc0f525c5033639f80cc822304440664575a01a03320d1c1a3019905de0bb80cc8ae745e406641a7834e03321cbc397019915c64bb80cc872b0e540664209841203320d0c1a1019915be83880cc858b0b1406645698d5603322b2ca7d0199155e49380cc88131024066454b96620332057c0af0199151667880cc8a872474066413b82760332290cd350199147668f80cc8a1b4adc066407d80fa0332285cc730199142665480cc880b10140664383870603321bbc377019914166e380cc89eb4a9406644e199c6033226fcca50199132e5ed80cc8973317c06644af8e520332254c691019912964a780cc891b28ec06644878d4a0332242c565019907060e080cc87430e84066417d82fa033222bd3390199115693a80cc889f16c4066444ba306033221cccb901990c1618280cc886f32d4066443398ae0332216d15b01990b4616880cc849b0934066425584aa0332165c2cb01990b3e16780cc81cf039c06642cd859a033215ec2bd01990b0616080cc85770aec06640df81be0332125c24b0199102e34680cc87f31a7406642dd85ba03321f3c6a10199093e12780cc876f1a5c066425984b2033212bc25701990b4e16980cc81b7036c06640e181c2033215fc2bf01990ed635180cc81cb039406640cf819e0332078c1ab18d6073c078818514920ebe9a780268213061401340e381c604221cdc7fd0d5909263fc824882cb067c2ab87211d463ccc7c1905720e6120468a401380260592018c0130061033e00980ce8733004c40d439780264a2a1cac01311cd0e4600988bc871f004c4a5438d80261e5a1c3c0130ed9060e00981828707004c7344377802621921b7c0132179029e00980a686af004c8cf435580264bea1a4c01320850c7e009831e867f004c205433b80261a22196c01324d10c4e00986288623004c9254305802649120f3c01303cd0426009810885fb004c21642f380261d0216dc0131f110b660098fb085af004c7d942d580263e02164c0131eb90b1e0098e868587004c46242b980263a2215bc0130c09009e0098026853b004c26885b309ca22ea11ac5a325d108a630f807e844b004c45142218572033210ecb4300a22a5a10cc2d715490806099920e83ff0b840a941fd8d3603320dfc1bf001225a20ebc051124506fe0288918834b4aa4066417f85aa033203fc57f23210096009823d2239008675792b50dd21d9a009c01300130024066401b85b20332009c013004a008400d896d00a201fa09cc2db0199045e21e866f08e5033655980cd0272041c559817f00a2045a0bfcb9f02732acc0288b95019a2e3c09c8ba11f6a1e245d1413980a21e3c5ca40cd82722e7c559802300a22e5458f878f00a22e540668ba082eb0e3445b906682cb0b0c6f84139919e44a208bc78b1729035e207841b0a8101be06e843f0f9d00662ae8018806313942d980e320f900660c6930080131e3c3c88019184200243c880d700de006401887890ae22a2c08b82c517dd045e00c87890f22308a06bc1ff027100c606b801980de00242b880190f1e04e410c40198f1e04e401880190f12153c56d87211eee05fc0df8a908033059439a800904420ebc1c281390f121e3c00c80310b3a153c390914d159e045c25284b915a5059609c87890f1e00c456d413980de1e440eb8164822313445e040d78f222b5a037c78900de1e440838ad680df01bc3c7811101ae2b1c011817481af1e3c088806f0272008c06b8b2482732adc088c78f022200c40fe411180de04443c7835914c10446037811103fe1e3c06b83591455044609c806f80120884088809508661e3c0d28bd500324c4c5d281730f12075c0188ab900de2af45638917157e08048238385071a05e42fd8a8c84032af45648abf0a9e1c8439a925c834b00243c781d700620444110809500324c4c219878900de06945728af715fa24842a787210b3649bc255817924ae137c54f41a580121e3c0888221012a10cc00c81d700621e24037891b040208741c288f3034a2a4210ec0090222088404a9313174a05cc547887109be05e2100c06f0e6a16744a68117959e2b442a7916f24b904461008111022d0806004878f022e00c45da8023232a05d208bc1170f222ac41ab8ac4822f00243c78117043a132c18882b6822f1e3c3c88789022e00245da896080df2c445648ae715f22bfc2ce8fa31ce201ba0ffd38f0011075e5da8008837f069456d417f95b625340bf41b98b3e)) (q (ReplayFast.packedGroup 6 0x1e4453d820d02ea15842d5873510e6213c464864f1e664ab42824285841a01440ba81210f0e172c12682850f2228ba142c05119de0d8400483f9162e041c21c8b38849b13343918791044e3a92106c791151e2b340fc80f90f0e2b6c1a992e3156e2b2c1fc835d08722a920fcc79106d62b4a0f6c09b21bd077657b8051187905d63c68879125104c6035802682571e1c0f6407780ee13ba08dc05b004904261d081091aea04cc6cb4109825a4cba07bc7bf1b9a366c0948d5081533a340548c2c8183093416e40a39426088c4e4404b8e8621c200cc4c10f0e1afc02592290932125c42d89070a5214f41f8857d0b22110c3c680191082028c02880c10986085410d809f070a02941268e7905ba19fc42182848183028c48781310f0e1afc02592290982216c483849907e2125c2be84430032028c095842f07c603dc111810900a20d7c50d8a2701822882084c051023503de35f804b120e1e1c91484c110b612641f884970afa110c3c88019014604ac09889b100a22104036842f07c614f4294823d02ea30441c5810906a60d740ee8abf155603dc570417580a205d457c8af5244a088456f417580a205d44eb8b0b095a154c1df88550c6505d642180c113f904c602592290d7e241c00c84c110b612641f884970afa110c3c680a3025641740288afd15ee2c24985822313aa12b4719412b847a23943d182d9261d046e1af8a1c81471e440518acc8183154c39087350b7e169c26e863310de3ccc3e3887b03f24102051c6bf0982012c42d8907092e110c00c88410b2212641f8853d2452028c26182150436027c16f80a5049a0b7436882a88147130435f804b0f221e3405185bd0f0e241c24b885b08860064420849907e248a42e5823d04422ce40ed8107108626141118a2f1f2e03045a340a38f1a1e440518bfe81830b643d140a38f0e012c3c89229014630fc2a981d90d7e012c48384c10f221e34201885b092e110c00c884100da48a43c382211856210c504822314f2067c4b28f4509ce3142051c2b10182028a084c7210e6a1704820837b25d62362060c1d902e900663c386bf0096241c2608499092e216c3c687910032055c91483f10886088c10f80c1121e014411e835f143a286c5138a2525da0d4c46c8a131cf618cc51082d90edd03065968a55033e300481980a384422f9200cc4c10d7e012c3c8878d10b6125c221857d09320fc448392290f0e08f4060811b152a04244f18b7516ee028c2a98d6d00e628e410d90ab00322c5c0b9858716f2076486c411b86ba08f4084812b044e046c855801902e61a640ec8bf713ee22fc5fd412b8436221208dc47b12fe30d461f8c3d01a2217c1108c26821327345758ae9154e01d42cb40198a7a42ac00c820c8183130435f804b0f22216c24b84430b2212641f8853d047a03041258109044e085416f82a6821314f42948c6b021242aa07bcf01044e17cc63580268183130435f804b0f221e3442d8497088619ec2c7857d09320fbc29d8529120e1e1c07b821b0182088429183a5092627da060c2210181037606e8d6d025617c46a140c1847a148c1d280c1023603ac1e9800f0e2e0c6a08dc0dd1ada04ac6a340f78f221f4206ec0dd0261028e5ba84ad16ed012e15e804b05c21afc260823d014603dc0608657055103de110811d0146012c17082e50226046c35f878d058a03dc26084b31d4a12ec15382a92146197483644bb90020aa436882088967002411381c10a96350440081c5255e428a07bc5ed00120fe490f84b301ee089c25ac709272d0b1600487870a460b12249c0511ad23854715813513950b162e58335020e094e4998aba818305f415b865b0db1028e110804b023a044c06086bf0982028c12986d905ba1e3416283bb1d4a487c9d790a28777002411342c589821e3416e86d90ac20b142ea83bb0e3a12cc72d83ef235d0eee16e83d31b6a082472391c7001e12ec5d993a706460d2a162c4c10ac229342ed8db51c8e15f47e4425381460884025811d05c207f436880090f0e148c129428593aa275c11a89fc84a700242fb8a9516fa2dfc55382c516d5028e00482210f0e0474291804b05c20b94089811b0d7e13042e580a30db20a1412940a38182130436882dd0776028c2af84b30f85028e16e865f07de028c25a80ea87771b4416e86590c3e436c051802504aa15840d481d30412175472d42558012159a051c7870b960b7401e833504f2041c551404b823a0b84172811302361afc26087870b46088416686d90f1a1e441658c630c1e124c2be85890b22188c29180a324f2226c689804b193a1c5c54a8bcf1ae6383c72283bb1c3d028e16580c1047a095401280a30a5a06a411385da8147028c29591d10dbe1b9c81185db065a05c48ed923c8147170c2a085d70abe1584051895f216a200c4b889be8c471afc260878702260b9408e8221059a1b643c882cb18c64b5415286eb0a4636347158e290a46227c6b4460f859a0b2c63185c30a5214f429783e9136a1bac125824d054a009429187d12156061c6c68e2b1c521c5c229889f18164c346b945a38c4e168a302c023154d180605b8063004d17ee0f383808be326b445345ef86be23322efcbfd00462b322e9c2e902b1173e02c88e88b8b17144db809e8b8b016c4d945bb8dd21d422dcc3f5014516c6164877e8257) (q (ReplayFast.packedGroup 6 0x3be49c80e380122eb2067c0cf058d004e11e8012819f17e40bb40cd82824eba064c23b0c01029611f86e3056d028e14185cc80cb05f4067404b806217bc0258065272e15842d68eb9014a028c06490e1152903260c784b50b5a15841ad92af20320d0a052c01f047208f41e982d2814701cc46d85a70e6a17bc025806500ee3a9410d93970dda16b427285610062170c43a80a32376468c82088d911961d5c33f81390a3a00640638374814717bc02580650b8600c43b485610b5a12d403b85f30146236c752818f0eb213947a781e7004e03241f586550856070c05240c9858e111415b40a58bde019402580771d4a086c43a80730b4e1cd40c78c9d272e1bb425a8769006226448f5871f1f4240fc46c88cb0eae19fc52e40a3831e002c00a8f4f1dde02248d392aa80cb1e3443c85ef00ca028c02889a481471da402883a7070a3c14289406590ea012c2f7878d00a20e9c01893610c064e6c1fb835d155e092c7b982090da226f463d404b8bde01cc02888db0b4e032403280a30df20d4c55c804b24562a32025c561043606ac78283850095028e2d3805115862b8c37d923124560e14782860280cb0324051812111b617bc2b080730f1a00c42e184e50b5a038c1fb85db09821b5426980cd031a02942028e8307b223543de90e30dc203e41d581ab0a8210441f98065076503362d680cd255d038e2d680c900e6236c2d385ef0ac21e3410d80e308b23bdc64e86ed01f20e2c9188ef30cfe033407740f980a22a345489231070a15ca071c5ef043621d42e1878d0bde158446d80730b4e086c07180f9031a16b4051812100a200c4820923111ba2a34436835d154643841048abd07b24b943708ac10756006400d40f98dda19fc43a8ef281c717bc0c389af031a086c2ec80a311b61584039805100623a0c1a98a8d01de4bb436890f311ba3cbc215886d01c503be2f7821b0146048446d807300a200c454692ed11ba21b41ae8aa304123adc6a081ed01c72b041f192e681931c84051812100e6236c2d385ef00a248941c4921124623c8446c8ac30dda232c77b8e831b4a06340c3867f014a3a9410d89af1e1e2a342cc8630814b00c42698eb70411028e46d85ef0ac206d40288353014627241fb84d91d722a342ed8ac3035616040258385205d01de2ac85ad0062136436a84d306b61012039c05115a200c60398031014a1e444fb40318f221e340528bff00ee038c0cf80c90e421e4405284cd1f6e2b342d581d91e522fec4b48be500622fe407786ed1e1a232446881650fc237d45fa40ef83b216ac77b8f5302e62fd40f781650fb1038e3c880a500ee06d4071872327a62cb2071c791014a1e345ff87910192029403b80e3276e3ca454940e3819216bc3c880a500ee038c7498a9319de2ce2071cf2901de2ba2064c7870f223004052c35f00ef1e4403b805100e602947b489ca814b1e44466807780e61e1c266878d0b9601dc5d489bf14f229dc480821f099e01bc50c8a4d14e6041c29686f909ee03ec0b9838518f6083c07187de80ef01cc1c980731ed227da039c0c90f222ea40528a55014a01dc26384cd1d4a1e343c380c90f222ea4391807303ba2ba47948c3e80e73a9439184c7024201cc6eb8d4d094e03e4576872b1e523132052c05100ee293429684cd1d4a1e343c380c917523d8c985835f144e285c1c4805110d101de052813d033203245d48121099a210c16586c500ee0c948408183036e04b46f683331b6106de6fc83331b71060e6ce83331b2901de0648791175204f40c18121099a0664362809f00a6017c03b8275014a210c16583f9089207e40fd8d9f1b3a06dc6d441fb825a38ec6fc8e0911fe1fc43fd87fd0f4e47f490141f980a6017c1fc84491bda387470181b791fe1fc43fd87fd0f4e47f41354077824201da052c3f9027a0664064879117520484266817f036e092c03bc0a500ee18c46b141b781921e445d487d0830703245d483f90ae206dc12a413d8306155c1fc81990abe03243c88ba90242133432e813d034e06dc44780270d3e0b9c0fc419981921e445d483f90306066444782e903f308940bf41998192060c10580c9175204841fc81b72106066417786cb055906660648ba902420fe40db9083033106de07380c083330fe426686d9033205fc17082a683330a8417a82cb0d91060e06487911752228203bc12100ee014428d41778bea17a435c40c98192048400c88b107f205fc0d381830b5e10ec26580e7099a05dc27283f91cb618b42b085c31b26415435f853d073214140c389b5054a42aa0c1c7910d7e089c90f40f9887616bc2e240ef8e421cd42df8555036d03263c8820d01de1e1c06440ef841a05d4090878701de1be412686ed00a2172c083939717f503be10680ef02ea07e407c873503b217042d58051024216bc26683f9034e096c1a784c7044e060c14286a720e6066446f8e7b0fda07ec28885170f4a10bc23983bd09e62fea142c1a707f2131c11381830e4216ac02885430c9e0a141de90eb17f50a160ec903501960eb212dc72101f2129c1f285530ada123c28b86a704b61b64217864f08e60ef418d40ef841a014409087870b86172c14285610f222d1453d892b020e1c841628b4701de0f549cb818f12fe1bb43848c9d094e0f9452183bd0636193c282431b8aa63a52162c787050a) (ReplayFast.packedGroup 6 0x35600080d48483000416e88391ae209046d480011bfa00b470e827504ce409a120c00106d60b72000c3571b2238740008d71053e0a947068e3f048203066d481451bb5000612580ef049e030470e827500de04841ac830910321eb4000837b1c7d0d66125893286af092c49983571c3a09d40908359054a0a841bb8d7086b338740908275061220643d68357049603bc06d824f008e01bc71f83751ae200061c9835900010e4e1fa83ff07ba38da1bac8411bb50d5e70e822704ea01bc0908dfd02fe0b7405d83931c7e183481c803b005a00dc71b8d711b76053404a809906ae04fc42093a9092a3a941ba439385ba37f470e827500de048432d865d213638dc30c803b20710dce183921d11f50dae0a08dda85b70b7c716406f80de113a144c02d1c7638fc36c84010c1a0a241b540d590720b72037c03100de0b6c70e80d506e90b6e037823909a200c407284570aca209c1b983931c7e47d42d98bc306ea2c4c7dd88d5031e490c16d43939c3a039400d84d10242193c36c82e91b52477c1b543739c3a039400d84d1024235c488f8ea906e61b2c1708e410713383428c905086e70a041b940d5836a134471d8449024203942528d9104ea02546b8837b1c7e100400087ab0f5e1ecc40e80d500a20c221bdc27505420dde70680571d790dd6004868486e70b84706436b85c638321a7c7031c790436298810c86570cac0cc434b9da623f20cec19d03a10d164468c02816700f405b80b2868708ac037822e866306ac10a82e105510c9e2fa85ed05e63efa191c52b219d0c6e291859d0a250b9e382870b056d0b162e986d8850b0b840ab410d8a5e13a4086426b80122b32134c0ab01fd097e12f81db12c5097e4358a9284b702548bd425585aa1dfa126c353159908fe0048a048183038406042338096275a062c0c51d35008672e8020844f08e411e817e841b0d2c9968322840308043bc9238840300241cf900306ee1d2c26f8787045907ee1cc8c2c83f30c9c0f7c34301dd07b63b1875083bb1afc08e8498837731bc38b41b791f2278a0cfc39d236506661a280ee831b08b40bcc60516f502d661d84b1186d02ce02d8026815b23e400489f680d7021c0134007800e139485283f90166001c004804f09ca42942c6858b0b1213ac2bd80ad08ce039405a91f5031a01ac0ca822f1996328c6338cbb026a06ec14b89ba80d7063400384e5016a47d405682cb214a08e4275839701ca0024027862d0b1a14cc29281d3045a05e4275852f0a662924035418d800e139401890a482f303243208959042902d600380ad09ca429411c84eb072e039423380090892251447a805f011202d4018822e816b16342c585890af6332c6598c951976334413f85fc815b001c27280ad214902ce05a80b3000e1394852823902f2197415641798b1213ac2bd841701160e5c23c40b5800e139485285890af60f842ba40b389ca001c852852f0a4a0a8414f895a815b16242bd857480730b7c00d400799f6001c14c829704fe346c67282a318e9001e056817904960024003834109ca02cc1fa818d000e02b401c867f00a20ea46888d0b0c2202d400d819919160f1405582e5193502d666082cb016a0334676879f193502d663a88f1198102b62c58179000e0d042bd81fd0ecd00e60568ced00720b4469040ad859a348201cc23902f2001c1a0824b00720ac400d83f50a5e149467d80ad0daa108a056c23912062e041518d11191631d46928c9b006a02b414b86b11a5e23ea01cc00900722a5467d823309ca02ce2c38d2880730ac400d89030072107c67d8c8b19ca349468b827f040100e667d8c8b19ca31d469280ad050202d2003ccfb02f207bc19e832507ea08e42758007033e33b40db88f505a207740f6841f1956344464d8d211a2e00e430880b308a243d440641ed85a208e447a8cab1a22346c6838c9b1a4200e430482990166199c051880d101233943e5881501b20c040da8051214d067e0cf8178800f05e4003819f83da1bfa003c17903de149429784250852001c645862b04720b440cf41ef9a5233ec68881b707ea32ac278879d109620240f781f9029e33020fcc23909d614bc29281dd084907be11c84e50a5e14944fe81ef084a345c47a812d193507be0f68ced02f208e4297852505a2095c69080b3033e326c47a842883db063412341dd810a0c120dbc6ff02f106661e48c8a82f305e46898041033208e42758525036e18ac38a883b25321d9401382bb003506de3c18179008213940db929d013613c439141b7833205e4020823909d6006c0db80890576009a0dbc0090a5e14940bc8d13084633040a8908a82f3149429784290c4213a427287190f0614cc74084e509e223bc0bc419f8d9a195466341998012011c2978525033210a432e92f68333452c0c683f5047213a4272852f0a4a344c47a8423029a03b46768199049e0a7c38c858b09ca15ec3b38cfb033e24cc5e7419f9a5a34cc308819e833314bc2928d13084605340c6804701da33b411c88f507ea097c2f48cfb1932011c12f86070332326a0cfcca10333339468d828304d1063626485890af611cc168847482f305e453980511441061e09e813702d60cac077418386960cc407741778f2a0bda0b2c18f279104f61a6837301dd04c6299852f09d604c207dc5290a5a01aa07cc6d305b9))))) (q (q (q (ReplayFast.packedGroup 6 0xed40bf40038f221e1c0014037952a177a01ac009114100ce0c2836e805f196c1888254805b1b5c15440058be601aa001c9f700a208ca000c009000600044bd40038006390436780051c3a38ec0998d91025a36a409a8d71006236d2002c0031c82387471d812d1b5204d46b88ddb05e238b40048001045e08b41d486cb1c7e0a640bc809b0922077405a4003806638ec0018d91000a04cc70e4005805a0014706402d806e387418188190f3600fa002c00500060152002c0031b2200cc71d8037005a1a9c0008da90156120409385cf1c1a00146b88e1d0b521abc08040058472010414f802e800700cc71d8037005a0b2c70e8e13000636a40969106800700b416580330d4e000c6b886d9005a00cc1528034800700b470e82cb1c2600cc71d8037026a48141818003000a206440a87ad073601ec7068401170238fa019c02d1c3a014c6b88039025e04a46c88da900ae00cc70682a105d638fc71683a904960b2c2878e13102a19ac404872d056a390c1b1831d249100ce0298d711c3a00e40948da91bb60164004849d249e00ca02cce1d00a635c413186a7005a00e409780631b21015e0298d711c3a00e40978d91005a1a9c02b805900c70b2c17a405980a635c470e8039025236a41728e131bb6082c02b8e0d20a21ffc4058009006e34c40fa83630ed20e9202bc0571bb6002424e80370002493c0c6405780a635c470e8039025236a417583a91c5900e60048037000206dc000800913ee1b5c70e83a91c5a014c6b88037005a000471f82ad05d636a42f38e370072119c07691071c250156170801a80a700b470e803700a6384c02b8e0d00aa0a9471f839b0496205407783530a1d015602b8e0d00aa016c70e80531c2619ac00d802d008216842f283f5082e38fc71b860b0145015e016823900a6006c02a80b300b601040008d211a460a7c06c85ff24c101560298e13005a010401b80011b5202c41e88e0d053e498434383f5082e38fc71b860b1906323444e405380aa014c7064055805a0b2c6c880411c3a00dc000829f24c21a1c1fa84171c7e38dc3058c8310fa207c15982e11b51014e01682cb1b22387401b863900a60d9c6d44053807e1ff440a8e1d006e0b947608e2c807f23b470e40379c3a00dc6b8829904fe38fc1518e0c806f0a5c70e4035805a00040209293047202cc0d4805b0142158c3538d211a46188447b8413083a45440c2854125fa20c403f924321ae1b9c15b402d9bfa00b401a8037007e35c402d82dd04ea17941498e3e807f0a3470e4037806a00b46fe8e1d05ba00dc7068639028638dc11887f10ffa208a01bc02d05c205fa01acdfd006a0a2c70e403580a635c46fe803f1b7600dc0bf8035005a0b8402a8e0c807f018c3f8817f00a635c401f802d00ae016c17080251c1a057c0b58e251dc21ffc02c847d0bc1018e0168dfd0ffa05fc17080f31c1901661228dfc80af016c6fe8261066606fc6dd803f02d600940598138806b37f41189027048638dc71f8ff70666107401a405380a6387202acdfd0fe21ff4079405382fe37f41468e3b026a00b41708388805b37f46d48e1d00a635c4146802d1c7612042d48819102a1fd442e85dd242500b66d48e1d00a635c40948dfd051a00b402a82dd00b206d403c87ab0fe6015a02cc49d000200246ed9253045d015e3ed82311c7e184c71b40539bfa3874031805f1c1a09dc02991270ffe1fcc02b82dd02fe02ec000805880c7015c16e803d02fe02ec70e82271bfa0004013815f0dae38fc1478067013e34e40da8e3704621fcc40b830100a2376c03181c51b75019e147860d07ea105c64186791c6d018e01b87f70f9a0ccc0c0405785ba05fc70e8da90d4e000471d812d0902018c664800900ad018e05d837480b308c469c8e3680af281c02889d080770fd43b040358ec236ea017c0a913c9000670e803b1ae2015c71b80631c760ff401780350002048402c8da902ae019c6b880551c6e38ec1fe802f1c7e109c36c829b11f60bb417186bd0f5238b47098b830f7602c41b9838b01fd019e02a86cb1c82120406088fb0f521ebc3dd881d02020c1c05883a905b6384a02cc063007600d41b5805880c7015c71b803b1ae21b5c71f86cf1c3a39042f38da90292376a02bc03b1ae2018c02b8035000201bc0908d23018601a403380d5028e37f4144817e828f3adc85283231dcd035630a80568187012463882730db217a426b83dc80c700d40008cff0dae015c0248e1d0d96390471d803b1ae200d411d80010242005c0298063185a36a42408b6101830a346fe82cb1df2384a02bc03b006a015c02cc2850035015e03784d71d6e0b7201dc03b02a2376a01dc03b193e00d201dc03505c620e400d403580de383401d8d71006a38dc8f58e3f1c3a0a0c31a8121196e030201ace0d006a38fc01d8d711c3a015c6d4813f028a051c162801a80af0a0c3058635007635c4090805906ca2e144028807074e1f0443e865307f638ec0a681511b22030c13440358dae383401d8d710242387401a88391b2100d671d8453006a1b2c720827f1d860c0c0029323103100ee01d82811c3900ee09080571d7a3872000c06f024209d470e80011bfa0b741208e3f0cb6197436b909b1c7638dc30c803b01aa35c41fe8ddb028236a402a88fb04921eac42683c709da0c947fb911104c1) (ReplayFast.packedGroup 6 0x22406c409381260362104c55b01b107961f680d883af0fac06c41b9926201aa0d3c8cd02a1064e1308051143d05e6141805115fd05d6471828c82c7075c0d3415784760d5a09dc221070104be36b816280fb163c2c88eda8003000403e85cb03e901f61cf900324721c9409640018b96048c3c0805100fa00040774129a45a0362092c4d301b1048e02881270551025604a80ac823b1cd40ba4105a3c631ba000c1050e8a0a3c2a78895066e222c528887f0b6a04ec376873100020e1411081e480030a14144828d112a221c0fe875303721dc439d8ecb000104161358895110e0a34693811c81bb048c06e8129025e35ea06ecd3f024a351a04dc0dd012f055c0564021808605e4010862d214a3adc6ae8e5901360412010c1790086008481d8765012d00860bc8043004239641ed892f012d00860fe81790086008404bc097041100860bc905d0b6a141c010832a82f3064c8f5817906120cbc0a591cd00dd0cbe0c9842c861305e4037819323d640a402f85f682f307f40c98043041206fc0c980430132020c81d81790add064e0fe8eb7081e010c3168d5d240e42948f581930e1e0aca0c9c55b04721d9c53282f30612064c0b385850c861b62184c24b0069081e2c4800708e5081617080688407080c10241ff83fe01a2102c205040e0b0a067cad900a2033a111c22301590b167188df7065e388a156c2bd06b5033615382e102fe0ab41fc80cc855b4c4c15382eb05c20114064816b071e42d416283790dba0ab2162c17f016e0fe4723409f8cae196c04f8186850f0a1c1848e1a853b0a74122425d836a0b14056825d06be09121b4c1fd0496195c1ac835486cf158c06c436584ae0edc0bf40a9856e0b1c054435b881605fa1acc2bd02fd0c16157868f00dd0aa6547805102ed05e60c3830481230aa40bc4005812200121abc2df07210d3e21480d88487090c0288b02868701440a84339825e3602199c4c901b10ca66a68dd907fe3752191c25503e9048e6b28d890246368a18ec159021202b218dc2e505a5054e0a9831a83ff07fc170831b876602b2188c52d26750a4616a81f485170a2c6b182911bd90a2e14b828b1ab10c360d58300861309fc705428785320a1c70141398da204e2183c4d701b10c0624a83ae84a3009c128922e8117022c06c426387d2036211bc0cb0a1108c62af80d883ab09240288a9883871e1c11f4019960e014413140038032000a075c723038607544d886f90e4203aa117c04905b907560ea823706fa08c20e1c1c3045e0df460840eba1d61a4c1df823302f60892001c0eb000605fa004c00906350bc60048342806f002401b425f8012097a126c0090499094e0048252843b002410e42ed8012296a0dec00903790b6e0048a7a859b00244f442c580120c3215ac0090a450ace00487d0855b002422642a58012100a150c0090a250a7e004896e8537002479d429380124b3a147c009189d00a60048028845b0024116422b801208aa146c00918010a26004896a850b00244b342838012311213bc009168509a60048aec84cf0024623426380123132130c00914e109260048b44848b00245fc424380123122120c009133508de0048c42846700245374231801229da117c00914f108960048aea83ab002457841c380122bca0d3c009133d05de0048b2c82ab00241d2413380122ff2075c0eb0982000c96d40eb8006130401886bf0032006c0758fc107d2157c0aa92fc81d7006435f823901d60bdc150813281d700c4001801900361afc2608239008e07ec00e811301d50446152813d054a3a640fc409f814a07e2001c6d1000501a613d82ab00dd000e26080031e5e0364018809f00d102a618a85fa80d301a4117409f9d6e0ca2034c4c100063cbc06c85770651000e2608031000600f436380691b6a268c0d38c2c80d304fc0a5885a800708bc02086c7076e05dc2608031000601a4886809f21060fc424c4069806216b42ac806906b635fa034c0090ab216b47e0822503a9000e1178041034a1b1c0fe84c10062000c75285ad038607144728ef712ba12f446a859108860442001c009045e01040d286c7076e07f40bb80030f0e1304018910d0152092c077871704620144025806914960d3c58542318982069402080a9049608c2054c0a100b602a2118c0090f0e24920bbc22f0d8e13041668155250a044c1118176845f00641694219844e11c40d2420b85e60b240fac0090f25001e27280071d6907766ee8dc1067236aa0dbc09701b106361948181884e03620b0c09b01b104b635e874b0d820e7c1108161025a39220bcc5f700dd0586360839f0a1505460048a548293458443c414784960aba09cc6d5065104d600485ef0bbd04ce2f58bb30c82188415b412d849605f40bf41278012177a08ec00917c9040603a806e80a7002402940ff823a126c35986c30af103ce125817e81b324ec06c40ed86d2405a06cc00917e90356004822e819f00245ff40778b5a01dc84940c39c32358c1fe8e168183358c35b8d6e816b00f402082dc8163002455640ab85be0cc2051c2a900f70b8c0bf4073873a088406784de80df002410c406b80122fda034c78700a201cc025886280cf06b47634063835206140e84039847208f401c405983c60e741bf40578352009a02ac2d308d605fa029c237159500fe0b08db68073)) (q (ReplayFast.packedGroup 6 0x1e340678f5f00a603b452840158002007c0118ef71d0605cc0c48191000200c43c682a5019e16b42ac8051002201cc524866d024a176c3c3807d00a60a4c80d802b10861f8c00a8c650176234c12583a50eb901f600980a70e9a0b1c29e853f0362290c19780d9235a0272039cf8f0c5a05fc13f82dc80471bb400080310f1a0a94067800300a2091403584a301a210c43c3872f051a014c08e839d0ebe19fc21b401f80021c8c3c680cf0046014c00f822106c9007e39180010f1a033c0118053003e00c400884df044201cc3a6856919ee1c4c0fb809c803f000401880110e46000c2e187870f1a033c011805303c60e74110807d033e0ee41b28313003e075c2048231024a036200fc0cf000200c4008872300a203ac328806f004601cc0294011803e004463281a480571b14364811518c900560008031072602744a38125002a210442140238df213742d580010062000c02881db19de1ce47ee81931b7a08ca000c127015203bc01180cf00021be42a480e300560d9c2d284dd00a2048c09985c103b2394490c938b09c6221c444805302e60ef4074822d036e0804131819d051e0a34122887b0e6a120c0cd40e98002008c067938b02e600ac0718129039d02a6000802323fe033a015c023019e00042a38f2b01de00ac08380b300de008c06780010df216942768051049602a4029813b087203a434940a9820e02cc037802b0046033c00084ed202e37640b984848057041c059806f0046033c00086f90a8e3cac07184ed0c9e03bc7b9824b055a0c1462d81bf010e02a402990170e5e05cc065802b05b902a611083650151041e01180cf00021be42a38f2b01c613b4028833b1ca244ac445805310fe06fc09d873101de193c328810700dd04ee38f872124720a32083c24b1ee6152c182805f038a025463d822d02fe080c05540b1812a073a011c78101c60004083833b004639444448e7b074e17cc3a2822103fa12342908365044e10e4270806f016608b405881970282036c0dc8027035a0d042a281bd02760c5452182f70cfa340415b43418dda0d04982836703a10e9e19d805302ea00042d288b5024506f62be858f0ecd041e08380011ca2222473d81bc846f10e402940e381c6069a0f8c1ad074d0006000833a80bb01740374197876a039422540018b3e008c028854f112a221c444882b1e22232c0cb80cf0002014c12f90d3086a1ce47d1913718a61bb40b980cb0cfe03bc00d82b124f60db2000c0510001065e028819700a600060008a50832f048c7fc878102e9038e0da833b004608ac0e7833b1e62222478880230b3e01440cb805304be178c0f880cb046e092c07142378aa20b7433f8c5303d710b40674197867606d4011822b1e6222247888001078a05ec6d581eb046e065a1e2c33b00022f32093c051024d0cee0288132867312c412142a383ae036214cc04906750a5e232866c8513372419c8d4c83f71afc0fd41dd83ba05ac8a0418181b20604155820921490a06089815884d319b40708280844b089424f8268850705fc23882d2850302b404c808f0cd9073e03780b39b9201741e282811b8901766a6827500ba0f1414c86d10d96006c059851505ed02d6113820b21ae0e5416a86df064e07d2059c29900ba09d436884b9016a006c11386cb078a0bdc67b813f016602840d481850512073a02ec29700ba0f146ff427f8176319202ec3c505060174659827f19750a0e13a82990596010471382890dae0c7402d85b90aba15848fa8477037208fc255856a80bb0a6416580411a261884014828300ba0f1c08d86d70639017614c82750b7201741514283853201041658283063a046c14c8d13078e0f2613a8034878f06140d481ce854745444234297852e3722097c299025e0f1c15180f6878f0a6413a8b3a825f0a6409786d302fd04be13a829905c2190464c812f01ef03dc0ad41098daa042214cc2991b910f166e483c5052f0a5c6a643c585460a6614c8dd886d71b741bc805284c7098c1b5837a877f0ccc1ddc3f90db10ece1fc8826875f010c1be415785aa055a109c10f04260e8c82443ad80be02821d5c83f0a8202841ad43a9821e056a046c081011a06ac0878300874f07942a043a58cfe05fa109c3a3021e084a1d0c1b702b50e7e131849887370d2401381e521650486090939c8143048405043998242136a04ec1210139047e090811e87270484484422d824208b206ac12101a9057609083ba815b0574056415982b202b20adc15b01590dae1b580ac860f0c1c0564099813202b2042c085015906de0db80ac81cb0394056439189a202b21c5c4c50159053e0a780ac82830504056438989b202b20a6c14d0159023e04780ac8227044c056410f821e02b210fc21f0159020e04180ac827f04fc056410b821602b2081c1030159036e06d80ac81c30384056414b829602b2040c0810159085e10b80ac811b02340564145828a02b20f6c04b03e9016637081ec8027004c02c42078af6081a050c3f501410dfe1fa83de86fb0fd41ed40d9885603621bdc42501b10dde20a80d886eb105c06c4373879603621b7c3cf01b10dae25f80d886bf106406c435b881e03621abc40d01b10cde32e80d88133026406c432f8caa0362184c3cd01b10a2621080d8850b107406c4283883e0362130c41b01b1021604280d88113) (ReplayFast.packedGroup 6 0x40b40338026826708fc91d888910c204cc12e81a6826708740ea859b1cdd04ae02e812b00920b4a095c11d02fd03e607c81fe801b003408e805d0252036c16e4129823a0312093c04d023a049c062c05d03420312093c05d024e184c0a68304824f013408e812380ba0b7208ec625052d03ae02e8031071203141db86d30cda012402182d300d20b8406940c585ba05fc024827e816b079c15c4089847e0524066408583ca022c1368180810715042ca83710efa03aa03ec09b00db1b1407240618b92160c11680e508f1017600f824b0209016603e810f01b612540ad8085004d013e11580b2806f03340f68174800f001c178824b039d0056938833d2041001e11c8059006e022414281b706ea00c4125801505a20e5c316804f00e600a400381a907561b64321862d0472082c3bc81f5177a3efa00ac059006e06dc1ba8031023a18b40278073049600a4003823907f20ecc23c87df087a10fc00a899303520cf41d58fbf052100de08e862d009e0dfc7dd86ed0496063c72c803100b201b401b80530052001c1de806f019e194403080e5010602d402e843f07f20e4423c40b58ca2154c03687b907c6101c42b888b13e608fa041c5530e3e430c3988217117223044618ea310b23d2420389f30a3e04cc79682ec80c301bc316804f0ca2154c0398029000e028441f805b00c21c7c39888c1118621647a4850320ee0a54121405980620162031c77702a9016608e862d009e01cc014800704720fe402c808306fe048c0318397004e031400d408380b2013c1fc862d00e600a40038239066602d4365808301b2006c29e81e501ca1f740e98203045902d619980590496013c1fc811d005218b40038239077e0cbc09387df05960cfc05a8e8a824f00a4316800704721f742ca801b013610f41728323020f0d547df4059809e18b40398239020e04a41bf8059077e0cbc1054059809e0fe41998827059618b4039803704721dd43658675024e0a8c02c8327072904a60c781cb03a206ac11641278b26013c1fc811d0c5a01cc01b8029000e08e433a87750b764a6c3a889931f761b941bf833303e20e5c41340838596020a08ec57f08c611bc23685af0b6616dc08e801b0d9247d436c82e910850476316804f06fe08e40db801b01360ba40fa82e50efe12a416a405d8c5a013c03983c7023900de02e85f307f200dc08e80df057e006a08ec62d009e01cc11c8027035a074c00a8f9f06fd00de018824b024e00dc116407181aa02ca02ec11d024e092c02e806f09be05746a68071034d0176125812700da047401884df19260172093c0e507f2112a091c04f0c5a01cc0d68e6a823b1d2c3a2803103e9041e07283910765041654a80cc81db0b9481740eb8dca122a000c001044903a600082cc81c7000415040d180022b52066c00104d5030e0008b0a8177000458740a787321b5c1a74093818e19c400d408f849e0b72046c62101f1020e174809a810308b46eb4077894e0ce2039c3670aba0dfa035c3b10a81014606a8288803f000412980010499002e03a86511add0006005812b0001002e000803100150056049801e8017023400580010006005201ac161028d0056028806b27460912007c24b090a31ec15782dd02fe02ec12d400b8016003c00a836100de0cdc0a340158016003c04c836100dd003e000807704460d0a005c001001609d403b82230069002e037824b00e6000403b800b0296020c04781a505ba0b4c15d800f04960b4c15882dd0cfe14240748081019d003e2ac85ad1f1e0b643368c9c801701bc12580730002030c071800b01b6038498980d0801700042d684e504960ab403980cd08fe00542e181a505a6142406382bb01a2002c007832d03d21654053805881c719fc12580e305a6142415881eb01d3014400a825f00a601cc220800100ee088c39c875d1192234441587e110ee0db480d830b02e60d1c39186ed260a01aa071c3e10271030e037824b00e6000403b8223002a0c94028843905ba05fc113805304be032c0a780db01c20ac4068837d0102033c3978739226e038c06187d9032a0bfc415815f1032185c1b640e38496099439740d181a219b464e910105b103462d685590e22198494b832c819b0a7400180008153080402940a78f0e0002046c015055101de0008389010201dc046815b00023a940e7824b055e0334242408d80ee020406780730162032c0008ea50e4607cc0bd808d00023a941d78003014d01de0568077011b02640e74077815a01b40ac80f5050201cc0008ea5002a01dc05880011d4a01440468c0b04ce127c6eb408d80a20234053830f20ad029e028823313a6064a046c2491bc209da040c78d000101de1d7837d01c202b200ac01500ee020405480e1014e000410f82270692043c180815b0106023401a40a98002005410f808100f9029e000821f0206036c0ac4081802a0e240004077800200541c48015010201dc0fe80ce8103000410f8ea500a20904087815b011a1c8a03bc0150002087c03b810f244501de00a8001043e0ea433f8385046a0054000821f00ee01f6087815880ef00543a98001043e3a940008015043e04fc24a82cf05a2038406d83b700ee009c11d92cd02c501de040810480e700c4000402b895e014a011c3490d3e0b0c045839a803f022401340158002014400a821b00ee))) (q (q (ReplayFast.packedGroup 6 0x362011c00900421b641fc802301d63b24336820900ba0ab411d82b709d200742a0835b0d1d008e00480eb1d9219b4104805d055a08ec15b84e9003a09d429c853f266d008600e8275001203ac02e82ad0042008c01d91eb1d9219b4272804900ae08ec15b808300b214e4188405989ca09d46348e8a80af0d5c1af805d055a31b4368822702fe0adc10582bb00ae150414886df1aba1d9a02bcc6d0a7e0f240f880568093008c00480eb007619b4197403b8042007413a800901d6017401d88470c8227041fc82dd01ca00fe03b93b08077017414182190046008400e800901d60ab41af828506ae00ec19782b707f20b74072846108de082c038833f007e172463682e1012d00fe2a0859505221b7c7fe403b89d20cbc15b402380ba00fa010c03100420024075805d065e1b44117866c8043007413a805d26660a2a00ec01d00de0174156802105ea0bec011803b054d00fe02486d105b900965248025021608b463282888077010c8fa811b030e140404f402380de007401082f50576115417d86db001203ac02e82ad0db2043403482cf0086016c0fe83f9125e19b4104835b02c20264011803b0a6e0a442d685db0006057410180930e0e165201dc023021a0e3408f800303e9008e16a864d0249008601d801d001201740378021007e008c14180e505ca1b12011c021007e012402e8069001203ac02c40218b920024075805d055a010c03684e500c247ac01080230cda02140d282d3063608241ad839f05760e3406382910692009c2d6806a80c3139402185c9001203ac02e82ad0506086465382bb069201f40309151201e0adc1c680838dbe1b9c195407d80120eea036c0430b920024075805d055a04cc8fa837f1d9208f415d86d9021a09841ad808b08da117c1da8349004e01ae0ef80828077007400480eb00ba00ec09982e500de01ac02191f506fe3b2436c8161013211c40ae831c80d7017409982e5001201a401f806d252100fe004805d05ba00fc169403b803a002402e806f007601ac14182e500f901ae02e803b00d2002407580a505ca01ac04d40a580d203ac169806b8092016201fc2cf05ca026a01dc00901d60174021803f05ba0b4c172806b0cda00ec0b0815d021101ae02e803f00c70fe416e403f801203ac02e82ad00460a0c238846104420b9436c8497007e018627c84fb027900fe1b98219008613940aa80e50b8e0b5441f8397024206a48a8806a8047010c00480eb0cda36d404c827f05ed007600480eb00ba0ab411d8023009a00fc16f813305a60a0c272866d0412018467b802106b601bc0b0809902ba3194752801d052206cc093406180ba0024026803f004601bc175800900ba013416f82ad04de09b400480eb00ba0a0c336839f02661394169823b00c202e406d80bd012e170c2d684470626018a04bc22d01ed0186075823b056e04cc169817f004e01841eb853d0a76025c05283190169029615b805302aa0b24052858102de334c47082e701de033c3c39161047d029615b8171062e007a04bc16b02d2140415c8f5b02a9018614180598cda0cda026c04900860b4c170809a807f008c071823b001203ac02e82ad00de09bc13682b709d204ac0268059057608841678027007e059c0b480970fba11bc29385c30a6e14d40308cc4812f3b2419a82d901dd0166075823b056e0a0c17c80b7019231940a0836b014a0c5c0ee80ee809b0174156823b04de0adc274826d05ba0b4c15d8221007e1994642804d066a03ba026c02905ae0d2a01fc13d014a00fc0f7403b8132025a011c0e304760024075805d055a01bc137826d056e008c16f813305a60a0c01d80db00b21b84026405985d60b7c169804901d60a0c336839f026608ec13782b709d2172407c811c809b08ec13782b70dd20caa01dc0490cda0174156823b056e0024632802700b2085c01d82d9056500ee81083170565008e00480eb00ba0ab411d826f056e04fc02686e30046012402180dc804709b411d805d004e04ec810803b0045013609f826f001203ac02e82ad04760adc09584df025201340218c850279013602e800901d60ab411d826f056e04ac094813f04da0134011813b0092037616982e101ba025a09dc23b071e080c09d413f822a0aec17c413b84760e1c08782e118ca0b4a011c23b00ba0a0c1b782bb05c2008a026c4df001203ac02e813d009a321433682bb050504ae02e86e90dc204a6162819881c708ec00480eb00ba0ab41c2812900de09bc09280e3058e137a094c12904de01ba094c38504760024075805d055a0adc092806f04da0ad41108379058e0c6414c82d2824b0b542d840eb8c4a187c36c400981d60494004411d8092319405c844681f313f427f813c801303ac1bb837500ba04ac1028008818b060c10686e70641002602e812b057a0474075837706ea04a4155800901f208f40ab4009825603ac1ba837700ba04a415582df044204740628009059e0372094c12900dd04ce0bf83e105a504ae02e86d502fd04a602e80eb06ea0ddc34741279986150208ec30701d7017400680eb00cf053c03340f9876e0312075c05d02520124033c6d505b9003602e81a1025601740068049008603e2006c12b001a049c075805d023a03141be84e51fda047411e849d077a0e2c16e80cb0286053403482df05fa04cc2ae81cd218a) (ReplayFast.packedGroup 6 0x54020804f05f9005600082dd0d8e084a006c001001a005419b81ce802b000402e80b31b9235346ec8dc1115a1f6a006c001003202cc037800d0036017400a8068803700640008dd4801b00046ea8005001a187c05680e10cd90056000800d002a0bbc0ad401980020ef400c864f0651006600080191bae1b5c6ec401980020ff46a64015800a03ac1344003802a08fc00180cd00021e3402580cf07ee043c16d4003800a0054000801f02f202ec1c4878d00063a940ac80cf0032030c06584d50036073a00fc015019a012c11f401b80020c1c04c815a802b00140dc8001002a0e2c00d815b0166375c03784ab0131006e0898015853a001c250859b0002006c07a8015060e06dc05680cb0ba20054250859b110e22244338861206e39bc1f183bd0085006e0668001003e300c4438f3300360aa40d58059242205d200dc001003e006c06684a11806221c44488610b360094737843108ba008c0a683e510ce122433183c3078200540da80fd07ee0004059868111521e9c3d6881f00f20c0c6a540258002032c011c0b102a5006e2a681590196006a00fc001060e0e8200dcc031116215c4448861110e219c255859b086200545ef845d01ea1a9c33f815b122a1b6200ac34506a10006066801f000200540548036802b007c00081fd046e2a52005c23f0096070c0ba400180161b2c00e80010446087c3c380150446012c79f400b80160174011801b00d21b1c03d402380ba019a00dc01d0319005e0d280648003000419b81048003002c09c800b0046036c0708141003e000400b8025004e085c0e0806f0282002c014801b19c100a600292cd048e09e2013c1350455009600b8227003e002c012822b06920b0c16f80f319fd00963208017030a06a4012884704961434424836903750096320865b04e50006113800b0046036c0708141003e009c012800104da00a442340018016008c0a080e101b6089c012814f03f6000400f40298bda095c30e8062800300140e0806f108e095c9d8835d0001009635d863f0c8218f401282f68047008c0914025800a0094013813101f648fc1c6822a8047002c09c402181de1e04044401582a20a34900817680271af4035872500c1002e0828095000f17bc06640058062001c0fa86bd001600141dd400b820a004c0188023066e002c5d38076801700c4011801501aa08fc19b8007019e002c3279161237203bc444888b119621fc42b802113720342010c55d126d005619b8031000a008c6eb84b1047d004e00380cf0062001400980228017001c00280230062002c0678013810208b4059806f066e12c4074400b837e00c4003804d00160b2c02d81f4801700c4365801307f2001c0bf80490015004e00286210c3a186c30f8187027a01fc23b80450025002e0fa829100ad001e00283b5003e00e4005800706b20054083822905e5005601880050046195c320832f138200fc037400780161e040188005076a048c06f801f0ae200a42db8039000e092c16581a3040e11cc03f8117037a1b2c1aa880f007610243208021004e006c08c82f6801700141da801f0db2002c12580a2801700141da86d9006200e400f802300de4b6c35a86bb020e0bcc03f825706ca0c24171807704f90016002800b00dd00160188005003d002648880cc800b0ccc0048023000a005436b80d50651005600a8023000a039c12583330242017c01640058496015400a846b044e01cc23480e70012008c0b28005045a01d404381c504060444055809080eb092c03e4005849601f400a80df01ce01cc23582270496015403a80cf000a021c39c8027026e1bb47c280e880fb1b5c1574075863e0e3c078830d05be14a4043923e80e71b5c00a846b003e092c1ac80390012316c1aa862f070501b61b180c480a70d8c1284005800a014a035c12d00a5004e009805280c70d8c8f34061a016014a02dd36500a501668ab805280af3d64029405183c6014a010c38100a5006e1b181548017006c36b802300160cca00dc3330036005413a80e700460eb436b85f6803709d400d801501ce008c1658333075a1b3c17b401b802a039c011805b01420cca00ac023002a0f9c0288333011a023c037807505ba006c12c82e100420302028c01507ce0b7400a824f00de096431080230666034c1d68286802b005401180510512015c02d80230daa12dc00d82bb023d015e00a80231b32116c6e4405180c6069400a80310012008c1fc8a4f00360aec02b804100a203b40694057863e035a00ac0310dae0fe400d82bb0952069416e80091026008c11680571f7e007c243835504960054680828700dd015e0188023045a015c1d1829e80af002425481a50d9e0fe44098255053d013e02d814502064624013404d87f2048a024c2c100a5008e1fc802280870d9c0db837a807701bc19e80151326013a011c0e50245008602d80a0803b002402e801d0042008c021804d04f5008e010801d00ba1a3c02e801d0042008c1438cdf04e209d400480eb0076098403985b88077002401080eb003a09d401185f500ba0a1c01d864904e2192c2fc854100ae0b4c024802701b602743dc812e80af0174219804982ce05b40fc403b80ba13ac27284330265008e010801d00ba17dc00480eb00421b6400e827507f207f4764866d041200ec01185c30b8e07d201dc53b1932)) (q (ReplayFast.packedGroup 3 0x141d187870002004435e800d000614f429f81ab035e015c3bf807101aa1d1c3a4806f18c208449d0802f06d646b41708017007a02ba006c005074603fc3c3800100221af42c9805103c2077c3bf852b0a761c94393801d002e05f4632803d008e011405382ad00da1b6430e82b6800700ac002800100220e8c3c3829b0006062c0194003800a00043c0878701fe0e8c107829b0006085408a8119002207446da81050496014c27a82ad013e0cc2001c0050392071c1b3855d00ee0e6400781011ad900060668001000600343c08911019d003600183a3000a003400080151b6a00f46f482fc802b00340018001034a) (q (ReplayFast.packedGroup 1 0x222473d824b001202fc0688e59031e033c1a686ed1269002619b8034800700043c080cf0f0e000c11680088007001400187870002004401080128007) (ReplayFast.packedGroup 0 0x19a002c002835d00de0d4c07780010006001c0dc8175231a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30470 : (runProg 6 (evenMask 217) (s30470,get4 s30470 0) p30470).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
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
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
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
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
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
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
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
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 39] [40] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6273 := (m.poolC false [15, 51] [40] 0 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6573 := (m.poolC false [29, 33] [40] 0 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  intro h16 h22 h27 h28 h30 h60 h64 h78 h87 h88 h91 h94 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u92 := (R u28 Z1413 28)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s30470 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3501,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z749 u16 16),(R (R Z4847 u27 27) u91 91),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1856,(R (R Z5671 u27 27) u91 91),Z1856,Z1856⟩,⟨(R u113 Z2519 113),Z7474,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z172,Z3735,Z172,Z172⟩,⟨Z995,Z5041,Z995,Z995⟩,⟨Z2006,Z6018,Z2006,Z2006⟩,(R (R Z2756 u22 22) u56 56)⟩,⟨⟨(R Z323 u23 23),Z4082,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R (R (R Z1223 u22 22) u23 23) u56 56),(R Z5172 u78 78),(R (R (R Z1223 u22 22) u23 23) u56 56),(R (R (R Z1223 u22 22) u23 23) u56 56)⟩,⟨Z2201,(R Z6472 u88 88),Z2201,Z2201⟩,Z2963⟩,⟨⟨Z480,(R (R Z4496 u27 27) u91 91),Z480,Z480⟩,⟨(R Z1517 u94 94),Z5382,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2317 109),(R (R (R Z6923 u16 16) u30 30) u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u128 (R u120 Z3292 120) 128)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3553,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z820,(R Z4915 u78 78),Z820,Z820⟩,⟨Z1883,(R (R Z5700 u27 27) u91 91),Z1883,Z1883⟩,⟨(R u113 Z2552 113),(R Z7673 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z190,Z3799,Z190,Z190⟩,⟨Z1019,(R Z5072 u78 78),Z1019,Z1019⟩,⟨Z2051,Z6162,Z2051,Z2051⟩,Z2779⟩,⟨⟨Z353,(R Z4184 u78 78),Z353,Z353⟩,⟨Z1305,(R Z5214 u22 22),Z1305,Z1305⟩,⟨(R u43 Z2224 43),(R (R Z6586 u30 30) u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u60 (R u43 Z3005 43) 60)⟩,⟨⟨(R u43 Z521 43),Z4592,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1614,(R (R (R Z5452 u22 22) u27 27) u91 91),Z1614,Z1614⟩,⟨(R u45 Z2334 45),(R (R (R Z7109 u30 30) u88 88) u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3614,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z883,(R (R (R Z4954 u22 22) u27 27) u91 91),Z883,Z883⟩,⟨(R u109 Z1930 109),Z5763,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2605 113),(R (R Z7791 u30 30) u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3862,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1077,(R Z5120 u78 78),Z1077,Z1077⟩,⟨(R u120 Z2083 120),(R (R (R Z6258 u16 16) u30 30) u94 94),(R u120 Z2083 120),(R u120 Z2083 120)⟩,(R u87 Z2831 87)⟩,⟨⟨Z381,(R (R (R Z4321 u22 22) u27 27) u91 91),Z381,Z381⟩,⟨Z1353,Z5268,Z1353,Z1353⟩,⟨(R u107 Z2241 107),(R Z6732 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u109 Z3137 109)⟩,⟨⟨Z593,Z4745,Z593,Z593⟩,⟨Z1743,Z5603,Z1743,Z1743⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R (R Z7298 u16 16) u30 30) u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3672,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z934,(R (R Z5000 u27 27) u91 91),Z934,Z934⟩,⟨Z1976,Z5862,Z1976,Z1976⟩,Z2681⟩,⟨⟨Z285,Z3886,Z285,Z285⟩,⟨(R u87 Z1186 87),(R Z5140 u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6356 u88 88),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u1 Z408 1),(R (R Z4470 u27 27) u91 91),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u60 (R u28 Z1433 28) 60),(R (R Z5356 u27 27) u91 91),(R u60 (R u28 Z1433 28) 60),(R u60 (R u28 Z1433 28) 60)⟩,⟨(R u107 Z2275 107),Z6801,(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R u109 Z659 109),(R (R Z4787 u27 27) u91 91),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1782,Z5646,Z1782,Z1782⟩,⟨(R u49 Z2492 49),(R Z7384 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3517,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z755,Z4867,Z755,Z755⟩,⟨Z1862,(R (R Z5679 u27 27) u91 91),Z1862,Z1862⟩,⟨(R u49 Z2523 49),(R (R Z7533 u30 30) u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z176,Z3759,Z176,Z176⟩,⟨Z999,Z5056,Z999,Z999⟩,⟨Z2017,Z6048,Z2017,Z2017⟩,(R u120 Z2762 120)⟩,⟨⟨Z331,Z4092,Z331,Z331⟩,⟨(R (R Z1227 u22 22) u56 56),(R Z5181 u78 78),(R (R Z1227 u22 22) u56 56),(R (R Z1227 u22 22) u56 56)⟩,⟨Z2205,Z6522,Z2205,Z2205⟩,Z2982⟩,⟨⟨Z495,(R (R Z4508 u27 27) u91 91),Z495,Z495⟩,⟨Z1576,Z5398,Z1576,Z1576⟩,⟨(R u109 Z2322 109),(R Z6974 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u128 (R u120 Z3299 120) 128)⟩⟩,⟨⟨⟨Z35,Z3560,Z35,Z35⟩,⟨(R Z825 u78 78),Z4924,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1887,Z5712,Z1887,Z1887⟩,⟨(R u113 Z2556 113),(R (R Z7769 u30 30) u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z194,Z3813,Z194,Z194⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z5079 u78 78),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z2058,Z6184,Z2058,Z2058⟩,Z2801⟩,⟨⟨Z359,(R (R Z4208 u27 27) u91 91),Z359,Z359⟩,⟨(R u28 Z1310 28),Z5238,(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨(R u107 Z2228 107),(R (R Z6594 u30 30) u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R (R Z3047 u91 91) u124 124)⟩,⟨⟨(R u107 Z542 107),Z4626,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u28 Z1630 28),(R Z5498 u22 22),(R u28 Z1630 28),(R u28 Z1630 28)⟩,⟨(R u45 Z2338 45),(R (R Z7141 u30 30) u94 94),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3620,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z907,Z4981,Z907,Z907⟩,⟨Z1943,Z5769,Z1943,Z1943⟩,(R u113 Z2616 113)⟩,⟨⟨Z244,Z3873,Z244,Z244⟩,⟨Z1093,(R Z5126 u78 78),Z1093,Z1093⟩,⟨(R u120 Z2087 120),(R Z6269 u16 16),(R u120 Z2087 120),(R u120 Z2087 120)⟩,(R u120 Z2869 120)⟩,⟨⟨Z388,(R Z4348 u22 22),Z388,Z388⟩,⟨(R Z1357 u92 92),Z5272,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z6764 u16 16),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,(R u109 Z3145 109)⟩,⟨⟨Z609,(R Z4755 u78 78),Z609,Z609⟩,⟨Z1756,Z5609,Z1756,Z1756⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R (R Z7334 u16 16) u30 30) u88 88) u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3682,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z959 u23 23),Z5010,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1984,Z5972,Z1984,Z1984⟩,(R u49 Z2693 49)⟩,⟨⟨(R Z294 u78 78),(R (R Z4004 u27 27) u91 91),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u87 Z1190 87),(R Z5148 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6380,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u65 Z437 65),(R (R Z4474 u27 27) u91 91),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1489 u30 30),(R (R Z5362 u27 27) u91 91),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2300 45),(R (R Z6848 u30 30) u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3211⟩,⟨⟨(R Z665 u78 78),(R Z4811 u22 22),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u107 Z1815 107),(R (R Z5655 u27 27) u91 91),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2506 113),Z7405,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3524,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z774,(R Z4905 u78 78),Z774,Z774⟩,⟨Z1870,(R (R Z5686 u27 27) u91 91),Z1870,Z1870⟩,⟨(R u49 Z2528 49),Z7552,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z181,Z3763,Z181,Z181⟩,⟨(R u28 Z1003 28),(R Z5062 u78 78),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z2041,Z6084,Z2041,Z2041⟩,Z2770⟩,⟨⟨Z335,Z4117,Z335,Z335⟩,⟨(R Z1278 u27 27),(R Z5192 u78 78),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u43 Z2214 43),(R (R Z6574 u30 30) u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2992⟩,⟨⟨Z505,(R (R Z4512 u27 27) u91 91),Z505,Z505⟩,⟨(R (R Z1594 u23 23) u27 27),(R Z5442 u22 22),(R (R Z1594 u23 23) u27 27),(R (R Z1594 u23 23) u27 27)⟩,⟨(R u109 Z2326 109),(R (R Z7005 u30 30) u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u128 (R u120 Z3310 120) 128)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3596,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4935,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u45 Z1892 45),Z5742,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2575,(R (R Z7774 u30 30) u94 94),Z2575,Z2575⟩⟩,⟨⟨(R u1 Z206 1),Z3823,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1042,(R Z5083 u78 78),Z1042,Z1042⟩,⟨Z2067,Z6220,Z2067,Z2067⟩,(R (R Z2811 u23 23) u56 56)⟩,⟨⟨Z366,Z4269,Z366,Z366⟩,⟨Z1317,(R (R Z5252 u27 27) u91 91),Z1317,Z1317⟩,⟨(R u107 Z2233 107),Z6684,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R u107 Z556 107),Z4688,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1678,(R (R Z5590 u27 27) u91 91),Z1678,Z1678⟩,⟨(R u109 Z2358 109),(R (R (R Z7229 u30 30) u88 88) u94 94),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3372⟩⟩,⟨⟨⟨Z87,Z3639,Z87,Z87⟩,⟨Z923,Z4990,Z923,Z923⟩,⟨Z1955,Z5778,Z1955,Z1955⟩,(R u60 Z2648 60)⟩,⟨⟨Z262,Z3878,Z262,Z262⟩,⟨Z1140,(R (R (R Z5130 u27 27) u78 78) u91 91),Z1140,Z1140⟩,⟨(R u120 Z2091 120),(R Z6278 u16 16),(R u120 Z2091 120),(R u120 Z2091 120)⟩,(R u128 (R u120 Z2877 120) 128)⟩,⟨⟨Z397,(R (R Z4423 u27 27) u91 91),Z397,Z397⟩,⟨(R u28 Z1425 28),Z5312,(R u28 Z1425 28),(R u28 Z1425 28)⟩,⟨(R u43 Z2249 43),(R Z6773 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3153⟩,⟨⟨(R Z615 u92 92),(R Z4761 u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1771,Z5616,Z1771,Z1771⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z7344 u16 16) u30 30) u94 94),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3428⟩⟩,⟨⟨⟨Z158,Z3708,Z158,Z158⟩,⟨(R u87 Z981 87),Z5014,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1988,(R Z5984 u88 88),Z1988,Z1988⟩,(R u113 Z2713 113)⟩,⟨⟨(R Z298 u78 78),Z4044,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u87 Z1194 87),(R Z5155 u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2175,Z6424,Z2175,Z2175⟩,(R u60 Z2949 60)⟩,⟨⟨Z455,(R (R Z4484 u27 27) u91 91),Z455,Z455⟩,⟨Z1506,Z5371,Z1506,Z1506⟩,⟨(R u45 Z2309 45),(R (R Z6852 u30 30) u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3236 u64 64)⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4836,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u107 Z1828 107),(R (R Z5661 u27 27) u91 91),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2510 113),(R Z7429 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3547,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z809,(R Z4911 u78 78),Z809,Z809⟩,⟨Z1877,(R (R Z5692 u27 27) u91 91),Z1877,Z1877⟩,⟨(R u49 Z2532 49),(R (R (R Z7654 u30 30) u88 88) u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z186,Z3773,Z186,Z186⟩,⟨(R u28 Z1007 28),(R Z5066 u78 78),(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨Z2047,(R Z6124 u88 88),Z2047,Z2047⟩,(R u120 Z2774 120)⟩,⟨⟨(R u87 Z343 87),(R (R (R Z4142 u27 27) u78 78) u91 91),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1299,Z5203,Z1299,Z1299⟩,⟨(R u43 Z2219 43),(R (R Z6580 u30 30) u94 94),(R u43 Z2219 43),(R u43 Z2219 43)⟩,(R Z2996 u124 124)⟩,⟨⟨(R Z510 u78 78),Z4562,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u87 Z1606 87),(R (R (R Z5446 u22 22) u27 27) u91 91),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2330 45),(R (R (R Z7059 u16 16) u30 30) u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3610,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4942,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1913,Z5755,Z1913,Z1913⟩,⟨(R u49 Z2588 49),(R (R Z7782 u30 30) u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3858,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1070 87),(R Z5116 u78 78),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2079,(R (R Z6245 u16 16) u88 88),Z2079,Z2079⟩,(R u120 Z2819 120)⟩,⟨⟨(R Z377 u16 16),Z4309,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1327,Z5258,Z1327,Z1327⟩,⟨(R u107 Z2237 107),(R Z6715 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u28 Z573 28),(R Z4733 u78 78),(R u28 Z573 28),(R u28 Z573 28)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5596 u27 27) u91 91),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2382,(R (R Z7259 u30 30) u94 94),Z2382,Z2382⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3656,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z928,(R (R Z4994 u27 27) u91 91),Z928,Z928⟩,⟨Z1964,Z5816,Z1964,Z1964⟩,(R u120 Z2666 120)⟩,⟨⟨(R Z273 u22 22),Z3882,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R (R Z1145 u88 88) u94 94),(R (R (R Z5136 u27 27) u78 78) u91 91),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R u120 Z2095 120),Z6306,(R u120 Z2095 120),(R u120 Z2095 120)⟩,(R u120 (R Z2889 u88 88) 120)⟩,⟨⟨(R Z403 u88 88),Z4440,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u60 (R u28 Z1429 28) 60),(R (R Z5352 u27 27) u91 91),(R u60 (R u28 Z1429 28) 60),(R u60 (R u28 Z1429 28) 60)⟩,⟨(R u107 Z2269 107),(R (R Z6784 u30 30) u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u45 Z622 45),(R Z4769 u22 22),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1778,Z5637,Z1778,Z1778⟩,⟨(R u128 Z2481 128),(R (R (R Z7365 u16 16) u30 30) u94 94),(R u128 Z2481 128),(R u128 Z2481 128)⟩,Z3451⟩⟩,⟨⟨⟨Z162,Z3715,Z162,Z162⟩,⟨(R u28 Z991 28),Z5020,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1993,Z6005,Z1993,Z1993⟩,(R u113 Z2725 113)⟩,⟨⟨Z309,(R Z4064 u22 22),Z309,Z309⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z5164 u78 78),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2195,(R (R (R Z6457 u30 30) u88 88) u94 94),Z2195,Z2195⟩,(R u60 Z2958 60)⟩,⟨⟨Z471,(R (R Z4492 u27 27) u91 91),Z471,Z471⟩,⟨(R Z1513 u94 94),Z5376,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2313 109),(R (R Z6892 u30 30) u94 94),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u128 Z3242 128)⟩,⟨⟨Z736,(R (R Z4841 u27 27) u91 91),Z736,Z736⟩,⟨Z1841,(R (R Z5665 u27 27) u91 91),Z1841,Z1841⟩,⟨(R u113 Z2514 113),(R (R Z7455 u30 30) u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3503,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z751,(R (R Z4848 u27 27) u91 91),Z751,Z751⟩,⟨Z1858,(R (R Z5674 u27 27) u91 91),Z1858,Z1858⟩,⟨(R u113 Z2520 113),(R (R (R Z7503 u30 30) u88 88) u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z173,Z3739,Z173,Z173⟩,⟨Z996,Z5042,Z996,Z996⟩,⟨Z2008,Z6024,Z2008,Z2008⟩,(R (R Z2757 u22 22) u56 56)⟩,⟨⟨Z328,Z4084,Z328,Z328⟩,⟨(R (R (R Z1224 u22 22) u23 23) u56 56),(R Z5173 u78 78),(R (R (R Z1224 u22 22) u23 23) u56 56),(R (R (R Z1224 u22 22) u23 23) u56 56)⟩,⟨Z2202,(R Z6476 u88 88),Z2202,Z2202⟩,Z2965⟩,⟨⟨Z483,(R (R Z4505 u27 27) u91 91),Z483,Z483⟩,⟨Z1518,Z5389,Z1518,Z1518⟩,⟨(R u109 Z2319 109),(R Z6924 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u128 Z3293 128)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3555,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z821,(R Z4916 u78 78),Z821,Z821⟩,⟨Z1884,(R (R Z5701 u27 27) u91 91),Z1884,Z1884⟩,⟨(R u113 Z2553 113),(R (R Z7697 u30 30) u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z191,Z3800,Z191,Z191⟩,⟨Z1025,(R Z5075 u78 78),Z1025,Z1025⟩,⟨Z2053,(R Z6170 u16 16),Z2053,Z2053⟩,Z2780⟩,⟨⟨Z354,(R Z4186 u78 78),Z354,Z354⟩,⟨(R Z1306 u91 91),(R Z5215 u22 22),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u43 Z2225 43),(R (R Z6588 u30 30) u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u43 Z3011 43)⟩,⟨⟨(R u43 Z525 43),Z4596,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u87 Z1618 87),(R (R (R Z5453 u22 22) u27 27) u91 91),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 Z2335 45),(R Z7110 u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3615,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z904 u22 22),(R Z4960 u22 22),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u109 Z1931 109),Z5766,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2612 113),(R (R Z7792 u30 30) u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3863,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1082 87),(R Z5121 u78 78),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2084,(R (R (R Z6260 u16 16) u30 30) u94 94),Z2084,Z2084⟩,(R u87 Z2833 87)⟩,⟨⟨Z383,(R (R (R Z4323 u22 22) u27 27) u91 91),Z383,Z383⟩,⟨(R (R Z1354 u92 92) u94 94),Z5269,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨Z2242,(R Z6736 u88 88),Z2242,Z2242⟩,(R u109 Z3139 109)⟩,⟨⟨Z596,Z4750,Z596,Z596⟩,⟨Z1744,Z5606,Z1744,Z1744⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7302 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3675,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z936,(R (R Z5001 u27 27) u91 91),Z936,Z936⟩,⟨Z1980,Z5962,Z1980,Z1980⟩,(R u49 Z2682 49)⟩,⟨⟨Z286,Z3942,Z286,Z286⟩,⟨(R u87 Z1187 87),(R Z5142 u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6358,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u1 Z414 1),(R (R Z4471 u27 27) u91 91),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1466,(R (R Z5357 u27 27) u91 91),Z1466,Z1466⟩,⟨(R u107 Z2277 107),(R (R (R Z6820 u30 30) u88 88) u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u128 Z3185 128)⟩,⟨⟨(R u109 Z660 109),Z4789,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1784,Z5652,Z1784,Z1784⟩,⟨(R u49 Z2495 49),(R Z7386 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3519,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z758,Z4868,Z758,Z758⟩,⟨Z1863,(R (R Z5681 u27 27) u91 91),Z1863,Z1863⟩,⟨(R u49 Z2525 49),(R (R Z7534 u30 30) u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z177,Z3760,Z177,Z177⟩,⟨(R u28 Z1000 28),(R Z5057 u78 78),(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z2018,(R (R Z6066 u30 30) u94 94),Z2018,Z2018⟩,(R u120 Z2763 120)⟩,⟨⟨(R u87 Z332 87),Z4100,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1254,(R Z5182 u78 78),Z1254,Z1254⟩,⟨Z2206,(R (R Z6570 u30 30) u94 94),Z2206,Z2206⟩,Z2989⟩,⟨⟨Z499,(R (R Z4509 u27 27) u91 91),Z499,Z499⟩,⟨Z1582,Z5402,Z1582,Z1582⟩,⟨(R u109 Z2323 109),(R Z6976 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u128 Z3300 128)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3589,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z826 u78 78),(R (R Z4925 u27 27) u91 91),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1888,Z5716,Z1888,Z1888⟩,⟨(R u113 Z2557 113),(R (R Z7770 u30 30) u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3816,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1038 u88 88),(R Z5080 u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2060,(R (R Z6198 u30 30) u94 94),Z2060,Z2060⟩,Z2804⟩,⟨⟨Z360,Z4214,Z360,Z360⟩,⟨(R u28 Z1311 28),(R (R Z5247 u27 27) u91 91),(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨(R u107 Z2229 107),Z6640,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u60 (R u28 Z3061 28) 60)⟩,⟨⟨(R u107 Z545 107),Z4628,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5587 u27 27) u91 91),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2339 45),(R (R (R Z7179 u16 16) u30 30) u94 94),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3632,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z920,Z4983,Z920,Z920⟩,⟨Z1949,Z5772,Z1949,Z1949⟩,(R u113 Z2617 113)⟩,⟨⟨Z247,Z3874,Z247,Z247⟩,⟨Z1127,(R (R (R Z5127 u27 27) u78 78) u91 91),Z1127,Z1127⟩,⟨Z2088,(R Z6270 u16 16),Z2088,Z2088⟩,(R u128 (R u120 Z2871 120) 128)⟩,⟨⟨Z390,(R Z4366 u22 22),Z390,Z390⟩,⟨(R Z1358 u94 94),Z5275,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u43 Z2246 43),(R (R Z6767 u16 16) u88 88),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u109 Z3147 109)⟩,⟨⟨(R Z612 u92 92),(R (R (R Z4756 u27 27) u78 78) u91 91),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1768,Z5611,Z1768,Z1768⟩,⟨Z2435,(R (R Z7335 u16 16) u88 88),Z2435,Z2435⟩,Z3415⟩⟩,⟨⟨⟨Z139,Z3683,Z139,Z139⟩,⟨(R Z960 u27 27),Z5011,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1985,Z5974,Z1985,Z1985⟩,(R u49 Z2694 49)⟩,⟨⟨(R Z295 u78 78),Z4010,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u87 Z1191 87),(R Z5149 u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6382,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2942⟩,⟨⟨(R u65 Z440 65),(R (R Z4475 u27 27) u91 91),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1490 u30 30),Z5363,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2301 45),(R (R Z6849 u30 30) u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3232 u64 64)⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z4812 u22 22),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u107 Z1818 107),(R (R Z5656 u27 27) u91 91),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2507 113),Z7406,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3525,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z775,(R Z4908 u78 78),Z775,Z775⟩,⟨Z1873,(R (R Z5687 u27 27) u91 91),Z1873,Z1873⟩,⟨(R u49 Z2529 49),(R (R Z7601 u30 30) u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z182,Z3764,Z182,Z182⟩,⟨(R u28 Z1004 28),(R Z5063 u78 78),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z2043,Z6092,Z2043,Z2043⟩,(R u120 Z2771 120)⟩,⟨⟨(R u87 Z336 87),Z4119,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1286,(R (R Z5196 u27 27) u91 91),Z1286,Z1286⟩,⟨(R u43 Z2216 43),(R (R Z6576 u30 30) u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R Z2993 u124 124)⟩,⟨⟨(R Z506 u78 78),Z4536,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R Z1598 u23 23) u27 27),(R (R (R Z5443 u22 22) u27 27) u91 91),(R (R Z1598 u23 23) u27 27),(R (R Z1598 u23 23) u27 27)⟩,⟨(R u109 Z2327 109),Z7016,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u128 (R Z3313 u124 124) 128)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3606,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4936,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u45 Z1898 45),Z5752,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u49 Z2576 49),(R (R Z7776 u30 30) u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3825,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R Z1063 u22 22) u23 23),(R (R (R (R Z5090 u22 22) u27 27) u78 78) u91 91),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z2076,(R Z6238 u16 16),Z2076,Z2076⟩,(R u120 Z2815 120)⟩,⟨⟨Z369,Z4271,Z369,Z369⟩,⟨(R u28 Z1321 28),(R (R Z5253 u27 27) u91 91),(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u107 Z2234 107),Z6694,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3105⟩,⟨⟨(R Z559 u91 91),Z4692,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5591 u27 27) u91 91),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 Z2360 109),(R (R Z7239 u30 30) u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3373⟩⟩,⟨⟨⟨Z88,Z3652,Z88,Z88⟩,⟨Z924,(R (R Z4991 u27 27) u91 91),Z924,Z924⟩,⟨Z1956,Z5782,Z1956,Z1956⟩,(R Z2651 u56 56)⟩,⟨⟨(R Z270 u22 22),Z3879,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R (R Z1142 u88 88) u94 94),(R (R (R Z5131 u27 27) u78 78) u91 91),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R u120 Z2092 120),(R Z6284 u16 16),(R u120 Z2092 120),(R u120 Z2092 120)⟩,(R u120 Z2878 120)⟩,⟨⟨(R Z400 u88 88),(R (R Z4424 u27 27) u91 91),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u60 (R u28 Z1426 28) 60),(R (R (R Z5315 u22 22) u27 27) u91 91),(R u60 (R u28 Z1426 28) 60),(R u60 (R u28 Z1426 28) 60)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z6774 u16 16),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3158⟩,⟨⟨(R Z616 u92 92),(R Z4762 u78 78),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1772,Z5624,Z1772,Z1772⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z7362 u16 16) u30 30) u94 94),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3432⟩⟩,⟨⟨⟨Z159,Z3710,Z159,Z159⟩,⟨(R Z986 u91 91),Z5015,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1990,Z5986,Z1990,Z1990⟩,(R u113 Z2714 113)⟩,⟨⟨(R Z299 u78 78),Z4048,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z5156 u78 78),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2176,Z6428,Z2176,Z2176⟩,Z2952⟩,⟨⟨Z459,(R (R Z4488 u27 27) u91 91),Z459,Z459⟩,⟨Z1507,Z5372,Z1507,Z1507⟩,⟨(R u45 Z2310 45),Z6861,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u128 Z3238 128)⟩,⟨⟨(R Z696 u30 30),Z4837,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1833,(R (R Z5662 u27 27) u91 91),Z1833,Z1833⟩,⟨(R u113 Z2511 113),(R (R Z7435 u30 30) u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3548,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z810,(R Z4912 u78 78),Z810,Z810⟩,⟨Z1878,(R (R Z5693 u27 27) u91 91),Z1878,Z1878⟩,⟨(R u113 Z2549 113),(R (R (R Z7655 u30 30) u88 88) u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z187,Z3774,Z187,Z187⟩,⟨Z1008,(R Z5067 u78 78),Z1008,Z1008⟩,⟨Z2048,(R (R Z6134 u30 30) u94 94),Z2048,Z2048⟩,(R u120 Z2775 120)⟩,⟨⟨(R u87 Z345 87),(R (R (R Z4144 u27 27) u78 78) u91 91),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R Z1301 u91 91),Z5206,(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨(R u43 Z2221 43),(R (R Z6582 u30 30) u94 94),(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z2997⟩,⟨⟨(R Z511 u78 78),Z4566,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1608,(R (R (R Z5447 u22 22) u27 27) u91 91),Z1608,Z1608⟩,⟨(R u45 Z2331 45),(R Z7062 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3611,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4946,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u109 Z1918 109),Z5756,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2602 113),(R (R Z7783 u30 30) u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3859,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1071 87),(R Z5117 u78 78),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2080,(R (R Z6246 u16 16) u88 88),Z2080,Z2080⟩,(R u120 (R u87 Z2820 87) 120)⟩,⟨⟨(R Z378 u16 16),Z4311,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1341,Z5263,Z1341,Z1341⟩,⟨(R u107 Z2238 107),(R Z6719 u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u45 Z3117 45)⟩,⟨⟨(R u28 Z579 28),Z4735,(R u28 Z579 28),(R u28 Z579 28)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5597 u27 27) u91 91),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7261 u30 30) u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3658,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z930,(R (R Z4995 u27 27) u91 91),Z930,Z930⟩,⟨Z1965,Z5818,Z1965,Z1965⟩,(R u120 Z2667 120)⟩,⟨⟨Z276,Z3883,Z276,Z276⟩,⟨(R Z1146 u94 94),(R (R (R Z5137 u27 27) u78 78) u91 91),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2097,(R (R Z6314 u30 30) u94 94),Z2097,Z2097⟩,(R u49 Z2902 49)⟩,⟨⟨(R Z404 u88 88),Z4448,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u28 Z1430 28),(R (R Z5353 u27 27) u91 91),(R u28 Z1430 28),(R u28 Z1430 28)⟩,⟨(R u107 Z2270 107),Z6788,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u45 Z628 45),(R (R Z4772 u27 27) u91 91),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1779,Z5638,Z1779,Z1779⟩,⟨Z2483,(R (R (R Z7366 u16 16) u30 30) u94 94),Z2483,Z2483⟩,Z3452⟩⟩,⟨⟨⟨Z164,Z3716,Z164,Z164⟩,⟨Z992,Z5030,Z992,Z992⟩,⟨Z1994,Z6008,Z1994,Z1994⟩,(R u113 Z2726 113)⟩,⟨⟨Z315,(R (R Z4076 u27 27) u91 91),Z315,Z315⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z5166 u78 78),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2196,(R (R (R Z6458 u30 30) u88 88) u94 94),Z2196,Z2196⟩,(R u60 Z2959 60)⟩,⟨⟨Z472,(R (R Z4493 u27 27) u91 91),Z472,Z472⟩,⟨(R Z1514 u94 94),Z5377,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2314 109),Z6893,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u128 Z3246 128)⟩,⟨⟨(R Z746 u16 16),(R (R Z4842 u27 27) u91 91),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1849,(R (R Z5666 u27 27) u91 91),Z1849,Z1849⟩,⟨(R u113 Z2516 113),(R (R Z7456 u30 30) u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3505,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z752,Z4859,Z752,Z752⟩,⟨Z1859,(R (R Z5675 u27 27) u91 91),Z1859,Z1859⟩,⟨(R u113 Z2521 113),(R Z7506 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z174,Z3756,Z174,Z174⟩,⟨(R u28 Z997 28),Z5049,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z2012,Z6032,Z2012,Z2012⟩,(R (R Z2758 u22 22) u56 56)⟩,⟨⟨(R u87 Z329 87),Z4089,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R (R (R Z1225 u22 22) u23 23) u56 56),(R Z5176 u78 78),(R (R (R Z1225 u22 22) u23 23) u56 56),(R (R (R Z1225 u22 22) u23 23) u56 56)⟩,⟨Z2203,(R Z6484 u88 88),Z2203,Z2203⟩,Z2978⟩,⟨⟨Z488,(R (R Z4506 u27 27) u91 91),Z488,Z488⟩,⟨Z1572,Z5391,Z1572,Z1572⟩,⟨(R u109 Z2320 109),(R Z6926 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u128 Z3294 128)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3557,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z822,(R Z4919 u78 78),Z822,Z822⟩,⟨Z1885,(R (R Z5707 u27 27) u91 91),Z1885,Z1885⟩,⟨(R u113 Z2554 113),(R (R Z7701 u30 30) u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z192,Z3810,Z192,Z192⟩,⟨Z1031,(R (R (R Z5076 u27 27) u78 78) u91 91),Z1031,Z1031⟩,⟨Z2054,Z6174,Z2054,Z2054⟩,Z2785⟩,⟨⟨Z356,(R Z4188 u78 78),Z356,Z356⟩,⟨Z1307,(R (R Z5235 u27 27) u91 91),Z1307,Z1307⟩,⟨(R u107 Z2226 107),(R (R Z6590 u30 30) u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u43 Z530 43),Z4620,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R Z1621 u91 91),(R Z5482 u22 22),(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨(R u45 Z2336 45),(R Z7112 u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3618,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z905 u22 22),(R Z4965 u22 22),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u109 Z1936 109),Z5767,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2613 113),Z7815,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3866,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1083 87),(R Z5122 u78 78),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u120 Z2085 120),(R Z6262 u16 16),(R u120 Z2085 120),(R u120 Z2085 120)⟩,(R u120 Z2867 120)⟩,⟨⟨Z384,(R (R (R Z4324 u22 22) u27 27) u91 91),Z384,Z384⟩,⟨(R (R Z1355 u92 92) u94 94),Z5270,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u43 Z2243 43),(R (R Z6739 u30 30) u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u109 Z3141 109)⟩,⟨⟨Z602,(R Z4751 u78 78),Z602,Z602⟩,⟨Z1754,Z5607,Z1754,Z1754⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R (R Z7311 u16 16) u30 30) u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3677,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z957 u23 23) u27 27),Z5004,(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1981,Z5964,Z1981,Z1981⟩,(R u49 Z2687 49)⟩,⟨⟨Z289,(R Z3980 u78 78),Z289,Z289⟩,⟨(R u87 Z1188 87),(R Z5146 u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6366 u30 30) u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u113 Z2930 113)⟩,⟨⟨Z429,(R (R Z4472 u27 27) u91 91),Z429,Z429⟩,⟨Z1477,(R (R Z5358 u27 27) u91 91),Z1477,Z1477⟩,⟨(R Z2294 u124 124),(R Z6821 u88 88),(R Z2294 u124 124),(R Z2294 u124 124)⟩,(R u128 Z3195 128)⟩,⟨⟨(R u109 Z663 109),Z4792,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u43 Z1789 43),(R (R Z5653 u27 27) u91 91),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2499 49),(R Z7399 u88 88),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3521,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z772,Z4896,Z772,Z772⟩,⟨Z1866,(R (R Z5682 u27 27) u91 91),Z1866,Z1866⟩,⟨(R u49 Z2526 49),(R (R Z7535 u30 30) u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z178,Z3761,Z178,Z178⟩,⟨Z1001,(R Z5060 u78 78),Z1001,Z1001⟩,⟨Z2020,(R (R Z6068 u30 30) u94 94),Z2020,Z2020⟩,(R u120 Z2764 120)⟩,⟨⟨Z333,Z4104,Z333,Z333⟩,⟨(R Z1275 u27 27),(R Z5185 u78 78),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨(R u43 Z2212 43),(R (R Z6572 u30 30) u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2990⟩,⟨⟨Z500,(R (R Z4510 u27 27) u91 91),Z500,Z500⟩,⟨Z1588,Z5417,Z1588,Z1588⟩,⟨(R u109 Z2324 109),(R (R Z7001 u30 30) u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u128 (R u120 Z3304 120) 128)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3591,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z827 u78 78),Z4926,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1889,Z5736,Z1889,Z1889⟩,⟨(R u113 Z2558 113),(R (R Z7772 u30 30) u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3817,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z5081 u78 78),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2062,Z6216,Z2062,Z2062⟩,(R (R Z2809 u23 23) u56 56)⟩,⟨⟨Z363,Z4232,Z363,Z363⟩,⟨Z1315,(R (R Z5248 u27 27) u91 91),Z1315,Z1315⟩,⟨(R u107 Z2230 107),Z6646,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u60 (R u28 Z3067 28) 60)⟩,⟨⟨(R u107 Z547 107),Z4644,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u128 Z1661 128),(R (R Z5588 u27 27) u91 91),(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u109 Z2356 109),(R (R Z7193 u30 30) u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3633,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z921,Z4985,Z921,Z921⟩,⟨Z1950,Z5773,Z1950,Z1950⟩,Z2626⟩,⟨⟨Z249,Z3875,Z249,Z249⟩,⟨Z1128,(R (R (R Z5128 u27 27) u78 78) u91 91),Z1128,Z1128⟩,⟨(R u120 Z2089 120),(R Z6272 u16 16),(R u120 Z2089 120),(R u120 Z2089 120)⟩,(R u120 Z2872 120)⟩,⟨⟨Z392,(R (R Z4421 u27 27) u91 91),Z392,Z392⟩,⟨(R (R Z1359 u92 92) u94 94),Z5276,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u43 Z2247 43),(R (R (R Z6770 u16 16) u30 30) u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u109 Z3150 109)⟩,⟨⟨Z613,(R Z4758 u78 78),Z613,Z613⟩,⟨Z1769,Z5612,Z1769,Z1769⟩,⟨(R Z2457 u16 16),(R (R Z7337 u16 16) u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3417⟩⟩,⟨⟨⟨Z141,Z3684,Z141,Z141⟩,⟨(R u87 Z968 87),Z5012,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1986,Z5976,Z1986,Z1986⟩,(R u113 Z2708 113)⟩,⟨⟨Z296,Z4012,Z296,Z296⟩,⟨(R u87 Z1192 87),(R Z5150 u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2155,(R (R Z6414 u30 30) u94 94),Z2155,Z2155⟩,Z2946⟩,⟨⟨(R u65 Z446 65),(R (R Z4476 u27 27) u91 91),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1491 u30 30),Z5366,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u45 Z2306 45),(R (R Z6850 u30 30) u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z693 u16 16),(R (R Z4826 u27 27) u91 91),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u107 Z1819 107),(R (R Z5657 u27 27) u91 91),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2508 113),(R (R (R Z7425 u30 30) u88 88) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3545,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z776,(R (R (R Z4909 u27 27) u78 78) u91 91),Z776,Z776⟩,⟨Z1875,(R (R Z5688 u27 27) u91 91),Z1875,Z1875⟩,⟨(R u49 Z2530 49),(R (R (R Z7652 u30 30) u88 88) u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z184,Z3765,Z184,Z184⟩,⟨Z1005,(R Z5064 u78 78),Z1005,Z1005⟩,⟨Z2044,(R Z6106 u16 16),Z2044,Z2044⟩,(R u120 Z2772 120)⟩,⟨⟨(R u87 Z340 87),Z4120,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1287,Z5197,Z1287,Z1287⟩,⟨(R u43 Z2217 43),(R (R Z6577 u30 30) u94 94),(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R Z2994 u124 124)⟩,⟨⟨(R Z507 u78 78),Z4554,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u87 Z1600 87),(R (R (R Z5444 u22 22) u27 27) u91 91),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2328 109),(R (R Z7044 u30 30) u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3608,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4939,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u45 Z1899 45),Z5753,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u49 Z2579 49),(R (R Z7777 u30 30) u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3830,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1064 u22 22) u23 23),(R (R Z5101 u22 22) u78 78),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z2077,(R Z6240 u16 16),Z2077,Z2077⟩,(R u120 (R u87 Z2817 87) 120)⟩,⟨⟨Z372,Z4284,Z372,Z372⟩,⟨(R u28 Z1322 28),(R (R Z5256 u27 27) u91 91),(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u107 Z2235 107),Z6696,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u45 Z3108 45)⟩,⟨⟨Z565,Z4708,Z565,Z565⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5592 u27 27) u91 91),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u109 Z2361 109),Z7242,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3653,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z926,(R (R Z4992 u27 27) u91 91),Z926,Z926⟩,⟨Z1959,Z5788,Z1959,Z1959⟩,(R u120 Z2660 120)⟩,⟨⟨(R Z271 u22 22),Z3880,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R (R Z1143 u88 88) u94 94),(R (R (R Z5132 u27 27) u78 78) u91 91),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2093,Z6296,Z2093,Z2093⟩,(R u128 (R u120 Z2880 120) 128)⟩,⟨⟨Z401,Z4426,Z401,Z401⟩,⟨(R u28 Z1427 28),(R (R Z5340 u27 27) u91 91),(R u28 Z1427 28),(R u28 Z1427 28)⟩,⟨(R u43 Z2251 43),Z6779,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3163⟩,⟨⟨(R Z617 u92 92),(R Z4766 u78 78),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1774,Z5630,Z1774,Z1774⟩,⟨(R u128 Z2477 128),(R (R (R Z7363 u16 16) u30 30) u94 94),(R u128 Z2477 128),(R u128 Z2477 128)⟩,Z3433⟩⟩,⟨⟨⟨Z160,Z3712,Z160,Z160⟩,⟨Z989,Z5016,Z989,Z989⟩,⟨Z1991,(R (R Z5994 u30 30) u94 94),Z1991,Z1991⟩,(R u113 Z2718 113)⟩,⟨⟨Z300,(R Z4052 u78 78),Z300,Z300⟩,⟨(R (R u87 Z1196 87) u88 88),(R Z5159 u78 78),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2177,Z6432,Z2177,Z2177⟩,Z2953⟩,⟨⟨Z460,(R (R Z4489 u27 27) u91 91),Z460,Z460⟩,⟨Z1509,Z5373,Z1509,Z1509⟩,⟨(R u45 Z2311 45),(R Z6885 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u128 Z3239 128)⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z4838 u27 27) u91 91),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1837,(R (R Z5663 u27 27) u91 91),Z1837,Z1837⟩,⟨(R u113 Z2512 113),Z7438,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3550,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z811,(R Z4913 u78 78),Z811,Z811⟩,⟨Z1879,(R (R Z5696 u27 27) u91 91),Z1879,Z1879⟩,⟨(R u113 Z2550 113),(R (R (R Z7656 u30 30) u88 88) u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z188,Z3793,Z188,Z188⟩,⟨(R u28 Z1009 28),(R Z5068 u78 78),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z2049,(R (R Z6136 u30 30) u94 94),Z2049,Z2049⟩,(R u120 Z2776 120)⟩,⟨⟨(R u87 Z346 87),(R Z4150 u78 78),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R Z1302 u91 91),Z5207,(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨(R u43 Z2222 43),(R (R Z6584 u30 30) u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R Z2998 u124 124)⟩,⟨⟨Z512,Z4570,Z512,Z512⟩,⟨(R u87 Z1612 87),(R (R (R Z5448 u22 22) u27 27) u91 91),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 Z2332 45),(R (R Z7073 u30 30) u94 94),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3612,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4947,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u109 Z1924 109),Z5759,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2603 113),(R (R Z7785 u30 30) u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3860,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1072 87),(R Z5118 u78 78),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u120 Z2081 120),(R (R Z6248 u16 16) u88 88),(R u120 Z2081 120),(R u120 Z2081 120)⟩,(R u120 (R u87 Z2822 87) 120)⟩,⟨⟨(R Z379 u16 16),Z4312,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1342,Z5266,Z1342,Z1342⟩,⟨(R u107 Z2239 107),(R (R Z6722 u30 30) u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u45 Z3121 45)⟩,⟨⟨(R Z587 u16 16),(R (R Z4739 u27 27) u91 91),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1731,Z5601,Z1731,Z1731⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7263 u30 30) u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3668,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z932,(R (R Z4996 u27 27) u91 91),Z932,Z932⟩,⟨Z1967,Z5837,Z1967,Z1967⟩,(R u120 Z2673 120)⟩,⟨⟨Z277,Z3884,Z277,Z277⟩,⟨(R (R Z1147 u88 88) u94 94),(R Z5138 u78 78),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6316 u30 30) u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u49 Z2911 49)⟩,⟨⟨(R Z405 u88 88),Z4464,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u60 (R u28 Z1431 28) 60),(R (R Z5354 u27 27) u91 91),(R u60 (R u28 Z1431 28) 60),(R u60 (R u28 Z1431 28) 60)⟩,⟨(R u107 Z2272 107),(R Z6794 u88 88),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u45 Z634 45),Z4774,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1780,Z5642,Z1780,Z1780⟩,⟨(R u49 Z2490 49),(R (R (R Z7368 u16 16) u30 30) u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3454⟩⟩,⟨⟨⟨Z166,Z3719,Z166,Z166⟩,⟨Z993,Z5031,Z993,Z993⟩,⟨Z1995,Z6014,Z1995,Z1995⟩,Z2731⟩,⟨⟨Z318,Z4077,Z318,Z318⟩,⟨Z1218,(R Z5170 u78 78),Z1218,Z1218⟩,⟨Z2198,(R (R (R Z6460 u30 30) u88 88) u94 94),Z2198,Z2198⟩,(R u60 Z2960 60)⟩,⟨⟨Z477,(R (R Z4494 u27 27) u91 91),Z477,Z477⟩,⟨(R Z1515 u94 94),Z5380,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2315 109),Z6895,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3250⟩,⟨⟨(R Z747 u16 16),(R (R Z4843 u27 27) u91 91),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1850,(R (R Z5667 u27 27) u91 91),Z1850,Z1850⟩,⟨(R u113 Z2517 113),(R (R Z7457 u30 30) u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3506,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z753,Z4861,Z753,Z753⟩,⟨Z1861,(R (R Z5678 u27 27) u91 91),Z1861,Z1861⟩,⟨Z2522,(R Z7507 u88 88),Z2522,Z2522⟩⟩,⟨⟨Z175,Z3758,Z175,Z175⟩,⟨(R u28 Z998 28),Z5050,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z2015,(R Z6040 u16 16),Z2015,Z2015⟩,(R (R Z2760 u22 22) u56 56)⟩,⟨⟨Z330,Z4091,Z330,Z330⟩,⟨(R (R Z1226 u23 23) u56 56),(R Z5177 u78 78),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨Z2204,(R (R Z6498 u30 30) u94 94),Z2204,Z2204⟩,Z2979⟩,⟨⟨Z489,(R (R Z4507 u27 27) u91 91),Z489,Z489⟩,⟨Z1575,Z5392,Z1575,Z1575⟩,⟨(R u109 Z2321 109),(R (R (R Z6973 u30 30) u88 88) u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u128 (R u120 Z3298 120) 128)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3559,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z824 u78 78),(R Z4920 u78 78),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1886,Z5708,Z1886,Z1886⟩,⟨(R u113 Z2555 113),(R (R Z7703 u30 30) u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z193,Z3811,Z193,Z193⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z5078 u78 78),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z2056,Z6178,Z2056,Z2056⟩,Z2787⟩,⟨⟨Z357,(R (R Z4206 u27 27) u91 91),Z357,Z357⟩,⟨(R u28 Z1309 28),Z5236,(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨(R u107 Z2227 107),(R (R Z6592 u30 30) u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u107 Z3042 107)⟩,⟨⟨(R Z533 u27 27),Z4624,(R Z533 u27 27),(R Z533 u27 27)⟩,⟨Z1625,(R Z5486 u22 22),Z1625,Z1625⟩,⟨(R u45 Z2337 45),(R (R Z7139 u30 30) u94 94),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3619,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z906 u22 22),(R (R Z4979 u27 27) u91 91),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1939,Z5768,Z1939,Z1939⟩,(R u113 Z2614 113)⟩,⟨⟨(R u65 Z239 65),Z3868,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1084 87),(R Z5125 u78 78),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z2086,(R Z6264 u16 16),Z2086,Z2086⟩,(R u128 (R u120 Z2868 120) 128)⟩,⟨⟨Z386,(R Z4340 u22 22),Z386,Z386⟩,⟨(R (R Z1356 u92 92) u94 94),Z5271,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u43 Z2244 43),Z6740,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u109 Z3143 109)⟩,⟨⟨Z604,(R Z4752 u78 78),Z604,Z604⟩,⟨Z1755,Z5608,Z1755,Z1755⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R (R Z7323 u16 16) u30 30) u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3403⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3680,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z958 u23 23) u27 27),Z5007,(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1982,(R Z5966 u16 16),Z1982,Z1982⟩,(R u49 Z2688 49)⟩,⟨⟨Z292,Z3988,Z292,Z292⟩,⟨(R u87 Z1189 87),(R Z5147 u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6368 u30 30) u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u65 Z434 65),(R (R Z4473 u27 27) u91 91),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1483,(R (R Z5361 u27 27) u91 91),Z1483,Z1483⟩,⟨(R u45 Z2299 45),(R Z6824 u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3209 u94 94)⟩,⟨⟨(R u109 Z664 109),(R (R (R Z4801 u22 22) u27 27) u91 91),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u43 Z1804 43),(R (R Z5654 u27 27) u91 91),(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u49 Z2505 49),(R (R Z7402 u30 30) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3522,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z773,Z4903,Z773,Z773⟩,⟨Z1867,(R (R Z5685 u27 27) u91 91),Z1867,Z1867⟩,⟨(R u49 Z2527 49),Z7544,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z179,Z3762,Z179,Z179⟩,⟨Z1002,(R (R (R Z5061 u27 27) u78 78) u91 91),Z1002,Z1002⟩,⟨Z2021,Z6077,Z2021,Z2021⟩,Z2769⟩,⟨⟨(R u87 Z334 87),Z4116,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R Z1276 u27 27),(R Z5186 u78 78),(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨(R u43 Z2213 43),(R (R Z6573 u30 30) u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2991⟩,⟨⟨Z501,(R (R Z4511 u27 27) u91 91),Z501,Z501⟩,⟨(R (R Z1593 u23 23) u27 27),(R (R (R Z5431 u22 22) u27 27) u91 91),(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨(R u109 Z2325 109),(R (R Z7003 u30 30) u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u128 (R u120 Z3305 120) 128)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3595,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z829 u78 78),Z4927,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1890,Z5738,Z1890,Z1890⟩,⟨Z2574,(R (R Z7773 u30 30) u94 94),Z2574,Z2574⟩⟩,⟨⟨(R u1 Z201 1),Z3818,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z5082 u78 78),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2064,Z6218,Z2064,Z2064⟩,(R (R Z2810 u23 23) u56 56)⟩,⟨⟨Z365,(R (R Z4268 u27 27) u91 91),Z365,Z365⟩,⟨Z1316,(R (R Z5250 u27 27) u91 91),Z1316,Z1316⟩,⟨(R u107 Z2232 107),Z6676,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u60 (R u28 Z3072 28) 60)⟩,⟨⟨(R u107 Z551 107),Z4648,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R (R Z1672 u88 88) u92 92) u94 94),(R (R Z5589 u27 27) u91 91),(R (R (R Z1672 u88 88) u92 92) u94 94),(R (R (R Z1672 u88 88) u92 92) u94 94)⟩,⟨(R u109 Z2357 109),Z7196,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3635,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z922,Z4986,Z922,Z922⟩,⟨Z1953,Z5777,Z1953,Z1953⟩,Z2628⟩,⟨⟨Z258,Z3876,Z258,Z258⟩,⟨Z1131,(R (R (R Z5129 u27 27) u78 78) u91 91),Z1131,Z1131⟩,⟨Z2090,(R Z6273 u16 16),Z2090,Z2090⟩,(R u128 (R u120 Z2874 120) 128)⟩,⟨⟨Z394,(R (R Z4422 u27 27) u91 91),Z394,Z394⟩,⟨(R u28 Z1424 28),Z5283,(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z6771 u16 16),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,(R u109 Z3151 109)⟩,⟨⟨(R Z614 u92 92),(R Z4759 u78 78),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1770,Z5615,Z1770,Z1770⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7338 u16 16) u88 88),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3418⟩⟩,⟨⟨⟨Z148,Z3707,Z148,Z148⟩,⟨(R u87 Z969 87),Z5013,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1987,Z5980,Z1987,Z1987⟩,(R u113 Z2712 113)⟩,⟨⟨(R Z297 u78 78),Z4016,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u87 Z1193 87),(R Z5152 u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2173,(R (R Z6416 u30 30) u94 94),Z2173,Z2173⟩,(R u60 Z2947 60)⟩,⟨⟨(R u65 Z449 65),(R (R Z4480 u27 27) u91 91),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1503,Z5367,Z1503,Z1503⟩,⟨(R u45 Z2308 45),(R (R Z6851 u30 30) u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R Z3235 u64 64)⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4827,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u107 Z1827 107),(R (R Z5658 u27 27) u91 91),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2509 113),(R Z7428 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3546,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z808,(R Z4910 u78 78),Z808,Z808⟩,⟨Z1876,(R (R Z5691 u27 27) u91 91),Z1876,Z1876⟩,⟨(R u49 Z2531 49),(R (R (R Z7653 u30 30) u88 88) u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z185,Z3769,Z185,Z185⟩,⟨(R u28 Z1006 28),(R Z5065 u78 78),(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨Z2046,(R Z6108 u16 16),Z2046,Z2046⟩,(R u120 Z2773 120)⟩,⟨⟨(R u87 Z342 87),(R Z4140 u78 78),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1290,Z5198,Z1290,Z1290⟩,⟨(R u43 Z2218 43),(R (R Z6578 u30 30) u94 94),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R Z2995 u124 124)⟩,⟨⟨(R Z508 u78 78),Z4558,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1601,(R (R (R Z5445 u22 22) u27 27) u91 91),Z1601,Z1601⟩,⟨Z2329,(R (R Z7056 u16 16) u88 88),Z2329,Z2329⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3609,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4940 u27 27) u91 91),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u45 Z1905 45),Z5754,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u49 Z2587 49),(R (R Z7778 u30 30) u94 94),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3854,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1065 u22 22) u23 23),(R (R (R Z5115 u27 27) u78 78) u91 91),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R u120 Z2078 120),(R Z6244 u16 16),(R u120 Z2078 120),(R u120 Z2078 120)⟩,(R u120 Z2818 120)⟩,⟨⟨(R Z375 u16 16),Z4296,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u28 Z1323 28),(R (R Z5257 u27 27) u91 91),(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u107 Z2236 107),Z6713,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u45 Z3113 45)⟩,⟨⟨(R u28 Z568 28),Z4732,(R u28 Z568 28),(R u28 Z568 28)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5593 u27 27) u91 91),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 Z2363 109),(R (R Z7257 u30 30) u94 94),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3654,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z927,(R (R Z4993 u27 27) u91 91),Z927,Z927⟩,⟨Z1962,Z5797,Z1962,Z1962⟩,(R u120 Z2661 120)⟩,⟨⟨(R Z272 u22 22),Z3881,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R Z1144 u88 88),(R (R (R Z5133 u27 27) u78 78) u91 91),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u120 Z2094 120),(R Z6304 u88 88),(R u120 Z2094 120),(R u120 Z2094 120)⟩,(R u128 (R u120 Z2883 120) 128)⟩,⟨⟨(R Z402 u88 88),Z4430,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u60 (R u28 Z1428 28) 60),Z5342,(R u60 (R u28 Z1428 28) 60),(R u60 (R u28 Z1428 28) 60)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R Z6781 u88 88),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,(R Z3179 u64 64)⟩,⟨⟨Z618,(R Z4767 u78 78),Z618,Z618⟩,⟨Z1775,Z5631,Z1775,Z1775⟩,⟨(R u128 Z2480 128),(R (R (R Z7364 u16 16) u30 30) u94 94),(R u128 Z2480 128),(R u128 Z2480 128)⟩,Z3434⟩⟩,⟨⟨⟨Z161,Z3713,Z161,Z161⟩,⟨Z990,Z5019,Z990,Z990⟩,⟨Z1992,(R (R Z5996 u30 30) u94 94),Z1992,Z1992⟩,(R u113 Z2720 113)⟩,⟨⟨Z307,(R Z4062 u22 22),Z307,Z307⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z5163 u78 78),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2178,Z6444,Z2178,Z2178⟩,(R u60 Z2957 60)⟩,⟨⟨Z466,(R (R Z4491 u27 27) u91 91),Z466,Z466⟩,⟨Z1510,Z5374,Z1510,Z1510⟩,⟨(R u45 Z2312 45),(R Z6889 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u128 Z3241 128)⟩,⟨⟨Z724,(R (R Z4839 u27 27) u91 91),Z724,Z724⟩,⟨Z1840,(R (R Z5664 u27 27) u91 91),Z1840,Z1840⟩,⟨(R u113 Z2513 113),(R (R Z7453 u30 30) u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3551,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z812,(R Z4914 u78 78),Z812,Z812⟩,⟨Z1882,(R (R Z5697 u27 27) u91 91),Z1882,Z1882⟩,⟨(R u113 Z2551 113),(R Z7665 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z189,Z3794,Z189,Z189⟩,⟨Z1018,(R Z5071 u78 78),Z1018,Z1018⟩,⟨Z2050,Z6148,Z2050,Z2050⟩,Z2778⟩,⟨⟨Z348,(R Z4152 u78 78),Z348,Z348⟩,⟨(R Z1304 u91 91),(R (R (R Z5210 u22 22) u27 27) u91 91),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u43 Z2223 43),(R (R Z6585 u30 30) u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2999⟩,⟨⟨(R u43 Z519 43),Z4586,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u87 Z1613 87),(R (R (R Z5449 u22 22) u27 27) u91 91),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 Z2333 45),(R (R Z7086 u30 30) u94 94),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3324⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3613,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4953 u22 22),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 Z1925 109),Z5760,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2604 113),(R (R Z7787 u30 30) u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3861,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1076,(R Z5119 u78 78),Z1076,Z1076⟩,⟨Z2082,(R (R (R Z6257 u16 16) u30 30) u94 94),Z2082,Z2082⟩,(R u120 (R u87 Z2823 87) 120)⟩,⟨⟨Z380,(R Z4318 u22 22),Z380,Z380⟩,⟨Z1343,Z5267,Z1343,Z1343⟩,⟨(R u107 Z2240 107),Z6723,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u109 Z3134 109)⟩,⟨⟨Z592,Z4741,Z592,Z592⟩,⟨Z1742,Z5602,Z1742,Z1742⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7295 u16 16) u88 88),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3671,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z933,(R (R Z4997 u27 27) u91 91),Z933,Z933⟩,⟨Z1975,Z5856,Z1975,Z1975⟩,(R Z2678 u124 124)⟩,⟨⟨Z283,Z3885,Z283,Z283⟩,⟨(R u87 Z1185 87),(R Z5139 u78 78),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u45 (R u43 Z2113 43) 45),Z6332,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,(R u113 Z2921 113)⟩,⟨⟨Z406,(R (R Z4469 u27 27) u91 91),Z406,Z406⟩,⟨(R u60 (R u28 Z1432 28) 60),(R (R Z5355 u27 27) u91 91),(R u60 (R u28 Z1432 28) 60),(R u60 (R u28 Z1432 28) 60)⟩,⟨(R u107 Z2273 107),(R (R Z6797 u30 30) u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R Z3183 u30 30)⟩,⟨⟨(R u109 Z657 109),Z4782,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1781,Z5645,Z1781,Z1781⟩,⟨(R u49 Z2491 49),(R Z7377 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3455⟩⟩,⟨⟨⟨Z167,Z3733,Z167,Z167⟩,⟨(R u28 Z994 28),Z5035,(R u28 Z994 28),(R u28 Z994 28)⟩,⟨Z1996,Z6016,Z1996,Z1996⟩,Z2734⟩,⟨⟨(R Z321 u23 23),Z4079,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R (R Z1222 u22 22) u23 23),(R Z5171 u78 78),(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,⟨Z2199,(R Z6468 u88 88),Z2199,Z2199⟩,(R u60 Z2962 60)⟩,⟨⟨Z478,(R (R Z4495 u27 27) u91 91),Z478,Z478⟩,⟨(R Z1516 u94 94),Z5381,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2316 109),(R (R Z6920 u16 16) u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3263⟩,⟨⟨(R Z748 u16 16),(R (R Z4844 u27 27) u91 91),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1853,(R (R Z5670 u27 27) u91 91),Z1853,Z1853⟩,⟨(R u113 Z2518 113),(R (R Z7459 u30 30) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3500⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30470 ok30470)
