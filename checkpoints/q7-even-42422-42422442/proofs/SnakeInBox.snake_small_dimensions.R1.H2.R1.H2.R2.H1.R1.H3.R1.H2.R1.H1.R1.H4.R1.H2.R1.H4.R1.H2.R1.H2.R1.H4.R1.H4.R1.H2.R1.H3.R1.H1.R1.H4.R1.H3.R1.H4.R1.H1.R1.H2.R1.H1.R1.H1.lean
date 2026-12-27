import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s39394 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162407) (lf 1153012775078117412) (lf 57349)) (node (lf 16040468623) (lf 131954482544752) (lf 16040468623) (lf 16040468623)) (node (lf 8707800064226900869260) (lf 116556286394452) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9224444023324234301610) (lf 1071979320820219984) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9195012228) (lf 3359067) (lf 1098975073886765104) (lf 9195012228)) (node (lf 135801968418983) (lf 1134993975838244894) (lf 135801968418983) (lf 135801968418983)) (node (lf 102762089264516544363790356) (lf 950367282910494732) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856946257) (lf 7674647250169005228040) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10134659219) (lf 3441023) (lf 1099008059235991612) (lf 10134659219)) (node (lf 106115691389089) (lf 983136) (lf 106115691389089) (lf 106115691389089)) (node (lf 1826971) (lf 17181179987) (lf 1826971) (lf 1826971)) (node (lf 16443547861) (lf 1153029266142167052) (lf 16443547861) (lf 16443547861))) (node (node (lf 8191075032088930599054) (lf 918841538581725238) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 128106595147973) (lf 8855365002464456196160) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852564549) (lf 1044957720908464176) (lf 7852564549) (lf 7852564549)) (node (lf 141304358887615) (lf 936838893184614436) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1335435) (lf 3227955) (lf 1153051257985663012) (lf 1335435)) (node (lf 1071961176328683662) (lf 105563719991326) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 131405532717199) (lf 1144046255204139120) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104127639757) (lf 140753327874156) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 11476787339) (lf 3309923) (lf 1153051258790969392) (lf 11476787339)) (node (lf 4228358195) (lf 1409144) (lf 4228358195) (lf 4228358195)) (node (lf 581655) (lf 950352989393338382) (lf 581655) (lf 581655)) (node (lf 132507192107185) (lf 140746615652360) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 253975) (lf 900827138461597726) (lf 1153052359242137662) (lf 253975)) (node (lf 581699) (lf 1135019267827138636) (lf 581699) (lf 581699)) (node (lf 16980353237) (lf 140752454975524) (lf 16980353237) (lf 16980353237)) (node (lf 66528440393785) (lf 882793497424855054) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 160531180961796) (lf 1080971125838446656) (lf 160531180961796) (lf 160531180961796)) (node (lf 7969930299079227113608) (lf 1144019866925072448) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7986815079) (lf 1071979318806954034) (lf 7986815079) (lf 7986815079)) (node (lf 1157564759124345024) (lf 801737501433020464) (lf 1157564759124345024) (lf 1157564759124345024)))) (node (node (node (lf 10000343173) (lf 3473729) (lf 1153052357631524902) (lf 10000343173)) (node (lf 16443187379) (lf 819742001653530654) (lf 16443187379) (lf 16443187379)) (node (lf 7583965263) (lf 1004403881100640264) (lf 7583965263) (lf 7583965263)) (node (lf 9298240007368015970476) (lf 1152999579059339272) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1171471) (lf 3285391) (lf 1062950674377441336) (lf 1171471)) (node (lf 173731159212093) (lf 116561118134336) (lf 173731159212093) (lf 173731159212093)) (node (lf 2023575) (lf 950352989795991572) (lf 2023575) (lf 2023575)) (node (lf 141303419117745) (lf 6789041407241773760524) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1261056277933621256) (lf 12885426211) (lf 1153051262549065832) (lf 1261056277933621256)) (node (lf 117111478853765) (lf 900819989085880374) (lf 117111478853765) (lf 117111478853765)) (node (lf 1585320401457315920) (lf 1098994318696153126) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 16980599019) (lf 7674674275065304383502) (lf 16980599019) (lf 16980599019))) (node (node (lf 127005875298439) (lf 1135017070347386952) (lf 127005875298439) (lf 127005875298439)) (node (lf 8634004080183119200394) (lf 9371900862525073948744) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1908841) (lf 116012436029500) (lf 1908841) (lf 1908841)) (node (lf 3178765) (lf 936849888300892216) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4765048839) (lf 3457353) (lf 1153035865225297962) (lf 4765048839)) (node (lf 34638307680295) (lf 900806794946347038) (lf 34638307680295) (lf 34638307680295)) (node (lf 114912791199944) (lf 1004384090159480844) (lf 114912791199944) (lf 114912791199944)) (node (lf 140203907735783) (lf 6789140484234552836104) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 3288457229) (lf 3424633) (lf 1062953972912341052) (lf 3288457229)) (node (lf 17114341567) (lf 131955086458956) (lf 17114341567) (lf 17114341567)) (node (lf 1007709) (lf 116009886548010) (lf 1007709) (lf 1007709)) (node (lf 68727597867123) (lf 6567833600744187363340) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14832279693) (lf 16912769148) (lf 14832279693) (lf 14832279693)) (node (lf 15503794375) (lf 100063611977782) (lf 15503794375) (lf 15503794375)) (node (lf 1892515) (lf 1062972119015325738) (lf 1892515) (lf 1892515)) (node (lf 1153060609606975708) (lf 936836693356052500) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 130303739076749) (lf 116561319559252) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323595) (lf 9298239989218691383372) (lf 130306155323595) (lf 130306155323595)) (node (lf 131957033566408) (lf 1044957721847988286) (lf 131957033566408) (lf 131957033566408)) (node (lf 3408153) (lf 1098982773421408318) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 155659) (lf 3326247) (lf 1153019372147982372) (lf 155659)) (node (lf 12819193999) (lf 1135039060579942512) (lf 12819193999) (lf 12819193999)) (node (lf 1695823) (lf 9298239993616737894484) (lf 1695823) (lf 1695823)) (node (lf 68727060930661) (lf 140751447777360) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 13422895236) (lf 3490139) (lf 8707718983484380266544) (lf 13422895236)) (node (lf 9076653869361651925142) (lf 9372026940224896368670) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311307415701) (lf 1044957718492545036) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129856716849) (lf 7231952413996934955016) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7748434236364146507923) (lf 13087211555) (lf 8560172060188781084734) (lf 7748434236364146507923)) (node (lf 141300197744801) (lf 138554572243056) (lf 141300197744801) (lf 141300197744801)) (node (lf 2056395) (lf 1004396186398179364) (lf 2056395) (lf 2056395)) (node (lf 8523817079) (lf 1153035863212032012) (lf 8523817079) (lf 8523817079))) (node (node (lf 8191210140077751713934) (lf 1080963977066709046) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 128106595147913) (lf 954868680561950784) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443580645) (lf 1098994319367241776) (lf 16443580645) (lf 16443580645)) (node (lf 9445881521099734106334) (lf 936839992696242214) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1089541) (lf 3424567) (lf 1153014974235623462) (lf 1089541)) (node (lf 12953460909) (lf 116558836432926) (lf 12953460909) (lf 12953460909)) (node (lf 8781650092566125265038) (lf 1004379691844468744) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507057823949) (lf 6493884492663606050824) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1155085) (lf 3228009) (lf 1153022671622438962) (lf 1155085)) (node (lf 4094058539) (lf 109963377180726) (lf 4094058539) (lf 4094058539)) (node (lf 1827033) (lf 116008006680590) (lf 1827033) (lf 1827033)) (node (lf 141303419363537) (lf 1153029265873731592) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10671546515) (lf 1080950779503992862) (lf 9003074065242245660740) (lf 10671546515)) (node (lf 1663171) (lf 7527136373262611120182) (lf 1663171) (lf 1663171)) (node (lf 2072797) (lf 950357389050527782) (lf 2072797) (lf 2072797)) (node (lf 13872496543863466164280) (lf 140748226936846) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 11611185285) (lf 1144019869408149568) (lf 11611185285) (lf 11611185285)) (node (lf 8560262142083443753096) (lf 8855355999663247949896) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449927719) (lf 1004407182856798264) (lf 7449927719) (lf 7449927719)) (node (lf 3187075) (lf 936845490254381104) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074117765) (lf 3178821) (lf 1153019372550635562) (lf 11074117765)) (node (lf 12416491669) (lf 7600923336363444011038) (lf 12416491669) (lf 12416491669)) (node (lf 62128917192781) (lf 936823494854443016) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856929871) (lf 747685508200841224) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 43432789794827) (lf 3482023) (lf 1153025970560024632) (lf 43432789794827)) (node (lf 8523358271) (lf 138551351017536) (lf 8523358271) (lf 8523358271)) (node (lf 5973385289) (lf 1004399483859370004) (lf 5973385289) (lf 5973385289)) (node (lf 9445818464106941382832) (lf 8781289767206029213708) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 221195) (lf 13423370312) (lf 1153055660864077932) (lf 221195)) (node (lf 8412670172896167502018) (lf 8855355989767643299894) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 942183) (lf 950360687853895722) (lf 942183) (lf 942183)) (node (lf 2072701) (lf 140747018305550) (lf 2072701) (lf 2072701))) (node (node (lf 11611234443) (lf 954875284275494988) (lf 11611234443) (lf 11611234443)) (node (lf 42336231399437) (lf 9298239987019668127816) (lf 42336231399437) (lf 42336231399437)) (node (lf 13282196226605860044900) (lf 129756532932668) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3326221) (lf 140749837697080) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13355786375) (lf 3440973) (lf 1153052357899960362) (lf 13355786375)) (node (lf 93696104730989123407757334) (lf 918821193455861790) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 131955422757064) (lf 950352989259120652) (lf 131955422757064) (lf 131955422757064)) (node (lf 17114734831) (lf 6789149491433807593480) (lf 17114734831) (lf 17114734831))) (node (node (lf 5436219407) (lf 3539321) (lf 1044942872669356092) (lf 5436219407)) (node (lf 140200551833759) (lf 116562057658446) (lf 140200551833759) (lf 140200551833759)) (node (lf 679963) (lf 101165807951928) (lf 679963) (lf 679963)) (node (lf 66528306045013) (lf 7674638245168773726220) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 120956615032972) (lf 17047249022) (lf 120956615032972) (lf 120956615032972)) (node (lf 15503777927) (lf 9372026953419035902006) (lf 15503777927) (lf 15503777927)) (node (lf 1990851) (lf 1099000916034355242) (lf 1990851) (lf 1990851)) (node (lf 2089087) (lf 792714902304587796) (lf 2089087) (lf 2089087))) (node (node (lf 1062946280693907596) (lf 116561319755860) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 121510062301381) (lf 954876377143345230) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315742763) (lf 140752455188542) (lf 7315742763) (lf 7315742763)) (node (lf 3359007) (lf 1044949473497514064) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204357) (lf 3260715) (lf 1062939679261163556) (lf 1204357)) (node (lf 16040583335) (lf 138549404860536) (lf 16040583335) (lf 16040583335)) (node (lf 100949364644900102929465414) (lf 9372081013107238862932) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13429788193594314408036) (lf 1071984269629177960) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 2885804043) (lf 3440993) (lf 8560226095687728234544) (lf 2885804043)) (node (lf 1515577) (lf 12215222326) (lf 1515577) (lf 1515577)) (node (lf 9003002018649834406036) (lf 1098994316951322636) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129454063665) (lf 8781478916191355863048) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1243039678052057092) (lf 10603749406) (lf 8781587032269226901566) (lf 1243039678052057092)) (node (lf 141300197630113) (lf 139654889193596) (lf 141300197630113) (lf 141300197630113)) (node (lf 1810525) (lf 1004407181514620964) (lf 1810525) (lf 1810525)) (node (lf 8523800679) (lf 1153052355886694412) (lf 8523800679) (lf 8523800679))) (node (node (lf 319523) (lf 1144021519950659638) (lf 319523) (lf 319523)) (node (lf 128107668906181) (lf 1080969471202164800) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906676933) (lf 950360688390766642) (lf 15906676933) (lf 15906676933)) (node (lf 9408965512754617893054) (lf 93469226270762) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4630585349) (lf 3178813) (lf 1044926379994873894) (lf 4630585349)) (node (lf 131954281685164) (lf 138549069316126) (lf 131954281685164) (lf 131954281685164)) (node (lf 53331750412365) (lf 1004393985495842824) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057627309) (lf 7674476113383164837896) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 11610988683) (lf 3195245) (lf 1153025970157371442) (lf 11610988683)) (node (lf 8254890027) (lf 12214599734) (lf 8254890027) (lf 8254890027)) (node (lf 1728711) (lf 1004410478573158414) (lf 1728711) (lf 1728711)) (node (lf 132507057856721) (lf 9002947931467330224136) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12282159239) (lf 1134996726899245086) (lf 8707908152260916215888) (lf 12282159239)) (node (lf 55531042086981) (lf 864791192066850870) (lf 55531042086981) (lf 55531042086981)) (node (lf 1040479) (lf 950367284655325222) (lf 1040479) (lf 1040479)) (node (lf 13872496542763149099064) (lf 1153014972625010702) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1324087979878400006) (lf 927851485340483656) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 5167996939) (lf 927851480844189768) (lf 5167996939) (lf 5167996939)) (node (lf 16577798375) (lf 1098994319904112696) (lf 16577798375) (lf 16577798375)) (node (lf 3252619) (lf 140749300826160) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221798021) (lf 3293509) (lf 1062942977796046890) (lf 13221798021)) (node (lf 101167016476820) (lf 864777997927317534) (lf 101167016476820) (lf 101167016476820)) (node (lf 6510223433) (lf 1044957718224109576) (lf 6510223433) (lf 6510223433)) (node (lf 13503584177088541573222) (lf 828750301493657608) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 113810124955787) (lf 3506547) (lf 1153035866164822072) (lf 113810124955787)) (node (lf 4228309023) (lf 13422559304) (lf 4228309023) (lf 4228309023)) (node (lf 8120967257) (lf 1004417076045676564) (lf 8120967257) (lf 8120967257)) (node (lf 16577896691) (lf 87970325954572) (lf 16577896691) (lf 16577896691))) (node (node (lf 10671579283) (lf 13826023502) (lf 10671579283) (lf 10671579283)) (node (lf 8412670172895966150788) (lf 927841586850152502) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892581) (lf 1004407181917274154) (lf 1892581) (lf 1892581)) (node (lf 14020088513050675216444) (lf 8560226076996030562318) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 97318390292621) (lf 1080976073842098252) (lf 97318390292621) (lf 97318390292621)) (node (lf 59929625468997) (lf 8855365009061525962828) (lf 59929625468997) (lf 59929625468997)) (node (lf 13282196226605860028488) (lf 134154579509308) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3408145) (lf 127554087092284) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11208417415) (lf 3440975) (lf 8560118009296671146032) (lf 11208417415)) (node (lf 135802102669491) (lf 9298086841542593069086) (lf 135802102669491) (lf 135802102669491)) (node (lf 1745107) (lf 1004399483322499084) (lf 1745107) (lf 1745107)) (node (lf 16040943823) (lf 7674611221371986198536) (lf 16040943823) (lf 16040943823))) (node (node (lf 5436219401) (lf 3391869) (lf 1062963868517138492) (lf 5436219401)) (node (lf 35738356260921) (lf 138552290541646) (lf 35738356260921) (lf 35738356260921)) (node (lf 104576584825608356753915930) (lf 122608298491966) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 13724936101522781798484) (lf 1153019370537369612) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10551960982613777399830) (lf 13087637600) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 44535120437257) (lf 7600959383852160712768) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876069) (lf 1004400585250062384) (lf 1876069) (lf 1876069)) (node (lf 14093884496544365527102) (lf 1062930883168141332) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12819243179) (lf 131954482479200) (lf 12819243179) (lf 12819243179)) (node (lf 121510062301325) (lf 113257751511118) (lf 121510062301325) (lf 121510062301325)) (node (lf 16846266603) (lf 1062965523690389572) (lf 16846266603) (lf 16846266603)) (node (lf 3490079) (lf 1071984265401319528) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204359) (lf 3211569) (lf 1153025969217847332) (lf 1204359)) (node (lf 1071961176731369638) (lf 139651063988344) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 100949364644899552838074382) (lf 138546787582048) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13429788193594314358860) (lf 1099008059235991635) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 10403029131) (lf 3539297) (lf 8707908134668730171440) (lf 10403029131)) (node (lf 8120705081) (lf 13825835086) (lf 8120705081) (lf 8120705081)) (node (lf 729111) (lf 950340894765252622) (lf 729111) (lf 729111)) (node (lf 13577312604388730732592) (lf 936823494652952584) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14295408773) (lf 878301993499017246) (lf 1153049060707205182) (lf 14295408773)) (node (lf 1153027620231053472) (lf 918844286689706056) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 6241820749) (lf 1044957720103157796) (lf 6241820749) (lf 6241820749)) (node (lf 17114783975) (lf 801728704132038670) (lf 17114783975) (lf 17114783975))) (node (node (lf 1368227) (lf 927847087293972544) (lf 1368227) (lf 1368227)) (node (lf 119311039013001) (lf 1080969471739166784) (lf 119311039013001) (lf 119311039013001)) (node (lf 15369543845) (lf 1004410480989077554) (lf 15369543845) (lf 15369543845)) (node (lf 141304224686273) (lf 1062942981286101034) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 2483200005) (lf 3350935) (lf 8560145025396877279270) (lf 2483200005)) (node (lf 16308953267) (lf 7379517371482252951582) (lf 16308953267) (lf 16308953267)) (node (lf 62127843434569) (lf 950357387037261832) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104127393965) (lf 6789041405042750504968) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13758472325) (lf 3342701) (lf 1153049059901898802) (lf 13758472325)) (node (lf 11585104751533025017882) (lf 139650191573046) (lf 11585104751533025017882) (lf 11585104751533025017882)) (node (lf 2023647) (lf 1071979316391034894) (lf 2023647) (lf 2023647)) (node (lf 132507057660081) (lf 1153055654153191432) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1261038683465875464) (lf 1597612) (lf 1153051260938453072) (lf 1261038683465875464)) (node (lf 117111747322053) (lf 7600959378354602573878) (lf 117111747322053) (lf 117111747322053)) (node (lf 1826975) (lf 1044957720237375526) (lf 1826975) (lf 1826975)) (node (lf 1040507) (lf 7674638246268285353998) (lf 1040507) (lf 1040507))) (node (node (lf 10847144912192639614982) (lf 109964249792584) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15772262603) (lf 9371873840927309676616) (lf 15772262603) (lf 15772262603)) (node (lf 16040911015) (lf 116011227922492) (lf 16040911015) (lf 16040911015)) (node (lf 3318163) (lf 1062947379332612146) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764803079) (lf 3342663) (lf 1153029268155433002) (lf 4764803079)) (node (lf 134152767963284) (lf 7600959365160463040542) (lf 134152767963284) (lf 134152767963284)) (node (lf 132505178595533) (lf 1099000913752653832) (lf 132505178595533) (lf 132505178595533)) (node (lf 13503584176538450182222) (lf 936836692550746120) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 13892706439) (lf 3309941) (lf 1153051259327840312) (lf 13892706439)) (node (lf 12953575607) (lf 139651399532616) (lf 12953575607) (lf 12953575607)) (node (lf 991321) (lf 1062972117538930708) (lf 991321) (lf 991321)) (node (lf 16577880243) (lf 1153011673955860492) (lf 16577880243) (lf 16577880243))) (node (node (lf 10403094669) (lf 16107462768) (lf 10403094669) (lf 10403094669)) (node (lf 6912860231) (lf 954863184614424630) (lf 6912860231) (lf 6912860231)) (node (lf 1876131) (lf 1004417077522071594) (lf 1876131) (lf 1876131)) (node (lf 141304224719085) (lf 1153049057485979662) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 130303739125901) (lf 1144026468625399884) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344237589254090412032012) (lf 112158239883340) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 131957033582820) (lf 17181696060) (lf 131957033582820) (lf 131957033582820)) (node (lf 3195157) (lf 17181179964) (lf 3195157) (lf 3195157)))) (node (node (node (lf 73735) (lf 3424597) (lf 936845484885508144) (lf 73735)) (node (lf 135802102669479) (lf 9298113863140357341214) (lf 135802102669479) (lf 135802102669479)) (node (lf 1744981) (lf 116007872462860) (lf 1744981) (lf 1744981)) (node (lf 17114718415) (lf 7010555456314998652936) (lf 17114718415) (lf 17114718415))) (node (node (lf 1225023082331226120) (lf 3539325) (lf 1062977062656868412) (lf 1225023082331226120)) (node (lf 1441187619047702584) (lf 14228062292) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 2056413) (lf 129756533358700) (lf 2056413) (lf 2056413)) (node (lf 16443662549) (lf 1062926485121630220) (lf 16443662549) (lf 16443662549))) (node (node (lf 88521357582479) (lf 139651064365182) (lf 88521357582479) (lf 88521357582479)) (node (lf 99135164195684672269221896) (lf 9298077853035035983936) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047258149) (lf 122607358148656) (lf 7047258149) (lf 7047258149)) (node (lf 141304358985967) (lf 1153049057888632852) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 11879637135) (lf 138546787385411) (lf 11879637135) (lf 11879637135)) (node (lf 130305886822541) (lf 9298239990318203011150) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943819) (lf 140751649931332) (lf 16040943819) (lf 16040943819)) (node (lf 3227941) (lf 140753327358060) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 90117) (lf 3211559) (lf 1153014974101405732) (lf 90117)) (node (lf 12819194023) (lf 1135039055815114787) (lf 12819194023) (lf 12819194023)) (node (lf 8707854109071898132620) (lf 1135023662652194900) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941613) (lf 1098994321514725456) (lf 1941613) (lf 1941613))) (node (node (lf 109960357789828) (lf 3391835) (lf 140749300006960) (lf 109960357789828)) (node (lf 135802505322663) (lf 1144001175227203614) (lf 135802505322663) (lf 135802505322663)) (node (lf 102762974726248130400632852) (lf 1004410478438940684) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856946225) (lf 1153019370268934152) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12013707411) (lf 3473791) (lf 140753326932028) (lf 12013707411)) (node (lf 141300197744825) (lf 16912449632) (lf 141300197744825) (lf 141300197744825)) (node (lf 1728715) (lf 17181696160) (lf 1728715) (lf 1728715)) (node (lf 1135041812513980628) (lf 8560226075896518934540) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 8191210140627843104918) (lf 954870335600754742) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 110514274869385) (lf 927847084408291392) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852564517) (lf 1062965522348212272) (lf 7852564517) (lf 7852564517)) (node (lf 140204578889919) (lf 140748495519780) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 1597579) (lf 3277107) (lf 1153052357497307172) (lf 1597579)) (node (lf 1450033) (lf 109961766567966) (lf 1450033) (lf 1450033)) (node (lf 8781650092566125297862) (lf 9372081028500401651824) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104127639725) (lf 140753462091886) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13624270987) (lf 3342691) (lf 1153052358302613552) (lf 13624270987)) (node (lf 4228358187) (lf 16912842876) (lf 4228358187) (lf 4228358187)) (node (lf 974871) (lf 1004396184921784334) (lf 974871) (lf 974871)) (node (lf 141303419363561) (lf 7674701293364533772296) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 450583) (lf 918841536971112478) (lf 8560226106682844512324) (lf 450583)) (node (lf 614467) (lf 113261241368654) (lf 614467) (lf 614467)) (node (lf 1810645) (lf 950352991003951142) (lf 1810645) (lf 1810645)) (node (lf 66528440295481) (lf 936836692953399310) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 160535408844834) (lf 105564055994432) (lf 160535408844834) (lf 160535408844834)) (node (lf 8560226109437932765320) (lf 9372081002112122585152) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7047274567) (lf 1098994319501459506) (lf 7047274567) (lf 7047274567)) (node (lf 141304291786944) (lf 828759099197292592) (lf 141304291786944) (lf 141304291786944)))) (node (node (node (lf 11074084997) (lf 3506497) (lf 7674638261661448142890) (lf 11074084997)) (node (lf 12013838485) (lf 9297978755151535980574) (lf 12013838485) (lf 12013838485)) (node (lf 53331750395977) (lf 116007604027400) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298226494919463764140) (lf 6789068426640514777096) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 2080497675) (lf 3342703) (lf 140749836877880) (lf 2080497675)) (node (lf 1564735) (lf 12885688384) (lf 1564735) (lf 1564735)) (node (lf 9076798002143725928598) (lf 1004396185324437524) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 9445818464107210014896) (lf 639588116927201292) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1269787) (lf 12886237248) (lf 1153052362060709992) (lf 1269787)) (node (lf 125907571875973) (lf 9298059833138968330294) (lf 125907571875973) (lf 125907571875973)) (node (lf 843877) (lf 950356289807319082) (lf 843877) (lf 843877)) (node (lf 17114816755) (lf 1153022669206519822) (lf 17114816755) (lf 17114816755))) (node (node (lf 1035927981061849222) (lf 1144024267454660680) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1679437) (lf 1080973869248675912) (lf 1679437) (lf 1679437)) (node (lf 66528037642343) (lf 122609505796156) (lf 66528037642343) (lf 66528037642343)) (node (lf 3244301) (lf 1044936279357980728) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9597689991) (lf 3293515) (lf 1153049059365027882) (lf 9597689991)) (node (lf 34638307581975) (lf 9298059819944828796958) (lf 34638307581975) (lf 34638307581975)) (node (lf 1080978823360118984) (lf 122606285062156) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 132507192058063) (lf 738665109706276872) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 5435940877) (lf 3449251) (lf 1071961172301299772) (lf 5435940877)) (node (lf 140200686117023) (lf 13691191372) (lf 140200686117023) (lf 140200686117023)) (node (lf 761883) (lf 122606956314666) (lf 761883) (lf 761883)) (node (lf 66528306159701) (lf 6789194529629104635916) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 87971266199692) (lf 16913031292) (lf 87971266199692) (lf 87971266199692)) (node (lf 13490512007) (lf 1135007169977778230) (lf 13490512007) (lf 13490512007)) (node (lf 1990891) (lf 1071972721200316458) (lf 1990891) (lf 1990891)) (node (lf 1153060609606910172) (lf 1062937482922655764) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 792728653582860428) (lf 1080980469741125716) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912724082829) (lf 9372026965513663807564) (lf 114912724082829) (lf 114912724082829)) (node (lf 1925227) (lf 1062972120357503038) (lf 1925227) (lf 1925227)) (node (lf 3424537) (lf 140750240350270) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162411) (lf 8707691955289546227748) (lf 77978150488493595035746308)) (node (lf 16040583339) (lf 1144046255204073507) (lf 16040583339) (lf 16040583339)) (node (lf 61028331806735) (lf 9372026969911710318676) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129722662989) (lf 140752455336016) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 1138699) (lf 3318163) (lf 8781505959779352690736) (lf 1138699)) (node (lf 9076626847213796245654) (lf 1134993975838441502) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704470204565) (lf 1062965519932293132) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129722695761) (lf 7674674271766769500168) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1220629) (lf 139651063988259) (lf 1153029269497610302) (lf 1220629)) (node (lf 106115288670369) (lf 139654083887216) (lf 106115288670369) (lf 106115288670369)) (node (lf 1663131) (lf 1004399484933111844) (lf 1663131) (lf 1663131)) (node (lf 8121147495) (lf 1153049057351761932) (lf 8121147495) (lf 8121147495))) (node (node (lf 12953329823) (lf 1080971125167358006) (lf 12953329823) (lf 12953329823)) (node (lf 119311039013061) (lf 954868682172563520) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638241477) (lf 1099000916437008432) (lf 15638241477) (lf 15638241477)) (node (lf 9445881521099733975230) (lf 140748629737510) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 872488965) (lf 3506487) (lf 792724797909237798) (lf 872488965)) (node (lf 16174686381) (lf 10603986974) (lf 16174686381) (lf 16174686381)) (node (lf 8781650092016033906830) (lf 1004380791356112904) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057823917) (lf 6789032397843495747592) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5167489035) (lf 3309929) (lf 1062947375842558002) (lf 5167489035)) (node (lf 4094058523) (lf 112162400469046) (lf 4094058523) (lf 4094058523)) (node (lf 1777863) (lf 122605076447246) (lf 1777863) (lf 1777863)) (node (lf 141303419363505) (lf 8560226073697495678984) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 12282159251) (lf 1080950779504255006) (lf 1153051260133146692) (lf 12282159251)) (node (lf 1613893) (lf 7600923349557583544374) (lf 1613893) (lf 1613893)) (node (lf 1826911) (lf 116009617293350) (lf 1826911) (lf 1826911)) (node (lf 13872496543863466033208) (lf 1153011674090078222) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 15369347237) (lf 1144021520621748288) (lf 15369347237) (lf 15369347237)) (node (lf 1663051) (lf 918844283200045128) (lf 1663051) (lf 1663051)) (node (lf 7986798631) (lf 950367285863284792) (lf 7986798631) (lf 7986798631)) (node (lf 3195139) (lf 1044931881311469616) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221601413) (lf 3195205) (lf 8707691958588081111082) (lf 13221601413)) (node (lf 16443187365) (lf 7822284265248361283614) (lf 16443187365) (lf 16443187365)) (node (lf 6510223437) (lf 950373879711924232) (lf 6510223437) (lf 6510223437)) (node (lf 62129856897103) (lf 765699906710355976) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 43432789794823) (lf 3506545) (lf 1153029269094957112) (lf 43432789794823)) (node (lf 35738356211743) (lf 139650862661696) (lf 35738356211743) (lf 35738356211743)) (node (lf 8120901717) (lf 116008409333780) (lf 8120901717) (lf 8120901717)) (node (lf 9445818463007429755056) (lf 1152999579327774732) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1302683) (lf 13691543628) (lf 1153055660998295662) (lf 1302683)) (node (lf 7822338331541218279556) (lf 918834387595395126) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 942187) (lf 116009885728810) (lf 942187) (lf 942187)) (node (lf 68727732019261) (lf 7674701296663068655630) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 15772000427) (lf 112161125564492) (lf 15772000427) (lf 15772000427)) (node (lf 59928820162629) (lf 1135017065582624840) (lf 59928820162629) (lf 59928820162629)) (node (lf 13282160193960349040712) (lf 129757338239036) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3162383) (lf 104464342564924) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10134610055) (lf 3457357) (lf 1153019372953288752) (lf 10134610055)) (node (lf 105015777091763) (lf 9298077834343338311710) (lf 105015777091763) (lf 105015777091763)) (node (lf 696403) (lf 1004396184787566604) (lf 696403) (lf 696403)) (node (lf 16175194319) (lf 747672308961034248) (lf 16175194319) (lf 16175194319))) (node (node (lf 3288440841) (lf 3187075) (lf 1062957271447273532) (lf 3288440841)) (node (lf 17114325151) (lf 13825212494) (lf 17114325151) (lf 17114325151)) (node (lf 1007691) (lf 122607895838776) (lf 1007691) (lf 1007691)) (node (lf 68727329300565) (lf 9002803818478277361676) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 120957017686156) (lf 109964250415176) (lf 120957017686156) (lf 120957017686156)) (node (lf 1646665) (lf 1135007169977974838) (lf 1646665) (lf 1646665)) (node (lf 1990819) (lf 140751649718314) (lf 1990819) (lf 1990819)) (node (lf 69826975227967) (lf 8707691946493453205524) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1062944631225090188) (lf 1135023667417153620) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130306155323589) (lf 954876378753957966) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449960491) (lf 950373883738456132) (lf 7449960491) (lf 7449960491)) (node (lf 3408159) (lf 1062963872007028816) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1335429) (lf 3309867) (lf 1071946878650122276) (lf 1335429)) (node (lf 16040386703) (lf 138551552344184) (lf 16040386703) (lf 16040386703)) (node (lf 100948774286038799349235726) (lf 131949449314400) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13429734148749317144652) (lf 1099005866588143720) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 2885902347) (lf 3473761) (lf 8707800048277673082928) (lf 2885902347)) (node (lf 4362543159) (lf 12886310976) (lf 4362543159) (lf 4362543159)) (node (lf 9003002017000365523092) (lf 1099000914021089292) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13577312605488510992464) (lf 9002839845076273135624) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1220755) (lf 13087522846) (lf 1153035866567475262) (lf 1220755)) (node (lf 869299194036617376) (lf 100067101638710) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 6510321749) (lf 1004410480049553444) (lf 6510321749) (lf 6510321749)) (node (lf 8523800631) (lf 747685508603494414) (lf 8523800631) (lf 8523800631))) (node (node (lf 352291) (lf 900827140743299136) (lf 352291) (lf 352291)) (node (lf 119310502109321) (lf 105561170116672) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906676901) (lf 116010422599730) (lf 15906676901) (lf 15906676901)) (node (lf 141304359002353) (lf 855777398426681386) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1409392645) (lf 3195197) (lf 1062940778772791334) (lf 1409392645)) (node (lf 1466419) (lf 139648580960286) (lf 1466419) (lf 1466419)) (node (lf 62127843434573) (lf 950352988990685192) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104127590605) (lf 1152998479547695112) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13758472331) (lf 3244397) (lf 1153029268692303922) (lf 13758472331)) (node (lf 4228276267) (lf 131953610063926) (lf 4228276267) (lf 4228276267)) (node (lf 2023635) (lf 1004417075643023374) (lf 2023635) (lf 2023635)) (node (lf 132507057856689) (lf 1153035862943596552) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3825393685) (lf 1135014319085289502) (lf 8781695128555888640080) (lf 3825393685)) (node (lf 97926681079912863791333380) (lf 9298023804341949300790) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 778271) (lf 1004410480183771174) (lf 778271) (lf 778271)) (node (lf 2056315) (lf 6789194530728616263694) (lf 2056315) (lf 2056315))) (node (node (lf 1324114369164140578) (lf 954873077803057187) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 7181295691) (lf 8855365006862502707272) (lf 7181295691) (lf 7181295691)) (node (lf 15638257863) (lf 140749837066296) (lf 15638257863) (lf 15638257863)) (node (lf 3260675) (lf 97867272781874) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1105927) (lf 3342661) (lf 140748897353770) (lf 1105927)) (node (lf 134152768077988) (lf 9298023791147809767454) (lf 134152768077988) (lf 134152768077988)) (node (lf 7583965257) (lf 1062972116733624328) (lf 7583965257) (lf 7583965257)) (node (lf 13503521126143666995278) (lf 87970057519112) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 13892706443) (lf 3178869) (lf 8707908139066776682552) (lf 13892706443)) (node (lf 8523341879) (lf 131954818023496) (lf 8523341879) (lf 8523341879)) (node (lf 794713) (lf 1044951121959649300) (lf 794713) (lf 794713)) (node (lf 16846332147) (lf 855771899526365196) (lf 16846332147) (lf 16846332147))) (node (node (lf 10671579275) (lf 14228676692) (lf 10671579275) (lf 10671579275)) (node (lf 1630279) (lf 9298086854736732602422) (lf 1630279) (lf 1630279)) (node (lf 1925349) (lf 950367284923760682) (lf 1925349) (lf 1925349)) (node (lf 14020088513050138345532) (lf 8707800029585975410702) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 130304007577771) (lf 112163273244748) (lf 130304007577771) (lf 130304007577771)) (node (lf 51132458639373) (lf 9298086866831360507980) (lf 51132458639373) (lf 51132458639373)) (node (lf 132506789404873) (lf 17180549180) (lf 132506789404873) (lf 132506789404873)) (node (lf 3440913) (lf 129753110380604) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13356032135) (lf 3457359) (lf 8707691961886615994416) (lf 13356032135)) (node (lf 105015777091751) (lf 954849988864278558) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728707) (lf 950357387305697292) (lf 1728707) (lf 1728707)) (node (lf 140203773452495) (lf 1153014972222357512) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1225023080049508360) (lf 3416479) (lf 1071971067906097212) (lf 1225023080049508360)) (node (lf 35738356260913) (lf 139651802185806) (lf 35738356260913) (lf 35738356260913)) (node (lf 1827037) (lf 114359947386960) (lf 1827037) (lf 1827037)) (node (lf 13724936103172250566740) (lf 7674674273965792755724) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10551960982613777399822) (lf 131954482970736) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 57729259970569) (lf 7600977398250670227520) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315726437) (lf 950360688256548912) (lf 7315726437) (lf 7315726437)) (node (lf 14093884494345342271550) (lf 140747420958740) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 11879669903) (lf 10939727968) (lf 11879669903) (lf 11879669903)) (node (lf 130306155323533) (lf 1135020364117311566) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726091) (lf 1062972120760156228) (lf 15906726091) (lf 15906726091)) (node (lf 3522847) (lf 140753058922600) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335431) (lf 3244337) (lf 1153029267752779812) (lf 1335431)) (node (lf 1071953479747289230) (lf 1144052856904466556) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 131405666967755) (lf 139646433427552) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104396091627) (lf 1099008065611399276) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11476770955) (lf 3162467) (lf 8781695110963702595632) (lf 11476770955)) (node (lf 1405189058732695606) (lf 14228488276) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 680007) (lf 122606285078542) (lf 680007) (lf 680007)) (node (lf 132507192107241) (lf 1044909887320457224) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1745045) (lf 864780749256523806) (lf 8781713133058793504830) (lf 1745045)) (node (lf 1153027619828400288) (lf 954873083708735560) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 8389369941) (lf 1062972118612672548) (lf 8389369941) (lf 8389369941)) (node (lf 17114783927) (lf 828750301896310798) (lf 17114783927) (lf 17114783927))) (node (node (lf 1400995) (lf 954870336271843392) (lf 1400995) (lf 1400995)) (node (lf 128107132035209) (lf 9298239982621621616704) (lf 128107132035209) (lf 128107132035209)) (node (lf 9003074085041038983332) (lf 950373882530496562) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 141304291885296) (lf 1071950180540858410) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 4630683653) (lf 3375425) (lf 1153025969352065062) (lf 4630683653)) (node (lf 1089971177395601554) (lf 7527091324072197799966) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 5436465225) (lf 828737103797354504) (lf 5436465225) (lf 5436465225)) (node (lf 9298240007368016167116) (lf 639585917903945736) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 112711552835717) (lf 3162479) (lf 1153051258925187122) (lf 112711552835717)) (node (lf 11585104751533024952346) (lf 109964048269376) (lf 11585104751533024952346) (lf 11585104751533024952346)) (node (lf 1826967) (lf 1098994317085540366) (lf 1826967) (lf 1826967)) (node (lf 141303419314385) (lf 720654015100207116) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1261056275651919880) (lf 12214255651) (lf 1153052360450097232) (lf 1261056275651919880)) (node (lf 125907840344261) (lf 7822320307239519846454) (lf 125907840344261) (lf 125907840344261)) (node (lf 12986944728738600517712) (lf 1062965521677123622) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1007723) (lf 1153018271159943182) (lf 1007723) (lf 1007723))) (node (node (lf 12282290311) (lf 1080973874818842696) (lf 12282290311) (lf 12282290311)) (node (lf 13758980235) (lf 954873078608461896) (lf 13758980235) (lf 13758980235)) (node (lf 16577781927) (lf 122608297689148) (lf 16577781927) (lf 16577781927)) (node (lf 3326211) (lf 140749435043890) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2617368583) (lf 3375433) (lf 8560226092389193351210) (lf 2617368583)) (node (lf 1499191) (lf 7822320294045380313118) (lf 1499191) (lf 1499191)) (node (lf 132505178595529) (lf 140751649439752) (lf 132505178595529) (lf 132505178595529)) (node (lf 140203907735787) (lf 1062937482117349384) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 13892837519) (lf 3252619) (lf 1153052358839484472) (lf 13892837519)) (node (lf 106115691372703) (lf 113263388508236) (lf 106115691372703) (lf 106115691372703)) (node (lf 14564368585) (lf 1098994317488193556) (lf 14564368585) (lf 14564368585)) (node (lf 16846315699) (lf 7674593209172499939340) (lf 16846315699) (lf 16846315699))) (node (node (lf 10805747853) (lf 16107724912) (lf 10805747853) (lf 10805747853)) (node (lf 5302181895) (lf 9298113876334496874550) (lf 5302181895) (lf 5302181895)) (node (lf 1925351) (lf 1044951123436044330) (lf 1925351) (lf 1925351)) (node (lf 141304224653533) (lf 1153051256509267982) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 97318390243469) (lf 113262784675918) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827885064449117683724) (lf 1135019264605683788) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1080992019110461640) (lf 1004410481794383934) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3277077) (lf 882809991307231294) (lf 3277077) (lf 3277077)))) (node (node (node (lf 73733) (lf 3490133) (lf 1044931877553012784) (lf 73733)) (node (lf 105015642841255) (lf 9371900839435329765406) (lf 105015642841255) (lf 105015642841255)) (node (lf 64327672045589) (lf 122604942229516) (lf 64327672045589) (lf 64327672045589)) (node (lf 9372026984762366017742) (lf 7674638242969750470664) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1225023082331209736) (lf 3359103) (lf 1071984262045827132) (lf 1225023082331209736)) (node (lf 1441187619047702576) (lf 138552693194836) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1810587) (lf 129757338665068) (lf 1810587) (lf 1810587)) (node (lf 139104664461525) (lf 140746884087820) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 105014166282391) (lf 864791194952532022) (lf 105014166282391) (lf 105014166282391)) (node (lf 99135754527527676485877768) (lf 9371864829330008408128) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7852630117) (lf 1004407182319927344) (lf 7852630117) (lf 7852630117)) (node (lf 141304358985919) (lf 792723705108496420) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 16040468647) (lf 138551552344160) (lf 16040468647) (lf 16040468647)) (node (lf 130306960629901) (lf 1135020364117508174) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040943787) (lf 1062965524495695952) (lf 16040943787) (lf 16040943787)) (node (lf 3260709) (lf 140753461575790) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 90119) (lf 3227943) (lf 792723698397610020) (lf 90119)) (node (lf 11476983951) (lf 1135039058432458864) (lf 11476983951) (lf 11476983951)) (node (lf 8707854107422429315212) (lf 1144030862041153620) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129722712141) (lf 140751447679056) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 109960357789828) (lf 3440987) (lf 7674701315354766327856) (lf 109960357789828)) (node (lf 7010591510958326464662) (lf 1080950780041494558) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762974708232082422267924) (lf 950373879980359692) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 62129856913489) (lf 828737102253850632) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12013723795) (lf 3506559) (lf 140753461166140) (lf 12013723795)) (node (lf 106115691323553) (lf 17046683744) (lf 106115691323553) (lf 106115691323553)) (node (lf 2056403) (lf 1004393987374891044) (lf 2056403) (lf 2056403)) (node (lf 2023543) (lf 8707800028486463782924) (lf 2023543) (lf 2023543))) (node (node (lf 8191210140627843104910) (lf 100066497658934) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 128107132035271) (lf 9298086860234290741312) (lf 128107132035271) (lf 128107132035271)) (node (lf 6778560549) (lf 1062972119417978928) (lf 6778560549) (lf 6778560549)) (node (lf 140204578824383) (lf 792724804620124198) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 1597587) (lf 3359031) (lf 765703200144965670) (lf 1597587)) (node (lf 7583834161) (lf 112160789856286) (lf 7583834161) (lf 7583834161)) (node (lf 8191291231262545068174) (lf 1144052852273938552) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 130307900154029) (lf 5239505895649074839560) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13624500363) (lf 3178857) (lf 1153055656837546032) (lf 13624500363)) (node (lf 4228358171) (lf 17047060606) (lf 4228358171) (lf 4228358171)) (node (lf 103367511432038938879508502) (lf 1004399483456716814) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 132507192074449) (lf 1153025967338799112) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 2080563219) (lf 954870333990141982) (lf 1153035866970128452) (lf 2080563219)) (node (lf 1614019) (lf 131952938975328) (lf 1614019) (lf 1614019)) (node (lf 16980353229) (lf 1004396186532397094) (lf 16980353229) (lf 16980353229)) (node (lf 66528306077753) (lf 1062937482520002574) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1315106069256880132) (lf 107215269593152) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8560262138234951729288) (lf 7600977402648716738632) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7047274535) (lf 140752455090226) (lf 7047274535) (lf 7047274535)) (node (lf 141304157569216) (lf 96767761154096) (lf 141304157569216) (lf 141304157569216)))) (node (node (node (lf 13221568645) (lf 3522881) (lf 1153018273038991402) (lf 13221568645)) (node (lf 16443138213) (lf 9371765731446508404766) (lf 16443138213) (lf 16443138213)) (node (lf 62127843418185) (lf 122604673794056) (lf 62127843418185) (lf 62127843418185)) (node (lf 9298240007367613317292) (lf 666607515668217864) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 2080497671) (lf 3375473) (lf 7674701319752812838968) (lf 2080497671)) (node (lf 4362592311) (lf 131954281152576) (lf 4362592311) (lf 4362592311)) (node (lf 1777753) (lf 792714903848091668) (lf 1777753) (lf 1777753)) (node (lf 8892402629997261095088) (lf 7010402336126691033100) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 253979) (lf 12885450816) (lf 1153055660595642472) (lf 253979)) (node (lf 125908377247941) (lf 9371846809433940754486) (lf 125908377247941) (lf 125908377247941)) (node (lf 876645) (lf 1004399485335765034) (lf 876645) (lf 876645)) (node (lf 17114816747) (lf 936826793187835918) (lf 17114816747) (lf 17114816747))) (node (node (lf 1400875) (lf 1144024269602144328) (lf 1400875) (lf 1400875)) (node (lf 59928820162635) (lf 1144024264971386952) (lf 59928820162635) (lf 59928820162635)) (node (lf 66528037642341) (lf 127557509644348) (lf 66528037642341) (lf 66528037642341)) (node (lf 3260685) (lf 1062950677867495480) (lf 3260685) (lf 3260685)))) (node (node (node (lf 10134560903) (lf 3375437) (lf 9003074050948594499626) (lf 10134560903)) (node (lf 93696104730989123407855638) (lf 918821191845249054) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 131955422773452) (lf 1004392886252634124) (lf 131955422773452) (lf 131955422773452)) (node (lf 16175194343) (lf 7674584199774221926408) (lf 16175194343) (lf 16175194343))) (node (node (lf 3288457225) (lf 3473785) (lf 140750239547452) (lf 3288457225)) (node (lf 12819292319) (lf 138552156323916) (lf 12819292319) (lf 12819292319)) (node (lf 778315) (lf 122607358967856) (lf 778315) (lf 778315)) (node (lf 68727597867109) (lf 792710504258076684) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 120957017735316) (lf 17046683683) (lf 120957017735316) (lf 120957017735316)) (node (lf 15503843527) (lf 1144014369366736950) (lf 15503843527) (lf 15503843527)) (node (lf 1925315) (lf 1071979318270083114) (lf 1925315) (lf 1925315)) (node (lf 1139548161054703836) (lf 140748226986004) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1062946280693907620) (lf 1080980471888609364) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 130305886871749) (lf 1135019264605880396) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449976939) (lf 1071979319612260414) (lf 7449976939) (lf 7449976939)) (node (lf 3490073) (lf 936856485370658884) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1106053) (lf 3195179) (lf 1153022670682914852) (lf 1106053)) (node (lf 16040419471) (lf 1144046257687216240) (lf 16040419471) (lf 16040419471)) (node (lf 61028197556295) (lf 1135023662652391508) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727060930637) (lf 1062977069569114216) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1006739467) (lf 3375457) (lf 1153025970023153712) (lf 1006739467)) (node (lf 9076653869361651826838) (lf 1144001175227400222) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002018649834406084) (lf 1062972117002059788) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129722695729) (lf 8560117987306438590472) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5704425491) (lf 10603487262) (lf 8560226103384309628990) (lf 5704425491)) (node (lf 141300197695665) (lf 16912449656) (lf 141300197695665) (lf 141300197695665)) (node (lf 2056347) (lf 116009483075620) (lf 2056347) (lf 2056347)) (node (lf 8121147447) (lf 9003074034455920082956) (lf 8121147447) (lf 8121147447))) (node (node (lf 12886220958) (lf 107214598504502) (lf 12886220958) (lf 12886220958)) (node (lf 128107132035269) (lf 9298113881832055013440) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241445) (lf 140751649767472) (lf 15638241445) (lf 15638241445)) (node (lf 9445881521099197104318) (lf 792727003643379754) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1409359877) (lf 3309881) (lf 1153018272770555942) (lf 1409359877)) (node (lf 16174817457) (lf 131951999451166) (lf 16174817457) (lf 16174817457)) (node (lf 1712209) (lf 1004384089891045384) (lf 1712209) (lf 1712209)) (node (lf 139104396091597) (lf 630578718649188360) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 5167489029) (lf 3342697) (lf 140749434224690) (lf 5167489029)) (node (lf 8254890035) (lf 113261912113206) (lf 8254890035) (lf 8254890035)) (node (lf 2023641) (lf 1004407180038225934) (lf 2023641) (lf 2023641)) (node (lf 132507191877809) (lf 8707800026287440527368) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10671546503) (lf 1080971123556745246) (lf 1153052359644790852) (lf 10671546503)) (node (lf 46734412161093) (lf 7822284278442500816950) (lf 46734412161093) (lf 46734412161093)) (node (lf 794719) (lf 122606687060006) (lf 794719) (lf 794719)) (node (lf 113643491687329514818043960) (lf 7674593210272011567118) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1026915284114751620) (lf 918844286085726280) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5302231115) (lf 9298077857433082495048) (lf 5302231115) (lf 5302231115)) (node (lf 6912794663) (lf 1062965522885083192) (lf 6912794663) (lf 6912794663)) (node (lf 3219847) (lf 1062946279820984368) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074183301) (lf 3227973) (lf 1153022671085568042) (lf 11074183301)) (node (lf 16443187349) (lf 864777996316704798) (lf 16443187349) (lf 16443187349)) (node (lf 7583965261) (lf 936823495659749384) (lf 7583965261) (lf 7583965261)) (node (lf 69826572574799) (lf 792721504474628104) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 9961593097067773902854) (lf 3359091) (lf 8560226100085774745656) (lf 9961593097067773902854)) (node (lf 69823350956087) (lf 113263120072776) (lf 69823350956087) (lf 69823350956087)) (node (lf 729173) (lf 1004410478975811604) (lf 729173) (lf 729173)) (node (lf 7852679219) (lf 792721504743063564) (lf 7852679219) (lf 7852679219))) (node (node (lf 1269907) (lf 13691805772) (lf 1269907) (lf 1269907)) (node (lf 8412634141899923931268) (lf 9298077847537477845046) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 876611) (lf 122606955495466) (lf 876611) (lf 876611)) (node (lf 68727329366077) (lf 1153025967741452302) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1053936882281627786) (lf 112163273048140) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 44535388872717) (lf 1144024264971583560) (lf 44535388872717) (lf 44535388872717)) (node (lf 13282196222757368004680) (lf 130856044576828) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3293455) (lf 107762877497404) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11208351879) (lf 3490125) (lf 7010591507102250238000) (lf 11208351879)) (node (lf 101717107957927) (lf 7822347315643144585246) (lf 101717107957927) (lf 101717107957927)) (node (lf 942163) (lf 792710505801580556) (lf 942163) (lf 942163)) (node (lf 140203773485263) (lf 7674593206973476683784) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 5435924489) (lf 3219847) (lf 140750642249788) (lf 5435924489)) (node (lf 1144019871287656606) (lf 131955220676686) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 614427) (lf 14161281084) (lf 614427) (lf 614427)) (node (lf 13724936103172250681444) (lf 1153018271025725452) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1302559) (lf 112163273670732) (lf 1302559) (lf 1302559)) (node (lf 57729259987013) (lf 1144014369366933558) (lf 57729259987013) (lf 57729259987013)) (node (lf 1597603) (lf 140752455024682) (lf 1597603) (lf 1597603)) (node (lf 14093884496544902529118) (lf 1153022669609173012) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1062946280693858444) (lf 1144030866671910996) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 114912724033677) (lf 9298113889528636407886) (lf 114912724033677) (lf 114912724033677)) (node (lf 7181262891) (lf 1044951125180874820) (lf 7181262891) (lf 7181262891)) (node (lf 3440927) (lf 1071971071261786192) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1597573) (lf 3326251) (lf 140748494700580) (lf 1597573)) (node (lf 16040583311) (lf 139646433427491) (lf 16040583311) (lf 16040583311)) (node (lf 100949364644900102929465358) (lf 1135039055815114848) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13429788193594314408012) (lf 1099005867393450088) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 5033517067) (lf 3490145) (lf 8781587024572645507120) (lf 5033517067)) (node (lf 66524816023607) (lf 13423181896) (lf 66524816023607) (lf 66524816023607)) (node (lf 729159) (lf 140751649472524) (lf 729159) (lf 729159)) (node (lf 13577312605488510795824) (lf 1153022668803866632) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14295408787) (lf 107213927727134) (lf 8707908142365311565886) (lf 14295408787)) (node (lf 1153027620231119024) (lf 1080963977670688822) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6510321741) (lf 950373881590972452) (lf 6510321741) (lf 6510321741)) (node (lf 17114783987) (lf 765699907113009166) (lf 17114783987) (lf 17114783987))) (node (node (lf 417827) (lf 918839888039215168) (lf 417827) (lf 417827)) (node (lf 128106595131529) (lf 1135012667535917120) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443547845) (lf 1004407182454145074) (lf 16443547845) (lf 16443547845)) (node (lf 141304359002305) (lf 936842191719497770) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 2483134469) (lf 3244349) (lf 1071947978161750054) (lf 2483134469)) (node (lf 11289920813158002606098) (lf 1144008873956327454) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 5436465229) (lf 1004396184519131144) (lf 5436465229) (lf 5436465229)) (node (lf 139104127590573) (lf 720654014831771656) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 112711552835723) (lf 3260781) (lf 8560226096787239862322) (lf 112711552835723)) (node (lf 4228210715) (lf 12214796342) (lf 4228210715) (lf 4228210715)) (node (lf 1728663) (lf 1044957718626762766) (lf 1728663) (lf 1728663)) (node (lf 141303419347153) (lf 1153049057083326472) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 3825393673) (lf 1144021518340046878) (lf 1153049061915164752) (lf 3825393673)) (node (lf 97926681115941660810297348) (lf 9371810780636921724982) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1827023) (lf 950373881725190182) (lf 1827023) (lf 1827023)) (node (lf 8523849851) (lf 792711603769704462) (lf 8523849851) (lf 8523849851))) (node (node (lf 1324114368157466630) (lf 954873077803057219) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 99740291179273090748661770) (lf 927851482454802504) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15638257831) (lf 140751649833016) (lf 15638257831) (lf 15638257831)) (node (lf 3285391) (lf 855781796473192498) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1006706695) (lf 3211591) (lf 8707718980185845383210) (lf 1006706695)) (node (lf 134152768077972) (lf 9371810767442782191646) (lf 134152768077972) (lf 134152768077972)) (node (lf 7584096337) (lf 1071979315988381704) (lf 7584096337) (lf 7584096337)) (node (lf 13503584177088541573198) (lf 855771899257929736) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 10671480967) (lf 3228021) (lf 1153049060304551992) (lf 10671480967)) (node (lf 8523341855) (lf 13422755912) (lf 8523341855) (lf 8523341855)) (node (lf 8120901705) (lf 1044957719029415956) (lf 8120901705) (lf 8120901705)) (node (lf 16443662515) (lf 936836692819181580) (lf 16443662515) (lf 16443662515))) (node (node (lf 10805797013) (lf 1335392) (lf 10805797013) (lf 10805797013)) (node (lf 5302198343) (lf 954863183003811894) (lf 5302198343) (lf 5302198343)) (node (lf 1990885) (lf 1004410480452206634) (lf 1990885) (lf 1990885)) (node (lf 141304224768245) (lf 8781587005880947834894) (lf 141304224768245) (lf 141304224768245))) (node (node (lf 95119232770189) (lf 1135019267223158860) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928551661581) (lf 9371900864724097204300) (lf 59928551661581) (lf 59928551661581)) (node (lf 132506789388489) (lf 17181597756) (lf 132506789388489) (lf 132506789388489)) (node (lf 3457297) (lf 130852622024764) (lf 3457297) (lf 3457297)))) (node (node (node (lf 7305658333200028598407) (lf 3375445) (lf 1153022671488221232) (lf 7305658333200028598407)) (node (lf 105015777091735) (lf 8855392005370522796062) (lf 105015777091735) (lf 105015777091735)) (node (lf 1990867) (lf 1004400582834143244) (lf 1990867) (lf 1990867)) (node (lf 17114718439) (lf 6789194527430081380360) (lf 17114718439) (lf 17114718439))) (node (node (lf 10035389090457404407816) (lf 3441021) (lf 1098992666072973372) (lf 10035389090457404407816)) (node (lf 35738356228145) (lf 14227865684) (lf 35738356228145) (lf 35738356228145)) (node (lf 1810643) (lf 122609506451536) (lf 1810643) (lf 1810643)) (node (lf 139104664576213) (lf 1153022669072302092) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10551960982613777367054) (lf 13087637624) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 57729796874249) (lf 918839883542921280) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852597349) (lf 1004403883784994864) (lf 7852597349) (lf 7852597349)) (node (lf 115457101795695841518534718) (lf 1153029266679037972) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 16040468651) (lf 13087211616) (lf 16040468651) (lf 16040468651)) (node (lf 130306960629957) (lf 1144027563506270286) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726059) (lf 1098994320709419076) (lf 15906726059) (lf 15906726059)) (node (lf 3178789) (lf 1071986464424575084) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597575) (lf 3326257) (lf 1153035864822644772) (lf 1597575)) (node (lf 1071961176731369614) (lf 11544018974) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 114912858300559) (lf 1144052852273938528) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507057873101) (lf 1099008066416705644) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13624254603) (lf 3195235) (lf 1153049059767681072) (lf 13624254603)) (node (lf 12953526455) (lf 1409120) (lf 12953526455) (lf 12953526455)) (node (lf 679959) (lf 1004392886386851854) (lf 679959) (lf 679959)) (node (lf 141303419363565) (lf 1062924286098374664) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 14295408773) (lf 878307491057238046) (lf 9003074061943710777406) (lf 14295408773)) (node (lf 1597507) (lf 954875282731991116) (lf 1597507) (lf 1597507)) (node (lf 8389369933) (lf 1071979317867429924) (lf 8389369933) (lf 8389369933)) (node (lf 16577781943) (lf 87970460172302) (lf 16577781943) (lf 16577781943))) (node (node (lf 1466531) (lf 105564055797824) (lf 1466531) (lf 1466531)) (node (lf 128107668906121) (lf 9372026958916594040896) (lf 128107668906121) (lf 128107668906121)) (node (lf 1892455) (lf 1044951123972915250) (lf 1892455) (lf 1892455)) (node (lf 1157564759124345024) (lf 1098971778305130538) (lf 1157564759124345024) (lf 1157564759124345024)))) (node (node (node (lf 4630814725) (lf 3408193) (lf 1153035864956862502) (lf 4630814725)) (node (lf 12416606373) (lf 7822239229252087496734) (lf 12416606373) (lf 12416606373)) (node (lf 62128917192783) (lf 950360685572194312) (lf 62128917192783) (lf 62128917192783)) (node (lf 9298240007368016167084) (lf 7010402333927667777544) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 13758734477) (lf 3211631) (lf 855785088431390776) (lf 13758734477)) (node (lf 11585104750432842235930) (lf 112163071557696) (lf 11585104750432842235930) (lf 11585104750432842235930)) (node (lf 2023623) (lf 140751649488910) (lf 2023623) (lf 2023623)) (node (lf 141303419314353) (lf 6272532573176966791180) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1261056277933637652) (lf 12215148598) (lf 1153055658985029712) (lf 1261056277933637652)) (node (lf 112713432342661) (lf 900819987475267638) (lf 112713432342661) (lf 112713432342661)) (node (lf 12986944728738600517712) (lf 1062972118746890278) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17114833147) (lf 7674647253467540111374) (lf 17114833147) (lf 17114833147))) (node (node (lf 15503646887) (lf 109962102505544) (lf 15503646887) (lf 15503646887)) (node (lf 15772278987) (lf 8855392028460266979400) (lf 15772278987) (lf 15772278987)) (node (lf 15503777959) (lf 116011630624828) (lf 15503777959) (lf 15503777959)) (node (lf 3350935) (lf 101165807665208) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764852231) (lf 3408201) (lf 8707800044979138199594) (lf 4764852231)) (node (lf 31339772796967) (lf 900806793335734302) (lf 31339772796967) (lf 31339772796967)) (node (lf 132505178579145) (lf 1004380791624548364) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192090831) (lf 1098966279136378888) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 927828394254614662) (lf 3375481) (lf 1153055657374416952) (lf 927828394254614662)) (node (lf 140200686117047) (lf 116561923440716) (lf 140200686117047) (lf 140200686117047)) (node (lf 14564360392) (lf 122606553661476) (lf 14564360392) (lf 14564360392)) (node (lf 9224480056519836713138) (lf 1153012773467504652) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14832378005) (lf 1335416) (lf 14832378005) (lf 14832378005)) (node (lf 98531217785703672605851654) (lf 9371900852629469298742) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990887) (lf 1044957720505810986) (lf 1990887) (lf 1990887)) (node (lf 139104664527069) (lf 1153052356020912142) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 130304007577765) (lf 113260637388878) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114947084) (lf 1144026463994642508) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 128108541542600) (lf 950373883335802942) (lf 128108541542600) (lf 128108541542600)) (node (lf 3293461) (lf 936853186835775550) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4899020805) (lf 3359063) (lf 1062946276330930224) (lf 4899020805)) (node (lf 105015642841239) (lf 1080950779504492574) (lf 105015642841239) (lf 105015642841239)) (node (lf 64327135043605) (lf 950363984375562252) (lf 64327135043605) (lf 64327135043605)) (node (lf 1974385) (lf 1153018270757289992) (lf 1974385) (lf 1974385))) (node (node (lf 1204243) (lf 3383707) (lf 140753058463804) (lf 1204243)) (node (lf 1441187619047669808) (lf 139652204838996) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1827019) (lf 130856850292846) (lf 1827019) (lf 1827019)) (node (lf 16980549861) (lf 7674701295563557027852) (lf 16980549861) (lf 16980549861))) (node (node (lf 105014166282383) (lf 878307492667850806) (lf 105014166282383) (lf 105014166282383)) (node (lf 99135754527527676485861384) (lf 7822347334334842257472) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7315693637) (lf 950367285326413872) (lf 7315693637) (lf 7315693637)) (node (lf 141304358953199) (lf 90170691387428) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 12819243151) (lf 139651063988320) (lf 12819243151) (lf 12819243151)) (node (lf 8707854109071898132676) (lf 1144027563506466894) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16846250155) (lf 1062972121565462608) (lf 16846250155) (lf 16846250155)) (node (lf 3309861) (lf 140753864228980) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 155655) (lf 3309863) (lf 1153018272636338212) (lf 155655)) (node (lf 16040419495) (lf 1135039055815114819) (lf 16040419495) (lf 16040419495)) (node (lf 8707854109071898083468) (lf 1080980466855444564) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68726792478797) (lf 140751650029648) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 13422895238) (lf 3473755) (lf 8560145030894435418160) (lf 13422895238)) (node (lf 9076653869361651925158) (lf 9298239963929923944478) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704738771141) (lf 1004417075508805644) (lf 134704738771141) (lf 134704738771141)) (node (lf 62129856913457) (lf 7010591485112017682440) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12013756563) (lf 3539327) (lf 140753863868476) (lf 12013756563)) (node (lf 141300197744817) (lf 16107110512) (lf 141300197744817) (lf 141300197744817)) (node (lf 1728667) (lf 950352990869733412) (lf 1728667) (lf 1728667)) (node (lf 8121147507) (lf 8781587004781436207116) (lf 8121147507) (lf 8121147507))) (node (node (lf 8191210140627843072142) (lf 107214598307894) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 114912455614601) (lf 9371873836529263165504) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906709733) (lf 1071979318672736304) (lf 15906709733) (lf 15906709733)) (node (lf 140204310388927) (lf 91270203015206) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 7158066364012550996100) (lf 3408183) (lf 7010528451209908797478) (lf 7158066364012550996100)) (node (lf 167133284139057) (lf 113260301500446) (lf 167133284139057) (lf 167133284139057)) (node (lf 8781650092566125297806) (lf 950336496316022792) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104396091621) (lf 720652915320127496) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7453250302387237781643) (lf 3211625) (lf 8707691962986127622194) (lf 7453250302387237781643)) (node (lf 8254906429) (lf 105565330604086) (lf 8254906429) (lf 8254906429)) (node (lf 1777875) (lf 950357387439915022) (lf 1777875) (lf 1777875)) (node (lf 132507192074417) (lf 7674728314962298044424) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3691241495) (lf 107212987695134) (lf 1153049061109858372) (lf 3691241495)) (node (lf 1630403) (lf 139649520484472) (lf 1630403) (lf 1630403)) (node (lf 1810637) (lf 1004399485067329574) (lf 1810637) (lf 1810637)) (node (lf 13872496543863466164312) (lf 1098966279539032078) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1315106069256880132) (lf 1135014321366990912) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8560262142083443769480) (lf 918844281589432392) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449927751) (lf 116010825252920) (lf 7449927751) (lf 7449927751)) (node (lf 3162371) (lf 855780696961564720) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000375941) (lf 3547567) (lf 8707664936990316838954) (lf 10000375941)) (node (lf 16443138197) (lf 7527136360068471586846) (lf 16443138197) (lf 16443138197)) (node (lf 5436448841) (lf 1004407179635572744) (lf 5436448841) (lf 5436448841)) (node (lf 1957999) (lf 7674512142180183867400) (lf 1957999) (lf 1957999))) (node (node (lf 5301854223) (lf 3457393) (lf 8707718987882426777656) (lf 5301854223)) (node (lf 4362592287) (lf 12885884992) (lf 4362592287) (lf 4362592287)) (node (lf 6510288981) (lf 950356288330924052) (lf 6510288981) (lf 6510288981)) (node (lf 9445818464107209818288) (lf 7674485122781442850828) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 221203) (lf 13087801408) (lf 1153052362329145452) (lf 221203)) (node (lf 125907840311429) (lf 918834385984782390) (lf 125907840311429) (lf 125907840311429)) (node (lf 876647) (lf 950357389318963242) (lf 876647) (lf 876647)) (node (lf 1144052860663513322) (lf 1062927584633257998) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 1342130965958639626) (lf 954875282128011340) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 59928551710789) (lf 1080973869785677896) (lf 59928551710789) (lf 59928551710789)) (node (lf 66528037642313) (lf 127558314950716) (lf 66528037642313) (lf 66528037642313)) (node (lf 3293453) (lf 1071957877122252856) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11208302727) (lf 3391821) (lf 1153051258388316202) (lf 11208302727)) (node (lf 93696104703966975552176150) (lf 8855355976573503766558) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 131955422773448) (lf 1004393985764278284) (lf 131955422773448) (lf 131955422773448)) (node (lf 140203907735759) (lf 1153011673687425032) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 5435940873) (lf 3506553) (lf 936856480001851452) (lf 5435940873)) (node (lf 17114325175) (lf 139651667968076) (lf 17114325175) (lf 17114325175)) (node (lf 680011) (lf 122607493185586) (lf 680011) (lf 680011)) (node (lf 68727597867093) (lf 7010555458514021908492) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 120957017735308) (lf 17046986878) (lf 120957017735308) (lf 120957017735308)) (node (lf 13893165191) (lf 9298239977124063477814) (lf 13893165191) (lf 13893165191)) (node (lf 1925283) (lf 1098994318964588586) (lf 1925283) (lf 1925283)) (node (lf 1153060609204256988) (lf 1153011674492731412) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 8707655931444491223180) (lf 116559172272212) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886871693) (lf 1144026463994839116) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315742795) (lf 1099000917376532542) (lf 7315742795) (lf 7315742795)) (node (lf 3522841) (lf 140750643003460) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1138821) (lf 3244331) (lf 936838887815741476) (lf 1138821)) (node (lf 12819161231) (lf 1144046259834699888) (lf 12819161231) (lf 12819161231)) (node (lf 61028197523471) (lf 1144030862041350228) (lf 61028197523471) (lf 61028197523471)) (node (lf 68726792429645) (lf 1062977070374420584) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 2885787659) (lf 3408225) (lf 1153029268558086192) (lf 2885787659)) (node (lf 9076653868811560468630) (lf 9372080983420424912926) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8117540287063797563540) (lf 1071979316256817164) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129722499121) (lf 8707691939896383438856) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5704425477) (lf 10940039198) (lf 8707800055974254477374) (lf 5704425477)) (node (lf 141300197695649) (lf 17046683768) (lf 141300197695649) (lf 141300197695649)) (node (lf 9224371956932425629850) (lf 122606552842276) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8523800691) (lf 1153051256375050252) (lf 8523800691) (lf 8523800691))) (node (node (lf 303139) (lf 1135014320695902262) (lf 303139) (lf 303139)) (node (lf 114912455598217) (lf 9371900858127027437632) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443613413) (lf 140752455073840) (lf 16443613413) (lf 16443613413)) (node (lf 9445881518900173848766) (lf 801734202898137130) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 2483101701) (lf 3359035) (lf 936839987327369254) (lf 2483101701)) (node (lf 132504104607917) (lf 10604183582) (lf 132504104607917) (lf 132504104607917)) (node (lf 44535523156041) (lf 1004392885984198664) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104396091565) (lf 7010393326728413020168) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1207006482449645572) (lf 3178861) (lf 8707718984583891894322) (lf 1207006482449645572)) (node (lf 4093992987) (lf 116560447045686) (lf 4093992987) (lf 4093992987)) (node (lf 1777815) (lf 950367283044712462) (lf 1777815) (lf 1777815)) (node (lf 141303419347177) (lf 8781587002582412951560) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12282224791) (lf 107212987891742) (lf 1153055658179723332) (lf 12282224791)) (node (lf 46734143692805) (lf 864791190456238134) (lf 46734143692805) (lf 46734143692805)) (node (lf 778319) (lf 1004407181648838694) (lf 778319) (lf 778319)) (node (lf 13872496543862660726840) (lf 7674611224670521081870) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1368103) (lf 918844288233209928) (lf 1368103) (lf 1368103)) (node (lf 7181279307) (lf 7822347338732888768584) (lf 7181279307) (lf 7181279307)) (node (lf 16040927463) (lf 1071979319209607224) (lf 16040927463) (lf 16040927463)) (node (lf 3227907) (lf 1071953479075741744) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221666949) (lf 3260741) (lf 936842186350624810) (lf 13221666949)) (node (lf 16443023509) (lf 8855301933377975222302) (lf 16443023509) (lf 16443023509)) (node (lf 62128917192777) (lf 1004417075240370184) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826438324303) (lf 801728703729385480) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10671480971) (lf 3391859) (lf 8707800052675719594040) (lf 10671480971)) (node (lf 69823350956063) (lf 116561655005256) (lf 69823350956063) (lf 69823350956063)) (node (lf 6510288969) (lf 950373880517230612) (lf 6510288969) (lf 6510288969)) (node (lf 111830139851395719213236274) (lf 828750301762093068) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1269899) (lf 13825761358) (lf 1269899) (lf 1269899)) (node (lf 8412670170696942895236) (lf 927841585239539766) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 106994141370981130044981282) (lf 950363986388828202) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 14020088513050675347548) (lf 1153029266276384782) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 97318390292645) (lf 1080976071694614604) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928820162573) (lf 927853679867445324) (lf 59928820162573) (lf 59928820162573)) (node (lf 13282196226605860044872) (lf 130856849883196) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3375377) (lf 114359947362364) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13355835527) (lf 3359055) (lf 7674674293757002055728) (lf 13355835527)) (node (lf 101717107957911) (lf 927828392710619166) (lf 101717107957911) (lf 101717107957911)) (node (lf 679955) (lf 950356287794053132) (lf 679955) (lf 679955)) (node (lf 17114718443) (lf 6789167505832317108232) (lf 17114718443) (lf 17114718443))) (node (node (lf 5436219405) (lf 3375485) (lf 1044949469739221052) (lf 5436219405)) (node (lf 1581121) (lf 13825409102) (lf 1581121) (lf 1581121)) (node (lf 1007643) (lf 14966587452) (lf 1007643) (lf 1007643)) (node (lf 13724918087124272316500) (lf 7674647252368028483596) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10551960965571011592206) (lf 11544060000) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 57729796874309) (lf 9372080996614564446262) (lf 57729796874309) (lf 57729796874309)) (node (lf 8929278100447367282850) (lf 950357389721616432) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 14093884496544902398014) (lf 936830091722719252) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 11879669927) (lf 131952334995552) (lf 11879669927) (lf 11879669927)) (node (lf 130306960662733) (lf 1080977167783559246) (lf 130306960662733) (lf 130306960662733)) (node (lf 16040960235) (lf 1062957271447396420) (lf 16040960235) (lf 16040960235)) (node (lf 3473695) (lf 140751448309840) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1138823) (lf 3178801) (lf 8560145024297365651492) (lf 1138823)) (node (lf 855780697633505422) (lf 139646433427523) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 100949364644900102929432590) (lf 1144046255204073568) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13429788191944845590604) (lf 1071986468652433516) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 9597722763) (lf 3514795) (lf 1153035865627951152) (lf 9597722763)) (node (lf 8120639543) (lf 13691617356) (lf 8120639543) (lf 8120639543)) (node (lf 974937) (lf 140752454778892) (lf 974937) (lf 974937)) (node (lf 13577312605488242360368) (lf 882780298319200264) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1220741) (lf 819744752982736926) (lf 8781695118660283990078) (lf 1220741)) (node (lf 1153027620231119008) (lf 100067101835318) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 8389402717) (lf 1004417077119418404) (lf 8389402717) (lf 8389402717)) (node (lf 16577880247) (lf 792721504877281294) (lf 16577880247) (lf 16577880247))) (node (node (lf 1351843) (lf 918841539252813888) (lf 1351843) (lf 1351843)) (node (lf 128107668971721) (lf 1144019866924875840) (lf 128107668971721) (lf 128107668971721)) (node (lf 16443547813) (lf 950367285460631602) (lf 16443547813) (lf 16443547813)) (node (lf 141304358904001) (lf 1044928582776586282) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 4630618117) (lf 3277117) (lf 140748628918310) (lf 4630618117)) (node (lf 12282388627) (lf 7084369466302363254814) (lf 12282388627) (lf 12282388627)) (node (lf 53331750412361) (lf 1004399483054063624) (lf 53331750412361) (lf 53331750412361)) (node (lf 130307497500845) (lf 6493893499862860808200) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11610988677) (lf 3309933) (lf 1153035865762168882) (lf 11610988677)) (node (lf 8254906411) (lf 138550679928886) (lf 8254906411) (lf 8254906411)) (node (lf 1827015) (lf 1062972117136277518) (lf 1827015) (lf 1827015)) (node (lf 141303419347121) (lf 1153051256106614792) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 3825377289) (lf 1409187) (lf 8781713142954398154832) (lf 3825377289)) (node (lf 97926681115943859833552900) (lf 7527172402059630149686) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 2089183) (lf 1004417077253636134) (lf 2089183) (lf 2089183)) (node (lf 1024123) (lf 7010555459613533536270) (lf 1024123) (lf 1024123))) (node (node (lf 10847144912192639614982) (lf 954873085252239432) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13893214411) (lf 9298086864632337252424) (lf 13893214411) (lf 13893214411)) (node (lf 16577847527) (lf 140749837164600) (lf 16577847527) (lf 16577847527)) (node (lf 3293443) (lf 936846589766008882) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617319431) (lf 3293511) (lf 1153025969620500522) (lf 2617319431)) (node (lf 134152365310100) (lf 7527172388865490616350) (lf 134152365310100) (lf 134152365310100)) (node (lf 114912858317001) (lf 1098994316682887176) (lf 114912858317001) (lf 114912858317001)) (node (lf 13503584177088541540430) (lf 882793497022201864) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 113810124955783) (lf 3277173) (lf 8781713129760258621496) (lf 113810124955783)) (node (lf 69823216672799) (lf 138551887888456) (lf 69823216672799) (lf 69823216672799)) (node (lf 729161) (lf 1062965520469164052) (lf 729161) (lf 729161)) (node (lf 16846348531) (lf 140748226920460) (lf 16846348531) (lf 16846348531))) (node (node (lf 10805797005) (lf 1597536) (lf 10805797005) (lf 10805797005)) (node (lf 6912811079) (lf 8855392018564662329398) (lf 6912811079) (lf 6912811079)) (node (lf 1876163) (lf 950373881993625642) (lf 1876163) (lf 1876163)) (node (lf 141304224768237) (lf 1153035863346249742) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 130303739125925) (lf 1135019269370642508) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939109294114947140) (lf 1080976068271931468) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1080992019110461640) (lf 17180647484) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3522833) (lf 134151156957244) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1122313) (lf 3391829) (lf 882802288551755824) (lf 1122313)) (node (lf 135802505339063) (lf 954849990474891294) (lf 135802505339063) (lf 135802505339063)) (node (lf 1728659) (lf 950360685840629772) (lf 1728659) (lf 1728659)) (node (lf 16040911055) (lf 792708305234821128) (lf 16040911055) (lf 16040911055))) (node (node (lf 1225023082331226124) (lf 3506557) (lf 140751447654460) (lf 1225023082331226124)) (node (lf 35738222010417) (lf 131955623329876) (lf 35738222010417) (lf 35738222010417)) (node (lf 1810635) (lf 127558315409512) (lf 1810635) (lf 1810635)) (node (lf 16980549875) (lf 936825693676208140) (lf 16980549875) (lf 16980549875))) (node (node (lf 88521357615247) (lf 138551552737404) (lf 88521357615247) (lf 88521357615247)) (node (lf 99135754527527676485877828) (lf 918839885153534016) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047258181) (lf 116010288382000) (lf 7047258181) (lf 7047258181)) (node (lf 141304358985975) (lf 1153035863748902932) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 12819243175) (lf 138546787385379) (lf 12819243175) (lf 12819243175)) (node (lf 121509793800333) (lf 1080977168320561230) (lf 121509793800333) (lf 121509793800333)) (node (lf 16846282987) (lf 1099000917779185732) (lf 16846282987) (lf 16846282987)) (node (lf 3195173) (lf 1099008062188847212) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204363) (lf 3162419) (lf 1153049058962374692) (lf 1204363)) (node (lf 1071961176731336846) (lf 100066161770526) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 131405666967695) (lf 1135039055815180400) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507057873069) (lf 140753327775852) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10403045515) (lf 3228003) (lf 8781713125362212110384) (lf 10403045515)) (node (lf 12886417590) (lf 16107536496) (lf 12886417590) (lf 12886417590)) (node (lf 974919) (lf 1004393985898496014) (lf 974919) (lf 974919)) (node (lf 132507192107217) (lf 1071931485487333384) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1237015) (lf 900809546275553310) (lf 1153051259730493502) (lf 1237015)) (node (lf 565315) (lf 1080976072298594380) (lf 565315) (lf 565315)) (node (lf 14832804045) (lf 1099000915631702052) (lf 14832804045) (lf 14832804045)) (node (lf 1144050111280365750) (lf 855771899660582926) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1351717) (lf 107215269396544) (lf 1351717) (lf 1351717)) (node (lf 8560262142083443769540) (lf 1135012667536113728) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449944167) (lf 1062965522482430002) (lf 7449944167) (lf 7449944167)) (node (lf 141304291885248) (lf 140748898172970) (lf 141304291885248) (lf 141304291885248)))) (node (node (node (lf 9463472261) (lf 3440961) (lf 1153051258119880742) (lf 9463472261)) (node (lf 12416606357) (lf 819742000042917918) (lf 12416606357) (lf 12416606357)) (node (lf 6510223439) (lf 828737104602660872) (lf 6510223439) (lf 6510223439)) (node (lf 8855504637150434525356) (lf 7674485120582419595272) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 918828891447050372) (lf 3244399) (lf 936849882932019256) (lf 918828891447050372)) (node (lf 8389140541) (lf 113262583201856) (lf 8389140541) (lf 8389140541)) (node (lf 1630359) (lf 140752454795278) (lf 1630359) (lf 1630359)) (node (lf 132506789224625) (lf 6493893502061884063756) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1261056277933637640) (lf 13087719478) (lf 8781713156148537688168) (lf 1261056277933637640)) (node (lf 125908377215173) (lf 8855337975369133785142) (lf 125908377215173) (lf 125908377215173)) (node (lf 1585320401457348696) (lf 1071979318001647654) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 16980599027) (lf 1153019370671587342) (lf 16980599027) (lf 16980599027))) (node (node (lf 15503515783) (lf 109964249989192) (lf 15503515783) (lf 15503515783)) (node (lf 13893197963) (lf 954873080219074632) (lf 13893197963) (lf 13893197963)) (node (lf 9076870068535266164902) (lf 122608700391484) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3547567) (lf 855785095008075832) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617434119) (lf 3424585) (lf 8781587021274110623786) (lf 2617434119)) (node (lf 34638441930791) (lf 8855337962174994251806) (lf 34638441930791) (lf 34638441930791)) (node (lf 1080978823360118984) (lf 950340894631034892) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 16175194347) (lf 140748226887688) (lf 16175194347) (lf 16175194347))) (node (node (lf 1006739465) (lf 3408249) (lf 1044939574134423612) (lf 1006739465)) (node (lf 12953575583) (lf 13690994764) (lf 12953575583) (lf 12953575583)) (node (lf 761931) (lf 122606687879206) (lf 761931) (lf 761931)) (node (lf 2007157) (lf 7674611223571009454092) (lf 2007157) (lf 2007157))) (node (node (lf 14832377997) (lf 1597560) (lf 14832377997) (lf 14832377997)) (node (lf 13893181639) (lf 1080963973644025910) (lf 13893181639) (lf 13893181639)) (node (lf 1892547) (lf 1062965521945559082) (lf 1892547) (lf 1892547)) (node (lf 1153060609606975724) (lf 87970862825492) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 130304007577741) (lf 113262784872526) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939109294114897932) (lf 1080976068808933452) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 131957033582792) (lf 1004417078864248894) (lf 131957033582792) (lf 131957033582792)) (node (lf 3375385) (lf 1062953976402378814) (lf 3375385) (lf 3375385)))) (node (node (node (lf 598025) (lf 3424599) (lf 1071953475719888944) (lf 598025)) (node (lf 135802505322675) (lf 86869472444446) (lf 135802505322675) (lf 135802505322675)) (node (lf 102762974726248130400632900) (lf 1004407179904008204) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856946281) (lf 6789203534629336137736) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3422724115) (lf 3408255) (lf 1071986461069115452) (lf 3422724115)) (node (lf 1441187618913452080) (lf 16107044960) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 2056415) (lf 134155385176180) (lf 2056415) (lf 2056415)) (node (lf 16980549845) (lf 1153025967607234572) (lf 16980549845) (lf 16980549845))) (node (node (lf 105014031999119) (lf 918834390481076278) (lf 105014031999119) (lf 105014031999119)) (node (lf 114912455614661) (lf 927847082797678656) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315693605) (lf 1004410480854859824) (lf 7315693605) (lf 7315693605)) (node (lf 141304358953151) (lf 855774099891798052) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 16040583345) (lf 131952335061104) (lf 16040583345) (lf 16040583345)) (node (lf 8117504253868195217548) (lf 1080980466318442580) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15772246187) (lf 1071972723750453328) (lf 15772246187) (lf 15772246187)) (node (lf 3326245) (lf 747687702123823140) (lf 3326245) (lf 3326245)))))))
set_option maxRecDepth 524288 in
private def p39394 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x64c0478033058220c441a88370f521ec43da880b11aa1f140e380af0a960f0c378847908fa3a9c8fbc32506a147d645a83071cf63a6417b85e31d6200a4028804d1d4e391c18f847d058220d43d8884d11aa0cd4379836b0e4a3aac75986af0bbd2c7614885e31d022c748f7804d04a92c7645a8e9903ae475a45ad1fd00a20c941838e7b1d320bdc2f18eb11d5a1d3458e81ab0af622d41e1835123d211e426d91f704863a0436691f50de147de62591cc916b0c1c73d8e9905ee178c7588ead0e9a2c740d5857b058220dc3da88b523ed47f675391f91c623ab41ea85e31d620c1c73d8e9905ee47f472382431d0210041508ea31cb23acc1848abca3ef47dc30c5201909e47fe46088d6a3fb0f5401b831f0e9a15ec23e82c1066e470441a4b1da3f2178c75891bb23de3a9c0268e4708fa2c728fcc3071cf63a6417b804923de07840d581d523f239c28fdc2111d4547e62f18eb11d323ab43a6857b0bd20c1c73d91f323ef19f4346915523c63aaa8fac8d50f6220d416051f38c22089c8f888b0a3df0c1c73d8e9905ee178c7588197035a16342c98eab1d5a1a343a68a9f15262a8c3cc86ca8bc73a642f191ef03aa38c41838e7b048a3a041508ea30c8b082432251f191da20628f7c5e30b2e065c0d6824500923a048d8c3071cf60a8475182092361178e2f18e98a3db3abc45cc2151c7d1ef63de88b8a3d723ac40051e38b5e17628edc1b500b638fa8e8c3c3015d472634e8eb2900b1ec440248a38a9e1ef445151c58c7646f62f885f30a1d2c86113880111d6205a0e0c56f004e07042b780270e3a04c41464407900623b44064307860e474418384070f830a8c74c440783de39c2183ce990f823a8c1838eb10542101a411c7b510451f061838eb11d3207c42f1ce71048a471a203c2451d010c1e73684071c8e47248de8e8b032e1b7c590825f1d46178c755858d237606b4753804908fa2c743598eb3060e08c23d6d1df0f81178e8e491bd1d16097c7518e99032216948e287490e9a3ab475985930d6e18f42f185f51ce207f471f8091235e200c3d6880d038d47168de8e8b0e4a15d42038e470b4a476c2e6836b23c61bcc46a87b1106a47128f4c32500a216641a651e783fa38fa8e2d1bd238947963c087a2a3c711e423e8ea723bb0c940288599069d476e8de88a70f5a20cc8e2ce9905820a4c7454b219cda101c72391c9237a3a2c8dd8ea7063e160401d847d16423aac39285a5238a1bcc3a491db10021ea442488a5066e17241e1867d0c1a190475651db8b4a1f760c881b28f731ee43ee51c58b4a064446987a9100206ca590c4071c8e47248dd8ea708fa1b7c0cb858d035a01245908b1d9c623a9c6258ead08020f5458e852309252c868e491bb1d4e101c723847d0b1a476c7408197035a01247188b21001e16048ee8e71011e47141e1863f23c3156c2ec51df91d6202a8eec5f503992c8674c8e311d4e1b7c35986bd1d5a10043a683d516422c742918766a3b706442038e47239246f474580ff0d9a097411a881f0f52212446991bb1d4e0c7c2c0803b08fa1bbc19a872506d63aac75991d98d7a177a203d1c9032e01342038ead0b2606b28ebc2a91ce147460fb8ea2880f101c718815b1cb1101e8e491bb0152180c753840107aa472454b4401880e13dc20051cba31a05a28e4d1c91d4e16640ee8ead1d32076c71881cf1ce206a48e582a91d020914758857b1d621d347238033011e17a462591d123ab185c8e9c0af116e1f1e44587c6a3a30c941e1834d06a2473e26d91cd8a4612428e5c243238d47260ed8e31039e39c404781dd1d5a3a642be83d5238a471e1548e80a38b00dc18f8243048a391c758847d015e0cdc8e1c7c32383236c42651bf811e02ba8dec23d1d023a6415482a11ce207c475151bb832e01442cc81aca37322cc8dbc8db0ff146d62bf8039034d46ce2ff80a50399227e3d8889f0a9d46c6718864581c238fa320c6410aa619128d7c19300b606d28d6c7cf235723f43f451a7a34e46ac5d48435176546ae2268441174946a686890f705e2444a8d3c453088e10ec5e8514ba29645128d2c0570b4a06d28d1cb09160e1b9c57b514ba29219fc8a551a18352045c12c519f91c2238c41f45e18bc2288a430c8c910c1178651785c71459177e2f085510bbd46760a58180a33714d48be519987220e042614d7f9afe35f42614c7d98fa31fc2615071a0e21a4434790d2a0e341c43459072a32f463c33d51958986143c36b856f0e8a1c7a1d4d1670312054e0a9802687470ea425583a2a3270c94245859506a146463bf87a2a31f17e42fb850ea31b05340a78026a317223c2e8c8f310ed173e2e885430b9d46260a980a6a30f23cc4475185875a0f628c1c3bf0855460629b84c30eee143a3c1c53709861e0c287517f8a6a0d7c1db8457084945f61af8428a2f70edc1fe51798a5205aa8bbc13f22eb1fa447e87dea2e714cc0a2873902e645c63b7916f8fe245b644b8904a2d717a430851698b3e17ac3295167825205440c446218c4218cc2b751658c4618d42b7516389b20a5c3955161859645628afc6850d0243e28aec52d098e144c29f515b8296060a8acc12702e1455e28a844b07b145567578ead0d0639ea8a9c52d08aa134c2a051518a2a14b4225914f89a614ea04cc099013a143a8a6c18f0349) (ReplayFast.packedGroup 6 0xc1c732818f11ae069c73848d7860e399475588d71cd93aae74c81f723ad3a9e7578e3f1c8f17ac3f34645860e39940c7864491af235c0fe8c4b9c7e203602d818f101a06d42a1854703460fdc3f3480d831e200440188eb11da1fd440681a30a8a1f9a46bc7c11d4519160d1847b034215fc75886451d59214603584c2906f230441b47e78122071a0d3c1d303a23ab4718857f006a069c3fa88eb100207bc0f88e6d11aa3a8a1fdc5290ec10fde8ef87f486a3222c428426da3d61fd20dcc3e707f6143a083c361074d017e1838e6504823ac42c1823f1c8e00e474c805f033a063c0d387f511d6200446b91c9020e08ec12d826b04da3a8c73682a31ce2026c8d885fb03e63abc71f85a900b606e2083c3071cca063c2c18039034e1fec46087db033a03f40838111004a004400f8c4b189e11e423e8ea706a21f9c738435183a246c48d985530bfa0d441fb850e8fcf11f475383071cca063c2c18039034e1fe446d88b30fce162c2c88eab1d5a1d3462682a31d5e07fc75147e788fa3a9c23c802500220c1c732858306a21f9c1e18ead0e9a476e2f48616a3933a648ed91c91cd9479e2d8856ea3b7017c0fb81ef1d460a8c73851c9847e391c1838e65031e090475885830072069c3fa88eb1002017c8e491db0b5207d475751db860e39940c781f323b54726718880b10023a641838e65031e39c404781c70a8e0a8c8d791e71d4546c60e881cc989b19fc9064c498e9a184246bc05f04723acc186829e91730d8c0134827863e11f419a47b5803208ea02fce7b00be09b40ce8c4d18920064036823b1c7e155474c87b50fea23ac40588271ce2080c46b8ea3240e22e2626ce7b00be0c1c732818f0b7216d47578eab11ae1a1c2bc8e7103463a6445c87f51d4623ac107880b1c7e209e04888269893017c136819d0385235e7558e7b00be081c1018eaf1d461a1c74c88b98f6a0bcc3fb91f1044d209e1838e65031e071c2f582a323f63aba02fc05f11d61fd43dac3071cca11ec1208eb08c8b163c1838e65005200f401c80351d4e391c718832509161ed223dc18f0b06068a02fce6d052208cc0ce83071cca063c400880b047e09047238e991d6200e40d087f911b622cc3228e7105620a8c1578ea31172017c3a48eb308f63abc378c5a90bd647e223dc30323921e043ce405f860e39940c7803903421fec46088d70b06313462491b1038e151c2a585ed036606d437686f100be1c3423d826509e2209c4798882a3630c1c7328583031e001404781b51c6215242d286f11d5611f42c38ea700961f9a45cc3071cca160c0c78ead0e9a17a445c920e8c8b0c1c732818f1d3200e40d087f911b622cc2c186450bf617d48d8920e8c8b0c1c732818f1cf63a6401c81a10ff2236c41a87c30fee23b440c92111c62038471f80a1039a19140f6820d1d463abc17985a9044e06d434380051d56161c9055211860e39940c78e7b007206843fc88db106a22cc2c1809b039a0764756874d241e082c75182f30581483e7568eaf22aa48362f286108c8b191473d520b860e399401c8209039a07647518e311d320bcc16080af044e1d241e192098cfa18ea903c67d0bb1481626d84c2a4071a6c2ed407380e6070a8c9c04f232547f634682269153236c45451f98326200440581b523eb00140e351ef8ce215ba45cc1c7012222e28ebc2a31d45471e4078805235d46c63a68eac8f4f1e9c0054a0391aa016c7518a0303691eae3d5800a963b236c41a4a07832206cc0da826100b63a8c1048e3e940716a450148d58322097c0d981b10b52016c757820d1c7d20862cf86870b91207e46d88b28fcf11e423e8ea70f7f0c943dac3f906a11ec618f858108fa0cda1fac3f507ca143a183c3071d3201243d88e8b047a3a0415491b11ce11ea6475881e8bc704fc3df87e6860f3acc2f18eb10f623a2c18386cd0f510c1e3d88e8b060e1ea611e8e80860f20843d485e31d623a64756874d0af60c1c73d819505520a847388ea30f6a16342cc8eab1d4e1a3418f88d51407082c75747b59d321ed472380ff055239c42f18eb110423ab43a6857b032e06b40ea8e3100661ee423c847d1d4e0c941a885250eca236628484028f731bc408887b911b120863d88e8b1d32065c2c981ad03ae08f48e38e708f8b208446d880e8f531ec47458e990bc63ac41838e7b1d5a15ec3a687a9163a3aac3468a07140608f474086cd11aa1f1475748d58bca167c46a4b1d8f52178c7588e991d5a1d342bd87b11d160c1c2c685d9047a16742d78e811d5e45540ca86cd0bca281c46ac6110a9e22bc475889a8f53178c7588e991d5a1d342bd87b51c8e1ec4745867d11aa3aac3518eaf047a17947408611032a1b3407f88af0f52207c11a82a104b63a8c181829e91ab3a643d88e8b060e1704362823d1d021f163e288b585423a8a3e2ce990416475a3dac7b104923a2a3afc75f09f21d9a3d8c5e31d6247e445a87b10b023a9c8dd81d71ce21ed471847b1916a178c7588eb30f8a235475586af1896178c75887c5009a391c0288ea708fa1ec43a488b5009a01440d48a9b0c82147c24948d58e4a06a455047c5a3f238c445a91ef03ae39c43dace991d660c1c73d82a31d46038472c8e3f02fa0c240c647b1916a164c8fc8e31060e39ec74c82f70bc63ac458e91f523de075c1218e711c8e)) (q (ReplayFast.packedGroup 6 0x281c54882d11f8f0b847f147f1954213442968529152248a450e812705ae1fc40b2810b052e04f47e387de8fe32a4416b814322b21fc439c9264a4532a842688529152224dc49c85390296059c0b280470216048c14b813d0fbe1f8c47e88e311f6224493e915d05862a6c8ad8185022a04b404b8026a437485c46e487d91fa21f4252520d8e2a1c642b751cd831614dc92782e309821e2a7dfc2cb1f7e490a503ca9115422a4c14a870d153a14b4268829f0246281c55185170a7e2254448889711c6239c3f19163027a1b7c373810b153611c4291849323760962503ca9d15222a4c1628a911526281c5508295239a2a943c98a9f044a454c8fad21d05f947365488a93239a23f447d8739242547360918aa109a20a5438688dd0fbe22348b1880b027a45748a886df00fe042c54d8a97248e136c54a4a0795220a7c55084d10a5a2a4c14a870d140e287416590c9239a1b7c8b188dd11c223f447187e91122494c8ac51cd8a521d8439e82ec940f2a44091829f140e2a8454982950e1a0b14864817d05d63d0c552928911f623f441d87df05fa0394405516188e247327e3c8fd0fd223ec8ac8ce989de4832503ca9115422a4c14a8ce9143a136416581270a662a7492a82f924522a445498ce9143a0b2c55082950a661364093925505fa0a7c7e48a070e1a14a48fa814322c20bb43f487930f0223f454f8fc711ba4846343872ea3eb0b2c299812702ca484408588fd027a1fa43f1915911c6138c448853e9f7f1fa415f91f499d32a445508a93052a0a7c67484d9153a3efc55185170a7e2254162921a9f7f2a445508a93052a0a7c2949291154a0b141758fbea5232a44550829519d21364091814b0e1a0b3490888fd11f649ea422c847108948463ef921102794a3e44a921b857e486a944c52d25114a362948164a517240c439c8c910e54a26161927aa50f1cf43c5528580fe04fa941c6ff0a421d82933c53305ae499a940c52d0e1a1ce4169927f8ede486429f527d8a622a84386927b8e721dba93cc4d524ef171c3974ea785aa3a9a16dc14b05b514ee267844f0a7549d6228927380fe017a938c07f1cb149be24f837aa4db48e450e526b80fe04ea934c5310e260b4c3b752678e6a45be8b79158a4cb225c482920ca4c7133c228853ca40f481c090889902e21fce42387f2a4c314343b0482991c620a292fc13d24bb224492dc8e30fc549663069148a2df45bc9065257822a009a90dd21b05f13a9e0a28ea6a4ab20ec42188fd112e1fa444a817124a7138c29f51f9859a47e49094c4b989623ea928c6670845493609182d12499493e29b82e322b5488e91187e8a49b134c2968145247605c2925c7450e8615ba924c7f124360bea923c4710a3e1242922c4710921123619c848ca487049c8e452419f7e0bdc7d3523f88e2123291ec897112948ee8ba813ca47304848e440898a6e0bac334878e810f021c0068088a46f14dc175878aa46b454c44688fd0fd24722901c5af0b0e480a919c2250cd22a7a918c6470d2d48be33786750add48b63348788a4570514299816f018e19e454c5229857e2a8a913c88f11e623c4912c737057e1d42330c5290ec5196e32d86610add48862989220a44723f44464ea78a623a9a16dc53905b604bc0c152218a7e223447e8ea78fd223ec7534eaf8a623aba755c4cd08d63aaa90fd15d05f2487644a921b912e210a756cead10ed4866446921791fa23ea90ac5250c5a1d8a909c5310e260b343b7521182160592907c88d22b94836298871305ae1dba905c0810749481e269853ea3f71dbc8fcc8fb23eb23f441d82f89d5f145c5018eaf11e2125c479888f0a7d47c61af83a6a3db39ec3a851d791e623c28e4c533058e05140b851b190f6225c47b8750a30f0df443b88f310b921e64718878a2ab11ac26384831d63462c8ae4eaf8a621cd4501876f11e23ab647988fe9d57120c09e87e190ee23cc3f04ea782e2128c3b74e818ea214fc73dd18711e139c639b87509cdb225c3f84e658e5638fe44a889711cd38c63f48c4b91fa20ea503c2cb052a3efa501c7350ea1069601e81a491ab136c291848e916b147c19c848e90170a6426c813e8b7b16f42dd84c290031c6c3c54073833216f403947f9839615ba3e0c8e70de3225c3f246458b0e17620d9c5890bb1069e2c3863e80bf3a6402f8e81116a0c1c732818f034e39b41018211041e39c47578e3f1c8e203c46d87f90c89069e0d386f11ce1069e02f8e8104163abc2d48a071d56200202fc3071cca063c02f8e8b0c8a1fd44758801034e39b40d98ea30f8239c41048a031c7d1f060d98ea3034e39b4378c6450fea23ac1838e650de220348f641b3834e39b432287f511d6202c400805f1d160c1c732818f04be23540d981b11ce2151c8fa47b5808e009a0d3c1a71d4619143fa88eb10160c1c732818f040608441078ea71ce1069e32287f511d6202c1838e65034e39ec0c787c11c62038471f8213040a3abc73885eb0f691f060d38e7b00be3a2c17a86450fee23b440c82270f82069c0ce820722aa2c762fa809b03b207320d3c1a703e239c41838e6503ee07f46258e6c91af2c743fc47b5811e071a0d3cea31d32235c0d34281833a1b6414087b503851f063e08e709d5723ac3fa864491af39641888eb2834f017c74581a705e22a4a0d3c05f1d16) (q (ReplayFast.packedGroup 6 0x11c424743c186520f021a5c32506950d36192834c884b14d421241cd83360732213c535084d108e29a8422885314d4214442b8a6a10aa3c8c5370f211e2629b87888f1b14dc3c6423b833a08ea0c3c539030d456e29c915a830314e40c041838a72060a0c2c53903091e2e29b878a8f1f14dc3c742db83160b6a932c2dd24c92c760cd8b1ca367066c8d951678a72459a95ac14b256704bc17281898a720622958c145255f0b0c54b52ad86c2130a955c4490c1a44e2954c16f09da104a953c3ad07ad453e269852d027e49748a752a589a645742f1c5e311314a8e90d872aa54306f42df529f807e020294ec5890e064a6e2ae85d8a533048c13452978ece186c3b152438a4611c408d92428c37186c90647678c4e1bf43b3484d8a6a0d7c261481f903e2132436c89710d94a5642388f6a52716342ed453f8a5a14fa478c4d111e12a560908a9491e323c43a84a978a662a5a625cc4b05f94a460859244a5131d0439f856ea50f13ec93fc50d0ec9217e471885ea4fb497409c47e38fc6238c41f82f8a39f14c48e7527b8f261cf49164a9d8e7a0bac54e51cf8e72473a47dc8fd0a6223ec3b7522d8a6e48b2934c73924d1488691092578932125c49b525588ee130a928c4d10e720b54910522b8e1a1cba903c6030ec5200629c82e9100147ee05483dca2fb14e406d917c890311ac2404e818a663a028b8c5ef24191ede005888b0f6d456629992069c63048409e4aa58a660b5c8ac487b86be4942423c89710f51f5e42387d69547496c3e9486f91fa21ba550c041010105062d7867a8273050424c8138953b14dc54e448d88e2123245ac47111692a7e44c884505fd2a763c986690f19231e46488c6953318b42928764952b1cdc384893895231be42b748f18e560a1e14388f0943b0b1c09082f91c624722503d1d7107924e616a89378a6245c243bc4d915211fa6503872a8fcb14c48fd426b953a09ac55084d10a5a21dc3f2893712722a7c55285370e360b749328aa30a2e14fc446889111fa238c3f487e3031628740908145245605bc3c8878f0182031c27c85090e8a0c4454c821d043e10ac0e681bb06be003c04d8a95239601fc919c10b02752a7e54e826b0a5a21dc550870903162874090873905aa05148b8411d823a495a54dc5210ec92a4e3cc822d062922561db850e8923142c202426b95422a7454984d10a5a09ac92a8537153e2a8c28b82bf0e6e14fc3f8889511321b7c3738897108e2a6c42187d708e2148c08d8491095e136c14c8a9505f20b1c50e814b031205a4228807f018202a40794a9f8fca1c6c29b8a930e7a14a43c8878b0c8e1e4c54f927b058e28740a5812f031211548a9923304262254147828d112e232c12086950c061d9293dcaa1053213442968679153210f42a08895112e210c91982fca4df19a43d2525595422a7454984d10a5a2a94384873905921dbc75388fb154623f4446915d0a8214fc54d851108e2046c37f849109b6114454a426b8fca09ac1738aa484d70b0c5508a9d09a214b43f287091d4e2a8c39c876f11f623f4446915d0a7e2a6c288847102361bfc24991bb04b209ac12b4ea78a5a145c39a927e952f04840b84a91827a1f04395428791e6237a142c28509820a1a43bc7e515222a8454e92551546145c268852d0a7e0b6c50e888d11fa1fa40908ea7154a0b7438d853710ee2a6c291811b24dd21de54887e505b628740908a9d1542134429692551546145c29f888d11fa3a9c55282dd0e3614dc44788f311e221dc44087e90e6e051423586e708fe13c43a78483078e042c54b852724df0594286922b0f2149b69378726a4ab2a443f282db143a051454e852d154249540909265154a1c2416a873922e345c40b852658e36494a92aca9105b21f92929c5370f2a4a1a753c7391d4d491e23586e70905490e37f8490a4530afc17c4a9195262a8454e852d09a248a455185170a7e223447e87e911f649b43f2812f0a722a448ad522995422a4c268852d2452287414c8121058e472492a82fd0fd223f43ef888d027e03c42a052298a5a1f9429c814b025e456c54888fb11fa22348ae8a9b02364a328e7c709059247ea740c1711c620bf2548c7e515420b0c1748aa50e1249ea503c5d111bd1fc629684d10a2e3a023f2c7e515462a84548870d140e28742998127153a134428b82970fe214fc44a8891112e238c47387e30e5604fc36f86e700fe2a6c54a916f88e2473a3f8ca9115420a5c26c870d02161fc409e87c122c545b61708312940f2a740a58a0703161f945518aa115221c3429684d10a2e14fc44a889711ce45b40b287f122c545b655084d10a5a1f9455185170a7e225444b88e715221c342918a9b0dce458a412c8fd104941b646f872a8fe31f945518aa10dce046c54d47e5940e2a84548870d126e24e429487f103162a7450e84d1024e0a5c8368aa50a6e1e5439e87610ec61b7c2c791630fca0b0c3c5878d0cdf19bc906506d95222a8450387f1052e062c50e8127153a1344296870d05ae1f94397916f061e1e641848311153e41b48a98687112a45b43b9516f95422a443868a070fe22a740c58a1d09a2049c14b82d70fca458c36f852d0a521d84399814522dd1f9629688dd11c2239c47e88e3112e1fa444887e502ea1504073813e8fe32a7450387f1154a1e5439e91cd143a) (ReplayFast.packedGroup 6 0x4b2a552c90115494f262899221828a0b5439c9220a2e34f1c39e87950a521d8c2c7925322e21e329e3c7950e7a0fea9e2c58f0bde15ba9e1ce3f22c54f06441835106654efe44691ab26dd4b3e093915d111a46ac0a292cea777003c9dd53bd8de204fa9ddc5270166472a9dcc7350e121d3c393867f0ed94da6063936908294ede079816f0152050c0b453b5818e05ba9d9d1c106654ec616c8314a75f45349d6c8530ffd19ce339866d0add4eae2c8834ca75323bc3a753a7801a03729d2c73710714e8e38984a512014e861958404a6e34dc40b748e98fe623a29cfd23d0a7d4e769ad8168a73712f41d3539986be108a9a4c60d26920f5a9cbc8f7272b48f495b461b8c4e186a9c9c3ad10714e46025834aa71f142c201538d8b2a0d3a9c5c35511d94e2628984c708860cb496f52e3a5c6120a9c3c34f0b22100a9c2c1892707033c06a8026a70314a49bfd27f25194df622c83b725d94dee9a18764a2f711648bd5379a44614f296bc71325ad48c606080e5246210aa9bbc3b708554dd62cc91f6a6e721cc44953718942104a9b7c2d1028a4ae29b6c5c10e4d4dae20b841509424da6276816ea6cf0d7c23253658bde18fa9b1c4bd08554d8639e87932649060e174818287b30cac1ec5187865a14648c38480a6bf1fa4241535da4be14f29adc04b06994a5694a874ea6b3496c438535781ae46729aac097017d4d4e2608182a5ff116c97f535182964d3e09782e503054d361aa80c7269a21c23f0c7e109054d3642f837aa6970f749a4c4eb0e9d4d1e1268164a61b046c0b4437d89ae1b7c249832b06fa4c341bc5345894204fa9a1c50908094d060228082a67f1c6c1748790a46f1cf491b52cb828a4b2a99ec06301054cc63849330919f048406388cea6771e2c3c482c30c8e05d420a933990e61fba99bc60301520f7a99ac4db023622d2999c4a30e554cc6326876ca65f011401f8400a65b13b41ec532b8e2e08e436e532989d61db2993c099017d33a68d59217154b33a455253258e360b9c3c5465d877a197421153238bca15cc2e5861326432274453531f8e6a4c76384876c8f834bdc3e0922aa637010404152cd82564b3297cc0b325f14c660a2816e90e31fb443888cea62f4bdc3e091628c1318243a75315911a4c4e8d5931185aa4c3e0a28a96a61b1284985c725027d4c269068788a60f12841bc5305807e02fc00b8082a6071ce4980c7090edd4a4636f92908843463c21083c0a4570a5c91552ff86be109297ec4db24854bee39e87a2a5f30eec1ff52f782460a5c09f52f58e123a9a979c881114d4bc6022834aa5df1cdc3a7526d8b8e49b2468c13111a14bb63358426a5d7144c373915d2317462c23f52e9911a46ac0b752e7a43214fa972c48125c71744447853ea5c314343c852df89021744447853ca5bb046c38152d3a5a61e4296dc129004d4b6638492d78e6a1dba96ac60d0d294b4e3238416a5a3134c2a052cf85a205c2966c237021141b61db84229d571334373851b09063aac2e884a320d94b2e39c82d1126d4b262768412a58f15e48a652c58a261b9c961c53d2316120a960c12902114afe24991e904b14aa61568838a5031cf43c652638f6e220a928c58b06991f863f0813aa36b1b7c8b14377910e0ddc626832b0dbe124a8b9c6e722c5455609f925b152931362e38730952b22442a048fd82de23ce8d5888d0a810dde42f88870b8e0ddc24f872e91e31cf43c448ed875a1042475c3e10a1d238e0208045091d238609888db80d2130a468c12b004d233e29792a8919b145c47843a98a720ea2464c1451529230e0a292509183144c8aa48bb89a24a02458c2d522e521ee22d887a915b14b493141a58b0a0692450c57318991f9e0c887e6912f063c8da41738a6605ca0d8c191036115062968540846b065411a41b5832206d20e3c193038d0cce18f8332866b0c7c19a4337863e0cda242c46b0909068e0c781a2882714bc209448388d6120a23fc46b08fd1dbe298876e82df14cc0b741758a6605d23b8c5310ee11db6298876c8eeb14c43ba44198a5e106220bc52f082d10462978410882b14bc20a41a1831e0682431c89710c51ebe46d87ae910323b444047ab91da1eaa425c8ed109520ce47688328fb323b43ec47f791da1fda44ec8ed116121ae464886a8fab23243ea44a591c61292443c8e311c12216479888490af23cc42b486791e6219a42cc8fd110d20e647e8858905f23f441747bb90721eea44dc8391185222e41c88ac90a720e442943b591160ed21aec88b06b91f3644587cc8fb723043ed454f91d6153a3d3c8eb0f4d222647588ba8f9723ac3e546cf91a21b3a443c8cd0d9d221646786ce8a9f226c2a748839142153a440c89d0a9d13c644384f090ff22142784863911213c242cc88109e1215e44184f0894b21fc25243b590c60ed21aec85706b9215642a835c8f7721641ae400b8f76002a3d9c7b300151ebe3d7800aa57b1c2449cc739028a24e295dc5a5036f06440db453b8a5a14ea95cc12702e314cc0b852b789a614f6296853c891b136c28f848c8ee714c43b951638e1a458a927c18b249d235623888d4850316ec14047b180761ec2723c1931c8d467629c919ca30714d48c14349864a0d221a7c325069d1b7623a86dc821311dc08441ad832e06b20e1c1990385124e2388492891f)))) (q (q (ReplayFast.packedGroup 6 0xaa467354f9806a0682a7bc3f7038d53d6129848b04a153ce017914ca9e346e430954ef8b3e15e4a4394ed806a4532a75c38f23d153a62a185470c25539e063843f11e605ca4e3c9c9138e009aa72c5ef0c75198e33183650845538628f83b708b218a41a283fc81a303448c454d1872a162c022834ea94f133ca535253899e1502905c527017a05a2208c43d0c9a482c3b68497093e14f49b98410a417240c4828873247a104424a853ca2e301142c5839506994336867906f0d1a433282bc5f50b26075c31f50018b8e2b427f8cff51f5e1a347f8490f8f2a1984905873d0f2a243c8b89253004a400438c8715097a12b4932823b29a21e34a148325002a007404083a508d219e48d390572169482e39e8795121e45c492985570f1a18e490594e0a9531344a548540a9c7231c44954e1921e45c492980250e2a499411d94e0a95352a444954e1a0021e5482490ad054642c2a67c1e504d547361b585d6921f40040ce873d0f2a499449e91cd299e243aa6ec5910b2a1d7aa6bc259020608eaa14c69b0c89482e0cd85fb29ae0732330c73d0cc144264fa85c71371437e1f98464a073170400e8015064a40e2812c01b003a4832800d00104d5405e2c981aca003494c38c8715097a12b43ca873d0f1a49943a482ef0a521d8c3b085ef0c6a18e431786ff299a47dca6e8645204a066c8b29001127e098480b9057803a40e64ad895f0b8e482c4a45017a02e437ca149108a003499492987150e321e5439e85290ec653843178645200240e41509030a0031cf43ca85290ec21d8c92987190e2a4994a7094dd0e920bbc80090270ff620dc1609036a04f15e40d15025a4ca494c38a87190f2a1cf4294876329c2538c82b90270542409282bc76320ae098449e893f22c9538e3ca82a905664392a70c199038600748b24835906a537e8db914ca9bb07741258314a9b70aa482b54d9887253644dd8449135d5366227844313a110e64f889b90872276aa6bc02324194b0e26392c2a9ab1f5c44c5403898e500aa69c1970336400aa68c7950e7a4fca71fce3f0e5d533e16890b0a99b004c00a920ca99716c438f548f8316523aa64c4d10a7d531616f94c4a98f137c29e54c583160c62a61c78d0f1e1c6492554c1895e0b7c8ad54bf8a2a14f2a5ec515089214f2a5dc0d701a2009aa5cc0e51e5152de269845100fe150492e92f6a96b22448a854b38642168c1ae88ab9156172aa58c461295f1b2c20f86c2a5e74bcc2e554ad809a014424754ab8a4648faa0bc1270e1a134416b8ce9a82e33a429f5291910e496c94848b589b6123445a86df021621da0cac191032a099aa54c8c70d2950bea17888ea94f145c29e54a58fb60442273c7ef10e61fb429980c706aa12942738412a947136409e47c189b21f02948c4d922c64a4409e48778e1a21daa50c0e51e91527e1808fb0a93b0efc013549b89b622d2a4cc5f30781525e26d83a6a92b042401354938f2e0b8c18c5491808e012c247548f8296059a0a9d473030e0614096815282d748343c7416382c613ec0b5466f8f1619bc3c6548d88b6199c364488389ce0eb41d7887d110601641ae548b89a614faa44d14d290f172ca42c88b0ffd4f7e9ef85caa9071ce447d4fa19f423e941548f8ca90312bc25f83a4a7a74f4c95c547f8af24534a3ec26d036951ee91192b6a8f31c4c75352e38a264b8aa3bc18b28e94d7628984c726b94b0605b802682a3054496054758a5251c2a39c12922b551c60a581649ccb399429f546f8a4a51b631c8762a8d718e42025469883e11929aec44b26b9519e2189465875a1052a31c62f0ec55186284878ca833048ca0c52db825a4b6aa2fc03f26791fa637387e8a8bb19a4361545b8c1a1cdc3a9545980ee0e823f4c7e908fd515e0a683c10a1d5156170878ea8a7218c47b545185c20c6291dc14505a2049c91d92b8a363146c37391b10905513e8db87c2a89b1c343848b6ea89718bc0f654498c5e0792a23c12124762a5aa22c04f23ed510e03f914ea883138429f543f8ee6486429e543d8a32120aa1dc397070a130aa1cc5b30b62130aa18d431084950de2898482a86b1334a19c4d909a63002a18c215084550be43383dca85b115c1ff542b83260692a14c585284f068c46bc8d705815096316862f017d23ee47d853ca4bf497c8a85423824604f2240c32d09014a8e39a92a30edd5086384870d16b9507e3958e3f9c7e14f2a0ec7090e1a2d92a0dc4d9110e496c39784a3027950660908a40a82f138c2708936a82b132c373851b26bd21de0918876a827458c90dd21b24d150461b98fe6a81f179434191f2a81b3aec71a80eb1e2d502e22a92b6a7874f0c29f41198682046446a54098dfa1d7aa03c7bd0c2550168ef81c691f723ec4465403a4464f5aa00c5250c5a0ff29ffc6e70e554ff60508026a7f7160493153f981b610aa9fbc2070f214fd638d93e0a7e719a43c653f182424af29f7c2c3053a2a4a9f6c2d915254fae36f888722c533a6674888ca7d3019c94f53e78c36196c3c453e5808a47da9f1c3290a1d4f86334878ea7bf222c00553dda77e14fa9edd1731c7e45729ecc51724414f5e289853ca7ab199c21153d3a44645729e8c2e10cf21e3a9e7c4c103111f0603f85c70f814f360dd8026905b4c548a9429b8f6e20b414d53cba4961e22965c1210e26) (q (ReplayFast.packedGroup 6 0xa8c63d4cd998a6336470e8df31947122ca684c6b8bd647ac8ef8e470546071c655800503f231966248d2c952308ac114853518d6077c6b0857f0bca068c3ff87bd1522185c30883c30d0211946ac4a918a6e1d243d08d6c90670ad45488c65106635742bc81a30fea47ac1008ca303f630bc6924d0980b606d2419cd09018220340fd883303be319a419c8330bd234f2684cd091a22080465b4d1183be080462e4d0f9c1e077c6444c7b9b96077c63d4d098c0617a40fd820110652a465488c659aca0a8c6e74a918a6a14dc2d786a70cf6154c2ec483390660a8c6554833812220340e38d3d101e15fc8db81a2856b050463282b51a122a444198d1d1a22342c0ff8d0e9a23341411181e49a0b16bc29a85370bde1a6c33d4833906608a46828d111a263372682c6470a6a14e41618d04906734244198d0f9a220a8c6874d05843a086464ec09700da0372419cd09106632740f2483383ee20cc2d48d04993b14dc69086af0f4531262d481b49523050415a8d091892327466e8d0f1a262a4268cc67d29c9344e1848d2099f718942b74c9d8282346c29b8d210f3e323631787a298ff025c06e4c499a32180c6878d0903ca2a440ff88330b3e3472548c2a31a2120ce0fb81ff03fa341468e8c9d235e101c72342b58282319429c81d903a2343c68d8d0b056a072c548883305de063466e483383b2346c68c857303a2342c3468535044e206c40c88a9100a22744198c491a3a1b142f2859f0c26172c1e18c7586d61182624c20d040e32746828c2f80b616940da48339a36343c690868d044e206441985370f361d241604a91833614e46178d05040e080c10285b51a3a344464e85e50d060bcc1138d21102e222454886530816345c35d82d514592a461138819113a14dc2a194e923e60f0c3a4874d1a3e16243cd86bb1a2e0f2c689832500962a448fb4c2f989230bc64e4c49813614d429c8209041a344468e82f30d0616a4113881b100a06d402980dc985f14d407280e9185e345c1cd84670d76348215ac14118ca07440ec85370a7228cc6858d1b1a1e14d429b8af3056a34742f286831892341410280c719390ad625c85370976082c1038c8d1a21050625c8537097614e415a81d703aa33ec63d8141146631d4647820b040e31fc646c2d105e62ae4565829d051931d629b853515e614e45198c8d0bca1a0c6248c67040a543a624c5370a7228cc2d48651117e2014a8087dc82830ad40ea8cfb03ae3234a888c7b189206ac29c81cb2a26325ca078141191231d434686a91459050629a85370a721aec51686830282323aa07c5350a72289c27e84f32a1931d66479513032e32242b9950718fe0b24150940f18ea1d341228c92aa0f14e448984ff096e12e429b8203061216fc176856f2a0e1bdc9955513896e12e425d84a905aa31f41048203041631746338c8f00b616a40da85e50d06202444d80c70ca5544629a84b7097214dc25d853909522c145758a2b05aa31f4104950f818e3172a86cc87080610c451255078a6e1e7c64b4d758a6a2bac21a8ade916310fc22a8aec856b0ad44584cff849205a2458cc37048622c261bc50109e605a2458cc7b18d60aa463a42b583b633fc15a8d791162541c61b8d74aa0f14e4515853515d6031c6529379812e53ea458c1e103b60ad46c28d7919fe14d427f853909e622c49bc82450eca362c3a68a31018e2bc29bccd791aeb0aa46b84c37986e090c11e8d749163076c15a8cff189214d429c8ca5012e0374031950d2a0e22c49bc550d8a6a14e4513843f01ee1f3c3ea886f11261dbe95b854109be1dba9bccd79054630dc6bc85370a7235ec15482ed1ae20c041218d759aea04dc66448b185aa35ec16c818c8edf125420942b5a6f20ad4a83876f11621c24580476f828a0b540b991ab111a14d445884970ede150422580bd15b5541e0a285350a6e2c14579843f2a0e542e44691ab2a1304840b755078a6e2c14a838540aa0314dc582814505a25404a83c4d1161d540629b8b050a6a539c57953d7898e4f5a3b7c497087e150215ad37919fe14e429b8a330e7228ac29a8a27087e14ac05e8a2522a214541d6888d10de485c209849b093e20e415a876ea6f3076c0d485370a720304a8080e926f228cc5158739017a0204512806722a2086c10b888d0c8e0b0c90b8770a6f314d429b80c715e62bac05e8adb09a64c4428a9378aa07031c5565501989233fca7e82ef0122078429a80e901ca0c1c62985e9038e477c40b82270cfa02f42324c6398c6378aa7ec539031933fe6248cff03c235840d485350a0214e40ad920b0162063417794fd1ab21194a808c352a0654160728ca2aa0719f429a853901ba01b40298d25044e064440d8805036a46942d48d5d0d4a3592a80c53508c20dac232867d010253ac1cd805300ce35546ae8d250afa16940da85cb29ff222c40454fd8a6a14e407480f1194630d4a7dc06301b933fe67d8d4503b631aa67dc1cf03aa31c267bc4b7097212ec2548c71191e07fc63e4ceb945a339e3cc8a3098c7385c1088d3c989306ac63181d503c2076c6718cfb19de3394a7d8ceb05ee312467e8ce70cfa1a348f18cf699cf33946778ceb05ee17a4a7e4c498bd21a0c1138819113a0aa4673824519fe15ec62454fd844e205c8ef81c701220a8c64d821519e153ee6778ce3047a) (ReplayFast.packedGroup 6 0x19f43488c2ba1be3802432c067010a0e6c0748e008b4f14d429c9378842314d429c8d050b4e3574628821126f232d2108cd051b8e203469c8211054637822d3c57903461fdc40c85a7186a31144328c2b101a30c41518211188d2196432867d0d22017c616c3f328d1219611382f3042a311a2d3c57903461fdc40c85350a72219462793790af2068c3fb88190b4e30b41134c4f8a6a0fcc34f8464985b1a446ac8cb3101a34da432c5ef0a6a14dc10985b90cf619f434f85a7044d025600482b5012a07646478d05191215e40d187f523d611ee23d820718cd11ee2d281b500b6083462e4095801220cc15a847b0fee206429a8095044e19f423d87f523d60adc62a8e170d1a1a3c7088e010736119a15bc67d0a6a14dc2fd82070cf608342ce85af056e1a3465b8d091a790ade69c8d091969025604a82ef0a6e14e423d87f5189e30b48f5820905da082c65c825b1a350256177853918b1002641982b50a6a14e46308c710012076404d8095056e089c43280dd0412018c62382f31889219615a883318c231c400481d9012a0adc11382ef0a7221946298c5985e606346774c53856e089c1778c4e856f1a0c15b8c5290cb2194136847a989f14e46168203031a337a616c539031a33c2432c647044614dc29c81af0b5234843ee821f196e096c34182ed05de089a23dc18f034a06840d1847b007215e42bf8c628b4f0bbc29c85a701d2063464d45a78a72063467a42b78a6a19f43418687056e119c1cd8e0e812b07646388095056e089c07280f11966370c17982091bbd0ade34486831bf9025604d81d918e202541b58ca3017a00bc0d087ff0f7a1fd48f585350a72119433e822701ca0adc2bf85e50c221d242d38cab01ba08140298c648b4f0bbc29b82f30f3e32fc1048de8856f383c35d8e20812b02f429a846080130ad44198c61044605040f28c590fea1ff48f591df11120d440048095056e14d429c886501ca03c4659809701ba014c0368c491a6d14ae2f581c6856f01dc29a84b709520e841d283f30d62119204acc2d007a161430182b706d6328c04a42b78b4e0ccc62786890a560fcc15b4c4f8b4e14d443282b7087611445f78631179d219629a83f308c10ade29a8539056d169e29a85390786118415b8535089610d42238bb08a5714d429c867d0d12117c15bcd59189e17ac72381c71966022ca7d4095985a0dac19a833308d614641e1852b18f617ac72381c7000a02540498c490b4e1a241ee886510720adc1588dbb1956083c69645a78a5631ac1ee886510de20e439c86550ca2169c2094c7b986a35741cd8d5918d7112c6ba4c2d98fa17ac6aa400998b2012c1fc85910f7e0d341b58009194630b262cc1a118b2068a616c59100960fe41a68c6b0bd61efc3fa87fb23be1f6c0e3800318f6046c616400986d6328c63585eb005e00241fb81a098d735746418c6a994715e4343859f290e068a004c36b005e06843fd87ff0fb6222c004857919271a1c643c59f0b9500260048d5d19070e340788d58801311e400480f1023633541c68cd098fb35546df8e47038e0a8c65880051bb631241078d3298f7012c1fc87bf069a11e40048c6b986a0e546ae4009838e00240884c598b0615e42c28571005200bc01c8c6b18b236fc6668df7048e0aa46cc4c5987f20d3461691931c2a45c462c4c2d985a0e5466a4c71831e206c40b91b723be06940d081a3000600bc01c85710a8a15e42c1857f18c607640e38c6b9aaa330c6b483f909165112631ccd91c1d31864198223056a05040f68c630cfa512c635881b236e068463081a298d714dc1138c9705de1e7a631c53718c6068c3fe87f706a2206464b8c6b05de1e8a635c535044e1a24643846708ca0fac1b583c3190600f41994c638a6e160c6498c970eb21e6a630c583192615e46448585190600bc01c8c2919463182548c5370f3520ce25b84b9097612a44198c6b152207440f88c7c95230ad46358c7b0fea477c4198a91194a318c4068c71195a08046f24c7183fe07f465c4c6398c631c2652cd5103fe3592631c091038e17a467b81df18c52a4663d87f523be47ac54885eb1c8e071c0028c4918e331c40fe81f7193d31c665681f91a5d31ae41982b5028231c46bd8d7103ca351463587f523d6477c6bf8d8704220854693880d194935fe2f58e47038e3294002820f1892349a6b8c8331af631c415a81d91b0a15fc0d18d618fea47ac1048203041632946938d871a43016c6244d1f80ce009a688c43111f520ce15a88331a22074463d87f523d634740f781f318ce317468dc05b0361344641982b518e207646c2857f03461fd48f58d111a4e346c68ec5370a720b4c1688a329a371f740d885a900b6361c1068ca49a2307646c2857f03461fd43ff87bd1112026c0cd8207040a361c6528d111a3635e429a8537054235c411b8d1d05aa031c5794d1d8a72244c9604d1b8bca14e40e1859d0b6a360433f86511a270b4c16a8a1e9a2336142f28d790a6a13fc29b84f3003206ec1508d7104761b546c587650e9a1844588864d15e120ce4198d7919930a8c6a24c6b831e12dc25c84bb095206940d0847b1afe00e46c583f923263322419c2b518d620ca687c22f0f3531ee0c781a50342068c01780390af2160c2bf8d0f19b2077c6418c2918c2328c6494c6b952231ac3fa81a30afe))) (q (ReplayFast.packedGroup 6 0x4baa6cac4d92455221626c92f690b311b442c46cf88da1b3a3ddc46d11090ed619183b486430c843dd4855864221521aec32106b9338e2ca8ce29b1f16bca1440d1877e034243dc52725f1060e0978182834b14dc43d418f831e06926c5d1ab152d361e263851325bd361639c82c926013606214842706ce527229dc53b089e224c46386989aff1e5c18a4d7b8e321c54925865b0f1935d62389204893b46ac29987372392051424e88388843143c05184209ae3096412886d50e051cb638682970e5935b61928d698a46046c2474d65857e516a6b0d24105e20bcc7d1497785c2243a4b6c96d12ed357626391b092e714a40b3496d92da18344b94d59a3ae1d3a6aac6e7228935463a3850e99e31b9c6784d458a52046c37f937e9a7f44c48488683226534f63b08d398a1a059269bc50d0ec534ce88489f09a5f08a49d84d2d894605c2693c32506525002692c73d0a6e0ca423985290296143a435c86b11253476317875e9a37148c2474d0ba80605c2682c12f0519340e0e9863e99fb0b7411d4cf793b2271419689ec99eb0a64a514cf18a364a542414ceb889a4b52671c48b069d17de2d785f70add337e26892c499bb48649344cd9a44605ca66ac8f302e93346063817489c313842779158999b136490d922a8f7f012c2c887be8cbf199432f856e99932b1c56086e71591330e29a90de992f14d47058e2121be325a65fc6010add32e601e914c996f06448d24cb584da4532659c18d02c932c6a4285c8995b00241354cab8a2a4882652c049202d327e2c68c9d809206b264dc58d191f010c0d642318d6608c223dc1cb039231c423d81c2990716d46414c8d8392009a644c3ad0e6a1042641c6af0c8931f61cd808498f70e540434c718abe06fc0134c6b80ce0202633c5b50385319603380630435318e058802698c307249e64c558ec232343b24a918a6e14e45488c5505a631761688a5498ab2a4429b8539146e0b5459a43f79c8e0fdc8a64c5380ce070a628c5e9038d311e3ff87bd0c2130d62f594049067179430944fd881645a225dc4ff09e6518a004c833045212ec6288c53001233246bd400998a200240548833045212ec0f181ab0352065c0f4850109fa038462e8c35014e32b410e85ef18a930d64198229001202a425d81e301d606a46238c591869317628084f319fd311e00480eb18a631440548833045212ec0f181a90546311c62cc0630101314e6288009015220cc11484bb03d214d429b8d791b76316418a80ef1b861ad423286390f3531464198c5118a60c246774c539bb2314600480a9106608a425d81e318a21404279816702d20c241218da498a320cc25d82a91ada0c2467144bb98a207244198229001212ec6298c611af5314e18083031a0512ee62881c9106608a400484bb18a6342c6bd8d6129f1314e6308c5318b9318629a853901c232b407580dd00c6311a629c2090612314a62ec31319ba0824101820b29f2326c66f8c3119f912ee62881c9039620cc1148009035206ac0eb84bb041231741848ce501c2326a62ecd8f18a7038465f44bb81521404279831518a612ec1218168897702a425c853709760a2462e8c6118c62c149678ab898c7378c6dd850109fe13cc0b4824f0eca379c3a693c91605318655792cb15f93176054850109e64c32629cda9033614d429b85391456289c519891318a6287c9348905247a45745148c5d1b2a09746978205040e32b46f2840b0c9a4adc28b8cea98bb13cc2548243048a4912629c4b90976314a628c1c9039620cc11480090152317462881ec98bb20cc11482c318b20c540e5819b097214dc25d853918c228cc48982d318ba287a630c83304520b0c62c83150396066c25c853709760b4416a896915723176144828d047206f48b2856f0c561e6a62cc5370a720a7468e8a1f05aa2ae2628c19b106606a40d581d718a2315616184b90a6e12ec29c8c551466244c1698c53143d315616184b90a6e12ec16882d512d22ae4629c289046e08e40e04c5189fe14dc29c84f304960a743b28d1d156e2ae450f88c91569313e1b5845e986309b46904c2b85564aa2419d4fd10652a4616485370a720b141638a4490cb14dc29c82ec9067002427985010152059a23dc01d0add0ad6121828884c3288416a8aca84230b1c1648a328283015c62440958122071a004c2b5028220cc1118009012a00bc0d087f50fee47ac40c821104c207b46478d0508f63222130c141056a20cc0048095005e06843fa91eb0fee206410881d90136098215bc057036d098629a84ff0a7213cc07280f1056e037410682050412014c6e78d3f1bca06c4130825f05e636846d78227048219f43b28a911c450ade29b8cb919660adc11382ef197e1aa43d142118446063c0f281e3042221946158d051862039465a91a5193d30c60788215186219f434f82271bbe0bcc6e14c318a7214d404b80dd00a617bc29b867b0b3a06d46168d36985714d429b85391b9e34fc02b81b104b60a8c6f282ed05de089c078867d1855219629a8539193a21940728cb890cb14d429b85ef0b7219ec34f80e501e232ca108cd651a0a35748d28d250426541204ac0091066088c15a8141012a07940f182111aca373c62a85a71972203469f803f0a6a14dc29c88651c2215e40d187f710320aa41518da11bca09ec17682ef044e) (q (ReplayFast.packedGroup 6 0x8b414e83151c221aec351919b15e53846090851509a214fc44691ab028a05bc063888f23ae2c4439b874f0c06259c579865f1c21196e14e82dd0cb5377e24088d522de1be438084db1ada1454910851509a214fc44888870dbe2ae46ef82910e561c1496fc79705c24f82708c45b0d89377e170865b8f2e0c5411791bb04a2067432d8d7b0f1d280e5ab8afc8903280c2404ce785aa4c0a630c22d06252d7e16c83129407280c5ab8b5f14512d9e10f8c6104392d7e28a922115f9280e5ab8b5f04d61454268853f111a485c5198a0316ce2ffe161930296cf08bc14e8ce70629280e28a84d10a7e223c8eb888d242e14b437392d90e6a280c152918a96bf08b428a829d25be4ec43cc922116212d5e16e879727e92cfe3cb9450931708b418c448189022abc225870909461c1459f898b15712cfe59f92df14892cfe28a84d10a7e223443791ab05c21e5c3c786470cce287c9b48aac8903112c2404b258cce1cf494b878889032abc240898b0a2a2c5650f88c31571262e170895893131e5c48b8919148614a49e3873d0ece1bdc9f3876292b3243c55b448388b63842240c51509a214fc4488887111e475c29686e70e5609ac117848125be1cdc522875123160a9447d448185221e5c17083148253256456282db0252120c5af8bc309b20a5c4c4810b05b62d7c386811b25f22ffc60a851909024d7c43a86df242e4f1c9348c1693130b6c5af870d0316052ca3a8c151bbe262c5ff448393122c54241811b1649262658a848313112c562418b150316052c0b28523164b52dc5de4b1583160b6c0a58b571317148c0b2448385b6120c085938913162cfa241c2db031651d424194b705b6062ca3a848327b62f22241c47909a214549bf86e716cd04a6094848317fe27be08d8523031651c2241c2db16be1c3414b89ef13e2062c24192f9022e3054294948f05be21da241c2db16be1c3414b851909b227bc4f8818b02960f0ca3a816502c6305427c86e70fd2458c19588dd242e120c60a879b182e4b64161831904522c92241c18b02960b8c9279473030a12bc25f84c1025a025c3c8802728d22c52094c483025226248d1c10b09a2376e14b8b698246497a4c4c2db02362d5a094c1290dbe45bc0c594752345120e09486e70dbe120c08581171312262e14b812326b92626268851505b6062c4c4898b16ce14a49e3948f16d21c2443b82c30e72112c47d48778296376c8ad448382521b9c0c59475161104a616d8129090621da6edc185012e376a43bc2db0316052c0b2810b02362d5c14b88768907148c6318b568253134428a812928ee042c24185d1111e4aa2094c2db02522d9c631d16311ce48f48a84b15807e0e82094c4d10a2a0b6c0c5853f111e1744923810b280604b4094851509a214fc448888702c6458c4c4898b162a42ac63154039122221c446921705b6062c8ad924f05864b648b18b68a6cf0e949b383a2a7bb134428a93dca8034efc8a8495992b22b129f5c8e7247a4aa29e6c59128894dfe5ab8443167d4b560338084a317475c2e8851d09961b9c23f92d50e61110e221832d231614f24acc959145939963848e648bc3136c2f0495992b22bfa9bcc679266f1e442849317884e10ac1af8468a5f3042c08d941517fd48ae287918f24554bde1148314a5d701fc1be52cf8656124a915c67907812566967922b09a2147429f888f0ba22564085811b248e2bda4acc51d25d625649108b0a92b30f0c090851d09a214fc44691ab028a05bc060871b05ba0a7429192c30df21c044ac895b04d648bc1148791043e06f492552c3a5864912975caf725bf1474268853f08d63664373888f23ae2234299851d028a1cdc41c92d5878e1d3a967d22b0a3a134429f888d23564b169b78ab2a587136c95f522ba4562c22960d1e909254aa622594bea4ef065c12850578a52415c3b2850d0e8205a404d81d5039948ae516922b24ee2d7c965936f182e1fb49f593c6a4ef14548a8888d2356230c954890f058649da954d36f16d14a56294811b0dfe4afa915c12124ca48ac932851511862c2a93bc88d248346ac987522ba57a305a911d25d29150a1e1438728a4370afc50e5205a45e1e42503ca0705fd46968d59217234946c60a282c71d0146961679187a60213bc54b51758592312c6c25133858e048498791751015442626c82990e5d4386143874ea1bf430482582a9214d42ae05b811702c541560a780b102cd411e8239055215e0aa48705047a15641441509046a1570acc15190aaa19b0c9c23984c2803f007c23b9456a16f07ec0fb8790a103432c86c83d51de941c60a783bf014d405e0ce819905153db62948f698a1a059a711d077210211f47b44e21a1ba3db423e90ca9b9f0b1c6e74e1d8b1647da70bd061216e0aa487b4e15829a067411d856923191cc6235851910ad1ca639484970e61384633593989c17485c6c24e018e1219343b9928b28c937f60a293a499e3132c6784df784b2094436a823a9be7034c8c14de7922e24640134de5a7024cdc0b147b5a51a044c3da81669bc7046c0b24de18cd6466a6efc51d065a1fa26edc12d0202009a6e7c2c5059229126e3d071219936fe28e945a9b77136498b4daf899e49da6d4c4c9230d31362678c4c8e5b13643964d038bea340a638c19918e136962c491e29b43144c9614d99898e) (ReplayFast.packedGroup 6 0x177c800844d226121361208fd31fbe0a847dc46738e92190453d8bbb29ca078411d879104ae1c1436f8cfc891f0bbc0b6861b0e92280c3cd867306120c441e1851d0a46183496186df0e023574426826b1626123c0b481ed0a1a0914547871b27ee0a12247c60d0e921e6c1e185232586147436f87010df235741358b130152055c05880b70e921e6c306851d0e6e1d3c47b886d151e066c29b852308e20f0c966844d07be0f7419583ab075a2354247850f08d212ac3a287790846276c0e04b1383ca09148234971852e2c4a4b7c5372366026c2878745039921361e1852325861b7c38086f90c1a25bc86390c1109a07b412282a1214d21361e1852325861b7c38086f90c1a25bc23c884d12e23dac128900b047600e407e81110fb61fec0d0484d8786148c961871b109a25c612281d521bd213605b80b1078611c4128819d089a433c234846511aa136c426832511a125be30690c72182148c28e84d912de25c46ed873702d221fc28687052409376e1e182a3089a412c8678879023211a26aec74929ca18ec3a287910e0a1c6c5478cfd89b21cdc43f4bbb8b1e16442494a7b8aaa158c31d467385de05b430d860d0a46280c3a483c302ca4b0c37c867302c6053453d8bbb05ba2ffe114831297773f14547c297156129ee0ef81e1062633f412846738a464b0c37c870102ca053c0a6850d02c6190405f8013002a0124a48811904a212b4234823b05ba1e4433991a71fd528d62268fea94070bbc0b6867d078926262998dfc8903132c26a8bba878b04a4240861b14560f14268810b1bb6042c08d89891462287c2688515053a14fc446921717fe2a4a4c4ca7b140626243cc92650896368436f8d1d146926264c48a449407280c5214a7b94f228f49328a7a94072d5c54743c5a346280c39a84d10a2a14b408583c5023628a21e2d2471aba0f1443a82a5242e4c0a501c10b023643845ab8a03147943865018a7a998b1b7c6d04b15886252fa501c44b19bd25663cb8cc48c37186c240810b052e136491d461b890204a44ac861a878b134428a83c490ff43843954879813602fa1e2c46b19be491c67883c510f221fa4acd151111a46ac28a8a0326124ac44ac8b14a613048495e8b5722a21344085889124b638c4148822d05b20c543cc8b10940713440859151111e174428a92471406046c5574a0382424af48a8888f0ba2134428a810b248e046c5014b258d3a086230dc4810252186c42c930912ee2d8a42cc121257a2c123f0d2bd1839186e085811b0c361e5c5ab8b551d560b8411682910629186e08d810b0c36147409084d905aa21646028bc50dce01fc3f0461b91921cdc0a28533180a462c3f5930e89031204515861b09022c929aec523258345bc960533b8b1e1c0a592cb2526752a963f68aa4a6774b2c582936f0fda221c8b186df278e2c0a95fc2970e1a221c414916304ca1b7c1198254998b199c6624de185c243926efc36708552c9639b814505a20a5c09385330e1a0f0c135936f0fd61fb48c588871052458c13286df0466095c57a81a90356148c8b7834d092529b61808fd892731cf43b1461b8902186c51547678a46143a30dc121090204a46ef8a6d0c36048498492bd053a0f0c60e8bc50f3214a43b3929500fe30141a4832d010e3aa230dcb63167a14a43cc8985130e111c49c873d164a1d8c5a7861b075a4afa6efc4810252377c6f08121257a2c14984d265160537865b185290f3204846f0893996ca507449c4de1930a261c39e8b251bc21d8c5a7861b086a4afe063933a9c230a8c8264de187560eb40d28b4e9bbf12040948a6d95622d5c4648b0490b30484299814511921cdc602918b0fd605bc06080c710b22fd2455c66b08510d7606c802680b3168c02c835d115512062408a6d27ba52dc5114d7f8a46124a6bdc6c30cd61182536c48102524f745364cc5834a523428483bd0baa4c22536c123052e134428a8cc527d636548b185c10dbe45bc51887990a521d843af850d0c0605a405487bf0a7e223c448886724b62214a518077074610b422d83df07ba11f41d68a6c998b134428a93c30dbe1b9c8b78a2890b3116c6f0465b9af64f82240c1291bbe196c24083c3143e0a7494a8a31045a0f0c291829d257e1b7c66287390e12134428a844b22a223ec3f8888d111e2244150921723ae221c42c876d0e9e1c9c323859f0c06181c30785c10d8a243448884611102102445e8652998b3314117826a998b0a7451987d985ba35fa32dc48111aa0cac8b786f90e021b7c97e84db1ada11e450f865b146608b4518836b0e721c2426885150a5a112c8a888fb0fe222344478891054a485c43391d7110e1db43a787270bca167c30785cb114a229c44588890fb220743298227075a461441c80ad08de04446624ddf825212046ef8e1119560b641169151089622643eb888d23560f0c14e83150f2e048429192bf0df21c04966826b010e2b644b4896700fe197c9db805f01821ad45b380b725f306a40f652df8c3e15ba708c51524422ae42688515089614f4448925b0a460f0c26881211c224afc380893d127e0b843cb8d7b25bd3846148813f00fe2aa26efc48109b645bc46a92fd1ada1b7c38086f91bbe196c6558e10a59b05349664e118a2a134429f888d23564c3c16181210a2a134429f888d235605140b780c70182))))) (q (q (q (ReplayFast.packedGroup 6 0x5cc15c87530dc2179c09280910f8a08d217dc84505f5540628d94fd8dce48929c5c0990781492611282fc82e349240b8442f885e4e2aa4ed22f276d469626882cf0e1204848d284e1126f2234a4e8936a9f71344a3a43c58a360f12a6bc4b10a1d52e628d9224a4a71144929549d89c614faa46c527017a059aa43c631017a100aa3ac5170a7d51c644d87fea8b7145ca0fc4d1283d515e33493b699e31c6c678533389324ccaa28c679276d1f163e281c6a85319ac361541d828a0b1ca734cd1859633429f3c3ad27cd216639e8858a6ab4d549064e7d9dda39f406f8f3aa55b1c749564cd1824e3342a07c1d510f150162c88348a807147491253f78dfa1bdc2b751fb83ca078c30191faa7eb17fc1e053eb886a46129f3c435082509be13784c291730c9c45c534b90ce475c9a54321836a0c8440453dd8b22161c1cf4835906a0b029e1c22516114ede38d82e70f214ec638d82e727c14ea605888d0a73b19ac36251ada35a03da9c4c0c101ed4da642b87eaa52f1c6c173878ea4f71c3414a872a9f7f0a547df52418b0e175a3f0c3ad0e61002600493690fc20b1c09091c90fda496c67a810b053e4afc55848598a5249ea3f0c7e126d200240b688590e7a0b9c9b0871b0f2219e40c683c308ca0a6409082c7226646c40788fdc99671d9499591648fc31f849ce8b6326d20a641638121001249048e492970fd9287608d93548fc34e249b48299024200240b69241143a32cc3f0539da4364da2659c2e70e364cec27c850d19654e261639368a47713e491d537f8dce1d42920c1210216528c92087de8fc30afc3f05297853e4afa93dc793252e49ea9bac50b02d14da60048ac2a6bf1bf437b922ea6ab1c048b0533b8f1649bc3c85187a356485c8c353098e7a1e4ca3152ef829e143a958c6df22dd49461d6886f1072126c476523b8a1a05a290dc29924354816281842aa3c316f40e151b38aae157c2ec4c9d8aa23272866c55f0ad21c7c8664d518ad215941948d50a347155c2af85d6a2db40041149355044144c61d286b1074144a62ac85610bb144763ac81eca1c3076c64f50df88561aa421250d78a66051439b918aa1a701449ba50cf8d3e1e22863c07f1cbd42ee0438e5ea14f154c8f04009801225dc42c50738736177a833c14d04754196a6b8252a097154c2aa8746a017148c249916f17764e727fbc523092645bc0b18bbb26b500260048b029fc3148c08d92c291c70e3c471834c9f3b05642874f6385524132786c5f503990f7e0cb819b03c50f6e1ed84df07bd386616a82d116c923a68b188e926dd37f62e391349bb71bfc9614dc7895a12bc14540a381460f026b8c38d24a133c60dd828e906b161441a43c58996491a004cd7100120f14306810b0e6e33c457a4d718236002267ec03d0b0a4ebc19a4cf98bea18ea64ec55b0c750f16177816d0789323672f94b91f612b3e03f8ace96bf08bc18d4b1384522d7a51ac6d30e8d280e063841292e3065c12b48e18aa6158c381484d8b2e076c64e400980121474177816d0c361834426829119f20a74558870d19f9213647082ef02da186c306800914061d241e1884d12e2096451a8a8f83ba19024b8c31504b225c451accf9229125c63a485930c7653942ad86451aba0b64547484d801233e4177800902da186c306884d11c20c441e18a03061225c412c851d223a3864880826b234206ac8fb82a31bfa44a483283c903aa3c324b8c7490c821e6c12c825503ae164c31d94e50be21e44140821891c32134177816d0c3618340048a030e920f0c13f88e1061e0c048818ddb223d23860048a0305de05b430d88e107861d2413f86df12e123861778a03001205b430d884d0e921e6c184831104d60f0c13f860d253a2384589819b151e4b3438d8a35048a165c0d482890e0604c42b48c8c946b066c6b881ed0aae026c05b89dba59a1c6c468802703760a32470cdc711c219e423248e1a0e6434c34390d6909b0bbc0b6861b0c1a002450183c311c2213467c8ffd19f221347fb8163060633e442687490c8207647eb8fe105463e72426c74904fe3fe4181884c91c30bbc0b6861b0c1a280c3a483c313b60f0c501800905de05b430d860d0e921e6c4708a351fee33e63738af4946b1d240b1886d22d9238650182ef02da186c00481630e921e6c1e1874904fe183451a8fc51ec604dc72d803f089a3fac1cc8a8f19f214dc38d88e1010140060e88878946b0f0c2348a349b171654247c04b23ed09fe53d933a84fb09fc13e84c280130bbc0b6861b0c1a123c1e18a031b1600248818ff90602447c6ed916f2002177c8a04ddb84820a8485d40098e92148c5dd863b0be217d42f9855b29ca190423880090c8a143c7b58ddb0616055c0f14ddb82c621b46ed4f6b8a46092c9604ddb9ff63ec43438ff29b17123c177816d0c3618342918a030a3a0f0c96186df0e02376c4b8c60d21b2440c28e8d8b062a447c7b582a320ce08a44b881f51fbf1c6c3c74f6b85aa2c126c5c2c31b1537f639b89892751362e0a28d8a9bb7148c23887490c8218ec00485f30be2143c0a18229062a0b0c6c5cd8b11de4bba6aed07521b61a1c86a49db8636058c7fc886d83be1902339c4a90a1d123e177816d0c3618342918a030a3a1d241e1879b091e0a44187830302c60594286814d053a19cc426916f08d2) (q (ReplayFast.packedGroup 6 0x4dc86e8db521a23bd447083e302ae28d4287533789a251d444691ab25d7046c99b523389a251d4446889124b6217c8d585270dce4c2c08d949b25d6232456c448d856a12348a9888d112246ac4439163246649b69888ab8a467123493692328b8b0cac8d581210a4e0f0c29980a902d2050c4ed816f0c06031c06280df0d3204fc2e185c50e460ccc43e884b10a949b69369533845209aa936c4d1056a11548a9888d235649b437f933705b20a7444785d1062a1d64985851308fe0caca63cb4913b7149c4ed526d856a49b293fc5270c7249fc905526da4da454c44691ab08aa4cdc9d0ceeb0a1a2d2299bc10b1b424c2e9888afc9b0f1bfc93649db8a16055c202448d8a4e0ad436f89db08aa454c44688912356217c92d8d87023612345a2d2eb26224dbc5a24d87856a276c8a9888d235611547f0930b0a1214345ae8d8704d52d769b7931116b94c2e36f8eeb8a4e3baa936c5270236124c14e82590a4e49b4286920b237549b63b286392375276e16c82b524da142498587410e7e2fe414e86df0a4e09ac31c80bd045246840f6840503d2276c0cb8325039207026c3c6392416149c085815b2742361a985d153111a3f868d58fe0a59b12f403a526d8dbe149c7759233a2a622348d582b51fc34c445884eeb8eca3b8631c826a99d7212c4534c6d818e4daa5a4d20b04d52ba6468828c91fb276c13542b5828a23f415a812115d22d249b7930f02de0b0c4878ab7018231b25a4c7ed2356221c446915122a62f8493293c7236a2d22574c2b505de05b4574861b15c12ba60a2812109a251d444691ab02de0304448925b0a2e223c8eb8893118e219c43f82d105861cdc47e82b508aa2ba43a7860d155631b638d937895d3030436f86e715d218346368647266e12f421584f70756142c1ee80a901be48cc0b44c6d8c1a33ac34980e526152fe608992cc95d32aac5668adc91fb0ad417784d102da0514574861b17a210fc063812111f92ba626884550a8222348d58ae9028a0484987816f0586031c4878af095d3134422a8541111a46ac447851723ae4dbc0a2812102de031c39b8ae90e9e183456d4ae98dbe1b9c5568ae9159b0a747f0496f80fe49b215ac2e109a22fe422a85411122496c44691ab12ee149c299814502424c3c0b780c1056a0edc33c842b097a0c9c1a984b106ca1e443c7850d0622087c10e81992496276c4b78169021604ec07280df1dca31b4150887d1dc238c439082471dd5276e29380bd0c6e07b42cc8404856b134422a8541111a46ac0a2812102de031c9b782b51559253e08d92ea856b134422a8541111a46ac0a2812102de031c57884d108aa150444691ab028a04840b780c7056a119c043927315990ad626884550a82223c8eb888d23560514090816f018e145c39b871b05c2253c4a8829d298e1d3c301826b017a08a40f481c903da06a446882b513b5531e36f86e7091a2ba25fcc9772a6610b421f845117f14ba633c955a97f313440a28bf9076e19e4aad84271792030409092e928e92fe62688bf9298e51d2a99c4d10a8222348d5936f2a662acc33c82e1028a0edc38d93b70f1e0c44090816f018210ac10e832706ca066c925826b0c6e02f40d581ecaab70edc22b9398aa6713442a094c7828a22348d5812102de031c5765443876e14a431c80bd0ec61d7c20184572a6545ee294862d076e11648bd8663242a537494453ef8fde46ac439888d298e104a5ead55d27de14245ea80c1028a0484aad8a9705862b9c28a8af325fe2a4c56c829128852f560a284d102422f540b753efa42a4fbcaaec44b15cd4fbe0a2955d26de2ae49f78a96aabb4854aadc4d117ab46ac446853d27ae14545ea55598a12100c22e95338a1a1424a998168aaaf13440a28305018e10fc090816f235622349eb8bd5aa9e2f52182c43f0a2a14f444691ab10de0c129b8c4e30a790c161d680c726e106963338959034a0c14a3052ed81824bb2aaac5270672526c0ad83fea8ab554c25e866728a9554e1db845927a955469ba83feaa9f1bfc08d92830ebe1434805554d8ba60e8aaa5c5c70a75552639e93b6aa8f06bc323821aaa8b50e42ec554385ce3f72aa0c2d1165954fe2c891f6aa7b00bca9dc57f229954e619689ccaa6f51047e455358afe068aa99c40519c7013c6715531889e1502a20cfb105ee3f6246ec8dd2882239aa97d4471c62138c911552d91362022a95c00915bd4e7e9cf88428c4318843b25441a42e48f4a2055298fee4532a93cc2b04c9549610093b6aa47042ca23552185e20bd47d24cf1826233c2a8fc11d22dd54766b08fcaaa3753748fb4a9b8dfe2a6aa8cc11b0dfe3fdc6a2551780da070aa8ac5910b1e48fa1ecc3ad07b1544e39a8838aa230b4443f550f8a16059a8bbc12122ee05ba428c06f10a154362b791598df24caa43fc51722b11fa638487350fd2507c1e5887eaa0f018c01353ff89964ffa9a4c51d26915106a209300a70f4e1c1ff550587da4e42740c2cb024e3a022a7c54f11a54cee90d91331605489e01f8878a2670a6489951ada35a05ca899c2c709a204849879133236246ac4468fbf81e2150215ccfbf05711f1638d82e726750d16380834509250ae62689475111e475c446882f2356145c0a282c7057e0ae2370d22728e9127605e81628577042ca0d42b98e6e489424e91c90576) (ReplayFast.packedGroup 6 0x1fc30e487b8cf2198e9b1878e8c5b1e5ca2a461d810e017a302c6c907d61b0a1fdc4cf0579046619c81192936136c43d810b022a22e4a2c813a857b11440639394853748ec1fd41a58772180203ec16d031a002c0d2862d00fa22348ae89e713d2303ca1982d5180e12543cc917b17d501f6316816d031a0bbc00591ab0c0a01f459382bc80fb46aca1a861d180e224492d931322224dbc50a8a17181e030c062812100fe0ad403e813b021a0a6a302c16d031a069429386048c5b002c3168663111a494c51a82bb179b134c8a98541087e2fda15ed3390579198e8d5816d031a06940058d8727c518b60b6818d034a0d4e316879906a50af69888bfc834b002c3318c0d034a2234a4541a58016198c0d293b9221e46ac15e8b27a2fe030488842bd801650d48d5861d24ce1e6c0b6818d02420ad416c82910579198e00581a52772443c15d8663111a494c51ad153178d198e00581a52772443c15d91ab0c3a133c3cd816d031a04849879311056a0b0c148831504522c9a0d2c00b27b20edc22c81a5181a50d429f888d2356198a30ed3111799069600593d90576499c0b6818d0c3a0692331d2ed2221187629a84710a4e14346a88459053a2fe408d89d502d202cc05c802706ce197451a87470db609520d2d4e108e20edc22c86630a4e06940aa815707fe100c192861d053a2754a865267828a4f8c8d5888d24a62d045e5926717994f8e9b7931116d94f66005910f277310fc9689355911a46ac99cc0c722230514a84510f97fa4f645fd4a03a222443c33f910c892b031c21f93550a82138c26f849502e64ce450142fb85f622629cac35527dd4df63188404a6bf10fc8c35355887e4adc8c3888ca66f18c422e84029a5b19dc2154773a356485c3b8877309de34b2603d15d0a821154603531986520c94202530b8e6a1d4a975c45517ed3ce676380eb1e710b5e61282d716d54b2691e947499d31f7c92d91ab112233a293fc3b71bbd303628b8513181949de3cb93f2a4db48f47368ce9a916138c54b42d789a6048416b871319d1498e09d810b1691491e9ca890480fb01f4087813a97ab51d45ea518790de46ac063817502e61284964493789a651d246ec4d111b91386270812109a21c248c3893699671cf49db935f0cea32ca919c11702d148562db871ea3df11dc11d50578baa415a8aac049281d437606f8ea4a19f12b46b69354a0af174c2b74fe18776029a73dc527017a18dc20184050676119a710c63903d5382e23993e29bb7048414c91b09b430894aa54bad817a2eb25ead15d0a8211546044bd39c162232349c5c70d252eb62028401076e119a5aec6b5219d2d16316845d07f9276e4ed816895e3199c3d249d5833a49da4b8c19d12e125961db842691c318e43b24895a77e215622a8540909f1bfc93f48318e6e145ca3a8e7b0ea520be3ed884e9047144c23f47b388ee11d411d473b876e535c215472188fa2d6a30dc16d0319002e0b6818d27e2002a1a9c6ff0ebd069629a88948017002c0d283530c361e64aab8bd48c370d4c294800b0c0b1e64316875f242a5564246c0bd04d50d4e00581a505de05b433e861b15ce002c0d2812109a22c44a3a888d23564c6406080c726fa2bca0d2c97706a60bbc0b6800b0cfa186c3cb812109a20b84116831505220ad42688145091a069443f82d1155506960a2879713ae27545a68bad05a20694a738bd2891b05143cb812109a25154246947510fe223416891ab2a0605ba246c4d1091a150421f8af0891b22348d5936f156d0d4e5ab800b82424af400542bb876e115caaa42b588a201fc8aa400b856a002c585423989a2171ca98844f11220aec1bb400b856a13440059475111a46ac11c800b056a1d243cd829d05b20af6a99831480170ad48a9888d2356002c11cd36f24d9002ea99848d053a0ad48a9888d11223f8429484d108aa46ac090835325d6376c42f888712de0b6412d888f0ba220bc1778533062a4c2c23585131b4211fc087810d063e4884573896912ca259c1988145060a05bc57980c1018a030c3d587a70f66002c418882304721bdc37e875911c2071415e85c310aa1294383872324c6181416090c0857b1c9c38587070582228c11a873b057908e615a8967091a0a74268825504b208e482b872086a714a414e91531122496c44988c7111a46ac22a848d056a134436f8acd06a6088c18882290ebe1d8498586030be21a6431f872529ba38c40858e2086a7123436f8acd056a454c44682d9053a04848d584d12616144c1a9825504b2067411c905724421c821aec0d306b9238610b821d037a47ba390cae712d20514182816f15e6030410b821d037a19c42b785c5835609aa1a9c12122a6224492d888d23561b7c566930b0a2611ac16c8bf91126231c26885330216056c08b8e3102761c94390887d06a6488422a8ae712d2259c0a2826b060a05bc57980c101be03949188b6708363ba2246c4d1091a51d4448925b10be221c44691ab056a171422a88e122c649b2470c5270dce2d7408d949b16891716268848d28ea224442f8887111e475c446921723560ad43a4879b0a2e0a7422a82d9062a088c9198cad277225bc99b85c52616526c56c45c589a251d4448885f08aa221c4b78893118e22643eb925b111e174444685170e92149c2358479248e366408785c501f6))) (q (ReplayFast.packedGroup 6 0x1fcc48387ef10e6031c3268416aae74eb40c7557189b6021aab7c29922e9518e3cc9462a6134b6c26144eb8a524c2226fc4d10e1213ac26f88faaadb144c9e74b17852a2c5a951c6e70e124a8aab5cd770e9a3622aa7c73f2655518629486ff0236124c941954f0ebe0fe491d52e38dce4b8a331c299266633d21bed4610cc504d61be810b027204ec3928134aad31484287539186d60cb42238ed527223f92ab3ce7b256d55963b487a2aac7046c8b055618b1e18ea2fcc5f90781557e0a282c710fd33162168cc4aabb051443f53298a4e4ca29bdc5250c724deaaadc5272a1e1012aa2c58d2a890a160ce819905092c8e2bb8b22a72716a42f593928fcf47ac8ef91af0a8e1f9a1c4c4b7095612fc25894390712176aaacc00b0011555e2c3863a8e7714d4293873aaaab0bac06d87910a12143421584bf0311552e05e9558aa674e0c1049472a4fb49f429f55218efa08820b8c2c702e1547601a950d8bd2023c05794158f5a071a99dd33b015250520c1c14b0305505628c860d27fe1b9c9a588dea67750540858162a117019c98d491592ea4cec48a50899d9a037c72640998a6e1de404c94090a1d421e843908b0cfe42228e1d1c3015d540e9c5850e813f027c0a580dca9cf160ca7954e18332066c10d522b8a6e1de49155409a31e106c1e051998b6246642ef515fa812457c877867f21e1502687990fb0d1643fa65ad3af0665189e3139408916b110445a42b7805e32d415b54d780823162a6ac57f29d95296437921711da127c3b6549d89a63a9aa43c449256d4b2696488f6863708a418d498b85be262a43bc11710ed4e7e16f818b06254bd626892f48a9f153c37753158e724c529b5c51709a64e7c9b553cf89a24b9c6c252eb85ca4baa09ec123052e04f298ac29323f11f9638482990fc9277e98a89dea7834f3c3c85201886252fc24d888ca38f0c7c9e04d61aa3a3584a908fbc997f471c3f34bbb9776124c92283f909b64d6a3dcc47308ea140c2828cbe8de7160437940958bd20252379c47d104e480437946cd8d9a03fc3dc54599f263f2c15082b31f21123e2c5848e9f270a841548f9280e701cc0e18071098551568dc914ca66b0e5499a4c3198624532a1bc0e31d9950ce7d88f2901c23b5aa17c017001e0202a11c57f229a1fd48ef85e90fcd4fce3418832a7df1a0441953e38da21b6412b439d873a021a417c82f02214f66a5287faa773160c01c914ca72b202440a9393836a00140e35371825e10642868188a6d70a4c58b53638526508a99ac58b0bb94a1626b9284a17701fc85d5329817a523a976c2e3121d4bae09792e181b64a460a58188a517045c05b816882e305140b8482f905e0cda93bd36708d1499e750837321d9498e0118015017d495e0108013017d48c63fb818ea2ff0ef42154e018d0e1a348a34c9d88663802322cc9d0c8945ee3239464a22328c4516860d144938fe2688e3ea21f1474867c3ad08621834a1792b6a073454473dd4d501ed378e6f1909d0d0a425a6f1c6890d0e44d222cc527076e1164a434da58e7a1e4c400487782b621da6c3c5730b4a0dd434585ca9acb15dc65b833318db212c4014c0788424f3a24cc49909420dea09ac4d7094204d41bd4bfd8a46378a5fbc5390296382a5f5cbd317ab13442a04bcd90de485c20b472b89b20a64395477582960612277c71304d113b6115865f0d85126e29785152725103624d840d10ad106638d8790882f105c20a849f265105ce0ba81730942128c27684ef08324a2c3ba48f3911a23ca593c02b0ae60f54591c37306652c5e1629228946b089454f940a942f1b9c3f84a15828a0b1c0b94a1181b249fa470c52711c1279e925949c93bf051439c92570a81277616a82c7170d23ce0ba817309324dc245ac86f235631b2456c517256d220e06391ab10de461c161878f0c8e4daa24ac43f230e223424a411982da063403e8977023121ee479930e90470b8493b478d898e50da3c5c4c71045120626884808ceb1a8c6d244e589ca220a23dc19908f518b614b92908c53039c918437789aa0dda30ec3272071139e14b88b4857b10ec27342bb8a3a359208cc4d3024201f40b6818d028a0af408c82bb22fe18b4060816f235622345ea4119857a01f4005861d0cea0464314843f25d518a68d5888d256e4cd46064119801601f430e8675235622343f6925b057a134c090816d031a117408c853d087e277c4ee82e124ee19a411693e10e8a1b1c314920c8233134c28b8c0d1422046233ac14502424dbc987816f142e0b0c06389df13ba2d4438d878b0f1e14243a187450cea15bc73d8b228c3b0514090807d02da06340058797179a22348d5816f018e2bba15ec4d3024201f40b6818d0016279c15e862d142a18743f691ab24b6223495b8517181a28445e5807f0276042c17086790f1a1e3c3a290ce8c3b0edc0a28121261e05bc16180c110f50af60a28121057a05bc50b80c70c390af68d5888d057a2ed45fd851711590af68d5888d09a610fc15e92b70a2e2f2a50bc14526de05bc06393b116a1279e0a2812100fa05b40c6800b0f2e2854968888d23564dbc0b780c1018e279c30e4a1588aa11445e349e78612134c968889124b6279c33c93b70a1a498c03f8ad493cf0edc2698b4100fe19e409d842b02162c5c25e92e1241518762338bb525d6) (q (ReplayFast.packedGroup 6 0x221c93d93ff0dbe10dc4f0426992be027c4a38951002a0094011801d09a210bc21f854117d6223444789912356475c91c8de71a4a263c39b82bf0a2e53f43a886df24a1065616282950e1a1344297831d0a8222344488899104a221c92d884524f61cbc58b82f90aea048c4429363032a09a4132802d0b4a0ab415586cd25e611ac28983b3107110de26d94aa885f192c2178843247a10fc5ea442f92a62c5c28993cf04d625a4275896284730c94194946b09f214943e28a1a813f251c4a8846d0ea610dc04f89f5137e133ca98888d2356485c91c959f125e349450c409f928e11b43a9842f047211b48d18d33244a1d4c692809f0873249c00489cc8473254421b84d1087a15044a88437111a46ac90b8d850a420a6491c8239138a248221bc9bb140227c426a843717d61504507888d235648e4692892c885f11b44ad846d0872536422f89470ea637bc24091a312a233dc39e842f0c8e271c4dc8f931a4a24824e3c3250b8e448c6d089c7297a0cb44488887276e36bc4c149c7802a0094011801d138e4f5c9db88911302221c6d7c70d052a36ba217d4d908be12048d18951064a25242e391231b422534a5e9373085d3686a9c89e099ef536422f8951064a15942af867b0f4644ec892864d19ed10e64a3846d0ea637bc8d189510aca157c21c89b713ca171c6d0867b0f4642e44f64da192a2251c3a9846d1bde120421c8d2513c2507449244398ea6251c2368def12a210e44dc89bb087a36847c989209b434f5c44692171b0a271669289c48873251c23687531bde12044a8809f0a2610dc29e888d242e361421c91a308ce34943d18dfd141d10e64a3846d0ea637bc4a8809f09021494192832908ce0ff4301941d1b4224b204fc7530a4a11b48d18d33244a349429b873d124e382c21c8951003a027c23380c71ea148962b2855f13e225444fe867b0f4642e632691429bdf25444fa8a0113d210f49eb888d242e567c50c8d251bdd355623393868ea7257c2b48557128e11b43d287530e06468c85c8d3313f635544f050b98ad2155c4a8894708da1e943a990b90e06468c192843d244a27044f585c727ae449c8a2889108fa0a64a0d522592a2251c23687a50ea642e421e848123460afc28b853d111e475c91286e7136e171c87e50b9937628044f88a0913ca10dc9eb87ef8dce1fba3a9c95b12a20c9419490b913ea26fc509843d294e1cdc15f8517111e475c15d875313a6180c28f846707f942e623c91a3064a0a6429193710e6e0afc08d84930dbe4df485c90d4a6fb1fc46995371853227ec11c89c0a1734dc419291270ad2155c96e824104963de485c901f007603fc9ec914ca6e30c9489385810b0a4514125901e882f1cdc29783ad082d25ae149928488db251c4a8846d137e26e42688f9312424dc44e28d85120a48f458a89af08de25aa9b8c9bf1a4a270415f8737064a1fc436f86e71afe26da7c9c4d1283911b64ab8f9312a20f0c21b8015003a1184042846d00bd49461928d7f1305433e09792909f2725444ab8437128e008c00e8fb513a611849298beb111e2b9c8eb8f9313ae34943c9892301ba031c7ab4f938e6e0afc28b8f929f6b11bc1354f938ea21b7c19289d30dce27246bfc11b1afd37be4fa892f137e10fc16383fa8c97136c6b646498dce266a24dc2e926e111be2938325065202f49be446d80fe2522221c4c70885032e7e58f931f69032630691ab0a2e1cdc21e852f028a05bc06480cb09364944867846d08de37bc324864b006e4feaad3cfd91f3e0aa47dd52f785c24bda923d24724d1569621f8438ab471eb462855a18e721cdc50d559f8592567aa08d4111fe54e8e09193a324d1567e39c864d0ee1566e19283290a4e0ff2907c2990e124ffa466c2bf0e6e1c3414a88cc85970b2c90747e98dce145c26887e8a5c7134497154d38eb218ea8dcc50509fe130a69bc5e50afe18448dc94f28caf13ec69b46558caa151c32b534d82424d3296fc62b25bd532638d87a2a94b15d41b98826a4f3073c647525d8a4e059a90cc0e11e91389e0708e269c9f392c72782a91ca542ee091829729464974a6450098e724c0490c94c891cb065c0ce9009032e405415494d290c31934a5246f186d642ea24cc07f0b8e114c93c88e511ce21843788498aa9f1bdcaa7520f828a4f4a167c2cf241d514eacd8140882f514c6df41738c9a105c0638172ab3b0afc8e7426d84da32daacdc26d29e51dce37393ff0ee6237a979c6e90dc64bcaaccc2df0ee913a620b9310857b0af425284e9276949ae26b926aab2f0ba47ef5359818e10ec1aa812126b24a129a6c4d700fe4d329f2c59527c923ce1cd846887f7031c1fd935f11e52c8e0188b22a6a70b8c41180890a1a4d4a8bbc14522ed565692e9362ab27161c34d863cab2317bc350863eab1f0e342ed558d87da35c28cbc50f0e7a465aac5c58b26b556262cf957d8b9655f445254ff8b4a172ca7f91aeab0f222432955858d821e92ac1c03f18b1209e01d8826a9cf019404051ff871e020a376c47d1fcd17362c1837329ce1fec3ff91ff11161bb42a485ccab03012c1a6916f23ed069e35981a6aaff01149d5557da3d632daabdcffd2af33fcc3928fc8aaef0dac041557588fa00ec366449989324a12a5cd38307511fbe4478773a3ae52e2316c1230c590b3e1678772882f) (ReplayFast.packedGroup 6 0xdde2278376909f134c92f47e989a62da23cac4d32a5d1d4e2398d508ea300849dd461d8236213a274c4d31c61128608d8f6a866f00f419b4497889640e2240c1bd051911b62bc80392911117e293852323ed10de2c28cb4885f012c3df83f9292e4eaa20acff90cfe3fca209c4b50a1d10465298a4b0dce2942206c55525350fee33c955486b70bac33c80db06fa55543bb93c086b30d6c4fd431da26a44e433f913a85571c34091887c847308e44db4173888205ca0cac4310a2a125c24f853d26e623b20a3c8990fae03ca064c5151911027e04f81470192065450082ab125e27d49768a1922a6223490b926905b62632155c14713ea051c0ca8a0112a210f415584e914310aae0648977013d06560a38951013e03240ca89f5055625dc50c42ab89a614a4192832905aa4c448d5888d162a274c6938b45085a0fec4df4195828e24bc04f81950193051c04f8951142627d428b80c9055624bc16d818b131a0d6421f924714310aae064814713ea284c04f81450a2e488443f8a1905a21032064c14713ea284c4848951064a0c742b285571402104c4e9863b01920aaa171c46b098e4802064c60d0a2e1cdca458121111a223c0648d588557051c5008a130e6e27d44a885170826274c1d68411143218342ab85650c7615a404f852f004a24bc16d82e3249e08ec25784d31ada2c544f4888f23ae1cc46df82a5055642ba209c951028e27d45008a13013e104c497932912e9104e21e851726aa4ada206cb5713190ece39c933086b71b9c4f043598f2e4d4a0a3c95706b2051c04f895106b61e64294800b09a205146808121257a0ecca31846f09d61ccc90089d8876715942b4802500460734ad3823b24ca25e21adc14700160d640a283b3081a0d6c28b88c32a222642206c0250ad208ec04f87971f7610341508fd8881b3f1c04f43b3828e0d6404f895116ae0ecc1adca1b05aa13821acc147013e25441ac835b13e2048495e8a0f0f2a28241d9d35529f50d6e4a88957087a0ecc0a3435992ae25440a3835906b610f41d9d35517a90d6e0a289f1141221fc28b82d505a2522c5078ab3111a1c6c21f888286b3051c04f895106b20d6c09092bd267227f43f693c724ca221c36f9163130d0d6e0a2843d17aa22348d59313255e243c4b4435982424af44bb8a0e863325242e3895a855b27943738a0884731b9c4e041479226051c04f8951047208b40c5949303160b6c0a5853908e63544ad085110a46149c26c82df06260a4415687090632263c4fd89d705a6344218cc319130e278416992a286330c6416989830fd2260218cc709254623ec21889c8855b286c4c889fd13b227b4386829708621b9ca2d4239813e06563cc817f8316262a0a3c9130aae157c2ec809f02fe34940ca82e3249e051c012856905b608ec1928015003a0204a4084672b36469c30e910d216a0a8487741958aca155c31d93290c7905fe0a380250ad2027c16d823b0316052c29c89510aca157c2ab867b219a17640bf81950a522fdc9a3948f04721d5c186895b12d219347f842398aae157c2ec8951064a005400e875f163a0204a4084672b4a385a0cac09f05b600942b4823b0316052c29c856508e6155c3cd8d510a4e18ec0ca8775063208a40f9896d208d065616f809e82ff027c2af85570bb2051c2b4818b02fe1e6c6b687032af505fe04f82db0a72051c866818b04720c4c0bf81948473027c19282db0a72051c86685570abe176400e8015010252042338529291e2fdc0e185650cf6062c194823902fe0c5c8b6875707f908e604f8195831656620a3c09f0316530204fc957028e257c04f894712a208e40ca4269844a0a5417e4195887e13442a0888d235648e42688541113221145f5836b05320ab413482c505fa08940ca4269802a0094011801d04d10ab615f851726d628d455942699bce2644692898e8473257c268894712a210fc2a0888d23562fac14c923904d2051c11c892d141e34945044239922604bc4af84d1128e254421e854111321f5c4228269028e0b9494880c1055a08e469287a51fbe0894100820d05fa0bfc15190448473286c11280f7015208e44bc42ad92be13444a38951087a150444c8845111a21bc13481470a5e119415687a313b238148898225075a145417f82a7054a20e2156c12f2522030469287a513ae45ec7ef426992be251c0a3809f0a2e0afc39b83250fe21b7c373843713ca0a6451a4147876625444a3809f12be09a44ab8147025e052c29c84d1064e10fc2a08beb111e475c156871b1aea258c28b94fd12a50ab62398a1b1aa2145ca7e852313d9051e097829909a219f41b5852f064a0c7419485291b4a2d145fb82ad0e66242c573843f075a145458a888d111e2244437888724b60b9494880c1082a104c250849f06b20d6c2068cf510161cbc3958147029200b42ba93de8767251c4af89572266255c4a3895f12a2027c13484d1087e15045f5888f126a475c21789230a2a0eca217c3250652149c2378b4512290ece9b0893329fa192c49242ad89a20b243848beb279e3a9c218851313ae4bf44e4426992be027c4a3895104d2261c14c84d90a5e0c9419482ad13f614a45a289cd075a136415689fb0a52048c162870d0012249c6928bf713fa1ccc6c291cf11fe240441492fd04ca27841558730855b1c341928b17107e)))) (q (q (ReplayFast.packedGroup 6 0x35240038d0708e2323c64d91bb0b2e356c6a98d6708fa1c9457c4463800e341c1258d67049233042318c8f2376164c11e8d531abe352c6a3874d12a1118e0038d070492079e28384f503c7076c0b441b7a1a647741c78402800f079c0db8d5b000e330402094d718d6328469185a500b651f4813400799c2118c6508039036e356c0f180071a4625b62d2805b28fa0682003c0071a920c2c28384b503ee06240c641e383ce118c6508039036e356c135819f03c600fc0d087f523d630bc6358d2288c7079c135819f00c6118c670896d253e078a4b6c0071a92079c6a9826b00c606dc282847508e612c4259808103fa0c2c043929f00260dac634820103f208ac2df8791086e0f546af8d6b22ca1e723d4c0452a7d118e0f3804518b10c462bc85a50b9506de0db8311198106de0f3847129a2354c2c2803d010e0dac1cd914d1aae1ff41a88333079a06da188c1e70622355c1cd8086862309ac0cf83111a86078c23180e91941118eac181e6862309ac0f3847129a2354c01e8585229a1ffc3de87fd06a2042c28384f50622560c0b44311885a354c28184b109ea328421280e318d2077c6af83fd07960ccc9f7836b1ac61a9c231427386d6021a0f3cc3303ce355c3d48a3483cf079c6a18c33005e09cc0f38d43000e3524188896d03ce350c35f826b0a0612c427a8ce11616354c5a2836b08d2119c21585af16ce2eb25a2c5070a0612c425a843707860634232818903fe10aa585c6bf0a0612c41c6858b2b1e119c2d7842a92db30cc135819f1ab625b41ba87b31aae2d140f5496d9ab630cc01781a10ffe222c2bc81e71a8609ac0038d490a0a12cc4b68d630b3e172c33e867f1ad6357c18681df0f4631a42a1879092db079c6a180071a92141c25a87a919c20c2c0c681ff03111ea60f38d43186600bc139c1a10fea47ac4b641e798661ea461981e701ca32820f3cc3304462c2c0f38d5b04e61a945b4c36b083e119a139cc3304462c2c0f38d5b06d600bc0d087f523d6358c0a08d2301ca16d46508b6704e61a0c6af4b0b98662c2c0758c68961730cc01781a101ca32843fa91eb1752356c5b48c8904e61dae352946884e7356c2168c33005e06843fa91eb000e352428284711ac605046918d6b00da319c35d8af704e64edc57f8b0b160e144c6a7876b1c7d322633e94691ac605043418d231ad6320c6af4ba9805e06840728ca10ffe222c3fa91eb0af2324c6b18213196e348a0f3c26b033e1ecc5a281e696d30f0c1f684371aa52d9e2c386b10bb52d16238836b06e6354c1f59404946b039c650496d840207e46b181411a451ece2388a348a930dcc4b6426d84da4b1a188c30b19c108d628384f502d1001e0038d230622152411a87f710321eca50dc3091ad51ece6a18a1b19421ecc6b54a1b81c203940748c691866355c50cc03f00ce31f23d9c20f0b6a352c6a182f70332141423a84730966089c33e87b30b0e15bc2f7879108ea11cc13591650f351ece6a18d4b05ee089c6af86830f6515261888d431a960bdc6ad857903461fdc40c854923fa357a2a4cce1143630cc1888d431ab615e40d187ff11161ef4238854914320e3c3df8d5701de31a22a4ca1b18660c446ad819f1aa6152458ac1e304d515260038d230332277c0ad8cc1162a0dac1b78d5707e615246b54b158622350c2bc81a30ffa0d440038d23033211d42398ca3104e358c6b385b92789286e6ad83111a86067c238826b1436078c1b987bf1aa50c4658a831119c12c566a580071a4607dc6a782f10a0e141425a81f903123284258850303f610ac25990b71442031c4ee4a3586d60dcc1ba8d532a0a355a50dc0071a46328c0728d630426328250cc04508e24e34978834f1ace0f0c2c887251abe1a34a7485c893db350c63480eb186527861b98ad48f67084c6b145498a0612c423090df08d1001e003825d1a8e11d412d91ee800f08d43fa91eb0a92001a3d4c0f11aad15263ee81b10b52016c6b182151941150e06f80eb194207f46a14235846a11c42a4400788e2001c40187f70a8615262c2857f1aa6357c3df94f918d1150e00388030fee08d68a68039006a33040dbcc69035f056c67040079a9e097c23880070f521fd40d792bb036e356c2a1914d007a00bc6a994d1186506be238800100ae45349638c330b0a356ca688d52800f353c12f87dd1a9e097c2a481af1a8e08d400381b0835f12cc14884b5035e0a343d94311862235aa4efc03f08e611dc04b950688c7118c8d38d5693b3332c09b8c428ce7129c33949c98b523484a968652938f0f546f549c5879e37c24dcc45108aa2ea23b3c4710ecd26de13a8277237126462939386931f113422a8ba6931712f43c38422930f261c7809125079e44aa4c3c98722720f34787498787960f5478442b78b520ada203c5eb080d260e2f5808f080f050420381c693031c5c8f3497986de10da46bc8d7229925d6359886c914315cc2cf88a12642172a4b7c6ad28d11bce01d86f292db00c46b24957858e277a15ac4d7056910de01e8436827b136409e49518b0255d24a4c57f23b5245697e929488871454221475180461d4219bc585066d243e2f79592904f1604413490b80864b52484c2e719e113960f08ca4814b02949fa432386461392476c4d512dd230ea708b668f6b048c95f41c1850a0702227c5290f69) (q (ReplayFast.packedGroup 6 0x16245b352518af253b23a8c0170ea11356025958c826b135409a524988f24e42476c45311d948be27c954aa44b13dca0442ab89b20aaa90ec19b2a6533d62cf8cf4a11310ec9a64e27a81a42240728e26917322e41d34e4181c23902909c71524594806175816aa3fb1c6c1fd51efa11a03847a651ed9796526c5f242898aae15a414451e7916e184a8e7c29316d519be19383291ed505ae0b5866ea34f0b9c9db82852071312e1668c4aa347114c939517b844a2bfa895c4312256519a8b6c4712a2a4712895d373256d448e212809ea04f183481342178332066c10b4c5589f6143462a42898cbe0ca49fc809e846f0b94144828d046e06eca5c510d83e6414a67dccdd22b9176e2c585da836f06dc45746378c6e33ea866c225160d42e62c883a29a0b1c6c1748d049fbf0bac7ef9473013e36ba7efc2eb07f6036c26081869faf3d7c7e6847d1fad1e3e3c78fdf0f2123c64788623241942de175821c87e30f8c1f8850e996332c40d150b5a3da51d2857c1ff210540e633c809f245d409e22486948fc70a4c3f193629fe34edcacb8fdf8e7a1e927e5c8ef2615218e4318842975317945d443bd877a18027e3cff903be3b5a7dfd31708c9318616f8c609f771c6c9e84de185a2378254fc4d1153d153e16482bf0a9d06960e581a485f70beca054f9381d63e8a18ac22f06293e3e1878fca817702ec97c4f6b8856027a5e6c43d17993abe31281cb03d139ee1f681ec98d3134c90982931896048c480890524b648f47df813e953f215490e92488fcb08b463442fb844a0bea388c225153d153e39a87e50a2e134c75794751d4e2234447870f0e22485c8eb8771261615ec2f2854e9897484c1498c4a866f55cc19b4e3f89a649f271ac6d10e3d38c625584ad0b7d385e2da95169c2b0c9c1948423013d382e70c8a3f05a62a0a6fdc19b0cbf19ac04f865e8fc314bc3f04def88e255a26d7d38302a536968f581409b43134429e4d6ba87217726b3c4b509660a226b2c22301e2039479c4d6380fe288a6afc4551cf6454a6adc2511bee059400c8e149ab352346abc50d09f651b2652c45508962b82065c0cb28b232941518f8e9aa71ad4a694d518e1a44223c2c5090f0a10aa6a7c517057611249cb4d4b911a45420a3c14727ad3526a8591509a8f496c3da810b0279350e16382c51481349e34086891f59301e2598c069a4710840c44d118e0a127c9694d07825e0b949c2444f82964b6c9ab844e86f3135c42f925b268a0de2419c67f106533de2be8037066533d633f932299e333c407480f11c6933c672680e71e2d33ae7d48e5901d63b52670ccd7154e0a5c5634cd785260a6455a4cc183ba46ea13ac275098532d62c685d882d71d0c3a2922f02d53296a2c8fb28567439415990ac994306640cd821885670acc8294c89832e16648ee92ad0add31a63cb945c98cf0514a884c33aa2a1b0c2c58589247d271e1099036938b27144e38dfa975b15fca2a8612975315fca78889696cf11d42388702968b0e3c9784b1b8a26507a0e6ccd71c3611f46f8400f8bea075c2c981ad001e0732585c6830bca0f543094a358e9a384a4f6c7a51b69278623884b1094e54fca028045074d27161e689c492a31a7ca7248a18b0645323eec17d03191ece2d487dc8de7150c6bb41e783ce372233ac74d1885150e1548d6e83cf0aa46cf41b7a3be31420d7c043010102d667585ca800f001c0d789ec800f02d43a480071a0e27b46a5847508e213946af874d04d6359c0d58702816b1bcc4f68d4b036e350c0038d07032e141427a89e11abe25446a482f704d606ac56487650ec609142a186751ab61a3456280b503ce30cc3d98aba816b06dc6a18d5b0d1a001c6838049032e11cc23884770962129c0338027010a02d41b58d8b073e22843548d628ceb19d42da87b892a333040038d07047a351c1258d6704d627b400389511a0d27864f6800709ca341a379ccc1000e341c4f08245146a2c2c6a489ed036e350c0038d07032e11c409b8c3313be32843798d5323ba0e3c0748d568de7359c282847109ea11f4379876515f51bce0db8d43000e341c0cb89ed026e30cc4ef8ca101d2355c0f083f319364c146ad836b0e4a1bca585cd6713da001c6838d4b0e9a13946af49e19a96351c15089e0946b001c683823d0496351c6b38d4b13da001c68384e51abe1d34135895188e225446a980bd21a5286e62c8c6b043527b60038d0713da010c63481b71a8631640708ca093db06dc4f649e199c2286c6a745439a92351c25984b51a460a2c231c25d154d079e23884b1094e0e941d383ed21a5078e0548234836f001c68381e31a96076c63481b71866079c1218d470542150c6a741e7800e341c0f381e3800e341c28384f503c6093c426816883c706dc6b381e3000e341c0268d67186612c425391bb049206b46a98d490b1a356c1d2872513c1078e0038d070a0e13d40f18d5b193e05a20f1ccc1000e341c8dd8d5308fa06dc61984710962129c2e08373074a2c6a0dbc1b7000e341c0f1819713be08d20f1d4d7036f09ac0038d0703c6093c6b384630086065c28385050a0611cc238847709ea076c0ee80a71a961d946af80270e9a019c0db8d231abe31a46a480071a0e140c25984b509ea354c20283d504860a2c6a3825d1699078e0038d070a0e13d40f18cc108c6) (ReplayFast.packedGroup 6 0x14ac40788a9192549462c9804303af075c0d64fcba1063bec07790f699ef0dac5d3857d19ee0d44077910d01c222dc87b808f1e923f2c8294853879a340c4299103191f164c597c1dd191d214e681835706d63bec5d3885321ee0e6c87e8cf706a222dc2be910d10660234882896f1e91214e67b8351116e15f488693ef011e02348828b2f20a50f366818efb06ae0dac80a858510a6440c1e6908301de43dc1cd90fd24a21ffc44580e12617324c7a49105260f1a7ca3443cd9df60d5c6818853220632c480a858506d644341e690f70d720e1c2328f0d20a647e488285eb260b53dc0c743f787ee3d228fcc96f03f63d2481b91c38fce1fd40c74f0d83a607d46f98f0ca21b00dc8e14853806e0dac5d38cf706a2214c45b87c9015e023c04690531e923f2c87b80ef03e6420a7e5c39b041a43f441991049a073bec6818fcb2105340e7508efb1baa3764681910d03ba164c98286b9151e18fc8fc85290be246f43b0815504963dcc09b90c2a60b42e4750510d9d423bec01b835706d6440c1ea8cf710a61f24886524f841a4412886c0df015e3d24047910c9a073a8477d835706d640549279103171303b487b8cb1171243f492f87f523be037c7a4896f03e64414295905297131ae42c38d0320a6037c2328f49083e2e22927d01507aa10da593c0df161707e47a443579df62c9c841924f06ae43b402292f086af493c59390831df62c2c1ab50ad848a42b2978c0e110334cf47a445c986de0cca1abd3050cfa0d5c77d8b272106022480a858516321fd43ff87f71112222c40c80ef21ee1ac434f846121fa4414204859f0b9219545f58226963340542c2803722990d5e77d924f164e0d5c8418b0ba432133e021933c86af4c149788efb164e493c03b808903da440c1ea90831632133c33e90f70afa1184070925308123d24448841f295e217c88285c10bca2c2c1bd88af06ae561a982d2f108d243da97cc5af25254bc677d8b2725a703bc84152bf81d6420a94ac5e920a5493e59390831f963bea912c2051e91470e8e18332964f021c593517b84023d22593cefb22f62c9c8818ea10d7242e2593c67d1d4203b487b86bf0d5a4414593840908c12c9e2f290fd0b3e3a8459390ed23d24054a9e95870fe92c9e2cf857306e602d459351f982c62a3c127852924c225ca658c08f011a32c28bec0ed1d4145ee7508efb08d242e607690f6a15f16449ad4d0f8c76555c85c4cb1a21a3d225d3c3cf07aa43dc5c8c38f21d92e260fc9105130640da597c20d1e91271e4e3910493933a8405f80e5012e3d22414d105206e17944e445ad8af232c2030c5ad00c206d2190c03f02d10c268bd8ac282ff03c487b408986120c84044882905ca43940bf8ac305922c12414c08906120c844148b05262a2ac2414c8ff210605fc5cb8b2f05a62e2487288291e912e260728fd903162e5c59792691202496c4428b9291ff08ac135482982fa3f62044c32127620c2419080890982493c95f8b2f17260a5c95d47138cce1e143c445c3a4ce43f2277d0ed252a3bea190d2250612343c97683211722305c16490e505ca305c39c8b9115664b4c8fc4321864243dc2e192eb09dd170e3898ba689df4bb4687832121ee170c27790e5215e45f2389c445131d170e2268b7489df0b2427743219a1e4bb4234836b06424bac95f44ef858a2d92190c0db25d63d242048dd31bae2dd45978b9724d21c4c169812311fe24048eb8887105236fc5ca946117121334252805d1726048c14b8d9509de170c19052ed82960d6a969c2951825489623290f7244a2f5c21a8beea44b119487b844d2449343e0c58fd886130c2468752bf99ae4aee14f90c29bc354ac5804c1597ba002460d4b57968e00245b043098612305220bc07f15a10c2620b8a2b16ae0c246f08b608613002418444179a1e105c60a521183f640da60acfd91456484460d92cb05aa3052908d55927e22f72857c225215d305687282d916c1105e4bb84171a1e305453e8a65257609ac47a8887089a43dc2328a7f09b24bdc11493d10cf20a4484187052422441220bcd0f182a105c7ddcbdb0012306220bc2ef082e2f5c0948c12882f374c0a292bf001214746df841711de46ac9b78bf11f762d8295fcbd9244a3eec184c309168d48962328bcf088243da5d3c469174e114c87b430985a20a5c18442878dce0a1a7e5c0eb1d413e3e7c782d5058e2e727c7ca4f05922a2260acd0f1f1e19043018fd90452420c60a92251f963bea912c0ef01c203ac87b8f491d4211a4a34839b220a1a1c87e4fcb8c8237546ec80b102be055c8e2904b0b0e143c87e86870d22441491290f6982b305c5eb8a7d182a14749898fcaa5772a046df8a649f1f440c95d92bf1f1e2f744648bd8a57f29f43068a64a5772a0460e8121257a30627c7c60d0012304a687c18d1fb129b610490e48f5b1eb429545fd8bfa1d1a26bc07f09ae217c92d92ba89031c74240430994da0c2218bcd0f062d29b67c7830314d90c267de90c3061242f27c7cf8f21c94aee983926a9a4714e469152ad8e1a0a5439741a5834a4fda951c5eb2537015c5e6c5a9036a54b4328464d8c9a2f3294ac3d52205467e17c919f0e5548be318922ea4fb16a432952258a0648926c0ce151b0120ce2b9883289fb1a1427e4289864e0a2292fc02f258d33de1ea8cf696cf))) (q (ReplayFast.packedGroup 6 0x3d22045d015210600fc30180a9085a0f3443c80bf20a6022c0d391050d3e4d94234864129ba0dac11543cd885a180c05481d920a6069c882869f28d211a47a4836b071e0244115d0ed285633f421b87f50a264f5c8ef888f038e219c2f683dc834f069c87e857904560dac1c78c9321da229c3fb942a8457069c87e868708c255fc20490ed22d251c4a1541a78d6223ca0bfc4e5202a069c87e8579079a43dc750817f03be37546ec926324ae08ac1d1804b0b2210bc22f932706c217c4944864284570dd44dc90af131e1a8487691050b3e172c453884b08962c8a0d3c17f03be37546ec8975034e14a411543cd9d4240540bf81df0446180c21686b908d21194436836b06be3c342949053079a43f42bc863f0c8e25bcac88f4929ba43b41d284c503f640dca7f85490d2a20a6a7194bc8c7f3a844368529079a43f40ef863f0b1e5374883876121da142498b8097017e011c7b993b9275a529231fc86d0a52077c6ea8dd9045618fa1e6c1df1baa37640d3822ba37a055c7ec417f82fe01240f089c9210505fe750908302fe3a848419015005e08ac87e8579079a0dac8a685790ffe222c072930a879b40542bc908308d21a7c88290af21da499c6499231114d08ae80a908309aa43b42c286b108d20dac2168603015253cc67e84370fea144c9eb91eb23be223c07288671e920f7498383b1220a14ac0a08ba720a5024e1ab8089012600fc1e6822b03b61ab6a1780be8457405488186ad21ee09ac1158ca48d5b00fc80090530afe17a426790fd0d5a0dac1c790ed23f2063c88287ff11162cba356c4cf21fa00fc800905308d21ab4882859f28be02147a48067197e40da267c6bf11e50f361ab80930112133c1e646cb98b23d22267c4cf21ee20a43658ca4905343dc881917121da32941e586c7087e19ac56d44cfa10600fc88194eb21da15f4a079053099e0dac1cd885321fa3d2434694ff206e168603381ae899f440c23484610812133c7a494290cfa151c35280671051151e01f8c7c879b440c841901501260d5c04488a306d6151c87b868f079a43b48b886cb0b42112c58f45a1a206405484188a306d643dc0f285a10b9f03a47a445a1a1ee0f34876917121fa112c67a924e8a8f0dac2bf8dd31bae10b41c7839b21da43f40c78cfd0d1a1ffc26393d70f7a222c44688910b96173c44385470b42168c308887d19be04cc9ff48a3a206405445190f712b61b2c4dcc44b1371256e8b890ed0796114421b48a3a206405401f846908c21024a14867d22e21a948769105031e17943fa888924fa1c3e96a903681270d5c049870f0ed7076c135470f86ae024c04490831d421c3c0bf90831d421dac1b594a110a7440c87e857321061a340248097017e075482985e9101240dc10991050d86324c2cf8465114a1024ac348098b4a172c44593948ed7420c75094a1296211a2387d0831d42440c0bf90831d425284750885309aa43b42be831f0092025c3b580bf220a075434190530e1e40dc5858329013e120c4ad470f8326179434181410b524a8c401880923d6228c44e88170e1e184411382c929392c2e0cb806d1c2e271e5fc802690a752842c6846908c21dac33e8409220a179442990370b6a1772429c1412a5a49f2049cea122060d5c04490150afe214c841953d0ffe222c585836b01ca3d2404990fd0d1a324c18889c6812705fca9e836b01ca3d243fa91df1ba6375c21684d521da10dc67e8515078e4f5c446876b220a1a0c69b8c8720a614ac04993a4990f54f40728f490fea47ac0a08ba7840a40da585cea101120d5c4298b0b174e35ec2344ba781120d5c80a9083220654f4585842d0fea22248ef91eb1ba6375cac590ed00fe10dc67e8515078e4f5c446846908c219f43528409220a050469b9037174e414c29580932a2619525d3c0e524492c2e0bf908290a7440c80a857f1d42214c87b953d16161fd43ff84d50096222444590fd2002414c5d3836b165e44144b78f490fce48425d3d0f708d2118433e86ad081245a48824b0b96162e2605b826a965f19fc6434b0ba1da43dc750857f031e1ffc4458b0b08d20dac054900120a633f49eb88990fae063c3fa91df04462cbc81b81f9012a3d22597c7e701ed2c2e33e86bf0d5a43f48828373190d214e80a885321da012c2bf8ea12a7a1ffc3de844b08aa400494a861290a740547508371079b0f2c21b43579df60d5c1e690ed10a61644585838f21ee2e2459792d2971340541e690ed161645c487e8efb06ae0e3c87b808925a615e477d803519622e24a6f87c29713112c0574b0b9df63a8495f83cd21da2c2c02888530b2207740d64b0b9df63a8442992bf202a3bec5c48ea090a70f34876835706d63bec8818853071e45c45d390f721fa1a2c2b98b0b21a64b4c2cc927920a6046c04785e91ee6184c01991d2961743f488190f70d163bec80a8d03206e2c2c0f686cb163d2c2e0718b0a9a070c44a4294d490a7440c77d8ea1257e0f348768efb06ae214c2cc805108be434c0cb8ea1064a0dac68190f7071a43f42b98fcb1e9225bc882867f2b1240dc036811b23953f2e06f8efa9a0745f477d48539d424afc80a8ea106d645f487b838d21fa037c7a4896f220a19fca7743cd86ae340c1b583cd10a63bec8418cf722063f2c1cd90fd0aee4944829808f01c23d249839105262b) (q (ReplayFast.packedGroup 6 0x46ba118c5ef0d42161c2d78231121e0e244bb84250cf50dee0578061000a000c1e183eb07e643b477d81f520a6098e0eb944f031d02d60308005016a43dc073917a816b4054057800307860fac1f990ed1df61614115905303ae513ca7940af800a018488180af016a43f20d6c54921d902d60fd90370b4a07d482985e9197e45ea057d10300c2001400186a70b5e02bc81b80b51df60dec94981ad000a01840fa9053011e000c1e1802b04c50dee001800500c202bc81b80b51df6440c1e1901504565474829422b800a07d403041ad9d4202241ca8400816b440c870901503ea414c2d786a704023d243f387f52a7a063c75090ed072a176a057c06103f60012030c00500060f0c8828061015e323c75081ad21fa08ac81b80b51df61524876835787d642e205ac59f1d420f0c1f983f921ee43b493386850aee02d4591422b800a01840578c8f1d4213945938efa835b001403080af191e3a842c981dd220a000c1e190e11df606b48dd8cb1005601348768f7306ae414c115903700ae0dec401814086f7064c18f884b0f561ec407f90ad220d08ae0578061000a438477d81f904550d5e0578061000a438477d81f3045708ac7a443118af20f0c1f983f921ee43b401e85c884571acc06f80e31d4241cc87b41db95da02fe22a8aea815f40541358061220a001400183c303be074c77d9053196217aca0a81d680c34414881800500060f0c05f90fd106622bc8ef8061015e3a8402181cf20a6391c36540af80c2441400183c3106622dc3e388b3238222bc8f58b2321da02bc65b9036815f001400183c303de46ec82981db1df6023c01580ae80c3441400183c3106622bc8ef91eb000a01848298e471e9207e49c9903683af00d48df406180060f0c41988b3236e405492f8ea1115222bc8f5867f00c240dc1888d21031e0dac7a490ed00c64d0205fd103220a001400183c3017e43842c68efb03ae3a8493c9053011e14ac40987c7015e00dc63d90ec83af00148708efb00060f0c0158357039f073c13540bfa206441400280030786405405f8ea104563bec01a81d706af54348294263ab4602ba0ebc003000a441488180bf03ae3a82115d0150afe17941e181d720a608ac7a48e47102a1ef49f7861321ee19f4839422b8afe018ca2f854706d60e5487b90ed27de00f440f833283af40542bf85e5078607cc0f78f49206e16a40d390f70d024fbc2059587115d069e35f9072817f40542bf9105000a069c82980bf005e15fc0fc83f6834f15fc03080bfa8a640da030c1ef000b420c00290f7017e075c03040bfa02a420c05f90fd000a43dc03080030786069a05fd0152106000c03080bf000a43dc131869b0b5e0f0c1fc90ed086e0dac92040bf800a43dc8418061017e075e2728262834f03bc77d83f912f243b205fd015000a43dc841910500c202fc00183c301de3bec1fc8b1d21da414c21b836b034d00160308005017e010c00183f31df60fac87680370786075c882808921fa15dc1159053011e02bc88687c306d620144859037185e2062115c1d7220a018400183f31df6108484141d780c200142c980bf0086000c1f98efb07d643b401b83c30126075c8294093811e1eb4057400580c2000c1f98efb07d643b400287c3236e2c62002c005220a018400183f31df60fac876803721060f0c07080af1e92023c049400580c2000c1f98efb07d643b401b908307862c643fa87fd23d61f1c07080af1e9200140479053040a312481b4093841a414a030c093210602fc030822b066f010c62c4093a206024c87e857321061a3403080bf00060f0c1ab8efb06f60f34882890b206e169419b90530843083490c43cda206000c05f806101260d5c77d837b210643f434683c30bca167c41988af0f7a47ac8ef8889103a242c81b8c2f27261ecc32882271e92414c1668a6c86f702fc8418cf717210d5e88190fd0ae6420c34683c30b4240dc2d2833720a607560ea826a8127018405f800301260d5c2d78089266a10021abc093017e000c1ab86c708020e542ef4357a106024c77d80bf00c2010c1cd92f0812702fc0308093193502261cd8088866f17a4a03939484c703bc77d4061817e420c0308003265e3164115c5cf21ed0186030817f83da09aa030d103210640542bf80bf00060f0c01f83ed21da00f403090fd0d1a54ec21b87f50ffe0dac8f587bd1066184c88285e920a608347a48c2f0e1d018680a803d2206420c2bf85c1143240dca9d8437066e1fd43ff84c923d61ef49f99105299e10b403b8dd31bae08347a4805b1a1201840d885ab06f6216c43e82630416439205fcea1210602fc0758efa817f09ac049c0bd0005022635292f8800702241ab80930006077c0bf803f0d59000e27280028117102463a400382fe022c87b9083007e000c05f80970b9d000e0bf808b21ee4054841803f03b202c482983cd21fa1a4400185ef0bda0dac11590ed064a1efc2c8845f0c7e40dc0cc80670b721084a8f856f0dea18ea210cdd51bb2019c21085ce8c7f15e42d28311114a229c8f587f7036a00048a64421833216e48c692df2a3e1b4c21045edaafe43b41b7822a800743f42bc908321ee441436489b906d6324c45288a723be1fdc295800322990f360ec905322e243b41e68d8f22090f360d3836b0457112c21b41a7a8561fd48ef8e4728be) (ReplayFast.packedGroup 6 0x4b408f947305b650d4148885512a6224492d94a3021623c40588027033a3dae0cd80ca8c130a7430448e9950200245ed460991d22ad44748a2f11d2048c30482911ed63064926936f02161fb48d5925b111a4a148a891ec9ed723a46338b009e6b1b7c9a44edf8236058a474c8e9143e23a455b88e90c122ac40a2811b0242148c00594fb27e212740b2888d0a1646ac0b780c126722ae467b8aac91d323a451588e90c12046c6f080bd1dbe1272474c60911d23cd23e0d1530f8222446bd8a629e6b0a44516811b1e6a22448a94f358a46221c1bb91632562288a474c00b09b2046c24e8ca5277e1502304c60911d22c02797d0390f2123a64748609156123a63048a2b0522051416884d911d202f476f952309393b7e168830f06020c2c9b78eff1dbe1fb492d80eb110923a60048add15ca1b9c4744c4d889a4cea304c609181a50d429f888d23562ad449dd36f145d182614894351e5e2acc50f8ab7028a1cdca3a888f1122221c55791d70a2e14b437393ff1d5636648c5860919361d3c62687070e16043c2f3893b238d3cbe7978a31028a0b4444a93d318113cbe6338f2f27b629d2797ca290a2e1c343738455283d24ce22589329e1b536c8584edfa93e4232769c75f049607b2767d08d1d4a03ac77f4e7b87d639ea764cfbb150137866f08a2a9d8728cc0058b0e92a724fc4a993db12bd2b860948ae089d3488c2744e5d9ca639743a68e5a9d7f134c09085e329153af61168ab294e3319c5b649598a7e22349898d1f14811fe60f681e903561fe2499c45514cd24c6498893308a210fc531895914e13a6e8dc87908fb308bc3ec4e978f3634ba720c79725ed188629286208623155c1884e3b86ba230a470c3310dd21e2a375d54f0c723abc05d81ed03d206ac0e4856f11a21202304c6eb0c111df688982a320c1069638c871522ca1cf4a3788e10efa0692712c19d032e094a5afc79916bd2e4616f8b909c2f19fc84a4dd9833a15640cb856b0e06094a26bc45109ad095614f825489f713ec9304c69a2ce37da5a2c10b259d2186219886091c701148ff42cd859a31a2411c8e3168908b61168822964f0a5c593497988ee25e26ebc3f9215d0a262b682889ba708fc0b14c89864a322211bd017046d230e33788c2980f14e46034dcf878649226d7c515225517762c485dc9b0f036c04f93829af7136c3164d3786f2224268fd2e724d134269658b609a0729540058ba096e710fc5b9449189f6124267bc679262d337e28b90b49963145c9648e70993f0b1414a82f8993711ac28d885694db0ba486748238cd20b8465087970cd2208c17093e102d613e453643458a3e0d1209ac45300fe221c42f925b026a23b21bec2eb0cf2036c1be4c8f8cf24a5a391ceed0e464282643cdf91c3e0f5464a4b2f9c8238ca438cea91c660f5475b472387aa423a376cf650dda3ff2297cef521a2038c7a1443b9b9e2cba1aaceff222603bc84642bd86aa10ec29784d90242031c9ac908910e21c8c15e4c7da5b24b5c5984b238a362c8a636d0171a3e172262ec1c920e1313e26c82992a021dcc47b84a3277930ce29893a2850f0a1c58c4bdd9f4e3b4c0758e54979b2e9c0fe8e511d9e037c78d4ba79ca23e4c7674b2f965e317459a4b2f85aa2cba5c8d4731b5d2cbe1698a3695472a8c09f4b278e1a4a6213ac27704e905c609081709647147456e4b2181d203bc7124b1f81da3afa58cc51b26fd2c2e5858f5501da3b22585c0e701be3c1a4bac9751dbe039c75e497581be03b4797437586ea25d2576c0b1231a056ca4a4991a4662642536c4ad186527661f98468939310d42258b7e83b3076491349798a5205342874975a1de3a641b990e6921f25d44878978938f149caa8498f82960bb24c5c3270652448a4bac9751d8525e679a80e320f125d677280e91ded256e20e80a4921f03bc0708f44921714a442dc85b02c523ce211898b06ca4f2a478c18b02c51526906854891b7052c4b948d98c6a23c2451c44b157921e62268bdc90b705a40a5818c8c8701843218e768c330e6c48546158c2a151430c48538bca2f32419c4c12599190e3219078879b0f347d2481f8e7a51ba40ed53d290a361a40cc36b08d11f0e3f387f52a791ece03288da873b0e74a7394388f6313e446c47ad89f24d0a3d5c4fb271d1c3e6958da704ba364a365c9d91b4d0c462b4832920720c42359c03f25a91a9e229898e86eb1a9c87483751d2d1ab6047910c8d4f0dbc1b88e9a8d435204948464381ce3cd2320c5392611184e96d919c8bdb4b6c0c445db82be4e2c002406180c23a640748e3a879b0f3478e45cf8db608ea2e4c8d1051516be05e8c9e8b57128486945498b7e4f2a295c1e318f113260788fce8843116c04f9056881737446de847d19950fde8ef939287cf2c840a043cd81ca394a1c4c1bb138d0dee2048c4e86af167c2d4903086230c9c7b541ad8afe53c4a9e40b586d60d32057d4851925018607880e51e8900160af81570a1d000e00280af016a323c750800309ca3bec1ab80030786001403080af016a323c75086a1046243f40fd81ad206d08c62d78cb4845700fca7340b5a02a02bc030800500060f0c05a8ea106f608ac82982311df600d40eb87c3236e45340c7857921da43f41ca9202846307ec81b901507ce077c1008f49046243f42d2831118da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x149c2e891d705c10c0605e802d02ea0c0418d822f0c6211bc1ef81ed03d20b6475781c917f202ec0d5834587120704468871705190c6e016831782ea3a5a180c0bd005a05d4180831582360d1491d9159234d0c0601682db05ae02f40058737060228a2185c1750fb10c062689475111e475c2e885170a4e1b9c170c3c508fe1d3c085832b0c06276a16bc30b005904d673e8b2f01ca03ac765402d8a6200b409a84bb026a00b416b851709a6256418d422d817a1e349054135805a2c04016831709a604d45098b6b151622541168c1e826b00b4a0c84d3062e046c0ba89d50a4651d444691ab026a263452082e1023205149879339258605bc1618b51045208b438080c10cf24de498b821d0bfe483209ac4d328ea22348d5893a805b14c409a802d0e8200b409a831702ea0c045418a811c164b64480811b0f690c060168135094900b60168a1f005a134409a800b06020b0c4a984e116dd00b609a83170a4611e40168315296e298c26d84e70c5a52d4535431589a2148ca3a889124b618b444284db1ac500b609182970e1a05d40058fc90f3608bc18982c319d249b43ca888511ce20ac085802d1b2a458c13281650aea050c43f86cc826b04d45588135062e0c54540892706da08b453e436d82360a5c38685230932297426d88d5293645bc316832b14ca1b7c43488f5089a4d2218ac31702ea046c168936f0f6a1fb209ac317062a1274521891902363af42689475111e475c43388910a46115409a8a3911aa526c8b7832b1e6a28ea18ac4d1062e05d424e85dd0bc21e5c18a82c306da51d22f0c4d10a4651d444888870c5a17846ca45dd89a2148c3e094b7150e298c11784db126218b454a449d80160b8218bc3170bba127429884ba893b1274298c1750a611d065b18b65119228fa252c1751c16351c3f68aa50949177618b8b010e82127618b8ab1062e05d451582d1093a4dba18bc175062e14c6114939e862f0c5c2ee9435181a256418d82d689c725645b6431b94e22a3218bc5dd062e062c0ba8c6102ea1e6c18d43178bba50d4271800b0a6229145218a3d0e120c5c75345318a6228c2271c5dd286a05d4271893f0f3608bc18982c312a62dbc2708a4292a70b0ca3a888d23564bd49878a4489c705d418082c31a8e1fb444894fb0a7e45742718a9714f10c060ba8300927f05d418d478d8c621eaa2eec5dd0e83062c17045dda86a1774606853f111a46ac3a08b6b26de2a2a3a0c5dd145e1774a1a8c0d0a7e22340ba8c6716b211ac17081191c822d2c8d58145267226246a48b510756030467b45dd85c2002c51882e10016287c298d3db145112ee59f8a7e85af0b5c545430d8e720c32252ca8326de2d9224ecd470fd9040e12c810304a5108621084bf06ce0ea2210d1830856142c2f6436d9a8e224218bc4d328ea223490b931f0e122244443888f23ae174428b87350a6211ac50b86e70f1a36649ff82a50e9e1c9c099918b094a0db467a430da602351c48042e182ea0b845ff430b82ea2c4a180c31706250b7e0ba8bfe83cb3054541417585be05d4a3b818b11b609340f28300860741ac154904483cb05d4185818b05be236c05b852920aa0c0c0f2915b17ee255496d430b82ea062c16f88db28ee4ca4126830b28ee0934085818b11b614a41488bf70ec20c0c8ad8877023e213c4a5430b83ca0c063af81df2989079616f94770492044c0c588db016e0c0c18687570eea07940cd8d86853b1454a0f4175861605d416f852928c61e64317875f0e7e1d042828657097608bc14894610c4e09349a3824b286a05a418094490152066c32f86c70d8610b421085dd0b6a137410f94390182047c6b18aa301e505d614e8174882f14542898adc82eb0b7c294830b28c61e64317875f245e1cfc3a085090a0a195c25d822f09d60a44a308627268e092ca1a9449033637ec36386c3085a10842ee846109ba35ac2d9842b023e030424e8e1902ea1fb492d8417027d12760058b0f028a0b548bb8d0b159d122e5f3940116d90c3e31c80bd2ab652348bc848b250d0c2e1878a2b093a0c2c1878a33194a28bc51287390e12134428a88fb053a344a32dc12914cd0c3e185849d1bc20c2c1878b0f105a2c1a187c2ef09a22b844168895053a2ae2185c2df017a18e432d830f06163b4a32dc2df0c7202f46ac948d22f20c3432d493d96ae28fa478c14505a24b2c9e98c0e8cb74a1c304c24f03d912764bb82df893a062c85588f1093a062c16d82df045e42ac4f794930c1224f449f8b908c13062c32d82891722257430489548cb70b4c144896717211826386949d27b62bf224ec2df093a08bc5868a31053a2adc26c936f23562234581800b25521824572449d85be0a7424e865b143e28cc51584d31a2651e232dc65b15621f969658b048cb7145c910955d05a22ae224ec29d093a28bc50f8a2b27b653ec51494b71122148c6bd8a22893b0a7414881450fca2ac458082d109b2511c0858de10cb612723f2c29d12a6196c0058ae328022ad232dc301061e08bc05e846f0c620f7c0f6865b0b1a1f9259fcd091835254e1178b3e8c1302f424e8631049207b216fc2df0c12062c855895d12be2e4216fc2df0c12062c85588f192c2258c5c842df8c12062c85589ef26520b6c14882ef15c2254c16f88f092a72ac456f8af50e1a3132478c18b22b6) (ReplayFast.packedGroup 6 0x24bc4d282cb191e2632245cd25087225dc04f8015004a008c00e848b123a24b44998345113221141348c8f1bcd122e692843909a2105c39e809f0a6a11cc19485290a1e050c2b686790622385494080c1085a0b0c66c853c887310e44fa4485813e0ca419390df0182005400e8083064a0634490807f08a23ed493a80f31cae248c35a83d51cb5120631c83b288df4dac55943b3817a0eca22cc09f064a0ca429380bd285910663ab8004878b027c4cd899f1356144c910891d248e4bac4be43b38a4e4c621b6c02d04d507a60f4826a86a70bb43d0843b1fc50d1620b92b6863727ec22589d683d707ac1354269858a09a218bd28f28e90c5629483138e7a1d92187c0e501e23352186c86b22ad0c2ea398d870ee90c0611282bf02e10bbe20b922085c32bc43cf42df80fe494c2288d3685b30a64ace42d79076210c437923d0edd05d6111817503150b561c1839309850a6e05e8e20850b378c85191430d2244ea114c1bd051507860f0909121321a0484d41e183c21a2c342909e83c3385c849418b9a7e1a24347913e82eb1a1c348913682e705cc07080e91de505ce7a080ef1d8104a639a8cde823313dca8740bb84b21d7c0f0829a816f1d7c27d81df12e501f628284ff28724a22016c129031600b408c926502ea0b5c03e89f314fe306c4fa93ed045234bc16c8c130e720b5498881730fe62fc448387710c8e2fe405b8e3a80fb0b5c016811924ca05d49f682291a5e0b641428bf9016e01f4546892f150a0b848a9873914d22234430921714de38ec1ae8647045e1db438280ba80fb00b408c812924ca01f40ba93ed05be499458742dfa44220b428a8bde85af00b408c926502ea08a416c82d705be4fc451542df93fa0b840f242d782ea046416c8129005a34bc11493ed24ca0bbc00580b705ae0a1432d892d05bd0b5e5fc84d100160a1442a8ec3111a485c489873907664c7416b8a26816f02dc8d081a922390b8614282df817a1baa16bc6471c7507b6a56949103d9046616b811902520b7c0c58a4085bf04a40c582d7023200b40ba8919122e28fc29484d912ee291438482df15662a4c3cc862f28c6189c68e82c30e7e13b436f88dd26d90b7e8a9888d242e344c98142d782520b5c08c802d05be062c53f8a8d24d2134c4828959247a1454289915314d229dc1a98a8485bf04a40c582d7023200b40ba8a3305be382c18642df82ea0bbc17082df15261e6431782c30ebe23748da42dfa96e196c52f84e71176144c53a4119805a046416f897702da2d949f884ba85bf046401689770fc904660b68129005a002c16f84d302322d2c28a897709c50b7e094800b005a25dc03e92cb091504a609482df0a6228aa16fc12902ea00b45af8977162614c451982df150a2904170ccdd22a50b7e016817516be04a44bb82290a620c4c16f8a3312660b0c16d9519082d0b6e38484d1290504a60ba8b1305b604a416b8b3e85b704a416b8175005a2d7c16d8ab3105a2db216dd2cb02520b5c01688f126de0c3c8d58d4b17cd04a6016852905ae05b409482db060224f405e8639061e3db48bc87652ab62d5408586df0656132c6738ead09090b6e2688175005a2d7c0948ab308aa150444691ab028a08a49578312825300b416b817516be0bbc170812905b614a4a0b8be3017a18e4187948d1eda45e43b287ab1816042c66242e185ae00b417092cb060314a460a80bd0c720c3ca468f6d22f21d943d5955b180a386408586df085a0cac67184cb090a115c43a918717e90b86268889485bf14a405e86391eda45e4304876485b74b2c60b42d792ee00b20d5c9b905bd02ee14282d6805b02ec01681ab05b628ba16fc6a71786111c5eb42dd816e4ea2117c0b118b906ae05d8b01017606ac1179221105a0b5428a8c1f092a2f9422c8bfa845f02ec0d5802d184a1c6c16e830b183e454c44691ab045e2f940a293391a922fec060937885af0e2457441ab835602ec28b82bda4422c3a0d5c02d01760b740ba82850a2e522c44691ab0452257c99c81ab15dd08be08c82de83572fe433c841909f214349458e3a817702ec581802d05b60b5c05d800b146102ee01680bb057a06ac05d82d7005a0b6c17784d10a2e002ca3a888d111e224491e921723ae221c39b830105c22b3436f8cb10e9e180c306860f0c0e04a411783150e124bd498f87270542191c2e0859f0d9e1b1448689111102229c45e85cb0116194a170c30105ae06ac01682db00161cdc2689475111e14b418a92f505c228a218ac02d05b63b0a180c2d70176002c01682db14490b868eb918b054a2c620d5c02d017606ac15ec2db1bc106ae016830b01760b5c16d84d10a2e002ca3a888f23ae06ac56686df0e6e44443a741ab85de00b416d80bb06160b5c005865b0a2e1344a3a888f23ae1cdc512860d0e9e1b9c51440bb805a0b6c0ba80bd06020b840d5811b0ea248ec4ea9159057a249c18b822f0c6202ec46882d909021fe215ec1ab0236526c1708301063611649f88bf5057a2f120d5c2e1017a00b40ba8bf91bb208a416c8d2f1d5e1e6c318846f03da07a405d81ab03920d12170c02d05c202f40ba831485c300b418082db145600b416b8301286a0c2c05e836d0e6e2bd437382e111be217457f88ed15a10db616b8301286a02f4974873706da4ce4575436d8fd62bd4170c6e70a36)) (q (ReplayFast.packedGroup 6 0x134c43d466f8212009a32dc0c11b5d04a6268812883c3359479c80df1dd1062e2be91da830312040c0417583c205d4346818a8c97082c26546498b7e0c0a320ceb10f1502e60a580b924b918f608d86ff0c1e402c54d46398226361a31bc14b0c4101be03780268abf1e8ca30426b8abe09aa117c22f04d502de05b826a802b005413541ed83da09aa05dc0bb04d518d699b826a845b08b413546319cf609aa0d2c1a504d5146e28d826a8c5f207c135462d98aa09aa252c4a504d518ae7e3826a893b12741354627a8de09aa312ceaf04d5188e945826a8c435234135461f9ab209aa241c48304d518768fd826a8c274dec135460f8c3a09aa21cc43904d51826461826a8c0f42ac135447b88f609aa2ffd44b04d50c46188826a8bef189413545ed8c4609aa0eec1dd04d506a60d4826a83bf077c13541d383a609aa0e8c1d104d5072e0e5826a8393072413540b1816209aa2f0c61f04d51776318826a8baf18d413545c98c5609aa2e3c3ab0a12481c1ee456f823a45822b6cd8709c115a62d2957c85370a6c135456586da293a2afc52920a90af66f08a2f082e0af22abc5b519691526294876487ef47ac1fb454188fa440216ec1611f39005600a82dc80fb005403e435d802a0d72210c015084114f600a86208a770054a5d4531802a279a0d2c0150349147e00a8c6c8a37005457644fb802a1522276c01511e50e2600a838889d70054a6144e7802a1722271c0150c81138600a8612899700542f644bb802a4802252c0150c6d08de00a8236893b005446c444f802a113a24cc0151a0d122e00a938482d700540b54485802a2602241c01525bd120600a92da88e7005490e4459802a415a21cc01519650f7e00a8858878b005443b43b3802a23421d4c0150bed054e00a815286fb0054944411d802a04721acc01524190ca600a924a838300540e04327802a472a192c01523190c6e00a9194863300541d44311802a4592181c0150add009e00a802685df29cc0048c00817302cc05c82cf802a4b6c8ad42cb9a2a345c2874289855a0a2421a843f17ad0ab6220844d08aa2f3a144cbef08962f42134c4ad097a0e941f583a6847305446c3416f8c5e09aa0a1d44904d5049e3888854817b1c6c0cc819d05d204bc147409f9aae09aa049c6b903d500b60ad802587be09aa011d05504d5007600a819b27f90056012802d00460db4049801513ae269c6b6852309b627ec18d829922a2270415a88910946221c42f925b129e1caa00ac09f05120db44a3836d004600b4049843929f622643eb818d002a00746b684db0106027c90d8921090a431a04fc55701260db401680230abe1e9404f8d6d09b602f40d585d708d227046fe8a08817b008c19280150abe155c00e84c509b6020c0d585d708d244d48928eb31c2a34cc1b98647135e26ec11280bc813f0db43d285570126159431d8023134e267c4cb89a12556192c234409386da027c049818d01b6008c28f809f06da024c0c68bf7029635b42578535064e06243c287528127008c2468ede805b00945098023064a35b426289f50a2e35fc36f836d0dc22692012c023064a1bfc6bf40238046027c194836d024e00b401289a7134a266c4cb86e70886264c241802306da00944d389a513361b9c01689970ad2155c38185650c761e9492c89a0804b00b4093809f04720094144866b1c2a10b41a2888d028605bc15c809282df46ac04f866b0cde03041448a15125d050e093802d04720094144816f013e19ac1948483028505be4e982b91245050e0b789e9088626fa012c239005a049c0a1802306da15a42ab8703013e0c942b2863b0f4a09a450089e5004a274426882b9225e45241e5853d125a22441be8887241e283a134c02d0472049c6a7894c8473008c4b1416f824e050c2688e15085a14f444791d7280502f6414902681271b9c492402d9f6a15942ab802302de18f430183c3002a0ca429380bd08b24e1c016895f0ad2155c01187030abe175c1b687a506324512016c42d0aae157c2eb836d00461e940938143064a00944af84d1005a08e487e91271e1600dc29e853b1126231c3498647012619bc831820922320bcc32489a68287008c289851713d5049e093814302df0ecc135414380460db40a189f506b215a42ab87030f4a049c2b2863d08b2177c699914482873ed4093c439051227344fa802306b227ec1b685690aae1c0c2b289f10c761e9492c402d8046171c11c402580460ab4500402386da0094011809f024e10e40168455085a3854323866b134224b450782cf13c900b609380250872008c01682ef12d100b61b680250046247449a82c90059049e240826a805b0094011892f124a24d4493851305b50096135848104d600b4011809f06520c9c14480db25d61e8c215898b085a11a41e28127044a009404f83270652036c2158289064a005400e81ff2366020435040258ad2009411d908320d60c0c150820b2119049e50089f117d6283a011c2cb0f261cf404f853508e60ca4294850f028634944bb826b0046120421c40238046027c2b68679062238549db80c1085a09a444691ab02de2854093897c84d32f549eb89e88047027c00a802500460074497891d125a24948ae8899108a09a4a288de68597027c165944304d50b2e692843912ee0b2c245849589d609aa165c09f13d2) (q (ReplayFast.packedGroup 6 0x31bc0ea85978552001a28fc67518ad0bd628f8463014e0db40e68243049e0ff423882f5157a23240ea8007199221da17ac51f06d60ff40e68249049e090c0f38463014e165c30182f705ea36f46dc857d0c0207a44648881221a02341048ca88a3f0ff40e68249049e090c23180a70b2e0db428f8ac90c030bdc0ad8cec8a3f2b2417b8dbd0a3e31e22cbcda71b5636c46c8874d0552001c0ea8c770a3f0f545724463839a090c12782490a0a13d43b2800f000e155c0e682430492118c25984b5051611ee1b68ce088c714140e6824f09ea1d940cb8475062212c425385b50c01029e0e68243049212cc25a84631ace0a2c0538203000d029e0e6824303ce1bcc0e682430492118c026847b1b9213940e284b3096a0a2c6b385070a0611dc10780a70a3e1b2a23dc04d0552367c27281c5096612d41458d670a0e140c23b820f014e147c3a8446388c6165c003446383ce17141b681cd04860924026800f1b92360c6d68d9f05ee11ec2318d3a88f711d423b847a8ea330e40728ca68d97310c0728ca88b2f073412182490b2d18062d083a48b2f0db467085578b2e369a0f3c1cd04860dac3b581cf03ba001c0f3852b8a5636f443f8c788a5714ac2a1c2a91b2d14ae43f884883c712cc25a828b1bea36ac6cb8d311bda1d3412e872516d507360f1850709ea07346bb876b02d107360e681e3048a08d4300884d0a86001a0f1c1cd048a0dac0cb85570d96001c0f189df09ca14ac1cd8751199636f46548dc91b8200ec2be809507964ecc4074751800e09141548ca701d2366a295c4e50a561d441548d971b3a367c69485770bd21a344044751832e010c23b88dc8a5737146e4868d0ae617a440485a11a55078e0e682450d96001c0f18c73055214aa365c50709ea18040b4455783c6073412585070a0a140c27a85570c0231dc62f81370ea1155e0e6855704961b2a2abc1cd048a001c0f1855710930aa46394557800e06a41b681cd048a092c0cb84770966155c04b876d09ce33842cbc2a91b21155e0e684a709620e941d081970b2e139443d81a90162155c3cb41cd88b2073411a860119b6212462b88b7047a04dc6d848b7800e21de6e882a91b45212622c81cd1bea08d430080071b12139470d857d19b600ec1b5819713be32ec04a880f23820ccc1e58e030736384c2d0887688b31dac11a41cd846a1804003836b039a35f41b68cc7104e0d4445b85811aee141427a84e50eca360c3a685e90c2219f43d28d8c839b08d43008007032e141425884f5094e07346de836d09ca17143b28df10af61d34424916b115e477c04a8caf13be11641d04849844a2b2222cc4b1094e277c46c83a4839b08d41b581cd1996102c413884923be065c25884a708b20e846e089df01d232a222cc601000e065c23884b1094e0db427285c51b92234404a887b1952277c1d241cd8b0208d43008007032e141427a836d09ca171422c8765039a11f43a685e911be277c64c8095102a1ef40c5861107961a34667839b19a5237e25884a7074a0e8446cc87b27862b22300c3fd22a9116611a804907fa0dac0cb850308e211dc1b684e503aa171446c89df11a24bfc22c839b0c02237603388758162009a300c007096212cc30087b98b7e1ee2300c67d0d52387c43a8cbc88b31414281847508e212c4253839f08b2180435186cf1c0d23661b684710962129c1d283a110f62346560822515ed232644083d5118737d43a68dbc910331e43a68c9090ff15f41ea86ac90f71a942e987b890ef37d470d857d1c361a3465d88758bd2141c27a8095102a1ef4308875329fe1d021fec3fd08ba065c283850308ea12c425984b509ea129c1b6848d080a3b842528b490492090c43b83a50b4221d243bc4b3096a16d443ac28b0f4a33846da43fd8a0613d41fe84e507fd1e1e3c3921490d7112c58148698a5234f2432c1bf0b7d0706aa781c0835710b4144919b035521866528aff089a2b7a42fc7b301012176026804902c51e5e25a84b108ee1e5a359c6b325aa216602181ea8127024c58a482d87664954013443188624a9a415c4d32b2a24da414c0a52932533a041c0630105207e14991f48ff31454a4347f38e6a285a3f6c69f18591f961b688648edb06643b6422f81a608ba3ecc19d0daa0c0a3e0c3250a1d1e6e14c919e8a372e2428d44ed89da13aa316c36d0c590e260cc8388846f04bc11b46b78d6e2c52239c47309c11ade35b81ea8f3315ac38182568f2f01d40134793891a1774200478d83ee07f403a478b95ae0afc55d47539a7635043a68d2a8e8314142818741146a371238bcea11d721d3475b417382e63b8c79980e320dd1a4e34987171d7603bc78b471781d250da35cccf11f523c8c0728e5883c3078418387530d7238da353c1e100be1ae438b8e36864338e40748e7483c307843534083a6360c840414785822e044c013477597f20a7a00ec113022e00723b8c36d15911dbe77084008edb025c03680268ea71c5c6b283068ea3309c614850e8e83383c706850e8e2f35945904711846609522fcc41b0bf11bae8db953a8dc30ca43c846cf95ba112c21a8be88d7303a40718e2883c3039c0f046a79e7203c458f43ef87de23aa350c71b051d1a4e7d48ed501c23c8a319c44b089a2bfa25dc73d05d648dc25d92810c66301a177c2ef15b91a2e39c8c4a8d0b) (ReplayFast.packedGroup 6 0x3d1c048954720664b5430c836b071e43e4875857726290216000907d0106075477c833701c23d1a000c083039e41442f580830ed63be404781c7101e204c40287c7010a3a7400091d106da440c0428e9d0bd6020c3b58ef9011e071c40a889b0d82133c23290f90812167cab2865880030004019803718923dc48759033071e422a042c0830ed63be4042903303f2037c7a3408581061dac203808f1df1020e0d38085034605fc7e981b31d3a018c83e901102ae057c47190eb0b0a063c3ff888b01060dac1cd8c9321f106ce1ce81b320650e760d381a3040a533a0d9c1a302fe02140d99010834740440d18e9d010a069c0fc81f3206607ac0d9c14109fa200a0d1c1a700c602140d190f90a8e150a0d1d0110af2069c0d187f503f207cc81983f720a102160d390110c8e43c44868e9d00c60e74a6b81b31ee243e48af80390af2167c96387ff1116172c1b5836f010a0114875439d834e243474e958302fd06ce80894d71ee200e46e48dcb120e43ac2c281f303d600fca2f839d06d6440c35e81b322024ebc413490d8fee41f40d3901103f240cc0d081f320a1068601783f70fea06823fbc0f121e113f63fb8910834f3d1c27e81a71d3a039483e41a789fa41f47a381a701d243c20d3cf472022069c819805b1892200c3fb818f21d60e3c04341a7834e00fc27e907d2022286496a90f906d60e3c2bc8c9321d6229c01e952889fb069c7a39011122e3a7401f81d120a2391c40791b7100a13f48788d212066286496a90f9071e15e465c90ea89fb245c74e81a703a241447a38e47102a226c27e90f9101e20148db803f2022246496a8395121924667a38d212065245e03b8f47034e404474e80e721e207448288e47101e46dc488d25f21f21354486c18f21d5069e7a38ef9121a069c06f8e9c834f05fc0d381eb02fe07bc80890f90af23be401a891092270dac6714911986240ca486cf471df2038c8784907872a476488148f5847a4302336d1e921a623ac6ba4649896619221dec66d077923ce7478e8907aa38aa11bc03f012e08da0c3c20d0416061a478c8f122864504341909c882714e40a5841287c70f8c2fc441388260622478ce01214219fc34690a291db15642b3863b0f9123ae256939a87e3026c0ab800507e24fd23a8c023023a1d421d4c58907511bee37a86fb0605239e83e90f90d0e43fa3ccc3250f321e120edc1db1162110457f48dfa8421b9ca26470f8e1e2e52461d08711861a3434191169187230c88a48dd87962b72324c4b108ea192246cc9c916e923267828f030cfe3c1a461c6872235192e106864a916f0d643c848a3851233aa440c0370afa0f548ea487b91fe1e92037c151099601bc27148778902122a350c3b30d412136104820d0f1d0a3e1d9828e8c4f189c77087ac909317c43a347c9832e066ca6747b984ae4f8c11d4799816649723a9c35d1bbe009a3a8c16302ca52441924741831a397a38ac18d053e33847de470f8016294a379cbf90d651b2e1ae8d808d67052c24c41b982be46f40dc85da8ceb1d543a34635895a12ac95046019e52038c76b45978cd6036c2144557833a1e622a1c1f303d514f622580fb0faa224c8a8452b8e122c6a28fc8a31585141e6818b9689eb350c52882d1166112ee0fa81ea88c700bc61844598bf617bca6743fd857e3f621b9c11b16910cbe1ad82eb0e7a14dc3b286032952191c3c793c109661c5438c80cf0a1e14f4a4c428b829614a446d83c502c9097625d8660846f018c01341e38a0e1ecc192418b88ee0012015c76b08e2029c8ee802b03ba078c28184f5080a2b74234818a83c711c428184f5080a2b740c586c1190d062e4e28c8119160f2c642402b83ba00ac1218458805708dc28184f508e2029c8ee876b080a141401581ef000e08d4127876504ba0a2c359824f03de001c01b83d50316310c5728dd1014e1b9c6ea81e30b6a1af494941e39b8a0dcc5d5402b83c611643b581cf000e093c015825d909231e2015c505039e001c1fe850309ea11c405391dd080a1d94015825d0517150c6de425d896612d4145803707aa062c3878b4c8057073c23880a723ba001c295808f11921d4c28f88c3080e00ac27a8507039e001c053837306e2062c3a08dc11b9a1afc97c41e388b2140c27a8471014e47743b584050a0a093c3b283fd03c6093c23880a723ba073c003852b065e0cb412e818b1091097625984b50516369c6c98d2b04ba2aaa0c5d1bf0f921ef40c582a90e9a368a0f1c24f00ee042c25984b5051611c405391dd190236f46cb8df51a6236ac0f1874d04ba17045728b43079e36a21fec76b0a0e13d467f42f5896212cc3dc41cd8a0e13d40b340a7839a029c238824f05e907360e680a708e2434c28382491691073605381cd08e2090c17ad0d30a0e2d22114c297166507360e6800f000e155c23d8471014e434c0e6819708ea129425984b50451073623880a721a61414775836d039a140c27a82f5080618d41c787a518b603ac64a42f588e2029c24690d2839b029c0e682f51aee35bc6c1800f0b2d0bd66608237839e37242cb8d9e839b11c405390d30a0a140c27a86030eca07346b9836d0ed618d44f641e786da56120e6c36d014e014423890d30a0e12cc3108ce1046e0632053c3fd039a093c12181e708c6029c17a8d7d1aee35bcab58ae507aa)))) (q (q (ReplayFast.packedGroup 6 0x8b419782d917890cbe19784d105320c5a197c36d045a04f430d832f0e921e7c16489c3126e226421f87d706da0b0c291814b02360dcc311885b08c202a405890f7099e0bcc9c4466f82524bd230dc7ef126d04a6268851702520bc4732432f978226d44d9854e845b04f4116861b065d198e05e86548cb30db43d280028cab2fe40a586188c3702f40a587490b4213e430d46198c4612622d0c36d100249bc99f432f967a24dc447886723ae145c0a582bf2a0239c459d86df0a46046c6bf8169065610fc054918516922cda116c36d02461364386829504b60afc1628b170f361f8c41d86df021620943888264827b2ec41b6813d175e2ed45b886190a52046c37f946112162eec2a4873d17721e8c5f5842d089608b45d2413d86da2dc45da84d10c3214a42d08a59029614b44d8846b0a2645744468891110e496c09e890b0152195459c927b255a2214ab682ab0dbe1ba403c8bb929660f7c22a8225065d19561b68bb516e218642d08a59279e2ee424a8a6d176603041128d5e827b2ed48ae889124b6168452c89b10216044c08b813d0d662ce230dc6230de518665db836d16e2168452c814b13620afc5da84d1196251d436f86e711322ebc422811b0a4635fc64f885b1672012c5fc84988b430db45b885a1176e0ae45da45a186da2dc42d08bb924424f244ab8515175e10b45d2811b045a157a2d0c36d16e20b1c4d883df176a2ecc268800b08ce225422a9543167108a61b682288a9b2334234454b824210fca3d93b48a8f048c4b543718d5e1ac41b84545807e010c0bf429f86da0a7a2a1c6db0da6095a27ec0b109f90da61b488648a8305f410c44fd83922c521b8d0ed1d420dc487b44cf8296132a25dc3250cdd033e05880cf0392462224dc36d11b2112c5b9449394221e12234c36d08d22adc2498ab3092a2ae455a8ab1154e4f3c5f5851308a22abc97e8aa889270db45538cd706da0a7c1b68ab1156a2a9c54f84d110aa224492d88870cfa11a455b82c7143e052c2498b491dc2042c33186df1dd64bec3af449386da2ac455a8aa7153e13440938855111e0db40a58ab1155614542348ab7154e0a9c15293cf157224541ad8aaf0fc22ab2234cab106da2a9c2348a1f05722ad2234c36d02962a9c15f8737156a1fc436f86e7155e148c08d8493053e05a412c83b38b321234ac0439d829605a21abc19703360a6a19bc4f91ed10ca616e825684c30984000428d898a346ca1a4261a1fa19fc882425f8b6e19ea108cf0f1eb6037c75b41c1a106486477d41b587764bba0a0d039028106c61088260835f2c541f994ce835b053c7f041a58e7a3bac37b86fd034a3cba0a9d47303321db40a941a7833a095a0c8c6d504761bf412081c080e30da426180710b7d05061ac878e811b531c0b140898e86484a042c37d06521e7a02bc7690cfa000433488ff0f9205fca67808d0322069c04282092b0606b402b90131cc6179494d40578cfa0224a9e80570fea369483f40899d3e39142f285a900720224328405786da015ca9e87f523d6050465b81b1220a438c87d825b04be03c435d829f217d06b633e9037206a3ffc73585e52a7a06b43fa88890caa19441ab84350d7640ba042c769043e1dec04241a78cd223fca678203040a1f240bf808d03220db40d38715053e31a20d3c49b0376063494f83cc8323143404d80470322080c10284cb06da0e2438a4191808e0db40ad8fdf0f0a1c5438d82e707660a3411f8908811b23fc0bf8b89299e026c3e486690ed219f4000808d096611dc6e68791004e080c02988531a55023647f817f17121234a6781cb0f9214dc046814b06b63f7c0af9502811b19a49db836d0e29022637588be810b44147a4903700b6214a041cce1257500ce1b6879c800300cc83e80851e8e038477c848d010a3d1c019907d01c23be404681d520a2024404180e51d3a000487f808921f23f4c88186a906da119420485a12066016c61788070f9a186c066408d800243fc019907d010a3d1c0708ef90106533c04d83e320223f4c0728e9d22061aa41b68dc91b960234234836b071e055c0af815b000a43ac04c8f710f4233f43aa8540811b00cc83e80851e8e03842468ef8810b000487f820d000243fc04191030d5251a4019848d03d1020e00090ff006641f487880e91e8e03c474e8063035e012610694ce8067000487f808501063be40249033000243fc07180df21e23a740d381cf03fe000487f808921f21694828808d00b606443f38cbf036a234c2a2854d0a96201c8238243048a3dc488080330f6e23d4392810d0ddd069e00084bb21fd02161008f4681070124819876b000243fc0fa905104023d1c4069010809300040fd90fe80030004878808300923be404280ed066e3a72042c0491df2000487880e31e8d012600090f101061dac83e804901d23d1a024c0830092021462c8e9c810b020c3b5907d0fee00060428e9d000241f40758ef90106191c0d3839d03aa08621cec0851d3a000483e80e51e8e3f4c0d9c36d0fb9069e7e980851d3a000483e80eb1df2056c7b881a7026e43020d3c083010a3a74000907d01d63be402480e51e8e1db40d1c36d0ee902160d390330346018c000808520a217ac0f480830086191c99e854706d60e3c87c88e721d615dc40441a78b42020a0d1c001010a4144041804320fa) (q (ReplayFast.packedGroup 6 0x164403787d9201504260e293e903320dec0af815b02ae0cbc264842d01e201841ba8c43188a0422264c37b065e057c0ad81570132066403083751b863704084c09700da2e24246842f0f7e16448de8027097e0d84084900a8133057c0ad815707e61ad466180990f7e0e2c20ed16d0eb2402a04cc3f30d6a1194661815f02ae077c3d292770eae129c3d18005031a026420e90b6865f015c6eb832f13b20dd21bdc1df09ca3e947be89af079a394c264802f07e61ad458e8f9113623f442bc92c70fea1ffc8f58889111632dc7c382131faa1a1c649837b22d126c60ef8fa5135e394c2648b1d1f222e241f984e51efa35c47e6818f0fea363c6418fd507ee3e1a4d7c1df1f4a26bc35795831e3a03a48398fce935f021c4d78fcd09ca3df47e8857903be3e941b5848d016233f40c787ff1116324c7ea85ef0d3a26c47eb87592ac126c634e8cef19da05640b089b107c6026416e89b38eae00ca4d8c8611f9d26be01f81df1f4a375c1c78fcf01d2316478e49ad8d4608c24d5c3590f3d26a61388256934f1d643d243718de60cbe1b8832e934b00cc88943a389f234e21bac3a306ea015a4d1d4cf10521d5c287444f8a52052c3118023089d26860038ddd054637024cfc48d1dc205fa4cec17f19f22c52418c2bf1061266e0ee840093331b7c412898104c9265e8fa92d0932b0d7c02b49938dfe351476f8d7f07f25462326c5290ca916862d084f90ca910f621e864d111a4b424c7c20d04022c524c6c199001a005c03684ca931717747708032930308cc12a497d84ee0a7a4bdcbf90cf50db647f939c810b0db4042408386da020a0a0c36d028121ee1b6887a8e1f0db438748d186da234227ac36d09e91d061b68740909b0db4426451f86da147a283c36d0a0d157e1b6855e86a70db41a9485b86da216a170c36d05c109561b6825492ef0db463e443b86da10ea0d8c36d036125ae1b6898e92d30db47c7430986da0c22208c36d08211e3e1b6878e92c70db47f8495f86da47924acc36d2991255e1b68cc892a70db44ee494f86da55023e2c36d0f8925361b68a90928f0db48c8494586da25124a0c36d1281250e1b68998927f0db4561491b86da246a49ec36d128524ee1b689a2926b0db44ce418d86da0632499c36d166924c61b68b32925f0db44bd492d86da2dea493c36d157924961b68a4692470db45bb492186da2ca248fc36d16e924761b6899492330db45c1491786da2df2488c36d170124361b68b8692170db455f490986da2922483c36d165524161b68b7e91eb0db45c748e786da2cb2471c36d17151e961b687a491b30db45c248d386da2e6a45fc36d172922d61b68b8c912b0db45cf487586da2de2432c36d158921561b68a2090a70db4560483b86da2b1a413c36d15951e7e1b6879e8f470db43d1481f86da26a240ac36d1745201e1b68a50900b0db4526480386da28da400c36d14951fde1b68a528fdf0db452a42ed86da0bb23f3c36d17411f761b68b308f9b0db45cc47b786da2e4a3d0c36d17391e7637c83028f370a7c12841098fb204223c5c7c907f20092083ce31020d1dd61b691cf173d1d4623880a723b91d0e29187508e4b3f6476886b501de3f3a38ac3fb08c91c4672e86b51cb113ce1b684f30a7206340b346f38746015a2abc559032e155a1a6c52325fa1bfc6bf862d0c460d322e1c20516290f7e1db835ba732015a197c5c30d6a0dd216bc1a902fd08b60f48b15027b164c31d405795aa04f416b805706b6052c379822c827b0b5c09e8057153a2b5a02bc13d0de60b5c48f805707be298a02bc6f306b60afc56884d3196229843738a5b0a461bcc1ad82d7027a0cbc56884d3057e32c436f88310c06046c8b084ab2aa64b0402b413d827a2b4a379c6f3027a1c445e4835b24362f1a388c35b15a204f4379852905ae1cf491c91ab111a45745e38bbd0016046c76f86ff17762a6a379c2d7092a1bcc1ad8ad122662f2a379c35b058e557456842cf859e2e240b146ef82d202a40588b891abe186606084ce827b2b441ad822506b60c0409e430f903e4b4209ec13d08d10c0614991531132211416282fc827b04f416bc30f15b104f61ad813d0602486c16b8a2286030c0416b8a6086030d6c180813d86b62b4416b813d0c322982375c2c70d0904f637582d70a5204f448f8438827b1bac56884d10e7a2154a2893b7111a04f432388b48dd70d6c56882d714c6186609092348a2346ac50a42d794da03041ad867d0a222b448fe813d05ae119c11286ef0dd60d6c112867d23fa119c2888a6d05d21cf4a92861921091bbe17f9079052207e468246eb86da1e2a30cc36d06b6089433e91fd08ce1444536871b1fe221341009043054641e2307c0eb1ded1446568843f25d604f2187c35b0a22052c568830f137a1ce41668b4117f2183c1b6835b05920c3c3b48bcb0f3e0afc17290e48c1f14a430c451186b62b441878a61059255749e4922117962efc28a860f17550d6e1b68aba861f0db46c289051cda48e4ab78ad117d6240439c8299279e1454288925b059a03c409c810b10b612345c48b3714ae26b4379413f861e04fa116c35b04591ba629484388cf72e2443a466f86da1e8487b432f94c208b6116832f14b6186c52e432f86da148c1168a5d027a046c0c6885b087e123423082bf1f9d0b66373866e845b) (ReplayFast.packedGroup 6 0xcc7f741a1962a062c0af855b0ace158ca6784830bda0adc22c855306a6068410787a509d5068658a818b299e057c2ad85670ac6120c2f684590f4a1d047c18f9f1ff606847c5418b87e62c542b3855b0ac6533c25284830bda17c42f9845903163efc0d5818d0a7242dc00280331c0d062ea6785f30be22c541f98b8909fa159c0ab81b3031a14e4240818b09150fce2b182b702ca419c15b879a859700fc6328324856f2c542468b1508b213f45c484c90ace2c5415b8bf9046d0ade2738553162a533c1f985ed0ac6156c2b3853104b617c42f9845909e60adc00c8477000a14e429a8c7e856f2e24365876d0512055c0af80a90c06017c16582b70066325a15bc15702be19cc002916d1a6a37fc3df82b70b0a37aa279cb1509ce2e241f9856708b22fe4365876d0512017c7ca8fed1f0206847c443f3a99e1784a678b1507e61164279821b0a82036423245418ace25ea279cb15171213f41c444e78bc2533a264c389043512de7f58fed0d063ea20c3c481030d12a628992e485a30b14168885488c306a41c4445d8f0a0c9a1f1c7512656371c644409d813a0f8a0a0c40d0f46429c0a0440b9d32102c7a2441d8816114c7a2440b81ce037c77b43a5874a015a1fdce5301e23e921bdc5290f810dd622e805686e322dc3cf435f8ae6202218ac31506be41e40768ee486bf03c430743159cee3a640778e2c829f39e477380df1e6d029e0bf858f133902860b180a1008231640a794330d26029c35a87a4814f058c0a780a1010e50cc3498399008202040bf81e9014e171418a81cb204a1e7a197c1c90f090c5642f850109e502861bd80a0839b044c08b8d86814307347138163014209241ba40a1839a389c0128163062a092408b8b15014208145ee81b10d420a7a18acdd3039909a635a8032839b2e9c18a829102c6045c0e68113023632b41af8e27066e009408c925d0a4e1e640da806d11fa08241ae862503d22c542ee82431aaa0cbc1ac8269090a25aa197c29109ce11ea18ac163022e044c713802506ba0dc40b18291022e044c1af8e27066e08240f483150e4a0bdc24d8ceb065e11821bdc163022e044c71380251b0d0dc6148835f1c4e39347668209041e08547c68f8513063eba197c1630236045c2ee953f06f6090c127814f021600941fd86dd090655345ae8371065d0fee25684bd22610dee1af8e2706eb082458a43718f3e54da1afc163023635840a7810b065f1dc449f885325c620ea0a7c16312e614340a6814f10ba093c775854902de0c540b1814f10ba25cc286824f0a9205bc7758025064a0464197414f92e605340a780250232058c0bf85ff133e181c3c28315065f018c34994331f7e11943ac86790c590c560128e2706ba1194451430986b2213216ac29f20c907662d2947e834f26a412c410989c60632037c7a5062a1e8a003c37b000e1abc030858702be056c0ab81df09ca01bc1f989d909aa0dac46a810911a22e2405881a708161d645b341a78d5e27641f98587237a471425b87592876069c240818c821335dc8029077238a33f43ac8e2280df001c35781df00de41e4246886080df0dec00386af00c2161c0af815b02ae0c242468ca51b823dbc8e287591776560487a88d108fa439a030c5390319001e0308007163a3532003c06106f6057c0ad815700de0424003848d03b22184827400787e627641cc81d9000e1322084c06f00c20dec197810907e6107423284ad07f60632084c37507f2218458e904e80df042434e86b506f6077c19783710c860fe421789e1095612fc1af8363163a31fc037854082130dec0ed8109010d076e00d929e8213042401f86b502ae560c94f942f031a0d8c032942509960e7c1fc89e101320b52084c03f0d3a1ad40ab84a72b064a7ca178087031a466c00d94250af2132a030c37b02be055c0ef84e5038a018401f8109094e12a4ac1929f285e021c0c6801b0732132c0ed869d284a466c2bcc79f0ef606e20edc7a512be0a6c8cd89a282130184043806100ee077c272810906f6057c0ad81570152076c21686b5071e330c46a84c91aee34ac6de8d0d061223448e18146899300fc27291bd10be12de3d28759034e175c26441db86f6057c0ad8157096e076c2bc835f27ba0e7c1fc89e12b021d648e24579891a12dc1b581df09ca04240ed81c506f6057c0ab8289016241e46e090ef201e40bc0dc89a30c7e00cc343877921e5076e29a81db1b8512de34e8061007e077c0e28a1a81331dfc3cf4061821207141bd815f02ae077c272832f0af2026420e806106ea0e9c8f8809707f227842c884b706c631fc4d191bd02fa2c9431d441d8d6a330c20e409986f60cbc0e284db0f7e02641ba457986f60cbc0ef84e5021207146bc8d7720f6401481585790e290fee1fd87a28e2b057c0ab91bd065e0dac20e864306ea47c404b83f91346343c33e863e883b057c0ad815707e61ad49b3841d0f7d04261bd815f02b6055c0ef81091af235dc8de93e9065e1c5403784bf29020e9c1fc87bf0b221ad4a69900a8e2b0cbc2bcc4ad09b606343df837507e61ad438a87a280df0dec197815f02ae46f40cc806f001a005c00c836311720e9426186b50b2213261ac87a280df16f41bd832f02be055c8de819902b647840c692b305ca4bac04b806f07e61ad4232406f86ea23ac1fc804b0f7e))) (q (ReplayFast.packedGroup 6 0x30aa166c12915662bfc4328739059904a609f811f0a52060c4328aff0abe19541ab8a0d082e4f3c4ff411f827e052c08f8b49023e2bfc0c1886505b2281447689cf13aa25c450682230c660a4436f83f3025227fa16cc2d917c22bfc28a8183184621949e78c1e85b32bfc432846f027e052c0d2846517f2126495982d915fe134c0c1803310ca2e240d4898f057e20c43379015220a112c5d442d9823e060c01988651ee60afc0c18033023e2bfc09f84d3029621945f08633297e3ddc448846524b64d8c55981a581b64aca08fc1a5023e056c57f84d310ca065c0cd8a0503d6180c41841a58236044c08b810b027e052c57f886505b220ac0d242d995fe134c09f814b10ca30248ae889124b64d8c0d2c4991565047e09f814b0c4204fc0a58bfd030600cc4328aff082e0694269853f1122496c08f810b022e044c9b18ab3025e467429d89e3140a4b8c4ff411f830600cc0d2813f02962ff457f841710ca059427b82d9233a0614794811f097e04bc1618425156610b4149899701ca453a16cc0db027d069657f84651fde112c0d24183827e0bac0c141a5887e2f420c1c13f034a060c29480bd0871060e57f8183087e112c09f81a5017a0b649768bd085b3149c32a813e830704fc0d2818305b2057433142d9827e052c5a48865027e4bb42328b09057e1e9487b41a5827e069406d8ab315fe219416288b125a20c3c44890cd053e351a0d2c13f02960624260878f027e052c0c4916715660a7c0d28117035237da0d2c13f25da04b457f88650526048c15a814b01020eec3d287790c7a0b641ab81a48777219414982c521910b6625f84af08ca0ae602b8e1d074105c61dd80ce827f0b6409f8aff02e2234c3e694fb111a46ac962813f02e21e9415c854b191e24422a7c9950849152e16c814515fe04fc0b888d30a2e152a0b8c171027e2c222a0c51d269506e60ab81b88a6313dc2e341e38a02078a0c3c19b030d0d7e346835e88cf066c32541a7834e1ee20dac527036910c6369867487db145421843bd80960fb20d6c745077902ce05981ac87531b4c1d4436b86d6119a26ec36b09b90d261b58348869f0dac1a7434b86d60d2a1d3c36b0bbd015e1d38056873f0e7c02b43a18742015a1a0c34100ad115e22b805688b7116c02b438d871a015a1c7c38f00ad0ce619c8056867b0cf402b43918722015a1c3c38700ad0e0e1c1805687030e0402b437f86fe015a292c5d300ad0cfe19f805686770cec02b43438686015a26dc5d500ad0e5e1cb8056870b0e1402b4395872a015a1cdc39b00ad0e2e1c5805687330e6402b43938726015a1fec4db00ad0d8e1b1805686c30d8402b417185b20afc90d90cd02e10d9649b84d302460a4c2f142d9827e2a1c2b2818d0f4a0ff215ccaff0a4a0ae41b282d9125224ac2a78a8885b30d94292955f15fd0ae657f85250a2e0ae42b292210f410ae62928aff05722a2416c8a8485732bfc28b82b924423082292c13f15fe234c60f8a87234a308a1b2c7a115fe04fc46985172442159209fc13f10c90c4e1b28d2c827f0c4c3d1813e862728b429283130a61149609f87590a5228b40c685250a632bfc37591330c662f7a292caff091a0464201842d0dd504fe57f813f0a521d8439e8969145a063443480b7021651043ca413f8a4a2bfc2698a2d024214a40c685410a6205944b4865719d2077c7d89441027d14c62a08aff0a4a06342988a2d02421b7c085919311823f9c4b48ce90f2a49aca208cfd0ed63e0a2a0caff0a4a06342988a2d024214a436f833702c61d8c085919312d223047f38ce90f2a49aca208cfd03ba3e0a298c18d0c3d149636f86f70dfa2bfc39e92830c5e14c44ff852920721492298c4d1082e14fc448888724f64c945594525893a24e2279c67d0f49132e2589204876b0ed48f344a98e92185a189c5251dc20c4a073ceff21ba3d32071c0e71c5e038c71e40e781ce03b4762414f9e963bf406f8ea281d7053c25480e501d63b12254ce2f01c238f2188c37d06221d92137c7a3128e5482043c0870a520e0c1c9838f09e613ac022832b25fa47dc254829f0656011427584f3071e0e4c1c192fd23ee12a414886fd0eca14149438559195a26dc1378257285e3164265810b00ee3784138c4171c7d09be138826e89531bf41298259195a1d94282855520ca09f4081873d250e156424c9435021614240c68337046e10940d88de11fba12a436744f38f524bf4abf403b807620ba276c205026913ae86985ab1229139e1f5953e820f041c4c843ed87da47da264c2951d0103f60e580fc894b1e8c14244599bc228940058ae287e7265c57f42cb9d0641ac0758ef0856f23fca14408982d60224334830306b20d9491687130a12083c27686b109f50236246808c83431c3c44a418b927a0afc4b04111a822397a07ec2b7299e17c42f984590ac6159c2ad8553162a17b424184a51712062c63282cb0cf603f423b81a105ba0014287876708be0fcc7f38f831eca00f40c787fb0fb6044438186ec87e7159ca6785ed0ab6158c24187a483571e947f741a18a7214dc661894d0b4e06ac17689a48317158c15b818b299e17b42a992dd05a9062e58a85670ab6158ca6784a5090617cc22c818b02be06847df86b88343062c0d0855b0ace158ca678483162a057c5c484a50bda036c7ef828908ca) (q (ReplayFast.packedGroup 6 0xa7c21d82ed21890ece0f98c592b06216204fc7a3013d0ec627b85090ec90ebe10594ce829f253c95c88e681c7038c0a7422984521dd2160c36100ad08fe34f859307d613aca7240d791e21b0c08f400185822e24246803b06da000456f843f15b6035c00c823f06ba1ae211fcadf087e2b6c22a83af023d000601d848d06da0b0400080d7834619ea000c03b089610d45758633091a0db40008b89030e035c11f83af80c60eea06bc0190d46378406b8d808583123401d80010a3e3e8c160803b0a3e00047d1844b05322c021b6c9550896252a160c29915c508fe1b180191f56339401d86b90de639343b6806b085e3e143368fad103a3dea0c3c18700023ec211ec44708a2247a0c3c30f0076114c22a844d15be3f6401d848d0a4e18dc76b81190c02008c1ff80ed03e6397c7cf806307060a8c06e94311fc500ee7f781871f2a3f3c151823d1f523f7401d81ff1fd900ee11f8f8100763f940c3818f0fea3e541fb81f71f1108f6160823f047a3e0401d8fe50b0a00f47e787a50e92235a160c23d044a047a01dc23f030e00ec16082f7a99e0fe458a42c18076123416088130f8e00ec1e1823f1f02061c7ca81d71da90b0601d81871f2a3f3c17b83f91daa023c0e385eb05460b047f642f786da3faa01dc2f7030e08fc7c091711cb200bc01d94cf1fd615fc8a687f523be0db60c38f951f9e314404882a31e4607f47ee403b85ee45c472c81871f2a00ec0ef8ed501be3c8c0fc8f89130608047f642f7807608fc0c38f951f9e0bdc0f58ed506da0a8c7ee8edf0f52396406f81fd1e450db611f818711fe0a6c0d542f791fe077c7f5811f1fd219fc7f681871f2a3f3c0ff82a31fb908fe01d876b047d0b060ff8fdc847f061c7e781630486178a0c3c187015d08f647f803a815f02bc76a8f81006a00ec0f981d303ea07bc7918feb1fda3e242bf8c30830f073c01d40c78afe1d3462388a0815f074401dc0011f51001e3d287a30a5248aa000c0a1091a00ec56f8007007624fc22380008077001c139927480033f3c17b8fc10142089408f848d000e000405480c7057e2c740b785e315ca08fc1208dcf1fee2bea003c001014212340588b89000e1f24a67803b023e02bc06380f108e6061c6f0843f08962b6c21b8a2507760b1c1048f7e830f11cc6f0843f08962b6c512836d07760b1c29282091caa4cd47ed40c7a99e3f3c7c08feb05e60afc2bf8fdd2a6a1ffc3de86110bca082c7f640af927e0004050848d124e454444c87d70a3e00ec08f8007299e1f245c480b1015202bc79180f3041a3fb410283e71f1102be06084e110aa031c1dd890a8077000400394cf01422e24058848d044a12dc28f820d0416061c7918fdd10aa031c0d886791215001e050848d000202a43018b1d000e047c112893f124e147c3fc85151f023e5444788670c3a0f6c1d783b12609001e0508007163a2e2424680010286172401d87bf08be11c41fe818b0e860d8c656811b2ac61be42418525085e1ecc38e829f1ab500ee01d851f057e02564358ae480773e047f78fe50d5e1a740c785851fd202bc7f640018142139401d809500023fac7e282f7127e139428f8455087e16bc08f836d12150256050809501d209cc93840e9888e11442468ade812b00ec050823d091a0f2c04a8fc31fd20bdc28f409581420f2c01d83b30162123442e819701d233cc7e082f7124e24fc28a9151111a0fec35c84e11e4645c442a80951fca20441e3883713120b021fdc0a1091a0f2c01d819701d23f0417b8927127e454444c87d7111e17447f783b30bd202c4272885d01520304ac180f307f60ff44d6883b10a612dc470813725c647ca1fdcfc1026e3d843c2811b0b5503a607880e90a3e0bdc72895831e350f2e0508fcf07f603a4ac18f1c847b08f405083b383aa3e5407880e91c96560c78a423d814213942e0817506be08f47c480f101d23924ac18f12847b028405882130b721ae42308c52807708f401d435f8bd20d7a01dc0a109ca00ec0ea8fb900020aa47cc403b814200ec0ea85e303aa03c40748e4f2b0603fe2ea8f18807712840508fd11f663f3c2b9824b04923d7c07f83b31ebe3f347eb83cb0075128612580a109ca16342d78249094256042f880011f9a3f5c46e8fce8be302840ea824b09ca178c07880e91c9e560c7938f25014203a42c68249049616bcac084e527021d3457283cb2b063c822f1cf9505523eda25bc4b71a4e3ebc3478ff48bbf4fa458a417582ea174a2eac2a91e29174e362811e8b8f06640dd897a8b570d8c15c4007800e3f622d3c50b02324acc0c645a589ee4dd22bcc0a9171202c430c95668ad3265422d93d48acb0e7c04380568ac7148c986455b87fa558a2a9c1df02c5152e38d8537105914ee1db854e80cf019cabb44958a5211be0c6816488732d240b18425829606321f9c66b023d0eee4ca88aa84cf177408f4255892a047a119c25b0e1a233495686df0dca0954119856904cd0c8e24680b4861f23fc08f430188b626541cf42d98f562d22166c10b0dbe26020c1c995085104fe11283008253052c29486ee823f04fc4328aff0a5a052c0c1811f09a604a4559812305260ad41668a0b058a157c605846b0a26457490f92a5111a223c44888250ba2221c92d936302162d245f18c210e1a49ec6a88b2711c21b8c13285a50646) (ReplayFast.packedGroup 6 0xe9c748887f0d023a241c68e8a8117063c73040499cea01240b88e9101163a2c0778e8f0d06058408f40ef8092022c74586b11d2a269c73a804902e2022c74586b1023e3a54112858718823a1461e8e251d261e943d187490bda3b843ab835910321e441cb8385071a130c7448581284e39842728ba702f60632074cee10f49022e02481711d2239d4344811f0782022c73a80ef1c56123428f408b8116533c73a8e8506420bcc1048e86811701240b88e911d1e179473a8689023e10b436380ef1c560c840ea8e6f011639a42d483f7272a22bc44d86510ca61da421a86150e921e7a063c245065d022e0ea8e6f1d0a083c1594049811639d474580ef1c560c8474680c71d1e05d4074804903aa39bc1af82131cd1089e7458e8d1d120dbc37940c79cea3a340458e8b0d22047c72880ef1c56031c73085dd0bc217245c4815b1c86096412887d90b3a11b41b780b51d11031e73a808b1d1603bc2728e2a81173a3473a80c7011610bc08f800f0d0e39bc2728e911d2a38ac11f80e1011e3a2471c8577083e0f6c23283c32219022e74680c71cea3a3c346811f0ae63a140cb8e950d523a442f2808b127e0a740f48b89096a47cc113874d102e3a4c8ef824f048a08e40a1429d9cea1a3408f8e950d523a4421681d51c56038471c8941128a17942cf85730d1a3a148f982270e9a1d2c45682091036223c74388a9113e0a8441087070f75022e7478e751d0a0bcc743808b1c5607a407082091c71022e346811f1d2a1aa474885731d0a07542468e6f053a229c45e8c93011645a214ec89d057e45aa063ce8d1cea3a1473083fb1d1e533c0bf868d091a047c74a86a91d22179406382f31ca23a1c0ad8e43112e080c65187f51cd231d4444840924f9031e08f8e950d523a442f2859f091a10b47428927127e145471f914f0072128c063829d0b5912d6246892710aa3944aac883a87f739d46208c3d07f610bc08f86871d223a5404e8e51000a1de44d943fb9cea0fec08f842f8d6a3a521fdce2b01c238e4343898f1d210fe608d93cc87831abc74a43a99d0a39bc0b881d783fe0aca0e0ce850ffa1ffc3e387bd03ae38ac0ef8e8f0e9a25220c2c1f502e339440e08171030a02746208c3d000a056c4ea83a904b10cbe1548e7e830b070474281d51cde3a540c2878105670a8c743418582e21a943d18e9482e3070473a8e8b02e2047c3478e8f09ca39840c283c307f2114c21b8e88830b39d47458171023e1a3c7478587030a3a520e0ce751c5607040f4820d07f5070615983c11c72083419781af042a07021fdc0e11c710f163ac8e94878339d40708e2a865f1a6c159841f0b550616a72875903090ace73a8e2b01de3a2a0e0ce871d0a003c0d5c2a31cdd061673a80ef1c5606ac2728184835739d40778e2b1d263a1473085830356161c34d8b1d023e0894229844d086e509c744874905ee53920d5ce75030b3a3c347811f02e31a8c74a41618d763a520a9cf4301ca3a520a1ce391cde391c74840d18dae17f2010c0db004102e605c80028147028c067819b025a0cba067c0cf01a1045e246863a81a3045c01680210146034424081970d6e4bb43d1402d8042028c0968461078a03443c24021804223fc016410189420aca016c02d02021194144801d014604b455085ab085e052c0bc89730355040600e80cf82b60f140ce80ca8043007401680a3096a052c29c80cf02b6011c1e2816102a6065c2b3856b2a06086401081430cd21d1a010c56700420f042b0919711d9033e00e802d014604b458a804d019e11940808179014104060808b14819f007458a81e9009a028c09680a102f2090c06786b5020302040f040cf8942070200ec0a3025a00740cd83c5005a0294051812d025e040425a814b0a7206140ae850f0b9e033c0b888ff051211947848f5701be2a84759417182e20702067c0a3096a052c01680a50a7206140ae850f020204bc2e7819b025a130447f811f08ca2a842d583c5014612fc25780cf09020fec02783a08983066c1e2802d014a028c26084bf096a12bc2dc80410392138a2dcc6a708ca1ad40bf804d019e138a016c0a3025a04bc08084b50a7200b40ce87850b9e06d20b8c5b905421752016c02d014604b423081710f0917568f78efe8b733cfc83580e11de102e607382a11e7e3bc406f8e82805b05c40a580b9030a16e401680a3025a1e122dcc0a3098212fc25a84af02e2045c47f84e306ae1e9225bc05f085f102c071841d854625d205cc0a302f23dac05c41cd888211545a740a3a2b64a4408b8113085e044c08b84b722b6056c94880a3083a4a440f985d503d61d5c3d240a38226045c25b915b02ba056c94885b9014607340cb819b03d507360e692908147028c2eac1971b0d028e0f980db1b0e1e941ab8465029614e414d85ed05122684051850e8b73044c08b915b083a4a422d7c0a5293207a22d5c28908ca017a076ced91cce03b480e44a189423c3225bc117096d164e82c8437200512de948863908c306740cd82b308c2128615182a1209111860ce819b1e1a0aca228c11f0c6611544e54447a1b2435433f90da887f3844864443b9dfe406489094ef22310b2e76782a1059510be47f841d805a361a1fdc07708a6107407182a11e7a037c77743e79eaa3d4433f8f5287b71aa45b443cb83a21dac14d43bb88f6))))) (q (q (q (ReplayFast.packedGroup 6 0x1e9447f801300a201540e381b105a2552423440558586004c2948051036e23fc232808906fe088421581990a12142c0b581eb0eca012c8c9822708dd004e09682c300a206dc044838f0716027447f820108ca000c20d86790066004c02a409d836e533c58a869f0fda1efc0f6809d08ca000c1e684710a6a1062096c2c300a206dc044838b042604b407e94cf162a164434f87ed0f7e07b404e8465042e1484189853506fa1bec6f78159248904b610982a3058601440db8089071a0e3c1c588ff040207ec232841b0cf2004c017803300ab14a40d880a322ce4a44209923b025a19ea017d0031ce6418c7989029005e01540ec40138ab2004c23091f724861e7a109c2a3058601440db80890716084c10a8559002647dc921818a842b01440db88ff08ca047c1618089071a05ac0f5804b044e063410a423185a211a2113c8ff038e108210acf971f3219fc7cd416b87f2077c2c888ff08ca0b0c044837f071601440b5863b042a14a48b0816909ce052c0d894cd0f1d05ae2c888ff058617b48bf87a5038e05ac0d842158c76354c24e875d073a06c2109c051036e02241c6838b01fa533c58a821d0432328427e85910f7e012c036845f023a49146a99045200641a4651906283db16444a841cf82d214a43d241c783e6036c0db8464812713b404941b7891a0fac0f5417188e2511411a41619bc2116428a92b7111e219c1f683d715de137c579408982c206dc0e3808900a205c41a485c902fd02260e381b718ea05840288089039e012c05884d502e615642e494cf056e07b406d92ed08e6056c8b084ab0f3e0ec486f41ed809619ac0eb81e1831a2ff20ebc50b029a1d4a0e7c1c7036e31d40b0805102fe164435a80b5008a013c09a816301b60632044c523038e06dc63a816100a21654489848702e602d40b481ed1046024c012814b0bc21ad409a8089041206c476741c791fe05820e2c0a30319070656e8ae719f62b7a0dbc16100a223fc318416180a20dac40c83b7091a0fac1f4863103d6066c0f881f303ea072c189927f26ee12fc94881b50a1a0c940278347008a12f43c881610fb21e8c05c4161897a1e4425f929127421e940b041b5831a059a0d5cc9518b6037c65e41859e163d6406f8eb482e7012c1914171809612341a541618362039a0a8c60502870a1408f41158032045419340ef88561192068c4c30a1e1e0c06840cf85d600ca031c45b023d014603190d30b32014405a83fd2ac61be422f84eb195a1d440cb80cf029601942b184e50ed619ec058812d06c6138c07780ff02861e7c3bf88768287035c363954481ff463c2db830281df018c869859900a202d41fe80cf0ea2065cab180650296158c33d83630162138c096876b09ca046c37c824509d61354a7580ef252201d404c82830f0e035a077c1970471033e03190d30b32014405a83fd2ac609142758cad0ea2065c0c68edf0e8613940ea876b0196000426a94eb019e214404c821501ad033e7d08e4f01ca03fc1e64065849e09140a84063891a018c03281dd039e01442cc845f10b61664028845f195a1d440cb811b069e03bc3d887ab036a059c22e818d06c6033c0bd878c81df1664028811b069e090c127824908be065c1ba837f00de04040fe81f70166117403a8131025a11ec0c68bcc80cb123403180510b3202840c6814b06e62d241a7824f014605f409a81e107d60dd403740638b3209cc1c78395195a1d441c9805101021ecc031853b01de019416c40ef832e07742ee85f71dc2047c1ac87a504be0a12032c273071e0144040806300ca32b43a883930f66005c1ca833918d616640cb8249049e090c22f81430f62100c3d58765077204644d583e3031a020c23d80ef1ec642a20a1c1dd001e1774770890f02e602843d284a108f60b940c640ef88ce49e40ba408b86b200ca024ce85009203bc0e78e6f055239fc02480ef0ed638ac0ee8e8f039e39bc2f4808b1d263a143a6808f11023a242bd81430c2e0f0c869824326b9050e02480ef03ba3a3c0e78e6f0ed638ac04781b681df012447f8e8501163a4c73085830092047c0778e8f0e9a050c74885e50cfe1a047468e8b02c239bc0e88e2b006a45343ff87bd0c2e0f0c47988190719058608f80ef1d1e050c74886811d1619fc746808b1d263a147308049044630ec61f81c503d602a426a8e89031e1fd40e091df07a20f1c72380f505620abc3ea84f0828701240b88e85009207d40d540ef9d0a022c7498e610b0601240e981df1cde38ac01a914d0fea477c07781d7028503be02481d31cde39840458e930b06077c7158035229a1fd48ef808f009208040e385eb1d21022e024808b10f63a52063c6c1023d022e1e280491d0a022c0e780c71cdd022e747808b1d1a39840778e6f05363a540b0867f1d2201240eb8e8482e307fc743416181163a342b987490092047c8b586c11166089c8db9193112e390a077ce8f1d2a398402481d11c5600d4077867d0d821aac7458e91079e17945d640ef81163a34024811f0cfe07d4748408b80923a5435e87591d1e03bc730857f02e23a2c0b08e8901161fd43ff91df0f7a084c0e8818511e63a442f284a8842701247428e6f0752050c15181fd1d0d05c60248e950d7a3a3c08f8e850d023a444af818503563a1a0b0c3a7071903be08f804921c2073c1188e2b1cde) (q (ReplayFast.packedGroup 6 0x256c10481c903360dfc1c580151b0e068c08140158a1a1ccc27f850509f2035c0bf842d010a005426191810e0a25640d8845b057a37842688417068a23ec4468a33230e2bca042c50d09fe141427c80d708d20b44461811f08b60374035885123021c7a036c05100aa18c400f80130392066c044838f00da139c8fb817f010a11940528093040e082c35486690f2e133ca8d8c8d0362412c6f480048127004c02880550c620214052801f011201b48fb85950aaa1544273817f0392066c1c6837f071e0e2c06b80970126080c3cb809f195a09d413e8252813f0bb4832897d09c5024e028808907160e3c1bf801300aa007c318806d09ce05fc8fb85510aaa165404280a5071a035c04b81c90336133c0d8818d0125025e0cd8537012e087c04f87911d36141400a8072813f14dc25982810eee0ca204bc2e705a902160288055003e0224009863100da139c8fb8595071a116c042806f01ad0216044845b0a6a007c02880550c62004c03691f70b2a139c0bf81c903360e3c10385f90cf21e5c042904b00de5372049cfa71caa039478f4085800a15240198c8c80db0dfc1c7804b0686013c0bf813500da48ec35a8465133a10ac3ad820b0cf2104c0d880ea80ab007c009808906fe23fc0f981f500aa0d0c19e806d01dd015600981f503e607c40f781d111fe07240cd808906fe0e3c267808508ca00bc286832500ea20cc0c681310f22027c1a9402f831a497200fc0130392072c0cd808906fe0e3c1c58051067e0d0419c802f003e119402a81d103e207cc11380858856063408c405581120ce400f846500a20e2c1c780130396072419f8341005e066c29181d700aa05a48c9956280ab02241c7838d00a20ce400f8465023e0e2c00981cb03920cfc1a0802f03360dfc58e80550412036c06c88c303620b442a5846880ab02241c6805107160e3c00981cb03920cfc1a08339005e2c7406b819b003e119402a81d70a4611c41bf821f2ac6464c0b2818d128e138a02ac0890672007c232805107160e3c00981cb03920cfc1a0802f03360dfc10282030856108427b850b031a059c6468165163a1e948c983b0803f022419c8341067e004c1c6837f071e0e2c02888ff08b619f40e581c9005e066c291801f02fe045435a8027012613ec09a80d5041206c421d401f91fe072c0cd8b1d01ae015400f82050412025c073401f80aa23fc58e80d7014a11c40e5819b010a0c0c00f85bf097220cc1bd89aa803f148c0e481cb18e232b400f40e786e21bec2a4409d8f221e7a042c6f92ac5015647f8b1d01ae072c02a80850ef610c4ab140558396066c10280550606025e2df8719069a26aa042c8ff0392072c0cd84cf043e021418181bf022d02160cd80558aba0212017c19b03ea082c10685f9099e00bc34f86a90cd2197c0bf8c8d0362055c0ad8de90a861d9a017c4650cee19e418181b101d600bc3699562805f14d423882dd000a458464686f505c1004e02a8051036e025c096801301120e3c1c5802f067e02740ff94cf248607b204bc8ff012d0276238811f08ca027429a841b0ce219dc33c83030f46439425080e70db61b5416e9580805f01440db8055025a004c044838d071e058447f81fb03fe119433c816b0f4640ec017911f1e9a3a943e1901882d701440db8161025a02241c781df0f46039a0b0d4cf0f7e2c52096d46912de025e34f94ce80ab004c02881b7085a0cac02a822311fe025c06081c7025a05842c881eb015203dc3e887d510ce224c1a28adf14562bd48d6851926590586096805100aa23fc04b81c7036e51141de8159831a058a096c051036e015447f8465012e03640e38089023e004c1c5809d022f06343a1409d929624f404e8954812f01440db805511fe119408f801301120dfc1c5842b012e15644a5893d12aa01b404ed2430a2a062c17d409781120dfc02881b700aa23fc232842b0a1613dc2658df3071a0e2c04b809d00da0d04ab1919302d205940ef8109823e063495984e304de0a7c23d8446813b025c044837f00a206dc02a88ff08ca10ac1d5811f071a0e3c216832b0ae216442ca833f03d60ec4054809d03ce09848a5874d0e2e40847ad903f08c6451a04ecb0315ca0c341a2409781120dfc02881b700aa23fc232842b023e004c1c681f7012e16442ca83b10f4a4464890867f223d025e044837f00a206dc02a88ff08ca10ac28581f700da0d0411381e080db142c27b9445077a05a202ac05529c2086c0288b15299e1efc044838b2ac6014427e94cf0b22180c58a80fd002606dc044838f085a0cac6a98c8d00da14e429b853502c101b63df80890716490c8c987bf08e2012c2c8808906fe0e2c028811708b6176c2a184830b76042202ac051162a533c3df84710b22004c0db8089071a0dfc1c5805500da067449e8955195a53d4921956304ea258436f854d12b901b6044838d00a20e2c0db8013299e164458a87bf00aa01b406c84650d6a01440db8089071603f4a678b150b221efc1c6801300aa083c03680d908ca19f406a860306fe0cac27d80971f163fcc31f8f82812f10b40b0406d83661d0a02acb15012e533c07e8219194201b408e91611aa6423488c912119464062009c051036e02241c582c3025a004c02a80fd299e2c5410e8219194213f42c887bf00da04748b08d530005015609688ff0006) (ReplayFast.packedGroup 6 0x12e00681ef03ee00a447f811f0026012c0ef804f00ce0e5403e404f801a012c0ef81ef03ee23fc08f801300fa162c2da91cd0026003447f811f03ee07bc02581df00fa07e4014804f0bb101f68af8a030546417482d867f20bd01ce3be8002809f06640df85bb037a04ac25783190f1e0eea025c00d03de07dc0fc8029002631ac25b4029801a23fc08f80130096011401481f903ee07bc071804f08a60cf40c182ac809f017c20e840a8053012c0278c37046a00a42c580450022003447f83a7081a17641c8943902c606340b18179025e05ec034823b017100a6022800d11fe047c009802923460cf2014c00d002623fc08f80450052468c1a0406b853e37da014c04f0096003400988ff023e48ec022806b0692114c2c8859500be152443d802880d7012c027800d00a223fc08f8163008a0cac03584bd132a0ab42d5802900d21e943d188ff023e1e3caa484591bc207c423487f903d6223444786032356219c9b783ed144d01a60a581ce80530114025802900260144034406b809e012c0068051002623fc08f85a52476058c022802900ae108c15685ab031a052c33985290f4a01a6076903d04da44d2013cee1010d0086292811e802b1b240a1400d80e601a410c8013001a05d458e8ca100a203f404e81c9002a009c03580210abe2672035c06b02e9009e1ac809f116e0da408e923a802b01cc0348219002600340ba8b1d013a328402880fd002a48ec45b802700d705bc0b04027894a047a010c01301d605d200ac07300d20864009800d02ea2c7404e8ca1043e014407e80a1002a013c9e6815502ba0f9462c8107013e039a006c013013a00340b98117001a1234009809d2b02014407e80691942123c238817307020e44039821f0df20c0c2d88cad0206130c33d8105034653d2006c01500e601a410c81c9043e3284009809d00a203f403e802107020034238852301420ce41a08115004e1b2c03585af011612e42d8848502060c6c0aa9160811711c44288501003100360098395062a0e0404e807d00a205fc00693cd133e177483680dd00d6022c8dc879101cf01440bf93cd0026262c0d8835481170d6424294cb0116039a006c013062a027403e805102fe30dc11a85a508460374006885123ee0d6424294cb1316039a010c05102fe005403980690432072410f8013013a04b41a480210bba16cc8e6412d802602740398069043e08640e4801500fa014465080fd0a46046c61b916102d2142c08180dd084616cc3ce410388e201ac428943906b2121471a407d89560e44010848902b100861a4834f20da4e9a00ac07300d208640e4821f1942004c04e805101fa14e401080d502962d24167817900fa040c1c88173002a0d22081cb49002602740ba8e31163a027c0b4852902cd01f65a48013013a014403e91f70692012c022817f02d208d4294863b02060b04364809f0f3d040e009831500a205fca1c83810d5e120c26180e78db20b2a03ec4710a4645840b48b1d0cf6146c073817480d301cc009809d00a203f4098853905d613f40a884710a4601a40b58103009605cc1fe817129c2086c270818309022c7409685db02ea01f42fe4171829605f45fe416b813a45c4043817502cf18ec0b0c79f0d9101a629184710296014427e8539002618dc17b848d133e1e2c5a4817b02fa05fc353811d09120f9403480d0826301cc098815180a2004c04e80fd02a2040c025848d23ed054602881610336004c04e804529a20d3c8fb81750c920e4c4cf85dd02ea011404e8151011600cc0f185370ef60fd2098c0730026027402884fd0262059c246817322e20e0c0ba8b1d0436319406e9431031a142c5fe4167831a0282098c103002602740b9818d0001040e009805102fe040c58a412d82b6055c03095810da6540a081cb1d04121a9a073c10528721f62039c01300a2040c073807300a2080c2ef407380a2004c08180e70406058404e82f7016a0ff458a80fd09fa045cac08073025716d4160407388e20664181812b0da206ec3f280728257066408e867b038604ac13d84ba8207012c0228b15040a1a9a073c0e70206014458a8205002631ac0714103802602740b98103022f056c0004103891a004c04e958123ee05cc1fe819900a203f43ce85b518d60b02075c98b02a1039e073853905860664009809d00a203f427e814b014626345a482cf01d6040c18181c308ea4bac95985db0b85040e16185bb037a1e4423482c505a6209a075c14b169214e40cc84f90a0a48ec049804b02e6362c369848107fa16f418140e781ce06f411840e785860664009809d00a203f40d8809f86b21b8204ec5910b1605d204bc1ff075d024eac081688113454458240859dbe10942b1406d9e56399c06f8ed880ab17bc8bf401f8c56397c06f8f288033148c0da40158296158a009c08906fe0e3c1c580510026072c0e4801f00aa18c4036895b002a164458e84e7279a05c4050800d002230dc91d8019029605e428784c30a52069c3688702803308240cd80dd08b60c240d887a31d9d005602a805101120e34009806d0c62256c104820d003e07241c5817f01ae012c6c580150a921e9422d8cad010a037400c809305ba069c428409389660272042c20903360c2c6c3847707e1005600f805100aa05fc1de85550aa218c46c5804b01120e34009806d041a))) (q (ReplayFast.packedGroup 6 0xa4246801d031a149c08c83fe805300cc00c805102e600a431b817902ee099c04b403382e61234014801d0802099c01982eb0146271a0b9c17302964acc246801d08f60a7c2974179891a071421c41778f0200ca0b9c14b0c6e019c5a4417180ce0632016c02d005213ca016c30f003a1234016406782fa028a014cee1003a00a41e5876f00ce07ac0b7c1f5003100a6770801d091a00a200ec48d0039047e7f38f8b1f063fcc01e81d8805b00b408f41098cfa04220b5c67d28d103be33e80ee800f19f400341678cfa20620b0c67d08c905762b4811e82b319f422841558cfa0e9a0a8c4db023d050e180811e814f19f4053406f8cfa01ba0a0c67d045904f6388811e826b19f432c41318cfa04f2096c67d11d904ae2cb811e822f19f42af41158bfe047a083c16f023d041633e8962820719f465a40fd8cfa478a076c67d12bd03ae33e840c81d319f4aab40e78cfa1912071c65d023d03769d8811e81a7515c08f40d18cfa44a2067c67d151d02e633e8a7a816b19f413f40b38cfa21b204fc67d2539023e35f811e811b1aec08f408b8d6a047a036c6a9023d0186334811e809b199c08f404b8cca047a019c67d006500be33e87a2804b0094811402b88f60122012cf5d20d22034820401d80260074012955b03ba0282012c0130872007405a808b06ea063405181b30f4a009464a8cbd00560232012c08b013e007421c818d00c20554051817b036600bc1cc8387002602d417584c3004a07a41f786d7109100960458375004a027c00e8439009a06340308155014605ec0d980b3005e0e641c3839b03ba07dc0ff8108805f004c1ba811f078600bc09a81ab03ba0844025818503fe01b2025c385072e163402584c280db19fc2b99069225a1ab4788402f802602d41ba80ce803b027c0178439011600740f580b9031a028c0d9808f01a201b2047c37500260f0c1cd87a520363b64801901f011e15dc88640b981160dd4017801d0f4a3e0a04fc01301a610e404583750a4e004c0c6806102aa028c0bd81b303e20bac105809f02fe02d401981350736035a05ac24f0c25027e770809e805f00bc0c680dd033e06bc017819f003a02e2017c19f0872022c01780b503d500be31b8439014606cc0bd814b0a72067c00e808b0a4e00bc04fc3e103a6027c068c2eb04d100be21c80a3033e07c40bf401d8872022c22b837500263b84313829b092200bc3d182eb0039027e09a8399070e027c06840dd8026034eaad81d3014102fe88590ed0546416205cc18d002602e40f38fe68173022c1e18436816b067c14d83c30a72052c05182eb086e09a40098df921da41641f782a910921b6c8594025832e066c1ab8025033a022c00983c303ce000c2c988e5055210dc859409f992a32f4046c0e11b19022e13985270026022c1b583b7080a180c046809f016a007c71340b58116027c293808d0046058c1b5841f016a118424940b583fa028204fc08b0a4e004c1b583b701d21012046c5270026022c1b583b7080a3b840c6814b1692028c0be808d04d21dec3c0873a811b06340a58b49014605f4293801301160dac1db8405078604d40ee81d300da01fc7198e7304c63aa2045c0130bba556c0c680130bba023447f817f2ab61eb4051817d05d609cc09a879f049e2a62034c8552aba24fa033c051133500a60148400809716c42ec402d8f261774014c05102fd009e13992728033003447f811f0096114c226845500320cec56f40198026003447f811f0096114c2268455004e00a40168067051211448fb891f01a6036c4ca81d707fa00642b281df17b60afc8af40678026003447f811f0096114c220845507be2baa016c00d11fe009c0fe8013005a01a40c3402d801a009c0fe804b03e623fc033818d005a036c0bb8b490511019e00688ff004e07f4034404b801a009c0fe88ff009e019c0258069a2520502025c013001a009c0f981fd0096013c47f811f00fa077c0c680a300d1019e006802703e607f447f811f002616442c5807c809f003401381f303fa004c039404b802600ea013c013004e027400688ff023e004c0454027801a23fc08f8013011600a4027808100a2004c00680290096013c47f8c7b002e006c26781f105d6019c01380330123407481e8f57101a4182033c11f0026014418e81eb00661234043404f8096003447f801300ce013c0488221013e0bac01d85390b16004c0bd85d90f46381c8cc409f802602760c6803a8123004c02780670b1600a400688ff0336072c0e481f103a2133c0c683371fde22dc3d1404f809e019c2c58029001a23fc08f801300a2114c226844108aa060c5e7845f091a100c3d581eb0b4a00bc0f880a2809f003447f811f0026022c025800d03a6077c009804e80cf012c00688ff0026019c0ef81d3013a013e02f8b0b12ea013c2038091011e3b1a04ec11f0117114c220845503062baa033c00d11fe047c033808b088202fa045c00d0096004c47f811f00be0f9c18e80df119200ec0e882210f460bac0c640678052004c2148427030625942558367077e0d2c05a85590b2a15ba027cf2d01be3b6a025c00d03f2004c47f811f0096114c0c181ef03ee00a40278067037606641928389016602c42b191f680cf00340f7802900a216440f580b10711013e6358013023e11542208289120a073424682c501c5) (q (ReplayFast.packedGroup 6 0x31d411783130182036c06c818d092a05e408e81988113007400880210107023411e802680f709cc02f4059802224fa026c04d033a14a412a80111076209c9f8865510a9013608385490e7e08ec00e82550022068c48a883b10a6209c49f892708d2146445d4011809a0634008852904aa016414f807b0592259c32a407b802201340c68059053e14a4083807b04461f2432a407b803a0164148807b018201340c6814b002214a4033816901520a7c17e88410faa03dc1b6865480f701340c68059256a0a7a02cc30f0022041c3e48529009a063432a801d0022245412a846900b22be45808cfb161d016600e8011122a09540e082c51a8e24044488d8501110136187801d0022181c135899304aa041c3e48059022615b402640598022181c4c9928d003a052c0a6801104aa013602682bd0362105c89990091465013600e8011020e1f24135856d1bc1004600e8059002201345fe82bf0296025458186eb1461013600e801100b20134291818d057e062c04a8b03161a4b444488655053e11a416287b480b30164008807b052202147ec81570366020c5fc818d01ca258435940e59fb2055c0d98bf9031a0394421923d126e255435940e59fb2055c0d9818d05f202c4161846110ed01ee008808500b23f640ab81b301062fe40c6804d13aa1aca02cc01d00220134291805925861b7c03d8299161a2c042698cb080f7004402c879f010a3ef40c6807b05d642f4162846880f72fe46828a6d17121db202cc0110f3e148c14f80590cc6063202cc29f0f3e01341d180d2809b046c0084049802631d41fe8d68802301240088b0c80930044580936b08d22fe40089435160224dc44691ab12ba0c3c41892390c0628bc3598b8905ad004600881bd0272012423489371122221c44688250532136409194b704660d92024c1ab002300740de813909b2004402489f717b6300c4fc8b63183a11ac93481c32ade3334a098c33120601fc03c80f101ca15d42d194b310e6519432792f2809300740de8011082e01249e78b6e80930074024844b00f606f4008944d09b2105c29f8891110e1cac0da8575009a2f4c608404d89b214fc448925b110a01e444c8845111a14b423582ab037e0eb4a594049803a105c00893cf15cd004600e8ae5003a136458184170a7e2244443888f10ce223443791ab037a04e414c844b002206340dd8163015201248c2804d16b6290c23e88cf093e1caa026c299037a06ec4488887111a46ac8b1847d19a229e2024c44b00f6063401d806300b10046581844b00f604e42ab801100920164026815d00c6265407181830a1200ec0be88b70f220544256805680f7007426c84170a7e224444381bd053206bc99982b480932c0c0de8011053201ec14f804880f7007426c84170a7e2244443888d104a06f414c807b038a2d6c091870d0fd235448b185750d9a0b1413241c5803a0eb426c84170a7e2264422888d0a5a06f42358469037f209414c81230e1a0b14a938c9e80b3007426c84170a7e224492d8887111e1744446852d037a2fb45a9846b11c252dc6a882ab00b222120dec1bd1606007409c81bf037a155c20b93cf0b422c420dfc01d037a23a420b801d09b223a429f888d235648e451841bd837e06f4373921b09b20afc6588a2a837f06ac30d81390aae0a64ace85a115f906ae00e8b2300220a6426c81ab15ea1b9c08782bf0e6e313ca808773050e01fc47788f711f2127c38585c110de211c422847f05fe0cac2bb80e50de6172c03188a710960ccc9f38aea83570a647558af482730a6426c810b027206ac75581bf01460b0c174959d062e30120dfc2991d5606f690d8a28835700740858299035623a420b84e9146106ae0d58139821604e4581801d082e42ec23441bb803a23a420b90bb09d2290a09cc01d02160a64755813905de486c4158a3c8273042c14c8eab09b2028c16182bf062e1f8c5aa4011853201dc008810b027206dc92d883f037606f47558b1716a906f600e80770532004408581390fbe485c0db8ec901460bac6c28c1c8377007403b82990022042c09c87df242e06dc0dd8ec901460b0c1749303183906ee14c810b0272496c41f81bb01460b0c9144011837e06f403b8c4f0532567457e801115ea0d9423441bf837e2c0a008ca6d2b0600420e1c29916c6048c442870d1b760b144cc87de837f007426c84170a7e224403b925b110a223490b81bd0aae36142348bf9162229b411b8011802231620dec01d00ee0a640de8ec9082e3afc51841bd80ee0a6490d81bd126e2244443925b1016128c9ff8a28837b007403b8c4f05dd06ee00e81b71d560bba0dbc01d04e106d614c910911be1ca20d9c15f0c4506be03f925b06f2151c390813883570b9405141a78a52188a0cfc08118d619243d94199803a0d1444c87d701e603e405482230141061639b8cb10fe2131c471417f87e61d4a088c01d0a2e145443a408f818e023c0098273022105e6035880482e72424005891880d7007448f80090f6d010e294837d0ec500ce03487708023004402180412476034c035402d803a0c3c0508145124e20ec3b8915109a2223c18290d71216214c1178b8903ae2ff2014c27301020d8c1cf401d8052123400e802d0a4e0634019811907fe01440b9898f286618040fa807282e70064028848d03fe082c58a40338032) (ReplayFast.packedGroup 6 0x4ce447a89530886018a013c01d000a004449288750242095449692bd1245008600880270ee100561fe8d1a800b0044002877100b200548ae8891110e001423c808308d2003436f864100960cc42218021111e475c18f88c1021e0434446851308d614b400887370e9e0f1c1ea8839029200b453680c1028e01e409b883b12821e9c9ff8729114a1c2c2e5402d80b2004400686df002a11e48ae888f0096061423587370a5a2234289864123ae1d3c1e38839054a0f54002808308d22fe4460810b0aae052c3cf82e509324d3c0d98efe80430164225804a800b007400a805900220954002891d08960082002c01d000a12ac008802d085a04ac24d402d802a11e400284dd002220ec0a58059001a1b7c460810b0a5205a405880a9034e0954008882700b2003436f915d1122221c44c87d7111a1904460851308d6134c296852b0e1204dc099872701e621f42bb80c100ba133ca5982c3081e50fa002c059001a1b7c00a86f704aa1904195802d00420014221804a8043016400686df1182042c008881f12762754148852a800b007402c800d0dbe0054320832b0dee052c460810b0a5205a4058928d0dfa069c08385390042017c030806d09620d841b18005008619ec05280c700ca268a036c539002a052c02c800d0dbe069c294864106561bdc010805f00c21bf408383a518d601c425985050ec601b40cf81cb05e901c60a58059001a1b7c00a81a71182042c29481690162190419586f7005a02a48ae88990fae01dc07d822301024a3437e81070a72138c07f80d70eaa0fc4632400589620d841be800480c3016400686df0c820cac01486f280bf095402c801522ba224400885c11076221c02c84d3001a1b7c00880870e4d012e00e8011124d008603189950042050a016c01d00b20044216823d0936112c4ca8143123a00860718020802b00440258853003a0164008849b25a222643eb800d010a046c38086f90dfe02a408880b117120184024807101f6088c00e80a90022016408880710a4611c424d92d111321f5c0a5853910521d9c016805f03b609cc04084cf07fa1ecc68d80ff013245c400a4071803a0164008849b25a2223c433807f07fa249c48583d91a35012600e804880c30074008849b00a235a41fe807f04e631d4183404b803a00444938059001a1b7c00891511122221c025808511c6458c97588e6809700740068011009601dc03f8063132a038c0308d8b090e1be402b893d0041018600883a107fa214a025c0a900b2454444c87d708961454269800d002203cc07d80c1044602c45c4804b020e095437f87c911c623d426787090586520a025c059089602a48a888990fae03ec07980c1171202c41118891110e223490b888f001a1b7c008804b0a82180c3e484cf05864bb41f992eb0f3e035c4bb85c10fce1cb4499404b801a1b7c00888951b764bac498402b803a4f92013c6ff001b004449f802b00220444006807f004e148c0388e3f168a0b7a013c08900560034013801109a6044429f889100960a4412c810b00c1012e00e807f002208f40254089803a00ac006802700fe004411e811100a235fc038804ba29e012c16f4071804e11ea030c01d00fe496c269801109ae04ec025c123124e0cb44734027803a012c006807f002208f4013827318ea4bac0c68071027a1bc2025c01d001a01fc008823d09a600ac088853f11321f5c06e80d3005a29b40c6877104e604f2016c0c101e602a419b81712475003600e80110056012c016849b08960574284800d0f8a2482016c00d08d20c3c0258061005a0bac650802b0b4100b6006804b09a6004401581110a7e22348d5818d0076018c01680dd10064ce4483402d831a00ec01580110116031c03687c9005a2152026c0110fee4ce446c400d84b6012c00682eb0146013400e802b26ba020e2698011022214fc44888870ee220ec8b98852809b0a7c12c400d89a6004401581110a7e22348d5936f0096018418784d3002200ac088853f1122221c3fb800d100e45cc6bf88008097013426980110056044429f888f111a485c2ad8083009624cc473801d0e6a0044490852d0fba25dc8c582a50fe5012e01584d30022044429f888d242e49a4008804b11e9020e008881524d224c2026c55b009a0634008802b0f3e255c7fe404d809a156c008802b02220044041883a810f1c244134083803a004497584d30a7e223c29688271216214c49387350fe64bd41d682a50e610136015804c80e300ac008881509a6044429f888d23564c443fb404d80221dc2025c0110056205426981110a7e224444391730fcd00860a88021060500ae00e81070a921cfc3af852900220c3c3e4802b0622012c041815080970074187804d020e1d7c008807107e601b424d802700961bcc275811504ae533c0ad80ae80970074083830f0f92152439f852900560c44043804a80e3041c18787c90a921cfc294802b06220064025c5c50b3500ae00e830f020e0ec43af928704aa004402580190112174c0468361005601dc1d28827127e13141fe8635082e347c234402b820e4a1c1d8830f00961d7c04485d3011a0064026854909fe1414294802b0732151491f8071010205a412b81d518c901c6025801102162a84038871d08f606dc49f402b86c20e9431a829f0055023600e842d020e0c3c3e4801100fe)))) (q (q (ReplayFast.packedGroup 6 0x1d24006851d00da368444791d70e9e556403687491ff2035cabc40158066147402e802b1b42223c8eb874900da1cdc04a874f0dce1b7c006814b002a214a019c51d00ba00ac6d0888f23ae009403687490e6e02543a786df0822148c08d80bc805700ac0728806805701743a4800d0a3a01b40a59151111a223c90b91d70e6e023404a874f0dbe005447180291232049c06482e30fce0a94175911280534bac97687dd24d21f9a012c749004a1cdc00b800d0a3a00ac01984790dce1edc02e93d7111e00a4208814518ce48843f087dd0fce00fe647891880670a443a48017001a0094019803f12ae00aa01fc51d00da0a44ab1852302360ff402f803f02f2052c00a403f9b42022444840338f6e238cab18d7f07fa0cac16f402b8e6e1474036874f11ee48f449f805d25524f5c6d084c52ac6238a00ac11b002a031c89c402980b20a7c0a5800d002e2fe495981a505ca035409384610cf644f40428956804b021c14882bf140e025200dd4ab02520ff200bc0170b12047404c80e907fa00646b440158252004c00a40178482092c1268017001a0a7c0d1801b02c60e8c0548029016607442e3810103fe07f409880248053003400d810d191a4d447d880870c0e1dc40328855127e00cc1ae87c501b2254a00dc18d0296006c053815f021a195200dc2e5256607cc08040178036005c12080290f3e1c6c14f4029853e092c00d801704ee040438e82790da212f41398461005200ac1cf8127007e07d40e881f30b4e10aa01fc02b016a118405385452b06026c04084cf00a6063408f4029943a35a404285230606034c0e885fb0bea05d200dc29f001a55c405a84dd0732061c0c68011226a44e403c909707664ad200bccad008a00fc125829f2b06217c0408c6b048212c42388503002e006c14780b5005600a404b80ee808b01141268234808b092c14f885f049a01140b180a71ad202d41d992b5031901a62c78068806b004c0e980e1028e00d4103902c806b00d44b641478026038458e81d31dd9038658e80e11e02063c3fa91eb185e081c76e4143a5da1e7a0a0c647009504fe0a58011014605a40548b890162186407b413d858a048412d8011027a4bb4175812705260a7c862413d810e04f414a9175160904f6043868b183501260a580a30af205a2011c0230242012209dc127007504e639e81358266063401d9451024d04ce39e8529025e052c0788a6d05d203cc106812d134100060bb8000826310540004093863a000203ec07d0001007600e809282130424000412d803a05ac00040ef80020074077412b803a123a003c001003a001a094c01d02ce0002093c001003a0582090c13f000104760aa8000822f007415c40a7800200740534115887a0002037c06f0001044e00e81410001044609a8000821f000400e8130821b000400e812c820f0074a8d4105803a0bba081c117000103fe00e82bc81fb007476440fb803a0792079c01d1a4503c6082800081db357c00040eb82060002074c0fd0001039e076800081cb353c00040c981920002071c0eb0001037600e80e90001029600e80a481b3443c00040d78002007407340d181a20002069c01d1045033e000801d019d02e600e80b90001031e00e900a816b007405a8000816700740598000817b007496140af9aba000204fcc9d0001026604f8000812b0aec000408f8002007468c408d9b7e0002045c629000102261bb8000810f089400040838c16000203cc68d000101c6341800080db18340004069803a48240004065803a249a031c68f00010186219800080bf1114000405d8892000202cc44d0001013622a800080971a540004049803a2b7a021c697000100be34c8000804700740118043168e2d2c01791331475010e000801d02c2010c024804b22662892025c001003a08946ed8a648093007400092eb02c1010e00e801117b21bac9758a68805b00b40004023803a000411280110076008c573818d005e0ba405e80a300862f640948be480870074000818d14da0ba40828225053213640218bdb09e6049c106877c8087000400e818d05d2028c05e812915bd00be00e8001044a2d344bf8b4716960a6454f82c3005b028c094402380020894ab7801d15c50046000801d0046004415692ed0319009e00e84a7095e06340a58d228047000400e844d08aa247c11288792ade2f62010c02f00010046000842d030e00bc000801d089a1154216891f044a05641568187001a113c532801d17b2247c374814509922d1a006c4f30001001600095630dfe13ca000c01d002200140c68027010a0034216823d061e0002006c027000a063400686df00b200842698bfd029a142c28b9475111e475c39b874f0c06181c291802300760124031808f0f9205fa013c01d00b2134c00686df004232c40088005004e20044928443031a112c01d806312120eb4a3a888f0a5a1cdc39882a500d1009e02c84d3004251d444691ab000a0634008955d028a4ce439b82c32a12181c06080c3004e053c48b8bf907e60c3c3044027801a1b7c02c80210a2e134ca3a888f23ae1d3c2968641193615f42f383c707690086002818d00b2003436f8011004e45442258021111a00ec8d5802d116a110c031804c805b0014008885504aa01640139151111a46ac002818d089600ec0108515001a1b7c00892210d0a) (q (ReplayFast.packedGroup 6 0x138a017c1a317120344359829e8007001400192eb053d000e011800b002a00e4016802f00020e347808c95072e001476b8003132a10b429a8ef505e23bfc0bd84c328721c140758ed919fa14642668299001e520c6124039a5da0012018c04702b61382017c023006202a4000838d0736265401680391e9e0f5401782108073036c002400f801600540118c190532003a018c023015200041c6839b132a030406f802d10e200be02a80dc805b050c002c00d000210b41cd838d000a00b42e0818d0142397c06f802300160054043803107aa00bc46288cb235648f48a88a15150100c67a781f303fa02fa016c00500570034013c18d1dad001600a80fd0046002c4ca80010b82021c05484970a7a1454a458893118e022c013888f10ce0eac8ab8031063e10b4017800503a2079c088818d1a0200ac7cf4027802a28c2002c00500020e6c006818d191900160058023002a02a40008087085a030407b84970f9e144454040018052036c0008b890016008c01680370306000402c8087000a425c7ab8f770ed6077c0e8901d2272418401c942303f640f2002c14b006e153c27b802d02ca142428181830002265401d80f3004e00141158116807700dc0738182805b008c000805900590006005802300b200a40008087212e00dc01d81830a9e16940ff80a28077036c0144001805200dc000818306b600ec0338118800300a401b80010a9e169407380a2800300ec051806711b6000201dc14b02d214a4006402d82b600ea015c00b032614cc0a282b10056215c06280c30fd631448e4880f024a1eba015c00b0a66051450a82b126d1005600a80228053008c02c809c804b008c02e85150af1002e012883b005a24fc005802a804b008c014893f007e008441d805d09a252fc44691ab005a002c0128995028a05b4342950905860304022806f0092015c2fd917e80af066c39e86790dfa22da024c26b019606b4123849502c605345c48190808b008c014802d107624fc005805d004a1a14161803f00421cf42eb85ed0092032c0ce80448093066c022c679116d00fe011883b127e017426894bf111e00b40058515028a14cc342803b1fb2340415382a30026215c7cf8fe707920f1c76b8b1d1ff100a6011883b005a00240118029005a005401f89308053008c0128029002a00346478814806f01fc01b402d90aa00949768029104d009649f8023024e01640228029009200943f3802112660a5c0164049804600540068229005b0a7c86840258046009417580a300924544447886702960eb428a8059008a14a40b480a9171202c49f583dd0656180c146866100de015c49d802d099e01c432d405780461b7c8a8888f10ce14541d6805905d6028c0a5852902d202a41ee8891110e015c497802d00f201c40ca872680af008c36f8c62804b008c0248045004a454444688552ab213d49af4025804a008a024c023024e0164024817300750126011801511b20114483891900920b0c02c85151b422244443888d104a1c34091829722c60994166884e8093008c0a580590a2a36844488887111e219c014890d0e7a14a429b8943014605a40248d9501522e240588079099e361c1ee83ab12f1011601180150052011402b890d11b2241402e813302e5015e011805700c2011400a805f034200341748a6d01e2049c106807280bf011402b802300c204cc0c640578046011400a80290a0e207c3268814808b008c022806b00ba04ea022c023002a4d443fb891b00521ba43f7403fa802008a01bc02300b201ea014c02300b200a449f8515248e11a2014c029031a052c95a81a5018224fc08a890a8067015c00983a4805300a401980230052005445f8515006e22ec4984037a6a2008c014801502f232ac3fb40338046005444a402b8046017c094803a8053008c135802902f224d43db814b11b60a2c5c482c303020304227809f120900a6011802b286a1da4010826b0a52145402e94bf111a223c90b8867006602a45c485310076049c01b814b02ca028c16182db005100de01192690a2a488439c88071236200c98e864717f21d4a019c0230ed201740159435297e223c2e8851511b625cc0b1862d2442042c36f943d1001009602c813a80470194012802280571da4081402580ca0afc3a48110801f0054012802b001e403401990cb002600448684033a8c200ac0228ef51b6636dc86183d3006e0f242c288d7007e088c0e980332099003e861800f209a0aa48548245048602ea01fd075006e00fc8614045a18613940ef87bf201a41d4865803d007f021c41a402ba8c214a46d98db72186195c86c803f0ec6069c04190750e66041c865908107a20f1c3b581d1201a413401e82a3055e00ac46b4025802a009401f907521b2020c6d98db7218601648688013219642041e883c70ed60744806904d007a235c019c2a3006500fe86c807900c601c486a90d121b604a4096839b02a5009600a8025201a36cc6db90c300b243440098129219600f40c7858511ae1ff4043835120ea0cd405981d3087e146477a904d05860f24019c2b1055e00ae43182fc804b17140ee808f01ae02ba00ac749004a00ac00a800d057e430a00ac033002a2c02019c299005724fc00ac0e5002a01743a4800d0a3a00ac8a89221111a1f9c8d5936f0fba1c6c441803e80571cdc00a805d004a) (ReplayFast.packedGroup 5 0x7e00a800100061644047804e802b00040938003000a003c80e90f71c1238141119125002a180c0ef81d31e1241840248041008a0ac41578839031e23143fa8c3500950056000812700060014007901d224a00f487b8e091c0a088c89c805d00a6011c01781d120c2063c3fa91eb23be1df415882af10721f3c462801500ee07dc07a94232079005611186f30b8207dc02193932079003e3b580cf00a20172002c001000600cc093800d212d000e026802d00290006000800f0006009c976826880070004009800f029600140018995003e0034012806101b608bc0f881f703fe10ac0f581190b4a065c0d4817b0f0a04241cc8074803f003c06d8995001e052c0c4812f000a028c2d2842b0002004c17080250046007c0fa803b05460a7c826400b827a002a032c1210015018eab7800a804713bc0114061990e008a02fcc4b001501764c3802280b74d8c00540098012008a02cd1b10015015e6f2802280ab46a4005405387aa008a024c0ab0045011e1e38022808b0f24011404187a6008a01fc519004500ee178800a80730a6400540358526002a019c087001500c6162800a805f0f44011402d80c2008a00ac01517e500ae17e800a804f003c06d899500aa01a401281dd01724bac16a40258016008c00780db0002004c0b680050006021c4ca84091dda1c8c84e8f3b015602b402a811300d2043c8529007114200d43fa842b0f96169406680a300b6080c816401f8046447c77f83d52215003e005800f0f3e021c0128023002a002c0138603000a003c3cf800303ba063476b81631fe63e0c056802b003e28c40fe82c71fc500ae020808118d6014c0ec8f8a804f0004002800f0f3e009c0c68ff8804f008c013801307aa06347f3400f8016008c00a8001132a000c002800f0056004c043842d001a03f48a8889911261f5c46380f9018206340118001085a04647f3842b07aa0502015c07701be00cc00684ad031a0cdc794812d0f11003e0158005800a003c006800b010e00960c68fb0801f0014975800b001a021c14f847b20e900160028015001628c407e9133161900160058023002a02a404380050a7a2c0a002c003132a01dc01984af000a4b84011801500160a4404382c305fa210c91e9151160500160058023000200340548003010e00b4262838b07fa3764058876b000a003c8a88025092e223c44c82c301821744422803105fa00bc09b8f78805f003401781371ecd00be0058015004604dc7ba829919fa1734a1e402d800626540198077000b002c011800d0152021c29e800e80070014016800300020e5c017899525da4bac5c480b101c6034423d94cb1b6a))) (q (ReplayFast.packedGroup 3 0x2d844c2816502d200e426c92ed04ba2e24058813f169e049c240848b099e1f3c3e9847712f203044378887000e06e40528d110e5e170403e4003801a000c5b08009147d000e0188002801b00040088138800b0b9c161800316c20b0c001800905d628fa001c033006a00ac41e883f10ce221c92d800322c600d409180330016016453f40038002004436f800b00520634009801b286a041402d803f08fa042c02b4001800204a401b4001801a007c00a80050002049c00780030046148c19f8019012e05bc7f7805503d6055c0ad80170039008e093802302de07ac09581fb0125008e093816f03d604ac04982010121) (q (ReplayFast.packedGroup 2 0x11a4000c007000a04bc17280010066052c2949291014603040b480a901d9001e01980031602018c5824005800214a40c68033000600847d880b7000a3f249a3824d0aa6195a002c001000600e408180fe8007000439e8011026a000c032846880070004294803300221cf429b8005001a000c0a5800b0146) (ReplayFast.packedGroup 1 0x200cc002800300c61ce402f8b6080070014000800301f6002c5b2400580ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39394 : (runProg 6 (evenMask 217) (s39394,get4 s39394 0) p39394).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4597 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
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
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [40] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [40] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [15, 27] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6567 := (m.poolC false [27, 63] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6637 := (m.poolC false [33, 53] [40] 0 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6693 := (m.poolC false [53, 57] [40] 0 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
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
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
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
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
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
  intro h8 h12 h16 h20 h22 h29 h64 h76 h78 h84 h87 h90 h94 h112 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u93 := (R u29 Z1466 29)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s39394 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3498,(R Z7410 u64 64),(R u1 Z3 1)⟩,⟨(R u87 Z1184 87),(R Z4712 u124 124),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1992,(R (R Z5854 u112 112) u124 124),Z1992,Z1992⟩,⟨Z2731,Z6664,Z2731,Z2731⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3733,(R Z7658 u94 94),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1401,(R Z5305 u112 112),Z1401,Z1401⟩,⟨Z2177,Z6074,Z2177,Z2177⟩,⟨Z2843,Z6833,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z434 65),Z3883,(R Z7792 u94 94),(R u65 Z434 65)⟩,⟨Z1657,(R (R (R (R Z5409 u20 20) u84 84) u112 112) u124 124),Z1657,Z1657⟩,⟨(R u109 Z2321 109),(R (R Z6289 u16 16) u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u90 Z2992 90),(R Z7021 u64 64),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z772,Z4484,Z772,Z772⟩,⟨Z1866,Z5770,Z1866,Z1866⟩,⟨(R u49 Z2530 49),Z6476,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3246,(R Z7301 u16 16),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3557,(R Z7485 u64 64),(R u65 Z29 65)⟩,⟨(R u87 Z1200 87),(R (R Z5198 u20 20) u84 84),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2038,(R Z5870 u124 124),Z2038,Z2038⟩,⟨Z2768,(R Z6700 u64 64),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z232 65),Z3773,(R Z7684 u64 64),(R u65 Z232 65)⟩,⟨(R u29 Z1467 29),(R (R (R (R Z5324 u20 20) u22 22) u84 84) u124 124),(R u29 Z1467 29),(R u29 Z1467 29)⟩,⟨(R u43 Z2223 43),Z6118,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2870,(R (R Z6855 u64 64) u94 94),Z2870,Z2870⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),Z4220,(R Z7816 u64 64),(R u43 (R u12 Z519 12) 43)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5486 u22 22),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u109 Z2361 109),(R Z6348 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3056,(R Z7061 u16 16),Z3056,Z3056⟩⟩,⟨⟨(R (R (R Z904 u20 20) u22 22) u26 26),Z4576,(R (R (R Z904 u20 20) u22 22) u26 26),(R (R (R Z904 u20 20) u22 22) u26 26)⟩,⟨Z1885,(R Z5787 u124 124),Z1885,Z1885⟩,⟨(R u49 Z2577 49),Z6524,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨(R Z3314 u112 112),(R Z7332 u16 16),(R Z3314 u112 112),(R Z3314 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3617,(R Z7565 u64 64),(R u65 Z63 65)⟩,⟨(R u90 Z1337 90),(R Z5255 u124 124),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u8 Z2059 8),Z5992,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2784,(R Z6747 u64 64),Z2784,Z2784⟩⟩,⟨⟨Z300,Z3823,(R Z7737 u94 94),Z300⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R Z5376 u20 20) u84 84),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u107 Z2240 107),Z6182,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2886,Z6891,Z2886,Z2886⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R (R Z4273 u20 20) u84 84),(R Z7845 u64 64),(R (R u12 Z591 12) u16 16)⟩,⟨Z1772,(R Z5677 u124 124),Z1772,Z1772⟩,⟨(R (R Z2460 u16 16) u64 64),Z6394,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u109 Z3139 109),Z7131,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z982,Z4616,Z982,Z982⟩,⟨Z1939,Z5806,Z1939,Z1939⟩,⟨Z2628,(R Z6578 u94 94),Z2628,Z2628⟩,⟨Z3372,(R Z7356 u16 16),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3656,(R Z7622 u64 64),(R u1 Z104 1)⟩,⟨Z1371,(R Z5282 u124 124),Z1371,Z1371⟩,⟨(R (R Z2097 u72 72) u112 112),Z6036,(R (R Z2097 u72 72) u112 112),(R (R Z2097 u72 72) u112 112)⟩,⟨Z2818,Z6783,Z2818,Z2818⟩⟩,⟨⟨(R u8 Z356 8),Z3860,(R Z7772 u94 94),(R u8 Z356 8)⟩,⟨(R u87 Z1607 87),(R (R Z5393 u20 20) u84 84),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 Z2300 45),(R Z6242 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2947,Z6971,Z2947,Z2947⟩⟩,⟨⟨(R u78 Z715 78),(R (R Z4306 u20 20) u84 84),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u107 Z1818 107),(R (R Z5699 u112 112) u124 124),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2514 113),Z6436,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3207 u94 94),(R Z7182 u16 16),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z1140,(R Z4676 u112 112),Z1140,Z1140⟩,⟨Z1972,Z5833,Z1972,Z1972⟩,⟨(R (R Z2680 u84 84) u124 124),Z6612,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩,⟨Z3433,(R Z7375 u16 16),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3506,(R Z7443 u64 64),(R u1 Z12 1)⟩,⟨(R u87 Z1188 87),Z4716,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1996,Z5858,Z1996,Z1996⟩,⟨Z2745,(R Z6671 u64 64),Z2745,Z2745⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3739,Z7663,(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1409,Z5309,Z1409,Z1409⟩,⟨Z2196,Z6084,Z2196,Z2196⟩,⟨Z2850,Z6841,Z2850,Z2850⟩⟩,⟨⟨Z455,(R Z3962 u124 124),Z7798,Z455⟩,⟨Z1661,(R (R Z5413 u20 20) u84 84),Z1661,Z1661⟩,⟨(R u109 Z2325 109),Z6300,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u43 Z3005 43),(R Z7026 u64 64),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z776,Z4498,Z776,Z776⟩,⟨Z1873,(R Z5774 u112 112),Z1873,Z1873⟩,⟨(R u113 Z2550 113),Z6486,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3258,(R Z7314 u16 16),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z35,Z3575,(R Z7500 u64 64),Z35⟩,⟨(R u87 Z1229 87),(R (R Z5202 u20 20) u84 84),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2047,Z5956,Z2047,Z2047⟩,⟨Z2772,Z6719,Z2772,Z2772⟩⟩,⟨⟨Z247,Z3795,(R Z7696 u64 64),Z247⟩,⟨(R u29 Z1471 29),(R (R Z5354 u20 20) u84 84),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u107 Z2227 107),(R Z6134 u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2874,(R Z6868 u64 64),Z2874,Z2874⟩⟩,⟨⟨(R u107 Z551 107),Z4237,Z7828,(R u107 Z551 107)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5664,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6358,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R Z3074 u64 64),(R (R Z7067 u16 16) u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u90 Z926 90),Z4586,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1889,Z5792,Z1889,Z1889⟩,⟨(R u49 Z2588 49),Z6540,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3318,(R Z7337 u16 16),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3632,(R Z7587 u64 64),(R u65 Z67 65)⟩,⟨(R u90 Z1347 90),Z5270,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2063,Z6005,Z2063,Z2063⟩,⟨Z2790,(R Z6765 u16 16),Z2790,Z2790⟩⟩,⟨⟨Z315,Z3830,(R Z7747 u64 64),Z315⟩,⟨(R u29 Z1576 29),(R (R Z5380 u20 20) u84 84),(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u43 Z2244 43),Z6188,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2891,Z6898,Z2891,Z2891⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4280 u20 20) u84 84),(R Z7851 u64 64),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1778,Z5683,Z1778,Z1778⟩,⟨(R u49 Z2496 49),Z6410,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3158,(R (R Z7144 u64 64) u94 94),Z3158,Z3158⟩⟩,⟨⟨(R u87 Z1071 87),Z4628,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1950,Z5812,Z1950,Z1950⟩,⟨(R Z2650 u20 20),(R Z6586 u94 94),(R Z2650 u20 20),(R Z2650 u20 20)⟩,⟨Z3380,(R (R Z7361 u16 16) u64 64),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3674,(R Z7631 u64 64),(R u65 Z118 65)⟩,⟨Z1385,(R Z5289 u124 124),Z1385,Z1385⟩,⟨(R (R Z2101 u72 72) u112 112),Z6050,(R (R Z2101 u72 72) u112 112),(R (R Z2101 u72 72) u112 112)⟩,⟨(R u87 Z2822 87),Z6796,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u8 Z363 8),Z3864,(R Z7777 u94 94),(R u8 Z363 8)⟩,⟨Z1617,(R (R Z5397 u20 20) u84 84),Z1617,Z1617⟩,⟨(R u45 Z2308 45),(R Z6255 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z2960,Z6976,Z2960,Z2960⟩⟩,⟨⟨(R (R u78 Z722 78) u94 94),(R (R Z4312 u20 20) u84 84),(R (R u78 Z722 78) u94 94),(R (R u78 Z722 78) u94 94)⟩,⟨(R u107 Z1830 107),Z5704,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2518 113),Z6444,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3211,(R Z7229 u94 94),Z3211,Z3211⟩⟩,⟨⟨(R Z1145 u94 94),(R Z4684 u124 124),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1980,(R Z5838 u112 112),Z1980,Z1980⟩,⟨(R u49 Z2688 49),(R Z6628 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3460,(R Z7383 u16 16),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3522,(R Z7457 u94 94),(R u65 Z21 65)⟩,⟨(R u87 Z1192 87),(R Z4722 u124 124),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2017,Z5862,Z2017,Z2017⟩,⟨(R Z2756 u22 22),Z6680,(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u1 Z206 1),Z3760,Z7673,(R u1 Z206 1)⟩,⟨Z1413,(R (R (R Z5315 u20 20) u22 22) u84 84),Z1413,Z1413⟩,⟨Z2204,Z6094,Z2204,Z2204⟩,⟨Z2859,Z6845,Z2859,Z2859⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R Z4191 u20 20) u84 84),Z7805,(R (R Z484 u14 14) u26 26)⟩,⟨Z1671,(R (R Z5417 u20 20) u84 84),Z1671,Z1671⟩,⟨Z2329,Z6320,Z2329,Z2329⟩,⟨(R u43 Z3016 43),(R Z7035 u64 64),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4512,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1877,(R Z5779 u112 112),Z1877,Z1877⟩,⟨(R u113 Z2554 113),Z6494,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3263,(R (R Z7323 u16 16) u94 94),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3598,(R Z7534 u94 94),(R u1 Z39 1)⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R Z5206 u20 20) u84 84),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2051,Z5976,Z2051,Z2051⟩,⟨Z2776,Z6725,Z2776,Z2776⟩⟩,⟨⟨(R u78 Z281 78),Z3811,(R Z7711 u64 64),(R u78 Z281 78)⟩,⟨(R u29 Z1475 29),(R (R (R Z5358 u20 20) u84 84) u112 112),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u107 Z2232 107),Z6144,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2878,Z6872,Z2878,Z2878⟩⟩,⟨⟨(R u107 Z558 107),Z4246,Z7833,(R u107 Z558 107)⟩,⟨Z1748,(R Z5669 u124 124),Z1748,Z1748⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6374,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3078 u64 64),(R Z7106 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R (R Z957 u20 20) u23 23),Z4594,(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨(R u45 Z1899 45),(R Z5797 u112 112),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2603 113),Z6562,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3322,(R (R Z7342 u16 16) u64 64),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3639,(R Z7601 u94 94),(R u65 Z71 65)⟩,⟨(R (R u90 Z1354 90) u94 94),(R Z5274 u124 124),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u8 Z2067 8),Z6012,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R Z2809 u23 23),(R Z6769 u16 16),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z341,Z3840,(R Z7758 u64 64),Z341⟩,⟨(R u29 Z1584 29),(R (R (R Z5385 u20 20) u84 84) u112 112),(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u43 Z2248 43),Z6212,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u113 Z2921 113),(R (R Z6923 u16 16) u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4288 u20 20) u84 84),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1782,(R Z5690 u124 124),Z1782,Z1782⟩,⟨(R u113 Z2506 113),Z6420,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3181 u64 64),Z7158,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z1124,Z4636,Z1124,Z1124⟩,⟨Z1960,Z5819,Z1960,Z1960⟩,⟨(R Z2654 u20 20),(R Z6594 u94 94),(R Z2654 u20 20),(R Z2654 u20 20)⟩,⟨Z3393,(R (R Z7365 u16 16) u94 94),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3683,Z7647,(R u65 Z128 65)⟩,⟨Z1390,Z5296,Z1390,Z1390⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6056,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u87 Z2829 87),Z6812,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u8 Z372 8),Z3874,(R Z7783 u94 94),(R u8 Z372 8)⟩,⟨Z1626,(R (R Z5401 u20 20) u84 84),Z1626,Z1626⟩,⟨(R u45 Z2312 45),(R Z6264 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z2971 u26 26),(R Z6991 u64 64),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4352 u22 22) u112 112),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1850,Z5754,Z1850,Z1850⟩,⟨Z2522,Z6452,Z2522,Z2522⟩,⟨(R Z3235 u64 64),(R Z7261 u94 94),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u87 Z1176 87),(R Z4696 u112 112),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1984,(R (R Z5844 u112 112) u124 124),Z1984,Z1984⟩,⟨(R u113 Z2712 113),Z6638,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3465,(R Z7389 u16 16),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3546,(R Z7467 u64 64),(R u65 Z25 65)⟩,⟨(R u87 Z1196 87),(R Z4728 u124 124),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2022,(R (R Z5866 u112 112) u124 124),Z2022,Z2022⟩,⟨(R Z2760 u22 22),Z6693,(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨(R u65 Z225 65),Z3764,Z7678,(R u65 Z225 65)⟩,⟨(R u12 Z1432 12),(R (R (R Z5320 u20 20) u22 22) u84 84),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u43 Z2214 43),Z6102,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2866 u64 64),(R Z6850 u94 94),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u78 Z503 78),Z4208,(R Z7811 u64 64),(R u78 Z503 78)⟩,⟨(R Z1675 u94 94),(R Z5473 u22 22),(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨(R u45 Z2334 45),Z6332,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u107 Z3042 107),(R Z7057 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4562,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1881,(R Z5783 u124 124),Z1881,Z1881⟩,⟨(R u113 Z2558 113),Z6508,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3305,(R Z7328 u16 16),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3613,Z7541,(R u1 Z43 1)⟩,⟨(R u90 Z1284 90),Z5249,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2055,Z5986,Z2055,Z2055⟩,⟨Z2780,Z6738,Z2780,Z2780⟩⟩,⟨⟨(R u78 Z291 78),Z3817,(R Z7726 u64 64),(R u78 Z291 78)⟩,⟨(R u29 Z1489 29),(R (R Z5362 u20 20) u84 84),(R u29 Z1489 29),(R u29 Z1489 29)⟩,⟨(R u107 Z2236 107),Z6160,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2882,(R Z6883 u64 64),Z2882,Z2882⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R (R Z4256 u20 20) u22 22) u84 84),(R Z7839 u64 64),(R (R u12 Z586 12) u16 16)⟩,⟨Z1768,Z5673,Z1768,Z1768⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6384,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7112,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z962 u23 23),(R Z4604 u112 112),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u109 Z1924 109),Z5801,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2614 113),(R Z6570 u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3326,(R Z7349 u16 16),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3651,(R Z7617 u64 64),(R u1 Z92 1)⟩,⟨(R (R u90 Z1359 90) u94 94),Z5278,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2078,Z6024,Z2078,Z2078⟩,⟨(R Z2813 u23 23),(R Z6773 u16 16),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R u87 Z345 87),Z3848,(R Z7765 u64 64),(R u87 Z345 87)⟩,⟨(R u87 Z1603 87),(R (R Z5389 u20 20) u84 84),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u43 (R u12 Z2252 12) 43),Z6220,(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨(R u113 Z2934 113),(R Z6945 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u78 Z702 78),(R (R Z4298 u20 20) u84 84),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u43 Z1801 43),(R Z5695 u124 124),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2510 113),Z6428,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3195,(R Z7166 u64 64),Z3195,Z3195⟩⟩,⟨⟨Z1131,Z4648,Z1131,Z1131⟩,⟨Z1965,(R (R Z5829 u112 112) u124 124),Z1965,Z1965⟩,⟨(R (R Z2676 u84 84) u124 124),(R (R Z6600 u64 64) u94 94),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,⟨Z3413,(R (R (R Z7369 u16 16) u64 64) u94 94),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3710,(R Z7654 u94 94),(R u12 (R u8 Z146 8) 12)⟩,⟨Z1395,Z5301,Z1395,Z1395⟩,⟨Z2155,(R Z6066 u94 94),Z2155,Z2155⟩,⟨(R u87 Z2833 87),Z6821,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3879,(R Z7787 u94 94),(R (R u8 Z378 8) u16 16)⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R (R Z5405 u20 20) u84 84) u124 124),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u109 Z2316 109),(R Z6278 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u90 Z2982 90),(R Z7005 u94 94),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨Z755,(R Z4368 u22 22),Z755,Z755⟩,⟨Z1859,Z5766,Z1859,Z1859⟩,⟨(R u49 Z2526 49),(R Z6460 u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3239,(R Z7286 u64 64),Z3239,Z3239⟩⟩,⟨⟨(R u87 Z1180 87),(R Z4703 u112 112),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1988,Z5848,Z1988,Z1988⟩,⟨(R u113 Z2719 113),(R Z6650 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3491,(R (R Z7394 u16 16) u64 64),Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3500,(R Z7422 u64 64),(R u1 Z4 1)⟩,⟨(R u87 Z1185 87),Z4713,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1993,(R Z5855 u112 112),Z1993,Z1993⟩,⟨Z2734,Z6666,Z2734,Z2734⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3735,(R (R Z7659 u64 64) u94 94),(R (R Z189 u72 72) u76 76)⟩,⟨Z1404,(R Z5306 u112 112),Z1404,Z1404⟩,⟨Z2178,Z6076,Z2178,Z2178⟩,⟨Z2844,(R Z6838 u64 64),Z2844,Z2844⟩⟩,⟨⟨(R u65 Z440 65),Z3884,(R (R Z7793 u64 64) u94 94),(R u65 Z440 65)⟩,⟨Z1658,(R (R (R Z5410 u20 20) u84 84) u112 112),Z1658,Z1658⟩,⟨(R u109 Z2322 109),(R (R Z6292 u16 16) u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z2993 u124 124),Z7022,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z773,Z4492,Z773,Z773⟩,⟨Z1867,(R Z5771 u124 124),Z1867,Z1867⟩,⟨(R u49 Z2531 49),Z6478,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3250,(R (R Z7306 u16 16) u64 64),Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3559,(R Z7487 u64 64),(R u65 Z30 65)⟩,⟨Z1201,(R (R Z5199 u20 20) u84 84),Z1201,Z1201⟩,⟨Z2043,Z5871,Z2043,Z2043⟩,⟨Z2769,(R Z6708 u64 64),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z233 65),Z3774,(R Z7686 u64 64),(R u65 Z233 65)⟩,⟨(R u29 Z1468 29),(R (R (R Z5325 u20 20) u22 22) u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u43 Z2224 43),Z6120,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2871,Z6857,Z2871,Z2871⟩⟩,⟨⟨(R u43 (R u12 Z522 12) 43),Z4224,Z7818,(R u43 (R u12 Z522 12) 43)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5491 u22 22) u124 124),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6350,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3061,(R Z7062 u16 16),Z3061,Z3061⟩⟩,⟨⟨(R (R (R Z905 u20 20) u22 22) u26 26),(R Z4578 u124 124),(R (R (R Z905 u20 20) u22 22) u26 26),(R (R (R Z905 u20 20) u22 22) u26 26)⟩,⟨Z1886,Z5788,Z1886,Z1886⟩,⟨(R u49 Z2578 49),Z6526,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨(R (R Z3315 u112 112) u124 124),(R Z7333 u16 16),(R (R Z3315 u112 112) u124 124),(R (R Z3315 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3618,Z7572,(R u65 Z64 65)⟩,⟨(R u90 Z1341 90),Z5256,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2060,(R Z5994 u94 94),Z2060,Z2060⟩,⟨Z2785,Z6754,Z2785,Z2785⟩⟩,⟨⟨(R u8 Z302 8),Z3825,(R (R Z7740 u64 64) u94 94),(R u8 Z302 8)⟩,⟨Z1572,(R (R (R Z5377 u20 20) u84 84) u112 112),Z1572,Z1572⟩,⟨(R u107 Z2241 107),Z6184,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2888,(R Z6892 u94 94),Z2888,Z2888⟩⟩,⟨⟨Z618,(R (R Z4274 u20 20) u84 84),(R Z7847 u64 64),Z618⟩,⟨Z1773,Z5678,Z1773,Z1773⟩,⟨(R u49 Z2490 49),Z6402,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u109 Z3143 109),(R Z7136 u64 64),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z986 u84 84),Z4618,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1943,(R Z5807 u112 112),Z1943,Z1943⟩,⟨Z2633,(R Z6580 u94 94),Z2633,Z2633⟩,⟨Z3375,(R Z7357 u16 16),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3668,(R Z7626 u64 64),(R u65 Z115 65)⟩,⟨Z1377,Z5283,Z1377,Z1377⟩,⟨(R Z2098 u72 72),(R Z6040 u16 16),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2819,(R Z6784 u94 94),Z2819,Z2819⟩⟩,⟨⟨(R u8 Z357 8),Z3861,(R Z7773 u94 94),(R u8 Z357 8)⟩,⟨Z1608,(R (R (R Z5394 u20 20) u84 84) u124 124),Z1608,Z1608⟩,⟨(R u45 Z2301 45),(R Z6244 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2949,Z6972,Z2949,Z2949⟩⟩,⟨⟨(R (R u78 Z718 78) u94 94),(R (R Z4308 u20 20) u84 84),(R (R u78 Z718 78) u94 94),(R (R u78 Z718 78) u94 94)⟩,⟨(R u107 Z1819 107),(R Z5700 u112 112),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2515 113),Z6438,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3208 u94 94),(R Z7184 u16 16),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R Z1142 u94 94),Z4678,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1973,Z5834,Z1973,Z1973⟩,⟨Z2681,Z6616,Z2681,Z2681⟩,⟨Z3434,(R (R Z7376 u16 16) u64 64),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3517,Z7449,(R u1 Z18 1)⟩,⟨(R u87 Z1189 87),Z4717,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2006,Z5859,Z2006,Z2006⟩,⟨Z2746,(R Z6672 u64 64),Z2746,Z2746⟩⟩,⟨⟨Z194,Z3756,Z7664,Z194⟩,⟨Z1410,(R Z5310 u124 124),Z1410,Z1410⟩,⟨Z2201,Z6086,Z2201,Z2201⟩,⟨Z2852,Z6842,Z2852,Z2852⟩⟩,⟨⟨Z459,Z3970,(R Z7802 u64 64),Z459⟩,⟨Z1668,(R (R Z5414 u20 20) u84 84),Z1668,Z1668⟩,⟨(R u109 Z2326 109),Z6304,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u43 Z3007 43),(R Z7030 u64 64),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u78 Z806 78),Z4500,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1874,(R Z5776 u124 124),Z1874,Z1874⟩,⟨(R u113 Z2551 113),Z6488,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3260,(R (R Z7319 u16 16) u64 64),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3578,(R Z7503 u94 94),(R u1 Z36 1)⟩,⟨(R u87 Z1231 87),(R (R (R Z5203 u20 20) u84 84) u112 112),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2048,Z5960,Z2048,Z2048⟩,⟨Z2773,Z6721,Z2773,Z2773⟩⟩,⟨⟨(R u8 Z251 8),Z3799,(R Z7701 u94 94),(R u8 Z251 8)⟩,⟨(R u29 Z1472 29),(R (R Z5355 u20 20) u84 84),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u107 Z2228 107),(R Z6136 u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2875,Z6869,Z2875,Z2875⟩⟩,⟨⟨(R u107 Z554 107),Z4239,(R Z7829 u64 64),(R u107 Z554 107)⟩,⟨Z1731,Z5665,Z1731,Z1731⟩,⟨Z2382,(R Z6366 u94 94),Z2382,Z2382⟩,⟨(R Z3075 u64 64),(R Z7081 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u90 Z927 90),Z4588,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1890,(R Z5793 u124 124),Z1890,Z1890⟩,⟨(R u49 Z2590 49),Z6542,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3319,(R Z7338 u16 16),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3633,Z7593,(R u65 Z68 65)⟩,⟨(R u90 Z1348 90),Z5271,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u8 Z2064 8),Z6006,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2793,(R Z6766 u16 16),Z2793,Z2793⟩⟩,⟨⟨Z318,Z3831,(R Z7753 u64 64),Z318⟩,⟨Z1578,(R (R Z5381 u20 20) u84 84),Z1578,Z1578⟩,⟨(R u43 Z2245 43),(R Z6198 u94 94),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2892,(R Z6900 u64 64),Z2892,Z2892⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4282 u20 20) u84 84),(R Z7852 u64 64),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1779,(R Z5684 u124 124),Z1779,Z1779⟩,⟨(R u49 Z2499 49),(R Z6414 u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3167,Z7146,Z3167,Z3167⟩⟩,⟨⟨(R u87 Z1072 87),(R Z4630 u112 112),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1955,(R Z5814 u124 124),Z1955,Z1955⟩,⟨(R Z2651 u20 20),(R Z6588 u94 94),(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3382,(R (R Z7362 u16 16) u94 94),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3675,(R Z7642 u64 64),(R u65 Z125 65)⟩,⟨Z1387,Z5290,Z1387,Z1387⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6052,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u87 Z2823 87),(R Z6797 u94 94),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u8 Z365 8),Z3866,(R Z7778 u94 94),(R u8 Z365 8)⟩,⟨(R u87 Z1618 87),(R (R (R Z5398 u20 20) u84 84) u112 112),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 Z2309 45),(R Z6256 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2963,Z6980,Z2963,Z2963⟩⟩,⟨⟨(R (R u78 Z723 78) u94 94),(R Z4336 u22 22),(R (R u78 Z723 78) u94 94),(R (R u78 Z723 78) u94 94)⟩,⟨Z1837,(R Z5705 u124 124),Z1837,Z1837⟩,⟨(R u113 Z2519 113),(R Z6446 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3229,Z7253,Z3229,Z3229⟩⟩,⟨⟨(R Z1146 u94 94),Z4688,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1981,(R Z5840 u124 124),Z1981,Z1981⟩,⟨(R u49 Z2694 49),Z6630,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3462,(R Z7384 u16 16),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3524,(R Z7458 u94 94),(R u65 Z22 65)⟩,⟨(R u87 Z1193 87),(R Z4724 u124 124),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2018,(R (R Z5863 u112 112) u124 124),Z2018,Z2018⟩,⟨(R Z2757 u22 22),Z6682,(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u1 Z211 1),Z3761,Z7674,(R u1 Z211 1)⟩,⟨(R u12 Z1419 12),(R (R (R Z5317 u20 20) u22 22) u84 84),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2206,Z6096,Z2206,Z2206⟩,⟨(R Z2861 u64 64),Z6846,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (R Z4192 u20 20) u84 84),(R Z7807 u64 64),(R u90 (R u78 Z491 78) 90)⟩,⟨(R Z1672 u94 94),(R (R Z5449 u22 22) u112 112),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u45 Z2330 45),Z6324,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u43 Z3018 43),(R Z7054 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4556,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1878,(R (R Z5780 u112 112) u124 124),Z1878,Z1878⟩,⟨(R u113 Z2555 113),(R Z6498 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3292,(R Z7324 u16 16),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3599,(R Z7535 u94 94),(R u1 Z40 1)⟩,⟨Z1254,(R (R Z5207 u20 20) u84 84),Z1254,Z1254⟩,⟨Z2052,Z5978,Z2052,Z2052⟩,⟨Z2777,(R Z6730 u64 64),Z2777,Z2777⟩⟩,⟨⟨(R u78 Z282 78),Z3813,(R Z7717 u64 64),(R u78 Z282 78)⟩,⟨(R u29 Z1477 29),(R (R Z5359 u20 20) u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u107 Z2233 107),Z6148,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2879,(R Z6873 u64 64),Z2879,Z2879⟩⟩,⟨⟨(R u12 Z568 12),Z4248,Z7834,(R u12 Z568 12)⟩,⟨Z1754,Z5670,Z1754,Z1754⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6376,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3105,Z7108,Z3105,Z3105⟩⟩,⟨⟨(R (R Z958 u20 20) u23 23),Z4597,(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨(R u45 Z1904 45),Z5798,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2604 113),(R Z6565 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3323,(R (R Z7344 u16 16) u94 94),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z88,Z3641,(R (R Z7604 u64 64) u94 94),Z88⟩,⟨(R (R u90 Z1355 90) u94 94),Z5275,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u8 Z2068 8),Z6016,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R Z2810 u23 23),(R (R Z6770 u16 16) u94 94),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u87 Z342 87),Z3842,Z7759,(R u87 Z342 87)⟩,⟨(R u29 Z1585 29),(R (R Z5386 u20 20) u84 84),(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u43 (R u12 Z2249 12) 43),Z6214,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨(R u113 Z2924 113),(R Z6924 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4292 u20 20) u84 84),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1784,Z5691,Z1784,Z1784⟩,⟨(R u113 Z2507 113),Z6422,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3182 u64 64),Z7159,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z1125,(R Z4640 u124 124),Z1125,Z1125⟩,⟨Z1961,Z5821,Z1961,Z1961⟩,⟨Z2660,(R (R Z6597 u64 64) u94 94),Z2660,Z2660⟩,⟨Z3394,(R (R Z7366 u16 16) u94 94),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3684,Z7648,(R u65 Z130 65)⟩,⟨Z1391,(R Z5298 u112 112),Z1391,Z1391⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6058,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2830,(R Z6817 u64 64),Z2830,Z2830⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3875,(R Z7784 u94 94),(R (R u8 Z375 8) u16 16)⟩,⟨Z1627,(R (R Z5402 u20 20) u84 84),Z1627,Z1627⟩,⟨(R u109 Z2313 109),(R Z6269 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z2972 u26 26),Z6995,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4356 u22 22),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1853,Z5761,Z1853,Z1853⟩,⟨(R u49 Z2523 49),Z6454,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3236 u64 64),(R (R Z7264 u64 64) u94 94),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u87 Z1177 87),(R (R Z4698 u112 112) u124 124),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1985,(R Z5845 u112 112),Z1985,Z1985⟩,⟨(R u113 Z2713 113),Z6640,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3467,(R (R Z7391 u16 16) u64 64),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3547,(R Z7473 u64 64),(R u65 Z26 65)⟩,⟨(R u87 Z1197 87),Z4732,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2025,(R (R Z5867 u112 112) u124 124),Z2025,Z2025⟩,⟨Z2762,Z6694,Z2762,Z2762⟩⟩,⟨⟨(R u65 Z226 65),Z3765,Z7679,(R u65 Z226 65)⟩,⟨(R (R Z1435 u20 20) u26 26),(R (R (R Z5321 u20 20) u22 22) u84 84),(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨(R u43 Z2216 43),(R Z6108 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2867,(R Z6851 u94 94),Z2867,Z2867⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4214,Z7812,(R u90 (R u78 Z504 78) 90)⟩,⟨(R Z1677 u94 94),(R Z5475 u22 22),(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R u45 Z2335 45),Z6336,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u107 Z3044 107),(R Z7058 u16 16),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4568,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1882,Z5784,Z1882,Z1882⟩,⟨Z2574,Z6510,Z2574,Z2574⟩,⟨(R (R Z3311 u112 112) u124 124),(R Z7329 u16 16),(R (R Z3311 u112 112) u124 124),(R (R Z3311 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3614,(R Z7545 u64 64),(R u1 Z44 1)⟩,⟨(R Z1306 u93 93),Z5250,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u8 Z2056 8),Z5989,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2781,(R Z6739 u94 94),Z2781,Z2781⟩⟩,⟨⟨Z292,Z3818,(R Z7729 u64 64),Z292⟩,⟨(R u29 Z1490 29),(R (R Z5373 u20 20) u84 84),(R u29 Z1490 29),(R u29 Z1490 29)⟩,⟨(R u107 Z2237 107),Z6162,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2883,(R Z6885 u16 16),Z2883,Z2883⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R Z4265 u20 20) u84 84),(R Z7841 u64 64),(R (R u12 Z587 12) u16 16)⟩,⟨Z1769,Z5674,Z1769,Z1769⟩,⟨(R Z2456 u64 64),Z6386,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7117 u64 64),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u87 Z979 87),Z4608,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u109 Z1925 109),(R Z5802 u112 112),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2616 113),(R Z6572 u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3327,(R (R Z7352 u16 16) u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3652,Z7618,(R u1 Z100 1)⟩,⟨Z1360,Z5279,Z1360,Z1360⟩,⟨Z2081,(R Z6026 u64 64),Z2081,Z2081⟩,⟨Z2815,(R Z6775 u16 16),Z2815,Z2815⟩⟩,⟨⟨(R u87 Z346 87),Z3854,(R Z7767 u64 64),(R u87 Z346 87)⟩,⟨Z1604,(R (R Z5390 u20 20) u84 84),Z1604,Z1604⟩,⟨(R u107 Z2270 107),Z6226,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u113 Z2937 113),Z6953,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u78 Z708 78),(R (R Z4300 u20 20) u84 84),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R u43 Z1802 43),Z5696,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2511 113),Z6430,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3198,(R Z7169 u64 64),Z3198,Z3198⟩⟩,⟨⟨Z1133,(R Z4656 u112 112),Z1133,Z1133⟩,⟨Z1966,(R Z5830 u112 112),Z1966,Z1966⟩,⟨(R Z2677 u84 84),Z6604,(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3417,(R Z7370 u16 16),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3713,(R Z7655 u94 94),(R u12 (R u8 Z152 8) 12)⟩,⟨Z1397,Z5302,Z1397,Z1397⟩,⟨Z2174,(R Z6068 u94 94),Z2174,Z2174⟩,⟨Z2834,Z6823,Z2834,Z2834⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z3880,(R Z7788 u94 94),(R (R u8 Z379 8) u16 16)⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R Z5406 u20 20) u84 84),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u109 Z2317 109),(R Z6280 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2989,(R (R Z7008 u64 64) u94 94),Z2989,Z2989⟩⟩,⟨⟨Z756,Z4474,Z756,Z756⟩,⟨Z1862,Z5767,Z1862,Z1862⟩,⟨(R u49 Z2527 49),Z6464,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3241,(R Z7295 u16 16),Z3241,Z3241⟩⟩,⟨⟨(R u87 Z1181 87),(R Z4704 u112 112),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1989,(R Z5850 u124 124),Z1989,Z1989⟩,⟨(R u113 Z2720 113),Z6658,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3493,(R (R Z7396 u16 16) u64 64),Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3501,(R Z7425 u94 94),(R u1 Z8 1)⟩,⟨(R u87 Z1186 87),Z4714,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1994,(R Z5856 u112 112),Z1994,Z1994⟩,⟨Z2737,(R Z6669 u64 64),Z2737,Z2737⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3737,Z7661,(R (R Z190 u72 72) u84 84)⟩,⟨Z1407,(R Z5307 u124 124),Z1407,Z1407⟩,⟨Z2179,Z6078,Z2179,Z2179⟩,⟨Z2846,(R Z6839 u94 94),Z2846,Z2846⟩⟩,⟨⟨(R u65 Z446 65),Z3885,(R (R Z7795 u64 64) u94 94),(R u65 Z446 65)⟩,⟨Z1659,(R (R (R Z5411 u20 20) u84 84) u112 112),Z1659,Z1659⟩,⟨(R u109 Z2323 109),Z6296,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2999,Z7023,Z2999,Z2999⟩⟩,⟨⟨Z774,(R Z4494 u112 112),Z774,Z774⟩,⟨Z1869,Z5772,Z1869,Z1869⟩,⟨(R u49 Z2532 49),Z6480,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3252,(R Z7308 u16 16),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3572,(R Z7492 u94 94),(R u65 Z32 65)⟩,⟨(R u8 Z1221 8),(R (R Z5200 u20 20) u84 84),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2044,(R Z5872 u124 124),Z2044,Z2044⟩,⟨Z2770,Z6713,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z239 65),Z3793,(R Z7687 u64 64),(R u65 Z239 65)⟩,⟨(R u29 Z1469 29),(R (R (R Z5326 u20 20) u22 22) u84 84),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u43 Z2225 43),Z6124,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2872,(R Z6862 u64 64),Z2872,Z2872⟩⟩,⟨⟨(R u43 Z525 43),Z4232,(R Z7822 u64 64),(R u43 Z525 43)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5499 u22 22) u112 112),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 Z2363 109),Z6352,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3067,(R Z7064 u16 16),Z3067,Z3067⟩⟩,⟨⟨(R (R Z906 u20 20) u22 22),(R Z4580 u124 124),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z1887,Z5789,Z1887,Z1887⟩,⟨(R u49 Z2579 49),(R Z6532 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨(R (R Z3316 u112 112) u124 124),(R (R Z7334 u16 16) u94 94),(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3619,(R Z7577 u64 64),(R u65 Z65 65)⟩,⟨(R u90 Z1342 90),Z5257,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2061,(R Z5996 u94 94),Z2061,Z2061⟩,⟨Z2786,(R Z6755 u94 94),Z2786,Z2786⟩⟩,⟨⟨(R u8 Z305 8),Z3826,Z7742,(R u8 Z305 8)⟩,⟨(R u29 Z1573 29),(R (R Z5378 u20 20) u84 84),(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨Z2242,Z6185,Z2242,Z2242⟩,⟨Z2889,Z6893,Z2889,Z2889⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4275 u20 20) u84 84),(R Z7848 u64 64),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1774,Z5679,Z1774,Z1774⟩,⟨(R u49 Z2491 49),Z6404,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u109 Z3145 109),(R Z7139 u94 94),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z1042,Z4620,Z1042,Z1042⟩,⟨Z1946,(R Z5810 u112 112),Z1946,Z1946⟩,⟨Z2639,(R Z6582 u94 94),Z2639,Z2639⟩,⟨Z3376,(R Z7358 u16 16),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3671,Z7628,(R u65 Z116 65)⟩,⟨Z1383,(R Z5287 u112 112),Z1383,Z1383⟩,⟨(R (R Z2099 u72 72) u112 112),Z6044,(R (R Z2099 u72 72) u112 112),(R (R Z2099 u72 72) u112 112)⟩,⟨(R u87 Z2820 87),Z6787,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u8 Z359 8),Z3862,(R (R Z7775 u64 64) u94 94),(R u8 Z359 8)⟩,⟨(R u87 Z1615 87),(R (R Z5395 u20 20) u84 84),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u45 Z2303 45),(R Z6248 u16 16),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2957,(R Z6973 u94 94),Z2957,Z2957⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),(R (R Z4309 u20 20) u84 84),(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨(R u107 Z1827 107),(R Z5701 u112 112),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2516 113),Z6440,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3209 u94 94),(R (R Z7187 u16 16) u64 64),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R Z1143 u94 94),Z4680,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1975,(R Z5835 u124 124),Z1975,Z1975⟩,⟨(R u49 Z2682 49),Z6620,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3437,(R Z7377 u16 16),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3519,(R Z7452 u64 64),(R u65 Z19 65)⟩,⟨(R u87 Z1190 87),Z4718,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2008,(R Z5860 u124 124),Z2008,Z2008⟩,⟨Z2748,Z6674,Z2748,Z2748⟩⟩,⟨⟨(R u1 Z195 1),Z3758,(R Z7666 u64 64),(R u1 Z195 1)⟩,⟨Z1411,(R Z5311 u124 124),Z1411,Z1411⟩,⟨Z2202,Z6088,Z2202,Z2202⟩,⟨Z2853,Z6843,Z2853,Z2853⟩⟩,⟨⟨(R u12 Z463 12),(R (R Z4189 u20 20) u84 84),Z7803,(R u12 Z463 12)⟩,⟨Z1669,(R (R (R Z5415 u20 20) u84 84) u124 124),Z1669,Z1669⟩,⟨(R u109 Z2327 109),(R Z6314 u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u43 Z3009 43),Z7032,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R (R (R Z828 u72 72) u76 76) u112 112),(R Z4504 u124 124),(R (R (R Z828 u72 72) u76 76) u112 112),(R (R (R Z828 u72 72) u76 76) u112 112)⟩,⟨Z1875,Z5777,Z1875,Z1875⟩,⟨(R u113 Z2552 113),(R Z6490 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3261,(R Z7320 u16 16),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3586,(R Z7511 u64 64),(R u1 Z37 1)⟩,⟨(R u87 Z1236 87),(R (R Z5204 u20 20) u84 84),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2049,Z5964,Z2049,Z2049⟩,⟨Z2774,(R Z6722 u94 94),Z2774,Z2774⟩⟩,⟨⟨(R u8 Z260 8),Z3800,(R (R Z7704 u64 64) u94 94),(R u8 Z260 8)⟩,⟨(R u29 Z1473 29),(R (R Z5356 u20 20) u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u107 Z2229 107),Z6140,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2876,Z6870,Z2876,Z2876⟩⟩,⟨⟨(R u107 Z556 107),Z4240,(R Z7831 u64 64),(R u107 Z556 107)⟩,⟨Z1742,Z5666,Z1742,Z1742⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6368 u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3076,Z7089,Z3076,Z3076⟩⟩,⟨⟨(R Z932 u84 84),Z4590,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u45 Z1892 45),Z5794,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2591 49),Z6554,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3320,(R Z7339 u16 16),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3635,(R Z7596 u64 64),(R u65 Z69 65)⟩,⟨(R u90 Z1349 90),(R Z5272 u112 112),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u8 Z2065 8),Z6007,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2795,(R Z6767 u16 16),Z2795,Z2795⟩⟩,⟨⟨(R Z326 u23 23),Z3833,Z7754,(R Z326 u23 23)⟩,⟨Z1579,(R (R Z5383 u20 20) u84 84),Z1579,Z1579⟩,⟨(R u43 (R u12 Z2246 12) 43),Z6208,(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨(R u49 Z2902 49),(R Z6920 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4284 u20 20) u84 84),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1780,Z5685,Z1780,Z1780⟩,⟨(R u49 Z2500 49),(R Z6416 u94 94),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3176,(R Z7151 u64 64),Z3176,Z3176⟩⟩,⟨⟨(R Z1093 u93 93),(R Z4632 u112 112),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1956,(R Z5815 u124 124),Z1956,Z1956⟩,⟨(R Z2652 u20 20),(R Z6590 u94 94),(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨Z3388,(R (R Z7363 u16 16) u94 94),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3677,Z7644,(R u65 Z126 65)⟩,⟨Z1388,Z5292,Z1388,Z1388⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6053,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2827,Z6800,Z2827,Z2827⟩⟩,⟨⟨(R u8 Z366 8),Z3868,(R (R Z7781 u64 64) u94 94),(R u8 Z366 8)⟩,⟨(R Z1621 u93 93),(R (R Z5399 u20 20) u84 84),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u45 Z2310 45),(R (R Z6258 u16 16) u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z2968 u26 26),(R Z6981 u64 64),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨Z724,(R Z4340 u22 22),Z724,Z724⟩,⟨Z1840,(R Z5706 u124 124),Z1840,Z1840⟩,⟨(R u113 Z2520 113),(R Z6448 u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R Z3232 u64 64),(R Z7256 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z1147 u94 94),Z4692,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1982,Z5841,Z1982,Z1982⟩,⟨(R u49 Z2700 49),Z6634,(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3463,(R Z7385 u16 16),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3525,(R (R Z7460 u64 64) u94 94),(R u65 Z23 65)⟩,⟨(R u87 Z1194 87),(R Z4725 u124 124),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2020,(R Z5864 u112 112),Z2020,Z2020⟩,⟨(R Z2758 u22 22),Z6684,(R Z2758 u22 22),(R Z2758 u22 22)⟩⟩,⟨⟨(R u1 Z213 1),Z3762,Z7675,(R u1 Z213 1)⟩,⟨Z1420,(R (R (R Z5318 u20 20) u22 22) u84 84),Z1420,Z1420⟩,⟨(R u43 Z2212 43),(R Z6098 u64 64),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2864 u64 64),(R Z6847 u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u78 Z492 78),(R Z4196 u22 22),Z7808,(R u78 Z492 78)⟩,⟨(R Z1673 u94 94),(R Z5450 u22 22),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u45 Z2331 45),Z6326,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u107 Z3037 107),(R Z7055 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4558,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1879,(R Z5781 u112 112),Z1879,Z1879⟩,⟨(R u113 Z2556 113),Z6504,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3294,(R Z7326 u16 16),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3601,(R Z7536 u94 94),(R u1 Z41 1)⟩,⟨(R Z1278 u26 26),(R Z5221 u22 22),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u8 Z2053 8),Z5980,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2778,(R Z6732 u16 16),Z2778,Z2778⟩⟩,⟨⟨Z283,Z3814,Z7718,Z283⟩,⟨(R u29 Z1480 29),(R (R (R Z5360 u20 20) u84 84) u124 124),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u107 Z2234 107),Z6152,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2880,(R Z6877 u64 64),Z2880,Z2880⟩⟩,⟨⟨(R u12 Z573 12),Z4252,(R Z7836 u64 64),(R u12 Z573 12)⟩,⟨Z1755,Z5671,Z1755,Z1755⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6378,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u45 Z3108 45),(R Z7109 u94 94),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R (R Z959 u20 20) u23 23),Z4599,(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1913,(R Z5799 u124 124),Z1913,Z1913⟩,⟨(R u113 Z2605 113),(R Z6566 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3324,(R Z7345 u16 16),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3644,Z7608,(R u1 Z89 1)⟩,⟨(R (R u90 Z1356 90) u94 94),Z5276,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u8 Z2069 8),Z6020,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R Z2811 u23 23),(R Z6771 u16 16),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R u87 Z343 87),Z3845,(R Z7762 u64 64),(R u87 Z343 87)⟩,⟨(R u29 Z1588 29),(R (R (R Z5387 u20 20) u84 84) u124 124),(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u43 Z2250 43),Z6216,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u113 Z2928 113),(R Z6926 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u78 Z698 78),(R (R (R Z4294 u20 20) u84 84) u112 112),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u43 Z1789 43),(R Z5693 u112 112),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2508 113),Z6424,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3185,Z7160,Z3185,Z3185⟩⟩,⟨⟨Z1127,Z4642,Z1127,Z1127⟩,⟨Z1962,Z5827,Z1962,Z1962⟩,⟨Z2666,(R (R Z6598 u64 64) u94 94),Z2666,Z2666⟩,⟨Z3395,(R (R Z7367 u16 16) u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z139,Z3707,(R Z7651 u64 64),Z139⟩,⟨Z1392,Z5299,Z1392,Z1392⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6060,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u87 Z2831 87),Z6819,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u8 Z376 8),Z3876,(R Z7785 u94 94),(R u8 Z376 8)⟩,⟨Z1630,(R (R (R Z5403 u20 20) u84 84) u112 112),Z1630,Z1630⟩,⟨(R u109 Z2314 109),(R Z6272 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2978,(R Z7000 u64 64),Z2978,Z2978⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4360 u22 22) u124 124),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1856,(R Z5763 u112 112),Z1856,Z1856⟩,⟨(R u49 Z2524 49),Z6456,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3237,(R Z7277 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R u87 Z1178 87),(R (R Z4700 u112 112) u124 124),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1986,(R Z5846 u112 112),Z1986,Z1986⟩,⟨(R u113 Z2714 113),Z6646,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3488,(R Z7392 u16 16),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3551,(R Z7478 u64 64),(R u65 Z27 65)⟩,⟨(R u87 Z1198 87),(R (R (R Z5193 u20 20) u22 22) u84 84),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2026,(R Z5868 u112 112),Z2026,Z2026⟩,⟨Z2763,Z6696,Z2763,Z2763⟩⟩,⟨⟨(R u65 Z227 65),Z3767,(R Z7681 u64 64),(R u65 Z227 65)⟩,⟨(R u90 Z1440 90),(R (R (R (R Z5322 u20 20) u22 22) u84 84) u112 112),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u43 Z2218 43),Z6112,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2868,(R Z6852 u94 94),Z2868,Z2868⟩⟩,⟨⟨(R u90 Z505 90),Z4216,Z7813,(R u90 Z505 90)⟩,⟨Z1678,(R Z5482 u22 22),Z1678,Z1678⟩,⟨(R u45 Z2337 45),Z6340,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u107 Z3045 107),(R (R Z7059 u16 16) u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4570 u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1883,Z5785,Z1883,Z1883⟩,⟨Z2575,Z6514,Z2575,Z2575⟩,⟨(R Z3312 u124 124),(R Z7330 u16 16),(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3615,(R Z7556 u64 64),(R u1 Z45 1)⟩,⟨(R u90 Z1335 90),Z5252,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2057,Z5990,Z2057,Z2057⟩,⟨Z2782,Z6740,Z2782,Z2782⟩⟩,⟨⟨(R u78 Z293 78),Z3820,(R Z7733 u94 94),(R u78 Z293 78)⟩,⟨(R u29 Z1491 29),(R (R Z5374 u20 20) u84 84),(R u29 Z1491 29),(R u29 Z1491 29)⟩,⟨(R u107 Z2238 107),(R Z6166 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2884,Z6888,Z2884,Z2884⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R (R Z4266 u20 20) u84 84),(R Z7842 u64 64),(R (R u12 Z588 12) u16 16)⟩,⟨Z1770,(R Z5675 u112 112),Z1770,Z1770⟩,⟨(R Z2457 u16 16),Z6388,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u109 Z3134 109),Z7122,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u87 Z980 87),(R Z4610 u124 124),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u109 Z1930 109),Z5803,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2617 113),(R Z6574 u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3328,(R (R Z7353 u16 16) u94 94),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3653,Z7619,(R u1 Z101 1)⟩,⟨Z1362,(R Z5280 u112 112),Z1362,Z1362⟩,⟨Z2087,Z6032,Z2087,Z2087⟩,⟨Z2816,(R Z6777 u16 16),Z2816,Z2816⟩⟩,⟨⟨(R Z348 u72 72),Z3858,(R Z7768 u64 64),(R Z348 u72 72)⟩,⟨Z1605,(R (R Z5391 u20 20) u84 84),Z1605,Z1605⟩,⟨(R (R (R Z2294 u76 76) u112 112) u124 124),(R Z6236 u16 16),(R (R (R Z2294 u76 76) u112 112) u124 124),(R (R (R Z2294 u76 76) u112 112) u124 124)⟩,⟨Z2942,(R Z6958 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u78 Z710 78),(R (R (R Z4302 u20 20) u84 84) u124 124),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1807,Z5697,Z1807,Z1807⟩,⟨(R u113 Z2512 113),Z6432,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3201,(R Z7171 u64 64),Z3201,Z3201⟩⟩,⟨⟨Z1134,(R Z4662 u124 124),Z1134,Z1134⟩,⟨Z1967,(R Z5831 u112 112),Z1967,Z1967⟩,⟨(R (R Z2678 u84 84) u124 124),Z6606,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,⟨Z3418,(R Z7371 u16 16),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3716,(R Z7656 u94 94),(R u12 Z156 12)⟩,⟨Z1398,(R Z5303 u112 112),Z1398,Z1398⟩,⟨Z2175,Z6070,Z2175,Z2175⟩,⟨Z2840,(R Z6828 u64 64),Z2840,Z2840⟩⟩,⟨⟨Z406,Z3881,(R (R Z7790 u64 64) u94 94),Z406⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5407 u20 20) u84 84),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 Z2319 109),(R Z6284 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u90 Z2990 90),Z7010,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨Z758,Z4476,Z758,Z758⟩,⟨Z1863,Z5768,Z1863,Z1863⟩,⟨(R u49 Z2528 49),Z6466,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3242,(R (R Z7298 u16 16) u94 94),Z3242,Z3242⟩⟩,⟨⟨(R u87 Z1182 87),(R Z4708 u112 112),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1990,(R Z5851 u124 124),Z1990,Z1990⟩,⟨(R u113 Z2725 113),Z6660,(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3495,(R (R Z7397 u16 16) u64 64),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3505,(R Z7433 u64 64),(R u1 Z9 1)⟩,⟨(R u87 Z1187 87),Z4715,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1995,(R Z5857 u124 124),Z1995,Z1995⟩,⟨Z2742,(R Z6670 u64 64),Z2742,Z2742⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3738,Z7662,(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1408,Z5308,Z1408,Z1408⟩,⟨Z2195,Z6080,Z2195,Z2195⟩,⟨Z2847,Z6840,Z2847,Z2847⟩⟩,⟨⟨(R u65 Z449 65),Z3886,(R (R Z7796 u64 64) u94 94),(R u65 Z449 65)⟩,⟨Z1660,(R (R (R Z5412 u20 20) u84 84) u124 124),Z1660,Z1660⟩,⟨(R u109 Z2324 109),Z6298,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u43 Z3002 43),Z7024,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z775,(R Z4496 u112 112),Z775,Z775⟩,⟨Z1870,Z5773,Z1870,Z1870⟩,⟨(R u113 Z2549 113),Z6484,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3255,(R (R Z7311 u16 16) u94 94),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3574,Z7493,(R u65 Z34 65)⟩,⟨(R (R (R Z1223 u20 20) u22 22) u23 23),(R (R Z5201 u20 20) u84 84),(R (R (R Z1223 u20 20) u22 22) u23 23),(R (R (R Z1223 u20 20) u22 22) u23 23)⟩,⟨Z2046,Z5954,Z2046,Z2046⟩,⟨Z2771,(R Z6715 u16 16),Z2771,Z2771⟩⟩,⟨⟨Z244,Z3794,Z7693,Z244⟩,⟨(R u29 Z1470 29),(R (R Z5353 u20 20) u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u107 Z2226 107),Z6126,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2873,Z6863,Z2873,Z2873⟩⟩,⟨⟨(R u43 Z531 43),(R Z4236 u112 112),(R Z7826 u64 64),(R u43 Z531 43)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5507 u22 22) u124 124),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6356,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R Z3073 u64 64),(R Z7066 u16 16),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z4584,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1888,(R Z5791 u112 112),Z1888,Z1888⟩,⟨(R u49 Z2587 49),(R Z6534 u94 94),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3317,(R Z7335 u16 16),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3620,Z7584,(R u65 Z66 65)⟩,⟨(R u90 Z1343 90),Z5269,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u8 Z2062 8),Z6000,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2787,Z6758,Z2787,Z2787⟩⟩,⟨⟨(R u8 Z309 8),Z3829,Z7744,(R u8 Z309 8)⟩,⟨(R u29 Z1575 29),(R (R (R Z5379 u20 20) u84 84) u124 124),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u43 Z2243 43),Z6186,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2890,Z6895,Z2890,Z2890⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4276 u20 20) u84 84),(R Z7850 u64 64),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1776,(R Z5682 u112 112),Z1776,Z1776⟩,⟨(R u49 Z2495 49),Z6406,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3153 u93 93),(R Z7141 u94 94),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨(R (R Z1065 u22 22) u23 23),Z4626,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1949,(R Z5811 u124 124),Z1949,Z1949⟩,⟨Z2645,(R Z6584 u94 94),Z2645,Z2645⟩,⟨Z3378,(R Z7359 u16 16),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3672,(R Z7629 u64 64),(R u65 Z117 65)⟩,⟨Z1384,Z5288,Z1384,Z1384⟩,⟨(R (R Z2100 u72 72) u112 112),Z6048,(R (R Z2100 u72 72) u112 112),(R (R Z2100 u72 72) u112 112)⟩,⟨Z2821,(R Z6792 u64 64),Z2821,Z2821⟩⟩,⟨⟨(R u8 Z360 8),Z3863,(R Z7776 u94 94),(R u8 Z360 8)⟩,⟨(R u87 Z1616 87),(R (R Z5396 u20 20) u84 84),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u45 Z2306 45),(R Z6252 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2958,Z6974,Z2958,Z2958⟩⟩,⟨⟨(R (R u78 Z721 78) u94 94),(R (R Z4310 u20 20) u84 84),(R (R u78 Z721 78) u94 94),(R (R u78 Z721 78) u94 94)⟩,⟨(R u107 Z1828 107),Z5703,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2517 113),Z6442,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3210 u94 94),(R Z7201 u64 64),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨Z1144,(R Z4682 u124 124),Z1144,Z1144⟩,⟨Z1979,(R Z5836 u124 124),Z1979,Z1979⟩,⟨(R u49 Z2687 49),Z6624,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3439,(R (R Z7382 u16 16) u64 64),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3521,(R Z7455 u94 94),(R u65 Z20 65)⟩,⟨(R u87 Z1191 87),Z4720,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2015,(R Z5861 u124 124),Z2015,Z2015⟩,⟨Z2751,Z6676,Z2751,Z2751⟩⟩,⟨⟨(R u1 Z200 1),Z3759,(R Z7672 u64 64),(R u1 Z200 1)⟩,⟨Z1412,Z5312,Z1412,Z1412⟩,⟨Z2203,Z6092,Z2203,Z2203⟩,⟨Z2856,Z6844,Z2856,Z2856⟩⟩,⟨⟨(R u12 Z474 12),(R (R Z4190 u20 20) u84 84),Z7804,(R u12 Z474 12)⟩,⟨Z1670,(R (R (R Z5416 u20 20) u84 84) u124 124),Z1670,Z1670⟩,⟨(R u109 Z2328 109),(R Z6316 u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u43 Z3011 43),(R Z7033 u64 64),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4508,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1876,Z5778,Z1876,Z1876⟩,⟨(R u113 Z2553 113),(R Z6492 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3262,(R Z7321 u16 16),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3589,(R Z7533 u94 94),(R u1 Z38 1)⟩,⟨Z1242,(R (R (R Z5205 u20 20) u84 84) u124 124),Z1242,Z1242⟩,⟨Z2050,Z5972,Z2050,Z2050⟩,⟨Z2775,Z6723,Z2775,Z2775⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3810,Z7708,(R (R Z272 u14 14) u22 22)⟩,⟨(R u29 Z1474 29),(R (R Z5357 u20 20) u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u107 Z2230 107),Z6142,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2877,Z6871,Z2877,Z2877⟩⟩,⟨⟨(R u107 Z557 107),(R Z4244 u124 124),(R Z7832 u64 64),(R u107 Z557 107)⟩,⟨Z1746,(R Z5667 u112 112),Z1746,Z1746⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6372,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3077 u64 64),Z7101,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z936,Z4592,Z936,Z936⟩,⟨(R u45 Z1898 45),Z5796,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2602 113),Z6560,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3321,(R Z7340 u16 16),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3637,(R Z7599 u94 94),(R u65 Z70 65)⟩,⟨(R u90 Z1353 90),Z5273,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2066,Z6008,Z2066,Z2066⟩,⟨Z2801,(R Z6768 u16 16),Z2801,Z2801⟩⟩,⟨⟨(R u87 Z340 87),Z3835,Z7755,(R u87 Z340 87)⟩,⟨Z1582,(R (R Z5384 u20 20) u84 84),Z1582,Z1582⟩,⟨(R u43 Z2247 43),Z6210,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2916,(R Z6922 u16 16),Z2916,Z2916⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4286 u20 20) u84 84),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1781,(R Z5688 u112 112),Z1781,Z1781⟩,⟨(R u49 Z2505 49),Z6418,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3179 u64 64),(R Z7157 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z1122,Z4634,Z1122,Z1122⟩,⟨Z1959,(R Z5818 u112 112),Z1959,Z1959⟩,⟨(R Z2653 u20 20),(R Z6592 u94 94),(R Z2653 u20 20),(R Z2653 u20 20)⟩,⟨Z3392,(R (R Z7364 u16 16) u94 94),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3680,Z7646,(R u65 Z127 65)⟩,⟨Z1389,(R Z5295 u124 124),Z1389,Z1389⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6054,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u87 Z2828 87),Z6808,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u8 Z369 8),Z3873,(R Z7782 u94 94),(R u8 Z369 8)⟩,⟨Z1625,(R (R (R Z5400 u20 20) u84 84) u124 124),Z1625,Z1625⟩,⟨(R u45 Z2311 45),(R (R Z6260 u16 16) u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z2970 u26 26),Z6986,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4350 u22 22) u112 112),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1849,Z5707,Z1849,Z1849⟩,⟨(R u113 Z2521 113),Z6450,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3234 u64 64),(R Z7259 u94 94),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u87 Z1175 87),(R Z4694 u112 112),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1983,(R Z5843 u112 112),Z1983,Z1983⟩,⟨(R u113 Z2708 113),Z6637,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3464,(R (R Z7387 u16 16) u64 64),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3545,Z7463,(R u65 Z24 65)⟩,⟨(R u87 Z1195 87),(R Z4727 u124 124),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2021,(R Z5865 u112 112),Z2021,Z2021⟩,⟨(R Z2759 u22 22),Z6692,(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u65 Z221 65),Z3763,(R Z7677 u64 64),(R u65 Z221 65)⟩,⟨(R u12 Z1423 12),(R (R (R Z5319 u20 20) u22 22) u84 84),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u43 Z2213 43),(R Z6100 u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2865 u64 64),(R Z6849 u94 94),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4206,Z7809,(R u90 (R u78 Z502 78) 90)⟩,⟨(R Z1674 u94 94),(R (R Z5451 u22 22) u124 124),(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R u45 Z2332 45),Z6328,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u107 Z3041 107),(R Z7056 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4560,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1880,(R Z5782 u112 112),Z1880,Z1880⟩,⟨(R u113 Z2557 113),Z6506,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3299,(R Z7327 u16 16),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3602,(R (R Z7538 u64 64) u94 94),(R u1 Z42 1)⟩,⟨(R u90 Z1283 90),Z5248,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2054,Z5984,Z2054,Z2054⟩,⟨Z2779,Z6736,Z2779,Z2779⟩⟩,⟨⟨(R u78 Z290 78),Z3816,(R Z7722 u64 64),(R u78 Z290 78)⟩,⟨(R u29 Z1481 29),(R (R Z5361 u20 20) u84 84),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u107 Z2235 107),Z6156,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2881,(R Z6880 u64 64),Z2881,Z2881⟩⟩,⟨⟨(R u12 Z579 12),(R (R (R Z4254 u20 20) u22 22) u84 84),Z7837,(R u12 Z579 12)⟩,⟨Z1756,Z5672,Z1756,Z1756⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6380,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7110,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z960 u20 20),Z4600,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u109 Z1918 109),Z5800,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2612 113),(R Z6567 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3325,(R Z7347 u16 16),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3649,(R Z7611 u64 64),(R u1 Z91 1)⟩,⟨(R (R u90 Z1358 90) u94 94),Z5277,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2076,Z6022,Z2076,Z2076⟩,⟨(R Z2812 u23 23),(R Z6772 u16 16),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨Z344,Z3847,Z7763,Z344⟩,⟨Z1591,(R (R Z5388 u20 20) u84 84),Z1591,Z1591⟩,⟨(R u43 (R u12 Z2251 12) 43),Z6218,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨(R u113 Z2930 113),(R (R Z6931 u16 16) u64 64),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u78 Z699 78),(R (R (R Z4296 u20 20) u84 84) u112 112),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u43 Z1792 43),Z5694,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2509 113),Z6426,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3186,(R Z7162 u64 64),Z3186,Z3186⟩⟩,⟨⟨Z1128,Z4644,Z1128,Z1128⟩,⟨Z1964,(R Z5828 u112 112),Z1964,Z1964⟩,⟨(R Z2675 u124 124),(R (R Z6599 u64 64) u94 94),(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3399,(R (R Z7368 u16 16) u94 94),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z141,Z3708,(R Z7653 u94 94),Z141⟩,⟨Z1393,(R Z5300 u124 124),Z1393,Z1393⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6062,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u87 Z2832 87),(R Z6820 u94 94),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3878,(R (R Z7786 u64 64) u94 94),(R (R u8 Z377 8) u16 16)⟩,⟨Z1636,(R (R Z5404 u20 20) u84 84),Z1636,Z1636⟩,⟨(R u109 Z2315 109),(R Z6276 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u90 Z2979 90),(R Z7003 u94 94),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨Z752,(R Z4364 u22 22),Z752,Z752⟩,⟨Z1858,(R Z5765 u124 124),Z1858,Z1858⟩,⟨(R u49 Z2525 49),(R Z6458 u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3238,(R Z7282 u64 64),Z3238,Z3238⟩⟩,⟨⟨(R u87 Z1179 87),(R Z4701 u112 112),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1987,(R Z5847 u124 124),Z1987,Z1987⟩,⟨(R u113 Z2718 113),Z6648,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3489,(R Z7393 u16 16),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3553,(R Z7482 u64 64),(R u65 Z28 65)⟩,⟨(R u87 Z1199 87),(R (R Z5196 u20 20) u84 84),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2032,(R Z5869 u124 124),Z2032,Z2032⟩,⟨Z2764,(R Z6698 u64 64),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z231 65),Z3769,Z7682,(R u65 Z231 65)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z5323 u20 20) u22 22) u84 84),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u43 Z2222 43),Z6116,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2869,(R Z6853 u94 94),Z2869,Z2869⟩⟩,⟨⟨Z512,Z4218,(R Z7814 u64 64),Z512⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5484 u22 22),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 Z2360 109),Z6344,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3047 u124 124),(R Z7060 u16 16),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z883,(R Z4572 u112 112),Z883,Z883⟩,⟨Z1884,(R Z5786 u124 124),Z1884,Z1884⟩,⟨(R u49 Z2576 49),Z6518,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R (R Z3313 u112 112) u124 124),(R (R Z7331 u16 16) u64 64),(R (R Z3313 u112 112) u124 124),(R (R Z3313 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3616,(R Z7563 u64 64),(R u65 Z62 65)⟩,⟨(R u90 Z1336 90),(R Z5253 u112 112),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u8 Z2058 8),Z5991,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2783,Z6742,Z2783,Z2783⟩⟩,⟨⟨(R Z296 u72 72),Z3821,(R Z7735 u94 94),(R Z296 u72 72)⟩,⟨(R u29 Z1523 29),(R (R Z5375 u20 20) u84 84),(R u29 Z1523 29),(R u29 Z1523 29)⟩,⟨(R u107 Z2239 107),(R Z6168 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2885,Z6889,Z2885,Z2885⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R (R Z4268 u20 20) u84 84),Z7843,(R (R u12 Z590 12) u16 16)⟩,⟨Z1771,Z5676,Z1771,Z1771⟩,⟨(R (R Z2458 u16 16) u64 64),Z6392,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u109 Z3137 109),(R Z7127 u64 64),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u87 Z981 87),(R Z4612 u124 124),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u109 Z1931 109),(R Z5804 u124 124),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2626,(R Z6576 u94 94),Z2626,Z2626⟩,⟨Z3339,(R Z7354 u16 16),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3654,Z7620,(R u1 Z102 1)⟩,⟨Z1365,Z5281,Z1365,Z1365⟩,⟨(R Z2096 u112 112),Z6034,(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨(R u87 Z2817 87),(R (R Z6778 u16 16) u64 64),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u8 Z354 8),Z3859,(R Z7771 u94 94),(R u8 Z354 8)⟩,⟨(R u87 Z1606 87),(R (R (R Z5392 u20 20) u84 84) u112 112),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2299 45),(R Z6240 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2946,Z6965,Z2946,Z2946⟩⟩,⟨⟨(R u78 Z712 78),(R (R (R Z4304 u20 20) u84 84) u124 124),(R u78 Z712 78),(R u78 Z712 78)⟩,⟨(R u107 Z1815 107),(R Z5698 u112 112),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2513 113),Z6434,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3206 u94 94),(R (R Z7179 u16 16) u94 94),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z1137,(R Z4664 u124 124),Z1137,Z1137⟩,⟨Z1969,(R Z5832 u124 124),Z1969,Z1969⟩,⟨(R (R Z2679 u84 84) u124 124),Z6608,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩,⟨Z3432,(R Z7373 u16 16),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3719,(R Z7657 u94 94),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1399,(R (R Z5304 u112 112) u124 124),Z1399,Z1399⟩,⟨Z2176,Z6072,Z2176,Z2176⟩,⟨Z2841,Z6829,Z2841,Z2841⟩⟩,⟨⟨(R u1 Z414 1),Z3882,(R Z7791 u94 94),(R u1 Z414 1)⟩,⟨(R (R Z1651 u16 16) u64 64),(R (R (R Z5408 u20 20) u84 84) u112 112),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u109 Z2320 109),(R Z6288 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u90 Z2991 90),(R Z7015 u64 64),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨Z767,Z4482,Z767,Z767⟩,⟨Z1864,(R Z5769 u112 112),Z1864,Z1864⟩,⟨(R u49 Z2529 49),Z6468,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3244,(R Z7299 u16 16),Z3244,Z3244⟩⟩,⟨⟨(R u87 Z1183 87),(R Z4710 u124 124),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1991,(R Z5853 u112 112),Z1991,Z1991⟩,⟨(R u113 Z2726 113),Z6662,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3496,(R Z7402 u94 94),Z3496,Z3496⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39394 ok39394)
