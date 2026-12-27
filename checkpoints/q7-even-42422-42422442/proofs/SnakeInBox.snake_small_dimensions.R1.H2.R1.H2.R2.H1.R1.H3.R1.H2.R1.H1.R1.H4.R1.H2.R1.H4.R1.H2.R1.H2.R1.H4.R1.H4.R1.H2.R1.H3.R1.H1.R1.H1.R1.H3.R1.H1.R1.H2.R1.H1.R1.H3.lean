import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s29661 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3539287) (lf 155659) (lf 155659)) (node (lf 26940786647049) (lf 15033171996) (lf 26940786647049) (lf 26940786647049)) (node (lf 100948774286038799349235726) (lf 8265069198701746569292) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9224444023324234301610) (lf 8707628891700623392780) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1138699) (lf 107214597963804) (lf 1138699) (lf 1138699)) (node (lf 4228210727) (lf 1135012669817847838) (lf 4228210727) (lf 4228210727)) (node (lf 974931) (lf 116008006582286) (lf 974931) (lf 974931)) (node (lf 111225344864161882050265136) (lf 1098959680723943444) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 46731190509587) (lf 136352529645688) (lf 46731190509587) (lf 46731190509587)) (node (lf 31339772813337) (lf 109963242962996) (lf 31339772813337) (lf 31339772813337)) (node (lf 9224371956932425629850) (lf 1098994318696153126) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 13872496543863466033208) (lf 91263223595046) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 105014166282383) (lf 105563317501976) (lf 105014166282383) (lf 105014166282383)) (node (lf 13893165191) (lf 13690896460) (lf 13893165191) (lf 13893165191)) (node (lf 16443613413) (lf 15839518828) (lf 16443613413) (lf 16443613413)) (node (lf 3408153) (lf 15972810808) (lf 3408153) (lf 3408153)))) (node (node (node (lf 872488965) (lf 3342697) (lf 872488965) (lf 872488965)) (node (lf 127554691580040) (lf 112155823800348) (lf 127554691580040) (lf 127554691580040)) (node (lf 62127843434573) (lf 950337595827666952) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057823949) (lf 107761535320076) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1155085) (lf 105564056305694) (lf 1155085) (lf 1155085)) (node (lf 11289650596080848748562) (lf 8264952085320225423400) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 2023647) (lf 1004396185324437524) (lf 2023647) (lf 2023647)) (node (lf 16577896691) (lf 11141382182) (lf 16577896691) (lf 16577896691))) (node (node (lf 1677910023) (lf 756688302966538264) (lf 1677910023) (lf 1677910023)) (node (lf 173731159113772) (lf 1135012671294242868) (lf 173731159113772) (lf 173731159113772)) (node (lf 778319) (lf 127558314950704) (lf 778319) (lf 778319)) (node (lf 16980599019) (lf 1044928579018031146) (lf 16980599019) (lf 16980599019))) (node (node (lf 1008911880453079192) (lf 810734797835190300) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 99135754527527676485861384) (lf 131956428636256) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15503777959) (lf 1044923083607834632) (lf 15503777959) (lf 15503777959)) (node (lf 3326245) (lf 130857453863016) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11074183301) (lf 3449251) (lf 11074183301) (lf 11074183301)) (node (lf 3020251149) (lf 7600815249972386922526) (lf 3020251149) (lf 3020251149)) (node (lf 15101206735) (lf 1071979315988381704) (lf 15101206735) (lf 15101206735)) (node (lf 69826572574827) (lf 9529851918) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 43432789794823) (lf 1135007172595253302) (lf 43432789794823) (lf 43432789794823)) (node (lf 7852171315) (lf 1008911880922333224) (lf 7852171315) (lf 7852171315)) (node (lf 8120901657) (lf 127557510103144) (lf 8120901657) (lf 8120901657)) (node (lf 139104664576181) (lf 1062977066146562152) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 31337759301641) (lf 864783497632743448) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953567392) (lf 131953610063926) (lf 12953567392) (lf 12953567392)) (node (lf 8302034753247350751392) (lf 127557509644344) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 14093884496544902529118) (lf 134151828045866) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 125905692598437) (lf 1080956277062172700) (lf 125905692598437) (lf 125905692598437)) (node (lf 99740291179273090748661770) (lf 927853686309896268) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136905372803301) (lf 882780298319101960) (lf 136905372803301) (lf 136905372803301)) (lf 3244349))) (node (node (node (lf 9740205152082650513412) (lf 1597475) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 130303739076749) (lf 109961766567966) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728707) (lf 950367282910494732) (lf 1728707) (lf 1728707)) (node (lf 1080995317913796814) (lf 90169885884436) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 14027071629) (lf 16913031292) (lf 14027071629) (lf 14027071629)) (node (lf 1499191) (lf 9372062974519473537064) (lf 1499191) (lf 1499191)) (node (lf 1007643) (lf 1062965521542905892) (lf 1007643) (lf 1007643)) (node (lf 8523800631) (lf 855774093315014692) (lf 8523800631) (lf 8523800631))) (node (node (lf 972865490711117960) (lf 8264961083723387158552) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 97926681115943859833552900) (lf 9298276005921082507318) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925315) (lf 1062972121565462608) (lf 1925315) (lf 1925315)) (node (lf 3285391) (lf 1062963868517138480) (lf 3285391) (lf 3285391))) (node (node (lf 1035927981128999074) (lf 1116991671687872540) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 100344827939109294114947084) (lf 139650862661716) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1925227) (lf 6124985642184786214924) (lf 1925227) (lf 1925227)) (lf 3359055)))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 1204357) (lf 1204357)) (node (lf 57727112224777) (lf 17046683676) (lf 57727112224777) (lf 57727112224777)) (node (lf 131405666967695) (lf 8855446073854818779212) (lf 131405666967695) (lf 131405666967695)) (node (lf 68727060930605) (lf 801717702841729036) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 2885804043) (lf 13087801372) (lf 2885804043) (lf 2885804043)) (node (lf 7449600043) (lf 9150503881753393463326) (lf 7449600043) (lf 7449600043)) (node (lf 581655) (lf 122605076414478) (lf 581655) (lf 581655)) (node (lf 132507192107241) (lf 114359142055956) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 46731190509573) (lf 139651064529022) (lf 46731190509573) (lf 46731190509573)) (node (lf 66524279136281) (lf 123157382692916) (lf 66524279136281) (lf 66524279136281)) (node (lf 8389402717) (lf 1004407181917274154) (lf 8389402717) (lf 8389402717)) (node (lf 1121531563521933528) (lf 1071947978161651750) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 8191210140627843072142) (lf 1135012669415194648) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 57729259987013) (lf 139651667968076) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547813) (lf 16376389748) (lf 16443547813) (lf 16443547813)) (node (lf 3391773) (lf 8560226103384309628990) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483134469) (lf 3342701) (lf 2483134469) (lf 2483134469)) (node (lf 94569476931722) (lf 123151745450012) (lf 94569476931722) (lf 94569476931722)) (node (lf 53331750395977) (lf 950350789967396872) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507057627309) (lf 9003074034455920082956) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9887797121271134789636) (lf 13087604776) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 133602945179827) (lf 12886278184) (lf 133602945179827) (lf 133602945179827)) (node (lf 2023575) (lf 950367283447365652) (lf 2023575) (lf 2023575)) (node (lf 2007157) (lf 129753110380592) (lf 2007157) (lf 2007157))) (node (node (lf 3691241495) (lf 105563317043224) (lf 3691241495) (lf 3691241495)) (node (lf 8523341879) (lf 9371864822732938641460) (lf 8523341879) (lf 8523341879)) (node (lf 1827023) (lf 130856849883184) (lf 1827023) (lf 1827023)) (node (lf 8389615733) (lf 1062942977796014122) (lf 8389615733) (lf 8389615733))) (node (node (lf 417827) (lf 918821190502694940) (lf 417827) (lf 417827)) (node (lf 128106595131529) (lf 136355548954736) (lf 128106595131529) (lf 128106595131529)) (node (lf 66528037642313) (lf 738665108900970504) (lf 66528037642313) (lf 66528037642313)) (lf 3244337))) (node (node (node (lf 2617319431) (lf 3219847) (lf 2617319431) (lf 2617319431)) (node (lf 26941055082509) (lf 94568603549726) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027432137) (lf 950337596096102412) (lf 14027432137) (lf 14027432137)) (node (lf 7584211023) (lf 8781713106670514438158) (lf 7584211023) (lf 7584211023))) (node (node (lf 10671480967) (lf 1597632) (lf 10671480967) (lf 10671480967)) (node (lf 31339638464533) (lf 1144019869743693864) (lf 31339638464533) (lf 31339638464533)) (node (lf 16711885001) (lf 134154579869812) (lf 16711885001) (lf 16711885001)) (node (lf 139104664461493) (lf 15973220462) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10330573028832560988180) (lf 94568200896536) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1597507) (lf 900825490804768822) (lf 1597507) (lf 1597507)) (node (lf 942187) (lf 134154579509304) (lf 942187) (lf 942187)) (node (lf 115457101795695841518534718) (lf 127550328602672) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 125906229502117) (lf 11543085084) (lf 125906229502117) (lf 125906229502117)) (node (lf 15772278987) (lf 1117004870659801164) (lf 15772278987) (lf 15772278987)) (node (lf 136904835899561) (lf 9127198728) (lf 136904835899561) (lf 136904835899561)) (lf 3547567))) (node (node (node (lf 110511187370119) (lf 10939990040) (lf 110511187370119) (lf 110511187370119)) (node (lf 1062944631225090188) (lf 123155906297886) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 64327672045637) (lf 1071972719187050508) (lf 64327672045637) (lf 64327672045637)) (node (lf 1974385) (lf 8707610881700160389140) (lf 1974385) (lf 1974385))) (node (node (lf 114358739894408) (lf 109964250579016) (lf 114358739894408) (lf 114358739894408)) (node (lf 93696104703966975552176150) (lf 113261241024556) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1810635) (lf 14966620196) (lf 1810635) (lf 1810635)) (node (lf 16712130743) (lf 11006246948) (lf 16712130743) (lf 16712130743))) (node (node (lf 86871821664394) (lf 109961363914776) (lf 86871821664394) (lf 86871821664394)) (node (lf 1026932878649893058) (lf 1572948) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 8929278100447367282850) (lf 1098994321514725456) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3547567) (lf 15570108464) (lf 3547567) (lf 3547567))) (node (node (lf 1384489) (lf 105565330522140) (lf 1384489) (lf 1384489)) (node (lf 130306155323533) (lf 1117024661869101168) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449960523) (lf 8707529812508821061644) (lf 7449960523) (lf 7449960523)) (lf 3490127)))) (node (node (node (node (lf 1204359) (lf 3473761) (lf 1204359) (lf 1204359)) (node (lf 57728185999369) (lf 12885590044) (lf 57728185999369) (lf 57728185999369)) (node (lf 8781650092566125297862) (lf 1144037459110920276) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 110016824881924623630434348) (lf 936825693676109836) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 11476770955) (lf 123158389325852) (lf 11476770955) (lf 11476770955)) (node (lf 7449403407) (lf 8855446048566051340318) (lf 7449403407) (lf 7449403407)) (node (lf 1827033) (lf 1062965520066510862) (lf 1827033) (lf 1827033)) (node (lf 1085498367919587536) (lf 90170691289124) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 99516071190661) (lf 1008918479804039244) (lf 99516071190661) (lf 99516071190661)) (node (lf 66524279021593) (lf 139650057355316) (lf 66524279021593) (lf 66524279021593)) (node (lf 6241820701) (lf 14966669354) (lf 6241820701) (lf 6241820701)) (node (lf 136905708339416) (lf 11140530214) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 123705863954585) (lf 9150503878454858579992) (lf 123705863954585) (lf 123705863954585)) (node (lf 57729796874309) (lf 136353267253326) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040927463) (lf 8707493781512778776584) (lf 16040927463) (lf 16040927463)) (node (lf 3440927) (lf 129755526299716) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630814725) (lf 3457393) (lf 4630814725) (lf 4630814725)) (node (lf 128654337392778) (lf 1117015860944044060) (lf 128654337392778) (lf 128654337392778)) (node (lf 114912858317001) (lf 122604673695752) (lf 114912858317001) (lf 114912858317001)) (node (lf 139104127393965) (lf 8781316789903305113614) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 11610988677) (lf 1080971124496269356) (lf 11610988677) (lf 11610988677)) (node (lf 1089970077883973778) (lf 11274977320) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 5973385289) (lf 1098994317488193556) (lf 5973385289) (lf 5973385289)) (node (lf 68727597867061) (lf 129753110380600) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12282175639) (lf 1134990677302804504) (lf 12282175639) (lf 12282175639)) (node (lf 140200686117047) (lf 1144013269855010868) (lf 140200686117047) (lf 140200686117047)) (node (lf 12986944728738600517712) (lf 116010422566962) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 139104664527069) (lf 8560172049193664806954) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1466531) (lf 1144001175226662940) (lf 1466531) (lf 1466531)) (node (lf 8560226109437932765320) (lf 139654620758136) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 108807751488355205487820840) (lf 747672308692598792) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3277107))) (node (node (node (lf 11208302727) (lf 3506557) (lf 11208302727) (lf 11208302727)) (node (lf 59926672416781) (lf 810734799982854174) (lf 59926672416781) (lf 59926672416781)) (node (lf 132506252353737) (lf 1004392886252634124) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192090831) (lf 1062937482922655764) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 9597722761) (lf 1335380) (lf 9597722761) (lf 9597722761)) (node (lf 99517816152213) (lf 8855355982071061905448) (lf 99517816152213) (lf 99517816152213)) (node (lf 778333) (lf 1004393987374891044) (lf 778333) (lf 778333)) (node (lf 1117027414004498612) (lf 8560036937906308562980) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 84122774184073) (lf 7379508360984463310872) (lf 84122774184073) (lf 84122774184073)) (node (lf 1630403) (lf 1008911881861857334) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 1071979319612260414) (lf 1990885) (lf 1990885)) (node (lf 1148555360443678942) (lf 936853181466918960) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 8412526037914533249156) (lf 1080958476085461020) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 59928551710789) (lf 1008919579114340430) (lf 59928551710789) (lf 59928551710789)) (node (lf 132506789159081) (lf 7231979435594699227144) (lf 132506789159081) (lf 132506789159081)) (lf 3375433))) (node (node (node (lf 13490004101) (lf 900827138058944536) (lf 13490004101) (lf 13490004101)) (node (lf 3288686607) (lf 139648580960286) (lf 3288686607) (lf 3288686607)) (node (lf 102762089264516544363790356) (lf 14966423564) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856913489) (lf 8707628896098669903892) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3422724115) (lf 113262583201859) (lf 3422724115) (lf 3422724115)) (node (lf 135802505322675) (lf 138550008840236) (lf 135802505322675) (lf 135802505322675)) (node (lf 2056415) (lf 950357389050527782) (lf 2056415) (lf 2056415)) (node (lf 17114783927) (lf 1062939679261130788) (lf 17114783927) (lf 17114783927))) (node (node (lf 10478164980977407000588) (lf 123155503644696) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1026932878448541828) (lf 16913006716) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7315693637) (lf 1071984268823871592) (lf 7315693637) (lf 7315693637)) (node (lf 3178765) (lf 16375513136) (lf 3178765) (lf 3178765))) (node (node (lf 57727112241189) (lf 100061195714588) (lf 57727112241189) (lf 57727112241189)) (node (lf 8707800064226900869260) (lf 1144052856703139964) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16846266603) (lf 8707601870102859120652) (lf 16846266603) (lf 16846266603)) (lf 3424597)))) (node (node (node (node (lf 1597579) (lf 3228003) (lf 1597579) (lf 1597579)) (node (lf 128104447385737) (lf 139650862661660) (lf 128104447385737) (lf 128104447385737)) (node (lf 8781650092016033906830) (lf 14160748592) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104127639757) (lf 9395634188) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 13624270987) (lf 139651063988252) (lf 13624270987) (lf 13624270987)) (node (lf 7583703081) (lf 9298275992726942973982) (lf 7583703081) (lf 7583703081)) (node (lf 1728711) (lf 14966439950) (lf 1728711) (lf 1728711)) (node (lf 132507124957392) (lf 11007164452) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 98966046916740) (lf 1117015865977405536) (lf 98966046916740) (lf 98966046916740)) (node (lf 8389042221) (lf 105565196550196) (lf 8389042221) (lf 8389042221)) (node (lf 15101305037) (lf 122608297689136) (lf 15101305037) (lf 15101305037)) (node (lf 8523833459) (lf 93462246850602) (lf 8523833459) (lf 8523833459))) (node (node (lf 12953329817) (lf 8855446045267516456984) (lf 12953329817) (lf 12953329817)) (node (lf 99135754527527676485877828) (lf 16107044948) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577847527) (lf 639585917635510280) (lf 16577847527) (lf 16577847527)) (node (lf 3195173) (lf 129756331606096) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221568645) (lf 3252619) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131661) (lf 1144050653250650140) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085573321) (lf 1044951121154342920) (lf 123709085573321) (lf 123709085573321)) (node (lf 9298240007368015970476) (lf 8707610878401625505806) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 918828891447050372) (lf 13087719478) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 31339638579221) (lf 139649252048936) (lf 31339638579221) (lf 31339638579221)) (node (lf 8120967257) (lf 14966587440) (lf 8120967257) (lf 8120967257)) (node (lf 68727329169461) (lf 1044942876427747396) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12282224791) (lf 864778000074522648) (lf 12282224791) (lf 12282224791)) (node (lf 139650863194294) (lf 9371954894725486215220) (lf 139650863194294) (lf 139650863194294)) (node (lf 1585320401457315920) (lf 1098994319501459506) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 139105000063196) (lf 8707908131370195288106) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 88255274378863047984037892) (lf 900812289282998300) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663051) (lf 109964048367688) (lf 1663051) (lf 1663051)) (node (lf 132506789404841) (lf 7674611221371986198536) (lf 132506789404841) (lf 132506789404841)) (lf 3522871))) (node (node (node (lf 13356032135) (lf 3441023) (lf 13356032135) (lf 13356032135)) (node (lf 7315234829) (lf 864791194616905758) (lf 7315234829) (lf 7315234829)) (node (lf 8855446076609906966728) (lf 116007872364556) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 140203773485263) (lf 6567779561946705330196) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14026924169) (lf 16107044931) (lf 14026924169) (lf 14026924169)) (node (lf 99517749035156) (lf 1008898681950863400) (lf 99517749035156) (lf 99517749035156)) (node (lf 680011) (lf 116009483042852) (lf 680011) (lf 680011)) (node (lf 8523817079) (lf 7010528450110397169700) (lf 8523817079) (lf 8523817079))) (node (node (lf 7969714099905612644488) (lf 9371756720948718764056) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 55531042054213) (lf 9298059833138968330294) (lf 55531042054213) (lf 55531042054213)) (node (lf 1990887) (lf 1071972722945146948) (lf 1990887) (lf 1990887)) (node (lf 9408965512754617893054) (lf 1062957271447273520) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 100616656707719) (lf 900818886352863260) (lf 100616656707719) (lf 100616656707719)) (node (lf 59928820162573) (lf 123158187999316) (lf 59928820162573) (lf 59928820162573)) (node (lf 8855486620552901755048) (lf 114358336749576) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3162443))) (node (node (node (lf 13490135177) (lf 1080971123154092056) (lf 13490135177) (lf 13490135177)) (node (lf 7449485351) (lf 105563720155166) (lf 7449485351) (lf 7449485351)) (node (lf 729159) (lf 1004392886386851854) (lf 729159) (lf 729159)) (node (lf 62129722695729) (lf 1062930883168043028) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10403094675) (lf 123158390112352) (lf 10403094675) (lf 10403094675)) (node (lf 1107989974220161190) (lf 864791196093300788) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1728667) (lf 950367284655325222) (lf 1728667) (lf 1728667)) (node (lf 66528440393785) (lf 127554355527716) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10551960982613777399822) (lf 139648178307096) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 13893181639) (lf 123158724870216) (lf 13893181639) (lf 13893181639)) (node (lf 15906709733) (lf 1071986467847127148) (lf 15906709733) (lf 15906709733)) (node (lf 3326221) (lf 1044949469739221048) (lf 3326221) (lf 3326221))) (node (node (lf 31338833174537) (lf 13422362652) (lf 31338833174537) (lf 31338833174537)) (node (lf 1695823) (lf 8265069196502723313736) (lf 1695823) (lf 1695823)) (node (lf 16040943819) (lf 8781397853597086302220) (lf 16040943819) (lf 16040943819)) (lf 3359063))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3359067) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727649128485) (lf 16107044892) (lf 57727649128485) (lf 57727649128485)) (node (lf 100949364644900102929465358) (lf 8855365009061525962828) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1941613) (lf 8781415867995595816972) (lf 1941613) (lf 1941613))) (node (node (lf 1006739467) (lf 1335324) (lf 1006739467) (lf 1006739467)) (node (lf 2886000655) (lf 1144019869072605214) (lf 2886000655) (lf 2886000655)) (node (lf 679959) (lf 122605076348942) (lf 679959) (lf 679959)) (node (lf 13577312605488510795824) (lf 9932570644) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 29139004497941) (lf 138551351337084) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524279136309) (lf 112162266251316) (lf 66524279136309) (lf 66524279136309)) (node (lf 1810525) (lf 14161330214) (lf 1810525) (lf 1810525)) (node (lf 113643491687329514818043960) (lf 855775192826642470) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 8191075032088930599054) (lf 1008911879848591384) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8486430125394151096454) (lf 123158993305676) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906676933) (lf 15973638254) (lf 15906676933) (lf 15906676933)) (node (lf 3424537) (lf 16375513144) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1409359877) (lf 3195245) (lf 1409359877) (lf 1409359877)) (node (lf 127554691563656) (lf 1008918473160097820) (lf 127554691563656) (lf 127554691563656)) (node (lf 53331750412361) (lf 950340894362599432) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507057823917) (lf 114358605185036) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 42334217805837) (lf 107215269904414) (lf 42334217805837) (lf 42334217805837)) (node (lf 11289920813158069854242) (lf 100066832859176) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 1826967) (lf 116008409235476) (lf 1826967) (lf 1826967)) (node (lf 16443662515) (lf 93469226172458) (lf 16443662515) (lf 16443662515))) (node (node (lf 3691192343) (lf 774702701744455704) (lf 3691192343) (lf 3691192343)) (node (lf 1423205655460020252) (lf 1144019870549000244) (lf 1423205655460020252) (lf 1423205655460020252)) (node (lf 1040479) (lf 129756532932656) (lf 1040479) (lf 1040479)) (node (lf 17114816755) (lf 1062942977795948586) (lf 17114816755) (lf 17114816755))) (node (node (lf 303139) (lf 10603446300) (lf 303139) (lf 303139)) (node (lf 128106595147913) (lf 136354475212896) (lf 128106595147913) (lf 128106595147913)) (node (lf 9076870068535266164902) (lf 1062937482117349384) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162411) (lf 134156257230956) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221666949) (lf 3506553) (lf 13221666949) (lf 13221666949)) (node (lf 7315234859) (lf 8264898036627138740254) (lf 7315234859) (lf 7315234859)) (node (lf 16174948559) (lf 1098994316682887176) (lf 16174948559) (lf 16174948559)) (node (lf 7584211047) (lf 1071934784022183950) (lf 7584211047) (lf 7584211047))) (node (node (lf 5301854223) (lf 1135014320695902262) (lf 5301854223) (lf 5301854223)) (node (lf 3825639461) (lf 1080969474960392232) (lf 3825639461) (lf 3825639461)) (node (lf 15101272265) (lf 129756533358700) (lf 15101272265) (lf 15101272265)) (node (lf 139104933028069) (lf 1099005863165591656) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 31337759285257) (lf 8264898033328603856920) (lf 31337759285257) (lf 31337759285257)) (node (lf 1581246) (lf 136351656640566) (lf 1581246) (lf 1581246)) (node (lf 1013431976714764448) (lf 127558314950712) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 14093884496544902398014) (lf 97860293378096) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 99517145063557) (lf 1116985074618007580) (lf 99517145063557) (lf 99517145063557)) (node (lf 13893214411) (lf 112163071623244) (lf 13893214411) (lf 13893214411)) (node (lf 132506789388489) (lf 936823494652854280) (lf 132506789388489) (lf 132506789388489)) (lf 3277117))) (node (node (node (lf 10268778631) (lf 107212584484888) (lf 10268778631) (lf 10268778631)) (node (lf 95119165653132) (lf 112160789856286) (lf 95119165653132) (lf 95119165653132)) (node (lf 1990867) (lf 950373879980359692) (lf 1990867) (lf 1990867)) (node (lf 1144046262788374734) (lf 747678905225494548) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 14027071625) (lf 17046683683) (lf 14027071625) (lf 14027071625)) (node (lf 31339772796967) (lf 98967589650476) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608356753915930) (lf 1062972118612672548) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16712130803) (lf 936838887815643172) (lf 16712130803) (lf 16712130803))) (node (node (lf 2080612379) (lf 9150404799263056248856) (lf 2080612379) (lf 2080612379)) (node (lf 125907840344261) (lf 13423345736) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925283) (lf 1071971067906121808) (lf 1925283) (lf 1925283)) (node (lf 3293443) (lf 1071971067906097200) (lf 3293443) (lf 3293443))) (node (node (lf 1035920284480454790) (lf 1135006070465789980) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 130305886871693) (lf 1080987068757049440) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449976939) (lf 6272559594774731063308) (lf 7449976939) (lf 7449976939)) (lf 3408207)))) (node (node (node (node (lf 1335429) (lf 3375457) (lf 1335429) (lf 1335429)) (node (lf 31339370061833) (lf 109964048269340) (lf 31339370061833) (lf 31339370061833)) (node (lf 131405532717255) (lf 8855446074954330406990) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129722466349) (lf 76969572433932) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 5033287691) (lf 109964249595932) (lf 5033287691) (lf 5033287691)) (node (lf 7449436175) (lf 8265069173412979130398) (lf 7449436175) (lf 7449436175)) (node (lf 974871) (lf 1004407180038225934) (lf 974871) (lf 974871)) (node (lf 132507192107217) (lf 130851816718356) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 46732801187861) (lf 1008916280780783688) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339638497305) (lf 131953475846196) (lf 31339638497305) (lf 31339638497305)) (node (lf 6510321693) (lf 1004410480452206634) (lf 6510321693) (lf 6510321693)) (node (lf 136905708437736) (lf 11140464678) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 8191210140077751713934) (lf 1144019868669952024) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 40136939708425) (lf 13825114190) (lf 40136939708425) (lf 40136939708425)) (node (lf 15369543845) (lf 5460866824533992112136) (lf 15369543845) (lf 15369543845)) (node (lf 3440925) (lf 8781587035567761784900) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630618117) (lf 3285391) (lf 4630618117) (lf 4630618117)) (node (lf 128654404575394) (lf 136347495596060) (lf 128654404575394) (lf 128654404575394)) (node (lf 62127843418185) (lf 1004393985495842824) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104127590605) (lf 129751768203276) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11610988683) (lf 810742501865848876) (lf 11610988683) (lf 11610988683)) (node (lf 133602810945683) (lf 109962437656616) (lf 133602810945683) (lf 133602810945683)) (node (lf 9076798002143725928598) (lf 1044951121959649300) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 66528306159701) (lf 1310768) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10268893331) (lf 83568521084952) (lf 10268893331) (lf 10268893331)) (node (lf 69823216672799) (lf 9298086853637220974644) (lf 69823216672799) (lf 69823216672799)) (node (lf 2089183) (lf 134154579509296) (lf 2089183) (lf 2089183)) (node (lf 8389566573) (lf 11408965674) (lf 8389566573) (lf 8389566573))) (node (node (lf 1351843) (lf 86867055984668) (lf 1351843) (lf 1351843)) (node (lf 128107132035209) (lf 138554572243056) (lf 128107132035209) (lf 128107132035209)) (node (lf 66528037642281) (lf 8560027915313891016712) (lf 66528037642281) (lf 66528037642281)) (lf 3260721))) (node (node (node (lf 1543626759) (lf 3375485) (lf 1543626759) (lf 1543626759)) (node (lf 59926672416805) (lf 9371720695450234617886) (lf 59926672416805) (lf 59926672416805)) (node (lf 132506252353741) (lf 1004380791624548364) (lf 132506252353741) (lf 132506252353741)) (node (lf 8523735143) (lf 87970862727188) (lf 8523735143) (lf 8523735143))) (node (node (lf 13892706439) (lf 13423370312) (lf 13892706439) (lf 13892706439)) (node (lf 3557072917) (lf 7527172394363048755240) (lf 3557072917) (lf 3557072917)) (node (lf 14564270233) (lf 1310803) (lf 14564270233) (lf 14564270233)) (node (lf 1135043461982863588) (lf 16375873652) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 84628054252196339615170568) (lf 9371720692151699734552) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 565315) (lf 918839889314283574) (lf 565315) (lf 565315)) (node (lf 106994141370981130044981282) (lf 1728568) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 140204578889967) (lf 129749620293680) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 6641602578041397330052) (lf 900814488306286620) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13893197963) (lf 1135019269169315916) (lf 13893197963) (lf 13893197963)) (node (lf 128108474212521) (lf 855758700152291336) (lf 128108474212521) (lf 128108474212521)) (lf 3227973))) (node (node (node (lf 110512261111943) (lf 13087473688) (lf 110512261111943) (lf 110512261111943)) (node (lf 129753983254668) (lf 131951999451166) (lf 129753983254668) (lf 129753983254668)) (node (lf 51132995510293) (lf 1071979316256817164) (lf 51132995510293) (lf 51132995510293)) (node (lf 62129856946281) (lf 8781397857995132813332) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 114359947870348) (lf 112163273834572) (lf 114359947870348) (lf 114359947870348)) (node (lf 93696104730989123407757334) (lf 11543412780) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2056413) (lf 1004396186532397094) (lf 2056413) (lf 2056413)) (node (lf 17114783987) (lf 9002812838871671652388) (lf 17114783987) (lf 17114783987))) (node (node (lf 1946378261) (lf 112160387203096) (lf 1946378261) (lf 1946378261)) (node (lf 918844288368394372) (lf 15033958496) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1876069) (lf 14161674320) (lf 1876069) (lf 1876069)) (node (lf 3178761) (lf 1099008059235991600) (lf 3178761) (lf 3178761))) (node (node (lf 26940786663461) (lf 900819985864507420) (lf 26940786663461) (lf 26940786663461)) (node (lf 130305886822541) (lf 1135039060378615920) (lf 130305886822541) (lf 130305886822541)) (node (lf 8255266859) (lf 10738565132) (lf 8255266859) (lf 8255266859)) (lf 3539279)))) (node (node (node (node (lf 1597575) (lf 3490145) (lf 1597575) (lf 1597575)) (node (lf 92919941079177) (lf 123158187999260) (lf 92919941079177) (lf 92919941079177)) (node (lf 8191291231262545068174) (lf 1135043453861691476) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104396091627) (lf 1044912086343614476) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13624254603) (lf 136352529055772) (lf 13624254603) (lf 13624254603)) (node (lf 7449600015) (lf 9150593953745941037086) (lf 7449600015) (lf 7449600015)) (node (lf 1777863) (lf 1071972719321268238) (lf 1777863) (lf 1777863)) (node (lf 132507124990184) (lf 90170691354660) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 810731505810817156) (lf 1080976073842098252) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11511308765289750364184) (lf 900825490670551092) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 8389369933) (lf 116010422517808) (lf 8389369933) (lf 8389369933)) (node (lf 136905574121688) (lf 114360350015526) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 12953329823) (lf 8265069170114444247064) (lf 12953329823) (lf 12953329823)) (node (lf 44535120437257) (lf 138552290541646) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577798375) (lf 76974940848136) (lf 16577798375) (lf 16577798375)) (node (lf 3473695) (lf 130855037943876) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9463472261) (lf 3482023) (lf 9463472261) (lf 9463472261)) (node (lf 1417261) (lf 1135030259721961500) (lf 1417261) (lf 1417261)) (node (lf 123709085573325) (lf 116007603994632) (lf 123709085573325) (lf 123709085573325)) (node (lf 9298240007368016167116) (lf 1062937482520002574) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 13758472325) (lf 819754099167117364) (lf 13758472325) (lf 13758472325)) (node (lf 1089971177395601554) (lf 123156577386536) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8120901717) (lf 14161182740) (lf 8120901717) (lf 8120901717)) (node (lf 66528306045013) (lf 1310776) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10671546515) (lf 1143997876691763224) (lf 10671546515) (lf 10671546515)) (node (lf 140200686117023) (lf 8855446060660679245876) (lf 140200686117023) (lf 140200686117023)) (node (lf 12986944728738600517712) (lf 1044951123972915250) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1139548161054703836) (lf 107763548586026) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1351717) (lf 819747494782369820) (lf 1351717) (lf 1351717)) (node (lf 8560262138234951729288) (lf 139654889193596) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 108807456308923179341512744) (lf 8560036922513145774088) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3359031))) (node (node (node (lf 13355786375) (lf 3359103) (lf 13355786375) (lf 13355786375)) (node (lf 3020201997) (lf 8264952079822667284510) (lf 3020201997) (lf 3020201997)) (node (lf 15101206729) (lf 950350790235832332) (lf 15101206729) (lf 15101206729)) (node (lf 140203907735783) (lf 10738630676) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10805698701) (lf 1597524) (lf 10805698701) (lf 10805698701)) (node (lf 134702322573477) (lf 8265069178910537269288) (lf 134702322573477) (lf 134702322573477)) (node (lf 761931) (lf 1004396186398179364) (lf 761931) (lf 761931)) (node (lf 1135041812513980596) (lf 91270471270436) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 88520954912905) (lf 7600869289869380583448) (lf 88520954912905) (lf 88520954912905)) (node (lf 1663171) (lf 1080969475899916342) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 14161526846) (lf 1876163) (lf 1876163)) (node (lf 1148555360443547838) (lf 1062953972912341040) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 8412526040113556504708) (lf 1144008871808172060) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 42336231399437) (lf 1080977173152399438) (lf 42336231399437) (lf 42336231399437)) (node (lf 136904835670185) (lf 8560145008904202862600) (lf 136904835670185) (lf 136904835670185)) (lf 3408201))) (node (node (node (lf 92919001325701) (lf 918841536568459288) (lf 92919001325701) (lf 92919001325701)) (node (lf 7449485355) (lf 900825489194156062) (lf 7449485355) (lf 7449485355)) (node (lf 102762974726248130400632852) (lf 950340894765252622) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856913457) (lf 801722100888240148) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3422740499) (lf 12886237268) (lf 3422740499) (lf 3422740499)) (node (lf 105015642742935) (lf 139649520484396) (lf 105015642742935) (lf 105015642742935)) (node (lf 1826971) (lf 116009617260582) (lf 1826971) (lf 1826971)) (node (lf 16577781943) (lf 1098968476816965668) (lf 16577781943) (lf 16577781943))) (node (node (lf 1302559) (lf 131951596797976) (lf 1302559) (lf 1302559)) (node (lf 1630279) (lf 17047224446) (lf 1630279) (lf 1630279)) (node (lf 7315693605) (lf 1099005866588143720) (lf 7315693605) (lf 7315693605)) (node (lf 3195149) (lf 882803388063350834) (lf 3195149) (lf 3195149))) (node (node (lf 31339370061863) (lf 1008906378532012060) (lf 31339370061863) (lf 31339370061863)) (node (lf 8707854109071898132620) (lf 7600977402648716738632) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906726091) (lf 90169349013516) (lf 15906726091) (lf 15906726091)) (lf 3473749)))) (node (node (node (node (lf 1335443) (lf 3260771) (lf 1335443) (lf 1335443)) (node (lf 92919873962120) (lf 927851479636181020) (lf 92919873962120) (lf 92919873962120)) (node (lf 1712209) (lf 14160748600) (lf 1712209) (lf 1712209)) (node (lf 139104127639725) (lf 1062926485121597452) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11476885643) (lf 10603487262) (lf 11476885643) (lf 11476885643)) (node (lf 62125695672361) (lf 94569274638376) (lf 62125695672361) (lf 62125695672361)) (node (lf 2023635) (lf 116009215361044) (lf 2023635) (lf 2023635)) (node (lf 132506990739664) (lf 91270202982438) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 98966248267908) (lf 1135030264486920288) (lf 98966248267908) (lf 98966248267908)) (node (lf 8389042205) (lf 1008911881727639604) (lf 8389042205) (lf 8389042205)) (node (lf 16980386013) (lf 116011630624816) (lf 16980386013) (lf 16980386013)) (node (lf 8523833451) (lf 855777391849898026) (lf 8523833451) (lf 8523833451))) (node (node (lf 15100813465) (lf 9150593950447406153752) (lf 15100813465) (lf 15100813465)) (node (lf 99135164195684672269221896) (lf 16643981396) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040911047) (lf 6124985639985762959368) (lf 16040911047) (lf 16040911047)) (node (lf 3227941) (lf 9003083079038570184784) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10000375941) (lf 3375481) (lf 10000375941) (lf 10000375941)) (node (lf 59926672416811) (lf 1144052852273938460) (lf 59926672416811) (lf 59926672416811)) (node (lf 132505178595529) (lf 1062965519663857672) (lf 132505178595529) (lf 132505178595529)) (node (lf 9298226494919463764140) (lf 93468018163726) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1171471) (lf 105565331415094) (lf 1171471) (lf 1171471)) (node (lf 64325255864371) (lf 900825489865244712) (lf 64325255864371) (lf 64325255864371)) (node (lf 6510288921) (lf 14161281080) (lf 6510288921) (lf 6510288921)) (node (lf 112434676557187077582389300) (lf 13154648132) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 12282159239) (lf 9150296712871999160344) (lf 12282159239) (lf 12282159239)) (node (lf 1144019871287656606) (lf 12886392886) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 123709890961569) (lf 14161428530) (lf 123709890961569) (lf 123709890961569)) (node (lf 1139548161054703836) (lf 127554758180906) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 88255274414894044026257412) (lf 918826688060915740) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5302231115) (lf 1008916280579457096) (lf 5302231115) (lf 5302231115)) (node (lf 136904835915977) (lf 8560054936911655288840) (lf 136904835915977) (lf 136904835915977)) (lf 3178809))) (node (node (node (lf 7305658333200028598407) (lf 3473791) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 95119232770189) (lf 819741999237611550) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728595) (lf 122604942131212) (lf 1728595) (lf 1728595)) (node (lf 140203773452495) (lf 738671706507608084) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14027071631) (lf 16107724912) (lf 14027071631) (lf 14027071631)) (node (lf 134152566751396) (lf 8855446054063609479208) (lf 134152566751396) (lf 134152566751396)) (node (lf 1007699) (lf 122606552809508) (lf 1007699) (lf 1007699)) (node (lf 8121147447) (lf 8707628904894762926116) (lf 8121147447) (lf 8121147447))) (node (node (lf 972865490711134356) (lf 100065759117336) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 46734143692805) (lf 1008906378532257846) (lf 46734143692805) (lf 46734143692805)) (node (lf 1892547) (lf 1098994320709419076) (lf 1892547) (lf 1892547)) (node (lf 3162371) (lf 1071964470836232240) (lf 3162371) (lf 3162371))) (node (node (lf 127005875314855) (lf 918833285130780700) (lf 127005875314855) (lf 127005875314855)) (node (lf 59928551661581) (lf 131954281152596) (lf 59928551661581) (lf 59928551661581)) (node (lf 9150634525732254580904) (lf 129751499767816) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3375437))) (node (node (node (lf 13490266249) (lf 1135014318682636312) (lf 13490266249) (lf 13490266249)) (node (lf 4228259855) (lf 1008911880251244574) (lf 4228259855) (lf 4228259855)) (node (lf 974937) (lf 950350790370050062) (lf 974937) (lf 974937)) (node (lf 62129722499121) (lf 1071938082557001748) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12013707411) (lf 131954281152547) (lf 12013707411) (lf 12013707411)) (node (lf 1107989974220161174) (lf 7600878312461798129716) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 2056395) (lf 950373881725190182) (lf 2056395) (lf 2056395)) (node (lf 66528306077753) (lf 129753378816036) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10551960982613777367054) (lf 900825488791502872) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 15503794375) (lf 131954818023496) (lf 15503794375) (lf 15503794375)) (node (lf 16443580645) (lf 1071986468652433516) (lf 16443580645) (lf 16443580645)) (node (lf 3391763) (lf 1062963868517138488) (lf 3391763) (lf 3391763))) (node (node (lf 57728185999399) (lf 13690830876) (lf 57728185999399) (lf 57728185999399)) (node (lf 61028331806735) (lf 8855365006862502707272) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040943787) (lf 765688905688498188) (lf 16040943787) (lf 16040943787)) (lf 3408215))))) (node (node (node (node (node (lf 1106053) (lf 3391835) (lf 1106053) (lf 1106053)) (node (lf 31338833158153) (lf 16643981340) (lf 31338833158153) (lf 31338833158153)) (node (lf 100949364644900102929432590) (lf 1117004865827668044) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727060930661) (lf 9002776796880513089548) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 2885787659) (lf 1597468) (lf 2885787659) (lf 2885787659)) (node (lf 7449436199) (lf 8265042151815214858270) (lf 7449436199) (lf 7449436199)) (node (lf 778311) (lf 950357387439915022) (lf 778311) (lf 778311)) (node (lf 13577312605488242360368) (lf 7674728321559367811092) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 46731190542357) (lf 138551552901244) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339772715033) (lf 113261777895476) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510321749) (lf 14966636582) (lf 6510321749) (lf 6510321749)) (node (lf 13872496543862660726840) (lf 936839987327270950) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 8191210140627843104918) (lf 1080969473886650392) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1646665) (lf 136353133035596) (lf 1646665) (lf 1646665)) (node (lf 15906676901) (lf 15973736558) (lf 15906676901) (lf 15906676901)) (node (lf 3490073) (lf 7674728344649111994430) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483101701) (lf 3244397) (lf 2483101701) (lf 2483101701)) (node (lf 1400875) (lf 1117004865827602460) (lf 1400875) (lf 1400875)) (node (lf 62127843434569) (lf 116009215262728) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104396091597) (lf 8707908114877520871436) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 9887652997285959254020) (lf 900827138461597726) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11289920812058490978322) (lf 864791195287994408) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 2023623) (lf 122605479002132) (lf 2023623) (lf 2023623)) (node (lf 16577880243) (lf 11409817642) (lf 16577880243) (lf 16577880243))) (node (node (lf 2080563219) (lf 810731499300290584) (lf 2080563219) (lf 2080563219)) (node (lf 1564735) (lf 8265042163909842763828) (lf 1564735) (lf 1564735)) (node (lf 778271) (lf 129757338239024) (lf 778271) (lf 778271)) (node (lf 17114816747) (lf 1098971775351783466) (lf 17114816747) (lf 17114816747))) (node (node (lf 319523) (lf 105563719712796) (lf 319523) (lf 319523)) (node (lf 128107132035269) (lf 138553498501216) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908841) (lf 10738532360) (lf 1908841) (lf 1908841)) (node (lf 3244331) (lf 134156391448686) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221798021) (lf 3539321) (lf 13221798021) (lf 13221798021)) (node (lf 59926403964941) (lf 9150341752166807830558) (lf 59926403964941) (lf 59926403964941)) (node (lf 123709085556937) (lf 14161084424) (lf 123709085556937) (lf 123709085556937)) (node (lf 69826572574799) (lf 9529917454) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10671480971) (lf 1572899) (lf 10671480971) (lf 10671480971)) (node (lf 3825639445) (lf 1116998271979421736) (lf 3825639445) (lf 3825639445)) (node (lf 16711950553) (lf 129757338665068) (lf 16711950553) (lf 16711950553)) (node (lf 139104933028021) (lf 15570567272) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10330428896601853558792) (lf 9371702677753190219800) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953567392) (lf 138550679928886) (lf 12953567392) (lf 12953567392)) (node (lf 1013431976714698912) (lf 129756532932664) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 14093884496544365527102) (lf 104457765847088) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 125906229469349) (lf 1134999473395925020) (lf 125906229469349) (lf 125906229469349)) (node (lf 15772262603) (lf 1008918479602712652) (lf 15772262603) (lf 15772262603)) (node (lf 132506789388457) (lf 1044909887320358920) (lf 132506789388457) (lf 132506789388457)) (lf 3309885))) (node (node (node (lf 11342520455) (lf 810737553325326360) (lf 11342520455) (lf 11342520455)) (node (lf 129753983303844) (lf 113260301500446) (lf 129753983303844) (lf 129753983303844)) (node (lf 1728659) (lf 1044951121422778380) (lf 1728659) (lf 1728659)) (node (lf 1144046262788341966) (lf 747678905762365460) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 87970460827784) (lf 17046683715) (lf 87970460827784) (lf 87970460827784)) (node (lf 65424767508531) (lf 100067101294636) (lf 65424767508531) (lf 65424767508531)) (node (lf 1827037) (lf 1071972720797663268) (lf 1827037) (lf 1827037)) (node (lf 17114800375) (lf 1044925280483147812) (lf 17114800375) (lf 17114800375))) (node (node (lf 10671579283) (lf 9371765728147973521432) (lf 10671579283) (lf 10671579283)) (node (lf 112713432342661) (lf 13691781196) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990851) (lf 1071972723750453328) (lf 1990851) (lf 1990851)) (node (lf 3350935) (lf 13959299120) (lf 3350935) (lf 3350935))) (node (node (lf 8486322021408760414342) (lf 1144013269854748700) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 130306155323589) (lf 1135030264285593696) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315742763) (lf 666609713886167052) (lf 7315742763) (lf 7315742763)) (lf 3440975)))) (node (node (node (node (lf 1597573) (lf 3408225) (lf 1597573) (lf 1597573)) (node (lf 57728186064937) (lf 112163071557660) (lf 57728186064937) (lf 57728186064937)) (node (lf 131405532717199) (lf 9371954909019137376334) (lf 131405532717199) (lf 131405532717199)) (node (lf 68726792233005) (lf 855760899175481356) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9597722763) (lf 10939432988) (lf 9597722763) (lf 9597722763)) (node (lf 4228177935) (lf 1116979577060229150) (lf 4228177935) (lf 4228177935)) (node (lf 103367511432038938879508502) (lf 1004417075643023374) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 132507192074449) (lf 134150351650836) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 83418980840614172431630340) (lf 1135017070347386952) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 66524279119913) (lf 136351522422836) (lf 66524279119913) (lf 66524279119913)) (node (lf 6241820749) (lf 1071979318270083114) (lf 6241820749) (lf 6241820749)) (node (lf 136905708437720) (lf 855775192826708006) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10805829785) (lf 8265042148516679974936) (lf 10805829785) (lf 10805829785)) (node (lf 57729796874311) (lf 123159127523406) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892455) (lf 6124949611188743929864) (lf 1892455) (lf 1892455)) (node (lf 3359007) (lf 9002947964452679057476) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483200005) (lf 3375473) (lf 2483200005) (lf 2483200005)) (node (lf 1053936882281627786) (lf 138546787287068) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 62128917192781) (lf 1004396184519131144) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104127590573) (lf 134149814779916) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13758472331) (lf 13087637548) (lf 13758472331) (lf 13758472331)) (node (lf 1089971177462849698) (lf 112161460944936) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 1777753) (lf 1062965520469164052) (lf 1777753) (lf 1777753)) (node (lf 68727329415253) (lf 11946688562) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10671562903) (lf 1008889885857382424) (lf 10671562903) (lf 10671562903)) (node (lf 8523341855) (lf 1008905279020630068) (lf 8523341855) (lf 8523341855)) (node (lf 1826975) (lf 1728560) (lf 1826975) (lf 1826975)) (node (lf 14020088513050675347548) (lf 8707718980185845383210) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1368227) (lf 1116979577059786780) (lf 1368227) (lf 1368227)) (node (lf 8560262142083443769540) (lf 139654083887216) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129453998121) (lf 90169080578056) (lf 62129453998121) (lf 62129453998121)) (lf 3162419))) (node (node (node (lf 4764852231) (lf 3391869) (lf 4764852231) (lf 4764852231)) (node (lf 3288702989) (lf 98966650126366) (lf 3288702989) (lf 3288702989)) (node (lf 15101206733) (lf 950340894631034892) (lf 15101206733) (lf 15101206733)) (node (lf 8523735119) (lf 87970862792724) (lf 8523735119) (lf 8523735119))) (node (node (lf 13892837519) (lf 13691805772) (lf 13892837519) (lf 13892837519)) (node (lf 7852171301) (lf 8265042157312772997160) (lf 7852171301) (lf 7852171301)) (node (lf 16711884953) (lf 1728672) (lf 16711884953) (lf 16711884953)) (node (lf 9298276040563618513076) (lf 747687701318516772) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10330573028832560988168) (lf 98966247473176) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 614467) (lf 927847088569040950) (lf 614467) (lf 614467)) (node (lf 1892581) (lf 1826872) (lf 1892581) (lf 1892581)) (node (lf 140204578824383) (lf 130849266139184) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 8412526040113757855906) (lf 918828887084204060) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8634004080183119200394) (lf 1144026468424073292) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136905372803273) (lf 1044909887320424456) (lf 136905372803273) (lf 136905372803273)) (lf 3293509))) (node (node (node (lf 10268778629) (lf 105564056256536) (lf 10268778629) (lf 10268778629)) (node (lf 3288686631) (lf 136350046027806) (lf 3288686631) (lf 3288686631)) (node (lf 64327135043605) (lf 1098994316951322636) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946257) (lf 765693303735009300) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 114359947870344) (lf 113262583201827) (lf 114359947870344) (lf 114359947870344)) (node (lf 105015642841255) (lf 123156845821996) (lf 105015642841255) (lf 105015642841255)) (node (lf 1810587) (lf 116009617195046) (lf 1810587) (lf 1810587)) (node (lf 16577880247) (lf 97867541135396) (lf 16577880247) (lf 16577880247))) (node (node (lf 1946378253) (lf 113259898847256) (lf 1946378253) (lf 1946378253)) (node (lf 8412634141899923931268) (lf 16107700336) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315726437) (lf 1062977069569114216) (lf 7315726437) (lf 7315726437)) (node (lf 3293449) (lf 15838576688) (lf 3293449) (lf 3293449))) (node (node (lf 31338833174565) (lf 918834384642424860) (lf 31338833174565) (lf 31338833174565)) (node (lf 8707854109071898132676) (lf 1144046259633373296) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7181262891) (lf 6272631652368769122316) (lf 7181262891) (lf 7181262891)) (lf 3375445)))) (node (node (node (node (lf 1204363) (lf 3514795) (lf 1204363) (lf 1204363)) (node (lf 128104447402149) (lf 131954281152540) (lf 128104447402149) (lf 128104447402149)) (node (lf 8781650092566125297806) (lf 9298276029010826690656) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507057873101) (lf 1062926485121531916) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10403045515) (lf 138549404860444) (lf 10403045515) (lf 10403045515)) (node (lf 3288703017) (lf 9298167906335885885470) (lf 3288703017) (lf 3288703017)) (node (lf 2023641) (lf 1071979316391034894) (lf 2023641) (lf 2023641)) (node (lf 1085498367919587536) (lf 1044925284241702948) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 83572884127876) (lf 123158389325908) (lf 83572884127876) (lf 83572884127876)) (node (lf 11511308765289750265880) (lf 918839889180065844) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 6241755165) (lf 14160429104) (lf 6241755165) (lf 6241755165)) (node (lf 2056315) (lf 8781713119864653971494) (lf 2056315) (lf 2056315))) (node (node (lf 15100813471) (lf 1008889885857841176) (lf 15100813471) (lf 15100813471)) (node (lf 57729259970569) (lf 139651802185806) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257863) (lf 6124958618387998687240) (lf 15638257863) (lf 15638257863)) (node (lf 3490079) (lf 134153572876356) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10000343173) (lf 3506545) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131685) (lf 1144037459110920220) (lf 26941055131685) (lf 26941055131685)) (node (lf 132505178595533) (lf 122604673761288) (lf 132505178595533) (lf 132505178595533)) (node (lf 9298240007368016167084) (lf 747675606690611214) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 13758734477) (lf 12080930868) (lf 13758734477) (lf 13758734477)) (node (lf 1482805) (lf 136350717116456) (lf 1482805) (lf 1482805)) (node (lf 5973385241) (lf 122606687879206) (lf 5973385241) (lf 5973385241)) (node (lf 66528305913909) (lf 1071961175657136190) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12282159251) (lf 6641539518842936737816) (lf 12282159251) (lf 12282159251)) (node (lf 140200551833759) (lf 9150593965840568942644) (lf 140200551833759) (lf 140200551833759)) (node (lf 1585320401457348696) (lf 1062965522482430002) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 139105000128748) (lf 8560226092389193351210) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 88253503491431971867082756) (lf 11274616860) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8560262142083443769480) (lf 918844288031883336) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136905372803303) (lf 765686706665242632) (lf 136905372803303) (lf 136905372803303)) (lf 3424567))) (node (node (node (lf 11208351879) (lf 3383707) (lf 11208351879) (lf 11208351879)) (node (lf 7315234853) (lf 9371756724247253647390) (lf 7315234853) (lf 7315234853)) (node (lf 16174948553) (lf 1004393985764278284) (lf 16174948553) (lf 16174948553)) (node (lf 132507192058063) (lf 6272631656766815633428) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14026924173) (lf 15033983072) (lf 14026924173) (lf 14026924173)) (node (lf 134702322573461) (lf 9150512894450206359592) (lf 134702322573461) (lf 134702322573461)) (node (lf 1007709) (lf 116009482977316) (lf 1007709) (lf 1007709)) (node (lf 1135043461982748852) (lf 765702099828031524) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 119307280490633) (lf 8264952076524132401176) (lf 119307280490633) (lf 119307280490633)) (node (lf 1613893) (lf 1116998272918945846) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 1062965523690389572) (lf 1876131) (lf 1876131)) (node (lf 1148555359906676926) (lf 936856480001851440) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1368103) (lf 12080021532) (lf 1368103) (lf 1368103)) (node (lf 59928820162629) (lf 1135020368680943694) (lf 59928820162629) (lf 59928820162629)) (node (lf 9150666052579048063176) (lf 7674728314962298044424) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3424585))) (node (node (node (lf 110511187370117) (lf 107212584943640) (lf 110511187370117) (lf 110511187370117)) (node (lf 4228259879) (lf 918839887703670814) (lf 4228259879) (lf 4228259879)) (node (lf 102762974708232082422267924) (lf 122606285078542) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 62129856716849) (lf 81367618945044) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3422773267) (lf 13087801428) (lf 3422773267) (lf 3422773267)) (node (lf 135802505322663) (lf 9371954890327439704108) (lf 135802505322663) (lf 135802505322663)) (node (lf 1728715) (lf 122606687027238) (lf 1728715) (lf 1728715)) (node (lf 9372063017957968363702) (lf 11006312484) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10551960965571011592206) (lf 136349643374616) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 5302198343) (lf 113263120072776) (lf 5302198343) (lf 5302198343)) (node (lf 7852564549) (lf 15570985064) (lf 7852564549) (lf 7852564549)) (node (lf 3244301) (lf 11945836594) (lf 3244301) (lf 3244301))) (node (node (lf 26940786663433) (lf 1135007169977434140) (lf 26940786663433) (lf 26940786663433)) (node (lf 8707854107422429315212) (lf 8265060189303468556360) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726059) (lf 6272640659568023879692) (lf 15906726059) (lf 15906726059)) (lf 3490133)))) (node (node (node (node (lf 1597587) (lf 3309923) (lf 1597587) (lf 1597587)) (node (lf 127554691580068) (lf 109956800512028) (lf 127554691580068) (lf 127554691580068)) (node (lf 44535523156041) (lf 950336496316022792) (lf 44535523156041) (lf 44535523156041)) (node (lf 130307900154029) (lf 9395699724) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13624500363) (lf 10940039198) (lf 13624500363) (lf 13624500363)) (node (lf 1369155862660481064) (lf 98967321215016) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 1728663) (lf 950349691261059092) (lf 1728663) (lf 1728663)) (node (lf 7852679219) (lf 855775199403425830) (lf 7852679219) (lf 7852679219))) (node (node (lf 1237015) (lf 1144037463741677664) (lf 1237015) (lf 1237015)) (node (lf 8388976669) (lf 1080969475765698612) (lf 8388976669) (lf 8388976669)) (node (lf 16980353229) (lf 116012436029488) (lf 16980353229) (lf 16980353229)) (node (lf 17114833147) (lf 882798990016774186) (lf 17114833147) (lf 17114833147))) (node (node (lf 123708011454617) (lf 9371954879332323426328) (lf 123708011454617) (lf 123708011454617)) (node (lf 99135754527523827993837576) (lf 16912449620) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16040911015) (lf 666607515399782408) (lf 16040911015) (lf 16040911015)) (node (lf 3260709) (lf 130855843250256) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11074117765) (lf 3408249) (lf 11074117765) (lf 11074117765)) (node (lf 3020251173) (lf 92369580261406) (lf 3020251173) (lf 3020251173)) (node (lf 14027448521) (lf 1062972116733624328) (lf 14027448521) (lf 14027448521)) (node (lf 9298240007367613317292) (lf 78069084061710) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 2080497675) (lf 107215270101046) (lf 2080497675) (lf 2080497675)) (node (lf 3557187621) (lf 927847087629516840) (lf 3557187621) (lf 3557187621)) (node (lf 8120901705) (lf 122608298491966) (lf 8120901705) (lf 8120901705)) (node (lf 139104933028083) (lf 1044949473497514064) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 6715326495144419672198) (lf 9371657641756916432920) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 139650863194270) (lf 12214501430) (lf 139650863194270) (lf 139650863194270)) (node (lf 123709622460577) (lf 116011630624824) (lf 123709622460577) (lf 123709622460577)) (node (lf 139104597410012) (lf 129753781469226) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 99517413531813) (lf 92364614205468) (lf 99517413531813) (lf 99517413531813)) (node (lf 7181295691) (lf 1080973874617516104) (lf 7181295691) (lf 7181295691)) (node (lf 136904835915945) (lf 93467615510536) (lf 136904835915945) (lf 136904835915945)) (lf 3227961))) (node (node (node (lf 1122313) (lf 3506559) (lf 1122313) (lf 1122313)) (node (lf 130303739125925) (lf 8264961087021922041886) (lf 130303739125925) (lf 130303739125925)) (node (lf 696403) (lf 116007872430092) (lf 696403) (lf 696403)) (node (lf 9372026984762366017742) (lf 8707601874500905631764) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10805682313) (lf 16644595832) (lf 10805682313) (lf 10805682313)) (node (lf 134152566751380) (lf 9150593959243499175976) (lf 134152566751380) (lf 134152566751380)) (node (lf 1007691) (lf 1044951123033391140) (lf 1007691) (lf 1007691)) (node (lf 8523800691) (lf 93469494558756) (lf 8523800691) (lf 8523800691))) (node (node (lf 972861642219094152) (lf 864791194214252568) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 97926681079912863791333380) (lf 9298167919530025418806) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892515) (lf 14161576004) (lf 1892515) (lf 1892515)) (node (lf 3227907) (lf 13153894448) (lf 3227907) (lf 3227907))) (node (node (lf 127004935774343) (lf 98961684070428) (lf 127004935774343) (lf 127004935774343)) (node (lf 100344827939109294114947140) (lf 136352327729236) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9150666052579047833768) (lf 6124958620587021942796) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3391821))) (node (node (node (lf 110512261243017) (lf 1144021517937393688) (lf 110512261243017) (lf 110512261243017)) (node (lf 7449600049) (lf 1080969474289303582) (lf 7449600049) (lf 7449600049)) (node (lf 729111) (lf 1004393985898496014) (lf 729111) (lf 729111)) (node (lf 62129454063665) (lf 9002812830075578630164) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7748434236364146507923) (lf 131954281152579) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107986125593821334) (lf 8264961099116549947444) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1663131) (lf 1044951123167608870) (lf 1663131) (lf 1663131)) (node (lf 13872496543863466164312) (lf 765703199339659302) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 86441664369572064459407374) (lf 918839887301017624) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 13490512007) (lf 138551887888456) (lf 13490512007) (lf 13490512007)) (node (lf 15638241477) (lf 1099008065611399276) (lf 15638241477) (lf 15638241477)) (node (lf 3178773) (lf 1062977062656868408) (lf 3178773) (lf 3178773))) (node (node (lf 57727112241161) (lf 13825064988) (lf 57727112241161) (lf 57727112241161)) (node (lf 61028197556295) (lf 8855446071655795523656) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846250155) (lf 7010528436916257636364) (lf 16846250155) (lf 16846250155)) (lf 3424599))))) (node (node (node (node (node (lf 1138821) (lf 3440987) (lf 1138821) (lf 1138821)) (node (lf 57728185999397) (lf 16912449564) (lf 57728185999397) (lf 57728185999397)) (node (lf 100949364644899552838074382) (lf 1135019264605585484) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 68727060930637) (lf 93467883945996) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5033271307) (lf 12886237212) (lf 5033271307) (lf 5033271307)) (node (lf 4228210703) (lf 8265060166213724373022) (lf 4228210703) (lf 4228210703)) (node (lf 974919) (lf 116008006647822) (lf 974919) (lf 974919)) (node (lf 13577312604388730732592) (lf 8707800032884510294036) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 46732801155093) (lf 139650862964862) (lf 46732801155093) (lf 46732801155093)) (node (lf 66524279136297) (lf 12080283700) (lf 66524279136297) (lf 66524279136297)) (node (lf 6510321741) (lf 122606955397162) (lf 6510321741) (lf 6510321741)) (node (lf 13872496542763149099064) (lf 1044926379994775590) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 8191210140627843104910) (lf 1116998270905679896) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 44535120453701) (lf 138552156323916) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547845) (lf 16376291444) (lf 16443547845) (lf 16443547845)) (node (lf 3522841) (lf 8560172060188781084734) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1409392645) (lf 3309933) (lf 1409392645) (lf 1409392645)) (node (lf 10994736873683535806474) (lf 1144026463994478620) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 62128917192783) (lf 1004392885984198664) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104396091565) (lf 127552744914956) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9887797121270128132100) (lf 1008913529518686238) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 100617462112403) (lf 8264961092519480180776) (lf 100617462112403) (lf 100617462112403)) (node (lf 1630359) (lf 116008409301012) (lf 1630359) (lf 1630359)) (node (lf 9224480056519836713138) (lf 10737877040) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 2080563207) (lf 10200776728) (lf 2080563207) (lf 2080563207)) (node (lf 4228309023) (lf 8265060178308352278580) (lf 4228309023) (lf 4228309023)) (node (lf 1843423) (lf 130856044576816) (lf 1843423) (lf 1843423)) (node (lf 2072701) (lf 11408900138) (lf 2072701) (lf 2072701))) (node (node (lf 352291) (lf 900806791724777500) (lf 352291) (lf 352291)) (node (lf 114912455598217) (lf 139653010145376) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129454243913) (lf 6125057697579801018376) (lf 62129454243913) (lf 62129454243913)) (lf 3211569))) (node (node (node (lf 1006706695) (lf 3187075) (lf 1006706695) (lf 1006706695)) (node (lf 3288703013) (lf 9371702681051725103134) (lf 3288703013) (lf 3288703013)) (node (lf 132505178579145) (lf 14966390792) (lf 132505178579145) (lf 132505178579145)) (node (lf 8523751535) (lf 7674701296663068655630) (lf 8523751535) (lf 8523751535))) (node (node (lf 13892706443) (lf 1573027) (lf 13892706443) (lf 13892706443)) (node (lf 7852204085) (lf 1135012670488936488) (lf 7852204085) (lf 7852204085)) (node (lf 15101272217) (lf 130856850292846) (lf 15101272217) (lf 15101272217)) (node (lf 136905641205941) (lf 15839002732) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10330573011789929414664) (lf 6715389545532692463640) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1581216) (lf 139650191573046) (lf 1581216) (lf 1581216)) (node (lf 1013431976446263456) (lf 130856044576824) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 14093884494345342271550) (lf 114354578456624) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 99517413499013) (lf 1144006672784883740) (lf 99517413499013) (lf 99517413499013)) (node (lf 13758980235) (lf 1080976073640771660) (lf 13758980235) (lf 13758980235)) (node (lf 136904835899593) (lf 1062924286098276360) (lf 136904835899593) (lf 136904835899593)) (lf 3350935))) (node (node (node (lf 13490004103) (lf 10200834072) (lf 13490004103) (lf 13490004103)) (node (lf 129753983303820) (lf 10603888670) (lf 129753983303820) (lf 129753983303820)) (node (lf 48933972254741) (lf 1062965519932293132) (lf 48933972254741) (lf 48933972254741)) (node (lf 1144045712696983758) (lf 7231871355800711905300) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 936836692953890952) (lf 17047249022) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 93696104730989123407855638) (lf 12886310956) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810643) (lf 14161313828) (lf 1810643) (lf 1810643)) (node (lf 16712130791) (lf 1062939679261065252) (lf 16712130791) (lf 16712130791))) (node (node (lf 10671579275) (lf 12886147096) (lf 10671579275) (lf 10671579275)) (node (lf 125907571875973) (lf 13825998926) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990819) (lf 1071979320820219984) (lf 1990819) (lf 1990819)) (node (lf 3514795) (lf 1062977062656868400) (lf 3514795) (lf 3514795))) (node (node (lf 1035927981061849222) (lf 12214255644) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912724033677) (lf 1144037463540351072) (lf 114912724033677) (lf 114912724033677)) (node (lf 8255299691) (lf 7674512144379207122956) (lf 8255299691) (lf 8255299691)) (lf 3457359)))) (node (node (node (node (lf 1138823) (lf 3440993) (lf 1138823) (lf 1138823)) (node (lf 57727649128457) (lf 113262583201820) (lf 57727649128457) (lf 57727649128457)) (node (lf 131405532684431) (lf 1117015860944044116) (lf 131405532684431) (lf 131405532684431)) (node (lf 110016382146554406048989228) (lf 882782497342357516) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10403029131) (lf 13086916636) (lf 10403029131) (lf 10403029131)) (node (lf 7449600039) (lf 1134993975838146590) (lf 7449600039) (lf 7449600039)) (node (lf 1777875) (lf 1044951121556996110) (lf 1777875) (lf 1777875)) (node (lf 132507057856721) (lf 747687708834709540) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 99516071190675) (lf 1144024269602144328) (lf 99516071190675) (lf 99516071190675)) (node (lf 66524279119897) (lf 138550545711156) (lf 66524279119897) (lf 66524279119897)) (node (lf 8389369941) (lf 14161362986) (lf 8389369941) (lf 8389369941)) (node (lf 1121531563521933528) (lf 1044926379994841126) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 106113677910169) (lf 8265060162915189489688) (lf 106113677910169) (lf 106113677910169)) (node (lf 57729259986953) (lf 131955220676686) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449944167) (lf 630578717843881992) (lf 7449944167) (lf 7449944167)) (node (lf 3408159) (lf 114362363281476) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630683653) (lf 3441009) (lf 4630683653) (lf 4630683653)) (node (lf 1053936882281627786) (lf 139646433132572) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 62128917192777) (lf 116007603929096) (lf 62128917192777) (lf 62128917192777)) (node (lf 130307497500845) (lf 666610813397794830) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 112711552835723) (lf 918841537910636588) (lf 112711552835723) (lf 112711552835723)) (node (lf 8929043885775664726162) (lf 113260972589096) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510288981) (lf 1071972719723921428) (lf 6510288981) (lf 6510288981)) (node (lf 68727597867093) (lf 127554087092280) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10268893319) (lf 1116976278524887064) (lf 10268893319) (lf 10268893319)) (node (lf 106115691372703) (lf 1116991671688134708) (lf 106115691372703) (lf 106115691372703)) (node (lf 1843297) (lf 1826864) (lf 1843297) (lf 1843297)) (node (lf 139105067245805) (lf 7674728333653995716650) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1400995) (lf 1134993975837704220) (lf 1400995) (lf 1400995)) (node (lf 7969930299079227113608) (lf 138555109113976) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66527500509225) (lf 747672308155727880) (lf 66527500509225) (lf 66527500509225)) (lf 3227955))) (node (node (node (lf 9597689991) (lf 3416479) (lf 9597689991) (lf 9597689991)) (node (lf 7315267629) (lf 864790095105261598) (lf 7315267629) (lf 7315267629)) (node (lf 16174948557) (lf 122606285062156) (lf 16174948557) (lf 16174948557)) (node (lf 140203907735787) (lf 1044923084413141012) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 927828394254614662) (lf 13826023502) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 7852171285) (lf 8265060171711282511912) (lf 7852171285) (lf 7852171285)) (node (lf 1117015867454455960) (lf 950350791846445092) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 1135043461982863540) (lf 747687701855387684) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 10330573028832560971784) (lf 864790094702608408) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1614019) (lf 105565330767926) (lf 1614019) (lf 1614019)) (node (lf 1925349) (lf 1062972120357503038) (lf 1925349) (lf 1925349)) (node (lf 140204310388927) (lf 458800) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 8412490009117514285188) (lf 94563637493788) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1679437) (lf 113262583251022) (lf 1679437) (lf 1679437)) (node (lf 136905372803241) (lf 9127264264) (lf 136905372803241) (lf 136905372803241)) (lf 3342661))) (node (node (node (lf 11342520453) (lf 107215269855256) (lf 11342520453) (lf 11342520453)) (node (lf 4228259883) (lf 138549069316126) (lf 4228259883) (lf 4228259883)) (node (lf 102762974726248130400632900) (lf 14161117196) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856946225) (lf 7674611227969055965204) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 114359947853960) (lf 113262583898190) (lf 114359947853960) (lf 114359947853960)) (node (lf 105015642841239) (lf 131952938975276) (lf 105015642841239) (lf 105015642841239)) (node (lf 1827019) (lf 122606686961702) (lf 1827019) (lf 1827019)) (node (lf 17114783975) (lf 1044925280483213348) (lf 17114783975) (lf 17114783975))) (node (node (lf 1946329101) (lf 10201235480) (lf 1946329101) (lf 1946329101)) (node (lf 1026930679425286276) (lf 16644571256) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047258149) (lf 1062977070374420584) (lf 7047258149) (lf 7047258149)) (node (lf 3326217) (lf 15972810800) (lf 3326217) (lf 3326217))) (node (node (lf 22542605918217) (lf 927841584031383580) (lf 22542605918217) (lf 22542605918217)) (node (lf 8117504253868195217548) (lf 1135043458425127032) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040960235) (lf 738667307924226060) (lf 16040960235) (lf 16040960235)) (lf 3391829)))) (node (node (node (node (lf 1335435) (lf 3539297) (lf 1335435) (lf 1335435)) (node (lf 128104447402121) (lf 138551351017500) (lf 128104447402121) (lf 128104447402121)) (node (lf 8781650092566125265038) (lf 9298276037806919712880) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507057873069) (lf 1098955282677366796) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11476787339) (lf 138551552344092) (lf 11476787339) (lf 11476787339)) (node (lf 7583703085) (lf 9371954882630858309662) (lf 7583703085) (lf 7583703085)) (node (lf 1777815) (lf 14161133582) (lf 1777815) (lf 1777815)) (node (lf 132507124990160) (lf 1062939682751217700) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 98966248267922) (lf 1080987068958376032) (lf 98966248267922) (lf 98966248267922)) (node (lf 3557138461) (lf 927847088434823220) (lf 3557138461) (lf 3557138461)) (node (lf 8389369885) (lf 14965735472) (lf 8389369885) (lf 8389369885)) (node (lf 8523849851) (lf 801734195516145706) (lf 8523849851) (lf 8523849851))) (node (node (lf 123708011454623) (lf 1116976278525345816) (lf 123708011454623) (lf 123708011454623)) (node (lf 57729796874249) (lf 15033172052) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257831) (lf 639585917098639368) (lf 15638257831) (lf 15638257831)) (node (lf 3522847) (lf 127557308317776) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11074084997) (lf 3228021) (lf 11074084997) (lf 11074084997)) (node (lf 3288703019) (lf 1135043453861691420) (lf 3288703019) (lf 3288703019)) (node (lf 14027448525) (lf 950367282642059272) (lf 14027448525) (lf 14027448525)) (node (lf 8855504637150434525356) (lf 747675607227482126) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 112711552835717) (lf 1116991674574110772) (lf 112711552835717) (lf 112711552835717)) (node (lf 3825639475) (lf 138549740404776) (lf 3825639475) (lf 3825639475)) (node (lf 6510288969) (lf 122606956314666) (lf 6510288969) (lf 6510288969)) (node (lf 68727329300565) (lf 936856485370658884) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10671546503) (lf 86871619387416) (lf 10671546503) (lf 10671546503)) (node (lf 105565935550622) (lf 9298167918430513791028) (lf 105565935550622) (lf 105565935550622)) (node (lf 1585320401457348688) (lf 1071972721737187378) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 139105000128732) (lf 114360618450986) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 88255274414894044227608610) (lf 105564390883356) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8560262142083443753096) (lf 927851487286640712) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132506789404873) (lf 7231889363602151653384) (lf 132506789404873) (lf 132506789404873)) (lf 3506487))) (node (node (node (lf 11208417415) (lf 3408255) (lf 11208417415) (lf 11208417415)) (node (lf 59926403915789) (lf 100066161770526) (lf 59926403915789) (lf 59926403915789)) (node (lf 16175079633) (lf 1004396184787566604) (lf 16175079633) (lf 16175079633)) (node (lf 140203907735759) (lf 738671705970737172) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10805698697) (lf 16107044899) (lf 10805698697) (lf 10805698697)) (node (lf 134702322458773) (lf 9371873823335123632168) (lf 134702322458773) (lf 134702322458773)) (node (lf 761883) (lf 122606552743972) (lf 761883) (lf 761883)) (node (lf 2023543) (lf 765702100364902436) (lf 2023543) (lf 2023543))) (node (node (lf 720660063086346376) (lf 9150395792063801491480) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 46734412161093) (lf 1144019870683217974) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925351) (lf 1062972120760156228) (lf 1925351) (lf 1925351)) (node (lf 1148553160883421374) (lf 1044942872669356080) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 3691323431) (lf 105565196288028) (lf 3691323431) (lf 3691323431)) (node (lf 44535388872717) (lf 1144027567935701070) (lf 44535388872717) (lf 44535388872717)) (node (lf 9150666052579048063144) (lf 8707745983091911983112) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3457353))) (node (node (node (lf 11342651529) (lf 1008913529116033048) (lf 11342651529) (lf 11342651529)) (node (lf 3288653839) (lf 927847086958428190) (lf 3288653839) (lf 3288653839)) (node (lf 778329) (lf 950349690858405902) (lf 778329) (lf 778329)) (node (lf 62129722695761) (lf 936830091722620948) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 82814444134824463330082835) (lf 123158188548192) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 855784546461073558) (lf 100067638165556) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 2056403) (lf 1004407181648838694) (lf 2056403) (lf 2056403)) (node (lf 2039929) (lf 8707800041680603316260) (lf 2039929) (lf 2039929))) (node (node (lf 10551960982613777399830) (lf 138548666662936) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 6912811079) (lf 13422461000) (lf 6912811079) (lf 6912811079)) (node (lf 6778560549) (lf 15571083368) (lf 6778560549) (lf 6778560549)) (node (lf 3293453) (lf 13153894456) (lf 3293453) (lf 3293453))) (node (node (lf 57727649128487) (lf 1572892) (lf 57727649128487) (lf 57727649128487)) (node (lf 8707854109071898083468) (lf 8855355999663247949896) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16846282987) (lf 747674507178983436) (lf 16846282987) (lf 16846282987)) (lf 3539285)))) (node (node (node (node (lf 7158066364012550996100) (lf 3211625) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1044928033423917192) (lf 1117002666804314140) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 53331750412365) (lf 1004379691844468744) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104396091621) (lf 8707745985290935238668) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7453250302387237781643) (lf 13087522846) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1466419) (lf 864790095776350248) (lf 1466419) (lf 1466419)) (node (lf 1827015) (lf 950350790772703252) (lf 1827015) (lf 1827015)) (node (lf 8255332403) (lf 1044926383753330726) (lf 8255332403) (lf 8255332403))) (node (node (lf 2080579607) (lf 711652306021744664) (lf 2080579607) (lf 2080579607)) (node (lf 173726327210012) (lf 1116998272784728116) (lf 173726327210012) (lf 173726327210012)) (node (lf 794719) (lf 122609505796144) (lf 794719) (lf 794719)) (node (lf 16980599027) (lf 936842186350526506) (lf 16980599027) (lf 16980599027))) (node (node (lf 15101075617) (lf 9298275989428408090648) (lf 15101075617) (lf 15101075617)) (node (lf 99135754527527676485877768) (lf 17046683732) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577781927) (lf 87970057420808) (lf 16577781927) (lf 16577781927)) (node (lf 3309861) (lf 134154378182736) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221601413) (lf 3424633) (lf 13221601413) (lf 13221601413)) (node (lf 59926403964965) (lf 864783498035396638) (lf 59926403964965) (lf 59926403964965)) (node (lf 132506252353743) (lf 1071972718918615048) (lf 132506252353743) (lf 132506252353743)) (node (lf 1957999) (lf 936826793187737614) (lf 1957999) (lf 1957999))) (node (node (lf 2080497671) (lf 1008913531129298998) (lf 2080497671) (lf 2080497671)) (node (lf 3557187605) (lf 105564391243816) (lf 3557187605) (lf 3557187605)) (node (lf 5973286937) (lf 116011631378500) (lf 5973286937) (lf 5973286937)) (node (lf 136905641320629) (lf 13959954512) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1253401) (lf 92369177608216) (lf 1253401) (lf 1253401)) (node (lf 139650796011678) (lf 123157516910646) (lf 139650796011678) (lf 139650796011678)) (node (lf 1013431976714764496) (lf 116012436029496) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 2089087) (lf 130853293113386) (lf 2089087) (lf 2089087))) (node (node (lf 95119098552453) (lf 1008898681950502940) (lf 95119098552453) (lf 95119098552453)) (node (lf 5302214667) (lf 1144024269400817736) (lf 5302214667) (lf 5302214667)) (node (lf 128108608430249) (lf 74770549178376) (lf 128108608430249) (lf 128108608430249)) (lf 3178813))) (node (node (node (lf 40134926082057) (lf 3539327) (lf 40134926082057) (lf 40134926082057)) (node (lf 130303739125901) (lf 12886196254) (lf 130303739125901) (lf 130303739125901)) (node (lf 679955) (lf 1004407179904008204) (lf 679955) (lf 679955)) (node (lf 1144046262788374758) (lf 9002749779680795328532) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 14026907785) (lf 16912769148) (lf 14026907785) (lf 14026907785)) (node (lf 134152566636692) (lf 9371954888128416448552) (lf 134152566636692) (lf 134152566636692)) (node (lf 614427) (lf 1044957720103157796) (lf 614427) (lf 614427)) (node (lf 8523800679) (lf 90163711967268) (lf 8523800679) (lf 8523800679))) (node (node (lf 972865490711134344) (lf 7527091320773662916632) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 97926681115941660810297348) (lf 9371954895824997842998) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990891) (lf 1062965524495695952) (lf 1990891) (lf 1990891)) (node (lf 3252619) (lf 1044949469739221040) (lf 3252619) (lf 3252619))) (node (node (lf 819747502366670982) (lf 1008905279020367900) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 100344237589254090412032012) (lf 138551351017556) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9150666052578913616040) (lf 8781289767206029213708) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3457357))) (node (node (node (lf 7379454317793297612932) (lf 107212987154460) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 7449485327) (lf 1116998271308333086) (lf 7449485327) (lf 7449485327)) (node (lf 680007) (lf 1004396184921784334) (lf 680007) (lf 680007)) (node (lf 13577312605488510992464) (lf 97866467393556) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1220629) (lf 131954483134576) (lf 1220629) (lf 1220629)) (node (lf 1107989974220062870) (lf 12886376500) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 2056347) (lf 1062965521677123622) (lf 2056347) (lf 2056347)) (node (lf 13872496543863466164280) (lf 93469628776486) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 105014166282391) (lf 927847086555775000) (lf 105014166282391) (lf 105014166282391)) (node (lf 15503843527) (lf 139651399532616) (lf 15503843527) (lf 15503843527)) (node (lf 15638241445) (lf 15839420524) (lf 15638241445) (lf 15638241445)) (node (lf 3375385) (lf 15570108472) (lf 3375385) (lf 3375385))) (node (node (lf 31339370061861) (lf 688156) (lf 31339370061861) (lf 31339370061861)) (node (lf 100949364644900102929465414) (lf 9371954905720602493000) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15772246187) (lf 7231889365801174908940) (lf 15772246187) (lf 15772246187)) (lf 3490135))))))
set_option maxRecDepth 524288 in
private def p29661 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ec435a904aa1a3147c284871721a11fbe28787ee85f3213c41e42f785ee12a417c47ef8e2e1b6422e84b30d5e1fba87fc511020a43f608f90629f7b3ef40bb50fb8de2437629590dca1f3117487bc6af08e543d629384c70a85421e27684e5210d43ce03c8fd88feb149c86747ef88e61fbc3fa884f102a20f442b88510dfa1d04335872ca1e33f5441e50ef80da018c00f50ed88ba0d5c23747b390aa1eca875c83d0e0143a683e883a8ff321543fc848ca1cf1bac3778568a0ef138483b50e58a4e1144261853ea1c7216c3f3c8330fcd4386312844f07e5437e08286af20c5437638e8752a1b3058c29290d8a1b704140a450a98a4a0cac85450d98a1614d440588550f1a435e1938faca1ab12e42858534a1a7191433f50d18e8641fc29a50cf88ae1512866c4bd0b521c12838c523065a41c2298c4b7085e14c2865c0cd1f9943262218416a18f1c5c83b50c58a32112c29f50c38912051a860c57f039942fe296832f217a013c0c450bd8a5a0cbc84481b902ca007a854c71721523eb285dc50b20e51f26839811f102e05dc3cbc7c90f2d42e628c844d0a8142de27f8736a16b21043da50b38a1612ec83981492163203c857c8410f0542b63038fa2a1571b9c3718568a153058483b4837907220da853c657082142962958333030a13fc3a9508ba1161e32851c7250e4615a2850c0150171427e23187230d4d42760668412a1370ee41fa50998142039284bc815102540ee28e85ef0d1240ea7e0cfc10291425628d8736a0af170482b50258b2215e481250938d7e1b1c2b450918dca14ac35e86c30e3a1d44847c64f0ca615a2846c4cd02b541862919060a117215440550898a5a0cbc843c1390309418629a880b10aa1e344299060a10b133482a508382ce03140c15063896a117483147b98f921ee283cc50520f1420626485cd0e21419683287eea0ff202c83ec85510a541ee28e86250e7141e60839066a0ef148c370832b0e8541d62e68698a0e712ec29a50718c8e1d12837c52720b941b61bc83b4a0d7213c426506987421f4e3f7884f0fa5416e266905a8fe321043f8506788ba12bc2398fd71f6141964278856a0c711cc0a487818fde213c3c0506182ee122c3a1505f8fde213c3c7505d898a413a82dc18f025a056a82cc5910ea1415e372852b0b6a15a4392864f0ea14156098815aa0a71af436185688f2b20543ca50518dd21c323c4c84f0f11413e28d8542a09b12a4386504b8e02412640988151085411e09886f105f5411629586e50ea506e60b38184806300c40dc5043812218f22d0c5a10b3e12aa820c6f10ea53f7e0d685a11fbd40fe4218785902a1e1281ec5790bad40ee2bc8636845f17d4048825f045d408e2cb9022a03b026c280479ba03a1e6a81cc4c9095520ae2fa822a85ab06c416a453d8926125429e47c390561f0a81bc5910cbd0b5607d82d51ff540d637490338992174c3874fe583620bb41598fe50ab2003c0f35031812e08b23e6c8090f9940be2c98568a05b0df400f502b869611b41af50298362003c00a81e70ab20aca813c08301490436236810ca04b1a242ec4fdf80b20792389c0431fbd1c2e38584950e25408e02a81e68ee721243b950218a3a1cda3adc75b0005407e2c28634a03b20e43e045b18ce616c2412c83910490dc61a783eb06e10d861a5857508da0d823d6c8470f591e1e0a687698ed21e1a39ac73509d61cf280dc34f06e1406602c84aaa02f16442ec501580aa078a809c77310921e9a414c1df03c2003c2ab8230903306ac40c47658eca20a2808c1ab008a162c0e845f38be217cc280500f8356162435181d300120aba806c5f504591ec607882a08ec31d843d8500b869e01142c5836c8f470d3c022858b06dd0fde42387a287e30fdc27483f08eef20243bb50098eea401e41c87caa00b06ac022858b039d400e412900190721e6a7ffc573005a06ea7fec5ff013a08ba7fdc6a3056120662c486a3056200240e9475f8ebe20642a5463d8bf608b231cc6390a9e18f27fcc8550f193fde35182d30da13fd6183831112b93e067d086fb1f013fce110821b0afe17527f8c6a30af61b2a7f7c5690caa18da7f6c0970bea08c27f5c59d0bde199a29ec5270a7a1d4427d84108faf20cc3eb45df8a4e130c22985408bbb177c2a685dc9b5707dc0f58daa9fd3149c26285429f9714a47e54fe78bf619827f2c2b30abe08c27bec5fd045919de33b867d0cf63df233bcf490cee3d2a7f1cfb903163f860b3801e876f0dec1be81e687630edc24983b09fbf0d3c2c383709fbb17e42fb85009fb7132c0ae4fd98996057a7ebc80d1fab213c3f74fd38a2211c43c5c1710fe221043c54fd18a1605c42998fcf8f12213c40647e987760f7a3b3c7670fd13f26261852708723f24274853e9f9b14a41bc83c30862104a7e5c379082d3f261bc85270872104a222c527088a146429f4fc787860fb27e2cdaf1b7e07ec6e246658bf608c2331c6650aae198a7e1c14d1f831e3442a877e9f7f13340af4fbd8e8605863ca881510b9055e0b0849702ad3eee04d822e9f7304cc0b2818a9f6f186431585689f6b186c31685689f670d2c217842d06b9134626083090e0111de22e847709a211ca7d8c51f095e141429a4faf930e2d541808b1e9f5b04a40bb4fab897614c27d4c08f012614027d3c1a30371) (ReplayFast.packedGroup 6 0x104a8aac64706521d1a88fc78108e1441628c853ea1ab19141ff50c98ba60ec285fc71720e142f62be8368a16707140e1901aa14f000c3ba509b90aa1a62833c6e90e1d205e18288169fff1aa4301872c9fdf04d400f4fe38842181c7e9c3dd07fe1f843ed4fd18a42426a6d5c305220921562f78fee909f13348394849a29e4552423c1392179210609c90be907f147c85948398a5a3f8a419c45d1fa520ae28f8fd090531b8488f48238a0a419a410c43b214d207629490c8806315dc018481b8a3e435240ac1af105120260d7882a900f07d46d547b183521ec2402c1a31ffd05e629281788a73147c29c42a383520a8a152c1a905490a860d482a0844f069c113435d86960d721afc34b06bd11d622e8474836f068c0db41bb834606ea200c521080111ce22e847288df117423745378a3e14da3a1c5230e8505f6292817c82eb14940ba417b8a4a05ea3a2c5230e891d0629187408e93148c3a444078a42101a202c52108090ffe29083fe8807148420141b5834606d23bdc8150ef5000e41c80028f7b20e43de479990921e62401c84910451f7e41987de8fb321043ec4801908220fa3fdc84f0ff503de42780f68fbb213c3ee47fd90aa1ff23e3c7c710411f3e3e387ce8edb20243b643c1908e0f023adc8470eb5152e40d854a8fff20742a544e3900e138a3fec80309c51fee40284e2891b200424647d98ffa12323bdc7ff09191d763fd848c87831f641e040f78ef603da001c75d000514c628f8530a35304a40bbc52502ed469e25d85338a3e14ca8d2c12d03091d1e291874689a31b6c26850598a56416285cc527217145662669158837314b40dc51a3833e1fd2827c52b209d0d860178360a04706b48115031835e40c280ac1ad2029410e0d790429fdb06bc7f64ff78b123fda7fdc1b11ff520661698818a01f0b4c80743b7835a0eda7bec1af1ef919960d7866483a706ac0e941d1835607421b4c34f06d10dbe1a7836e8d4f118c3534fbb835e3eea07ec46501f907360d581cc839f06ac0e741cb8356072a0f2c1ad03c9079e0d681e6845306bc11445458a4e15122a1c5270a85150629385408a7f149c29f41e3835a078a0f0c1ad03c1077e0d681de879b0d4c1e6436b869e0daa1b6c34f06d9104e29484128a8f149c2a3438386a20e0a118c1af046108ae0d7822a845b06bc11644158a521052208c5290821105e2948416883314a420c47598a561d623a8c52b0ea11d562958754856306c415842b383620aca157c1b1055d0ab60d882aca34304c47df41898a5a06220c1c52d030506162968184830f14b40c347538a561d4a3abc52b0ead411638e9044a33f0cc487d509f8dd6427a117c1af045d3ff60d78ffc888b130c2224fb98a5a3ee28cec7250e46194c82b90930e15062e296818aa3370c948bd4fab86f210f41da4817824612ec28f814d21623eaa3c3c4bb1f621e1c40b51998992465e2e68708a32b420c00f519380ba052a175c12305d541663779058a3231c748205149820e45228c7c61321cd46362c985da8e7b187c364873ca31714a41bc84aaa3130ca486850838a5a420a8c3c05d06aa0eba889c46d1a55209628f830522251f2e41287caa30b058c85451838d521c2a862c527218945be098815ca0e71b9438687110d7e415a409c7d307311e0e28f90731026203c40a884110861e0c8b750bb8a3e42ea8c0c0c50192007a87bc4c10a2e43da8b7c4c10622017c2d7916e8f1b21543c690d68a6b147c29a517f82c6435a8bec3070db61c028bdc525023e05da860c1ab218145e607f815aa2ef1c8438f8568a2eb13b427f873a8fab21043ea5127a24e1c2a8b9d0b1028945b630f916ca0bb149c0cd905ca2e31c7483d50cf8a36433a8b7d143029945b63098568a2d7146c87251698d821b2484751678e0a20ec429c8550a46214c3a151658a4e413a3d7c8390f5d458e8248704a2c3189439a515f8dd24576362870ca2b713343865061a0c211f423d8fbca2b31ba438851578d8a1c2a867c527032a433a84dc67f07fe180c84d51558a56195c3a887550de20cda84ec52d06f210f484e5153860e454636d8704a08314b419a9040a29f14b432b80cd0ea21294864514d8166007a238c45d08e1452e081851122931ad483151478a4e115c29f51458a220414831514389161c123dac79110821ed4884514186ea0e7a89fc687227b20fc420882ea277066c2ef503ba0761cd289cc1ab05b544de3888595095544d6372870ca2670d5c1cc512385b6448c16e5131a16a0baa3b1c00310121d8a897c50b02c61f2629287c88c7b06bc31e512d8af215a2895c11f029144a622a80eca24f1a2439a4fad8a4a0cac7d6512588ba03fc23951238082073a86bc52521ad429e1bc90a6a2430ebc88ec4a702b11f8642a87e0a01b148c36c911c829f06bc8064145829e11f40a2511f8652442288ec6470d0a1d1c88dd07d1059446623e847b05d5445e22e84b302161ad42888472906320cc418504d892e413288ac51d0c4a1cca889c123216544462d58704a1b712d486d510f85223902885c12d0a5a06340c1815f02b603148854fc59e0e08447e2510d8a3a1ce2885c10f21dd44260eb82eaa20f10ec7e5510582460ba40fe814c909b147439d42f985f221327dec5231f79440e8788700a1ef117408290f6a2030f0c280504b8972)) (q (ReplayFast.packedGroup 6 0x4cee35a850d24b936266c0872b1b114ce61ab8470a66f1c0499ad0490a65259636c86db12c92d7e36c86db16bd4cce003822ca5e7143c97947e986ae1fa2998c43f0a894cbe26b84d51f791ee63dc885ea65b12cc357850f24b94cae2258544a6530e5475d532786f210ec1da53258a16058c1268170a64701f4990c1311fb14b9e97383aca63f1b2439a52ed82064bb291dd16b0a36112c312923b20f53f1e3128fc6a63b1ba4840485390a6202a98dc5b50e153f5e7eb9116a633147431283ec8237041474141178236002408b5317820a20fa98ad27308094c4e26485cd07594bce09186b925e546763728753233a1d5a988c59703cd466e8cd8342a61f1b64986c32d23952526573819f12914c2e2629050a6133eb43ca885d06561b848e45307896247da982c17720be11ca981c103061e20fa980c103060220fa97fc097003d190e2bc87348bd317a432187fe95cb0414572494992922b9c0c98a488f1b1e34405501f8bea407a572c30921d525264e48ae512914bf6196906095cb2b9c57292f915da44bc97dc32d15e54be6198834295cb2b9457692f782c6435c7fc880b21754bd69218404a5e70c0483152f189d214fa977c30f20954bb61808148a5d71aa440084d0a5d341dc4054435886a1052973c03920354b961a98500a5c7030c0ba438987121c0a970c32506854b7e2828532a5bb195c20852dba1163ec28c4c6e123114b66374913506621c443a987570d8e164485152d78ea61d5c89a87110e4a1c8c2c8857b0ad14b568518750a5a700f40e952d18db21c022e5c5bf0b9615a2967c581259b17bc2b447cd8ffe1f341ae43638b960d8c1d652cb8ba61c42964c80f215e202c3d981230292053407f805d05ba088414f81d505d14b1e1008f4ea58b196c32c8568a587160c1b647eb8ea21d4c31f83250fd61012960c5a9097a1b6429183bb06ea19141ff87e50fce4abc42d84db0e813eb60b18faca57f058c0bb52bd870612aa3f4c50d0fd247d423752bb88de4ae687886fca4671f9442c9232a55f1f543ec839f023a4aba3f5c7eb0f2e05e295bc77b1085431e09490c70dc21f6442c526fa4de05d295ac58706d13f3e7e78534a567210c84b8534a5630c0c38052af80ba057a956c13102bd4aae1bc8410a553195c3a8518f8c3e463a953c3bb0ff912a624a84a902b14a96312844f0d354a8e01f836aa54312a40ad529f8b9e455a94ec03f0b0e0dba94dc375236d4a6626685cf0e214a5e28284af08520d5c8f852958196007a8fcd1f908e54a4e1b7858307e54a4602a81e6a51f16bc8a95249a4921cea7e3c4351f8d4a363728710a517422c299528980ee055a943c71d250b1b943a8528380ee057a940c493094e057293fc6e123cd49f62e48568a4f704740ba5279899a057236ac3750da949de2c5901a9fe30b647f882dea4eb12a40af52738fce2042938c12d02bd49be2448400a4db169437e526b875e0d5423852698bde18da228c4c308a2151a933d0b1234d4996091830921b5498e19a8184a4c31f9c42d8746a4bf1644330506986ae14348348470a4bb440c239525b8d5211ca92cc03f06d9495e29181230dc21dec42e8740a4ab0ffc8718740a4a712a40c252518876487a927c5cf0e15430e1d0839f08da430a926c50f020e1ae4239524b82721bc419a82faa49313ec1fa52478de20cd43ac52458ea61d44192863f02f6100c921c7e70f2549068bb8500a24b1aa4892523f8e2e1d0291ec30f0292122c380523b89f60fcc1f6803f06dd48e628d853ea46f445c35a9102a46b1bb415486a6a4670ffc918c4dd0e8141de7fc907d20ee3eb2917c3c90ca21042916c5e30ada16cc307881f9006207a915c71724531b643a0522787121bf23aec45d076a0ec41b983550eba3f54237503fa43640fc8a852258fa611ba8f0c13523c118f604b863ca447486c81f84d08c0b181439652218db21d0a7eec64d0e8d10367ee840d079945461849150a43f0de4209521d86ae481a90dc1230612053290cc6d921a1485e1ba8400a42b023405c4fef82763fba909c79502f54846262853ea41f124c29f478b8a2e04143c590f6a41b0cb4897520b823e058c0ba52098e2e1cb2903c5050d5e3ec4902cfd708dd480e285853502c648064058ff902e947f603d91fca3ff1d042458146a3fb13242e98faaa3f711c48fccfd5101a14d28fbc35708e20f748fac7df0fe547ce28286b523a547c62388fd5101a14ca409c50d06ae204c23851ef8c9247b61ff867f0ecf1d9c41a51eb8266007a8f4c6d923cf1c5c3a14fd18c923f428d9c4c90ba646cc1d951e58fb20e2c23851e380ba051a8f0c2a701f9477e878846ea3bb0f0c20851db86ea101236ac64908091b3e36a85510d9d43ae25a86af0a1e11cc8318fd5091643aa8ecc4c50a8d475e1dd8400a3ab141435791d38a663f5c23951d18b3a079a8e7c71d0ea9447e28a810521b60d5c88f47638ec61ffa8e6c2a7003d472e8bd879510ba47263238746891b1be424651c78de21d4a8e2c4c30a7d19ae33583fea28742bc40084c12286436a3c0c4c1020a43dc3c08146a387024405c51bda37a1bf28e0c5a9074146fe022858b03a546f62438398a377195c8dcc71d0ea146de1dd83fea36b0b4410a82fca34f142c8d351b3894a1c3a8d8c32521a146be2528710a35b429c05351ab8786) (ReplayFast.packedGroup 6 0x34bca138aad04660ad413580310f321e9c9c18c411af60a7433d80df1acd06de294852d0347013c067402d9a5e509ca17802d0ad500c60d18031036e15bc2b98c3c805b097c15a802d046609fc64c80d5053a19d43378d608ad734bc2b5942e8b6715bc339858f0b6606da2b5c5290a5a09cc13c827f19d631fc02a808d019d00b60d182330f52400401881b5036e0094016856b0ade15cc61e825f04e6342c65083eb08ed30f661e8d6ea85f34bc556826304f209fc62a9415189550b6295852d067950ae028801e9aaf0a3c67794150526320a61ecc3d0752355aa14c5290a561a243315427955a33a29abc52b0a5a4d5aa12c61d0ad1508e294852b1a215076668827719ad34462fd941c955b2ab412d8c70996b058c2858170955b2ab46384c8d82ba0682556c1bd0a4e2acc6468cb5037a14a455780e1016a347c20f8aac991b32d40de85291a22508c07080b501a62ab4646841f155d508e0de852715655086388870d0b6a424a96fc4af25bd507e2968a3c9a2309c4688541d8b3a199aa0dc27719d532d60de8c4f04b632dc65c8273198e32e4138826d18ea32d4a0cc59d2029505e01481b4a82b14a42969413812e350e02a80ce99bf337c6a18d170406336aa08c4cd0e21337e66f8d21040e335a66fc1ff041a337a801cd191a0e0a246944fa7865a29221b6c57306da400c307436d80523e9a1b0d00b06da00e4111402380460e4c1b080610f9e1dba85cc4c7033642e2a07c64d0e8910061ba84230801300e35182ae97f72fec5fb842318052fce2168bf297eb10842128bf497e7109c2178bf297f7107c2148bfaa81b17bc319540b8caa0dfc20852418a3a49021d4c3a90afa00e41b754098af216043845407896e108c29940f981f2025400f5405896e14e2a01c4430d29500623c84890a66422c0bb53ff82720cbc0c98188a70b109c32292610e8211ec243853324e60ffa930c85b10ba1f9c84b83ff08f214ca7bdc64521aa1b849304f79a70a08aa7a3cf7b1e8e19e47bc53fd8bea161412e8636a7f7104406780e8a7f3096c01e80b89f830c247e053f7820a20929ecc23104c536be41888109b53147480d4da78b06161c39a42098412080c0fb820f1b4d08266d4820903e236ba6f9cdf327ed36a69ec8da8a7ef3ba41298e189be7091c1268df2a7eb0b7c07d82b29be337c412082531db537c6700823d1be14fce003801502294fc6002801102294fbe79d823d1df14fb6344903ca7d7006400680b8a7d324642d4890a9dc33c6c11e8ee0a7cf16140e753838bf64e0a8e9c4af23a54f960c78184a7c70c1c8b15165833a45929f0c58903994f7e32185d6a7bb4a2c0ba4efb9dd237cc1288efa848b37ac76382451d493eee7dd8500a66b4cd438253db8bf608aa9ecc1fd1d99458e25c85ab22c614d29ebc58503994a4601d811892cb167494844758e7e259423a53d58086007a9e9c4b90a694f4620184d30a654f3e3aa87570dde428a9e6c5d1264d4f2e283853288131a6c2048692a79306b40d5821ea78f153c33053c58d524e729e1c65708861a62997c1290db612e4195932f25d34ba429a53c18ea64efe192912ea68b4d1440653bd89b20ffa9ddc4c102914ee626e83fea76f3ed439c53b588aa17441da50e98e2e1c0487487409f733ee409b818b107213f41c08412826f129c09b841327670f2c00f53b1882e105425384fd031547ae11685fb0bea1a5a7f0d3951fc146068f581829fc346049ca8189030e04dc7f053afa1ce1d5a9d6c06f00ca007a9a0c03d2681499e93390daa75712ec29a47c780f603b22d9c5b30f8e1e829d4c1630f1a3ec29d3c5d10d314e9627d83eca747025c33253a19ff245fa9cfc497094e0eca96dd2db23514e76268904921754e6e1c080cb08254e662af86d0a6c301ec9b053978dc243429cac165026606128fcc50523f14e4e22a80eea3ef058c8fb5391864e4dfa9c7c51d0c621ce29c6c1650a014e2e091883ea7130eec201538784ca4e161359383812208c291bc4b3246d4e063138738a3ef040c1938fc0a0c7041c83151eb826e47aa86ac42b07760dd486a466b88560eec33591f6a6cf14649b3537f820a12d40b18fc0a6fb11042a25253a4a6150c9bdc495092e42929bcd2b70e094dde26184530769494e27684eb0666494c1998752a6eb1e9c14e53738d5e440a995c51926554dc6229807b09860ed29b7c4c308a6151a9b6c1051ca54dae2d48ec4a6d3058c8bd5367889a15129b2c3571d75440e881846ea5e7041c97953638abe18da97ac0c325ea05f2831c50f20c53f060948fc123514d862e8935f88aa0ec29aec62704d537be6f78247047a094c6fd4defa6ba37bc1208ed4a6bb08dc1268dec9e4b385c1208f24a6b701049acc58903a54d5e9a69355865a295a9a6c327065229c287ec50521f90e2625c934c829711741c487ed0fee3f543fc8769107a052c1c7870292c7189c1324845823e3f048bd44778086406a23ac6e112c50e2622e847708ea4d540a5877f0ed21fe44228388a6ab0e2c1ca87f910761c0a9a9c4d50a694d463a3934fa0fe14ca9a6c4b3098226529a5c5950b2612aa9a4c50508e54d1e2159068932f265c25d8c0ea68b1f741f051f58a1a0f848fa84728c8715ec3215343847a091c793485390a614ca9a0c58504c2074a99fc0cd03054cf6296852b067d))) (q (q (ReplayFast.packedGroup 6 0xd5c47a4ad78db24bba1e5c0c70796104a2f8d40d0c6617c43a8466b86ea145425f8357020a11c440987ed0fc219aa525c63f0b4a1a4a4e9c5bd24f9252e2c885f70ad11e6626286e525ad128e263904e893f12e48ea4025804a1284295852d093e292c25189d31296149c57a8cdb225d127e6978ad7004a128424f82b50a5214ac574864d19d231c46c294170cc61e64334937495d314a457444a3836e128c2488c550332057a62ac025093e128403b8a9a989f058c6154ad7836e2b5c625c199068d311e3cb885f1fb930d626a84e10f912b5e012849f09422a6c294852d15ae03440468d4304352b5e56b8025186a410c65c8c7504fe331a61acc9915af00942508948958f2b1c11b824719a52b1e66b823d1a0d0dc601f858306e106de0128ae7036e312c5638cd7047a0954683822f1a492b1e0128ae7036e312c5638237049e334c1178ce2958f00941238ae6894333a41238d2e836f2b1c56b81b7186a311a0dbc02515ce0b440db8cb7285a08b462785f5197906de0128ae70942128c62a942d05f606dc62f8d08996f02444048cbc95af00945738cb915ae08dc1278cb7045e331262ac02515ce50b4627c4a109460bec0db8c551a312b1e0128ae7158e073c01e8041006e311c56bccb9049a313a563c4f109ca16142c4857f0e6e362456b8ac699eb2b1455f86af158d317e1208c5e99df4d345a34ceb8a5214b466fc005000e033a66dc0250a5614b466d8fa71495336e012852b25f533462518491250531fe114822b000e31fa65ecc7104b23602650c6010ad1326665c8c7504e232da64ac1af045a158400f4c8d801602e2645c589039d320e01e93e698ff153c0e74c55849e08dc62a4c7d812208a263cc57f18d700f40e74c559a9e08bc6844c518b2e0782625cc4b18b6091c6284c4b84a6093466b4ad795ae34ba61ac5270a5a30d2620c57f1881311e29384a30a5a12446464c41843230f601b81ce955b085c5564c3580ee0682618c5570c6d30b616b870c984f0eec38b938497ab1ebc1514ad79a9a08346bb4ab9860a4dfa0dbc52b0a5a06da556c59700a207920dbd34d26ae2d5a012c1b7004929065f8864d17a925162ce81e086470c8c05287c38eee1f123d5c09704c51e7602a81de8f370cb45b9476d8bc6183a2b7c5971859127e66f876d0ade345c0f68205093d1db666f81e919ae336c0f9820b19a200c4613456f83d207ac0ff820119ea00c461a449f83d2337c677803118610fee02881e287bb01440ef41b783d234bc6a6820b041a07cc6238d771a0a00c6028802d8b2e078a012c031046614a429580250f861eac0db8d2e804b08cc15a831f004a00b4192856e804b0094050826b04c63fb41ee41b7853a19a43318d850a5214ac0db43dd804a0284131803104660ad4294852b07ba0fec6c28663284619a4a0e94170f321e9c14e8d2e87f708cc1ee827f1a5d0f7663c8c83282e1e643d385290a560a743348663192a06de3248ad6806300940508233056a06f41358263093e06dc64c803104fe3612140c04700c100c60418ce9282e1e7c3b687770052028429485271a520a446778281044630c40238061014e0e141e7803101d10a066948029042e348465c83fb04eb038c34c41b7a82a025c0db821a80631a3c22c402d805a00940508031037a09ac1318341093e1e6c1ee41a3948e44bc4a24031806209d4294852b0a5a068c64582811482291c3268d511a32508c61e428181861e720d1c0970cca068c6a842758a56507c1968ab8806300940508267050209d40188d0884eb14a4295826f04ea09f46758feb1a190a06294852b1a32341c14090031fd633ba3cec529155d1e6ea0a80d704350fee04185290a4e029c1e7807b01c6347c3388bfb07f6302a016caa9005a2ab401280a10a52149c296826b04c61e740d0879b093e01dc0098019003a086c0678fe507b91e7665c852b0a5a0cf47f68cbd04f631d23cdc5f50362149c29681a100ee086c11185790b2e15a4154902904610f760d183dc893f50a4a11821c8347068c13e8d568347068c68c43dd992a354413d8d28805b2aa4556802504660ad4294852b0a4e0f745f38bd11a5e33a4a0b87990f4e0a74334864500590f76295852907ba2f5c0128aad04660ad46978ce9282e1e643d3829d0cd2192401643dd87ba00945568233056a127c38b850919d2505c3ce87c3063e05b497e449f804a2ab411982b519d20c843cd941687bb00940508aad04d6180c294849f0a56149c2968491150629ec53b8c4115024d743188a7d14ea19142138507077614dc405880d10221f843ee883121aa0f7433f8a7306aa169403d83b298831c5c2848c41101a41ac39686a905b531067d88a78987b09dc67b4ad78c8e2b5a616c1e3002615a2615c71720c12ab60de8aa88adf06f42948aaf0a5a28f42938ab302c62ac47d8880b1ff2030c0bc456b867a0bea0d1c27f04f2322ca0a8cf6806309cc294852b1aa209b47f58cf6805b198c6c24025846634bc01882b5284e00940da87990f4e14a4295802d0cc619a414e402d805a3612018c02d1a5e2ab4294852d0062099413181a3011a03440678c2d00aa09b461541a38a5214ac0d18feb0ad631fc1368c7c8ad709c4a0d41a39a1a09c464a4031805a34bc018825f18d6307c294852b0a5a3fac62a82771896025c0d14031805a) (ReplayFast.packedGroup 6 0x7aa54c4412735529e38b8b72a94b15e42ea5473837a51caa51c3bb111d032e065801ea9430cb48f4549f852a3d3aa0acff920fa50527e5c43d1f95527638e9380a83b1084061941c81973fbc0ec80650196526e1c0805aa9331084061817d24865072a26c07b076944f637f913d0cfd1b3632b944c8acf15542b386cca92f017c0a65495807a514a779c2cb1de5524e2ce8220a923156c2b286f526e9523e2a9855b0ba9408e10d90230445345e2ad83510ac20d4c68b548d8b5e2c922aec5550aba175aa45c3fb02bd4976259925c87bf13741ef539380f24e4a93bc04524ed52261b58369201600e42be8222a90f1f6427154859b4e0da29efd05927bd520e02081d0a90302ec7e5547f8082515aa3ec1bd05bd4fd69fa82daa8f703ec158513f885644fa0f0c1df03c2015c2d05479907651de83e9154a8eb027411853638aa24d8aa39c06503b2086aa38c1ab035e098a7bac2bf1ee93d0e15f8f42a8df06f4135546d896643e2a32c58503a1510e2fa8230a38f125c24a82fd268e510a1bec37d00d60eca758c71728c9394619891c69b473ac472881431b4551ae17682b285ef0bdc17f813505615186a308264a8670874a198222a8c3153c7bc544ba8c2512aa34c2f105de12aaa33c6f10ead519669791e8a8c7124428054618aa2157c319545fa68e43ba930c3bb083e19349308746a8bb0df41da545b80ba03b2a2cc41f27954d7e02e935ea8af16140e95455818e4a52a11c6d9065a508aa29c58903a1514605d80e4a89f0cb45d3544d88861052a25c5810d95512618486db100242d426882e70d520a7c16e4edd9e4e091c76e54478e3a1ce2a22c2650e423de28efc5af0a1a0d5c8ef544383b2007aa20c4b90a0e1ad4902543f86f6168aa1ec6170ad1482679b82431f311836357860d241150ee32b871d0ea2463c39c5439883e2f4a91ec4b90a6a203c40090af2479214e38b8852a86f0de41e552b18db64ac2a1ad06b1faa144c25986af08de50d4447520588520d5c9028532a86b0f44396543380a2079aa18c5af07414e662a79398a85f06ac16c542d8db60c0c82554298b4a0ed2a13c0ff0b65508e61a8742a83f16a4957541d8c924e22a0dc4c3087241b289fd13f0e0945262869148a82b4884270917aa7f33fe483e817909c24882881d10327da0c0c2d48b52a7db12f428683570d6a4aea17cc6fd05f21cb29f4c5b90b8a428a9f3cee7047a3c8a9f2c6db0db22d5a9f1d3e30d621abc58c53e396421ad45ef53b39a4635b43398d78a6eb0d4423084aaa6b7182c3415357815602c400f50b3a166088a8efc4b323bd40f681e85791861385e70b846d1bc94d562a785570bb54a8624a92a09bc316243994d8b9bc2362c0fa8de4a68f06c40d682fca68b126c23182b105f94476249911c9f073e0c741846d1eed350e1be805a9a1301e46a18d08a44b0ed41d7857d203532266448c870955223e22e850d0ff52236446888f003d1d869c487670d091c1e91283988a971acc35582a50ec2152a37fc6ff08f61c1a98cd0e32711477e8ef8706a50704c4941531385be0b6435182b2a60b04bc0348158a20712f428683570d6a440a97ec43d243d4bee30385a908560eec1ba91eca5df144c1ab93728f8f11543e352ed8a4641f43fc92d789b6488293ec4410a82124c24b841324c713f40c145b38a1a4ce22b7c1ad0add0db610185b284af095c1b652538a164ba27a3c6db27c519de33b8f46a1d31b6487450638d72418a926c12325d9488e2589346a43b1304911521b896e487281fc4c1207d02662748098a3e712e48f95069896241a2409c4b110251c0e260870297f72fcc5fd4bf5884e2fd28aac6e122a9474e28291d2932f0e244cb5207a6aa1cfc9a651f1895e481a8a8c4c122a1117e260921a81ef117c07b43c1869a0f0222cc52b08b147562c893eca2cb04b49f250df81224fe2814c4c52269400e09c92629fcb12d492648218a5620823f7c5230fdd3f8e257850523e13f7626391649fa7065c9294fa785ae4d6a794c51b2421362628b90de9b0b19149dc87449b03105c20a8381276535ee298842f102220c434346ef8dde1bac851908f0ea935de211837507fd10362808099813210326b3c3bb1fa535861dd85131fc5355e16f82d90d461b2a381c6db06121c0a6a8c18d025a057c84190ee9a9f0eec200445988c20d4426686e50955106620c84589a9b1b1439a4d438ab6154c2ed82090bad244e0f182fc916301dc2ec48af915e181c30688b0915f244c30488ae9a5f215c835872c9a330d4c2b083510ab6110468c4d29869e0d4c28c844d07d934961a783510ab6154c2618453075a0ebc03d85d69a431b94a084d1f8892331a0a8c1510955346632f84109a2f197c20c4d0d817601740724d0b89fe1ce2403d3e9122d082622a8cc683df08240f788071da208046d94d09869e0d4426583b29a0b122c0bb4cf7801a006405c8ce9889e335a0d9c1b304aa37c2671ccdb1e52092c78c4cdb846a08fc7a54c758a2231d264cc6f11931335e1a783532631334e283841f07764d1496f4cc7869e0d4403c84cb075d3316221835306a24b7265ec6270e6907be1048dc51dca07bc7834cb9869e0d449894cb7899a11841a886e9193304c42554c758216058c9824c7182720bfa62fc1bd04453156266913495eb0cc41594ae991d6)) (q (ReplayFast.packedGroup 6 0x117435784b326de2ed44918bc70b520e745a581290db61bf441d8ff90ff20dcc1ba8bc10882150427483270826283405d816302f90e765e385a9098e04c42a384c7083611043e98bc0871f44842928513265654241ce88f308ba1abc259875d1576534c1ab8b53299611bc09486db0fda4bbc95d87f9299a0dd41c7838d00ee01cc5e9836b088237523aec6af0a262cec03c845309661174263852502521b6c3ae93770b4a44a255dc8f3073a5424890932b098e2ef450592270c0e2aec18e94f315cd2aee5de86af0dee177455d85ab1d86512c76048f3873a5424995912114222d3c5ed9525177223cc18d8b1891e710ac2d4860711e623d4263913f157e01dc039928902be043c253812f003e549c22091eeaa4f10ac1e591efa3de2f3a89fc5a90c0e1b6c1838299227d54969b791208fe70c1c2d586db0faf454c41d87b322110e76a8491212656131c28981312506549425e8b690d5e534c1ab8ac308de16bc3f9815f0fae01741ce5525a656548e09890f316c5546e50a85ab136d5426890892326554dde03c86fd0b4a43cc2539376873b12f495d848707390e6e1ba841d073553a619e82fea44f0c6c5895121a2422daa894d2bb10760d543fc8373075d44865b2814d224244a437b922702c6548ca748ecb28963b1c3038b6ca9d312e4a6d880b1ff21abca93532180f24c82913ca112a12285403c842d093e45f607f8156a2531bdc4be898529d22602890c4b90a4a4caca929121141a2d2c5e181290db6117435791f129b6202c40791290ff220049138bb4a24312e489094db22fa44a64068fd510163fe40b18509097201e426591292a3602ec07f817521f204a45a7517d8972536c4078801101a3f5428495290d5e481487c8b4901fe45f49448abaaa5312e4a6d880b1ff2058ca93d0d7169d448628484b90a4a2844a8489e90d5e115403c84cb02521b6c3ae91210ba20c1c4db5525a6562d94a91c13121e62da490d8b6283cb01540f2510982520c9c88455219e8e2aa2a8fd0d716a554765898a9f251e2be23dac129064e1ed486b551b90163fe40b180792252056493dc0bb24f54cae0a68966a3cb0dd43b3c0c30ecd1dfea0a917b0efe1fb43c891e5028d1e2e01d8114829b2dc40a68163023e1e2c5b451bd8fc250723c5c78b0f0243dc050805d0fda3fe4a28817485f31c5c36c82f8829b4cac9b38a0d14221abc995814d142a4dbc8de842b141546f68de8a0aa3df0eec1ba91eeaa33130418486db26f1545e31f929aaa2b0f1c1e180ce829b0534995845702c6047c5b4878b0f02028402e80eea65754545b5414daa2a284c99595151426115c0a68a190a8a114475f8a0d09d6282c20e8849141d0536a8a8a1308ae05341878311141a13042898a11136e275c35790b3065a282ca0a83570fda11ba0a6d51514261b6450684c1023e14942898a110d5e4bbc0a68a0aa35710dc8d5551593ee058c85d811f10163fe40ba912f04f63aaaa89c0b52a1554461968bbeaa1f11541da550d883e030c9c4550b863a2b9aa84ca112436282aa83c6f70bba3b14a7fc5a90b5e2b0a9b9caa90f06259a5bacb75085e108c5c74b7596ea109c5bd532da9fe210a890c4cb0a1212e49969373266e03fc1aa841b224154161988344aa07216440086fcaa0301dc0774d4f81de039422180bb1a9e2f3a5fbc30d17ed517e09881572542517a832d1e920ca51b2a7fd09729c54ce684b94069f87047c7e18174a16701ec2e890b326c11f2628487c8a3bf050c729454b852e35ea1bbc50d0966117409486db0a4a16bc8ef928f26f220ec41e83770f6641f47ea82e724424ce438d854aa9fb013c00f54fb899611241da54f98d5e534a89fc4bd227d4a3e25e928ea9ef113c07754f589661abc8be5353a6a64882949d29307dd53ce0de94f180ee057c111821b025e4c42039c0730222055aa77c35b08e153b605680e6a9d7028c4a3545b8176516aa6ac3c3086e0fca491c4c729a9248649181bd12411d9e3248766a9d3181c3578ec728963b2aa73cfa907990536261814c8a7b14f432b843f09d213ac20884a50ea14a6e20e929aa9cb202ca6e8fbca9c712e4a6d546d8a1e51b25fbc5af0dfd1f4e2878375097a056c0af80ff00ba51b43e9839e95a310943424acb95962fdc2d78ad0959716ac2d48acaa9c3131c2a054df811a03baa6ec4d70a69536e2848534a66f12e499b47678d0a1d9c2025063823e418aa6cc0c31a9d535e22a869aa9ab115c2a354d3885646f28ebc41f23ad53469608bcea99f0cac59d454b81e2152a3efc3570fbd53365a983071585532e5a98b1d177a1b6c88154c986ea4de28dec50d06ae16a48de47df8966143423743df8fda1fcc83e87df07be1d0a9e6c07d2799531e2c18368a37b12f48de54c58e3a0cdc3a954c380ba055aa60c379087a4892a5fc07d1fb552f636486c10ad14aee25992baa977030c3f554b98d521bf2899c42b226546f623787f31faa1f5c41e91bca96f17fc1e652e78b52454295bcd2b049e35f28c3c4c306f210e41d7502d86a240b2380c30f06122be20a6c45d098205343808373256d1e1621c837909864b9ca0d414d89821c0441e88431faa1e142379187029952d630583e0a9673adc85e8ebc8a7b195c21f93310a7a14faa58d2c50ea152be8478750a95b1bc43a854ab91ea23cc55f8b4f28e6) (ReplayFast.packedGroup 6 0x3fe40b1814d0a560e1403286f70a4a04c43788ccb00ba01dc08685dd024e2f0c5e38acb28460e7c1d08cc106e6122424384ab070e05542368e4e824f12f421481270b520e840d2c35716d1049e25e8bdb15860d5ca18410d870a01b41b5807700c61bc409893470e3a14ac15a813f29aa1d4c3a88ccd1d760c94329834b15d205dc1c181e3024e049425582fd1d42055415482a7034a394ca2f908f005e0204364875b1d961df40864ccb80ca1bc428584bd0a6a20343c4880b1ff2058c0a6815701fe32d405092268f57142c25e8535101a1e24032815701fe32d4050838502220dac08786f7252e028c5ed8ae70b5236840f48ccb037a1eaca554da197b60e142ee8abf1d5e368475c820b07b635ea913c71d0ea60c9491351cb88ee01948e5814ca39b4a3c4db51cb8952055c02e92a1251212f41c291cb142a508c2d48a0d2796203c3ea83a106ae28428e5c71d097a53543a8863f141e108c1ba91cb073e16bc4db51cb88461f443ea87e1101e4a6c9c944a981fe283494b8a1088ef019423b84a916c601e426592ad23951dee18388290f661dec41d83732852454a8e5cb6b213312e459d925316e512a623b8b63095242645b551698b56454a884c6db060e442286dc12b021e056284cc06500f2132c95684b90a1614d4405880d1ff21e245b690992a422cea84cc1631996375693d90f28953019403c84cb255a05340b98455298a132c25284a902224892665c077251203fc84c447780ca1494508845d096611dc50a8a0d1426282c286842d00f2132c9e592ad1016203440789e90fc23f5440081290db61fe41b98dd5099601e42598cca9bab019403c84cb255a27a45069153136e01cca6094ca99971694a8d83b325120d5407f847088ef019450884b308ee28645068a13141601e42658455255a27a40948dd51076202c66593cb0b4a107c9938a0e9bab0cb436c8ff920fa1d1c910863f0c9a1384507948102f9332e8a990b3136d11de0a6806502e6332c24a84a5141601e422a83b5075e12a42e184769997531409890f3141501960328966957718fc9bf477f8e0a0b1c37e448d8e3a2aec8b4875080cb12349b389f7023e436c0328dd5222a332c58d4065a1b627dc0b1932b00ca2f645f38511020a0cb436c845d0982047c292877e80cb27dc85d880d1faa142c99584c116d2496c032514b820a11ca665c11f21764c0c40593531645019686d89f7225e4ddc4fb850b26e6058c08f90bb10163fe40ba80bb101e42bc260848d029a14940328b6d19963b2c759842f0df23afc3fc843706ea2d9a032c44f19ae03b4075805d00ca01bc056814701fe0b7446391cca1b7047c4fb90db022e4db46ea5115823e452a86dc9f72722436c8e58bd8a1b7053424689f726564e44977930f15ce142c85d880d101e1e2440090af21b644542d49151169e041465a932504b235ea88acb5324ca2f6a86dc9f7217620347ea850b029a1c74260848d21b6445492dc10524b54e460a689f70de22dac38e93c0a6ff09ec342530f8c6202d4a37514b861e452a8e5cb5106124e4286dcbd925ee2d3a6eacbd926062c625dfc105163120ce005801b022512364b3814d10661fd44fb8163091a2efc5e6930f178d2efe4fb8833029a1fd428d85df091a2efc5b48b6d06ae10ac2d494b30cd611045b34bbf82c62efc5de86d91ba9413e195937e9bab2efca8891ca976b2b245618abd0db25332246c4c1023e053428d85df0fea058c292871d209e37542a28ccb092a0c94220875122f618fc3c787910f261e5c7ea90af0fce53cc5da8bc31782144408290db06ea123423954f3898253cc94d8bcf020a16caa79cbbd283a2eda4b2c9650441535638e8848906720cc4b34d0d9f5202e2419c4c1023e27dc0b1932b29aa2f145ec810506ae16cc41987ed0fee02847fc876902ea34340a354d58982058c08f90bb10163fe40ba80bb101e42bc406878929aa047c0a3805d21314cae99589f716d6047c0b190bb101620347fc878902ea02ec5b1807b29aa426684c8cb4a99f0e14a83532b93ee4caca6794d5820a2da2a67c11f107e2daa447c3d3111d4bbe9778eb2a99b10ac86a864507760dd43f2925509b61f62a65d41d141d1bbe3778752a3cb0a5c8f2523d8a0a041c35a923ca89750745e75423885e10b45da54058b06406a9c9d2df17854ddea678b72a6a741f4a11532b86222aa2977cff512820c2455252d7829a1fd450a52b3883e3afa94ac0410231489ea288178a3df0d5c4ca51b5a0fa47228b3d29508252136301884ca27f01dca8080e5083602eca0293f910151ede24984128ef71b643db90b50ef6216496b508b9076422c4215129844246d410d51218db243e438284d5256543e636c9166a05b147405a863129a93f3691a8fb70e751f1e26580790f8e4e4c9da808d2059031ea6080c71f99437622a93610ba203bc1b8869aa11741f484b9352a0971b648254ec1a116206a6d7cdaf0d091fd628d87f49bab413c24a90dc821304243b14d4383b2350a6d3cda720352aee38e911491e710dc75f414d829a2dc23e9c05d22f905360a6932b21722dac0a689f716d212cc2878fb1101a3f54a8990f90ebb05bc6f543878966117437e92bb1076210c3fc9097070e14ca1cec62904d50e661ba839906aa3f421c7c32d02f105360a6852522420e3c4be8bc3098e)))) (q (q (q (ReplayFast.packedGroup 6 0xb72063c065029a025408690b906c60e845f185a9018e106c21b8bd109224c3c0bb4491812a0dd4032810d21722f8c2d48ac107bf0a643b340c781de42e45f188f902ae044408781310efa4d1c9568491091e05cc05a80ad15ce007c1ef80c701d90f7e28e81730e3a05a428083c317a210948f243a186c627dc032815701fe05340868095097a142c1b58535101a1e24a67930f15ce09649928b6d073316a46bd4387897a14745ed8bcf0b520e621b1c9f700ca055c07f814d012a12f41c2810d0a3a42e40b9917106c602845b5836b8a163f3c65a4363889e055c08880e72526031ca8a4177a3ca2b9a093d2b908e5031e3be813100aa53a204ac095021a2d8c224817700c902560868b630892019468f84cb00f2049c85c814d0a4a4ab486d80c706c623dc5a88be317b204a4288838701fe04441b5809515810dae259845d0db616ac1b5438780ca0dde03c815686c7031c0b1806516c601e40868449024e1bdc25c850b0a6a202c4068ff90f120d8c07f8cb501423754073436380f2132c86d84491a3e4a249828159223a04741da83af02ea15741b280bb29da007a063c06516c601e426590db255a053408684491a3e049c85c8525142228544f48a13110e141409480c701fe04441bb809599a243cc24e84a7025e0ed41b1801f0b7e0f1c0569241012a039a1bbc6db0966117450a89b72a360dae183916926f220f41b98fd524d5031e25988872172284c03c84cb255a27a486d84491a3e4a24982911d136e0ebc8b483651086007c84b80c725be109c5074127821a01942278b63024e05de265807902ae43cc253812b075e0d9408c412780ca2d8c2658079024e0534086844f2172149486d817722e2426447b8be716a22f64195812909661dec1b58ac082ef01945b184cb00f2436c0a6810d024e113c66b8525142227a444384b302520c9c0bb8a190ef626dc1b5c0730f8d05de3be848c824f548c0324063a55a41540368063021e007c1e380ad25250436032814d0a4a049c1d084bd021a2f145e1851b098e128c3fa854108ba2f345e3841b08821b645e083750c8a507c919410d874201940a68387021a146c26384a30fea15049f2841b088205dc8818be129a22f6a0bbc065021a131c1d0814d0946146c2a0841b088205dc28a8163070e4f943fa84bd06d616a41bb8abb00ee23b49608bcf169a4a241ab8129065603fc2d987ed07be3fe4050945102f923b65f08bd7162a4a221bbc5a911f64b045e788ed169a23c41bb48fba7ca12f42928be116ae2f5c22e8129060e53221b5c10d029a146c03284c70a8211041c384a327ca1fd41d084bd0a4a2f6c5f68b5311fa23ec5e9832b02520dd41b592ed176a1fb4a139288821b0e1c093810d1636284c5a88bd906061b6c5a44387874201940a68387157e146c26384a30a824a0c20d84411592353c2d492c1179e4ab482a805d01fe488a6a7cbdb1586353c5e94ac997c22b245eb8d4fa0aa16bc58ac37501fe204a55fc3a1024e043458d8be317b21ad4a694387824e0e84032814d0fea043458d8a1317b21ad488b87ed1faa1f8483e883d062e2fdc5738ac10c4e4a0c24a838717ce1b6419693ed0e8e169431f864d28062f421d0c14d0742146c2ef8b62957712f42928aa502522ed23bfc299201905de03292d714324b045074127824e05dc3bf8b4b285a2f0a3bfc177024e14bc1d084290a0e51045a784b90a66202c7fc917f142105de093852f07420e1408684b900ca2c5458c84290a0e4a5c29980ff101e2004944951c824f14bc1d0810d00ca049c0bb8bc3141a11de7eb8fb082ef0194297810d0742049c25c814d0852141ca208533101a203c3c48801142205dc5f086d9153e2afc94480ff196a0cb4050913e82ef058c25c8507085214cc4088831101e20044058ff928820b8438e86f108ee2f6c2d4877f091605dc0ba832515761d6254fc5af061a1c12093c4b9162a2c642148507252e0d5c29980ff101e4a243ea8127153d33368e689e8998305840be43a196d60e845b18cc1199742644fb4cc1a64201925dcc50724c10e861d08b6a969312cc085933a874301941d0807916c50e861d08b6495972be48f98b4e8f574a2403243a1821a0e84032810d02ae03fc5b6842d16d247cc57f4713885a50e2254d1bd10150e8625c8065029a12a41d090dd16262d2418186db17724cec0858a0a87431c7437893230ea2535431f83a08953053425c871d00ca1bdc0ab877d0ea218fc32b83a10996115487984a7076a0ebc2e191d50e26010c6d487328743141c1d08bb688ef141c38e8b4f0de21d44a6a863f179e0e86061841f271249cc299439ba13e423a1bbc32b06d70c1c1bb41a5854e15aa086cb6b08ee01940d2810d00ee533a086cb65021a11dc0d284bd070a01941b59507251203fc94b8be124a61eaa1b5c4a902ad06965b28065070a2b2c036836b00ee017425e84290a0e14cc40787d5034a12f41d0839b1d6e16bc2218abc95972d9425e8507085214cc406878910161f840328acb22fa4a5a565c15701fe12a465a80a11a9d04360868b6a8efb125493a43878e3a53543a8951717a1043623b84bd2396058c285853510163fe486b91cb0a1611dc25e8535101e1f54032810d169e2d2c94b8357085203fc9448aa5024f16bca6183a0821b472c2858477097a14d440787d51016) (ReplayFast.packedGroup 6 0x4cd28ded01103a215fc1d9513d8b5644f28d7c1630972142c9ee517d8972480a1bbc19906ed45ee0ca85dea09312e42d4853120921bf20afc18f025a1b94852415b899a03e60af815b009e00d407c5167806e45262bf81d0a27f119408c4f978df6361a339cf690df63dc2338c6731ed219c47b246738cea19cc7cb511f8d460ab2885c12d2106060c076816521dd440e16b948280c3011c01080609df7025c118425384a63bea1cfc19508a1050625f848902820e7a880c19d129143f63f0907d218d23f637386e30ad2414c47e50f18cae4a1a871c00f03c50296013816f0149438604180a6a1bb0144109807e9ddf3b7c77781f71d9d094e123825504a6385284ac5a1257920d638e90948bfb17f411544d3905a20d43f090970a6e14e4269847907fd436e2908507254d11fe23186d287fb11fc1fe87fa8eb31bc43ac50c7880a100c24392309b4303346d0819509d213b420990c3894e060a84cc17b02f2122424584df09c2101c8718748a11704b40c88188a0ef0974a2b4e5b9d020b3472d505588ae4762806d10b02ca35427ebc6e525313f462fa90309f9f04144224eb983324a0a420c18f02623f6403a88409d6f142c29a4e4f82621ba49a34dd58b8e16ec851430d8f260c343f38479080936a628485368b9317243884da1832a49f204cc4fd013136162579348892312bc24845b3896216ca2ffc5ff28e9353e25e92ae829712fc0a54d05897e430a09bc133026d17a61a685e899af148c8634cd1896a447a335c4210cd5333616986a30da5332e24991ae96370cb43238b1a942704a45094c8ba0ee2be25fbc0ff10452fb6314844707e52f0e2dd837b07592ed608391d296a7188434d4b498b3a198258dc80b16333fe483e87450e8e13846824b158dce1c4257cc80b0a6d2b2e4e98222957f0cb455f4ac9890e361255fc717281e2afc42e847d212e536a55fd40f10ba030c9094abd86fe104a414c30510512aee1968647186a1d1442e90970f2a4eac26b917a953f12ec08f832b0dc24ba461a84d71f79284e3708fbc902f017c40b45878b0e0fb24dbc32d281d23f62e0870a91f7047c0bd47018e02253c181895c91e312e484548ed986a047c25c86d9282a5392421c585037a18da41ec43d286d1f1e2e187c68faf0d5c8e047c78b6e15a23d5c4cb23151e3623092e48ef716a433f47678aa61594368456b836250ba2aec3c308291556318873a89231414237448d88ca118c1594435878610d2218c529220110063f08ff909c2137493743df8622458a1dcc29326fd0e8635786fc870f0f0c21892aa86c71bc41988756861b1e4c7fc87e710164f420d2c44325b90536070869a821b0dfc40e40c7820e43f204ac11f061e4522031c065021a42e404a8063018e01dc0a68b1b21722b0418685af14262f6435a911721e21bfa0a6c3b900ca031c03b806d00ba018c04a84bd070a0534086851d0dee0f7c2ee94ff074210bc20081a50a1611dc29883631016203c40884370fc21f544188386834b06944db440196323ec41b1880f086e1f548a08b1687bf01b428e844f0c4a05dc1f884fb06de161c39d43b9821a02d45738063073327dc18b8afe82ef147487040c7821a019485c8b6b00c6025425e80c7077205dc07f83a1073210bc0b1850b15960f1e3c6853282ef1eac0bb43a1874228521dcc177018e018c04a84bd070a0534086851d00ca1bdc9419289092603fc1cc836b01420e842d4842f077210dc1e191dd1d7a0fcc2c894a487730e8421785a90a1612f429a88111062203c3ea880b0fc20dac050851d070e11dc7f18b1706aa0dd47e843a1963a11dc5ed4399942a275c508842f23e5069650886b525be41245fb4177812a533c063c063012a12f40868065029a05cc22780c72a0203b405a80bb15ce05dc4fb81630a1614d44058ff902ea04a418b8af882ef113ca8080b302624a0c9449171092a046407d856a818f05340868625089e018c04a84bd0a3a27dc0b1850b0a6a202c4078ff90fc2200406380e707e602ec1dc83c302ea10042458b17153e2af2063c9f7012a12f403280a122fa0daa031c095097a019408690b900c605dc03b80c716a22b0436d85af060e1f5a063c06502ee01dc02e8063029a043404a84bd070a1bdc06381a50bba53fc2858535101e20043ea83a1085e3af48a08437169a4a3c55e417780ca043485c8b6b00c601940a68095097a04340bb81a502c6142c29a880b101a3fe43c4815701fe32d4a67930f15ce4c9412c83992a3d0e865a9928f15850d8e1c28ebd252610bc21183c317a506960318065021a025425e8525111227a45088887142a04a436d845d0a0a14c4405880f0ff220041b98375199a283c9448073086e0f0c1e5810f22cd05de031814d021a031e8b88cca80c70534032810d012a0e1428e90b90dee05cc063807702ee23e447b8ac10b5e06942ee8be300c60d8c20d843717a20dd41ef406380ee42e456088f711f20e1405a80ad01be034457390ef00c60a6c08791e109263d7c27e842508262f420d2c1310a3a113c1b18063015a1254877848d034905de03280c700ee053404a84bd070a04344fb8177299d0d8e036929306a613f41e3836282ef01dc036851d089e189466b817725260fc427e83c706de15541b1c06321de05548f04177814202d4056836b01fe517c15382d91916)) (q (ReplayFast.packedGroup 6 0x21d6844949090e70d3c20e83571f1a3a143578105112d21c61a7887310e221ec43a841d0d5e0d5c7c64d0989964a0c68450f3831a04b48794c9989963262a8cc1232a3152460969490aa4b06549b342cb889e02d416552cb89924b2aa8fc6311a9948162579204a9ff01748d954838ab6004c0f34ded901651620d9c1b31bd900962b2801d0ab6004c0988cb70dd242140f182fd05620b44012528ba5164afa74fc4cd0dd24214a418e9f20a12456a8f88910a22245265cc18d29fd21e6a03853710e2106c2138cb910f1547e28585052a3d548e0968458a18b1314862552188aa32e2994d3291d89547e006801d0032004c446551d866a4112a8dc6a920514dde25c80ff26ed545e25c9376a87b1c743c651678432459a627c32d189d13c627b84f10955342e2768d0aa77719245eb51e78c4650f26b0c37506ae35828b1c50b22c6122c41f4ccd8b1233321d0c4b10b520e82858c12306124eec85893d2a0ff41fc9e9447ba9b611ec8f355158b9e1a4aa89c325272d544603881cea24744e48915509806e01faa83c1ff1e15540638586e30da545a6a3c9168a623086c98882229fe7079c7f954ff825a5052980c12326014abe32292aea4b7109c322925aa9e7173c34d54ed8dc20ca45dc54e9830613f484e485b90b61f9c94d54e7898a457a9dcc375084a19149dc9228a9cb040c288925ca9ab07b47a453938d824e4aa69c3571eb9534657394cf92920d1aa66c00703a5532e19886f128ea1d4a7dfc27f16311f6e03e8fbe87c31f6c1f04185825a0ce40c254c98a3210cc2a254c58dc21d1a850c03b214204523f7c1050fdd530e08b8e52a967065482a54b188ae3ca2a33c33528cd52be3fc87ed0fbd52ae2209326a93306b40d5821ca12b406484a470789620d5c20e83750e0d522e17e821700613f1e28e8fc69d3f04c416a82fc9d1f3a7c1038e8ea90704c4a4553638dce16d43884829824620a2810c71f20424d8a9eac07921e6472c0ab812b27a90f1e2858163078d5206a4c842109121faa300c64f0c012d4e2e18b52a4f7108c93d547786620bfaa3ac6e509923754388545f9e1e080c780434583320d12911c3272445514622483f2a4d71b949359410a88314ac4a281e109ee4a12a1cc19b20a93f3e0b184b51f9d50de25d924c8f1b006400e81690f1950c621d92aaa0d3017c0829068a85f15642ed53e1a7ae4f8439a537d833e4df2a16c193200521160b18844a85319349b94ea39d4608ec755502b805e40aa751c24f1d45509e2368ebaa83f37ac75582391d49505603b8fbea7ff066c03150eb820a43aa21cc4c308724bc495553ed89921ba49655373a6e616ca923d00309fe491a92dd25b25bd4f8e3709390a7bf1b645dc53dd8db24e4288cd0b522314f4668a8d1305c633b29e5c66f0cf235c29e0c72b1a554e4e38f9234a723501c326880b0fc241f4918d2311aed4e26082847080cb0684032537f8146334a090c0470242051a9bbc6af23f14dce3f687e125354db60cf8fe8a6a7064c1a3534983260d0299dc51122954cd6288810502e14cae266900ca64f066c6f847e9897a1abc3f4532381fe02841b5531f8af64d2c2ec530f89921762982c4c90dca44d438886c70d7e3754a585303901a3f547f252f589fa13b4224836501660fba8cdc1632335492628e86312491440e26483b4a11704b48454f2f8b12440a6dccf2f072a36e2348d26b0d2141c6196907102c24afa977cdef04c62b9a8b9d1730a69497635a830f24b93eee7fe85f51f754bb623182b0a5d304b40c14a8f951e2a6435c8a8c951f1ac435a8a8e95d32ba44744c998a5632625f7d4e70a012f769f18bef17ba1ae458f52e5898e066c94152dd8bfa4f6c3a850398bb2175c374903898eb12d408f8163021621141638c74a5af03349ff52c180120aca779c71d27bd396e72d82cf1de54af630f931ea5731944955518fa82215ec62a473d8e3a146c41a87390e7a1b048c794aea55f1f8483e91b70e83121c3a050498db241223dac3070f694a9e19688eca54310b429b5299a10a468401a8118a4fb1b4c387527b86ea4bd2852c333031e04b48b28189214a125407c415b82b6062293ac11902b949cea3b880aa4c3189c6a6521989724862845c191098e4984845526f80b2078a935d0570e464a128c9c0ff2325498607c8184a4b743f4405523b8c8e2c622c9c7370e161c342c991768b0f048c18481488897112c312851b0e721cd491d84fb0b0d490624e848f02b918863108568a46715e438540b7815e02dc00f4eeb883e4f2c86d880a8f9b0d2c3e64e7d8dca1d5a72cc59720293286230846309ea13dc6504369874a0da26f8c4c70a8d17961198228859b179411342cb8c520fc2160c25d18810af616082cb059a0af473e42c185820afc1678eea858339641608e5e9bdb37c412c82431bd91db6337876ca44f06549b75223818604a40bd51c588a6471287ac19b21e9484e1998342a2170334221910aa1ab05940c144818c0e0eec28b86450e2e148c1ba90d524aa1f8c24087dd0ff605b41f05201833a43d26d0c4411b4104be097818d0192060a730d2011cc20afc776520185960af473f437b86f60eca510c5050a0e142c51051e582c6480429b51e18cca1a5a8eec6d10e6947560b192daa3a7058c36d87b4a39b06ac0d6821aa39704bc87951c18972) (ReplayFast.packedGroup 6 0x19927c8ccad07b632a26a9cc7704ee333a575c08527b6343a4e1c72b1b0d08e610e820715350216042826d04de354c11c8d028f87123c24d870f041a3e5c4e140298052009c64e431f87ae3e42042c0851a7509ce6a4846d1a7908e6231846528d5021604282730142089414f80850ad60b7411c8c9b063e16748c7431f8d52460c18f826715d62524411819d15d90c7e231846115ce4bbc0e492cd04cd021611c8085056a05bc05287c3063d463e1368c9ea307118c23092cea297084c1fd512b805207fc0da51219a8e0a14679427384e632ba876c949184943a61398d46a1bb1c443685087820a25da838c1f305c62a92817c465093a123c93a502b8932123c1d983b507ce49da80fc16f0286249280cc46525293fc601c94049f9b164423184610af24b327e2c0df07593e96019846108ca0234a7e4f999946050c6174f23891e518a70ace1504b2090c6fd4e159c2a09047914ce1849209446704f938a9a153c32f4f9187b235527c7c4b121d91d3e252874f08213e3627484109c433e347108f8f07b23e427c6cf8d1f320f5c7154f8d87aa0f6c7114f49866e52b419e4e5f8a7a0cf272dce5b058a0b0c1638e5e9e2b1bb48174f0f81f6045270bce171c1d1f7e28484b9269e48aa242c6af0fbd0ff624283fc9e0f142c8f247d788561f5a777c4b922413b9625790868b0f13042c347078a1a1c1a300c7250c013b4625a93889d9f1bc496e4ecd8dca463a764c507240937762328ddc9d43097480f4e8d896a4cea745c3c9257139262ba902a9c7300dc86e4d438276350a68bcd170049346668c8024813313d404c4c8384c2320a04ec09d296d331666280249bf314747e64df1824651226efd28329e11f5e25987d6824f12cc093460d8a2618323b0c4210ec1377624e93449b9b1434983439d816a0e726dfc4bb225536ce03d93b49a8701ac6a14db18a364e026c4d33d03ce015c80c48cb84524f6c115800f1196155c0f34d098a164a2a46dc959020a2792336c66d168107f60fe88db1f8a08341058db291b707f46d88f01041e3c3a0fec8db03fa07d40fb8dcc83fb236c6df81fd1e91236e0f981fb03f23712103c20711b63bbc0f981fb1dc9081e684945f03fe081c7834d099d9e3b341068ed091b707ac0f894d4919f233c78a827f1c71233e13c82771c912336466827904ee377a466cdf904fe3772465ceab1d4209e476448a9950229e43578a7e90e7020c06091ac90e3066c491486b899a063c93846d7837a3fc229cc11f20e10d262b0855322950826259845d0a420dd4a574025919221c446a86d706920094467820903322214435811f0a723e344654539823e0d3c9b088a9062214e420f88cd19d221ca29cd26711a5082636b887111aa0d2401288cf0a72232c104845510d6047c46d92b31199236e104886b069e4d84454831119d22214439c8e11b12234a29cc6d7004a21c446a84b90692233c21185391d7e202c22787e129b22332438c6d7004a1bdc467800d0aca00742a991831196067c9b387f508ae234c46686cb1be221c408a88728daf009446d8d09033e1b5a684c02511b6232c25e834911aa221475b86d7101606647fc919b10d5236e44280250dee34941a48025119e235425c8eb710163fe462592e310d51b5e46d86f71196523c9b543498dae21ac442834911aa234c082800d003a045444f81951ca5239e35781051d1922e635790e890eb3e947458f928daf227c1a488d5004a1b5c46446f58fca21649dc46d78a5a131c0c886f710ea13b49004349913e14b401286f70aca156c4648349025a063c36b88b91196132c9ba92131a121bd236bc18f025a14b401286d70db24dd49bd88e69173233c442850b2722484c4734349804a12e443588b90692234a843c10523f10d261a491f8917321ac469834911a63ec440790af004a1abc470886b0972161c45c86a9210e42dc9f15087865e064c84353e383264222745c46d1d1548c606b83aea35f19349155183833e11428a5cd29235e524282ac19f20a9009601288c921fb067c1a34e8989d64db257cc4b50a221e3c7ea951b229523760b18178804b23540129353119112a687e8af8804b009446688dd0952236a6f6c0791fb512a6467841f0a0e227c254853691bb227c46788dd004a548446688cb096e516440587e129b1309e7fc919a915b12dc94d87e11bd921e626483ac90c313241d9465d81861934196830d2131169e2838c26804b009446e44d38dc224521dfc5cf23050d260828884804b0d3c01282cb19d222b4442831d11c10096012886b119e003400e88db084e0d244658449110a045474488d28693221446788c911b61924213802510d612ec43083cf0692003400e850b10f2134c405880d022a234c3f08fd5020a4cec9c4865d0aea0d6c47086ad084e35dc26f83bd077e20ac18e80a70e561dd433f85a70ebd197646d88cf0ac2156c28e916511ce1974a1e49158c8a48c2012c8c9099a066448a9283004924562978915110a347c45c88cf1196108c25b853310163fe49f188e72a4611641a2889f023a549e19292beaa0b030c1c74e89820a3a2243cd0bb10f152461a78353089a14641f752e3823e058c97151638622458a8b2c52b22c950f63228e8aa35f02d431a5165a42650f27c6c423018646ba742c32f269121ee0cc950490eb21d4199c33322c9))) (q (q (ReplayFast.packedGroup 6 0x10bc2b6d1a7184e202a0a4c4bb0206125c25384130836469c40790af02920c3c1858baf0b922ada201c423083e1c8c38e88df17562df45c38b53211d0f6601284bb02061c748d3880b101e237c5b88b930fc242bc202943702920dd45a2830f16fa532c5d7436d817618fc38e84ff06da0f648d3880b101e2dc45c98ff90fc242bc2028403286e122426f8b4502ea50b453743d987b2106c01287230e3a15b446f8b93211e108c20f8b7d16a62e1a2b6c71d17550f6638e842717250db638e80bb09760334537811f24050da61878bae863f1c7458742c783324c8212bc57b0e21056687781588493166c1c141bb906639820dac5850b02396a072c71d1749025e23292ec810b0b1c1628822808f011c337867b1ac9011e6bc86751abd00a624d849d05f5008615a8047004200a407281bb036a1e843b289b30142021413580971535021615a8047004200a407281bb010a343c0da879f0eee32cc0b790271fda325a04bcd7f04924f2c2b982b51aea360c1b685e3012e0e1412b8d5d079e5222124cd831afe15cc33785e3012e183c6ae83cf07b215f41b48d6a8377008467340e5849200840428d0f19c208cc4d98ce51fa22baa010c24d063e06f40508021136602146878499093606ec61985a31fa2084c920894901c906ee01089b303764f2c9d941bb863e06f40dd8021008e26cc2c7856d0d2627422c7c0211ae90c7e010804713660214687824d153609742c78cab1ada05bc9e5831e8b1f26cc023802103760214687824d153609743e1831f0adb05bc6578cad100a163c2b68097103e16c2402ccaf195a32a42c792770f460f3c1c2922c8f8719e49d941bb849a06ea18fc693138106ee02381bb153607240428d0f04ba1bdc0108463063e1b2c3e18cab19621bec65347c38dee118c365816f137a27143578c070f86352218fc4e709ee0214687804703762a6c12e873883770c7c12681bd03762bc427384f70e7106ee18f81c50dee008423187270d96270c0dd446184f234da18fc1bd004226cc0428d0f0932126c24e848f1866168c109815d049a53420ddc1bb1ad9080e6568d7d08da35520ddcd7d0df63512010c021043202840dd8c39008e080c7c8831f02de35744de83db06ae357c1d589b88407310411980a109ce06ec27a8c3907ea011c4d9820302de32bc6568ca9193615c404b802b104e1ddc05380d7010631ca010c0a109ce06ec27a8c3907ea011c1268021184630dc61d816f07b6080a010c0a1037630e40108d5d07b635fa010c24d0142139c0dd84f518720fd402389b3040605bc6578cad004232a4139c571012d008601088270eee09e40538c9f010608542cb901518e5080e4dd81bd139906ee0428d0f1866165c160825d0936127412681bb05a649046818c451a9632cc69d82fd02860b8c4a3420185c62d020ddc0851a1e30cc2cb82c104ba17d402381af08c611841268a9b0b9649043d181bb193e40c480941bb82de273c4908273028643b2023c04703e626cc13c8d46808f011c68140978cde178c1ed860e808f07a44d980851a1e0ad40dd8027008e025c72c85970406338463b81ff040230841d48d45100a30fc3cf8c931ab21ddc04183db014d30fe1d482b50ae6201433785e30f421d9430783db1a7930866108c3e98ef07a472c8ce515d709fc63b4203835e118c2308aea812f011c04b8cdd041a336204bc1ff04063502023c0851a1e025c0dd81e91366011c0d790e318f630fc80a8c2184fe308263dc46108ca00dca154c079ada06a63958d72808f30cc0f4820b041e301c0b7824d004e02841698d311a8206a40788e591872321c0238d3c980f301c6a440478106011c813834b214d301e27384f70e76028427a8d4118720fd469e8d4504e61cac1ed8c06987313d427392770f460e941f94c33835e118c23085f50b0a15a204bc597012e082c1078d40812f165c04b8c39041a30ca2bbc27f1921025e0428d0f006e118423281af00a2007c04b85970aee323c1068c868aef165c4d9857704fe35c22bbc9b3041a09fc6a341bb9366021468781af056a11842328caf037631ec2cb8cab041e308c01b8051003e025c2bb4c7b856a021468781bb136632bc0f4914b1846083c6558e590aef09fc63941bb83d206bc2318461005232741248203040232ac6118e590b2e0ea46398ca9010615dc0dd879f0eee029c7c88aeb8bea44b24d9ccb3010a343c9d1816f231e26cc63d80851a1e0284667826b15d5333e0d78fcd05be460c2ce8ccf040633f24d9c24d18f600a44d982b5190e409c3ba9001282e33628d6c0070461463e13b8c9698f7021468781af0bf631ec4d98d41194e118c230816f27b609740de81c91a8a15a433c859d19e607dc4e08277190e32ec06d869a9367021468789b31aa708cc9ed4c7b88c611842c8857f0ad126ce6a980851a1e17ec0d7846308c226cc2ce856903924f6a4d9cd53010a343c2fd81af08c611844d98569038a07242bf912b153526ce2c8912b1aa60214687849b093a4e8c9ed825d037a31ec809816f04ee323c3e182d305fa26ca809c27718e526ce4d982e304ee321263dd12b193e33f463d8cff004e05bc33c902720260a72895c1f3041a33f26a9c0851a1e06bc16f8aeb014209ac8c1859d046600a415a93a31aa644ac3cf8777192e09dc813816f193d3e5e2ce81e3001e) (ReplayFast.packedGroup 6 0x103e07191670d3502061a380cf0c4e099c2ff817703d21cd4119919f0cd21c9c20680db08aa110c805840f0d2608542e7811727323fdc118808112a60a743d3877310062334052827384e609e413b8e3084e739a473382731cd5254e70c83231c7a3c041488f4c8647045c1918819858a0adc7394323822e009c7318e2f052239ea013c02702de0c8a353c93512b2254c32e8954881f17ec34694930ccd103607493a30d2d033e0d583470326067c8cf91bf27c24d8411489e12682515c0038009001a00dc0b48ae301d2033c4a481ab27c208a44f0861f28ae003440c8ceb006e51fc9a086250686103427384e90e62502c927916d099e1bb4353946905da103c575c9511e4a2bac5a4c2411c312bae78c8db51cda37ec167901e92a308dc4a8481989f6502c8bb440d845246fc39b8819057208dc687840d0d32266c4a8c24d1c0609e46fa42b98572090478c8f171b6a39b415f901e8573382c7048e111b1e379470782b902860e4c4a84ae38c26187c31283470686110c34783cd04420bd417681db22da45dc23186a70e6214044a48aa5954a316c1208d06954b08dc1268c5693c31cd44d989d19292265e70a8237049e09347004925802a092e00480b8847f092c11f89d11cad102649289a113ca23b44f040cf99be074ca2b857f08121a4c34d80d9044207640ed80cf154a199a204d3d72182073434984090a9a153c33348fd8886104a11dc23b132d0556266936320a623f48ad415182aa44fc0a84ad3a89e29a24cbc9971dbd2b165d8830f12f108a61158229154b153ca664aa38bde1a2481b4a8f86522bda11dcce31dae08ec77849d1849608ec72e49c58dd20bfa4e1c19912e127069a585da82a7054c01a8112847f089411a823e937716d482949b9937226f44df89bb020e4a5a4d9c58925a5266e10a90c085931334828423f932e0b24736823f1cf1265e66d8f18849739c4736824b1ca9175e2bf85d69243165c1fd892083e307c47478e9a83f7164498741f183e23abc0f68e9483e307c40fd8e92928f0c447e74921826246847ec85dc91cf491ca0c818891c316841fd45558a3a155246fcadf0c9a2b4a461c0e51ca123065218327154d20fe37280e50ea520ce0cc806d02ad056e0c7812d02b64692413ca3d154626d455993a91561207e7ea8e8c900b132c7d5439d85961e8c1ce47498822104c31f80bb19821d223ebc2ad223e1a948ad47d3800a070c988403989fa13b40598437019a0fbc01c80e68f8701ec8d947a1a23619fa3cfc7d30fad11ee83e909708f51e1e8578df101fe161a3abd09505f91d2e08b8f0f05b51ac659d832714bd19d626486e5232d19be4e9870a8c1f10fc8ec45e3899a45722e4c2d328a516c62b8802b06b9163e4a08aa506122b122bec54d186115ee28e83f28ae713241d74389932e0e2425784b513350fd63918725211e4eba1ecc0b507e50d8e0ed82fe8293042c0818980825f04bc8ca40e586c62bfc1ec8a4d029203940af894d160e045c08281931ca50f66072836315fe13ac9b6814906c62c240b18aff160e3ec44058ff90ae60d0a199cfe516d10396072814906660db618d8afe866703940a4851709fe13ec38a84eb06c62c341ec8b090a3e12e41fa8333149a058c75b880d1faa41ac18e8ae3160e1abc23794350e5a0d54581860306d915ce192833123522bda1fac363161a03941ec8b090292253485d880d1faa43dc58343d98292039438e84eb2402253458681170d9e239c583436381ca0c6c0a4c9f70292312c493425789721ac499692b0829327dc12b81491d1228020a4c0e513aa05244f392f313fd0bde211881682932214441825713aa1b94072872309f60cc41b194cb05ee27e44ff859d0d72428c5da8149085e108c2498a03034a27f21b6c0b507e90da602f878684af275412b89f706d23f4c500436981ca28144ff89a3061e418a18fc1071421095e4ea8a05247a27fa0a4c25720a1039638e8a0709fe03940a4833306d9052638e814901ca2dc438e84eb24022e920a4c71d14de03940a4831f0e3a0db41b48e7d07b23adc4068fd5175e445c5ce43698e461c9438e84f70a560c9419883691a42133476685731182230c2bd926b0ad22d645a0934b096e10bc08e8d088ae71c7447088df28ea49ac5be8bab096e10bc1e3436982c62ebc5a284b923523fe44058eb681cb1c745b8857d01ca15cc0a4831f06d212ec081871d064a0cc4537884506022d121b4c71d1cfa0da438e8103107e047c537457d8e3a0db45d2819f02920d8c0728573063e1c742758fe90a86045c3678495095a1d5c192857d061e0c045b0457d820621145478e8081cb1c745b885731fa60c7c0a480e50e3a2dc485d880f215e50dc1b18b448ae71c744bb41498e3a05242b989768af71c7446088c31ba915ce3a6834506d9100e35a8bae87b312e42578c1286db1c745b841498e3a05245d28b711fa629bc46f88e10e9a0c7c1b68799175d0db688a8b9c82931d3418f871d09fe0db42b9831f06da15ec3348149004a1d3431f871d09fe2dc45c9857d07b2106c201457d818629bc0c981868af705243a5874d0e461c9438e8b931756109c8d3880f215e50dc5a28b4905ed05263a6871d09fe05242b9c11d023e062c53741498cae1d2c3a687230e3a13fc27d88e111be2dc45d592c50292062c53792fd16fa)) (q (ReplayFast.packedGroup 6 0x4e6434b8693237206f422a918c8477189c9ae8f7901c2193c34b41bb83763c641238ed6837708f411b8ede83471a5c2c8869a81b703840a685910d2d031e1a888fd004902560d881bb1155009e0138347012a2524313935d04ca02ac07091e0812b009c1a3919f0466025498e80db022e068c39a8253029a1aa435e86c301c233dc63e85a50b6a1a5c11d8b07018e22d419140c78cce158c063823f96062c143838b0083470d1c04a80db022e08cc11f80270c0618944048def0142034c07081a30e3e1af439b91271cb613a420a8b071606334c58241a38c4a08cc4048def002e33dc56381930496184c30f861122da16d49b1870b091e1cbc3988bee81b74e4c6a680cf00361974012916c812b08cc11f8027068e064c0cf919f0712025495e93930686006c192865d004a031c06d86a90e6a0b7c404874b007637ba063d07b089e4a9431281a2812b0d1c0cf8389047e009c0c9919f022e09cc04a840909ca064c1a18325018e13ca272c6a91cb5102635481171cb629544f28b311652236c051836a812b0e248cf809506860c942048ac51621102627984e508122814187892689cb0c5c063cb0d11da253204ac09509ca13c42f080c7065a10222f0ca2b254e24aa063c0c7209624ba272c4e5062e24d47728a50812b025452a83171361025627889e51472289c4998095145d13c618b84f089e72934536893715ae299a278c4f1166243fc4ac44f19d6e203c40092d1165e3b944ab44e5934226b44d8891f15ae26aa139d07b254a189438f864323b9092e11984ed09f213cc27f8d0b1f7637bc047824b02d108fe1a382730cba045c2218027033e139434b8651270e3de44a48b09047708ec162823e89cb0d1c139865d022e17842218027033e467c31386250c3e20244a48def0c220374069855908c61c7c353800509e21a2420a84e90e6e1af42728317161113c611181e309e11a9e31386251bde005c67b84430a5202e400a8fa9107a36043988aa31cb6449c9f782231542523459a465d804e0d1c95e939300360c8c31386111291006e005801b022a15aa308c6250c2620246f780d319ee005c42a810d0ad117861a38193033e29a2272ca3113be24b45118095145109ce01383470326067c8cf8ad304e6189c312880912920c544b88def0d52280406e80e1002e139434c8feb043e13c60f78ab289cb189c4048def0142184c30f862515a6009427291770ad21cdc91a850314d24da40b1878f0f124cd40b881031659005e00b8c8c89cb2b4c2db8b97020a13949b481630f1e1e2499a44e595162a1c54b9429150909ce1a3819f233e064c56987350d520c52040ce8d0fda3fe49b48a8b150e1c1c5424027868e06ac01392bd2726020419182730e6a1aa41a183250326067c18a432388861a6c34b85910ca215a400c835106a608c447e80d304ce2742139c347033e009c0408d4d07121cd43548343064a4e4c95e81ab0326467c01280db20f6113c95281a392961a5a06dc3230346036c5c841a39322301451282bf1511036ea2c880d1faa2e6c5028e8d12e902061a3802706860c949c992bd0356064c0cf919f0c06189c3128613129202042b480cf03461aa4169827301b60c541918b9b17222e149bf8a0486470c8c2728ee5141223b44d144e5973e23b4533432392f225b49ef896a862b25c45cb8a0114d20afe746905f26d10a7629094a284e71bcc2d28c410d1e16e42cb8c7905fa03a408e80bb04e509e62148d0884e70e241398ba3144214d44058ff902f624ec4d68ee5151909ce1398279144214d4405880f1ff220040bd86ff127a0c44523427995be267451a8c1106224512139c6d90dfa20ec47893f914d1068e01381ab27260d1c95e8613033e064c1a180810ad2033c379862704f2068c3e38595099e09ca13cc6f322460b740e181db022a04d417e41a383560d1c01392bd2726189c312819f03260d0c04080db0c2615a406786f324ee2524192919f05da068c34c859b04e6133c85995110761068e07080e30442068a139c2ef09e21cdc27284e728d1068e40480a5039e00dc0fe8cdf01d2106c34582731f02237c13c81a3138d09e63268aae84e72b5456e8a450cba2b8206dc4432135033e362931a81031894313939306a200741a9800d004a33dc08a81cf0a5223f404090b301ae088417a82f305da4dd416e86c5099d0296792824d046e3812040c1ab18821a3c34485b922da004c00c835127f5009e1a380cf0c4e1cd42c48027029a02ac05881d10b9e16240e8821503561d9c9cc8ff71fde3c5417e4027868e033c313840f0e6a064c0cf8267010240447979453059600140038009081a036c22a84431ff6009c3328692804f0b84313841b04ce08cc8cf86690e4e1a3411885570bc24d540f186f7004e02941398279053a020c6c781f91bed0a7671a81f91b2d09e671e80831c1509ce13982bf1b3207d471b4273841607cc6c680831b29029654e80a5053a09cc3d487bd04f20c5408189b884f309e415fc083119909e671b82791c8502963b988191ce9009e01380a504e639d41918de484e70a743d3880304e62332052cd8b014a0afc6ce81f51cc90afe10581f31b3502961918e74804f02943b986a7057e009c70542bf8646050c6c740a5814a009c46640a5858a233c46680a50ef21d9430883db057e3dca3b9c8191e85) (ReplayFast.packedGroup 6 0x61e829873481b703340e684a711fa13f409c81dd0cae036c0c341cd8886033406381cd03ba195c0c184fd11fa12940c4934701b5039e06680c70886063409681dd0306062427e88fd01ce07341a384fd11fa129432b93470671039e03680e72522447211dc0ed006603aa09bc0cd01d202c49ab8137293508e64a28fdf1039083e9cd83c302d107fe221869683db12ec8b941df894a4d1a0eec0cd0886105440e84fd21850736066801f026e498c9cd40db868e0ce2011cc4b004502062a8942e804f06649444023804602044b181ab0c4e099c0588735004e0d1c0c980e101b6034c34b80c706860734a2994bd0c9e0cfa0e6c0230102258c0d5862704ce0d1c06d87350b12034c0639177029a0d0c07085a503261aa405a8027037a53cc2e88215223e045c36881ed0d42014419f92a9047e2c1a028c2b7058a39fa011c02700464a9402885e1007a074c95e81cf068e038406e81cc83a7515c9ac8734839b00f434c80b90442003c8e84169800a003c05c409981ba0d1a028c0230102009c04c8def068e08e4028894515361a64071813d83fe3be46d6820f1dd1014610e822300a2474413a4099810202644cb94ce81330d1c01192a503ba162409e81d3000e00dc30980990e621cbc0048081032605a40e6409989de0f342218699013203a20e6c58903a600340d58f23129207342318aa50a01073636893630ad104f60ee8589004e07340d5802301020d0c36083471292064c4cb86130e5e1cc409e840f267a0cfc3c6908e827b520c2b4859f0b3a04f20eec1cd00464a94013873503ba0114961845500f64e9c4b280e883bb1cd40e681ab0046009c0ee947f05a201041a183470326077c20787350c3e045400e839b067d07963398f4e83bf07741a3819306864fc40f241dd839a4d8439a81ab0046009c1a383430e16067c0c984cf03be520c0f2800503ba515c8b682dd08c61a946c441e5804e47440f3859f0279077e1a38735039a06ac0118221081e035c037945705ba077c063c353018d077e1a380d703260d0c39a861f0102009c0ef93ad03ca1cdc38f82b283cb13a4276809e83bf0aac847833e839b4f8495e81cf000a009c0ef802327c24af40e78037039a07f454d41cd810201261418b491e4d008e11d85e1068e064c0d58643004e0d0c0e680231f4e0b4439a91230d1216e4278916d213e0cfa011c1cd068617841a381930356190c0408027004631e401e8cf70b7245dc83d80b90126012439a82dd0d1245b4352813da3720cfa024c1ab297a184c300833e8047073411d85e1068e067ca6781931882020401380e900920a0c0114049842a0792011c9970c4a49dc34484f10c2631040d586430b4a008c05289bb201e52f42db84cf0cba16e40e78005001204f402482b92695197627a93d11a2a3164a05868d1f321bfa15cc24118b501266878d072695008e70c82411e3e36d477e8f1d1e3239b40fc804907ae008a0e6c23b0bc2533c62086430102009c0e681d313364b4c8df85d1001201044cb868915d6300c4a882b8850708dc1268e0683cb165c0f241ed9e5639141418f1083d719740ff8aad03da3d3c0f58f1083db07b4a83465d9dea3ba410581f31b5a2ab476945e181020d1c2b189488adb2a6c102c1ff1dea3ba41058dac83ff08146e781ff1b91081610292c68ac73b749a182371dd113c61a883530822009211dc23b01c20d1a1c4c38909e208dc1278eda89e33b9c1218ed48713091c12a93e684770d1c34789d10103158c11d84f10102158c1a3823b01c2410c34b4081868e169411d89490ac61cd43548193033e0e2432e802704a63104206845508860d0c19286a70e0602042f083010ada35345964703932a263c4c9870713191a9e3538e0b049e386a353c259049a3d2a2f0c9f316b6102452e456d8612303c518840915250c8e460832289e70d441a98025088615b2272c091045e3df439c440f8d32038c11043898476158c39a8389081e13943498643068e2524070825327c217842e786d089cb08ec9ed440f84761a5c31e904301d203ac20784f2871314bc2b18d4d07121cd435486a709ca08ec32e93db0d2e106c22a850b0a6620347ea896b12de3e3c4b446ffa9d6257a353c4e5124d197622786251ffa1a5c82181768adb104431e8ffd0825139627285638476184c11544e5868e139425d823b004e1cd4354856d0836113c22a844301c2158c012825327b61a4c2d285e10cba1c8439c85030a6620344078fd510021a3438186ff176a12443b283570d4e286a3b2c9db1a9a289237fca1d1456205c2e789bc8d4f2ed43838a1f1a9a2762346c9ed13d627bc38389f08cbb1cd42c481af0ad216e4308d333039d17862af86c126664d622b6c23b0d2e1a6c31e904301d2310427945639396273476489ce89cb08ec40484e504764f6c34b841b0ad913ce129894889e34f6c34944e58e6a142c25d823b004e1aa427285fb0d2e1a4c20d85a50a6620344078fd5100242bc74684f10326232a278ca5b249a1c0c5288d4d1519139611d822a8813047c74687ed06863fe4a93432395b2290c4df8fcf128509ce2868f8e8497481c677423b804e08ea040c081140108ee1a381930686189c39a81af067e3314848823b04b61624125823121ce003c00391b923a2194ca5e840f03a2103434682208497189c39a85890c9e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29841ab8a628e67449416c45a189561684937472f8216236a0dac12d099a1ba40da9085253243cc23280fb0ead17c6a07829d10ad06263a983250be1032609886f1268e0cd4352818d0312239c066802501911c0e32b910687eb131c0cd83f48c5f18bca1245c58a9a1714a1946ff86ea107440946ef81ca4102376c19502bd13be21284ee8dab3f542d946a78d523b92352c6f1066a31c2351d1b90c36439a350c52b1c9e32dc427469595f24da2346c70b0b6a170482b90a3246919cea04851b0d861cca2afc5590abd198685192848cbb2dd45d08b7516f22dd42128b8c8c432e4c5be9373170d157e2af86608c3f03348d546158b5a1a12309c44d220918061dd80c30fd6122492245f1818652022f0c6c52051170e21686828b3f188c2e2869a8b374c64915456d80ee49c2064c18d2506124c94480770262420c039810f1fc2471c00f82ed0192016a2b3c5210db60c242d48425219a0dd441d95190fc24ef229bc23f16d11366a0e924325c50bee37682fa899f01e4a6044818b561dfa21ac5cf037a50ca076d4df01d9103e0888832833b0674491423f989608fa1fac1bd1bbd0f1631185c30d350cbe210848085e71b94a0485f0847f43f44ff935312de08fc5cb42d589d213ec39b42bd814652d215cc27b05261a0a0eec65703b908fe1a193bf14cd085e28e86c51a9a18ac2c941f182c64c320f1c3f50ddd0736212877a837304c426691a10dd24214a08870d05aa522a0dac52d1c9e32dc995415f85e6400a0adc079116103e68ac85cf099a4d8c74f40ef8db20f7a059c51d0c62511a02ac9ff039a2e045b480ef14ce234c468850b031e01545cc80b3173612e407c853310161f8483e815b167a21045bb815f05722e7a0afd3b90579056e8aa823e81f310bc2138b7721962e2a059c8d311a2142c0ad815f065e2e7c59e915510ba425c29890f316ed01560778a67031e04b446988d1036a078c1979089272a06e40c480f9092a0bfc02a884721de02cca7b41e39736234c4688b3d03c642945cf41e389720ca40f191891739078e28593d3101641f40f19220836b03bc533818f025a234c468815b20b6057c435832f173e2cf40da8b9d231212dc5bb85cd0fb61c2c55883dd1e5e07c20dad05b10d600d437b852d11a6234428e81b502aa046489f8721078a4e32077cb6911a62344285840f173210d459e8131099e2e7c8cf8331173a1364378904728ee2e6ca71880b0fc22e6446988d103320b1c5bb85a9085e13bc5c584371d7a248410b802701da03bc07d80b328a913be06186d489b30cc426692d9107d133e323832d1632202c29882c716ed10d6285917f1ff2202c21a881b173510d67fc880b11a6234429b85310836109c5bb8b8b00f206641bc883d27aa15ca207c40f00462e74141887b173d103e59e917f1ff2202c2078b9b265e538c5cf91711739103e59e83270252058c46988d1099a4d8c0118b9d21522e7c6908ecd0dca49ac2e690a3255218fc5bb927b1715102e30a8620879b113c34a43c98bf6166c333431f9be608bc2b141cd93fe07345b442f58b4a317a15cc3350272234c4689003248e06247f0863f0176033497a8b8b16ee2dd48ed41cd839a3a1415c42f389fe410215ed2d717150ae60e6896f05724be45cf42b9a41a299a141c50b189d07360e6828316d10aae056914c850725bc5ce89ff167a4bdc53384bb231208fe9098b9e841f4e8440541cd839a2da20f1c71520f507365c081cd167a27fc4b790bb101641f40ef8a6724262e7c0f181b5278a45820f1d1551731077e970912e839b2cf44ff896f26022c1a0dac6251a9a2e6a0bfc32d2475036e26d80da82a7173409bc0791009044e99c885c81cf0bcc17a909481b7136492a40cba4aa136492b40958c924bea005c443019a031c07380db026e05fc08981530196002c9d680950d12033406393ad04450256066844301d204340638435082a360427484fb079202c40da85690c761cdc3518e60801706bc11f800b01ba37bc13180948017002c22193c901d21a242e784350ace189c05c40cb88860334063813702fe032c0a9c1ab26824eb407440cb82fe04dc06680c702a604e4065821d04361a249d681df1039032e066815302fe04dc06d8193018e110c0d693ad019603a4058822f0ac62b9a0a9c17f019a043409b80e7018e054c0d693ad04461a2440e838103cd054e10e821b0b4a173c02e93ad116622dc81f88648227044c0a9803b01d1043632a810c82ff036c09b8193019a110c29681cd15ce188c0f193b1082a441c40e869902fe13d427d8493094a0e041bf89c1229e1c3410780cd06724ec2107cffb1225078e57386230caa1a24554820f03c60fec00281d10409083e10381fd006e51920e6c13704664f5c0a78562826f036c0e6813708861a5c10780cd088603a41558651270e0a0c2b642ab807a4522107c193041d04de0e680db032604dc107c0dd22ce094c1358ae6826f4734066844301d207342e280c7041e085409b92d2841f033422180e90506033422180e9039a17142e885b90b9e036c0c980e7018e1a5c328856908c6083c9cd935715cd083e6d0852d0816083c09c8f15099e12aa107c0cd01d24c449c3820e850708cc1c48ffd2086105211fc1b103560af211dcbbf129d05260a4831f12510736221869a81b70334221823b01b5) (ReplayFast.packedGroup 6 0x1aa45634acb8d5203fc16f4ac7901e200418491510b4a4b22562c421255d1d963348764839700f40e544b1896244ca4ecc74f1f711d5620e875485d70c24175496f92de2762496c4cb125906760ce93fe900b13244024aaf847e29e22c1c3eb0b050c56569831482a300d40a849758dce44da3fcc18d221519ce2628672828342ec40790af0faa20044068fd5101612ec28f842f0b5243340a087f888eb071c16f803b04c510c623a864712ea256c25c832926a2109c216842f12da25ac865896882cf1aa4772823e80730f0c21b939b0862059c0b28039003d04467678337022124ae25784bb125501d62658074953b2a74552c42f16c51fe622e810511a61fe41c58146953b109c2168b6721962d9251ad15516750d1638e8a3481f3066407c833f06892a6e8438a0695330a0c49b4851918e2324995484b85962d923e9c06f0fa511ee425847b10a12a5e58d8fb09527494c5a24a8d86224442467c5cf119d2a2e73c8f5908da3daa346c6f10d1a41349a34a8980be10bc2d68d0486d30c141b4499596762aa49fb8b68919f493ca4c928d0d7e1b1c66288cf1329299e7728839863a2f7a062c839018a007a2a5cb7116da2d8c28486090a9526564ca928494b716946bd4a5581fe4a245544a51860e527a523c3071efd29167518ec6947f16b438346f38db61bca335c93914fa29e453b866b14e528e629e8025098a41ca51acf49239d28a61b98db28eab0d5c2868a2885930b2419b4111a7b61d5203ac131022201d40ae420982461b6c1044a3188a64c9a517c305292d0b2687a84e703364dbc43884c50a4e4564164813125ca4c7a515d2b5217a1c2a4e5c105139528a61ba8d66908b1304081830f1089266e72994271d9520ce3238832932b266c4ca4a27898a1c424f9c50f13e526ae9a3942b135518865c98b9d0c8a1882512c7450e8e1c5c3708b44944738e417e4a218b4a419a509c4b5020a051a4c2ca131309287e26392ac8e031c047d74a1d827e3fd41828b54943724e4031898694272fa41878b1c9423058c52f4a0b8286367a3b2c7652775159e324856685d71b6c17549ef832227ba4f9c513170127c67fa858e93df131c93849ed94ee193454149eb84ba40124f0c11f0976480a4efd39322d9276e2c282610c7518462fa825d0b0a18424e8c9d10852107c5db472389261294a04409b88c61c8c04d875293b32fec5fe8c09083a302a3a6c98306122d422b5c56b2125026e295874d013525be5f9896e902f04cc86a474f86a20d4c40b46658af219921bfc4110e9e0dfc96a49d1977610745e84665a1ce1992460c6bd118116062c092328d4718b4351405984b631f202bc597005a016402b4279896e09e23a8cb3506122552332d3e90ea1026e280809b0cc9273e01b9452939b1b0446749cb8292253a4e3d07b09f615ea02bc057207126fe2bf90168bf31644331865f1f2617e490f9016855b4fd415647558bfa1d524a5c71f0c86252a4dec5fb24bd26ee2fd8fe7107a08c23c6c1ab0f1926e6007800700fd16662c885990e21072e63c81cb039e1b1c385422b846608aa10ec21d0b3a50ca4d5cfef05f9267e24d84f70ea1266e39290a3275e076c19b4995892612542d192d493272f1c5ed8bbd252e2f8a345ca0d1416283c38388d08b631a2c93440a9805609441ed85b1201202a22c1c58324b126465e28bd906ae2eea4c6c51b288d25be5fa8bf9085630024b2c6470c9230324b1c98f23de26324afc9a9134e0d5c4d547578eae299a4acc51b238917fe2fa85ff203a08c24abc7e106e646da4a9ca750c0e2a024a8c5150a2e2f2a3fdca3f060e29621ffc3bb0c8a10841ff474196d22dbc3578b7087ff148c3fd87e310ae1d041ff4949865a311ca82479f8f3e16ca195c32b14251d96323864d17a5001600281bf0ec9046e08d823e927b1c5c5d840cb884a12fc37080ca927742bc92640cb8c8a0dd40654935a49a2cea06dc6d90c8a24d41ba80da926b1b6429185a90dea0dd46a741b59c9e06d2379c303246d0d8e37983628237045c08d4933837a087a473c1bd11cd17160e085c4925f0a4478142398f3a08e2496c0792a1d248e0ea821c9243009406680c71a2d01960b98064923f144428a8b8092271294912437b8c363ed42e5837a91fb3f541aa88d291cf1d2ca3e48df88a60eb2459c8b30f25236e2788d808adb06342b645b187b616c2469c5111da1234611f8a10887710ec74548cf8ca6193c32b80250ad12336943864f0ca643c4012905291974734565469189e21a42460d0210e691fa620e87e8916f041c92e48b38fce2152458c26b04c6185c11848ab975214e44ba48558776215243dc4b729b50566096818d21060562435c99f225e2a620ecd1771b6104ee09d81d905f92196a2a8fca90b7009422184f090ab107490b47a780f2173494087a6908f192456845b586f215ca1e5c65725090e0e2da838280170f2c00548418c9a216ca074833975a19245ca481988422e3240bc4130049170e30385c2902718749ec480588922f0a401c627288a36c23f5d0d500151f6e2148f508f57139c3d547bd8d5213b485b47338e660b6a3d4c4cb27991e9e03c845522051e3685594208dc71b9c37191e68eff168417f47799c9e32dc0dac12d0a5a13340c68d51036a059499f47738b420bf23b3c0b524911d9603793108eaf)) (q (ReplayFast.packedGroup 6 0x8447134133831e0d1a081c10b0806208a077c56309ca37ca062d0bb101a3f5487b8b0c807719543288186801700ec062800b0206002c4b340c581de002e909800a807700ec377800b818a002c01d8aff12ce040e25d90bb101e24ec59d40cf8b9a535a062c0cf001603145b981330666040c28586e9028a493c8cc8aa916c60c2c02f81ec828b1aa410d4133801603be01d8afe819f259c005c0c5019e002c85d880f215e12ec9268e8500460c6c5a2400b807603140678e850326002c0118b112176202c83e84bb151e28943268b2b23122bea067c0cf01de0312005c443028a129c099800a828b033484187ea81df008c07740c5855a12ec0a2803b2176203c857818b018a2c749268b40818b062c1568145007642ec40790af097624d4062418b828a2db40a28b730076051415682fb15fe062c199cb6f15ae2da20c5ca9d21762044418880b20fa1f840c58b67062e2b9c8168b6516d2040c85d880d1faa142c46980850b660d540f68b6300ba0ae621e85b48317191c09c850b095202ec19983250572062c3018d0a86672b248e442fba17620347ea8aff06662dc2156c967028b00ec7428145097642ec40790af055a2d049268b0a855b051401d8e850326031408194c2828b25cc4bc8e850a1610c40a280cd1d0a24840c9850b10d2256c8aa885d212e14c44b4843d099247f484e883d1f9617e483684fd00e246020a2ce850cc6191c285896d12b6109ca7686e11f3a25ac9c8844912d1031685d880b20fa031457b40ef863625da067c03b129903168aa8b1080df189c05a89c68077033c9a9803b00de259c59d8b6f097642ec09186db06124e74405880f27161aa43d98801215e03fc8a8845f0b4a017416e829f05d236ac0ea8933155101be062935300de259c01d8b6f0272033c5b9814501dd086e7728b68828b2da435386d9217620347ea880f0a162da408288d306aa1d9c4ef8b6321662aa418881450b4a450a077cb6f16e61b6485d880b20fa231c46493930a162db459491c901de1cd41928aa906c63ed2062d19100df00ec57590bb101a3f549a98b7116de43dc29b403b819e4d4c037803b15d62cec9308b6d2176202c83e86c522aa2dcc38e85551a9a2da430181052176204441886c5250e18fc29791350e1613242d28993284619fa01dc06f0d8a033c930935302721ba4a8e934716da259c5b98b6921763b94082880d101e20447ea87d5215e20c432388d306aa0314554947d206a239c01d8b632492079e94b8b64818b2324362829915122d8c26490670b4a171c2dd868522ee37e4583406f819e4d4c575806f018a2cec09190bb101e42bc25d899516d2173c0de810523c6088a062d35316d22bac03793530dd242ec4068fd50976033c2858ee5020a11c4354835523322d8c94b884a80df2bac0379353019e2cec09190bb101e42bc4068fd50976142c4ca8b69037a3b9408287330d52051c15682df00ba15649f881e7043501be9a98b7115d64d4c5b682fb16d23b943958ee524960a9c09c833505524d4c46486e9268e42ec4088831101e42bc3ea80cf153a152c55481bd28e60d8c3ac80c500de153c465454b8d522a2414c8b630d0e0efe2648a2085f74d4c5758b6d0dd242ec408883116e6191c5b48ee50d521cac385870d0b4a1324552867e819f2bac85d880f215e20347ea82fb019e152c9a983bf232245c429b86a5020a234c94b8355146a26521dfd35315d60bec573874114cd0bee9a9854b019e259c66282fb16d23b941df899485f70cd400d919c819f0bec0678aeb0a964d4c3c18b7316de14dc36c90bb101a3f54285810511a60d544ef8a35a6c22d8a4efd391252e2d9c7e38b648f072bac85d880f1002033c25d854b26a6142c5b98b6f15521b6418887830e0a2d8c2d28537028b0c4440790af101a3f5408288d3028a0d549af40cf95d6152c9a990bb10161ecc17d929f0d8a1cd455488c9118e2dcc4148b3b019e277a352cb4b24ca2f222a5d35316da152c9a98aeb0d4a42ec40790af16de2cec426d2650a6d1a9617d8aeb165242ec4088831146a1c74571935315ce04e437894670d4a4d1c31f81db052e2132594c6a91dca14da426c8c91bf22134583c42d16c928d69a98b6d26a62b9c4b390bb101a1e24405907d0a960bec57188c9118e2dbc5b986d9146a191c8e4813924520c94270871506c614dc77293350d52028c6fc8b648a972b8c9a98ae715d6152c17d86c5160a42ec405907d16da28d45b94b058e3a4a1c39b903b0e15152e57593530a961b1481a951d16da42ec4088831101e42bc4068fd5101641f425d8b7316c62da414b8647085e0414469884d0d0a1c541ca91fe8a972bac9a9854a96070c745b8454ba7da299c354870b0b4a152a575d35312cd2b8e571935312ce2db459d8aa902460c1454e926716d12b8e17d935315ce142c5718325066a259c5b68aa916e60a6432380ef21762dbc40588110d8a41f441887450e2a2a74426d35b0d0621345b24ae3a6a604e417d852d12ce2db45548ae316de458c082853695c72aa45b682990d8a1ba417f90bb16d2203c77281050faa42bc5448b630992419c2d0802d27e2328a17dd35316e24d4ca8542a985520bea570c54f03922b7e311938695bb389c70e86fb1c592b660b3924e8eb315a485187590bf617bc1324ad5a17612ec36d939d15a3) (ReplayFast.packedGroup 6 0x1242041c763020253ba030c6ab028e0484041806100561dac3d6875b054603da087c23f152e01ca045cfb110162ec40bf8ba880e700e411f800b0a1629ac5368a710db201cc52686b50de653948248a57126e02161638a6080e7002c536889f113a29ac11f84af0a1601cc0cc840f010a0ddc16391cb021e295c00f927301150216207819914da1b6444f889d14d6298429890490b5210bc405880d101e1abc3f0907d1faa1f5453789150f3e2994531902d0a3a10dc1e18a4927364a4c155810f004e28f42ee829b1ebd01ce36c800b0a1624dc7d881051dca1fbc1ef81411016203440886a90d561acc5378a3d14c241f43c48fd510622b5403d88d314ae191c005850b2452138438a871b02e200ac039842d01460f6c52482f50cfd01ce44f889b113a298c3e6858d1bf100e611f803900e604bc0b38b11033202147594167847e12bc929819903723acc0428af6825f01cc01c823f00162934085819903721f5c4118eb305763ab2039c039047e045c06480731f62203c85789790e5e04bc588407380163ec4405920d00e504be0428dbe8193002c49b8a4d020a03060428e828073312c01c408b8a6614c42138a61107a299201cc23f001600e47d8880b1ff2022c538919b12f1022e11f800b1f622044418880d1faa202c36282d51a9a180c8ab85a5003601cc46981df113e022c06082170a3a10dc249873712961042060c3550d8a0b543ab84c906f210f497e9231068d022e5358a65084e434a039c97302fe24da01cc00b007229bc4bb920d176500e611f800b00723ec440790af101a3f543c4880b1ff212bc22e850b0a3e01cc538897902c6047c90581051dca234c99a814701761ca4050805d0ffa03a41e98437171101ce11f803900e6022c0b3920d00163ec44068fd50036022c4698355020a203c8578529095e227c06083cf0eae13241bc883d0f8610f42b98071075a28f402e8067003e16ec2e38825028e119452b811d207103060058a6b1f6220347ea808b11a60d5477281050466203c85787d507f2298c21b80b507e2180c30e80c102da0324530842f1512379c51e81bd04c646b43a540c9870e201432f40c19dca1adc7d8880d1faa234c0828717102220c440790af0f12202c83e84af08ba142c28f87fd266a00ac04380a70eea1dc480383c11f660d74320923f0cfe122c1ca81468117002c54c4039847e12bc0058fb1101a20447ea88310072022c1e7841f018229bc4bb8bab15362ecc0b18a9302ce234c322882b0c420f6c1df867e8183002c257845d018229c44bc81631dca1ca477540c1895e117400585a70e2e29ac0b18eea8117002c045896b17124834531408b856a08fc0058fb1101620347fc87891faa032411980c1011629bc4bb8a9b2416234c65a832100561f143bb90e08183002c7d8880b1ff229c49718978811708cc0058fb1101a3f543c4880b1ff20ad4045897311b2235c53581051dca234c0b18fad2416047c65a86ad005621cc87080f717aa1dd2045c717016a08cc7d888111062203c857880d20d63f543c4880b20fa12bc2858645084e496c9c2923f0176022c1a683bd09161b7c36e812f0182041477288d3262e051c395805d0cfe03a42d28211072a112462f8aaa8183002c433893701821ffc3bb8101196a3f8c01580a6825f1adc30240c9847e002c7d88811106220343c4807314de2eac5788a9b176619142138cb5264a0964341407380e60c745794073847e002c7d8880b20fa0c7457790bf149100e60058fb1101641f45ca8a65172642fc5c7400b80e60324005818700722dcc8b88b6916ca06348798b63290a4d92064c18702ee1d045b88b6900722dcc5b780730016142c0c681dd16ce0db40c690f301922d8c59d84230db64cdc24f830714a901ce0c2818716da142c0bb818716de12e454e8533102220c44078801101a3f54005818d1192231c5b4911715fe43cc0648b6316764a3c2d486db15521bf42b6928900e61aa43a0849301fe043c94b812f16ca45d430f860316ce19243bd41858072100a0bbc1770016133401c812d030e14b446388c916d22dcc0c681b519721b94943944116762aa419a863f03ae2db454e818503da2d9c7898d0325be1124255880b12ae2d920c2c18700722dcc0058cb91552231c19a8b6d05324a1c31f850b04362d8a0bbc00b030e2dc4428836c82cb156c2b0865f09e100e60c388c70e7e0d8c01c81870016142c4648b6f16d22bfc08591f3153a43cc5b687f909c9056632393508073002c266836305f6061c096850b11922da457f818d031e042c0c28b3b09da13e427f816502b20464948817703da00e40f38b6282ef13f45b3817716c64bd4a768b6482ef4a5ca038b65101605dc3f0907d09a62db2218c5a51ddd04be096818d025d0d8e1b182fb030e002c096850b11922da40c690f316c61394066818309da13e427f803916ca1ef476442fb830e10c44908b7305f643cc00542fb8a96061c005812d0e822da45b1818d019a3b240c18b6509da13e417d454b8a16061c272cb6f16c64f745b3443186c6061c1b68b708807061c5b9436380161334490900c866b1334199c8cd226904269b98a4b0dfd0406080810885f713fc01c42ad836244e210dc531085e16b46d74185831a06120f6c0cd29d1063e296877883171d7472941878266002a0a2cd931c3a))) (q (q (ReplayFast.packedGroup 6 0x27e413989fa825f0d1c0cf8199031900561a3819f06da2e941a38199033e04bc145836d002a067c0cc82a7854e2e9a00ac0b5068608fc1988015037a0dda00ac363002a4fcc989437786860c940a0c141104d0db6013828b868e067c500834703320da40978085047e14141a18331068e0664495819f1f6220347ea8a030516040c4f3428b847e0d0c05a81bd01f60d8c39986bf002a2bd2081c103104d07060e0823e825f0d1c0cf8199025e0636500823f022e3ec44068fd5031a0a2c498810701810da60c38509140d061e49389a3097614d440581871411070615d81c1124d0d8e409826a861f3f542d98b82854f1c5c4b88a690a722e820eec9a3157e27f209ac465026a0a9c3b941c18a0a275498193aa830f05fc5014177830e4da205ec865004a10f42784085810a02f40bb8c4b175e29b449e88ab176105de87e80bd010a312c1a18325004e2e940138971174e051e8f4885d14d21e549b440bd940a43f4500808506860c9462581470179021604290fd02ee0702042d2f9010a43f40e0830f06c62cfc0ee8a6886c70c3c1acd0fd13860d1a0eec163064e077486b430fa1fa009c0e0ca0514020d0c19880851896070449889f5061e26ba0e0c1c113cd0c3e19384b90f0e1e4440794dd23510706a7185090382209c7a38a02810b02141a3819f061e0404500408586860c941a3819f03320214502831b10d63052042c347033e02140978343064a0d1c0cf819906b228ec4d78a3311da24c21acc343064a0d1c0cf8a01028f48645044085868e067c0cc88c3028e25c40428a00861f009c4ea4147804e051a042c31b061e021454a434d8b7a08820fdc0fb0c5a07ea108c899004e2472028c05104210d068bb93b6866b467c504432b8d46416410e42fb89aa0caa17ac4c1151901ce0f48ef300e50bc636c84b92382135487c42ef85d6169449142ed8b9e493c7ff869285bf2b3c1ab8acc85b7544c1a1427384e62b2c94b42d582460da215dc027140d0a6e2ac85bd0dce49f2145c9e3004e2cda07dc1bd05be03ec9f9874b0f1611d4a21946e806b0b7c16d874b05e20bbc17680352251095e4f383091409086ea1985d5294a518210bc5bd162908467ba8e82841f540438841ed9b0e35742368cb283cf01aca2e41e194d225c40b184c11f81077e16f93130d5200449888b3f12e2017490e41dd8f0e1e4207dc2df01f60b6a0e0c80f1002279c502892709721b6c0e041c78db6203c9758ac683832b4426841b59ff20cb47df838e831f29a41938b3e831b249c7f289d4830f047c3c890af1425061618381d722aa0ca48b4911910b105de0138ba282e31b6c3da41678db21abca8191e882b7153c0e08ade828f280450289e704ae281a0a0cb3f14d22ae44b8410383ae0a6408140bf97462e9c4b880bf167d04be0138100824b2e8c59f91d314d104860138ba4821f001c0e380b11161040e0818f0a8217279c1948a08820720544a2879d1e4e3dbc1458e4082032e9418d8b0881ef12cc45c40c990520ca43dc927e818b078474e40bf90520ca485a885923d102f651b8a3b135e4a9c498408b8c9a166a042c31b098247dc5ae408387da08bc1f74061885a083c6d440398db60e82013c061047e009c01c92f91896022a030c027047e00e40118c4b06860c948978979050625da01cc00b004629bc01c8a7100c22934072810b0d7239446c28a570fee1da4a1b808280c3002c01c8a71004629bc97c8a5700c229b4357939d0107312c49b4061801600e453892f914ae227c44e884f126e041456c8825147900e6005802314de12bc01c8a6d0d5e1b647728937033246c41a040398016008c53784af18960d0c49b832529b64e5c0828ad921a2203c52b8a3d091642bc98e814700be2982013c039047e018405f80bd010a058c0138343064a4b6c57b84771685009e11f80bf00c200e405e8083233e1b3c06482c703320c6c5868b010d5e545c2d480ff1d86009c2ee4085801629ac5268a6d02161bcc8f98a57085e021205ec00b018a467c1a18325017a293449b923d14d9031606280c982062c3a062c31b018a253205fc03900c2039411f883f1ca20c9405f8c551d9a348482c86a90332056c5fb8156817f08fc08b80c9017b058c05e40619896018205ed12f25b6256a030c06100724be4045c163047e3ec44058ff90116466c4ad408ba5c24b6a030c23f00163ec440790af007224dc082806114da545c2c38a6f233e295a030c23f001624dc77286a914d63ec440790af0faa20347ea84af0a16018489a8a6f09920c745308a49151228f41a181bd06621ccc16f87d31e1d01ce2d58a4680c31b9494391570d8a467c8ae85910c862c1426485d90fa6239a01cc23f007201cc0308083152e2ec423b8b1081072ea423b8b0a80c301cc0b18039047e0ad40458083175a238c47280bd070a01844bc8199058e2d1c96d8325068101867d8880f215e20347ea878910163fe40b184af020a3b9408f920b266a234c2c3916300c102f65d6823f1f62203c3ea880d1faa202c3f08b7f085e02f44bc81990f3e2e2405f84ef172902fe0cc88f2817b16a477281410df2450a041c23f007201cc04584af24a6043c5a0808316f60b1c9068972810712bc46b88d91f6220347ea880b1ff2058c285832d071e418458c92bf017e02f42f387190c96049404186b306b2) (ReplayFast.packedGroup 6 0x3dbc7d0867d1f39040e8878f0a820308dc6f1846d1bfd030612682411cda11b478e4035804e00d48cf8a091d0a030401a8023140604040988eb9058e0664a0a823f095a27e45028505085e0db436c8158820300d4011818681833a1401a919f004e008c0608199037200d401182c7004e467c5028a0314120db415340c1940628244d18abb124d00d601a82ba817f02fc12382551d5102fe748824f1d2d01ce12c8f6c80af090478d4035806a009c00889c8806b3a1497c823f004e00d402b8a050d5e12bc2848fb110162034407907d20d6200450487170db248ac306872d0dfa18fc4fd86030b4a0f3202bcc4b006a08fc25780270a120d0c98e8325141211ec8688fb1124e1c5c245880b1ff241f43a2863f05da26d414a89a313f207740bd805f01760a446e4810d07f63c2a01ac72718960a2a00dc31913a9005625f8a2e802300d487e8015006a43f400880c100364d4c02b834318964c74192823f073a25c40828a6916f24da4187878e80af43f401a801b25f203049a98ad3189625c408781471745006e00d93531896030401a90fd00ae0ddc11f401b806a43f45d1801b02064d24192921321fa040409f803502361c5c9108b3f017e21645598801216a01ca08dc0352426043e87e8ba6820700d487e81010182006c5d1818f027e040c41381bd03be03fc0f08b3e82070c440924101806a0d62039c1bd00e5015e008801b068e06f42e7805718bd030687e8035140101ce1779150806b4d4c01380350022008c5034057843a09d201ac5090022006c01a8343064a312c02b92f9263a009c11f892b15c2043c1ce892714123ec41b7871708f64344405880d101e122c83e8fd50faa42bc3a2863f05da26d4039895f1352269c7ae8f77092210a402f820d1a0901ce7d8880b1ff205ec4fc89fb04fe534a02bc0271896279c039892700ae2822039c011003600d41a38c4b21fa1b9411f9081124e27e416a8827037a10d42e782230ca609d202bc4bb05b500d601a801100460aea01ac027006a281402b836d2431015e97c8027141100d6625802700360d0c19289e7140a538c4078787124d006e01a90fd0022008c080801a806b004401180271896070200dd0fd1401005600880231749004600a80110686312c02b801b0d8a06f447380350fa5006e02b8011068e064c62590fd0182006c9f6897114d207ec00a823f06860c9487e80c10812040c35480728037015c00d81fb002a0044625823f06860c941a3819321fa030405986e5259625c40818a5314ba2a1c542830102463342081c10518ea0cd49b44057802a00441a18325068e064c62581fb21fa030408d919f047e015ca8f8d4d22ae4e4c8af862d0c3615bc55184c91456050408193691f9e05dc3c78fd511a60b7c105805f03f22ffc5fe86471e1105064cc899d1286258c14c86471eb5015e1a3819321fa030453481fb002a004408d823f1896030487e8971020a045c1a1832518ea10247e7817716662a84354805d053207e43858f99194a398c321805682072a445218a8702062a1208dc343064a0d1c0c98c4b03f643f40608141047d004687e80c11746004487e80c10436046c5d0421b9d0a43f40608a688237046c0088015233e43f40608ba682371b6487e80c1189607ec0f8897080e702d431892490f4609aa008d0fd01822e8c008801b868e0d0c0c9833e8023312c0fd801521fa0304909818f047e004403983631521004608d801500360d1c38e81bd00224c4407180d701ba01ec3a7946f0656086a008c01127e24c4a039c23f242601cc52e8961128e2a9a039d21300e6250c184832286c726644a38ada823743f40608ba31896005408d8e85233e07ec87e80c112e229a45848ad31089046e87e80c11746312c0fd90fd018208fc08b811b12e22cfc1b181050612064c726411b847e484c1a1832502361bcc1b48a5c82372bf44aa875102350da6379884512c10d8e5af836315fa2ce44aa8751209e294a1b1c5110de622dc4b04335964a2c9c198c6d50f1d07ee87e8a01018300540138c4b0182061e742919f030e08fa060c02701824d4c4d140c18182312c07dc927153e279a060c0c101f60cd462581fb26a626c20fdc331002a484c4d686c51a9a455c94381fb22690cd64f29213134103ee1b18c4b14120cc400a8343064a006c11f8fb110163fe449388fb140a030c44286c51a9a455c94389fd01f618b4982901686630cd41b48e85070e1b649708331077a42ec40591b514d50ef61988c4b06d23a1449b4331a5c20e1c19a8c4b09723adc4768330870f00541b4919f1d0a29c49708335002a0da48cf8c4b225e25e219ac3691d0a268c1c38335189623b44934387866a0da4742836d865a268a0c3c505030d0cd600a833506d3312c1b48027047e0d0c1928fb1101e249c3c389e686d3009c1b1c9d50183009c0604331963625ca060c2b5189608fc08b80c1020e249a153c9f9136a10bc240428b804e0da200ad35300290636501842d13f504be14c8614810b3f543c49335111e234a00ac085068e067c5d28085068e067c00a8199054e02141a3819f14d20d0c1988085068e067c00a8199020208fc1bb80fb0d5210244b84103885616b48344085804e00561a3819f14020d1c0cc8369010a0d0c19886e5002a0d1c0cf812f047e279c7d8880d1faa280c08181bd2596)) (q (ReplayFast.packedGroup 6 0x34a5e42ed801a1cf2175c00d0f8d0b7e006943a85b700349ab42d5801a3fba163c00d13a50aee0068798856f00342e542b3801a4b12153c00d109d0a560069176851700348394279801a424a13ac00d20a5099600690a2848b0034806422d801a3eda10ec00d1f69086e0068568803f003400f41dfa3d21ee417541bb845e36ea0d8cf6704b2384a00dc31d0035067e18c8a16832f133438741679a36444c65140fb941203ec4d141658c4e061a00ec01d118d03e60d781ab28e237bc0c340db84ca0e240c3401d916a06bc0d581b1003a0b0c15b8eec818f15349e340a389d64e92041c00d035e4bfa030c01110110096584851b1fba4174263819b09461fd42a0913b0836110406d401d802206ec0c34019801a00d400886c522ae353415688c10af2006433786190bea312c00e89252142077a00ec0110092061a00cd3f522464b040e74013801a1cd42c0851b098a164a006c0a3002624140088187003a009400685610aa611049be819f0e9e13c428c92150c7a18ec12240138032018400985370d5e2404008831d030d006600e856500c2154c05186cb004a0d3c1a980c701f210fc00c85191a52020c7a08629030e08dc7b840198aca01842a980a30d96158400c88eb0022061c116863b1e82090c7d140f981f2031c2b280610aa6028c365856111d618cc0b240f9803a028c1a440c7879e031c00e806102ce349407c41678aa6028c2b086330aca01843658165802222bc7d140f980c2240447a88e929f223fa063c0c7004a007421f83cf0aca01842a980a30d960d3c2b08f951f3e0f547d1863b00222ba2063c025003a10fc278874f079e0d3c2a991870f0a03443448e20803b028c030802506a6031c0b2801d120a240447a88eb0d5e3b2447480f9104209e207cc0a3018e2414030890111ea1abc00e88eb0aca154c36585610c6642b447f401d879e059403080a3018e15942a986cb02ce222448288f5003a3b2ca8b80f902de38b20b3c061120100760b280c70146018402a89050d5e2402009c0a300c2003400e80190026225c44986af1119059647c80c7818e224400885610aa6028c0b286350022061c2b08019045a05620b2c165018e0184662885b0c7e24840cb8035047e2264449887f04ea220422e84af0fbe0cb44318cd702ce347c1c6888a832f004427980a30515059606380a3112d031e00881870146009c18e891a8147018410d829501462464013890081470a5410d8197043a028c47c88a31212206c0b1880b1ff205fc1c788ff0176031a051c295043608740088187004e008c0b2891700c200942b0855b0aa610dc21e89110c6e4fac2ea88070c16028c71242958436065c10e80611132224c43f8891111200d499788808437087468c851b032e0094674843f22d648e4263821a832f065c442800b11a9065e4648011030e00940068561003a00642a980130a36065c9988545192a10cc31b8a4484d30c943a986f10d61087644288c922ca009c28d88d48437009421f874f0176468c437888911d623d447488a32416041419840f981c2034c3a7406180c2004400c80f90ac2154c10e863727d6086a10ec061002203e4012834f0ac2156c2a984370e9e13c432f82690c6a0fc4069821c84d314748b2406181f20094030843704d23ca41a44269804a018421b84f101f215842ad874f0cbe02ec1a8861f11f223fc44488a3052a1164663811d11d210bc783406180c209a447c80f911fe23ac44488f5085a002c96f88a310163fe4153817f12110a9e00588a311ea12bc0128529208a0c941e39369117a32dc437406184d2018447c827992122224482800b0506228a030c0f904d200942948279196e548c47c88ff11d6222448288a300c222f213cc269004a09e43a780bb019a0a5615388f884f309e413488f901f2009420d843d052a02ec06682a7914621bc4f08888852b23e42a985610c6623fc475886f11d222244828607097e002c7548e33114609ec08f8d0884f309a447c81a100162222134c0f9004a15842a984411e521d3c278863323b2084606981e1a74607ea07cc025198a031c2218921017603e4a1c90c520aa3ca4475886f1212228c444890511ea148c0b1920b0e2e0216042878e81f33314490826901f207841088011030e008c13a891b063a224213ac035004e220454f887e842323e44518889065a047c141827483c33314108890881f3331449081e110fa03e448441e186a200946628921088614a41a9827910ee229c47c8cb7065a008c45f81e112362244094871702c61d2213cc27910c6009c437427984d2009466289210a5232dc07c8278851700442b0855327d618ec0fd42799146222445e832d050604a413ac90504f233a44754269998a2484a9088e9121622944878023121a0a0c4454267a4c2061a12fc3911ba5087600881870026007400c800d192a3a8c2b08553198a18d4763421b845a07ee4cb81f984ce061a0acc1591e4e090c7b641e1917e1b8448e41df85660b720eec25f238507061f49104836709a40d9818683331e6c52f41878332061a0dcc6c51609061e5768187068e2b9a0ccc9c9004e2b9a0c7c50910a5061e8808ae682f713ac8724161936e058484c4159846e093c79e4147826237b20a0c8f70016221a06dcb13163a2c8c58b80db163d04960058b6a82370c5c4fb410f8ce2) (ReplayFast.packedGroup 6 0x126c27381490e7602a43868bdc8293406424e8fdb091e12641d981ab08c6052410a85d306a237743808bdd1a9105265548aff0292259c1858ca6859f328c62c81671a560b3c0b789dc815332c46ad8c6d1afa05bc054462f97ba361a27ec03d03561264247862f07660ebc8de857f042a13f406a80ab00b518be24c848f22ce3f1219fc449067d18b66bf824f1a5909de62c8c5304ee3122120c241046e3162314c20d15510fb6696802118dd0efe1058aa8867f13d424c84e7091e0fb41f783af075a12441304315847e2602081c24d03c9015e314805680c300440308102837318a47064169800e053a081c0490132004431790df007a320c2b081690046276c2f7834701c21a6410a81b9046e040c7b741b99dfe38ec1488f3e82d300443178c83268216141f8855b0a5a00440dc90fd007a02e40498561189605a41a1834701c2064c2c08415062a467c8dc8ff3092a244a18ac23f24ee0c5401a833e862b009c4b288750d520c520dcc01121fa00f405c80930ac2437c625801922ae1b140dc834724ee08fc2c083bf0ba6038420a896512de3e6c316846d1f1518be1178563002118b673b82371cdd18a612682371bf9189e168947a8c4732fc64d846d1991016e24e849908ca016a1c4c5850082073a129c2530a9a0e2230ec51b0c3917962fa858507bd13ce2bc8698886710cc279901d0bc908ce11985628c43091c76c461f829e001c83b407380e6386230ec4f30e7111d61aa91f0810b058c042936884532bfc1a3801108ea08a4119c23302b111d6008831f0022036c13580e1012211d21e5c1652a2906961e584fb0cae06921acc3cb09f6195c22181a5834a1a4439183588c37115483a4275a50e44d42cc865904e9141e28392a080df113c03746179ef2036a2a8c07929f5067e18b819e802b048c00a41cb839600421b6cc4b27fd0d060d78340855b0ab400e43638aa20d8a04dc6eb01350d661b6835884c701241314161818619340b04605916623ea135c25304d50ef61de86668b1f27c4302858e8c2b343c306c2370486348a305caa912ce0c445b74605943a261a2fec31d062e2c8202dc05b003d112e28c90e5073a468c22585a68bf333fc3958d00835313dc27a81a90bf1152618d8a4e882f05aca3643f789d21eda151c43f044d06fe0df826a854345e483242559ec209547714227882e105424992f080030fdc3d682a1054600042a482268a03307460f85008bf335bc6b6850084a337ac76382511d550d062c88340832f1ba40cb45e796a2002c4f445318a6203a22eec71d078d11e67fc880b0f261f9ca2c847923ad057679789cf02b9176633c8eaa86df1a241b745d780aa2f622eac6690e26109c5e045cb94b226943798a7e8b8b208427d83ca82130eec6e6860302110e1e1c38f53046e3cb21c3c24f070d16f606981fa8b7354942dac5b326a62daa2d9d353001627da2d8cc6f049a34b2051c51d087a073c0518de08b4f2c0c4fb44df807a00dc07443d980162f921dec5b9292508ce9a0804882f3137c0bc402794062db401383bc830f0f640c34005800a061a0dcc2330371167e5f6818682b7056c0c3459b8b8a061a05bc0b7030d00460088186822308cc08840ef846603ba037c06f030d164e1198c3c816702cc0c341cb8466072a2c3c2330b61160611990a08afb239c0c345739266061a1a8c351030d07660ec8186886b10d40c3456d9006061a1a7c34f030d0d261a48186878b0f140c3456b8b3e061a1fac3f5030d15a69c781868acb08cc6864561846648520e9c23303a5005e119801682d308cc0b4455b846615f22aac233136508a611982288aa740b40c3439d873a061a2a6c23318f9053e119814e8a971b5c0c3454184664302298c2331fa10b2e16581868a5b08cc934451f846646fa27ec23325a513ce11985fc89e308cc9ac44ef9b62061a272d49d030d134e1199456895b08cc40442db85b6061a255c2332079127e65e8186892308cc6204481846631e223dc2330c7911d611991ea88b308cc7d3443d84664012219c2331ff9103e1198f7c843b08740c3440b8c3a061a130c261030d06fe0df818684b7096c0c3425d84ba061a057c0af030d06f60de8186839f08cc0e744098c2e061a201c629030d0fc6119863887bf08cc31d40b9846602e2135c26b030d0f4e3168186879b188c0c341c98392061a131c263030d02ae0558186816302c40c343c78aaa061a1e0c631030d00360068186877f0ef45b640b5816a061a1ded0fd174108f66878237047a33521cdc51b0e750e3e1278e24871b165c2eb41019b7a09046c940a5802202942c481cf000e31ac0c38101029e0122080c011014a16246358100814b004480287350b0a073c02080071906061c11f814f01490e1e1218f1a86ff0e1c1bf8f66870f08dc1278f38820331fc0fd40c1820209341278e1f1c5211b46f440a581820292080ca8b04b2385a060c0c10202385a1bfc2431e410d062fd821a801b00341a040b7801a02da01dc00d00750dee006868c86ef00344d5436f801a19921b6c00d06fd0da6006856a86c700343c64359801a4f3a1a9c00d0cc10d46006837a83b300340ec434f801a1b8a1a4c00d0c5d0aae00682aa866b00341cd4331801a102a0aac00d02a9078e00681e2865700343fc4323801a4eb218cc00d21150c3e006930485df)))) (q (q (q (ReplayFast.packedGroup 6 0xc66a4872b005700445b84001804202a400182d105ae0ad41c281ab09ee118c22d84e70e4e1cec10e825d04c2163468781a70062345469e8d49183634c462e834b0aea1a7401583210f821efc3d79007106e1d7c00082a506be1aec2f685eb01e603d423486db09c609bc1369130806313dc054800305a2008416b84e70e76097413081ab08c608740de80410062126c24e82fd1a1e00440338fcd0b7600b403c858e806313dc054800300420b5c273873b04ba09840d58463043a010424c848f0b2e016a014c0a9004206f4008800305a20b5c24d849d009a0bf40148d0f04ba35f46918d450106466467a820d041635b40188c3a810700840148d0f04ba348c05480031a8a0b5c6be849b093a0b4402682fd037a00447cb8d79010633d4106838d1ad9020e01080291a1e097469180a900060b44026849b093a0bf40de82d7091e1c3c72c85768053000c01080410356089469680291a8a09840338fcd21d100a6054800305a2013401081bd05ae0ad419f8029064a126c1708011008206ac24780831a7202243878d33041a33d2044c49b093a0bf42cb90150501020e00884650c522dc45b4800113e61eec08a813f06261abc7588d731afa2dcc7e6899e809b02a401081c9037a004400182d105ae06ac0418d0f009a09846be8d231a8a34d4314874116e22cec6b685bb05c632844a285f8810702a401081bd0022000c168825d1a46351469a808320e233fa041c499091e31441ee83b2809b02a401081bd00060b4416b8041067e06ac112804d18a2019e24c848f00b70ecc04f83ac809b0044026806700b644ac55440678936123c3878d151a92350467981f715622adc3578ab4809b08940fc80111f9a00b41d5805b04da0134629405ba7a22cea026c26d19f233ec1eb8b64805b4484008802d15522cec9e882e3041630a2016cd1308c233c2010c021000600b41c4804b805e319c1278c58805b126c24780a9000600b424c83ad076600841208d0f00820cfc23281c506fa084c0418277005e07b4619402f849a0964691402d80420904687833f0932123c24883af02ce18b2010c003008206ac24c848f0042185404882cf01aa037c02d83b3042a1202010c499091e00847e283b28043000c1c4833f0356126424784911f9a174410a83af27fa035468782371a4e33b41488c8080070cfc24e802100063f6c025802d0406185468a8061005d012e008849d00063f6c0108d15005f3e644b3402d893a000c7ed80211a2a328c62c8f9902de249a001c0210006328c017826118b205bc016402f818200840018589067e126424d848f0b26124410983ad19da161c69385a318660a1468740038042000c691861504b2080c62c400380420cfc00880031a1e080c6518d1b1a4631640b783db1419000e1c280a90182008416982b50356116c0d380671f4a34546518c191a36344c6918c8101e200bc1a5857101120b343d287af200e000c3d882a506be0d74026804b05ca1a7c235846707a2521c0b5802c80cf08940fd402d802227da010c1ab08ca03640f48d0f004200b43068066829305241388c8e850309c464241498022126424d849d091e18a41388c88805b08dc13040218152030416981e91a1e0364010833f0936127462e8c4d03f6090403081bd16d227dc5548105029208344b382fd18ca01a401641e981b202a401080c10b120cfc24c849b091e080c62e8c4d03d2319c619825d0582164c1d6821303db161c2d141e998c200bc054838508c61264247824f0ae206f40f483ad18c60d041ea8c6906ba1f2c3b641e9849e00441d58c650cf2083422a8ac281b302a4010833f09f213dc27a8499093a139c24783b3075e3f6c06c820318ba3134280820b0286059c633824f002206f44a041678d1e4ff206cc4f709f202a4687849d1fb6008427a84e7046e06f406c8c5d189a14041058143127d03660548d0f046e123c24c83af037a00440708c25077e32ea060c0c101b20b3c0708cc881b30304101838503da059c6518d1b1c9200bc3e7876f01b2185464182cf03d201ec06a8c2f0502320206cc01109ee139c130873b01b2348a167c1ab08ca126424783af075a124403341ed8182080c68781ab046e07b42328499091e019c1d780e10c45080e19f90de83db03040d584f709ce098412d873b03da3e946878271192d019e03382da83db004424c848f075e038466180d98e562f7a060c0a901b227fc0b380c1004231b206cc0a901b20cfc03082cf01822da20a4c02118ba08340f98c65155a314a060c1670042030206cc0a909ee139c39d80d90022052416781ed0e562f7c06084f709ce1cec5ef802102cd07b6633816f1959052619f84f709ce1cec0f68b81145a35fc0a483db0e56356a0a4c72b18d903660a488d10406036412c8c6c829313dc273873b059e036411f883881b3080c12c80c1989a11b463040a989fa40640548037029213c426980c0813f13e427a846500ce036404f801e829302a48b384630936123c0a4858921b905260548037029201eca3242cf996205bc636414989ee139c39d8011091e02a48b3849b0e1218ba054c149002202a20a4c48f09320ecc2bf901909fa0cfc2318541048217442e98d0f0da24ff4060c0c10a6d02a62478499076615fc0d5846309ce02a423f86d10b760032054c4fd20320b3c247838509ee) (ReplayFast.packedGroup 6 0x29d2057c0b1037d02ae1148b0a815309341278e2a814722a453a8a7314f23b2453d409f8bfa067c4eb400d8a36131410b80130d7a003204bc1ab035e036a044c255049e091c77b408386e64de203ec32d02c101ae3d0874680d34e4c10e40679cc20b64114405b8dd2289a02cc4fb28160992018c4c90e1250fc13c402f807a028a015c4570d35007e87e84c50056184c03482f320521b9400f9227032a36847f484eb250a157c06386d3005a1c444de802f02b206f2016c0310c2d007e262802b0c2601a41799029005a1b94035805b2956110429f84e909d613b4a5492850cb6196413c8117066e185c666805903f600f42aa80ab003e0b5407e40598c2e26ec02c93a301d2104c2538a2280b701ac164806b064a1314015861320521aa4016852b00b601f427584f70e4a03947f4853f238a0cdc13c80e301ce25d41a6811d00ce020c95f8af916d1020e3358a7480fb016c262802b0c2601a417990290d524a142af80c70da601f453a893914fa29dc55789530cd60eec2108105096a47d42298e8701420b5c135407d80d60c94262861320521aa4041807d17020afc4be4083805625cc34a8bda80fb058c03583250dca01f49b4879315f21f9ca25407d831225fa035c02d0575016e262802b0c261b94035853f09d6016a035c453098a184c81486a90dca1c442d2868a80d313143099029005a00ac372871d0a3619cc94386bd288e14b42cc800c80cf25cc18a894112fa25ec51f897e80b726945068a151252283c08f83bb01861084922404b8fce101a023ca7d12e63f3c5ed40318bf617bc06d402f80564a1480b9025137e153c30b402d803a06bc0d5802b098a178407c80db03820bca015c02d098a00bc00e822906660c6c18b802a805f00b451c802f0bc243f4481402f863a0044463402d898a00b4017833320aa285a017d4b1112900b62629055118e0a2c1148029863627da010c32d0c09000e2fd86928003000402280290006119403c811480070004001802106e20fb480840298006000401089eb1a1e49dc0d5843d08c60d241f290110022126424e848f076a3f342cb85bb224200a47ed860a8053126c24e82d105fa00b2010c003000210f493b80b5000249dc27a84e728a1000e00180210c59000e0108003006200bc3938001008a49dc2c581ab08c6126c0de86d3206600a411083a5205e2f746958d7d1a9235a433d85d1130900a627a846509ce0e9c03580b707e500860018031005e1c9c00092770b1606ac27a846309ce123c1b883e5004206f42cf840b06921b4c15b829b044201f45ee8d2b1ae635246b4867d1309008604b8000800700c40178727000249dc0d584630932126c0088067000602a475083311aa6168a001c001002200840338029093a52fc017804524ee162c0d5846308ca123c02583e70122007c0f3806b000617441a092b70e56348c6568c3b008e050c4b94021802200040188045035611940338021044201ac00f80910b610086000851f05a2116401780a9256e1cac0108d228063000493b821500b500be00092770b1606ac27a846309ce00bc03483a50006020c36585bb0692061a001c0010a3e02a416980310006348a041c00124ee13dc2b44069805e00040229277035613d42328499093612742478083076a022404f8011078215ec7d2825b016e02bc68781e700d252542e486c506ee163c0a48d148113123c01780010b16118c24d8088810700bc000858b08c6126c247808301131c443654083800249dc1f284f7221900be000927709ee13d424d84e7091e020c387802f0e76027c044902b1a96167c6ba8d7f1b0e34b437d8679182d02260448083005e13dc273873b013e00440009277035613d423283a707e63e9405b8d4300d2030434d8bea8183126c247870f0c1619da04fc00124ee016c21e402f800200bc04bc4ad00cd00be017809f037a025a04fc00106e200bc80882d107d9020e044802f000249dc0d5846308ca123c1d48627056245bc04f8fcd015200440de80830692343c2cb85bb0c164482054c001087a019c2df8c32813f000461c80590002139c1d2927709ea18540c34089891a00ba041c25b04ba30e2033cd0f0c2a0dc412040299a2a093c01483711a89016e24c848f08925132020d371034100be000927709ee34b401783c700820f94201805b0106019c6a08d3f0cfa2eaa033c00124ee01041f2802f00b6020c008806681070974687800124ee06ac231834908160ea47e682b70b2e00b2033c4990936123c38783b50aa201ec2c7405b800249dc01780410356118c1a4804508ca126424d849d05fa165c0ed901105ba154408a4041800249dc01784f509ce02d4a28402f9a5a00bc018c24f004100be000851f05ba10f4022927708ca1264247837107ca09046878c330b7e0ed403e81148053093462e4021800210f402292770b1606ac23184650936123c6a28d350c2a00bc63383e70122007c09d81e70ba208541a08cff008e0802001c001087a180c02292770b1606ac23184650936123c30a802f18b20f9c0488d1d003e04ec0f385d1042a0d049e8866d1a4d0006054800305ae00840088001005200c49e08b70806302a400182d70042000401480310c0613e4273804100b6083410581f3035217e42cb914b0e56310a02dc0a9004201360de80111551010601080010055)) (q (ReplayFast.packedGroup 6 0x506ca6381c101b214f40cc415583de087c0dc403b80760552081c01102062a0a0aac1550b0a0c7c1e64155887e180c0aa81ab006e1a642f786550436074c21f86990caa18fc6d088710351074e0d5816503a61c7c28d82ef0e6d06a60d5821b00ba14f40cf84c506c606a20fbc44b04ba07441ef415588961e146d088711fe20174301853d02aa035c15180f904c618fc2f781d107be067c1a78a2683a312b40b2419f802214dc0f3819f1506062c540419f8022040c0c58a1713120cb40bb418b8db21abc287815d8e2e34bc91f41038022040a0aac43f00a1040e5f88a19131602ae08f878080a307dc0e0403b887e034406e854707ee1512004c10315b9000e0b2873504ce05541358003139e53cc07180aa80070594133801d0076046c00485cf0796000c1de400982ca09ac133873502aa045c361822903a200247fd805082ab055426681650e6a1af4133822904d63cbc0ae819f00a10556133801d02ca173c0018154804700440c980230381044e089940e828300440a041438efa178a06dc0111432002c5f340ab9d66530c00880ab1d320b0c11d89d681570044a6180ff058a02ac4eb894f0316050c9a08da51d8e086406d420384f2419a100c9cd093d07e60088b6683ef3b1475f83911d7501c60388fc880fb06f436840458882131c02284ce809701f4270804a83e7058c285830d02ea11f424493150a65012e061807d2a0a252426e8793090e012a0f6c4410a320f0ca6491050926104c05d80d324160fbc47e878e80e3011406b94c0808b130c1bc8071075e011401f836506ce13a428d92ab281a09aa0b7c423038104260f481c10a6e004422581ed16ca0044438801f021204144e5898710da05bc176898882df05bc3f44109883a04220f6c0110a7a2d9a031c01100c507a600889f6804726441ab8022829700440a581c116e227dc0058b6b003e06546d09191106a2dbc251936716ce2cec35489670a6e08245b2415f80220634507414b802216cc39381c116d6007c5b7814b16da07a40af86ed167507a60088da116ce42e404a8b6482bf004400f8b6f0e4e052c5b68da116ce159c4b3414b802236845b3852113ee007c5b7819510e2057c29b874112ce2cec08281230db60c240a541e780222dba0edc37b0235073e354839a8397004419c4013855a004a078c6c501e102162929369010a1e3c394881e838f1b1400941c59faa105ca1a41c180222d8a0dfc1bd044500ee221816500761a5a0c8c2a7023504b60968191098e0a8419283188373004455441a9a2ce083a08dc011045200740d9811b035106ce0088028835305944668734834f19d4329864f04f1067e098812b055d064e0088a0d00162f120b4c0111481027e008809e824307542b9410f80222daa077c011067902a619b8011a1fa0042052c31f04a50266240807280c312b402440578152386200cc05f1b8d004600c801102b21534039401980c2006402b812080c3018428e801101de02640e981690465026603080110c56186404c84ad00920fa41f180110092147407781ab031e02941a3813f0326067c0878026833f02942ce80dd0441064e2ac82b70b2a1644208865c831f147414a818f0d821cda0c7c295045a443205ac563016906360058bd083130f0c55e40b5878202d40d94187827e05860a283931b7a08dc6e44149827e05141c88f69046e3cea0a2cf5d046e3cca09fcf65046e3cda09dc3f107be115c27941338a7e03842a1411588c608f40d785f50435042e641837126c1041e77082370c4104067258a0b1d4d00a60148afe81fb5004a5d40fb863a0f6207ac0c31f8503ce06e8a4480b73a9474c82351d5500a60148b70801b016c321800c81e308cc30e84ad0465039ea1c81168007000c0fd40e5898a085a039c0a900e5036e2ec8ec481b303646ec8f85072a3e2206cc0d91ba20e5c7c340d98726097a063c24d1b21017e12782591b1d015e008831d003100d602b81b88047002c468401b800a15f200cc0191896249c00890fd140200d412b801b0046017c501401b803243f45008a070a1228146258927006a279c2608011003629449d581c71369017e14b8f4e8033004444190fd140200d44f3805f1406006450386090a12036c4d180c71896249c9d5880b101a3fe48358327052e488c61a89fd0e5a006c18786a90e16296c4fc40c781b6268c02f8a0321fa280401a89e71412031c0c680d881b743f45008019140e017c501803513ce04cc49384bb2426282406386e1031a042c0c74019989608fc87e8a01006a017c00c89d513ce249c08b810706023a0a04cc62500c1017e625892721fa280401a89e7002202642e685c10b9e27e44da805f060a373c2c981ea81330264503888318960d0c1928927140200d425d89e7272e536c504880b24263fe44d18359244627f204cc09918961c2c3548927253e08fc4ea90fd20f2280204cc9b51896249c06d813d013237cc00840db936a332c3858011039610f42c481cf0b26001c430814513f2017c0808259029e376a06ccc8b09ae0bea063c0d913f243f450080351106312c22480fb018e43f450089fd084e282432286690cc63e7206cca0921fa280401a89e70dc2220c625892701f6031c4fe80cb09aa4e42063c193078610dc066939b102e0aac07540c19252002c4c140b7942227da058ca7b085a) (ReplayFast.packedGroup 6 0x2ae28e840f0e7502a64b982550c0e091a04ec24f1b4501c68e28453088a130c014807081371bf430181ce8103039c01380810de246ec0fc4081804e039c040916b02110206073919103de009c073917123221c7405b826901361bc404e8081021d02761fc82c90c01026e378828b043a0a0448f808102de03f2029c173004e014c113831d0739014e0298226810307a411380270a5e026c0b1850b097202040fc409b8cae50c41bc84f519320192040d4591016203403fc7e1083e030ca8691d708020ff2029c0270a5e45c40f78053042e538c032880d02623f54468946d00cf03fc6f6405383de14bc032802722e2014c265807904b6142c0139171097214d44068fd522de03fc23882ef06aa0b2a029c3cf0a5e019426580790a5e45bc07f95170619013e0a58027073e16d2018c5cd0cea1b942649441034e1b1c018855706a5011e0b282010d2d00ae0238212801f45ec0a540078052115c003849300a6151c033800f009e09241d1802a80cf115c014801f07921a6430d8382809f115c00384930a8e014c24c84a5094e00a4293800f04921a2403d81b90b421844103400788ae001c027822f0d2d013e003804f08ae1a5c2fa84571df603aa027c00708ae066c027861b0d2e1a642fa85cf137208c2027c007001d01360ae851305860872007c1950336115c02e81af0d2e1a6430185f50b4a15e40268165001e0dbc0f18231137205ec15f400f83ce00a429b819f001e1abc0b4400f889600a40f3800f0a6e067c25981030a1a0be40b4404d88ae1a5c2fa844b03a204ea003c04d032a013c0888457009e01340ca819b2706001a007cb810516095410e80ab04ad001e00f81e70ca617ec02e8029089602740d785270462003c00393f300fe078c0ec821b203602a4231809b0a7651a419a80670d9e07dc0de81b91c422e042598081051602dc14880f504a902060f3831104a901fe1e6856b078a5424135404f809a17ec0148667045606540cd863f08ae01740d1860302ca013c29d8599033d013e908819e809b115c9c193a301d500d60e288568053020401a80290ca2185a01bd2bb024e0d5c12a8105043900a621f8029009a00d420681fa805300a4274843f009e104c1c08036809f013c01bc03701a200d421f80fb10e201fa07dc2190d350346026802909d200d492881e128610136225802924ee13a4026925101a2461a026c1c10052112c01e851b0a0614f46d080fb0ac2034c30781e700c60a2c17082db155e0d5c36c86af041a4aec18085af009903ee22590df087e00a427484150826129c24986511b42502c28d84e7006a14f4293869b01de06641c381b3035615fc10d8363037a2702008c01101f50636008818c8163004405840a38022028a05bc011016d0c3600885d68183004406040478022011a020c01100810c2e00885e6860b00442c743018022152217ec01107310bee00885ca824b004409242f380221752177c0110b4d09a60088268833300440cc42ed8022233a172c01116a10b8e00883448223004408842e180222a0a032c01100c90b6e0088a8085b3004450d42d580221fea169c0110e010b460088764859f00444f642cd80221d32164c01113a10b160088952858700444a842c180221ac215fc0111e910aee00894a6856b00449f241b7802206da158c01110910abe00888ee8557004456042a780222282152c01111ed068600881a0854700445ab42a1802222ea14dc01117990a460088bc08517004453a428580222d2a140c011178909e60088bce84ef004458b427180222f5a137c01112fd09b60088a7684cf00445a6426580222f42130c01117c1097e0088b4e84bb00445ec425b80222f7a12bc01117950956008897c848f00444c442418022260a11fc01112b908f6008898a84770044462423580222bfa116c0111675089e0088b64844b00444b3421f8022231a10ec0111419085e0088a16842b004450c421380222852108c011129d083e0088906841b00444d2420b802229ea104c01114f907d60088a5883df004452f41d38022293a0e1c011127106b6008833a83530044591418180222fa20aac01117cd045e0088b7281cf00445b84029805210fc01a869a80530044073811709f613d422590e50afe10fc90881ab0a4e04342ed821909be03a42b281d9037a00a208bc43f241e104a073c43f006a02041088544810310fc01a869680771194219825a806b004421f803b0d12055411380350302397a01ac011006a020428d8028806b00ec01a85cf01ce020428d843f0d12089c2bc853d0896355c2a585e5038615846d081a8806b0044073808100761a2421f84e908221294a0581550a7610e411385790a7a176c3868369035a10246d080d3033200d2073c43f010213a4a05803b0d1210e42bc81170bb6039c01d843f0d12089c0aa80d309d21044252853b035a30b413141ad80761a2421f8fed044d045e01d843f0d12089c0aa80d30a7a368443881171fda06a60088263033200d40de4081887e00ec3448155044e035c008803b0d1210fc29f8493082213ec91784c7092e1254247921102aa10e411385790a7a149c2ff8da101a60664131803502ca00a40de8081037215bc17f858f1e1a3d140fa8dca82ab151c2a284931f1900ee01d80110a7a368419e40d9835a06ac0aa403b9b42004421f844b0076))) (q (q (ReplayFast.packedGroup 6 0x14635487348093049411681ef064e012408791d522fe3fe440585071701001604f80050231012611681ef064e0f3c18691d5021d00fe35486af01ce00042ee403d8606408c0de81d28077000409d4033899a09d200cc4270c920062017c0010e3a0f1c1138fd51ff2002c05b81ef043e14448bf807f045a07e409882b303920f4c139873b0f560702011c63f001607bc10f86c90d820acc0fc84270033030c0f9401783d2211411240139066009a004cb4112e60c240c04001805e006400085830382005c06e80e1045e061a000c019004600042dd85bf0b6e320c07a84aa8003006401185790002004c004818f2681002600080f50031000600c80230af200040198009036e4d04250400180020452004c03d001100ce00c80230af20a540d580a4801300242b24023803200bc1b88017005e03740708023046e0ec40e08019006600ec01f8393045e3cd201fc22f1e6100ee06e8237037500ce06e823701c20ec40e0803307220e5c1178db680670374070822f1b71008e1d881c1004600cc0888dc280670e441cb8dc080470ec401181c0805f018400c40239ebe37141c98f56803301cc0ac800901a202b400c4017802e291400b80490046437c05f4023802e012405682fd04a6008c2dc802f01561b1422c815705b20274080402f802e2912011c01705fa094c02480ad012e037c0178323148a094c0db80090075005e0248023015a053c011804907d6005c06f80b51906124403d81490381008e024801701be00cc0ee85630b0a320c03d849106c2014200bc049002e00fc01140178026005a01ec03d0149008e02480230b06070402d83e9030d016e02f8049017200f402d405f8ac60124056805f0ab603b4047808d0126002464193410b0a06dc4218587052a17cc791813302d1017e07680490046160c07c81c0804701241b88049007e017c02480230e421c7c2b181ab056e320a011c05f0af20124004805b0356320c9a080230b7e063a02fc009009203641d8939f01aa0fa422a855b045e017c011805a80bf13fc38e82950306161408340238002008a024c04904a1015e00181e6809312b4a0f403f8122053a011c03d268206dc2b24019881e1ce2009c1ab035e02d2004c0090a3a029493b80130046012400c81c100ae0e4401f4057836209341c740198a3a004c05292770012008c00c84e90a36012412880d708364bf407e869b004d0126004851d0026029493b80230032437c079401988360ec40e0801921be05741bf40238012147405292770026124401181c101a2006601f83930032017c063403f829a093412c8f588047029424880090a3a49dc009841b0a3613a401193612192009c0f380fd25564bf484e847b0b7a02c2011c0a50132002605287310a3a004c011804927fa000c0f3803f0922002201fc049083614c2011c0a50b0a147493b80130a3613a401e90df0ac2008c08581c10836058424881488047106c013852d082a03f2009c013004602840394023802602846f980130046028428e803f02ce012201fc013049a1cc4050851d00924ff400181e503cd008e009824d1ec9004e02b80130046147404440238a3a146c27680e101aa4ba40c1803f0e6208bc1b88139061603042c081450ac6008c64187c303ce14dc1848f82807f147405f90df1489004e28e8057007e022407080df01a2147400990df0149004e398851d254605142b182330eae018c0f381430b02004c75991df1b49022609f822f0112437c904403f80ae046c28e803f1b4d046e02b851d0a36029401e90df0172056409f883d0c061cc464180e10f86079c031820b155e0a2c669826c80af046c02b414d9c1e093c70f411b8a3a1cc471180491be6059c9fe800315ba079a07cc68f02f5004e28e927700260c5406081a11335034e08f8173016e089c3e481750526170a02cc0cf02e60704073887b10163fe43f0805901a609c410a80c308460dd442a840511ba0a6c13e8289051e113c71f8f1f28263c12069c0e701a603a40f381f90cd2030c42a9223045a014c0f440e98dca046c0c88fd728221a840d581eb0371034e0b9852f03423aac0fc80c308460dd4202921704fa05e202cc0e7019e110c0f4805903ce034c10f81a481a7110c0e0887b101e42bc06984cd01f20982069c1c110f6202c7fc917f0546110c40790af02e612dc13080f901a6110c0b9810d029a45bc99180e8829b04c4374807707f603bc17f40f982e614bc0d0823d13c2047ca2d8a1280b3033c02c811681a702ec0cc88dc80b3018c0a686cd01a603e402c414d8786039c0e08227243614da067c0e70a120cb40b980b71855020604081e6805b1694020400383b2000c0e781d1019e070494e802d0b9e53cc0a680df02f500b600186c5292a06e4102802d02dd07660e781d10d8a02942aa8072839f07443628165039e029430f8048839f05940e7831e83a31cd40b280a5039e01240e88734839f4d0494f8c82820f0664077810680b3195c9e182b108861a5c2bc8058834f046c0d3861a833f0bdc0e0417ba652369209ec223027a06e20b7c0df0d2d02c60138063016105a624c8001083105761cb83911bae090c6db413b85b60c7410641278a0a47ea088cf55072a3d7a081c453038103f61798819050103ee8e281c081eb08bc05a40f18182070a068c0a521be0562009c0f10025) (ReplayFast.packedGroup 6 0xa8c17084b721b1006e0a580da8023004400d8125000a1cfc0138007035a00ac0fa820b0dc20ca428584b7005a0004001816503ce00c414588f108524a3c9a881b90c7e110c03b94031ea2169413f82f1007a391a018c0010aa500b60fa820b2312039a015c73f035a043c1968163000a009c25b80cf1d6e494c000855310160a1422181b50fb5006e132818d04ce12dc929826c80230014013800700520abca1c819b03ce1fd413c819d01ce04b413640098e2a1c5c073800109dd001e002800700120044013804f219e0a8c11e801b01cd004609280068013001c00580050a46009c004802b061603040a0815f02461b8419480cd0022039c000800302ca079c16684c1005a21643a387430c7e136ca01881d0b4a020a016c0050e7e009c00081650886033485a8829037202bc02d4011800e0024015815f019a0014013810d06160ca437080c10246002c18d927f019208a442c81b9100242bc85a8011086a079c16681df098213448a882e703aa1aa42d2829f0ae6464c16e40118e4e0042015c005004e001c01590cf01cd00ae0048005004e00a4133832904de0c6c93f80c9045221640dc90af063a01840728434803752cc0f38ae50a6d002600280270a46001c3268009047e0304370832908961d1c12a8857219e52cc07381e70a6e1c5c0e24009801208b200ac035235d00263268005004e1b84194874710b2200400480e70002059400181e700a21342004c005004e001c005871706521934370874710b242d441481b910ae3f5400485cf2966097422e84b5020a234c92b835506e600541ba81930382111c43c40158c9a4dcc9b081c08013079c29b830901ed001e00280070012007c2628027089600a48a3851b01ce005400d81f505c20b3c145826d155e4d3438b80c91082117425a9257037228a40e0401b80360a8c13380258c9a012a00dc327230a0a6c0428260802b002400384c5000a007c01391470a36039c014844b047e070c11e825504de0c5419381630e2e17c2004c007000a002400a823f01e2090419391d506290056073800500362e8415282e50416461418d917f02aa08a43c882ed215e0aac01880150381006e07380052176203c857802700360b04897401b8976145c0fa82a7231250dc170822906b20bb40d3826d033e06e2004c003004d001e0f3800900ca0024003800103ce00140fa82090416070c0b28051273900260f780070a3600040f3800502c600245a0823f09de139408f871504960ad47de82a28013001c00081e7000a45fc1938791216a44240dc800902ca13bc2b687350e3e056c03e4009801200aa003c0e70a2e079c0028027000e0194078831b03ea082c25d812321620c2411486db21764e7407f880b101e1aa43d98801215e454422f85a500ba00ec16e829f1b560ba409081b8800f039c0f3800703ea070c5728aae800f039c0f38163000e06e41828171047e43ac12f400783ce018c002802701ce006c0e08109097a0ad418d8229000e1694012883b0dfa1abc29b402583ce3fe483e917f29420a8a003c005004e039c00d8025000e0c740df40079c72001a012c31d037a15cc003c0dd000e098a00dc5d100f601041db8220800b08b4024804d000a079c29b86db08ba12cc00d80e715ca1abc01281c305b21494094917f0fe61e440dc88010fb200e437e8373005a0702012c00503ce19a429b822d0092013400d80e70d5e1bcc0cd836d2172074c162828b29f207042ef8045007609b41fa8649084206e416a913c8037079c29b86f30a5e000400d819b06da009425182e107ea06140dc401b800214dc28881e70db625640e085a9003602cc41a86a9006d006e03981e6800b006c024819b20ba039c02f9289282a0c7409583f50009017e00d8049033608b4026801f035a4d34334805f29c2110416886631d69017e116804d0092007c9a681ad098a06e40eb801b0336149c27380c48037012400f804d045a006c55781c305c2117425a81230a461b848aa885710b23f5485790b50fb2234c41483730372017c0e0838b1425017e42b8fd511a60d5426285d311bd006e116804d0092007c00d81c101124d349b4806b0f2e1fc442f915504c22ae40bb8e8d00be234a00dc22d009a012400f934d011a12fc9b4806b0f2e42bc3f8885f249a00548aa81a90372098410781c71d1a039c354831d0035023600f8089a61208f2039c07322fe070c170947925cd01ce3c887971002217c9739155047901ae3c8885922fe45541704061909a079a02fc6a906aa53fc0dc405b83962762026c049244e0124a928da1032a08b40e0814b05a2016c0f3906f01ce017c2d285ad037232e4026806105363584130406186523dec38b80cb04a9013602480e706361314168822d04ee0134354870f0dce0c740de943280bf039c168805f04e20a4437083290856181c035405f80be20b43f0907d2536455414d404d81ce09c414886070dc2013202fc0e70cd2109433f812f0c0e06e414d8cb90e2e032c054405b8296070402495251b4208b436d85a9097a016c41d94b900923684a9281c102960b44116805b105a017c30185a9097a1b6c41d870506064a3c0dc91510fa21bdc1568061084a4504423805d052e27bc057857d05a501866d0827704de131c122405f8b5219fc0e6842b0521016e16887e120fa45545c4929b04e1)) (q (ReplayFast.packedGroup 6 0xc6c4058811064a02ec13d8235004e3fe4418821f01a60f0c21b81890aba104c32c8493094e1264101877f05520b1a003c009000e001400780010022007c38e90fb131a079c0f781f9043e0afc134865b00d208d41b680168023045c003800f0036009c00680050022539c0f386d903e20db41124011822e0034007800703f200a401384411e52079c29b817f0db20db43f681f1222e0842007c00903de002c0048005001e004400f822501ce00a401381e700c601c429b81c129f207b41134011800a0024005800f0052009c0738225022e0aec29c400f8882149c09884c703364b9450f94e109ce0db447081e7138a007c077400d801207ba005c00703f1002600381f91b420492003c0110016001c013801903dd001e003810f000a0024007800d001607ba007c6690e4e000c040400d8186058c0048669000a039c02c931d03ce014c8be881b083e120c405840121b5002600480110016003c006805905c1003e008850b001207040039407101641f43f0842306ea0fe432690c71aee46dc06184dd001e044c22780148013004400480e70006079c00686d908aa004c285864d07f2107c5dc84a9002b09ec143828d1ec63c7c6888f048027002c015800100dd0036003800303ce000406d815505c2142c25c81631d6e202c406807f00de0a6a004c00700120032008c007021d003612e826100160a0c5574009800e001408b80090b9a003425a84af04820c6c09880791fb6065c11482d7027900362e684c90e2e001c00290670d5200344db812503dd003e0c9828a801b1c5c28b885710ba3f5484b8e8d08e611bc07f8355063a05ac3d3853505960a744c740098c9a079c25986af0db246bc0c588590c06200493694d6800f001c00a81c1083a0dd4006800f0022004c07381e70776115c00e80bb018600240ca80eb01421fa429b400987f20b8416780090db2495200ec007083a0034007801101ce079c42a808b0fc63f542428260802b001c006800f0022004c22880e7063608a40f383cf0a42065451890b30a6e06e4357801d0012005200ec2e1047a0c4487f401381ce079c1fc80270026198c210809502063e72008c0050dda003c073800d03ce001c00881c1021202540134011801e039c0038a31238a07bc275853704d20214112400f801a079c003851b001e06e4008898d003a180c3248421053216ac340882d0fc24a6c07d401180020fe40088021001e06e428d800d03ce001c1fc80270026108414c85ab0d0a1d84416882f01861f8440082e125361b640e082f52276070a010c00f0372146c00681e7000e0fe486780270026108414c85ab0d0a20b43f0929b22f60702007c00107f2003c013801182ca0044277401d8a3600042728026801f146c0038649001e263430185370eaa03ea007c0070c92146c00681e7001e00740e08375253616a43f287d5096214da00ec007000a4b948bd823d09b20b82007c00d000e1084324851b03ce0eec00781c122f600940f7400f8db20dd42d484bd0dea49548f688010e2a026a006c00707761454002800f0c921084010845303824a6c3f187e10fba20b415e812f037200b419780e7001a539c00e402d803e045a010c01f1e52039c007864907f219a433180070842358c08b860708420eec28a871707fe2b140b683e0801f0014374801f098a001c013887129664c740e0930b0e221aa42d28707155e098418a80c30041001e1138007001e009c1fc82d10cc611342228f9d084a0702007c2272172089c28c800f03de089c061802d24160892016c01f0f1e3f540f38537007e3a34112402b804a0a2a008c4570d2e068c27585f7238a042433340078896089a002c007000a21c401b8011021e002c0158041037200ec00282a703ce00f40168229037a166c02380308023043c005802b000e001415380390022115422781c1051653b445682e10c7e064417180a2808300ac01c810f0a160014003803703ce12e429a880f10024a3c8a981c10b4a01e449683b703f900f60158039021e142c0058011269a0b8483f803c806f0014015810f001600e4003800301d2039c9a682e124fe217484b8fb1155d00ae0158037021d00f632694c4806f0c9c0b18011018604a40be92db08f20152015c00502c6004400382e50a16009415180e903ce206c405880d00fe0a148b880e7063a097c23a82ca800b00140134011800a009c00881c1003600ac01b8265031a099c138826d24a60a0c25c805701cd00de00387a9006e05cc0b181ad007a0b94151850b05060cb4073800303ce4f4c405823927f206d44978b18807b1ea40dc817102a6079a01bc0070f5206e401c803704160b849a6815303ce0c1c2188136806f001c0a0832a8057006c0038011038200ac2e288210f5213a40dc8037024a00e40f3820b054e206c16f880f01ce2004a7a8aae80730c2c0fa4037800e1ea40dc882109ea1c0c05d85c503ce10ec265816302e20a84172917d023a462c37582eb026d00ae00d800704ca063413382af04da06448bf8ec103cd006e01481f880230014008801b0056009c01482708057006c1c280050212009a00dc011000e0014015801b097a12dc0f382a503222e8200dc10f003608b201ac65705c6016200dc50b00220e1400d853510163fe48bf81ee8063039c0f38aaf26ee355a016c2fb155d00ae1c2801b02aa) (q (ReplayFast.packedGroup 4 0x5fc58c80270c7e05940ff4003800a0a0c0738003004e05fc4058fb10a0e0152002c50b000a003c09881630a4a004407381170de2004c0e084b70a6a202c4088831268e002407f836b047614dc177845d2a2e049c411929703ce15d41ad86a90e561ca43568191004e065c3fe842f0b4a021c33f80a70eee17a2004c015000a045c378800f02624d1c2858013038212dc29a88111062002c2948009099a0644013908d24f210bc03b806d01ae038c0dc813511b618fc0974009822e004c0058009006a079c2858013038212dc29a88111062203c400880b1ff200440738537004e0e8421785a9091645f41dc92be802b00440d94013822e002c002800f0262132c378918b08ca0de40088529002a051c009811902a2010c15c401581ce001409881e70a6e019ca8b4013801e001403a81170de204c49a3814701fe14dc002800f0262132c08b86f10016462c231846510461aa40cb85c7056602f2008c117001e002c00280111c9e00ca008c00b000a1bc48dd8027001e079c29b8477046a206c406880b000a1bc49c991b9004600ba007c007001e01940f3400f800e043c007800903320042007c007000a003c0ed86a90a6e043c7728224801f003c003810e801f003c0739045064a00468978224801f0014374800b0a52089485d912f13c2) (ReplayFast.packedGroup 0 0x1e9001a001c087800b000a0a0c19680e70002000c0f3881b1016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29661 : (runProg 6 (evenMask 217) (s29661,get4 s29661 0) p29661).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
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
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [40, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6661 := (m.poolC false [39, 54] [40] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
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
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h29 h30 h32 h64 h72 h78 h87 h88 h92 h93 h106 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s29661 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3724,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1001,(R (R (R Z5143 u29 29) u78 78) u93 93),Z1001,Z1001⟩,⟨Z2018,Z5818,Z2018,Z2018⟩,⟨Z2731,Z6967,Z2731,Z2731⟩⟩,⟨⟨Z194,(R Z4144 u78 78),Z194,Z194⟩,⟨(R u23 Z1159 23),(R Z5275 u32 32),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u43 Z2217 43),(R Z6122 u88 88),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2863,(R Z7255 u92 92),Z2863,Z2863⟩⟩,⟨⟨Z466,(R Z4580 u32 32),Z466,Z466⟩,⟨Z1416,(R (R Z5599 u29 29) u93 93),Z1416,Z1416⟩,⟨(R u109 Z2328 109),Z6394,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3075 u64 64),(R (R Z7502 u88 88) u92 92),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z758,(R (R Z5015 u32 32) u106 106),Z758,Z758⟩,⟨(R u107 Z1828 107),(R (R (R Z5726 u29 29) u93 93) u106 106),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2553 113),(R (R Z6700 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3433,(R (R (R Z7767 u64 64) u92 92) u128 128),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3800,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R Z5166 u78 78) u106 106),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2052,Z5958,Z2052,Z2052⟩,⟨Z2772,(R (R Z7021 u64 64) u128 128),Z2772,Z2772⟩⟩,⟨⟨Z247,(R Z4214 u32 32),Z247,Z247⟩,⟨(R Z1275 u29 29),Z5347,(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨(R u107 Z2236 107),Z6184,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u113 Z2921 113),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u43 Z521 43),(R Z4905 u78 78),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R (R u30 (R Z1541 u29 29) 30) u32 32),(R Z5615 u32 32),(R (R u30 (R Z1541 u29 29) 30) u32 32),(R (R u30 (R Z1541 u29 29) 30) u32 32)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6476 u88 88),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u109 Z3139 109),(R Z7573 u88 88),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R Z826 u78 78),(R Z5060 u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1863,(R (R Z5743 u29 29) u93 93),Z1863,Z1863⟩,⟨(R u113 Z2617 113),(R Z6774 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3496,(R (R Z7847 u64 64) u128 128),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3861,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u30 Z1103 30),Z5201,(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨(R u72 Z2084 72),Z6020,(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨Z2789,(R (R (R Z7117 u64 64) u88 88) u128 128),Z2789,Z2789⟩⟩,⟨⟨Z318,Z4506,Z318,Z318⟩,⟨(R u30 Z1314 30),(R Z5377 u32 32),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R u43 Z2252 43),(R Z6274 u16 16),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2979,(R Z7388 u16 16),Z2979,Z2979⟩⟩,⟨⟨Z573,(R Z4942 u32 32),Z573,Z573⟩,⟨(R (R (R Z1672 u88 88) u92 92) u94 94),(R (R Z5659 u29 29) u93 93),(R (R (R Z1672 u88 88) u92 92) u94 94),(R (R (R Z1672 u88 88) u92 92) u94 94)⟩,⟨Z2483,(R Z6550 u92 92),Z2483,Z2483⟩,⟨(R Z3232 u64 64),(R (R Z7632 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z922,(R Z5084 u78 78),Z922,Z922⟩,⟨Z1913,(R Z5761 u32 32),Z1913,Z1913⟩,⟨Z2665,(R Z6822 u88 88),Z2665,Z2665⟩,Z3601⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z3930 u29 29) u93 93),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1140,(R (R Z5259 u29 29) u93 93),Z1140,Z1140⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6074,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2836 u87 87),(R (R Z7201 u64 64) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u72 Z394 72),(R (R Z4548 u29 29) u93 93),(R u72 Z394 72),(R u72 Z394 72)⟩,⟨Z1360,Z5416,Z1360,Z1360⟩,⟨(R u45 Z2311 45),Z6334,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u43 Z3018 43),(R Z7426 u88 88),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z617 u92 92),Z4997,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1756,Z5705,Z1756,Z1756⟩,⟨(R u113 Z2516 113),Z6660,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3324,(R Z7674 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R Z984 u87 87),(R Z5124 u78 78),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1967,(R (R Z5778 u32 32) u106 106),Z1967,Z1967⟩,⟨Z2681,Z6903,Z2681,Z2681⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1005,(R (R (R Z5147 u29 29) u78 78) u93 93),Z1005,Z1005⟩,⟨Z2032,Z5828,Z2032,Z2032⟩,⟨Z2749,(R Z6971 u88 88),Z2749,Z2749⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4152 u32 32) u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u23 Z1163 23),Z5289,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u43 Z2223 43),(R Z6132 u92 92),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2867,(R (R Z7282 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨Z477,(R Z4588 u32 32),Z477,Z477⟩,⟨Z1423,(R (R Z5603 u29 29) u93 93),Z1423,Z1423⟩,⟨(R u45 Z2332 45),Z6420,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3099 u128 128),(R Z7509 u88 88),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z775,(R Z5019 u32 32),Z775,Z775⟩,⟨Z1840,(R (R Z5731 u29 29) u93 93),Z1840,Z1840⟩,⟨(R u113 Z2557 113),(R (R Z6712 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3452,Z7803,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3817,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1089 u87 87) u93 93),(R (R Z5178 u78 78) u106 106),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z2060,Z5974,Z2060,Z2060⟩,⟨Z2776,Z7032,Z2776,Z2776⟩⟩,⟨⟨(R Z273 u8 8),(R (R Z4272 u29 29) u93 93),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1284,(R (R (R Z5363 u29 29) u32 32) u93 93),Z1284,Z1284⟩,⟨(R u107 Z2240 107),Z6206,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2946,(R (R Z7339 u16 16) u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4911 u32 32) u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u23 Z1590 23),Z5631,(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6484 u88 88),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u30 Z3165 30),(R Z7593 u92 92),(R u30 Z3165 30),(R u30 Z3165 30)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5065 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1879,(R (R Z5747 u29 29) u93 93),Z1879,Z1879⟩,⟨Z2645,(R Z6781 u88 88),Z2645,Z2645⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3868,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1107,(R (R Z5211 u29 29) u93 93),Z1107,Z1107⟩,⟨(R u72 Z2088 72),Z6030,(R u72 Z2088 72),(R u72 Z2088 72)⟩,⟨(R u23 Z2797 23),Z7167,(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R u72 Z331 72),(R (R (R Z4516 u29 29) u32 32) u93 93),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1321,(R Z5381 u32 32),Z1321,Z1321⟩,⟨(R u107 Z2276 107),(R Z6286 u16 16),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2990,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2990,Z2990⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4955 u29 29) u93 93),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1678,(R Z5663 u32 32),Z1678,Z1678⟩,⟨(R u49 Z2499 49),(R Z6562 u92 92),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3237,(R (R Z7647 u88 88) u92 92),Z3237,Z3237⟩⟩,⟨⟨Z927,(R (R (R Z5091 u29 29) u78 78) u93 93),Z927,Z927⟩,⟨(R u109 Z1930 109),(R Z5765 u32 32),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2669,(R (R (R Z6828 u64 64) u88 88) u128 128),Z2669,Z2669⟩,Z3620⟩⟩,⟨⟨⟨Z176,(R (R Z4078 u29 29) u93 93),Z176,Z176⟩,⟨(R Z1146 u94 94),(R (R Z5263 u29 29) u93 93),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2172,Z6090,Z2172,Z2172⟩,⟨Z2840,Z7211,Z2840,Z2840⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R Z4556 u32 32),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1384,(R (R Z5457 u29 29) u93 93),Z1384,Z1384⟩,⟨(R u109 Z2315 109),(R (R Z6348 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u107 Z3035 107),(R (R (R Z7433 u64 64) u88 88) u128 128),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z5003 u29 29) u93 93),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R Z1778 u106 106),(R (R (R (R Z5711 u29 29) u32 32) u93 93) u106 106),(R Z1778 u106 106),(R Z1778 u106 106)⟩,⟨(R u113 Z2521 113),Z6666,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3339,(R (R (R Z7681 u64 64) u88 88) u128 128),Z3339,Z3339⟩⟩,⟨⟨Z989,(R (R Z5128 u32 32) u78 78),Z989,Z989⟩,⟨Z1985,(R Z5783 u32 32),Z1985,Z1985⟩,⟨(R u49 Z2693 49),Z6913,(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3761,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1009,(R (R (R Z5151 u32 32) u78 78) u106 106),Z1009,Z1009⟩,⟨Z2043,(R Z5856 u106 106),Z2043,Z2043⟩,⟨Z2758,(R Z6976 u88 88),Z2758,Z2758⟩⟩,⟨⟨(R u65 Z226 65),(R Z4172 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u23 Z1167 23),Z5303,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u107 Z2227 107),Z6154,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z2887 u128 128),(R (R Z7295 u16 16) u88 88),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z499,Z4632,Z499,Z499⟩,⟨Z1433,(R (R Z5607 u29 29) u93 93),Z1433,Z1433⟩,⟨(R u45 Z2336 45),(R (R Z6448 u64 64) u128 128),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R (R Z3103 u92 92) u128 128),(R (R (R Z7530 u64 64) u92 92) u128 128),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z810,Z5033,Z810,Z810⟩,⟨Z1849,(R (R Z5735 u29 29) u93 93),Z1849,Z1849⟩,⟨(R u113 Z2602 113),Z6727,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3463,(R (R Z7829 u64 64) u128 128),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3829,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1094 u87 87) u93 93),(R Z5184 u78 78),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z2076,(R Z5984 u88 88),Z2076,Z2076⟩,⟨Z2780,Z7050,Z2780,Z2780⟩⟩,⟨⟨(R u72 Z285 72),Z4356,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R Z1305 u93 93),(R (R (R Z5367 u29 29) u93 93) u106 106),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u43 Z2244 43),Z6226,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2959,(R (R Z7358 u16 16) u92 92),Z2959,Z2959⟩⟩,⟨⟨(R u107 Z548 107),(R Z4919 u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1605,(R Z5642 u106 106),Z1605,Z1605⟩,⟨(R Z2456 u64 64),(R Z6494 u92 92),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3201,Z7613,Z3201,Z3201⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5072 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1886,(R (R Z5751 u29 29) u93 93),Z1886,Z1886⟩,⟨Z2650,(R Z6796 u92 92),Z2650,Z2650⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3878,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1111,(R Z5241 u106 106),Z1111,Z1111⟩,⟨Z2092,Z6044,Z2092,Z2092⟩,⟨Z2816,(R Z7184 u16 16),Z2816,Z2816⟩⟩,⟨⟨(R u72 Z380 72),(R (R (R Z4530 u29 29) u93 93) u106 106),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1341,Z5393,Z1341,Z1341⟩,⟨(R u45 Z2297 45),Z6296,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z2996 u106 106),Z7406,(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨Z593,Z4982,Z593,Z593⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5667 u32 32),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2508 113),Z6620,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3258 u128 128),(R Z7661 u88 88),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z933,(R Z5098 u78 78),Z933,Z933⟩,⟨Z1949,(R Z5769 u32 32),Z1949,Z1949⟩,⟨Z2673,Z6856,Z2673,Z2673⟩,Z3652⟩⟩,⟨⟨⟨(R u72 Z180 72),Z4088,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u23 Z1151 23),(R (R Z5267 u29 29) u93 93),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2177,(R (R Z6100 u64 64) u128 128),Z2177,Z2177⟩,⟨Z2846,Z7223,Z2846,Z2846⟩⟩,⟨⟨(R u1 Z414 1),(R Z4563 u32 32),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1399,(R (R Z5462 u29 29) u93 93),Z1399,Z1399⟩,⟨(R u109 Z2320 109),Z6358,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u107 Z3044 107),(R Z7449 u92 92),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z5007 u29 29) u93 93),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1782 u106 106),(R (R (R Z5715 u29 29) u32 32) u93 93),(R Z1782 u106 106),(R Z1782 u106 106)⟩,⟨(R u49 Z2528 49),Z6678,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3372,(R (R (R Z7687 u64 64) u88 88) u128 128),Z3372,Z3372⟩⟩,⟨⟨Z993,(R (R Z5132 u78 78) u106 106),Z993,Z993⟩,⟨Z1992,(R Z5788 u32 32),Z1992,Z1992⟩,⟨(R u113 Z2712 113),Z6942,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3769,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1031,(R (R Z5156 u32 32) u78 78),Z1031,Z1031⟩,⟨Z2048,(R Z5907 u88 88),Z2048,Z2048⟩,⟨Z2768,(R (R (R Z6981 u64 64) u88 88) u128 128),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z233 65),(R Z4188 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u23 Z1208 23),Z5310,(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨(R u107 Z2232 107),(R (R Z6168 u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z2891 u88 88) u128 128),(R (R (R Z7306 u16 16) u64 64) u128 128),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z4700,(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨(R u30 Z1537 30),(R (R Z5611 u32 32) u106 106),(R u30 Z1537 30),(R u30 Z1537 30)⟩,⟨(R u109 Z2357 109),(R Z6464 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u45 Z3117 45),(R (R Z7568 u88 88) u92 92),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u72 Z820 72),Z5047,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1858,(R (R (R Z5739 u29 29) u93 93) u106 106),Z1858,Z1858⟩,⟨(R u113 Z2612 113),(R Z6738 u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3489,(R (R Z7839 u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3854,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1098,(R Z5191 u78 78),Z1098,Z1098⟩,⟨Z2080,Z6010,Z2080,Z2080⟩,⟨Z2784,Z7091,Z2784,Z2784⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4472 u29 29) u93 93),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1310,(R (R Z5372 u29 29) u93 93),Z1310,Z1310⟩,⟨(R u43 Z2248 43),(R (R Z6248 u16 16) u88 88),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2965,(R Z7378 u16 16),Z2965,Z2965⟩⟩,⟨⟨(R u107 Z557 107),(R Z4927 u32 32),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R Z1620 u87 87) u93 93),Z5646,(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6526,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R (R Z3208 u94 94) u128 128),Z7623,(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨Z906,(R Z5079 u78 78),Z906,Z906⟩,⟨Z1890,(R (R Z5755 u32 32) u106 106),Z1890,Z1890⟩,⟨Z2661,Z6812,Z2661,Z2661⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3883,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u30 Z1115 30),(R Z5248 u32 32),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z2096,(R Z6054 u88 88),Z2096,Z2096⟩,⟨Z2827,Z7191,Z2827,Z2827⟩⟩,⟨⟨(R u72 Z386 72),(R (R Z4539 u29 29) u93 93),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R (R Z1354 u92 92) u94 94),(R Z5403 u106 106),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u45 Z2306 45),(R Z6310 u92 92),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u43 Z3005 43),Z7415,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z613,Z4990,Z613,Z613⟩,⟨Z1745,Z5678,Z1745,Z1745⟩,⟨(R u113 Z2512 113),Z6642,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3263,(R Z7669 u88 88),Z3263,Z3263⟩⟩,⟨⟨Z970,(R Z5118 u78 78),Z970,Z970⟩,⟨Z1959,(R (R Z5774 u32 32) u106 106),Z1959,Z1959⟩,⟨Z2677,(R (R Z6873 u64 64) u128 128),Z2677,Z2677⟩,Z3661⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4108,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u23 Z1155 23),(R (R Z5271 u32 32) u106 106),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u43 Z2212 43),Z6112,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2853,(R Z7234 u88 88),Z2853,Z2853⟩⟩,⟨⟨(R u65 Z437 65),(R Z4572 u32 32),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1408 u92 92),(R Z5588 u32 32),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2324 109),Z6374,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3056,(R (R Z7482 u64 64) u128 128),Z3056,Z3056⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z5011 u29 29) u93 93),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u107 Z1815 107),(R (R Z5720 u29 29) u93 93),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2549 113),Z6690,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3380,(R Z7754 u92 92),Z3380,Z3380⟩⟩,⟨⟨Z997,(R (R (R Z5139 u29 29) u78 78) u93 93),Z997,Z997⟩,⟨Z1996,Z5797,Z1996,Z1996⟩,⟨(R u113 Z2719 113),Z6956,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3733,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1002,(R (R (R Z5144 u29 29) u78 78) u93 93),Z1002,Z1002⟩,⟨Z2020,Z5819,Z2020,Z2020⟩,⟨Z2734,Z6968,Z2734,Z2734⟩⟩,⟨⟨(R u1 Z195 1),(R (R (R Z4146 u29 29) u78 78) u93 93),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u23 Z1160 23),(R Z5276 u32 32),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u43 Z2218 43),(R Z6124 u88 88),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R Z2864 u64 64),(R (R (R Z7256 u64 64) u92 92) u128 128),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z471,(R Z4582 u32 32),Z471,Z471⟩,⟨Z1417,(R (R Z5600 u29 29) u93 93),Z1417,Z1417⟩,⟨Z2329,(R (R Z6398 u64 64) u128 128),Z2329,Z2329⟩,⟨Z3076,(R Z7504 u88 88),Z3076,Z3076⟩⟩,⟨⟨Z772,(R Z5016 u32 32),Z772,Z772⟩,⟨Z1833,(R (R Z5727 u29 29) u93 93),Z1833,Z1833⟩,⟨(R u113 Z2554 113),(R (R Z6706 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3434,(R (R (R Z7768 u64 64) u92 92) u128 128),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3811,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z5167 u78 78),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2054,Z5962,Z2054,Z2054⟩,⟨Z2773,(R (R Z7026 u64 64) u128 128),Z2773,Z2773⟩⟩,⟨⟨Z267,(R Z4216 u32 32),Z267,Z267⟩,⟨(R Z1276 u29 29),(R (R Z5352 u29 29) u93 93),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨(R u107 Z2237 107),(R Z6186 u88 88),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u113 Z2928 113),(R (R Z7320 u16 16) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4906 u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R u30 Z1545 30) u32 32),(R Z5616 u32 32),(R (R u30 Z1545 30) u32 32),(R (R u30 Z1545 30) u32 32)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6478 u88 88),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u109 Z3143 109),(R Z7574 u88 88),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5062 u29 29) u78 78) u93 93),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1873,(R (R Z5744 u29 29) u93 93),Z1873,Z1873⟩,⟨Z2626,(R Z6775 u16 16),Z2626,Z2626⟩,⟨Z3517,(R (R Z7851 u64 64) u128 128),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3863,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u30 Z1104 30),Z5203,(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨(R u72 Z2085 72),Z6022,(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨(R u23 Z2794 23),(R Z7134 u92 92),(R u23 Z2794 23),(R u23 Z2794 23)⟩⟩,⟨⟨(R u23 Z320 23),Z4508,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u30 Z1318 30),(R Z5378 u32 32),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R u107 Z2273 107),(R Z6278 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2983,(R Z7390 u16 16),Z2983,Z2983⟩⟩,⟨⟨Z579,Z4947,Z579,Z579⟩,⟨(R (R (R (R Z1673 u88 88) u92 92) u94 94) u128 128),(R (R Z5660 u29 29) u93 93),(R (R (R (R Z1673 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1673 u88 88) u92 92) u94 94) u128 128)⟩,⟨(R Z2484 u128 128),(R Z6552 u92 92),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R Z3234 u64 64),(R (R Z7633 u88 88) u92 92),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z923,(R Z5085 u78 78),Z923,Z923⟩,⟨(R u109 Z1918 109),(R (R Z5762 u32 32) u106 106),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2666,(R Z6823 u88 88),Z2666,Z2666⟩,Z3602⟩⟩,⟨⟨⟨(R u72 Z172 72),(R Z4052 u78 78),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R (R Z1142 u88 88) u94 94),(R (R Z5260 u29 29) u93 93),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6078,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2837 u87 87),(R Z7203 u88 88),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u72 Z397 72),(R (R Z4549 u29 29) u93 93),(R u72 Z397 72),(R u72 Z397 72)⟩,⟨Z1362,(R (R Z5432 u29 29) u93 93),Z1362,Z1362⟩,⟨(R u45 Z2312 45),Z6336,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u107 Z3028 107),(R Z7428 u88 88),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u45 Z622 45),Z4999,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1769,(R (R (R Z5708 u29 29) u32 32) u93 93),Z1769,Z1769⟩,⟨(R u113 Z2517 113),Z6661,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3325,(R Z7675 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R Z985 u87 87),(R Z5125 u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1979,(R Z5779 u32 32),Z1979,Z1979⟩,⟨(R u49 Z2682 49),Z6904,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3758,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1006,(R (R Z5148 u32 32) u78 78),Z1006,Z1006⟩,⟨Z2034,Z5843,Z2034,Z2034⟩,⟨Z2750,(R (R Z6972 u88 88) u92 92),Z2750,Z2750⟩⟩,⟨⟨(R u1 Z207 1),(R Z4156 u78 78),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u23 Z1164 23),Z5293,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u43 Z2224 43),Z6140,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2869,(R (R Z7291 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨Z478,Z4604,Z478,Z478⟩,⟨Z1427,(R (R Z5604 u29 29) u93 93),Z1427,Z1427⟩,⟨(R u45 Z2333 45),Z6424,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R (R Z3100 u92 92) u128 128),(R (R (R Z7511 u64 64) u88 88) u128 128),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z776,(R Z5020 u32 32),Z776,Z776⟩,⟨Z1841,(R (R (R Z5732 u29 29) u93 93) u106 106),Z1841,Z1841⟩,⟨(R u113 Z2558 113),Z6714,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3454,Z7820,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3823,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1090 u87 87) u93 93),(R (R Z5180 u78 78) u106 106),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z2061,Z5976,Z2061,Z2061⟩,⟨Z2777,(R (R Z7033 u64 64) u128 128),Z2777,Z2777⟩⟩,⟨⟨(R u72 Z276 72),Z4318,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1290,(R (R Z5364 u29 29) u93 93),Z1290,Z1290⟩,⟨(R u107 Z2241 107),Z6214,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2949,(R (R (R (R Z7342 u16 16) u64 64) u88 88) u128 128),Z2949,Z2949⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4915 u78 78) u106 106),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1591,Z5636,Z1591,Z1591⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6486 u88 88),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u30 Z3176 30),(R (R (R Z7596 u64 64) u92 92) u128 128),(R u30 Z3176 30),(R u30 Z3176 30)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5067 u78 78) u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1882,(R (R Z5748 u29 29) u93 93),Z1882,Z1882⟩,⟨Z2646,Z6788,Z2646,Z2646⟩,Z3548⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3873,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1108,Z5221,Z1108,Z1108⟩,⟨Z2089,Z6032,Z2089,Z2089⟩,⟨(R u23 Z2805 23),(R (R Z7176 u16 16) u88 88),(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨(R u72 Z333 72),(R (R Z4520 u29 29) u93 93),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R u30 Z1324 30),Z5382,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u107 Z2277 107),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z2993 u106 106),(R (R (R Z7397 u16 16) u64 64) u128 128),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨Z589,Z4965,Z589,Z589⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5664 u32 32),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2505 49),(R (R (R Z6566 u64 64) u92 92) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3248,(R (R Z7648 u88 88) u92 92),Z3248,Z3248⟩⟩,⟨⟨Z930,(R Z5093 u78 78),Z930,Z930⟩,⟨(R u109 Z1931 109),(R Z5766 u32 32),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2670,(R Z6840 u92 92),Z2670,Z2670⟩,Z3635⟩⟩,⟨⟨⟨Z177,(R (R Z4080 u29 29) u93 93),Z177,Z177⟩,⟨(R (R Z1147 u88 88) u94 94),(R (R Z5264 u29 29) u93 93),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2173,Z6092,Z2173,Z2173⟩,⟨Z2841,Z7212,Z2841,Z2841⟩⟩,⟨⟨(R (R u72 Z403 72) u88 88),(R Z4560 u32 32),(R (R u72 Z403 72) u88 88),(R (R u72 Z403 72) u88 88)⟩,⟨Z1385,(R (R (R Z5458 u29 29) u93 93) u106 106),Z1385,Z1385⟩,⟨(R u109 Z2316 109),Z6352,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u107 Z3037 107),Z7442,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u30 Z677 30),(R (R Z5004 u29 29) u93 93),(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R Z1779 u106 106),(R (R (R Z5712 u29 29) u32 32) u93 93),(R Z1779 u106 106),(R Z1779 u106 106)⟩,⟨Z2522,(R (R Z6670 u64 64) u128 128),Z2522,Z2522⟩,⟨Z3351,(R Z7683 u88 88),Z3351,Z3351⟩⟩,⟨⟨Z990,(R Z5129 u78 78),Z990,Z990⟩,⟨Z1988,(R Z5784 u32 32),Z1988,Z1988⟩,⟨(R u49 Z2699 49),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3762,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1018,(R (R Z5152 u32 32) u78 78),Z1018,Z1018⟩,⟨Z2044,(R Z5860 u106 106),Z2044,Z2044⟩,⟨Z2762,(R Z6977 u88 88),Z2762,Z2762⟩⟩,⟨⟨(R u65 Z227 65),(R Z4180 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u23 Z1168 23),Z5304,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u107 Z2228 107),Z6158,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R Z2888 u88 88) u128 128),(R (R Z7297 u16 16) u92 92),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R Z506 u78 78),Z4636,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1436 u32 32),(R Z5608 u32 32),(R Z1436 u32 32),(R Z1436 u32 32)⟩,⟨(R u45 Z2337 45),(R Z6450 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R Z3104 u92 92) u128 128),(R (R Z7556 u64 64) u128 128),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R u72 Z811 72),Z5037,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1850,(R (R Z5736 u29 29) u93 93),Z1850,Z1850⟩,⟨(R u113 Z2603 113),(R (R Z6730 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3464,(R (R Z7831 u64 64) u128 128),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3830,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1095,(R Z5185 u78 78),Z1095,Z1095⟩,⟨Z2077,(R Z5990 u92 92),Z2077,Z2077⟩,⟨Z2781,(R Z7064 u16 16),Z2781,Z2781⟩⟩,⟨⟨(R u72 Z286 72),Z4422,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R Z1306 u93 93),(R (R Z5368 u29 29) u93 93),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u43 Z2245 43),(R (R Z6230 u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2960,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),Z2960,Z2960⟩⟩,⟨⟨(R u107 Z551 107),(R Z4920 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1608,Z5643,Z1608,Z1608⟩,⟨(R Z2457 u16 16),Z6514,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3205 u128 128),(R (R Z7617 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z883,(R Z5076 u78 78),Z883,Z883⟩,⟨Z1887,(R (R Z5752 u29 29) u93 93),Z1887,Z1887⟩,⟨Z2651,Z6801,Z2651,Z2651⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3880,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u30 Z1112 30),Z5242,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R u72 Z2093 72),Z6046,(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨Z2818,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R u72 Z381 72),(R (R (R Z4532 u29 29) u93 93) u106 106),(R u72 Z381 72),(R u72 Z381 72)⟩,⟨Z1342,Z5398,Z1342,Z1342⟩,⟨(R u45 Z2299 45),Z6300,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z2997 u106 106),(R (R Z7410 u64 64) u128 128),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨Z602,Z4984,Z602,Z602⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5668 u32 32),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2509 113),(R (R Z6626 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3260 u128 128),(R Z7663 u88 88),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z934,(R Z5101 u78 78),Z934,Z934⟩,⟨Z1950,(R Z5770 u32 32),Z1950,Z1950⟩,⟨Z2674,Z6858,Z2674,Z2674⟩,Z3653⟩⟩,⟨⟨⟨Z181,Z4092,Z181,Z181⟩,⟨(R u23 Z1152 23),(R Z5268 u32 32),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2178,Z6102,Z2178,Z2178⟩,⟨Z2847,(R Z7227 u88 88),Z2847,Z2847⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4566 u32 32) u106 106),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1403,(R (R Z5463 u29 29) u93 93),Z1403,Z1403⟩,⟨(R u109 Z2321 109),(R Z6362 u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u107 Z3045 107),(R Z7451 u92 92),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z724,(R (R Z5008 u29 29) u93 93),Z724,Z724⟩,⟨Z1784,(R (R (R Z5716 u29 29) u32 32) u93 93),Z1784,Z1784⟩,⟨(R u49 Z2529 49),Z6682,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3373,(R Z7690 u92 92),Z3373,Z3373⟩⟩,⟨⟨Z994,(R Z5133 u78 78),Z994,Z994⟩,⟨Z1993,Z5789,Z1993,Z1993⟩,⟨(R u113 Z2713 113),(R (R Z6945 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3771,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z5158 u78 78),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z2049,(R Z5915 u92 92),Z2049,Z2049⟩,⟨Z2769,(R Z6997 u92 92),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4209 u29 29) u93 93),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1214,(R (R Z5316 u29 29) u93 93),Z1214,Z1214⟩,⟨(R u107 Z2233 107),(R Z6170 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z2892 u88 88) u128 128),(R (R Z7310 u16 16) u92 92),(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R (R Z511 u78 78) u106 106),Z4704,(R (R Z511 u78 78) u106 106),(R (R Z511 u78 78) u106 106)⟩,⟨(R u30 Z1538 30),(R Z5612 u32 32),(R u30 Z1538 30),(R u30 Z1538 30)⟩,⟨(R u109 Z2358 109),(R Z6466 u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u45 Z3119 45),(R Z7570 u88 88),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u72 Z821 72),Z5048,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1859,(R (R (R Z5740 u29 29) u93 93) u106 106),Z1859,Z1859⟩,⟨(R u113 Z2613 113),Z6750,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3491,Z7840,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3858,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1099,(R Z5192 u78 78),Z1099,Z1099⟩,⟨Z2081,Z6014,Z2081,Z2081⟩,⟨Z2785,(R (R Z7106 u64 64) u128 128),Z2785,Z2785⟩⟩,⟨⟨Z300,(R Z4474 u32 32),Z300,Z300⟩,⟨Z1311,(R Z5373 u32 32),Z1311,Z1311⟩,⟨(R u43 Z2249 43),(R (R Z6254 u16 16) u92 92),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2968,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2968,Z2968⟩⟩,⟨⟨(R u107 Z558 107),Z4934,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1621 u93 93),(R (R (R Z5653 u29 29) u32 32) u93 93),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨Z2474,(R (R Z6530 u64 64) u128 128),Z2474,Z2474⟩,⟨(R Z3209 u94 94),(R (R Z7626 u64 64) u128 128),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z908,(R Z5080 u78 78),Z908,Z908⟩,⟨(R u45 Z1892 45),(R Z5756 u32 32),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2662,Z6813,Z2662,Z2662⟩,Z3581⟩⟩,⟨⟨⟨Z139,Z3884,Z139,Z139⟩,⟨Z1127,(R Z5252 u106 106),Z1127,Z1127⟩,⟨Z2102,(R Z6056 u88 88),Z2102,Z2102⟩,⟨Z2830,(R Z7192 u92 92),Z2830,Z2830⟩⟩,⟨⟨(R u72 Z388 72),(R (R Z4540 u29 29) u93 93),(R u72 Z388 72),(R u72 Z388 72)⟩,⟨(R (R Z1355 u92 92) u94 94),Z5408,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u45 Z2307 45),(R Z6312 u92 92),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u43 Z3009 43),Z7419,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z614 u92 92),(R (R Z4991 u29 29) u93 93),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1746,(R Z5693 u106 106),Z1746,Z1746⟩,⟨(R u113 Z2513 113),Z6646,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3317,(R Z7670 u88 88),Z3317,Z3317⟩⟩,⟨⟨Z971,(R Z5119 u78 78),Z971,Z971⟩,⟨Z1962,(R (R Z5775 u32 32) u106 106),Z1962,Z1962⟩,⟨Z2678,(R (R Z6880 u64 64) u128 128),Z2678,Z2678⟩,Z3671⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4116,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u23 Z1156 23),(R Z5272 u32 32),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨(R u43 Z2213 43),Z6114,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2856,(R Z7235 u88 88),Z2856,Z2856⟩⟩,⟨⟨(R u65 Z440 65),(R Z4573 u32 32),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1409 u92 92),Z5591,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2325 109),Z6378,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3067,(R (R Z7485 u64 64) u128 128),Z3067,Z3067⟩⟩,⟨⟨(R Z749 u16 16),(R Z5012 u32 32),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u107 Z1818 107),(R (R Z5721 u29 29) u93 93),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2550 113),Z6692,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3403,(R Z7755 u92 92),Z3403,Z3403⟩⟩,⟨⟨Z998,(R (R (R Z5140 u29 29) u78 78) u93 93),Z998,Z998⟩,⟨Z2006,Z5798,Z2006,Z2006⟩,⟨(R u113 Z2720 113),(R Z6959 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3735,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1003,(R (R (R Z5145 u29 29) u78 78) u93 93),Z1003,Z1003⟩,⟨Z2021,(R Z5825 u106 106),Z2021,Z2021⟩,⟨Z2745,Z6969,Z2745,Z2745⟩⟩,⟨⟨(R u1 Z200 1),(R (R (R Z4148 u29 29) u78 78) u93 93),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u23 Z1161 23),Z5280,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u43 Z2219 43),Z6126,(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R Z2865 u64 64),Z7272,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z472,(R Z4584 u32 32),Z472,Z472⟩,⟨Z1421,(R (R Z5601 u29 29) u93 93),Z1421,Z1421⟩,⟨(R u45 Z2330 45),(R (R Z6400 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3077 u64 64),(R Z7506 u88 88),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z773,(R Z5017 u32 32),Z773,Z773⟩,⟨Z1837,(R (R Z5729 u29 29) u93 93),Z1837,Z1837⟩,⟨(R u113 Z2555 113),(R (R Z6708 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3437,Z7797,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3813,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1042,(R Z5169 u78 78),Z1042,Z1042⟩,⟨Z2055,(R Z5966 u16 16),Z2055,Z2055⟩,⟨Z2774,Z7027,Z2774,Z2774⟩⟩,⟨⟨(R Z268 u8 8),Z4220,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R Z1279 u29 29),(R Z5353 u32 32),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u107 Z2238 107),(R Z6188 u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u113 Z2934 113),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u43 Z525 43),(R Z4908 u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1572,Z5620,Z1572,Z1572⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6480 u88 88),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u109 Z3145 109),(R Z7576 u88 88),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5063 u32 32) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1875,(R (R Z5745 u29 29) u93 93),Z1875,Z1875⟩,⟨Z2628,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2628,Z2628⟩,⟨Z3521,(R (R Z7852 u64 64) u128 128),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3864,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1105,Z5205,Z1105,Z1105⟩,⟨Z2086,(R (R Z6026 u64 64) u128 128),Z2086,Z2086⟩,⟨Z2795,(R (R (R Z7136 u64 64) u92 92) u128 128),Z2795,Z2795⟩⟩,⟨⟨(R u72 Z328 72),(R (R (R Z4513 u29 29) u32 32) u93 93),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u30 Z1319 30),(R Z5379 u32 32),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R u107 Z2274 107),(R Z6280 u16 16),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2985,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2985,Z2985⟩⟩,⟨⟨(R Z586 u16 16),Z4951,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R Z5661 u29 29) u93 93),(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,⟨(R Z2485 u128 128),(R Z6554 u92 92),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨(R Z3235 u64 64),(R (R Z7644 u88 88) u92 92),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z924,(R Z5086 u78 78),Z924,Z924⟩,⟨(R u109 Z1924 109),(R Z5763 u32 32),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2667,(R Z6824 u88 88),Z2667,Z2667⟩,Z3603⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4070,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R (R Z1143 u88 88) u94 94),(R (R Z5261 u29 29) u93 93),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6082,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2838 u87 87),(R Z7205 u92 92),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),(R (R Z4551 u29 29) u93 93),(R (R u72 Z400 72) u88 88),(R (R u72 Z400 72) u88 88)⟩,⟨Z1364,(R (R Z5443 u29 29) u93 93),Z1364,Z1364⟩,⟨(R u109 Z2313 109),Z6338,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u107 Z3031 107),(R Z7429 u88 88),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u109 Z657 109),Z5001,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1770,(R (R (R Z5709 u29 29) u32 32) u93 93),Z1770,Z1770⟩,⟨(R u113 Z2518 113),Z6662,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3328,(R (R (R Z7677 u64 64) u88 88) u128 128),Z3328,Z3328⟩⟩,⟨⟨Z986,(R Z5126 u78 78),Z986,Z986⟩,⟨Z1981,(R Z5781 u32 32),Z1981,Z1981⟩,⟨(R u49 Z2688 49),(R Z6905 u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3759,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1007,(R (R Z5149 u32 32) u78 78),Z1007,Z1007⟩,⟨Z2038,Z5846,Z2038,Z2038⟩,⟨Z2754,(R Z6974 u88 88),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4166 u78 78) u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u23 Z1165 23),(R Z5300 u106 106),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R u43 Z2225 43),Z6148,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2872,(R (R Z7292 u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨Z483,Z4616,Z483,Z483⟩,⟨Z1428,(R (R Z5605 u29 29) u93 93),Z1428,Z1428⟩,⟨(R u45 Z2334 45),Z6440,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z7523 u92 92),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R u72 Z808 72),Z5024,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1843,(R (R Z5733 u29 29) u93 93),Z1843,Z1843⟩,⟨Z2575,Z6717,Z2575,Z2575⟩,⟨Z3460,Z7821,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3826,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1091 u87 87),(R (R Z5181 u78 78) u106 106),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2063,Z5980,Z2063,Z2063⟩,⟨Z2778,(R (R Z7036 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨(R u72 Z277 72),(R (R Z4328 u29 29) u93 93),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R Z1302 u93 93),(R (R Z5365 u29 29) u93 93),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨Z2242,Z6218,Z2242,Z2242⟩,⟨Z2952,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2952,Z2952⟩⟩,⟨⟨(R u107 Z545 107),(R Z4916 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u23 Z1592 23),(R Z5638 u106 106),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R Z6490 u64 64) u88 88) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3179 u64 64),Z7608,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5070 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1884,(R (R Z5749 u29 29) u93 93),Z1884,Z1884⟩,⟨Z2647,(R (R Z6792 u64 64) u128 128),Z2647,Z2647⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3874,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u30 Z1109 30),(R (R Z5236 u29 29) u93 93),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R u72 Z2090 72),Z6034,(R u72 Z2090 72),(R u72 Z2090 72)⟩,⟨(R u23 Z2807 23),(R (R Z7178 u16 16) u92 92),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R u72 Z335 72),(R (R Z4524 u29 29) u93 93),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u30 Z1325 30),Z5385,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u107 Z2278 107),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z2994,(R Z7399 u88 88),Z2994,Z2994⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4980 u29 29) u93 93),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5665 u32 32),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2506 113),(R (R (R Z6568 u64 64) u92 92) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3252,(R (R Z7649 u88 88) u92 92),Z3252,Z3252⟩⟩,⟨⟨Z931,(R Z5094 u78 78),Z931,Z931⟩,⟨Z1939,(R Z5767 u32 32),Z1939,Z1939⟩,⟨Z2671,(R Z6843 u92 92),Z2671,Z2671⟩,Z3639⟩⟩,⟨⟨⟨(R u72 Z178 72),(R Z4082 u32 32),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u23 Z1149 23),(R (R Z5265 u29 29) u93 93),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2175,Z6094,Z2175,Z2175⟩,⟨Z2843,(R Z7215 u88 88),Z2843,Z2843⟩⟩,⟨⟨(R (R u72 Z404 72) u88 88),(R Z4561 u32 32),(R (R u72 Z404 72) u88 88),(R (R u72 Z404 72) u88 88)⟩,⟨Z1397,(R (R Z5459 u29 29) u93 93),Z1397,Z1397⟩,⟨(R u109 Z2317 109),(R Z6354 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u107 Z3041 107),(R (R Z7443 u64 64) u128 128),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u30 Z679 30),(R (R Z5005 u29 29) u93 93),(R u30 Z679 30),(R u30 Z679 30)⟩,⟨Z1780,(R (R (R Z5713 u29 29) u32 32) u93 93),Z1780,Z1780⟩,⟨(R u49 Z2523 49),Z6674,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3357,(R (R (R Z7684 u64 64) u88 88) u128 128),Z3357,Z3357⟩⟩,⟨⟨Z991,(R Z5130 u78 78),Z991,Z991⟩,⟨Z1990,(R Z5785 u32 32),Z1990,Z1990⟩,⟨(R u49 Z2700 49),Z6933,(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3763,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1019,(R (R Z5153 u32 32) u78 78),Z1019,Z1019⟩,⟨Z2046,Z5866,Z2046,Z2046⟩,⟨Z2763,(R Z6978 u88 88),Z2763,Z2763⟩⟩,⟨⟨(R u65 Z231 65),(R Z4182 u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u23 Z1202 23),Z5305,(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨(R u107 Z2229 107),Z6160,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z2889 u88 88),(R Z7302 u16 16),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),(R Z4676 u106 106),(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨(R Z1438 u32 32),(R Z5609 u32 32),(R Z1438 u32 32),(R Z1438 u32 32)⟩,⟨(R u45 Z2338 45),(R (R Z6454 u88 88) u92 92),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3105,Z7561,Z3105,Z3105⟩⟩,⟨⟨(R u72 Z812 72),(R Z5042 u106 106),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1853,(R (R Z5737 u29 29) u93 93),Z1853,Z1853⟩,⟨(R u113 Z2604 113),Z6734,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3465,(R (R Z7832 u64 64) u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3831,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1096,(R Z5186 u78 78),Z1096,Z1096⟩,⟨Z2078,(R Z5992 u92 92),Z2078,Z2078⟩,⟨Z2782,(R Z7083 u88 88),Z2782,Z2782⟩⟩,⟨⟨(R u72 Z289 72),(R (R Z4426 u29 29) u93 93),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1307,(R (R Z5370 u29 29) u93 93),Z1307,Z1307⟩,⟨(R u43 Z2246 43),(R Z6240 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2962,(R Z7374 u16 16),Z2962,Z2962⟩⟩,⟨⟨(R u107 Z554 107),Z4924,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1617,Z5644,Z1617,Z1617⟩,⟨(R (R Z2458 u16 16) u64 64),Z6518,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R (R Z3206 u94 94) u128 128),Z7618,(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨Z904,(R (R (R Z5077 u29 29) u78 78) u93 93),Z904,Z904⟩,⟨Z1888,(R Z5753 u32 32),Z1888,Z1888⟩,⟨Z2659,(R Z6806 u88 88),Z2659,Z2659⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3881,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u30 Z1113 30),Z5246,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R u72 Z2094 72),Z6048,(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨Z2819,Z7189,Z2819,Z2819⟩⟩,⟨⟨(R u72 Z383 72),(R (R Z4536 u29 29) u93 93),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1343,Z5400,Z1343,Z1343⟩,⟨(R u45 Z2300 45),(R Z6302 u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z2998 u106 106),(R Z7411 u88 88),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨Z606,Z4986,Z606,Z606⟩,⟨Z1731,(R Z5669 u32 32),Z1731,Z1731⟩,⟨(R u113 Z2510 113),Z6638,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3261 u128 128),(R Z7667 u88 88),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z936,(R (R (R Z5116 u29 29) u78 78) u93 93),Z936,Z936⟩,⟨Z1955,(R Z5772 u32 32),Z1955,Z1955⟩,⟨Z2675,Z6863,Z2675,Z2675⟩,Z3654⟩⟩,⟨⟨⟨Z182,(R Z4100 u106 106),Z182,Z182⟩,⟨(R u23 Z1153 23),(R Z5269 u32 32),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2179,(R Z6108 u16 16),Z2179,Z2179⟩,⟨Z2850,(R (R Z7228 u88 88) u92 92),Z2850,Z2850⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4568 u32 32) u106 106),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1404,Z5502,Z1404,Z1404⟩,⟨(R u109 Z2322 109),(R Z6364 u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3047,(R (R (R Z7452 u64 64) u92 92) u128 128),Z3047,Z3047⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z5009 u29 29) u93 93),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u43 Z1789 43),(R (R Z5718 u29 29) u93 93),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2530 49),(R (R Z6686 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3375,(R (R (R Z7696 u64 64) u92 92) u128 128),Z3375,Z3375⟩⟩,⟨⟨Z995,(R Z5136 u78 78),Z995,Z995⟩,⟨Z1994,Z5791,Z1994,Z1994⟩,⟨(R u113 Z2714 113),Z6946,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3773,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R Z5159 u78 78) u106 106),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z2050,Z5954,Z2050,Z2050⟩,⟨Z2770,(R (R (R Z7000 u64 64) u92 92) u128 128),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4210 u29 29) u93 93),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1227 u8 8) u32 32),(R (R Z5341 u29 29) u93 93),(R (R Z1227 u8 8) u32 32),(R (R Z1227 u8 8) u32 32)⟩,⟨(R u107 Z2234 107),Z6174,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u49 Z2902 49),(R Z7312 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z512,Z4708,Z512,Z512⟩,⟨(R u30 Z1539 30),(R Z5613 u32 32),(R u30 Z1539 30),(R u30 Z1539 30)⟩,⟨(R u109 Z2363 109),(R Z6470 u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u109 Z3134 109),(R Z7571 u88 88),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z822,Z5050,Z822,Z822⟩,⟨Z1861,(R (R (R Z5741 u29 29) u93 93) u106 106),Z1861,Z1861⟩,⟨(R u113 Z2614 113),(R Z6754 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3493,(R (R Z7841 u64 64) u128 128),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3859,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u30 Z1100 30),(R (R Z5197 u29 29) u93 93),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨(R u72 Z2082 72),Z6016,(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2786,(R (R Z7108 u88 88) u92 92),Z2786,Z2786⟩⟩,⟨⟨(R u23 Z314 23),(R Z4476 u32 32),(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R u30 Z1312 30),(R Z5375 u32 32),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u43 Z2250 43),(R Z6264 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2973,(R Z7383 u16 16),Z2973,Z2973⟩⟩,⟨⟨Z559,Z4936,Z559,Z559⟩,⟨(R (R Z1622 u87 87) u93 93),(R (R (R Z5657 u29 29) u93 93) u106 106),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨Z2479,(R Z6542 u92 92),Z2479,Z2479⟩,⟨(R (R Z3210 u94 94) u128 128),(R (R Z7629 u64 64) u128 128),(R (R Z3210 u94 94) u128 128),(R (R Z3210 u94 94) u128 128)⟩⟩,⟨⟨Z920,(R (R Z5082 u78 78) u106 106),Z920,Z920⟩,⟨(R u45 Z1904 45),(R Z5757 u32 32),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2663,(R (R Z6817 u64 64) u128 128),Z2663,Z2663⟩,Z3583⟩⟩,⟨⟨⟨Z141,Z3885,Z141,Z141⟩,⟨Z1128,Z5253,Z1128,Z1128⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6062 u92 92),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2834,Z7198,Z2834,Z2834⟩⟩,⟨⟨(R u72 Z390 72),(R (R Z4544 u29 29) u93 93),(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R (R Z1356 u92 92) u94 94),Z5409,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u45 Z2309 45),Z6330,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u43 Z3011 43),(R (R Z7422 u64 64) u128 128),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R Z615 u92 92),(R Z4992 u32 32),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1754,Z5700,Z1754,Z1754⟩,⟨(R u113 Z2514 113),(R (R Z6650 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3321,(R (R (R Z7672 u64 64) u88 88) u128 128),Z3321,Z3321⟩⟩,⟨⟨Z972,(R (R Z5121 u78 78) u106 106),Z972,Z972⟩,⟨Z1964,(R (R Z5776 u32 32) u106 106),Z1964,Z1964⟩,⟨Z2679,Z6887,Z2679,Z2679⟩,Z3672⟩⟩,⟨⟨⟨Z187,Z4120,Z187,Z187⟩,⟨(R u23 Z1157 23),(R Z5273 u32 32),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨(R u43 Z2214 43),Z6116,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2859,Z7246,Z2859,Z2859⟩⟩,⟨⟨Z455,(R Z4575 u32 32),Z455,Z455⟩,⟨(R Z1410 u92 92),Z5593,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2326 109),Z6382,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3073 u64 64),(R Z7489 u88 88),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z750,(R Z5013 u32 32),Z750,Z750⟩,⟨(R u107 Z1819 107),(R (R Z5723 u29 29) u93 93),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2551 113),Z6694,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3412,(R Z7759 u92 92),Z3412,Z3412⟩⟩,⟨⟨Z999,(R (R (R Z5141 u29 29) u78 78) u93 93),Z999,Z999⟩,⟨Z2008,Z5807,Z2008,Z2008⟩,⟨(R u113 Z2725 113),Z6963,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3737,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1004,(R (R (R Z5146 u29 29) u78 78) u93 93),Z1004,Z1004⟩,⟨Z2022,(R Z5826 u106 106),Z2022,Z2022⟩,⟨Z2748,(R (R Z6970 u64 64) u128 128),Z2748,Z2748⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4150 u32 32) u78 78),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u23 Z1162 23),Z5287,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u43 Z2222 43),(R Z6130 u92 92),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2866 u64 64),Z7279,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z475,(R Z4586 u32 32),Z475,Z475⟩,⟨Z1422,(R (R (R Z5602 u29 29) u93 93) u106 106),Z1422,Z1422⟩,⟨(R u45 Z2331 45),(R Z6404 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3078 u64 64),(R Z7507 u88 88),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z774,(R Z5018 u32 32),Z774,Z774⟩,⟨Z1838,(R (R Z5730 u29 29) u93 93),Z1838,Z1838⟩,⟨(R u113 Z2556 113),(R (R Z6710 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3439,Z7798,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3816,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1067 u29 29),(R Z5171 u78 78),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z2057,Z5972,Z2057,Z2057⟩,⟨Z2775,(R (R Z7030 u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨(R Z270 u8 8),Z4236,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1283,Z5358,Z1283,Z1283⟩,⟨(R u107 Z2239 107),(R Z6194 u92 92),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2942,(R (R (R Z7333 u16 16) u88 88) u92 92),Z2942,Z2942⟩⟩,⟨⟨(R u43 Z530 43),(R (R (R Z4910 u29 29) u78 78) u93 93),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u23 Z1589 23),Z5627,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6482 u88 88),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3158,(R (R (R Z7577 u64 64) u88 88) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5064 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1876,(R (R Z5746 u29 29) u93 93),Z1876,Z1876⟩,⟨Z2634,Z6779,Z2634,Z2634⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3866,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u30 Z1106 30),Z5207,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z2087,(R (R Z6028 u64 64) u128 128),Z2087,Z2087⟩,⟨(R u23 Z2796 23),Z7146,(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R u72 Z330 72),(R (R (R Z4514 u29 29) u32 32) u93 93),(R u72 Z330 72),(R u72 Z330 72)⟩,⟨(R u30 Z1320 30),(R Z5380 u32 32),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨(R u107 Z2275 107),(R Z6284 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z2987,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2987,Z2987⟩⟩,⟨⟨(R Z587 u16 16),Z4954,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R (R (R Z1677 u88 88) u92 92) u94 94) u128 128),(R (R Z5662 u29 29) u93 93),(R (R (R (R Z1677 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1677 u88 88) u92 92) u94 94) u128 128)⟩,⟨(R Z2486 u128 128),(R Z6558 u92 92),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨(R Z3236 u64 64),(R (R Z7646 u88 88) u92 92),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z926,(R Z5087 u78 78),Z926,Z926⟩,⟨(R u109 Z1925 109),(R Z5764 u32 32),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2668,(R Z6825 u88 88),Z2668,Z2668⟩,Z3613⟩⟩,⟨⟨⟨(R u72 Z174 72),(R (R Z4077 u29 29) u93 93),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R (R Z1145 u88 88) u94 94),(R (R (R Z5262 u29 29) u93 93) u106 106),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2170,Z6086,Z2170,Z2170⟩,⟨(R Z2839 u87 87),Z7208,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u72 Z401 72),(R (R Z4552 u29 29) u93 93),(R u72 Z401 72),(R u72 Z401 72)⟩,⟨Z1383,(R (R (R Z5454 u29 29) u32 32) u93 93),Z1383,Z1383⟩,⟨(R u109 Z2314 109),(R (R Z6346 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u107 Z3033 107),(R Z7430 u88 88),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u109 Z659 109),(R (R (R Z5002 u29 29) u32 32) u93 93),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1773,(R (R (R Z5710 u29 29) u32 32) u93 93),Z1773,Z1773⟩,⟨(R u113 Z2519 113),Z6664,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3337,(R Z7678 u88 88),Z3337,Z3337⟩⟩,⟨⟨(R Z988 u87 87),(R (R (R Z5127 u29 29) u78 78) u93 93),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1982,(R Z5782 u32 32),Z1982,Z1982⟩,⟨(R u49 Z2692 49),Z6911,(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3760,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1008,(R (R Z5150 u32 32) u78 78),Z1008,Z1008⟩,⟨Z2041,(R Z5854 u106 106),Z2041,Z2041⟩,⟨Z2757,(R Z6975 u88 88),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4168 u78 78) u106 106),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u23 Z1166 23),(R Z5301 u106 106),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u107 Z2226 107),Z6150,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2878,(R Z7293 u16 16),Z2878,Z2878⟩⟩,⟨⟨Z488,Z4620,Z488,Z488⟩,⟨Z1429,(R (R Z5606 u29 29) u93 93),Z1429,Z1429⟩,⟨(R u45 Z2335 45),(R (R Z6446 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3102 u92 92),(R Z7526 u92 92),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z809,Z5031,Z809,Z809⟩,⟨Z1847,(R (R Z5734 u29 29) u93 93),Z1847,Z1847⟩,⟨(R u49 Z2576 49),(R Z6719 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3462,(R (R Z7822 u64 64) u128 128),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3828,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1093 u93 93),(R (R Z5182 u78 78) u106 106),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2066,(R Z5982 u88 88),Z2066,Z2066⟩,⟨Z2779,(R Z7041 u88 88),Z2779,Z2779⟩⟩,⟨⟨Z283,Z4340,Z283,Z283⟩,⟨Z1304,(R (R Z5366 u29 29) u93 93),Z1304,Z1304⟩,⟨(R u43 Z2243 43),Z6222,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2958,(R (R Z7357 u16 16) u92 92),Z2958,Z2958⟩⟩,⟨⟨(R u107 Z547 107),(R Z4918 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1604,(R Z5640 u106 106),Z1604,Z1604⟩,⟨Z2435,(R (R (R Z6492 u64 64) u88 88) u128 128),Z2435,Z2435⟩,⟨Z3189,Z7612,Z3189,Z3189⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5071 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1885,(R (R Z5750 u29 29) u93 93),Z1885,Z1885⟩,⟨Z2648,(R Z6794 u88 88),Z2648,Z2648⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3875,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u30 Z1110 30),(R Z5237 u32 32),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u72 Z2091 72),(R Z6040 u16 16),(R u72 Z2091 72),(R u72 Z2091 72)⟩,⟨Z2815,(R Z7183 u16 16),Z2815,Z2815⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4528 u29 29) u93 93),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u30 Z1326 30),Z5392,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R Z2294 u106 106),Z6294,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R Z2995 u106 106),(R Z7401 u92 92),(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4981 u32 32),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5666 u32 32) u106 106),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2507 113),Z6616,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3255,(R (R (R (R Z7651 u64 64) u88 88) u92 92) u128 128),Z3255,Z3255⟩⟩,⟨⟨Z932,(R (R Z5096 u78 78) u106 106),Z932,Z932⟩,⟨Z1943,(R (R Z5768 u32 32) u106 106),Z1943,Z1943⟩,⟨Z2672,(R (R (R Z6847 u64 64) u92 92) u128 128),Z2672,Z2672⟩,Z3641⟩⟩,⟨⟨⟨(R u72 Z179 72),(R Z4084 u32 32),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u23 Z1150 23),(R (R Z5266 u29 29) u93 93),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2176,(R (R Z6098 u64 64) u128 128),Z2176,Z2176⟩,⟨Z2844,Z7221,Z2844,Z2844⟩⟩,⟨⟨(R (R u72 Z405 72) u88 88),(R Z4562 u32 32),(R (R u72 Z405 72) u88 88),(R (R u72 Z405 72) u88 88)⟩,⟨Z1398,(R (R Z5460 u29 29) u93 93),Z1398,Z1398⟩,⟨(R u109 Z2319 109),(R Z6356 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u107 Z3042 107),(R Z7448 u92 92),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u30 Z688 30),(R (R (R Z5006 u29 29) u93 93) u106 106),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R Z1781 u106 106),(R (R (R Z5714 u29 29) u32 32) u93 93),(R Z1781 u106 106),(R Z1781 u106 106)⟩,⟨(R u49 Z2526 49),Z6676,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3359,(R (R (R Z7686 u64 64) u88 88) u128 128),Z3359,Z3359⟩⟩,⟨⟨Z992,(R Z5131 u78 78),Z992,Z992⟩,⟨Z1991,(R Z5786 u32 32),Z1991,Z1991⟩,⟨(R u113 Z2708 113),(R Z6934 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3764,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1025,(R (R Z5155 u32 32) u78 78),Z1025,Z1025⟩,⟨Z2047,Z5869,Z2047,Z2047⟩,⟨Z2764,(R Z6980 u88 88),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z232 65),(R Z4184 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u23 Z1205 23),Z5306,(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨(R u107 Z2230 107),(R (R Z6166 u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z2890 u88 88) u128 128),(R Z7303 u16 16),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R (R Z508 u78 78) u106 106),Z4696,(R (R Z508 u78 78) u106 106),(R (R Z508 u78 78) u106 106)⟩,⟨(R u30 Z1536 30),(R Z5610 u32 32),(R u30 Z1536 30),(R u30 Z1536 30)⟩,⟨(R u45 Z2339 45),(R (R Z6456 u88 88) u92 92),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u45 Z3108 45),(R Z7567 u88 88),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z813,(R Z5044 u106 106),Z813,Z813⟩,⟨Z1856,(R (R (R Z5738 u29 29) u93 93) u106 106),Z1856,Z1856⟩,⟨(R u113 Z2605 113),(R Z6736 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3467,(R (R Z7836 u64 64) u128 128),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3845,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u30 Z1097 30),(R Z5190 u78 78),(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨(R u72 Z2079 72),Z6002,(R u72 Z2079 72),(R u72 Z2079 72)⟩,⟨Z2783,(R Z7085 u92 92),Z2783,Z2783⟩⟩,⟨⟨Z292,Z4458,Z292,Z292⟩,⟨(R u30 Z1308 30),(R (R Z5371 u29 29) u93 93),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨(R u43 Z2247 43),(R Z6244 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2963,(R Z7377 u16 16),Z2963,Z2963⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4926 u29 29) u93 93),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1619 u87 87) u93 93),Z5645,(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6522,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R (R Z3207 u94 94) u128 128),(R (R Z7622 u64 64) u128 128),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨Z905,(R (R Z5078 u32 32) u78 78),Z905,Z905⟩,⟨Z1889,(R Z5754 u32 32),Z1889,Z1889⟩,⟨Z2660,Z6811,Z2660,Z2660⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3882,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1114,(R (R Z5247 u29 29) u93 93),Z1114,Z1114⟩,⟨(R u72 Z2095 72),Z6052,(R u72 Z2095 72),(R u72 Z2095 72)⟩,⟨Z2821,(R Z7190 u88 88),Z2821,Z2821⟩⟩,⟨⟨(R u72 Z384 72),(R (R Z4537 u29 29) u93 93),(R u72 Z384 72),(R u72 Z384 72)⟩,⟨Z1353,Z5402,Z1353,Z1353⟩,⟨(R u45 Z2301 45),(R Z6304 u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2999,(R Z7413 u92 92),Z2999,Z2999⟩⟩,⟨⟨(R Z612 u92 92),Z4988,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1742,(R Z5671 u32 32),Z1742,Z1742⟩,⟨(R u113 Z2511 113),Z6640,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3262 u128 128),(R Z7668 u88 88),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R u23 Z941 23),(R (R Z5117 u32 32) u78 78),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1956,(R Z5773 u32 32),Z1956,Z1956⟩,⟨Z2676,Z6865,Z2676,Z2676⟩,Z3656⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4104,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u23 Z1154 23),(R Z5270 u32 32),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u43 Z2211 43),Z6110,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z2852,(R Z7232 u88 88),Z2852,Z2852⟩⟩,⟨⟨Z429,(R Z4570 u32 32),Z429,Z429⟩,⟨(R Z1407 u92 92),(R (R Z5587 u29 29) u93 93),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2323 109),Z6372,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3052,Z7475,Z3052,Z3052⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z5010 u29 29) u93 93),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u43 Z1792 43),(R (R (R Z5719 u29 29) u93 93) u106 106),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2532 49),(R (R Z6688 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3378,(R (R (R Z7753 u64 64) u92 92) u128 128),Z3378,Z3378⟩⟩,⟨⟨Z996,(R (R (R (R Z5138 u29 29) u32 32) u78 78) u93 93),Z996,Z996⟩,⟨Z1995,Z5792,Z1995,Z1995⟩,⟨(R u113 Z2718 113),(R Z6947 u88 88),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3794,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1038 u88 88),(R Z5162 u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2051,Z5956,Z2051,Z2051⟩,⟨Z2771,Z7018,Z2771,Z2771⟩⟩,⟨⟨Z244,(R (R Z4212 u29 29) u93 93),Z244,Z244⟩,⟨Z1254,(R Z5342 u32 32),Z1254,Z1254⟩,⟨(R u107 Z2235 107),Z6178,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u49 Z2911 49),(R Z7315 u16 16),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4904 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R u30 (R Z1540 u29 29) 30) u32 32),(R Z5614 u32 32),(R (R u30 (R Z1540 u29 29) 30) u32 32),(R (R u30 (R Z1540 u29 29) 30) u32 32)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6472 u88 88),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u109 Z3137 109),(R Z7572 u88 88),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u72 Z823 72),Z5054,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1862,(R (R (R Z5742 u29 29) u93 93) u106 106),Z1862,Z1862⟩,⟨(R u113 Z2616 113),(R (R Z6767 u16 16) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3495,(R (R Z7842 u64 64) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3860,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1102,(R Z5198 u32 32),Z1102,Z1102⟩,⟨Z2083,Z6018,Z2083,Z2083⟩,⟨Z2787,(R Z7112 u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u23 Z317 23),Z4496,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R u30 Z1313 30),(R (R Z5376 u32 32) u106 106),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R u43 Z2251 43),(R Z6266 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2976,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨Z565,(R (R Z4941 u29 29) u93 93),Z565,Z565⟩,⟨(R (R Z1624 u87 87) u93 93),(R (R Z5658 u29 29) u93 93),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R Z2482 u128 128),(R Z6546 u92 92),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3211,(R (R Z7631 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨Z921,(R Z5083 u78 78),Z921,Z921⟩,⟨(R u45 Z1905 45),(R Z5760 u32 32),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2664,(R (R Z6819 u88 88) u92 92),Z2664,Z2664⟩,Z3598⟩⟩,⟨⟨⟨Z161,Z3886,Z161,Z161⟩,⟨Z1131,(R (R (R Z5258 u29 29) u32 32) u93 93),Z1131,Z1131⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6072,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z2835 u87 87),Z7200,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u72 Z392 72),(R (R Z4546 u29 29) u93 93),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R (R Z1359 u92 92) u94 94),Z5411,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u45 Z2310 45),Z6332,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u43 Z3016 43),(R (R Z7424 u88 88) u92 92),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R Z616 u92 92),Z4994,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1755,Z5701,Z1755,Z1755⟩,⟨(R u113 Z2515 113),Z6658,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3322,(R Z7673 u88 88),Z3322,Z3322⟩⟩,⟨⟨(R Z983 u87 87),(R Z5122 u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1965,(R (R Z5777 u32 32) u106 106),Z1965,Z1965⟩,⟨Z2680,Z6898,Z2680,Z2680⟩,Z3675⟩⟩,⟨⟨⟨Z191,(R Z4124 u78 78),Z191,Z191⟩,⟨(R u23 Z1158 23),(R Z5274 u32 32),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u43 Z2216 43),Z6120,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z2861 u64 64),(R (R Z7247 u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z459,(R Z4576 u32 32),Z459,Z459⟩,⟨(R Z1411 u92 92),(R (R (R Z5598 u29 29) u32 32) u93 93),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2327 109),Z6386,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3074 u64 64),(R (R Z7500 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z756,(R Z5014 u32 32),Z756,Z756⟩,⟨(R u107 Z1827 107),(R (R Z5724 u29 29) u93 93),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2552 113),(R (R Z6698 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3432,(R (R (R Z7762 u64 64) u92 92) u128 128),Z3432,Z3432⟩⟩,⟨⟨Z1000,(R (R (R (R Z5142 u29 29) u78 78) u93 93) u106 106),Z1000,Z1000⟩,⟨Z2017,Z5810,Z2017,Z2017⟩,⟨(R u113 Z2726 113),Z6964,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3722⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29661 ok29661)
