import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s25960 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 12080021539) (lf 90119) (lf 90119)) (node (lf 31338833158153) (lf 138552290541646) (lf 31338833158153) (lf 31338833158153)) (lf 8707800064226900869260) (lf 62129856946257)) (node (node (lf 900812294652502148) (lf 927836091439497240) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 62126769446953) (lf 1153049057083326472) (lf 62126769446953) (lf 62126769446953)) (lf 679959) (lf 2056315)) (node (node (lf 46732801155093) (lf 7822176178857304195102) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737953542185) (lf 140747420975124) (lf 35737953542185) (lf 35737953542185)) (lf 17248690337) (lf 3375377)) (node (node (lf 837756402512576650) (lf 113261777895476) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 112713432342661) (lf 1153022671488221232) (lf 112713432342661) (lf 112713432342661)) (lf 7449976939) (lf 3408207))) (node (node (node (lf 7158066364012550996100) (lf 954873085252239432) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128105521160329) (lf 140746884276236) (lf 128105521160329) (lf 128105521160329)) (lf 936862535504150670) (lf 132507057856721)) (node (node (lf 112711552835723) (lf 7822284261949826400280) (lf 112711552835723) (lf 112711552835723)) (node (lf 12550840499) (lf 17181016076) (lf 12550840499) (lf 12550840499)) (lf 1777753) (lf 2072701)) (node (node (lf 954862087250813060) (lf 7822347315643144585246) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1531963) (lf 96767761170480) (lf 1531963) (lf 1531963)) (lf 1892515) (lf 3408159)) (node (node (lf 87971601760398) (lf 116560715481146) (lf 87971601760398) (lf 87971601760398)) (node (lf 15503843527) (lf 12348538936) (lf 15503843527) (lf 15503843527)) (lf 62129722712141) (lf 3195235))) (node (node (node (lf 7231862348606289805445) (lf 16107462768) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15772115115) (lf 78074452492296) (lf 15772115115) (lf 15772115115)) (lf 132505178595533) (lf 16846348531)) (node (node (lf 13892837519) (lf 756691601501437980) (lf 13892837519) (lf 13892837519)) (node (lf 64324987412501) (lf 134149948997646) (lf 64324987412501) (lf 64324987412501)) (lf 104576584825608356753915930) (lf 14093884496544902529118)) (node (node (lf 1253401) (lf 7527136365566029725736) (lf 1253401) (lf 1253401)) (node (lf 69823216705567) (lf 107762877497406) (lf 69823216705567) (lf 69823216705567)) (lf 16443613413) (lf 3162419)) (node (node (lf 10773348927599102173218) (lf 9298086860234290741312) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 128107668906181) (lf 17181474884) (lf 128107668906181) (lf 128107668906181)) (lf 139104127590605) (lf 3252619))) (node (node (node (lf 2751537157) (lf 900803493189877784) (lf 2751537157) (lf 2751537157)) (node (lf 16040468651) (lf 93467615510536) (lf 16040468651) (lf 16040468651)) (lf 1744981) (lf 139104664330421)) (node (node (lf 1225023082331209736) (lf 12482723868) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 134702322458773) (lf 96766955749396) (lf 134702322458773) (lf 134702322458773)) (lf 6241755165) (lf 17249067249)) (node (node (lf 7969822190145161576596) (lf 12483657786) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 140750441808032) (lf 11006361636) (lf 140750441808032) (lf 140750441808032)) (lf 9076870068535266164902) (lf 3506497)) (node (node (lf 15503532199) (lf 138551887888456) (lf 15503532199) (lf 15503532199)) (node (lf 15772278987) (lf 1153052359644790852) (lf 15772278987) (lf 15772278987)) (lf 69826438291535) (lf 3539327)))) (node (node (node (node (lf 1204357) (lf 12482723875) (lf 1204357) (lf 1204357)) (node (lf 57727649128457) (lf 9372026969911710318676) (lf 57727649128457) (lf 57727649128457)) (lf 1695823) (lf 62129722695729)) (node (node (lf 9597722763) (lf 7084360455804573614104) (lf 9597722763) (lf 9597722763)) (node (lf 12953460909) (lf 8781289767206029213708) (lf 12953460909) (lf 12953460909)) (lf 974871) (lf 8523833459)) (node (node (lf 83418980840614172431630340) (lf 11544018974) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1405158271937314856) (lf 1153035863748902932) (lf 1405158271937314856) (lf 1405158271937314856)) (lf 140752254009504) (lf 3490065)) (node (node (lf 1279072873654468620) (lf 139650057355316) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 117111747289221) (lf 130853695766576) (lf 117111747289221) (lf 117111747289221)) (lf 7181262891) (lf 3375445))) (node (node (node (lf 2483134469) (lf 13691543628) (lf 2483134469) (lf 2483134469)) (node (lf 8560118005452542083208) (lf 140751649833016) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1712209) (lf 141303419314353)) (node (node (lf 112161729912970) (lf 7822320290746845429784) (lf 112161729912970) (lf 112161729912970)) (node (lf 133603213615283) (lf 1153051256375050252) (lf 133603213615283) (lf 133603213615283)) (lf 1777877) (lf 1711436586065690716)) (node (node (lf 1677910023) (lf 9298113863140357341214) (lf 1677910023) (lf 1677910023)) (node (lf 11585104749883086422042) (lf 140749300826160) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 1990819) (lf 3522847)) (node (node (lf 12953329823) (lf 138550948364346) (lf 12953329823) (lf 12953329823)) (node (lf 57729796874309) (lf 134152767569976) (lf 57729796874309) (lf 57729796874309)) (lf 13429788193594314408036) (lf 3178861))) (node (node (node (lf 2617368583) (lf 16912769148) (lf 2617368583) (lf 2617368583)) (node (lf 130303739125901) (lf 738678308946083848) (lf 130303739125901) (lf 130303739125901)) (lf 14027432137) (lf 68727329415253)) (node (node (lf 5435940877) (lf 10603446300) (lf 5435940877) (lf 5435940877)) (node (lf 64324987297813) (lf 8781695092272004923406) (lf 64324987297813) (lf 64324987297813)) (lf 1810587) (lf 115457101795695841518534718)) (node (node (lf 10330573028832560988180) (lf 113260972589096) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1441187619047669808) (lf 936856485370658884) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 16443547813) (lf 3178809)) (node (node (lf 125905692598437) (lf 138551351017536) (lf 125905692598437) (lf 125905692598437)) (node (lf 8560262142083443769540) (lf 134154378182736) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 9298240007368016167116) (lf 3375485))) (node (node (node (lf 4899282953) (lf 10200776728) (lf 4899282953) (lf 4899282953)) (node (lf 11476983951) (lf 8560081958509419560968) (lf 11476983951) (lf 11476983951)) (lf 102762974726248130400632852) (lf 1135041812513849524)) (node (node (lf 10403094675) (lf 12885426204) (lf 10403094675) (lf 10403094675)) (node (lf 1098979476296204436) (lf 97866467393556) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 2072797) (lf 141304224686273)) (node (node (lf 2080612379) (lf 1080976072298594380) (lf 2080612379) (lf 2080612379)) (node (lf 565315) (lf 8560226089090658467876) (lf 565315) (lf 565315)) (lf 132506789404873) (lf 3260741)) (node (node (lf 1892519) (lf 9298086866831360507980) (lf 1892519) (lf 1892519)) (lf 44535388921925) (lf 16175194343) (lf 102265520603164)))) (node (node (node (node (lf 1204359) (lf 900825489529700416) (lf 1204359) (lf 1204359)) (node (lf 128104447402149) (lf 138554572243056) (lf 128104447402149) (lf 128104447402149)) (lf 100949364644900102929432590) (lf 13577312604388730732592)) (node (node (lf 10403045515) (lf 7084387477402337886232) (lf 10403045515) (lf 10403045515)) (node (lf 16174817457) (lf 1062937482385784844) (lf 16174817457) (lf 16174817457)) (lf 1777815) (lf 16980599019)) (node (node (lf 99516071190661) (lf 102265185058846) (lf 99516071190661) (lf 99516071190661)) (node (lf 12416622745) (lf 828752502127525924) (lf 12416622745) (lf 12416622745)) (lf 106994141370981130044981282) (lf 3424537)) (node (node (lf 10551960965571011592206) (lf 8855301948771138011194) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8412670170696942895236) (lf 140749300023344) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15906726059) (lf 3539285))) (node (node (node (lf 11074084997) (lf 13825761358) (lf 11074084997) (lf 11074084997)) (node (lf 1342130966965346338) (lf 16375513183) (lf 1342130966965346338) (lf 1342130966965346338)) (lf 62127843434569) (lf 9445818464107209818288)) (node (node (lf 5301723147) (lf 113259898847256) (lf 5301723147) (lf 5301723147)) (node (lf 16308920467) (lf 1071944681774759950) (lf 16308920467) (lf 16308920467)) (lf 1777817) (lf 9445872513900345131228)) (node (node (lf 10671562903) (lf 138549069316126) (lf 10671562903) (lf 10671562903)) (node (lf 137451504287914) (lf 140749837697080) (lf 137451504287914) (lf 137451504287914)) (lf 7315693637) (lf 3326245)) (node (node (lf 319523) (lf 8855337980866691924032) (lf 319523) (lf 319523)) (node (lf 99135164195684672269221896) (lf 1071957873766416440) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 139104127639757) (lf 3285391))) (node (node (node (lf 13355786375) (lf 17046986878) (lf 13355786375) (lf 13355786375)) (node (lf 792728653582860428) (lf 1044923083607834632) (lf 792728653582860428) (lf 792728653582860428)) (lf 1080978823360118984) (lf 68727329169461)) (node (node (lf 3288440841) (lf 102266124582940) (lf 3288440841) (lf 3288440841)) (node (lf 101716973740197) (lf 1098966279941685268) (lf 101716973740197) (lf 101716973740197)) (lf 2056395) (lf 140204578889967)) (node (node (lf 101715631349911) (lf 138549740404776) (lf 101715631349911) (lf 101715631349911)) (node (lf 1441187619047669808) (lf 6494001601647080685604) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 16040927463) (lf 3440955)) (node (node (lf 125906229502117) (lf 112163608428616) (lf 125906229502117) (lf 125906229502117)) (node (lf 8560262142083443753096) (lf 130857722298476) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 9298226494919463764140) (lf 3473789))) (node (node (node (lf 110512261111943) (lf 9371657641756916432920) (lf 110512261111943) (lf 110512261111943)) (node (lf 96768433111182) (lf 9002839845076273135624) (lf 96768433111182) (lf 96768433111182)) (lf 8117540287063797563540) (lf 2023543)) (node (node (lf 1220629) (lf 13825064988) (lf 1220629) (lf 1220629)) (node (lf 16577355943) (lf 1153022669609173012) (lf 16577355943) (lf 16577355943)) (lf 778319) (lf 3162371)) (node (node (lf 2080595987) (lf 14228488276) (lf 2080595987) (lf 2080595987)) (node (lf 1663171) (lf 114360350015526) (lf 1663171) (lf 1663171)) (lf 132506789388457) (lf 3424585)) (node (node (lf 22542605918217) (lf 138552156323916) (lf 22542605918217) (lf 22542605918217)) (lf 44535388872717) (lf 17114718443) (lf 1597468)))) (node (node (node (node (lf 1335435) (lf 12885426211) (lf 1335435) (lf 1335435)) (node (lf 128104447385737) (lf 87970326142988) (lf 128104447385737) (lf 128104447385737)) (lf 131405666967695) (lf 141303419363537)) (node (node (lf 1946263563) (lf 102264782405656) (lf 1946263563) (lf 1946263563)) (node (lf 132504104607913) (lf 7674638245168773726220) (lf 132504104607913) (lf 132504104607913)) (lf 2023623) (lf 17114816699)) (node (node (lf 810731505810817156) (lf 109961766567966) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 106115288703145) (lf 11141382182) (lf 106115288703145) (lf 106115288703145)) (lf 1876163) (lf 3473693)) (node (node (lf 88521357615247) (lf 9371846811632964010042) (lf 88521357615247) (lf 88521357615247)) (node (lf 6912860231) (lf 101167015591986) (lf 6912860231) (lf 6912860231)) (lf 16846250155) (lf 3539291))) (node (node (node (lf 13221601413) (lf 14228414548) (lf 13221601413) (lf 13221601413)) (node (lf 15772000427) (lf 630578718783406088) (lf 15772000427) (lf 15772000427)) (lf 7583965261) (lf 7852679219)) (node (node (lf 10671480971) (lf 9371900836136794882072) (lf 10671480971) (lf 10671480971)) (node (lf 31339638579221) (lf 97866064740366) (lf 31339638579221) (lf 31339638579221)) (lf 761883) (lf 1139548161054703836)) (node (node (lf 1237139) (lf 98967321215016) (lf 1237139) (lf 1237139)) (node (lf 1126002723126591642) (lf 15839002732) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 15906709733) (lf 3162411)) (node (node (lf 1368227) (lf 112163071557696) (lf 1368227) (lf 1368227)) (node (lf 110514274869385) (lf 15570108478) (lf 110514274869385) (lf 110514274869385)) (lf 132507057823917) (lf 3457393))) (node (node (node (lf 1122313) (lf 711652306021744664) (lf 1122313) (lf 1122313)) (node (lf 1062944631225090188) (lf 6493992579054663139336) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1745107) (lf 139104664576181)) (node (node (lf 1225005487863463944) (lf 954862082686615580) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 134702322573477) (lf 93468420816916) (lf 134702322573477) (lf 134702322573477)) (lf 6241820749) (lf 140754603131118)) (node (node (lf 101715631349897) (lf 12081004596) (lf 101715631349897) (lf 101715631349897)) (node (lf 141300197630113) (lf 8560081973902582349860) (lf 141300197630113) (lf 141300197630113)) (lf 16040911047) (lf 3375425)) (node (node (lf 10847144904496058220550) (lf 116561655005256) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 99740291179273090748661770) (lf 1071971067906097214) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 69826572574823) (lf 3383707))) (node (node (node (lf 756688309476966532) (lf 7822176175558769311768) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 130853696225422) (lf 17180983304) (lf 130853696225422) (lf 130853696225422)) (lf 974937) (lf 2023667)) (node (node (lf 15944596496389) (lf 16107044892) (lf 15944596496389) (lf 15944596496389)) (node (lf 1107986675349635222) (lf 134150351650836) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 17248788641) (lf 3318163)) (node (node (lf 10671579275) (lf 102266661453876) (lf 10671579275) (lf 10671579275)) (node (lf 97926681115941660810297348) (lf 97868346441776) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1080992019110461608) (lf 3391821)) (node (node (lf 57728185999399) (lf 9298113889528636407886) (lf 57728185999399) (lf 57728185999399)) (lf 112713566560397) (lf 17114718415) (lf 13087522846))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 12080930868) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57728185999397) (lf 139651802185806) (lf 57728185999397) (lf 57728185999397)) (lf 8707854109071898132620) (lf 62129856946225)) (node (node (lf 1006739467) (lf 1080958478770372632) (lf 1006739467) (lf 1006739467)) (node (lf 7583703081) (lf 1153052355618258952) (lf 7583703081) (lf 7583703081)) (lf 778263) (lf 8523849851)) (node (node (lf 29139004465157) (lf 92369580261406) (lf 29139004465157) (lf 29139004465157)) (node (lf 35737953542169) (lf 1153029266679037972) (lf 35737953542169) (lf 35737953542169)) (lf 140752254075088) (lf 3408145)) (node (node (lf 1279038238836817932) (lf 116560312827956) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125908377215173) (lf 11811668016) (lf 125908377215173) (lf 125908377215173)) (lf 7315742795) (lf 3440975))) (node (node (node (lf 1409359877) (lf 13423108168) (lf 1409359877) (lf 1409359877)) (node (lf 6789194545579406164104) (lf 14161182740) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1071971074416656526) (lf 141303419347153)) (node (node (lf 112711552835717) (lf 105563317338136) (lf 112711552835717) (lf 112711552835717)) (node (lf 12148170899) (lf 140746884104204) (lf 12148170899) (lf 12148170899)) (lf 5973385289) (lf 14020088513050675347548)) (node (node (lf 1237015) (lf 113260301500446) (lf 1237015) (lf 1237015)) (node (lf 34638576115755) (lf 882802294725836848) (lf 34638576115755) (lf 34638576115755)) (lf 1990891) (lf 3440927)) (node (node (lf 87421510402190) (lf 9298113878533520130106) (lf 87421510402190) (lf 87421510402190)) (node (lf 13893165191) (lf 107764488110136) (lf 13893165191) (lf 13893165191)) (lf 62129722662989) (lf 3228003))) (node (node (node (lf 1105927) (lf 16107044931) (lf 1105927) (lf 1105927)) (node (lf 8633913990596238000266) (lf 8781289765007005958152) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 14027448521) (lf 16846315699)) (node (node (lf 927828394254614662) (lf 810734797835190300) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 31339638464533) (lf 140747018321934) (lf 31339638464533) (lf 31339638464533)) (lf 1810643) (lf 14093884496544902398014)) (node (node (lf 31337759301641) (lf 105564391079976) (lf 31337759301641) (lf 31337759301641)) (node (lf 1432179870104240158) (lf 127554087092286) (lf 1432179870104240158) (lf 1432179870104240158)) (lf 15906676933) (lf 3227955)) (node (node (lf 10773348921001831055364) (lf 116561118134336) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 128106595131529) (lf 127557308317776) (lf 128106595131529) (lf 128106595131529)) (lf 139104127590573) (lf 3449251))) (node (node (node (lf 40133852209157) (lf 918817891967795224) (lf 40133852209157) (lf 40133852209157)) (node (lf 11879637135) (lf 6789194527430081380360) (lf 11879637135) (lf 11879637135)) (lf 64327135043605) (lf 134705544077493)) (node (node (lf 1204243) (lf 1135009369000722460) (lf 1204243) (lf 1204243)) (node (lf 828761849185206420) (lf 7674638249566820237332) (lf 828761849185206420) (lf 828761849185206420)) (lf 8389369885) (lf 141304358904001)) (node (node (lf 7969822186296669536392) (lf 12886310976) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1153027619828400288) (lf 114360215797796) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 1908841) (lf 3547567)) (node (node (lf 11342766215) (lf 139651399532616) (lf 11342766215) (lf 11342766215)) (node (lf 13893197963) (lf 1153052362060709992) (lf 13893197963) (lf 13893197963)) (lf 132507192090831) (lf 1597475)))) (node (node (node (node (lf 1335429) (lf 12483584058) (lf 1335429) (lf 1335429)) (node (lf 57728185999369) (lf 138552693194836) (lf 57728185999369) (lf 57728185999369)) (lf 100949364644900102929465414) (lf 62129722499121)) (node (node (lf 10403029131) (lf 7527082313574408159256) (lf 10403029131) (lf 10403029131)) (node (lf 16174686381) (lf 792721504743063564) (lf 16174686381) (lf 16174686381)) (lf 1777875) (lf 8523833403)) (node (node (lf 99516071190675) (lf 98966650126366) (lf 99516071190675) (lf 99516071190675)) (node (lf 1405154423310975000) (lf 1153055654958497812) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 140751985574048) (lf 3293461)) (node (node (lf 10478164980977407000588) (lf 7527136375461634375738) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8412670172896167502018) (lf 134152230699056) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16040960235) (lf 3391829))) (node (node (node (lf 4630814725) (lf 13690830915) (lf 4630814725) (lf 4630814725)) (node (lf 8560118009301034123400) (lf 13959323728) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 44535523156041) (lf 141303419117745)) (node (node (lf 112161729912964) (lf 109961363914776) (lf 112161729912964) (lf 112161729912964)) (node (lf 133602810945683) (lf 1153052355886694412) (lf 133602810945683) (lf 133602810945683)) (lf 14564368585) (lf 14020088513050675347548)) (node (node (lf 2080563219) (lf 9371900839435329765406) (lf 2080563219) (lf 2080563219)) (node (lf 94905178124557991190806554) (lf 11946688562) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 8929278100447367282850) (lf 3178789)) (node (node (lf 12953329817) (lf 139650460008506) (lf 12953329817) (lf 12953329817)) (node (lf 44535120437257) (lf 17181376568) (lf 44535120437257) (lf 44535120437257)) (lf 13429734148749317144652) (lf 3195245))) (node (node (node (lf 9597689991) (lf 16912449603) (lf 9597689991) (lf 9597689991)) (node (lf 97318390243469) (lf 747685508200841224) (lf 97318390243469) (lf 97318390243469)) (lf 132505178579145) (lf 68727329415221)) (node (node (lf 3288457225) (lf 810740295393411100) (lf 3288457225) (lf 3288457225)) (node (lf 11363716797751741530132) (lf 792721505279934484) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 1728715) (lf 141304358985975)) (node (node (lf 10330573028832560988168) (lf 8855392010868080934952) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1441187619047669808) (lf 1071964474192019524) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 15369543845) (lf 3211577)) (node (node (lf 99517145063557) (lf 139650862661696) (lf 99517145063557) (lf 99517145063557)) (node (lf 7969930299079227113608) (lf 17181573200) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 9298240007368016167084) (lf 3391869))) (node (node (node (lf 40134926082057) (lf 7084261376612771282968) (lf 40134926082057) (lf 40134926082057)) (node (lf 16040419495) (lf 1153018270757289992) (lf 16040419495) (lf 16040419495)) (lf 102762974726246480931749908) (lf 1103514964915290292)) (node (node (lf 12013707411) (lf 1144019866924613660) (lf 12013707411) (lf 12013707411)) (node (lf 12416606375) (lf 101165002326036) (lf 12416606375) (lf 12416606375)) (lf 14832804045) (lf 17249050817)) (node (node (lf 1946378259) (lf 13691617356) (lf 1946378259) (lf 1946378259)) (node (lf 614467) (lf 96768163708966) (lf 614467) (lf 614467)) (lf 132506789404841) (lf 3342661)) (node (node (lf 1384489) (lf 116561923440716) (lf 1384489) (lf 1384489)) (lf 59928551710789) (lf 140203907735759) (lf 286748)))) (node (node (node (node (lf 1335431) (lf 900827140743299136) (lf 1335431) (lf 1335431)) (node (lf 128104447402121) (lf 139654083887216) (lf 128104447402121) (lf 128104447402121)) (lf 100949364644899552838074382) (lf 132507192107241)) (node (node (lf 11476787339) (lf 7527109335172172431384) (lf 11476787339) (lf 11476787339)) (node (lf 106114751766697) (lf 1098966279404814348) (lf 106114751766697) (lf 106114751766697)) (lf 1728711) (lf 16980598971)) (node (node (lf 117108257235077) (lf 8855301933377975222302) (lf 117108257235077) (lf 117108257235077)) (node (lf 12953526441) (lf 11007164452) (lf 12953526441) (lf 12953526441)) (lf 1892581) (lf 3375389)) (node (node (lf 10551960982613777399830) (lf 105565599039546) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8412670172895966150788) (lf 8560226095687728234544) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16846282987) (lf 3359067))) (node (node (node (lf 13221568645) (lf 13825065027) (lf 13221568645) (lf 13221568645)) (node (lf 1342130965958639626) (lf 2097235) (lf 1342130965958639626) (lf 1342130965958639626)) (lf 5436465225) (lf 9445818464106941382832)) (node (node (lf 2080497671) (lf 8855392002071987912728) (lf 2080497671) (lf 2080497671)) (node (lf 8929061900174174208146) (lf 90169483231246) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 14564270233) (lf 1153060609606975724)) (node (node (lf 10268893319) (lf 139648580960286) (lf 10268893319) (lf 10268893319)) (node (lf 137451504287898) (lf 1310782) (lf 137451504287898) (lf 137451504287898)) (lf 7315693605) (lf 3162407)) (node (node (lf 352291) (lf 109964048269376) (lf 352291) (lf 352291)) (node (lf 99135754527527676485877768) (lf 140749836894264) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 139104127639725) (lf 3375473))) (node (node (node (lf 10134610055) (lf 17046683715) (lf 10134610055) (lf 10134610055)) (node (lf 1062946280693907620) (lf 1071944681372106760) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 696403) (lf 64328208916533)) (node (node (lf 5435924489) (lf 116559775957020) (lf 5435924489) (lf 5435924489)) (node (lf 101716973740181) (lf 90169885884436) (lf 101716973740181) (lf 101716973740181)) (lf 1663131) (lf 1153061709118619886)) (node (node (lf 88520954912905) (lf 139649252048936) (lf 88520954912905) (lf 88520954912905)) (node (lf 175926222979120) (lf 7674593222366639472676) (lf 175926222979120) (lf 175926222979120)) (lf 16577798375) (lf 3506491)) (node (node (lf 8412526037914533249156) (lf 8855365006862502707272) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1663051) (lf 134156257230956) (lf 1663051) (lf 1663051)) (lf 9298240007367613317292) (lf 3506557))) (node (node (node (lf 92919001325701) (lf 6641584554839210524696) (lf 92919001325701) (lf 92919001325701)) (node (lf 130853696258214) (lf 1153022668803866632) (lf 130853696258214) (lf 130853696258214)) (lf 9003002018649834406036) (lf 8523800691)) (node (node (lf 46730922074131) (lf 1135020364117164060) (lf 46730922074131) (lf 46730922074131)) (node (lf 101167016493206) (lf 9932619796) (lf 101167016493206) (lf 101167016493206)) (lf 1040479) (lf 3227907)) (node (node (lf 2080595979) (lf 16107536496) (lf 2080595979) (lf 2080595979)) (node (lf 1613893) (lf 8560226090190170095654) (lf 1613893) (lf 1613893)) (lf 128108474212521) (lf 3244363)) (node (node (lf 57727112241189) (lf 139651667968076) (lf 57727112241189) (lf 57727112241189)) (lf 100344237589254090412032012) (lf 16040943823) (lf 10603487262)))) (node (node (node (node (lf 1597579) (lf 12886237248) (lf 1597579) (lf 1597579)) (node (lf 101716705222793) (lf 882782498349154316) (lf 101716705222793) (lf 101716705222793)) (lf 113813078204559) (lf 141303419363505)) (node (node (lf 1946263557) (lf 9297996766251510611992) (lf 1946263557) (lf 1946263557)) (node (lf 1080969475564863656) (lf 1153018271025725452) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 1630359) (lf 16846315707)) (node (node (lf 954846693886673028) (lf 9298059819944828796958) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 106115288703129) (lf 1044926383753330726) (lf 106115288703129) (lf 106115288703129)) (lf 1876131) (lf 3490077)) (node (node (lf 88521357582479) (lf 112162668904506) (lf 88521357582479) (lf 88521357582479)) (node (lf 13893181639) (lf 114361155321906) (lf 13893181639) (lf 13893181639)) (lf 15772246187) (lf 3318163))) (node (node (node (lf 11074183301) (lf 14227767363) (lf 11074183301) (lf 11074183301)) (node (lf 102815948431499) (lf 7674476113383164837896) (lf 102815948431499) (lf 102815948431499)) (lf 7583965257) (lf 16577896691)) (node (node (lf 13892706443) (lf 131951596797976) (lf 13892706443) (lf 13892706443)) (node (lf 64325255864371) (lf 9529966606) (lf 64325255864371) (lf 64325255864371)) (lf 1007691) (lf 1153060609204256988)) (node (node (lf 10671546503) (lf 102265856147496) (lf 10671546503) (lf 10671546503)) (node (lf 35738356244511) (lf 15973220462) (lf 35738356244511) (lf 35738356244511)) (lf 16443580645) (lf 3195179)) (node (node (lf 1400995) (lf 9298077853035035983936) (lf 1400995) (lf 1400995)) (node (lf 114912455614601) (lf 16375513150) (lf 114912455614601) (lf 114912455614601)) (lf 139104396091597) (lf 3482023))) (node (node (node (lf 1677795335) (lf 756688302966538264) (lf 1677795335) (lf 1677795335)) (node (lf 1062946280693858444) (lf 8560027915313891016712) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 1728707) (lf 134706483601589)) (node (node (lf 1225023080049508360) (lf 12080021532) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 134702322573461) (lf 765693304674533396) (lf 134702322573461) (lf 134702322573461)) (lf 8389369941) (lf 140204511772910)) (node (node (lf 119309428072601) (lf 900822191598796858) (lf 119309428072601) (lf 119309428072601)) (node (lf 106115221553312) (lf 97867541135396) (lf 106115221553312) (lf 106115221553312)) (lf 16040911015) (lf 3408193)) (node (node (lf 10847144904496058220550) (lf 9371900862525073948744) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13893214411) (lf 140751447654462) (lf 13893214411) (lf 13893214411)) (lf 62129856897103) (lf 3408255))) (node (node (node (lf 900803497552822404) (lf 92369177608216) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 130853293572238) (lf 140746615668744) (lf 130853293572238) (lf 130853293572238)) (lf 729111) (lf 17114783975)) (node (node (lf 29139004497941) (lf 16912449564) (lf 29139004497941) (lf 29139004497941)) (node (lf 135252279607446) (lf 17181081620) (lf 135252279607446) (lf 135252279607446)) (lf 17248755921) (lf 3326211)) (node (node (lf 12550660251) (lf 105565196386356) (lf 12550660251) (lf 12550660251)) (node (lf 97926681115943859833552900) (lf 101166881374256) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1049465172316979368) (lf 3457357)) (node (node (lf 57727112241161) (lf 9371900865823608832078) (lf 57727112241161) (lf 57727112241161)) (lf 130306155323589) (lf 9372026984762366017742) (lf 11275624488))))) (node (node (node (node (node (lf 1106053) (lf 12080144436) (lf 1106053) (lf 1106053)) (node (lf 57727112224777) (lf 131955623329876) (lf 57727112224777) (lf 57727112224777)) (lf 8707854107422429315212) (lf 62129856913489)) (node (node (lf 5033271307) (lf 11543969816) (lf 5033271307) (lf 5033271307)) (node (lf 7583834161) (lf 720654015100207116) (lf 7583834161) (lf 7583834161)) (lf 974919) (lf 8389615723)) (node (node (lf 46731190509573) (lf 9371702681051725103134) (lf 46731190509573) (lf 46731190509573)) (node (lf 31339638497305) (lf 8707800032884510294036) (lf 31339638497305) (lf 31339638497305)) (lf 120960776274080) (lf 3440913)) (node (node (lf 10478164980977407000588) (lf 131953475846196) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 117111478853765) (lf 114361021104176) (lf 117111478853765) (lf 117111478853765)) (lf 7315742763) (lf 3457359))) (node (node (node (lf 2483101701) (lf 13423370312) (lf 2483101701) (lf 2483101701)) (node (lf 8560118009301034123428) (lf 96762593787952) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1071971074416623758) (lf 141303419347121)) (node (node (lf 94567463469188) (lf 9298023787849274884120) (lf 94567463469188) (lf 94567463469188)) (node (lf 16308936883) (lf 1153029266142167052) (lf 16308936883) (lf 16308936883)) (lf 5973385241) (lf 1711436586065756268)) (node (node (lf 1677910035) (lf 8855392005370522796062) (lf 1677910035) (lf 1677910035)) (node (lf 11585104751532957909018) (lf 936845490254381104) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1925315) (lf 3473695)) (node (node (lf 106113677910169) (lf 131953878499386) (lf 106113677910169) (lf 106113677910169)) (node (lf 8486430125394151096454) (lf 114361557975096) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 68727060930637) (lf 3309923))) (node (node (node (lf 1006706695) (lf 16107724912) (lf 1006706695) (lf 1006706695)) (node (lf 95119232770189) (lf 720657313366704136) (lf 95119232770189) (lf 95119232770189)) (lf 132505178595529) (lf 9224480056519836713138)) (node (node (lf 1006739465) (lf 954849988058529820) (lf 1006739465) (lf 1006739465)) (node (lf 64325255864357) (lf 8781532962685419290638) (lf 64325255864357) (lf 64325255864357)) (lf 1810635) (lf 14093884496544365527102)) (node (node (lf 10330428896601853558792) (lf 7822320299542938452008) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1581121) (lf 130852622024766) (lf 1581121) (lf 1581121)) (lf 15906676901) (lf 3309875)) (node (node (lf 99517413531813) (lf 9298113881832055013440) (lf 99517413531813) (lf 99517413531813)) (node (lf 128107668971721) (lf 129756331606096) (lf 128107668971721) (lf 128107668971721)) (lf 130307497500845) (lf 3187075))) (node (node (node (lf 2751668233) (lf 927825091356753944) (lf 2751668233) (lf 2751668233)) (node (lf 16040468647) (lf 96766150443016) (lf 16040468647) (lf 16040468647)) (lf 102762974726248130400632900) (lf 1135041812513980628)) (node (node (lf 3422724115) (lf 1144016568389681180) (lf 3422724115) (lf 3422724115)) (node (lf 1098979476296319140) (lf 9002803822876323872788) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 1810645) (lf 17249067201)) (node (node (lf 7969822190145161576584) (lf 13423181896) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1153027619828400288) (lf 134151425392676) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 62129454227529) (lf 3178821)) (node (node (lf 15503532199) (lf 8855365009061525962828) (lf 15503532199) (lf 15503532199)) (lf 8634004080183119200394) (lf 16175194347) (lf 10939990040)))) (node (node (node (node (lf 1597573) (lf 12482797626) (lf 1597573) (lf 1597573)) (node (lf 97318121824421) (lf 139652204838996) (lf 97318121824421) (lf 97318121824421)) (lf 100948774286038799349235726) (lf 13577312605488510795824)) (node (node (lf 11476770955) (lf 8855247886883911794712) (lf 11476770955) (lf 11476770955)) (node (lf 12953460905) (lf 10738565132) (lf 12953460905) (lf 12953460905)) (lf 1777863) (lf 17114833147)) (node (node (lf 117108257235091) (lf 7379535385880762466334) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953526453) (lf 747687708834709540) (lf 12953526453) (lf 12953526453)) (lf 843877) (lf 3375385)) (node (node (lf 1279072873654419468) (lf 7600923351756606799930) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 7822338331541218279556) (lf 17181311024) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16846266603) (lf 3424597))) (node (node (node (lf 9463472261) (lf 13691805772) (lf 9463472261) (lf 9463472261)) (node (lf 8560118009301034107016) (lf 16375513171) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 62127843434573) (lf 9445818464107210014896)) (node (node (lf 1171471) (lf 112160387203096) (lf 1171471) (lf 1171471)) (node (lf 12550824083) (lf 81373390077966) (lf 12550824083) (lf 12550824083)) (lf 14564368537) (lf 1711436585663037532)) (node (node (lf 2080563207) (lf 131951999451166) (lf 2080563207) (lf 2080563207)) (node (lf 138001260109995) (lf 12349341752) (lf 138001260109995) (lf 138001260109995)) (lf 1876069) (lf 3195173)) (node (node (lf 105563922088088) (lf 7527172407557188288576) (lf 105563922088088) (lf 105563922088088)) (node (lf 57729259970569) (lf 1044936275599540280) (lf 57729259970569) (lf 57729259970569)) (lf 132507057873101) (lf 3244397))) (node (node (node (lf 10134560903) (lf 16913031292) (lf 10134560903) (lf 10134560903)) (node (lf 130304007577765) (lf 792721504474628104) (lf 130304007577765) (lf 130304007577765)) (lf 16174948557) (lf 68727329300565)) (node (node (lf 5435940873) (lf 900812289282998300) (lf 5435940873) (lf 5435940873)) (node (lf 11363716796102272647188) (lf 10738630676) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 2056403) (lf 141304358985967)) (node (node (lf 10330573028832560971784) (lf 116559507521576) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 175926223028280) (lf 1098992669026058320) (lf 175926223028280) (lf 175926223028280)) (lf 9003074085041038983332) (lf 3359035)) (node (node (lf 125906229469349) (lf 7600977402648716738632) (lf 125906229469349) (lf 125906229469349)) (node (lf 8560226109437932765320) (lf 129757942218856) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 8855504637150434525356) (lf 3416479))) (node (node (node (lf 92919001325703) (lf 7822131139562495524888) (lf 92919001325703) (lf 92919001325703)) (node (lf 16040419471) (lf 97865662087176) (lf 16040419471) (lf 16040419471)) (lf 134704470204565) (lf 9298262528114529304756)) (node (node (lf 12013756563) (lf 13422362652) (lf 12013756563) (lf 12013756563)) (node (lf 12416606359) (lf 8707691946493453205524) (lf 12416606359) (lf 12416606359)) (lf 16980353237) (lf 17248952513)) (node (node (lf 1946378251) (lf 13825835086) (lf 1946378251) (lf 1946378251)) (node (lf 1614019) (lf 8560081975002093977638) (lf 1614019) (lf 1614019)) (lf 128108608430249) (lf 3375433)) (node (node (lf 26940786663461) (lf 9298113888429124780108) (lf 26940786663461) (lf 26940786663461)) (lf 42336231399437) (lf 17114734831) (lf 1335324)))) (node (node (node (node (lf 1597575) (lf 918839888039215168) (lf 1597575) (lf 1597575)) (node (lf 101716168319113) (lf 139654889193596) (lf 101716168319113) (lf 101716168319113)) (lf 131405666967751) (lf 141303419363565)) (node (node (lf 13624500363) (lf 7600896311467144855576) (lf 13624500363) (lf 13624500363)) (node (lf 132503030833321) (lf 140748226920460) (lf 132503030833321) (lf 132503030833321)) (lf 2023635) (lf 17114816755)) (node (node (lf 117110136316053) (lf 105563719991326) (lf 117110136316053) (lf 117110136316053)) (node (lf 12953526425) (lf 1044925284241702948) (lf 12953526425) (lf 12953526425)) (lf 1925349) (lf 3391773)) (node (node (lf 10551960982613777399822) (lf 9371810782835944980538) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1630279) (lf 1153035865627951152) (lf 1630279) (lf 1630279)) (lf 16040943819) (lf 3391835))) (node (node (node (lf 10000375941) (lf 13826023502) (lf 10000375941) (lf 10000375941)) (node (lf 12550774955) (lf 720652915320127496) (lf 12550774955) (lf 12550774955)) (lf 7583965263) (lf 9445818463007429755056)) (node (node (lf 5301723143) (lf 116558433779736) (lf 5301723143) (lf 5301723143)) (node (lf 1482805) (lf 91268994875406) (lf 1482805) (lf 1482805)) (lf 761931) (lf 1153060609606975708)) (node (node (lf 1253527) (lf 11544100904) (lf 1253527) (lf 1253527)) (node (lf 137451504222362) (lf 13959954512) (lf 137451504222362) (lf 137451504222362)) (lf 7852564549) (lf 3211559)) (node (node (lf 417827) (lf 7600977398250670227520) (lf 417827) (lf 417827)) (node (lf 99135754527527676485861384) (lf 1153052358839484472) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 130307900154029) (lf 3408241))) (node (node (node (lf 13355835527) (lf 17047249022) (lf 13355835527) (lf 13355835527)) (node (lf 8707655931444491223180) (lf 140748226887688) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 942163) (lf 13724936101522781798452)) (node (node (lf 5436219405) (lf 1409052) (lf 5436219405) (lf 5436219405)) (node (lf 134702591025331) (lf 747678906165018644) (lf 134702591025331) (lf 134702591025331)) (lf 2056347) (lf 140754603163894)) (node (node (lf 101715631349909) (lf 927840490828185652) (lf 101715631349909) (lf 101715631349909)) (node (lf 106115288670369) (lf 8560036937906308562980) (lf 106115288670369) (lf 106115288670369)) (lf 15638257863) (lf 3211583)) (node (node (lf 8412526040113556504708) (lf 113263120072776) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5302231115) (lf 17181868148) (lf 5302231115) (lf 5302231115)) (lf 1957999) (lf 3539325))) (node (node (node (lf 110511187370117) (lf 6862945483724127797272) (lf 110511187370117) (lf 110511187370117)) (node (lf 1071953479747289230) (lf 9127313416) (lf 1071953479747289230) (lf 1071953479747289230)) (lf 9002984002601856041108) (lf 8523800679)) (node (node (lf 29139004465171) (lf 1080980466318344220) (lf 29139004465171) (lf 29139004465171)) (node (lf 135252279705766) (lf 114359142055956) (lf 135252279705766) (lf 135252279705766)) (lf 778271) (lf 3252619)) (node (node (lf 3959676955) (lf 16912842876) (lf 3959676955) (lf 3959676955)) (node (lf 46734412161093) (lf 96768432144426) (lf 46734412161093) (lf 46734412161093)) (lf 132506789159081) (lf 3342667)) (node (node (lf 26940786663433) (lf 8855392031758801862734) (lf 26940786663433) (lf 26940786663433)) (lf 100344827939109294114947084) (lf 17114718439) (lf 10940039198)))) (node (node (node (node (lf 1335443) (lf 12885450816) (lf 1335443) (lf 1335443)) (node (lf 128105521225897) (lf 936825693877698572) (lf 128105521225897) (lf 128105521225897)) (lf 131405532684431) (lf 132507191877809)) (node (node (lf 5167620109) (lf 9371783742546483036184) (lf 5167620109) (lf 5167620109)) (node (lf 1466419) (lf 9395748876) (lf 1466419) (lf 1466419)) (lf 2023575) (lf 16846250171)) (node (node (lf 954862087250813074) (lf 112160789856286) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 101716973658265) (lf 11409817642) (lf 101716973658265) (lf 101716973658265)) (lf 1990887) (lf 3522845)) (node (node (lf 87971601793174) (lf 113262180548666) (lf 87971601793174) (lf 87971601793174)) (node (lf 15503794375) (lf 134152364916786) (lf 15503794375) (lf 15503794375)) (lf 9224444023324234301610) (lf 3514795))) (node (node (node (lf 13221666949) (lf 14228676692) (lf 13221666949) (lf 13221666949)) (node (lf 129205167038635) (lf 1152998479547695112) (lf 129205167038635) (lf 129205167038635)) (lf 114912858317001) (lf 16846332147)) (node (node (lf 10671480967) (lf 138548666662936) (lf 10671480967) (lf 10671480967)) (node (lf 29140480991253) (lf 114358739402766) (lf 29140480991253) (lf 29140480991253)) (lf 614427) (lf 2089087)) (node (node (lf 1302679) (lf 9371783751342576058408) (lf 1302679) (lf 1302679)) (node (lf 69823350956091) (lf 16375873652) (lf 69823350956091) (lf 69823350956091)) (lf 15638241477) (lf 3244331)) (node (node (lf 1466531) (lf 8855365002464456196160) (lf 1466531) (lf 1466531)) (node (lf 128107132035269) (lf 2097214) (lf 128107132035269) (lf 128107132035269)) (lf 139104396091565) (lf 3178869))) (node (node (node (lf 40133852209159) (lf 837753097467166744) (lf 40133852209159) (lf 40133852209159)) (node (lf 11879669927) (lf 6494001586253917896712) (lf 11879669927) (lf 11879669927)) (lf 1990867) (lf 139104664461525)) (node (node (lf 1225023082331226124) (lf 864793387331960860) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 101716973625493) (lf 7674611227969055965204) (lf 101716973625493) (lf 101716973625493)) (lf 6241820701) (lf 17249067261)) (node (node (lf 119309428007049) (lf 918836590108311610) (lf 119309428007049) (lf 119309428007049)) (node (lf 140750441873584) (lf 101166076067876) (lf 140750441873584) (lf 140750441873584)) (lf 16577781927) (lf 3440961)) (node (node (lf 1384615) (lf 131954818023496) (lf 1384615) (lf 1384615)) (node (lf 15772262603) (lf 140753461166142) (lf 15772262603) (lf 15772262603)) (lf 69826572574799) (lf 3473791))) (node (node (node (lf 900812293645844612) (lf 837764098891923480) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1450033) (lf 8560226073697495678984) (lf 1450033) (lf 1450033)) (lf 680007) (lf 2089207)) (node (node (lf 46731190542357) (lf 17046683676) (lf 46731190542357) (lf 46731190542357)) (node (lf 135251876954262) (lf 1062930883168157716) (lf 135251876954262) (lf 135251876954262)) (lf 14564335777) (lf 3350935)) (node (node (lf 12550627475) (lf 109963242962996) (lf 12550627475) (lf 12550627475)) (node (lf 117111747322053) (lf 7674674293757002055728) (lf 117111747322053) (lf 117111747322053)) (lf 1080992019110232232) (lf 3490125)) (node (node (lf 26940786647049) (lf 131955220676686) (lf 26940786647049) (lf 26940786647049)) (lf 8707854109071898132676) (lf 1974385) (lf 1409187))))) (node (node (node (node (node (lf 1138821) (lf 13087703092) (lf 1138821) (lf 1138821)) (node (lf 31339370061833) (lf 9298239993616737894484) (lf 31339370061833) (lf 31339370061833)) (lf 8707854109071898083468) (lf 62129722695761)) (node (node (lf 2885804043) (lf 6862999526919656341528) (lf 2885804043) (lf 2885804043)) (node (lf 11879686313) (lf 78074720927756) (lf 11879686313) (lf 11879686313)) (lf 581655) (lf 8389615675)) (node (node (lf 46732801187861) (lf 954857689606422558) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737953443865) (lf 9002947938064399990804) (lf 35737953443865) (lf 35737953443865)) (lf 140752254075040) (lf 3457297)) (node (node (lf 1279072873654468628) (lf 138550545711156) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 125908377247941) (lf 129754184122416) (lf 125908377247941) (lf 125908377247941)) (lf 7449960491) (lf 3539279))) (node (node (node (lf 1409392645) (lf 13690830883) (lf 1409392645) (lf 1409392645)) (node (lf 8560081976655523119240) (lf 936845485086998576) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1071970524325265550) (lf 141303419314385)) (node (node (lf 112159649513604) (lf 9371810764144247308312) (lf 112159649513604) (lf 112159649513604)) (node (lf 102816485367955) (lf 1153035863212032012) (lf 102816485367955) (lf 102816485367955)) (lf 5973286937) (lf 1711436586065756252)) (node (node (lf 2080579607) (lf 116558836432926) (lf 2080579607) (lf 2080579607)) (node (lf 11585104751532957843482) (lf 1044931881311469616) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 1990851) (lf 3490079)) (node (node (lf 10805829785) (lf 9298239979323086733370) (lf 10805829785) (lf 10805829785)) (node (lf 1646665) (lf 127555697705016) (lf 1646665) (lf 1646665)) (lf 68726792429645) (lf 3342691))) (node (node (node (lf 2617319431) (lf 16912449571) (lf 2617319431) (lf 2617319431)) (node (lf 130303739125925) (lf 7674512142180183867400) (lf 130303739125925) (lf 130303739125925)) (lf 16174948559) (lf 2007157)) (node (node (lf 3288457229) (lf 1080950779503951900) (lf 3288457229) (lf 3288457229)) (node (lf 64325255864341) (lf 8781587005880947834894) (lf 64325255864341) (lf 64325255864341)) (lf 2056413) (lf 14093884494345342271550)) (node (node (lf 10330573011789929414664) (lf 112161460944936) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35738356228145) (lf 134151156957246) (lf 35738356228145) (lf 35738356228145)) (lf 16443547845) (lf 3424565)) (node (node (lf 95119098552453) (lf 131954281152576) (lf 95119098552453) (lf 95119098552453)) (node (lf 128107668906121) (lf 130855843250256) (lf 128107668906121) (lf 128107668906121)) (lf 139104127393965) (lf 3219847))) (node (node (node (lf 4899151881) (lf 954846689523630104) (lf 4899151881) (lf 4899151881)) (node (lf 16040468623) (lf 792708305369038856) (lf 16040468623) (lf 16040468623)) (lf 102762089264516544363790356) (lf 1135041812513980596)) (node (node (lf 10134659219) (lf 954868679756480540) (lf 10134659219) (lf 10134659219)) (node (lf 1098979476296319124) (lf 1153018271562596372) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 1810637) (lf 17249050865)) (node (node (lf 1269787) (lf 927853684967718988) (lf 1269787) (lf 1269787)) (node (lf 1597507) (lf 17181212708) (lf 1597507) (lf 1597507)) (lf 62129453998121) (lf 3195205)) (node (node (lf 1368199) (lf 113263388508236) (lf 1368199) (lf 1368199)) (lf 1679437) (lf 132507192058063) (lf 13087473688)))) (node (node (node (node (lf 1138823) (lf 13087752250) (lf 1138823) (lf 1138823)) (node (lf 92919941079177) (lf 9372081013107238862932) (lf 92919941079177) (lf 92919941079177)) (lf 100949364644900102929465358) (lf 13577312605488242360368)) (node (node (lf 13624254603) (lf 98966247473176) (lf 13624254603) (lf 13624254603)) (node (lf 16174686377) (lf 936836692819181580) (lf 16174686377) (lf 16174686377)) (lf 2023641) (lf 16980599027)) (node (node (lf 117110136283283) (lf 7822257243650597011486) (lf 117110136283283) (lf 117110136283283)) (node (lf 12416622761) (lf 792723705108496420) (lf 12416622761) (lf 12416622761)) (lf 876647) (lf 3408153)) (node (node (lf 1302559) (lf 7822284280641524072506) (lf 1302559) (lf 1302559)) (node (lf 8412634141899923931268) (lf 936845484885524528) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15906726091) (lf 3490133))) (node (node (node (lf 10000343173) (lf 13825064995) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 16376291444) (lf 1400875) (lf 1400875)) (lf 5436465229) (lf 8892402629997261095088)) (node (node (lf 2080497675) (lf 7822347312344609701912) (lf 2080497675) (lf 2080497675)) (node (lf 16308986035) (lf 10738581518) (lf 16308986035) (lf 16308986035)) (lf 1777865) (lf 141304224719085)) (node (node (lf 10268893331) (lf 9298239963929923944478) (lf 10268893331) (lf 10268893331)) (node (lf 102816283967642) (lf 1044936279357980728) (lf 102816283967642) (lf 102816283967642)) (lf 7852630117) (lf 3227941)) (node (node (lf 303139) (lf 7600959383852160712768) (lf 303139) (lf 303139)) (node (lf 99135754527527676485877828) (lf 1062950674377457720) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 132507057873069) (lf 3342701))) (node (node (node (lf 11208302727) (lf 17046683683) (lf 11208302727) (lf 11208302727)) (node (lf 130303739076749) (lf 10738532360) (lf 130303739076749) (lf 130303739076749)) (lf 16174948553) (lf 68727329300533)) (node (node (lf 5436219407) (lf 11274616860) (lf 5436219407) (lf 5436219407)) (node (lf 11363716797751741415444) (lf 87970862841876) (lf 11363716797751741415444) (lf 11363716797751741415444)) (lf 1728667) (lf 141304358953199)) (node (node (lf 88520954929301) (lf 131952670539816) (lf 88520954929301) (lf 88520954929301)) (node (lf 175926223028272) (lf 1071984265401319528) (lf 175926223028272) (lf 175926223028272)) (lf 7047274535) (lf 3391803)) (node (node (lf 99517413499013) (lf 8855355999663247949896) (lf 99517413499013) (lf 99517413499013)) (node (lf 8560262142083443769480) (lf 130857453863016) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 9298240007368015970476) (lf 3441021))) (node (node (node (lf 110511187370119) (lf 86871619387416) (lf 110511187370119) (lf 110511187370119)) (node (lf 16040386703) (lf 101164197019656) (lf 16040386703) (lf 16040386703)) (lf 9003002018649834406084) (lf 1135041811574325428)) (node (node (lf 7748434236364146507923) (lf 13690830876) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16577405107) (lf 9002839851673342902292) (lf 16577405107) (lf 16577405107)) (lf 16980353229) (lf 1157564759124345024)) (node (node (lf 3959660571) (lf 1080980470345105492) (lf 3959660571) (lf 3959660571)) (node (lf 1630403) (lf 11140579366) (lf 1630403) (lf 1630403)) (lf 132506789388489) (lf 3408201)) (node (node (lf 31338833174565) (lf 131955086458956) (lf 31338833174565) (lf 31338833174565)) (lf 59928551710733) (lf 16175194319) (lf 548892)))) (node (node (node (node (lf 1204363) (lf 927847087293972544) (lf 1204363) (lf 1204363)) (node (lf 128105521160357) (lf 630578720192692232) (lf 128105521160357) (lf 128105521160357)) (lf 114912858267791) (lf 141303419363561)) (node (node (lf 1155085) (lf 7822257240352062128152) (lf 1155085) (lf 1155085)) (node (lf 132504104607917) (lf 96766418878476) (lf 132504104607917) (lf 132504104607917)) (lf 1728663) (lf 17114816747)) (node (node (lf 117110136283269) (lf 7822320294045380313118) (lf 117110136283269) (lf 117110136283269)) (node (lf 12416524441) (lf 828753601639153702) (lf 12416524441) (lf 12416524441)) (lf 1990885) (lf 3440925)) (node (node (lf 10551960982613777367054) (lf 109963645616186) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 5302198343) (lf 1153049059767681072) (lf 5302198343) (lf 5302198343)) (lf 16040943787) (lf 3490139))) (node (node (node (lf 11074117765) (lf 14227767331) (lf 11074117765) (lf 11074117765)) (node (lf 11611234443) (lf 76974940848136) (lf 11611234443) (lf 11611234443)) (lf 5436448841) (lf 8255348851)) (node (node (lf 5301854223) (lf 9298113859841822457880) (lf 5301854223) (lf 5301854223)) (node (lf 31339638579237) (lf 96766553096206) (lf 31339638579237) (lf 31339638579237)) (lf 1007709) (lf 1153060609606910172)) (node (node (lf 10671546515) (lf 6862999535715749363752) (lf 10671546515) (lf 10671546515)) (node (lf 1126002723126591642) (lf 15570567272) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 6778560549) (lf 3227943)) (node (node (lf 1351843) (lf 8855355995265201438784) (lf 1351843) (lf 1351843)) (node (lf 128106595147973) (lf 13959299134) (lf 128106595147973) (lf 128106595147973)) (lf 132507057823949) (lf 3441009))) (node (node (node (lf 7305658333200028598407) (lf 1144052856904466556) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1062946280693907596) (lf 6125057697579801018376) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 679955) (lf 139104664576213)) (node (node (lf 5436219401) (lf 864790088797028380) (lf 5436219401) (lf 5436219401)) (node (lf 99517816152213) (lf 6789167512429386874900) (lf 99517816152213) (lf 99517816152213)) (lf 1126020867216195738) (lf 140754603163886)) (node (node (lf 101715094446217) (lf 1080962878159061044) (lf 101715094446217) (lf 101715094446217)) (node (lf 141300197695649) (lf 96768029491236) (lf 141300197695649) (lf 141300197695649)) (lf 15638257831) (lf 3350935)) (node (node (lf 1324080283297005574) (lf 9298086864632337252424) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 5302214667) (lf 140750642249790) (lf 5302214667) (lf 5302214667)) (lf 69826572574827) (lf 3359103))) (node (node (node (lf 110512261243017) (lf 7084306412609045069848) (lf 110512261243017) (lf 110512261243017)) (node (lf 130853696258190) (lf 114358336749576) (lf 130853696258190) (lf 130853696258190)) (lf 9003002017000365523092) (lf 17114783987)) (node (node (lf 46731190509587) (lf 14227767324) (lf 46731190509587) (lf 46731190509587)) (node (lf 135252279705750) (lf 130851816718356) (lf 135252279705750) (lf 135252279705750)) (lf 14832771233) (lf 3293443)) (node (node (lf 10671579283) (lf 17047060606) (lf 10671579283) (lf 10671579283)) (node (lf 97926681079912863791333380) (lf 114360618450986) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1080992019110461640) (lf 3375437)) (node (node (lf 57727649128487) (lf 116562057658446) (lf 57727649128487) (lf 57727649128487)) (lf 100344827939107644646129676) (lf 16040911055) (lf 10603749406)))) (node (node (node (node (lf 1597587) (lf 13087801408) (lf 1597587) (lf 1597587)) (node (lf 128104984289417) (lf 1062926485121818636) (lf 128104984289417) (lf 128104984289417)) (lf 1071971074416656582) (lf 141303419347177)) (node (node (lf 9887797112474035109892) (lf 7379562404179991855128) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 11289920812058490978322) (lf 114358605185036) (lf 11289920812058490978322) (lf 11289920812058490978322)) (lf 1108004269683425430) (lf 9372081034555501134010)) (node (node (lf 954862087049461892) (lf 9298077834343338311710) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 864792845361676440) (lf 11812470832) (lf 864792845361676440) (lf 864792845361676440)) (lf 1892547) (lf 3359007)) (node (node (lf 87971601793166) (lf 8855392020763685584954) (lf 87971601793166) (lf 87971601793166)) (node (lf 13490512007) (lf 17181327410) (lf 13490512007) (lf 13490512007)) (lf 1941613) (lf 3162467))) (node (node (node (lf 13221798021) (lf 16107044899) (lf 13221798021) (lf 13221798021)) (node (lf 12550758539) (lf 720654014831771656) (lf 12550758539) (lf 12550758539)) (lf 14027448525) (lf 16443662515)) (node (node (lf 13892706439) (lf 139648178307096) (lf 13892706439) (lf 13892706439)) (node (lf 64324987412517) (lf 129751902421006) (lf 64324987412517) (lf 64324987412517)) (lf 1007643) (lf 69827243663423)) (node (node (lf 1237127) (lf 7379562412976084877352) (lf 1237127) (lf 1237127)) (node (lf 69823350956063) (lf 2097312) (lf 69823350956063) (lf 69823350956063)) (lf 15638241445) (lf 3326251)) (node (node (lf 1351717) (lf 113262583201856) (lf 1351717) (lf 1351717)) (node (lf 114912455598217) (lf 134153572876356) (lf 114912455598217) (lf 114912455598217)) (lf 132507057627309) (lf 3277173))) (node (node (node (lf 1677795333) (lf 864774695634042904) (lf 1677795333) (lf 1677795333)) (node (lf 11879669903) (lf 8560036922513145774088) (lf 11879669903) (lf 11879669903)) (lf 1728659) (lf 139104664461493)) (node (node (lf 1225023082331226120) (lf 954865381221548060) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 134702591025301) (lf 6789194534027151147028) (lf 134702591025301) (lf 134702591025301)) (lf 8389369933) (lf 141304359002305)) (node (node (lf 7969714099905612644488) (lf 954865387127341114) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 140750441873568) (lf 8560118002699601379364) (lf 140750441873568) (lf 140750441873568)) (lf 15503777959) (lf 3473729)) (node (node (lf 11342766215) (lf 9298239987019668127816) (lf 11342766215) (lf 11342766215)) (node (lf 13758980235) (lf 1153035866970128452) (lf 13758980235) (lf 13758980235)) (lf 69826438324303) (lf 3506559))) (node (node (node (lf 900812294652502150) (lf 900814493675225112) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 4362477609) (lf 1153035862943596552) (lf 4362477609) (lf 4362477609)) (lf 974931) (lf 2023655)) (node (node (lf 46730922074117) (lf 6641584558137745408030) (lf 46730922074117) (lf 46730922074117)) (node (lf 1515577) (lf 1098959680723992596) (lf 1515577) (lf 1515577)) (lf 17248755873) (lf 3244301)) (node (node (lf 12550627467) (lf 112162266251316) (lf 12550627467) (lf 12550627467)) (node (lf 125907840344261) (lf 8560118009296671146032) (lf 125907840344261) (lf 125907840344261)) (lf 1080992018976014504) (lf 3359055)) (node (node (lf 57727649128485) (lf 9298239990318203011150) (lf 57727649128485) (lf 57727649128485)) (lf 8117504253868195217548) (lf 62129856946281) (lf 1597612))))))
set_option maxRecDepth 524288 in
private def p25960 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19407d8a6315be00bc03c414d926a21fc0a6829a97031a4c645487f926a09fc5c0414d99ca01fc539806500d221fa0a2c14d08f60512697c1a718a134b625f84b7030d34ae16081869a530524693ccbd0eb932b622c8cac9a4b027421780dc8abf11642af47b98f761ee2358c4ef0b761ac2691c4ef0d61316e1508c5a88df0e0c2374d21894a3362668c45909da334268fc445180d347607e818698c313d46304c5b8622316a68dc45919a1317e19d8127069a317c63b4d1998f21d6a68bc4e301f6331c652814897f705ec5fd8d0e9a2b0d045f8c4f317e131f62798c7c9a273444173865b0cc614aa688c117021e0082687c13d1a1b05ec0d14d0b82de331a684c49b09320bda683c4ed0d71341604e81849a070a441ae4d0187b6135a67fc4d3080933f632b852a99f71b9462642f5865e0974179c2f3093a0bd267cc71b0f3a1f4a67bc4dd01fa049c6374bf197e2064a36fc67d0dbd33d609a84ad02c11b7e36f8cde98d71a2c635447388b219842394cf38326317c1a84c5d98ba0d3a678c5ed0cfa1a3436d4cef81e2061a676c4c9191133ae3438c728e9f1f343a7446588a60dd42324ce98be2339e33b867b0a55339622784af0a05338e3ee87858f761e12670c4bd0311337e34686d499bb019c0a54cdb850a0d4a66cc0fd02912a4604e8a9099af1bac6694cd58dba334e274850699a304542394c8198463202667c2c7028d31ae1a0817518d5333622e84d699030ccc19a82af1901332e0338a769993139c2268502998f03ec0c34cc580ce051a661c1690d060d04629c18718a631aa627cc4f00960682627cc89189e05dc0104cc18baa09da621c45918851ca63b18728997f135435a4cbd8f861c4265dc34d0d1605d43ac87d918d532e634986b498c331840c94cb7867a2cca62ecc5d0fad0d2e3ac834a996b067426a86d499671a5c34a852a99631a6436d4caf88b211ca656c37d08dd32ae22c846e995305bc0c34ca7830e3296631870e994705a40938c57032532865fa8148993f049c63b408182760e7c24f407f80fe00140404c9d89d21ad264dc71f0fb232663ac834e992f02745504c958be217d42954c9380ce0ec2648c0fd18d3114c6344c8f85420cba646c6870d4d322e150833298d713cc6354c89827a0672635c71f0fae31aa636c4e318d931be252845318dd321e3ec87d6990b03140c24c8389de16ec35b4c81848214aa5e6c13d179931b619f8c6c98ff07a417e4c7d8d861f5c3ec8759069931ee1cd83ce98f31f343e54c7789ea0cec0ba819298eb1f3c3c6846898e71e3c3ce87d30d4d1e363e1878c98e313cc3418c590d861f2c3e687da98df11a40a4878b8f161f343874c6d89e61a0c62c87cb0f9a1c843ed8c6b832612243614c6988d21e343e18717030d319e05b80de98cb191c35347278f3a1c9a631c7cd0e2931861a68c5f8e3e31763ec875898b704d433e82f698b31a0c3534c57830e315638f8c538fb21c4a628c1311799313e0bc819c838700ac0e1455f89d60df4238455d8abe157424f4c4d8d32312e33e86d49893151c236866e849314ec2bc40ab8b2202341248242815302a400380aa988b06f46224c478a8e199a614c48d091e30a2622c0eb05b61eb2043c0870465310e27284729883154c2954c3f873e008239ec4ab093d1bd60bf817d0041076639e86f503b11bc637880028f7f05f419947b18b32135a3a1c4d108051aee3a187c10e791ace35984c70d75015602a849e87270db41c947af8f621efa37ec6fd0f5d1cce3e28732987b06dc01f854b03a530ee2a885788e6f1ea42d546f58dea1cda39fc58f0b0a1cfc3d3c5110dfa1e9a20ec36f00aa10742ac83a48b1f1614118458d8b9216342c784d68e9304fc17d473b8e6a1f1c39d47418e821f143a4470b86da00fc2a5838e8df30db401f854b0721042608486f90e151ce63e28738880f124417d4401880e131420047ad8c7e0aca397c7ad0f821cba3d1c6f50f46144261cc5ab0e721f143d445d389ca12a428245cf8b9e14542e941d9836601240ec4c378e0230d63ec871e986714f42bb49e58a861ac24e9c92d016e27f24e7c63f05b219aa4e6c9e5139a273c21789d2939b10e421a89cc93cb10ec21b843313c930c6447806712f930be49a856712c930b611582230a7e15da615c63f0a761992614c4ff09fa1b4c268841e8c4f24644818567125915fe313857d8afe144c2be4c2788b212a424f4a5b83ee07b452d43c1887e0f6c21043b787820edc24f4c258b2a17ea611c69d0d3614aa610cbeb03460f460bc8020879b0f4424683cc8b2b16542c984d6983f12cc0b14c1d8966059260dc7cd0f15306626e8467030a305e3c687c30e2d30561ea83f298270f8c2134c11893e1b2c26b44838912120c3614c0f87360f6c21e8420981b1a4c605c235066930262218c0787361092602c39b08861082601c6990dad300622484e70a052ffe34986b897fb0f6c1fe4bfb8cfa1a6436d826d06692fe634c864305652fde0a58bf58e3e1f643864bf389ea05d4345819517e31b0c5f7c7270f3a1f7a5f6c16f06490cc62cd84d6865f0cc426a832e97d704dc0bb81a28b8314ec2bb45b18b6217042954be9850a10e404e80dc8b6716cc2e1852a979b05ec0ce4605900e200c29546018c0a18045e6408f8116023c26b4be7835e070a5f2c035014d) (q (ReplayFast.packedGroup 6 0x49c0b481909aef17bc2114c55830a31540c84d75826e00826b9c6830d8535c669686a69adf16943064d6d8f9e1a9a6b5c2a301dd35a62a3838e8cdf0f6c20f46698cde145c3344797826e03ba37bc6f70f2d359e36e8c4c9acb138c6464d638f16051a6b0c1dd04f11d260ee82fa83c7078c3a445978b2e090a6afc03f0a9607526abc3d5081534e615082f2998f1dfc2054cc3995632bc08b838e994712ec3544c91807a0e3a627c1dd05e5306629e838a97e70e6c1e44a5b805e00cc23847d9827e014424f47cd89ca140a3e3c59f0d511f1609c80208f8713c46ab47c1860634e239fc1b30e7d1e6e26e879a8f7704f462747ab89c6330a3d2c4f519451e8626e8c908f3f114c60c479d89c6331a0e1c34117e506c629b81c2810f06c4043479983ea296a2c7c1b30b1d065627a819483af06c40eb429f836a0a7a119c1b3046508c60d9823086ef0da41bb437986d20de21bdc36906f507060d781c0881b13c4206446988a611a2235c45308d51b0e27986c2832313d40c8419789ea065a362c4f30d891b0627986c08d9313cc364441389e2104a208c4f10821102e278840a881f13c420747938f3a1e4a384c79d0e111c6e3ce871a8de71f0437947958f8e1e523b3c7c70ecd1cb63e3872c8ef71f1c3d547798f761dea383c7bb0e0d1d1e3e187468ee71f343b947758f9a1de23abc7d90ee91d363ec874c8df71d5c37d476b8eae1daa288c7c50a211bc63e286f08a231e7c28847978f4a14423cac7a10a2113063cc84c08f271e5c26047758f2613023b9c79509810f663b983d88df71dd41ec40038df6000a379c6f30005345634581751a29076e0d881da832713d40c94cad895613ac65646c789e61b1a237c4ed08dd34de2228d36939f15244e747ad837a1eb25fcc1bd17f107560db81d483a706dc0e9438b86da0e2a1c8c36d0721191622e864481df117c077447788b211da238c45908e111d622c847487cb0dc41f2438d86da0e326aec08b17c90e3e1b6838e874b0dbc1d242438376090a159c1bd056535262578d48815706ec0554c01895e30026adc13d034535661ce849e9aaf064425e840c9aab0f6c2014d53805a01e26a8c6af080111be22c865d08dd353e1cd849e9a9b0b1c1648b5c9a971d3c3904c758ca231d26a4c4e70892141260fc135183d351e2718ca898d719446354d318fa61df63ce877c98eb114c2718c7499eb1e3c3e94cd98d06138c3534c758d4e041c63a4ca78dc23132635c4e30f352d0e653814495bf0f6c51cc4e7087e0ff23e5c7cd0f961a9a3ebc311022a33d23b1c4f5024e064a38ac4dd01fa32a20a6c14d06931a3436e8c4a829b1d8c4b1814d126a1c541a44711997a052a1a4c34912c212bc51c434992c20d244bb447381e232ba1a4c4e91a621a2c19e8973110a0a041a48c7d0eba122423c87c31a721c444ac8cd9029225c407884728e2b12c43b18963126a351c3eb82ff060225dc4b98959067a0a0409a8adf12e213741a787590eb61f643e68c6b0e2a242465481a701e205823ebc9631a8e05bc3b18935168625dc279868b067a25cc274828106a631f43ac84890fb231843eb89090d8a069c2ee8505088625b25a1c9770afa1a2c19e8c7d0912318448481a71685351e0a689609a0b1a44347852a99e3132426a86b88ee31f0c3b8446788a603f46548c1708cd21f62ea82728ec7258c0a6893510fa12bc678471d8ec61c72678c4b112c228e62548d31110a25944b8806b09ba03f40a28ca5195121f66a28cf10dce24d40a689631a0a21f42748503089a01fc054896b110a25dc032809d067a28e243ec93510fa256c03584e90a06113403f80a91a7e25726a2c6e71a8934de2f78d369a8b13a46724d058dce24d40a6896312c205bc27485031102111c226890909ea0cec6824d4389d21b9c2834d418fb213cc3eb86c29a7f027451e43b586ea0ed269ec4ad15bd34ee3bf876c9a6f03046034d3588a6119a440c4e90e3f12c40d38506829b1c7c0a6896302d224d44408d370dba34d44bb4d3981f634a41a94d379102258c38f814d09d205a40c786931a6e34cc24786d512ed34de49a8d359a620cfc4b9828119e6049c4424881829a063c274871f0dce34cc49a89631a622202699c1ad0a0d34c61838884910312a437384e90e3e053434986b50c8e221467b89708e3f220436e871f12ed33ce27a8cf29a3b318c3ad471f91021b9c0a68963053624d4373827f067e05a427a8b9719321f6438f8d1d032a110c05b896c9a3b13d438f87d7032a064c05680b7091225b436385d5180d2e5e4b9857d12ca30bc21d8b270a022e4a5a1c973185e2d0a440c4b1110231344bb47058ee21f0c3824881829a258c49a8d1d04fe0a6c5cb8c01015222044b54b97926a15f44b289730ace2e5a68ec33f09d2140c0b484f5088e1134682c96d12d609fc05b8195186e3492668c4dd1a39322e1cb83b298d31dfc3804c1d89c234125bec107030d1e6e0838c688def000c3cd86f695bf19846684a9b824e0522531c1351839255e09a849e92ab126c0af488398c61c0a0a6c14d12111e3e3ce878e9103027454d487f81f605123bfc7d90efd05364b1817b126a05341808b8112b105364b1817b09d224d46978bcd1a1e2e0418f80bd018209fc0a685010dce0a6c5be8883086a220443f8954910724d4441895710ff) (ReplayFast.packedGroup 6 0x2d460fd8b509d4f005c08f4ea5806a047a0c6c4e50952141a0c1c18309720632641c57519053a8e01c8ea18112029a74fc08d014d000e00183789d3b02a45504e9b807600fc2384e998a36002c29481190cce32ba6eac721013a13846ea4e978976102a74ac5410ccd3a466558e91195d3a4e6578cab01d63a4601e81189d1f131c26483349d1b341470243e3800a029a09dcbeb0276068c61084d30746108209dc49b027610841f180209d171094211849b1d13134c0d1455f8956157a743c09d15453a1621c809d15313a0e01a803908e10f4609b81a1033e04ec1e84ce999ce1b6236ac6d519d21b5a740c4d107f939fe2dd86b187fa13443584d4b9a960c9209bc177026e067273ece2106ed1e5e0bb87969cf708d412b4e7989de171c35b476781361d9a73bc3d5081d338667083f49ceb17e44fc4e738b7a1ada738c09d153931be0808c6e9cdf08d41974e6d89a21b5a735c0fb1599371e07e8acc9aeb04ec6ba4ad1820e2b4265ac6e51b8e141c24784911969371e26484c71b8e1b52728c4e71ca139a60b487629ccb16947324e67813a13840c44e658d0e1aa2731c4af089e142a730c7930fa531be26d8c6e9b930e5c6e44c7398e611a2675c4a509b619446758dc49943049c65087629b93019c6e44e5f8aaa154c24f4e498a76392272ace55167939761ba8d349cb733d462c4e5989b6137c4f54e559caa2caa72bc4470a11395615f8b129ca708f42954e51889a1422716c4af0a0d36760b784e30311320e1cd8445079d298e03b831714c505260a48970972f05bc0c4414982922212552cd4509d211342dd8d9d19050bd61ba8aa48293258c0d488d5029225cc7168909172e0bd2716c90912c61bb40b484a512c625d46358959061a340a711c71b0ea5048627785bb07f904760908009023936b60608c0e9ac701945a14149829225c262ac3131c4505264b181a911aa052417a888512122e5e25280fd0dd613a426e8127190a191c65c896118aa37344b28dad0e450bd636f8976829322144b188d5035205244848169094a03f45cb89750f5631ac4b08959061a0bd2642c12702d2129407e84dd1ac611a43c48791186a1c746428190972f03f4252812702d21374280835706b213fc4ba87ab18d625844ac82a105e62e5c3238d6300ca38b25cbc2a11a120bcc3fe87ff0bfa0b94173803b0236004422f80e9027215741998c23039a14fc49a8079079e0a0c5cb4149829224226d6ccbd19891dae063860e86131d5c3894149824e05a427a84a501fa137422989630ed625d44b08c6b0d0e351c3d087130e2e1c6c3268757197a1e343e98147029234d4354805f07d60c2262ac169095e3004281896b0886027462a896c8ed717f44ba890912ee1b9434c86d5091e1dac2e780a91b5a25aa3b5c4e71802140c4b28429087e019c4b683971b911d9e04e809906ee000e3b5800286130194033830906ee1d9c3a54e4f806e0292726c06501bd392e04980208f4701c401043d98f460f62724c5390d651e9e3d3805b00051d563418c7486871d541a14633888e17bc3194e478cfa38f2722cda90821390e26285029c8311042114e3f86e2135a14cc31305320d7271ec5ed0db138ee03480de9c730dcc1ff4e378ca2323271ac5f90db138ce24e81a283c707740f182f3055a0082718c1e7004138be0bd8b809c5b077449a4e2b851a15ce0ee82248adb15b42b9852a85eb0a8417a835c9c5315cc1bf83c89c4f02dc06d4e25816e0642711c28d06b937360ba8dcc9c431dac3984e1f8efe103270ec1690325386e1d2849e9c3319a45ea4e17820e2bea62ac0b718a9385605b8d7e9c271a1c3ab4e118cd2383e328810715f138363898c350efe377e6ef81909c170e8c05f83c09c13349430183f49c0f14743334aa98b4a2aa2702c63d0ccd380e04480a4845307741144e01826a05926ffc39b083d307e03b8317183d35c66318c791ae137f625d83f49bf70f543ab4df980720e326fbc49d02c137d626984029be702dc0ca4df1872e355a6f7c3910a86100a6f6c1a31bd702e405e80209aef11041ed8d7697fb11045fe47378a221cda6f4c5830ead379e0ef80569bcb0abc3224de3891a126c0b146fb8df6000a6f0c54b072530ae1718c2b05d1377e243840c9bbb17746edc411081e121c25e81909bb3321c3bf86830bba1b0424284109baf013c1124dd598c606126e9c499084d374626886b89b9f02dc0e14dcd86821d8a351ccf50d45372e52d822c9b93049c05b81470f0732f43c14dc7893a06726b1cd6308d1371626d81010ca211a26e1c37301e211c26e0c487029536fe0f2867f0ac136f6019807a9b7719f436d4db9815a068a6dbc3f51b6b1de438c4db3809601ea6d6c5a51b5936c603d8daf802204626d6c09d155136ae2078da98f0a1c926d3cd0509ad369634186c09b470c3c3a44da1806600b42004d9f86e60ff26cec4d10806366e1fe80390721366625e83f28f171e2c0a24d9787ba0ff26cac679054a19126c9c4bb0d81364611f83348f9b12a43e64d8f8a560f842f1841e9b1b35f45ef4d8b805e01ea6c4c0170231361e01683fe9ad717e421147c3827235aa3c1c7230f061f0a6c2c7750f6a18326c1c59f0c1911ce32384729b030e542084d7f872e10326bec033071935ee0258a5b00f51f1609f87c49aa332b41be8d509af3))) (q (ReplayFast.packedGroup 6 0x6227e7c1dd063d383605b83d51c1a06227e6c23504a93f2e20e849e9f93138404e8285031234741a94fc785020d4a6dbc09d1b6e399a7cac3d51f293f1618e8f6c990701dc6414d598cfe35627d9c0b707aa3eca7e1c39b08ba19e424f4fc18cfa32c27dfc54307153ef609a831702c525564aa841e9f77137c6464fb98912065a7dbc6e7088e1f327dac4af0886140a7d9c1971b523e527d8c67d1c79166e2cd83e4982b10bc60a4faf816e0f5426f84f502ea0cec343819508fa1c8424087729ccb0cec7324f95885e10321fbcf9507ed385621b83d51c29310e2548c429f5b12bc1cd844307953eae0e88252987f0dbc61f4fa98dce39ca7d3c70101b93e9618781dd1a713e8e2548e831ecd3e862ea8dfe9f3f07141438eb904a608e42b64f9d8eba0d42609c39b18253e6e0ee830f044538f63708e3c9f330a3c22385ef0c5d3cae1438f2a9f1b0a1c7c64c298dc217ac2238e571852140a787c2870ac63caa23ec4f507aa02dc2178f0f032211f43b98720946b28ec51e850114693cb614a8f2c9f2f1b846724f9586e6191c5b64f938516113c7c8c5750c5d31ce0808c72932b1a0c34389949f1f02b41384f8d83ba3bfa7c5c3d50efe1d5c7c4c47d1aad14a628d85290ccd3e1e2dc854904a93e1601b8f3c9c0f144c7034f838a32149c3334f818a32147c2bc4f7f8a32147c2bb4f7d9cbe15da7bdc31506b53de609a82fa9eef0bec179867905653786034887886cb0c4c1498364807f00fc6f04f75871a0e2c38580330a7a08b27b9c07f14a93dc652b838a9edf0b74195c03b03a506ce0d981b506553db60e282e88a2b145428b869e9ed703ac1594f698cfe19e42d94f678952310c6b487a09ecb0efc52d838e9ec706dc0dd82509ec30a0c5bd4f5f845a088c2ab85c08c2318443e84f5d85d609c27adc54503a53d662fc8cb08b2316442e44f578a2a148c3334f55809601e27a9c6e518953d4628a85230cc93d3e33e81dd1e9b0bcc17d813905653d2e0938e249e9319f436c4f4783ba09c27a2c63f1e4d3d0e144835a9c2713d4709439f873e0f3a7a0c23b06693cfe2cf82569e7b15240e94f3b8c8e0b9e14e82e69e731a3435b4f37846a09da43ec1dd10f91cf61cd873c9e6b08d41394c1398261094799c0bf0041375e6eb822c980f11146034f31852e0d72797c1cf04b516be2d7852a880f123c2034eb19d6207146ebcdd700f538c613c8e3104ed3cb62ba8f2b838a3ae2371c6e31c8d3bde2228ef69e530dd45ef4f278a92199a792c32f05d609ca791c4d70b2a17e41f24f219c0a199c15783329e3f123c24887489e3b296c0af4f1b8c1e1ee43af4f19824e3452732c4df1cca3c5e68c834e9e2b12bc2218c7a9e272ccc2808bb69e2309fc49a4f0f87aa02dc0c88da908193c3614089349e0b3c145964f0b9a320d4a6fec6a9096e37f23d1c2b305f91e5633f83a1184d168e257844307360f241e780330f4516862d185a10f293c2658f8f07971a14045c24f05974a14045d54f0382ea3c0619d8ee699bf1b7466f4237850e07743e2823704e13bfe18781c504453bf61b7845b093d3bee13286da9bef0a9c097c12f01dd04ce2478df680af04cc02b4de7873e379a77cc1bd03720be24aac48d12a93bde2f78dfe9c2705d47094ef58cfa3bce09a83170e91304e05d8c12980f17bc6034ef1895e110c2824eef827a0682776c48d0a093bae2ee842d0c19397626c8e5c98df19446374ecb89be3992552c6e715493ac618c8eca987714ec61d4eaf805e3ac2287c2c70a1d31b60b48c6c9d57139c7554dc582623aba0d8c4a51b8906be0d781b08f4312a43d04ea989623aa265ac1a9196911be255846e9d430c5409a8ea09dd3177474b86c49daf0c943a9874f0e4e1f6c76b4ee799360652308c7b90c213b960d5818c8e7b116439e4ee380a20ee41d24ee198d612fc63a4edf82f61a4c27784d69dbb2edc1a38ba49db71bac0c64c738ca231ca51cc36d06e228e25b6c4a909ca32aa5aac36d0a4e14642568471195604543334a5f894620f23ccc4d50d6d08261048b6d0f322d540fe8a5e9db30a241ae4ed782ea3b561a086c31da712240c94ed18d261ada767c45b06de255e33e89569be70d046f9412186da0dc40904b6d841229a45ac81f116d93b3609e82fa9d970714149822c8d47136c35184689adf10e46b74bf3888a2fca3d0c4e508e11ab625287a08d4b1a9425b86ac9d9312c466a45e98ac63ae22f2c5e90bca14aa763c1dd05f13b162ee89be9d8706f40dd83368463161c11841ff83fe24d2760c53b0af51d8e0ba87629d7f053446a4e31846e38c2119c58504653af6017807c927b0cfc49e40498092076a75dc5b50a553ae618785729d6f012c0614be78962141a287c2c316c90b8e172846d05c500960128be6805300a45f3450d8a1a143c2d54ea1896206ac0b04e278182343a6d3c02d1d41179e2f383a1083d110627583db088216dc5a8c38707f929762778da687870f0c29e8033072129662178e26812303a4048802094af150c2a386b2841329640ff81f70412295a52cca59040a07cc52e4a5996a2296275aca51163607c458a4c2f985e25ca759c0050022046a468c8d1013a25720e6c1cd0cbe0b92758c15300f13abe0d2819c9d5b02740704eab887e140a754c1ab19ad2796276865d13ca32aa3cdc16f0f35) (q (ReplayFast.packedGroup 6 0x1df467050b18efe321c6ab90af890a1b024b7c5a512dd3f6e2738fda9cc709741ad4e518dda398a6e2c6ed1ca1069609e81a51b8a0d6c0d0809104c6123c17d50ad8d1605d41a08ed6a157138c70450a98dca3d4c263908ea14f1a1c5f650a582f63032851c74f0fb61b0a2f8d0a305ee0bec2f885f5054a0a8c0f3826b04ca076429550a38cfa1b6c09e909905ee0bec05e82a303d209a413181d9196542860609031887e40c284fc1a709624194048819ca08b0c047e34e339c661b6a24bc49708be132c0d183fd080600e46f54aa5889a16ec37384e90d6e1acc55284d12089427619f904b193116de2db852aa13713946f0ca5b1ecd07660e885c504aa02840518020810f07640434bdd959a2cf41638b2c928b2f74032894497bb37844544bd98a7a0e425cec4b10a152d96599832316392ba65898b1f03da2c62160cae915a62d941608b5a95d32e7457482bf15f12e7616482bd17390f1e007800700f105760ae83c700fd0f161e2857c853f18e414f4b4597b22d142808bdca13304f46dd84d50345425e19f87a4a12b14f42bd4cdd894e3372037c4b3187e008403783ca9ee7019c7b9509381e23a82848c6e71cad3e9e05b8d831f4d423e0d58be68f171e2c72e4b738efe30d40b48b729b6b13846218b6d01e20dcc6da8182a11b2d9c57d82bd173d422e29d866698cb001c6325089987a0942843c5dd20ed31960498f5a82cb3194621409182ca0584025802f0121421601885278a7e074a099c527001a0acc08f813305ed3c7625681131e390cae170832aa107056403c50819a22310a68dc47b090e0eca0a1c4a7090e050c1d944ab895a346a020c4ab008141fe0d58148a0fb1f5435342438b32090a15bcb9d16ca0adc5d4507b8d060cfc0b486d3069e12246a0507998b606b283bc77f190e104a83ac4db20b541ce2718c6318f2351c8378c8ca0e31c4c3e48d471aca41be0789006a0db0c341af506b8aba386a834c68d09d21b7435a5067851617943164e0981f61e925b4c77f186a2da221ecc0f015a0a1421e4d9398d23492364c0e90231104e208840f090a364a0cbc197032a121c24484bd097e104c67186c88eeb0f5421780b709c202740b481910f0e1c8439287750e0e3822832c131034e0682831c1690da5418623c8c70a0bf0cfc181834ca0bb1b941af4a9181522a4282dc0fd0f4941660ba833b0329360e3bf8c351b05415e13f8e3a9bb702dc61a877f0db217546ed4de780e2379a82ac30318bd04be0be812e9bcb19e46f24e5d8946397261dc61718753fe67fc83fe9ba7374c36c505380fe29da828c4850d9119b616c863f0cd93b560ba8c87186a1a2c76a504f8ca2268221ec0dd012e10f23c3c0b70f0e103a826c30106a51f2e3e5875a9a8335043ac504b986a321c36286c7097e3b4a7adc2571eb609424a2c0671289412634186a8999f333c0a545118a221952774c6c7090a3ba2823c5d5204541162a383fca087049c0cb50418c92193437b456f8cfa404c7f245698ade15a281fc49105f940f617f82f68ad315a42955017a02e1964295865f202d38fe22d8e3ea07716fc20150398ce20bea81bc135062e3b1a81ac06d1f7904be156812ea067079c69c503187b6108a6e8c5c70d71077e200840308da374202bc1df00ad40be02c8162a05b112c317502b8aea0f22720c3db1c81377e3bf8c35097e12ec6ef4389871211c2814c3db1ded377605b8ddc9e6702ec7994d83816e376a21ec3db087a408c20185d51b05409e2fc9022a04b01a41d9502387b610f46ff4ccd8a56308c6664b7387aa2da605b8dde94fb0dfc1fe41f194fa2da40f88b72a0433bec17d501f8742127a6c8c6f51b22008280ec0fd08d1406e04b8182803b002c00e811888ef32bc23b84ab0e154046808834c839b07342bb41c18a6607020eac22b044615c40ea493d867624f26b4c4711ad232ba80cc0ad0baa3cda760ce5f0af63b0429e8caa91cb0cec19f88e4a02f36542d886b89bef1d6c1a9410b821637da80ac4b302260102800c0e901d64002809c1bd03720bf2808c75b18c634b2807c2671b75266619d833f133140360b48c60a01719846215009854239ba66fccd5091e337a803c6471885401632b8de4a00706f40dd832e9a0f198468350018cfa32c417e826b06713ffe1cb842b07613ff62a1854119553fee01a811a8f0f1e1c39481909ff3150c2e54ff78abe0b7c6564ff599f21aa27f9cc3d08092fde0938bf7032131ce26d8c729fe3196c6ca4fef861e3f8a7f6c09d1fd70d3c68e81889fd302741ba879e9bef05f46fb4def8aae15ea3decdef07fd144628887bc9e0305d476b410981ca04226f9c5830b551e4e3c987528e8b0a141a7433789ce1134282423b84760cda084c1090e89326e0ba8df298530a1405b8f00870b3a0c0534041870a296c7418e9b00811b4e64d81928bd730a42f58447098a131c20f84990da53f9e2d284e3013a10e40c48dfd8e321c743bc87d51bf937c62158df09fcb32546dd4fe383ba19f417d4db587aa36d41f94fe184aa30f42004f178d0e3c5c3534eed89ce10fc776866e9fbf0a1405b8ee69fbb07242a64fdb887e141274cc01d1d313f661c38b6c9c0b19a426884c71c0a0e1c2a083fc9faf17b46dd4f03816e3c0a637c12718dd3f562fc8dba9fa71d1c38b4c4788e2311c6574fd199f2) (ReplayFast.packedGroup 6 0x318c65e87070f72060c0a2809d00ce03144b58965087a104c4b6428d83ba02a44b188d1051a0c3c46a895901f616ec4b98cdb0eb61d746318cbd0306051404e806716350a361468909067e2eca146ca2911a21af4274813d05f62ecc33f833d12c238bc713817b0b7625b461289730bba2ed2054c8d101520d14375828d06c605240d4838f0f9a315446a895901f61bac49a83550eca0194578896d14e6110c6d843638dd62cc41898354851b1bac46880a909d20bfc4ae910b1c5a0d8c1468f7292bb1bac46880a903520e3c4ac830518aa24d24adc0c11aed0e3e0d6838f21ed234605488848f171b9c6644613886e0dd46c68a7685eb0c0c4ac414d80ce1e2a054d11311aa05a4754814d12c60cfc25884e90152256417a897322060a144b6909d1dce34b42ea80ad01e2041c60490311f7a37844b842f589d21b9c66485030c2625aa054cea911aa053418b911302d2258c19f8d3d1f4a25843458ed51dae1d6414e834f206e0a14338897302d23aa40a684b109d235143738cc9051e140c7ba80a91daa070c38980b71cce259a054c0a912b6257446882f512bd196632c90d0a22b1a2c780511391aa3aa40a68909062e06e43ff8b528a23407486685350a212c6e58d89648b771b9c0a08959060616ea888c68b18b9443e75780fd15c1443626983fc8bd71b842f54e01862a3802810c67d2041324e1ba8c92a20710d48814ee9990e1dfc2ee84351dd129662178a58a2172594884c8d51a92441e054896b013a2a32882c0b7050a1dd42438a82a2070cfc0cb47778eee0fd2730ce611d95440666d82ff16a5065e2ee90db016e065a87fc5a50872338287ec5f921b1317662e86c48a870a841868542a1f7049c3ba4e45872e177405b8e451c491e2e181878aa1f30c0c0808a9a97c705a45f18c1ca1ef06b487ac345029133162538cc4958b0e5c5624783816e10cc1cb81270f06337258dcc0112d52a1604e8a84961b002c00e8f6686630cc419c42039636080c58650f3994a051a6d8c02f1b6143c60448be49c130d047044be197c23372877c41d03450e3601e838c8f1704043c5509185220d82669c01b003e060471f4a518a761994522c51d0af50f160d4890886ab0c54442830d068a24d417f876512da01941e281491f6e0d541418972878b13a466990910a1238b41e28c2f00fe29423b2c88512b224d403287651212049c46a816901f638945fa81448ecb24d4442806512b2335c0d488d5095e12a407d807f023a29121aac18d0f9a1d941aa844700fe15f46178a68a1db06a45e645bb9a8a22144ac8965094e235403380fb028a1c3c6318c1b0306025c04e896b089a16ec3e6840112e20dcc26e90cca0b7137482d4613888e184a875c4e11b2543a607d8af2a1cf05a40938d16994305a46504969835a06324b3c969088e259a309c4e11b2625b22e5c5390c26172a872c4ad1955438e2de8ed0a0d7079c83550e19e262ef286fc75d0ee232f468d8cdca1bb37ac610504b867e412a86dc7290fc21c943c280b708271774209501b895e110c7218dfe8d8f40c42ea86c689071f6c390868b090631da710c31503560d8a1bcc53706f238840d7434b867e412c1a547a780be1e9a739c0f120351ba63748e72a1b3322426a8dba8f4b137407e833b0f49036e033843301b5326619f8ed51931435e0ba86d2a1ab0e5c2198410a1a71a2c3624d2d82d21b4c1a784890eb21d6c6438c631a5a1b0a868c68f1b29433e27785c71da1433607e8d3497e3049c0b4833f17e134c669886a887ef1c6438e87790faa1aa435284bb07ed407626e901c9adb1e3425f8d6ca19703ec18190cb03061c5c6318cbd0eb6051406b8352a19703540698e6d86a6349e69381449ba739b46e94a59813a2dcc3808a588ecb139425484431de20d5c28146f1822e01021bdc0990de21d941bd50c9805a01ec863c00f014d43160788182a187137407e8184a183220c0c150bf84fe037a66bc1a919ad42f6270809d18290c2627984dd08a605bc38a868b061142ee27684d699f333e466c509f89c60cfc0b4907b0c0e31b45a480c7058e315c0ca502f825617325a4c169067e06243898c35190e38742448d72951f0e9c1ba8437151e37e45a44f9d86a6037c17f902e9cc702b4706c5f92061364e0b4809d085e38325f1cb730e251b5e2fc86d697c332f47ce47098e121d825a9c131213d0cae2a4832a837306f40dc82f2959305ec34c833483e32b245a981fb03e12b260df820503e12b1619f81271f652a0e1ea8d930819290e5648ac5075a290a3a0ca8317c60eb45f046db89d60df41fe469181821b6c26884d5084e126c0d145cd85761d022a1cd391cc60cba1c7c66109da1bac80587cd16da1acc35a81170a860fec348838f19ca1732045c08b014d42e64bc904fa09e26a2781c9811e0625e285bc45d056542d64858f23926219444934d4d8602242a5e8c9c9138619444bd43bb877601441d24275837206ec13a4bcf942226143288a0497331b347914607867e05a43418c7d09123182300c6070c022f0c2ff8bc48c0f2f1c5e7860717a12d6e6a68aea857f0afc15d82c516b50afe5ae82bf173135366a68ba89e83008437a8f408bc7178c6ff4b7d89ba2df2859c4351b051d061858741053d05460ad8151093d00a62998028833f06a40cf4ce189c6027482487d30e36)))) (q (q (ReplayFast.packedGroup 6 0x49c0b481910e4a1e14410884506361dd442a882d0dca300460188250baa4352410c0a50fc620b470a882486371af43f8816902421f9c09388350a4a147c42285fb086a1dd42ee8e45158e0c6c41646e9815a02dc3fc819f82f6067a1b3c065217d048641a81210ff202dc00a801b0186149422d836f0a3e12c41b38a3f0dd20cdc4108ab08dd312c451f83370dd2211251fc7f1001a006c542882c86cf04843fc88350fe20d9c3748845014a43ac41646e98962116c1b785dd12ae21521b3c1210ff206ac40f84b1106a005400d80c30162203c292845b06de147c1b386e91043255c2fd46e98fe205a405b8ca7014a2154416833f07aa10bc6d5819486cf1fc405b800d00360d9c052882d014e02745444367816e0db44228285086a44148598ac7105a1c0422480df104a3dfc02c8a42863711244124121816234bc40740b1906a048442280b106360d9c3fc86df10aa1774292851f0bf63aa466b81a9095e3dfc412836d001a00545a58b4f075a01ec529436786420c6c0588121108a20d475483670fce21542088dcc82430c6c05888350dd23aa43f386e310aa1a2c6e687250f0a17446a28121104220b2374c7f901620c6c0d48ced1912135437487fe900f02dc51f431b909a02c441a87f1063621143768af70fce201c67280a5104a297c416843d1079201e3f386ed0fe20db4006801f09ca139c41e811b105a03f44038b030ff20dd40d48e5110492bde05886ed0fe220d4006801b002a423c0d584c909ce322441687f901862a160538a8494bf063452f81a90ff1201e07e880694bf21341b68af10f421f9c07888079662351a18dc31b0fe221341b68a4686371fc4006801f107a0c6c3f3811b01fa17f405888350a4a147c57d86e510aa17ec2ee8af6863720d442687f102de138c41e84530a6220b40588687035635244128a5f18ea201c18d8f430ffd334e259836d06de0f241e580771f012d1686c826f03412cc63898c35057d291e3d08b6d147703c432387a686cf13a465a8366943f019c51d443189da0db4006801f086211c250dc67d1bb520867178e15104128663768be6942f0c347a147e386da00341b78015095e3afc2278f728bbf347466d4455895e0db41b7844907920f2c7c0821f170902c641a881f0162177c41e87e30fce114c3f884dd08aa285c42244558fe205bc006801b1a8a0294426882d08aa1a1c0d38a18942f1fc40b78a17034e30a43fc4a178fe205bc006801b1a9220b4053809d0a62286454a884d0d161b7442a47e3816212bc41a881f0bbe20f43f18d45108a1fc438a87a50e261fe4643872f0cfa363442a47e3903e02c441a85df107a21343f884db0d0e114c278836d06e205bc38a87130e3a1d5c3ea83d5105a139c22487c707f9177e1b687a116da03c432385df109a1fc43d3c4e31a8e1c743ea8c8c8bbf17441908af11e96351442a884508af0a14345833d0bba3172218c5df195502c6058881f106a115c4228b31086117461b6800d003e1e9a218c82508620d242e847a78f422db42efc661023117463f887e7104a003400f8015109a19f42e8811b107a1e9407e87f90e5e01ec0338a4709f613f452a45d1895241cc3978721193e1fe2298c68709e20f5473044578162211429280b10a3e17ec40f8835104a2154218833d0bba2d12058c835104a02c43f84455905a21347d787f886cf1a3466940b19f6202942e8800d0036029c0b7839709e20db41b380150fc620b442a83d50856138404e8e671b261a2c38987f914321dfc3ab8f8b034e103422a8457143e286c2f085df00f61f9c05885310f4e285a2e8c0a502de167c2e88429105a0f5442bc4e11b6d174605285250a32215c2e88a1d8d4202a242bc0a502de16f442b800d0036029c41684e107aa13c42198e67013a1c4c50e8756814b0db40068371003602927e3c06914ed3dce03c83ca9e9713a434686dd1102334a76bc13d1fdd0296273844d07fa02941ff4ebf86da0dbc257844f205502962df80a49c7f09bc0d14411816e1a2c21a8410857f05d47a542b7857e0ada542c0b7150938be0ba84d908f937563238c8c88fb049c23e44118e521f8439287850bba0d048288410943313c41f383d509c2399c04e80a70e2628643ab48578d161a1c42b4d8d867a31ca69dc06514f131ce34585dd0d8930961818510976b0c1c7e34bb38d262c6a5aac4a518e504862268120966312c47674b1b82f638fa578c4e516a928a610c90848e5f04f477e45a982d2375470e4533899a127a012c5810a6616a439780248f3313243cc4967926627cc8758a0292bb13b465545af8b7216ba468c4e90a0519b62a4866c8f3f0f543ab87658e26399a2ddc39706ea0f547ff8d3b081910f60b784a706ea027407e879e88271d3485343cf987a3952146c5d5015a40c2054c97501520a321c7c0fb1cd90bd61e783cd070230fa146c34912ed02a64ba88d10152258c14682ff060e24d40ee88d505ea3e944b0868b02de0cf41c786e712e6104c484813d05e60bec14e867121460c92209c33d02de049c14286d2871f02a44b188d1051a0c1c49a82f51f4a25841b1c33d17790a36054828d1d7d0d563ec8a5b00f10a36054896311a213a40ee828d0dce23544b9835512b23e9418789610d16317c19e890918fa04f481c435581f6432c66d87590eb61d743af877f190e) (q (ReplayFast.packedGroup 6 0xde61d6868d0d320d1434a84c7073a0de444dc2050ea3237c19d88c4875b055c34c8695075a0cec4d386950d1a1a64263875101f6081444b4751868a1a6418f889906062baa1d6c6950d321d4444d83ad134f3dac1bcc1570cfa1a3434a84c7023a12a408e8345063e0bdc09c81191d2200bc323837910ff0c04181887a875b0d140ab887f0759226e0ab8699068a1a541ce8f6b079e21fe181831f15d51d460ab80f101f60eb41e7c4d5027a068c0ab867d0d1a1a641a28695098e0c7c7a6826f1e9213fc62388b4875b1a5434684c710da08162548c4682af19f4077868d0d321a5434084c702ae07fc10283ad04ba19a457c820d05fe0c5c3a888f709c61a9c1e7894c8ea3041c0d388c8879f09fc785420d95f23d341628ba906020d1c5c5820d129a041c46743ad8d321a5433e81ff0d1a131c12e81a71e45081634c86950cfa055c0ff868d098e0cec12e904f06761a6434a867d02ae07fc34684c704ba19a457c8205020e2382102c699134107fe09a8f6b02aa0bda0abc68d0d321a5426381ff1dea24ec1808b2d075a2cf433486671e4e14ec12e8b13166e055c1028a4e875b191c82784ad04ba32ac7b583ce83ff1354644868d0d321a54263833b03fe3dac12e86691e462cf212ec4ad188d07fe19d84d5191204d433e868d0d2a131c17b82fd062e04d45958b65075a2cf43348f830cce3c9c29d84ad188e3c740868b13166e09743a8826904d609d40ff43ad8c8e3c8c72a84ad187a32aa1bcca6f175231243338f270a762e8c5ae8ba7075a08141bc47cb80ce00aa2aac131034e0672239c7cb19b50e462718681098e318c63c818708e61a9a077c0ef0d1a0e442aa89308ea73dac17e475196562c7c12e8b648aab1a3434c833b13510e4634c868d1352300c07787511666155434a868d098e3bd41c88ba102aa056c579810714151d4634689308aab415445e415b82b6055462340ef96c20d14077839d827a069c5b740ef89aa1a345b0813d034602f433e8bf9001203bc17d8fe304c6069c03c839116f63c1406b8a6e87230c044a840ef96c20d140d3831f0cfa38f45b081a705d60bfc5fc80090d321a547b5829d09aa061400a813d034602f405c901318061a3434b84d10d0213342638c6518fe08bc077826d1e9213fc2808c110ea232cc3338555073a3a4c6d98391044e091412383ff0c0227345e78bc88ea3005428981c9074a15b411380591dc61e843a8889b134e0a141c7475182de0ca43a88753197a1c6c5be887f116d31fe5fc80090d2a1a341398c9512ea31d60e4825104a617140534c658d1a0a1c4ba4c419ff2173a5dcc75b069d2dbe33e82f71f9e0bf25b0c4d5191107de3a6875883eb2dbc5c181ed03ee07d45b08bb914ea00c45924c038d1a23ea5d9c45f216d2d6e21f83db1b363552308c5a50c223b2a5a7c33f1da635ca5a5c11d1c2d1e4e343816f0f260c9a598c31102c5199622e84590cc90856018821521052c9610b8526865b19444b84243805e0fc2077c0150376008422f80ef09ae0cb4121432b8e160cac6554b23860e24e2232c4a308c92c3e259807718f52b4e0b48ee68a1f131420f44938926106c26b42c596b6143c56982c515f11cee0eb873b0b1d2a2e33c8c4087e303ac08d43a9964a2c8c5938b0f15160fc41d4802a9637054c8638d8a96071a6436a41af81123192015c02b035d2bde27190488bf7129c2fd405780da015a1bcc02b06f12b1e25290cc8b9712a484d458b8b16172a2f1c4a5203908861f085e282bb08840ae4ab18c76422a529c69b14a5166e09f8de6812b02542cd4a3994720052554c4ef202d09d613a8e3095330a4c7584a8981ce40023b3c3690ecd077e27681de950b10d46ee4a5f89e23e2a26dc4db1c6d294e33c9004948719fc63f4a3f89d23ea251ac4e51f45287e3608ce321a905661128159044d1f460788f9c897713843e884bd09763fd473347d189c202741fa8db70ef212fc3e886a8908b0cec86b48358b663da4416c1e905f520961178cc08a6f1a6c6f241af8a6e39f40d7438989d60e22410c48f207d201e259807502bd1f8e09e8f768d2317e434841858bf203046e986910d9638ca04dc4dd013604140c24741838a0c7411146e9838a30aa2fdc4331b91172627486931f511496274850911a212c40d6451f80ce28f228cc7a105be2db223accab05c211c2006c36d001a007c08c8f8308e911561888d38832f10d40cb431b82d2065210fc43521b5067e3d98eea82430a2c79b40b18ace322a00ac0b1101e20d409087f1033e207c18d8845086a087c00a882d220a2f343fc4015843e20d4058880f02421f9c006801b002a3524412807b00ce2f343fc80c3100d087e0cf881f106a02c4407812106362114142843506da00341b8852508b6147c00a81ad043e3b7c2738b1b0d32115442a85fb0dde209403d8f7f0bba1d0210fc121033e06b440f88350162203c18d8845050a10d43f8800d0a4a006c28c882d014e027437484af043e13dc2808bb3109a1724554421f86da00341b7801515320f2c1e4821f00f11ba63f8882d013a003400d80a7106a048418d8845086a1f9c00a882500f6114450f431b8fce1fc4006801b002a02943f1882d014e209403d809d085e019c51a419f802a006c0cf80c3016243b4407419f906a02c440786e902421f9c3f8819f0ff2) (ReplayFast.packedGroup 6 0x1054084842102de00a426a84c7043a141c1ce818503591aae0338eac873b131c346802902121054210816f043a140c21485070d021aac0d688a301f61e7438b878d036226fc4e1839d1e911aae451816f09c61e7438989b9137e13c40b783d50d55087625084a918d6228408e80fb04391aae519875682b741ac12e815b1ed60be2210c0290d32264c34c89790212105426383790d32134444c80fb196a24440b481270f3a1c4c38b8c35197a064405680b7198a26746028996882b105421084c70dca423c434460182aa0b02210c8db082a32d42104559862638aa29ecbaf0bfe2ec2210c10908421a045aa88f68843105437286950d1a1a6426382050f9a03c421488e1119205d433e8f490baa108471a88f08843049c3c385fb07aa23b460088ee882b00a447443ad8202239a084c68d021223ea1bcc6e5211d07fe29e853b195504260ff81090dca3d220ffc0290d1a2722084c3790da21b3408480290d2a1a3434c84c7075a22945f381ff04ba2714083821c875b131c34683790d9a423c45e43798d1a1a641bc89a8873b1b442ea86950d1a134426684c7188e0eb47fe8387080a025c741818302321c4c0738beb0efe127c0568d8086f3050436886cd02121a5434684c7073a12a43e68205075a144c7fe8379082a3aac1c38600882b03ec368868d084213846858717197a280422184150a66048c66289e0884317e44f44379898e0e7425481410d1a1a5410283ad1ffa144c36683790da2175408480290d0210242108c490bda18044dd8cb50ab1180625484d1099a131c60084051d06046400880e71c3515662ac891e8bdb05bc2708a5f0e26342a2acc12702de360c3c38713096a342a210c513099a131c7488cab0022039c1c18e1a875b131c3468e99001a1b4434a866719663a442ac80e70a650e76346810906f20e740a0811d01f600a410e8cb502de03ec36685d50d1a1a041d689e11802110c21089f912522f8c4f6442189ba2df450089f114be1c4a1d6c93102de03ec09385fb198a1c3c6318b7d1ce90e760a0811d01f62bd21bcc6cd0d1a131c21485ed06f2140c25784350866277a10ec66904390de62f686cd0852042407d814100521a3426387cd0a060474334848d094212bc10e842902de03ec34684d1196a0de421080ad073a24bc21d891a873b049c0c887210e46318c65e818301a6051a1bcc9ff0876275a10ecbd115f1055e33e8e3482131a344c340298d1a00a44c3869900521a341a2869509aa131c33e8109191204f40ab821d111e06145b78e3d13023dac4c28205086a260c07e8afb0a022bd210ec4d50aa9055e01488da821300a446d821d02ae19f401484d112160424390831b015a2ccc05b89810bf2108c28086d88213138c34a868d098e318c65480f10212223c83a8205130504262718c63195203c4340816f0e9e0c9c6ce8c7909ea1a5434684c704ba260c2298773045e025c2688681098e1aa42cf83ef12b225fc12c8405187a307c37c40e581ca009c084829e843b1a64014897882af1a6401489790676242a077c2b915f5011e0d38926805300a4077868d008e118432883ac808f055c02388b501de00a410e834d0eb6055c34c804710d241cc44c40478d3203bc0148047043a0d345de8759186a13541bc88e10ec623240c28f130dc223c421a88f886f30d343ad8c63068a1a5434c84e3215603ec685891115e63dac1ce421d82ae1a6434a82ff06020c0c7a7887a82af011c01480ef0d1a1a6434a8681098e055c5d08301043a3bd4467421d97421a3410e8379075b19a45dd43798d2a1a3434c84cd098e12b412e8f6b1a12255a10ec6950d1a1a6426382c7057608344d0825d0cfa07fa106cd471c46429a0abc2ff02aa0d3412e87590eb6268447b874d18c631e40b7832509c634ac6b24047966600a626a820d19120de40ab83ad003a03c426a820d191219f40778699068a1a5434b84e300520cec0b48601101e1e7418190e7024e1c4c6318b2d1686129c61a875b063e01644cb81911c7a15b478a8cdb13a500a607784e30d321a541d68f6b01e2087426a820d1912055c33e83450d02131c4378303165a0c7c0f5891102de351c5a187170e3a07743a387d516320bf402384910272075c74881190e6a191c01a872d059e1aac0148a8c875b13541068c8902ae1a6456683ad01f621bc300c33b11310f3e29581e91e990eb626a820d19120de646486990676238210ec4d5041a32240ab80ef0d1a1a6408e83790cd208721bcc7511cd621b419d8896843b194457c81070202217419d8858841b3ec41bc813d09aa068c10683ad079e1b3428084ff027a03bc3468699068a1a5434b84d509a2131c0c2839d1fc62fe47b58009188e0a1444d821d050e18047018c40913719a45c58b850ca210d44fb43cf86f20eb409e84d503463d24133828517190eb61bc83ad02ae1a341a28695098e0f3c1028669179e2f521e7c13d0d2a1a647b58b6e875b0de409e815701de1a3434c86950d02131c27f83cf1ed60eb21e7cc470cd222ec5e78b5515f203ec47a43ad868a2dba1bcc157068a06b2106c1570cfa03bc34686990d2a0de42308651023a0d1418f866904190de60ab837917f200241d686990d2a3dac44d8beb1eaa19f41a283cf06060c7c7a68a6f04de098c7a48b7b0a02035c76e489b8d2a1a3434c84c71135))) (q (q (ReplayFast.packedGroup 6 0x2ef21b2c8f7124e0d047348a0b0e42138c3a788a4858f00bc1f842c383520d6445a830d11ee249c1a08e6914161c84271874f0b6d03be4c180ef1a920b0c37583650e590b0e08e86691a922f74189807f128a293a077c983023a0c8416184e7058e300407785c70d661adc51c84cd09a21a3c33585130a36295c2a4840507fa423405180a109fa10fc3d687c500220e9424f82ef1db103be07783130e590b1e1ab86eb116e28341a08f0115e60ae45d042c38352249a077cbab15f603bc16382c317aa19b45b3435f868a3b640a4835e83ef07dc1924a5f826e37ac0d0456f83ce19f46dd8efb0ade09ac0ec41a5862a06e441e81a4914b22942dbca0b12e231e463186870b6d229614489708b6f351c35388a502de16dc194459b8b36308245bc68b0d0e283a022c045116d291e1ab8b3293f30d645c145b7845e27e20e5d00912e101ce18e81cb00e516b62d685b6948b028c797407380e6088a4ffc6930542290c19782411551109e213801493f3318c63c81890d52025c79f49ed88963e423ddc52b0b8a3eaa3d4c9cf04a51d46852897086f71b7c45c412989aa38fa07cccdb0ebe1c1c3ae8cbd050a019c3d48cdd028a03843a88565024a04a407c837a8b031bb41488e2082e706ac1448f7a82e32fbc2c140e5834e12c470087bb005e3a82022c16f214e138c6b28d471b3a34ac0724023824e0cfc341905f0c96193c18187590eb61d7463e8c61186a412c63c8cbd08f219d40b88173208641246678a9b0b02011401186f68e2309fc1838065069e31f43ae848908f21c423d4c06721be0d4a195c70b0655164612d82511ffa1642385c70b08e91ce674d8dca8b57296c3dd4477868231ca195ce9b06563cf423b42338a3614a43c3415f8962069c098815e83af139c6804001850a09fc2c2852f0b561ea43998739046600040eb485f95660b245564417806e149a196c32d12b10eb620b83ad10bd21fe43f89e9911e2c8c4bd46b18a2e2912277c4ef0af6425429d86b081df03bc5cf49df8bca09ca3dfc36f06e2107c00a42a7854e1efa232c4d908c9154631885510c691ad6276868f0cae1ad24ebc63f05f917962f780150bc9274e22c90ba939b0ac417e47a38a3a19fc3d143d19bd60f424e2c1dd0fc5269e0608014925f04d40b1848f05ed247e7c78d7892370d0482d49138d1605d41a08d4b1b9923d672f857a91cf3b5438948df800e3a9a46cc153005e046233dc03917b117d61a088c88407118c46c41f98bea19ec65841ef83de080c58b41ef83f22cbc0f78b1483f307cc0fc8b1083f73ad40f981fb149123160328860914b03c479d48a18cfa04f45a282fa91371a4c44bc4ef1ba1092e26984c904963fca100c8970402081c5ac489796fe07f45af47378a5e1cda2c1c33f1ae619cc33a847f0d0613cc271816918da225c5a4872118f21dcc57b85830a5e0fbc39b489782d22d3a2aec4390b4a1572342c6851bd21aa23bec09d0e361df46cc8e6687e304741f882e4911b04f46f6488b89c635c23c3cb6d1922310a3b1c10716fa1d4e60b8e5c8ea3129c3b88cbd1b820ec236cc5d306ae1f32368c4ef08051b2e15586448d1b13a477844eb89d635522aec4bd097e34c41fa452182de3f9a236c663195d108626884c716a1105653a8a61064629b2084c0290dca055c01486e50a421b442ae8415021210840b784e3002a1a5c23680f1023a1f340c3871d0faa3754302cb6d1fb20e0c228446d8c0a00a465a86e508da1b442ae8415021210840b784e30d2a1a3426382050cfa1b642ea86cb179e42d445a89f701f6061c39ad0b30e251b2e26382050cd222d407d8b0a8c0b00a4372846d0da2157420a8109084205bc33e8e350ca232d437286d90baa2df435688bb0e2622c4859886e88db15744478109082a1084014855d08da181407e89828d2f1a5434b8c9519d11816447816f0dca32d448581271a8e1c4c61a867d032238d405b898088db00a42108415021211b434a868d098e1b9465a8205121603c46a38713186a19f415f8e35130111b601486d10aba1054084842102de1a543468699099a131c44686e5040a12a43e68429148e0e74236888b0dc632b475580e70cfa1b2a290c6950d2e146c29086050aba00740db81bd0d2a1a34263867d2026124462386690581153e0b784e31fa23592043c54f010d1cb603f894514f11b8e2548e908da31b8c01446cd800a36ba365c4a9040a41ac3a9460181f60c146b1455d8052131c1bc4417820e03ec450421d800e36220d8c135029f41ac17e4029882a04242108029029e06c44bd86cb0d2a1a5c3468699099a131c37084b1103e206c4e38135043a1c743ea84db1aca3b2c4e18647137209747ec8f6b082d08760b78d4716fa03c412e89c2836315740a786cb082a0424210816f00521a5434b868d099a131c370821d1146207c40d89c70f3a1c5c38e878d0faa06c46b28ecb1386191c4dc82051d263a447ec80e7082d1576014897a882f14ac15bc55d05f9061630082b682b706dc2a586f91ab214aa0a7c68d082a04242108029098e391c0c284b10e3e2f9c2818417089210fc36684c70d1a1a5412e814f0d32133433e815a8d9b2f4470c441789c6133436689b71226364c4de841712ad1b3621486cc882f17e420b8dd28d9b05bc4dc839d89c6399c2d2809d1bf90616014897b0d1a) (ReplayFast.packedGroup 6 0x1ea4506833f050a440c3bb89f68f53270c1a48ef514162534140886d1342148419d87a913d521b677a894d18b63f044c185d50bf2411435b89f68f5305a45698fdf015a38344fb477782d242741a78ee70baa1d6c0568c6320620de23bad065201e2c7a396c4e708fa141236fc33f1fd51b5e0b4833b1fd50a3684e828d1dcd1af682286b7a1661d62301c3db204617cc2fb8fc30a5616c453e456d9de62c3c33c856c8703112453e4045808a28121bcce6713d5011645a84fd008a0de44d085cf09fa01141bc89a11ace28343508927024e0cfc054900d06060e021bcc603124e0d24506868b067a0de417f8307129a04f40ee82fb0e8a19c46a04379867a1a2c1a68759190e363436289f70baa0304818837913d5180e64f8c350eb20cec3a245cf8d424294054459b95961606573850115c511de0608e8918090e06804898286f305bc7e441cb8b6204f42748d49089238a4682852b07ba135c1fe81990702166a07cc60d0f661ed43bf8c791946103a022c02f03961af437789c31416281445a883b106e01144d090ff13d630044ec843b01f20c0c18389831f4a2532022ca0b0d06281419e8045124e43fc14289eb18ba17542ee90a113ed0116271907b008a3b5430187c92091072e1bc8a0d1416281445a81cb17f6249a0e5cfc10baa05a42fc89f7086a360c0e584768a7310ec07c44fd805e270a1bcc9a106f22a4450543799342282c017816f13d61a1c1bc89c3140a22d4506892709ce19f423e84fd050a04f433e869113ee13c427d8cdb05fe0c1c7f1894c89fb281421a869113ed13ee09e84e30eb21d6c6318c7903121aa404b859f08060f4c26884d30eae36ec0d18267144d11f609e867d089211f464490d90342133c26a841d189613ec24f447d827a19f4224850109fa312c7a484d521de14ca1bcc02f1386281445a833b050a049c831402f805e23da077c7a917fd022674f8252805f0de404480ef0a863a842588e01005e047c156831505e600440ee8f4322123af21bcc1ab01110a6670a8da9193503be0778581011106963898d9c81df03bc0d2808881df03bc4f5808905320de44928ea9133e027450383e391ce36721bcc0ef13d6243c04483791d5210e41ce89a286f303bc4f5808906f21484754892886f30a6448780ef0eca27aa14cc2991d52022214cc089053242a450742999342022407789eb0532249450490eb06f21b944fa84c70dad0a66077852113d5022647b847d0111067e0b48bf6811302240cf86ed2121052661a8d788113067c37680890bde406c0a48291088e18c4319853921ea3cd414c8dee8113052404484c70992302c87a4089833e1bb467280ef13d6052404e829121ea08d414c8d03065e251403f8a3d1eba02241f180c2833f067c23ed0ed0291067e2e7847d10da067c459437b813a13841ea8b730eed067e07789eb02921bac274837b18aa21e414184390d261adc2cf872d1f6a22bc5b9819e8b9f11f43758c5509d203bc4f585cf124a252c0328a5913ea3ed453045cf82921bac62a80ef13d6027434984e90d6e167c36f84e108721cb47da85cf1256248448083d50bba0a0c6c283f48e5b1bac62a872c8b9f049c3ba89f688fb282c50280ef097627aa23bc71314d905260a484770dd613a40d48e2d120d11de0a4890f13421bac07789eb08ee351423e886d115210dc87588af0dbe111c45c834117b511f607789eb08ee02746a286eb08fa22dc48b85cf124122de23e847701de27ac04e8d450dd61b7c45b87659daa1d9245bc9eb13f6276c2e7c447086e019c55390c914fd11f623b80ef13d6351437590eb116e245a23bc4e90dd603bc4f584e108fa21b44598477115e3ed404e86df11720d0455190c918aa251453d447789ea0f5421686df11721a2c2ee84770fb61f743b987851f1111f623e84e90dd6173c4fb8fb50dd6249c1a089d900ce315403f8a7a88fb03bc4f584e108fa1b7c4af447d8d1611f4493495f925643ec50445cf8dbe28320a4c5cf029206a472886ed120f22d407789d913d602740338a95219229520a4ca0b0b9e26840d480ef13d6052404e85210a9e285c5e745cf916a03bc4f585cf141613844b78aa9061a1bb404e89071db2257a483c30d1b3a1c4c76a8f31120d243e0b4816f121d173e55480ef13d602743768b11061a173a588c91f14192aa607789eb14162684548c521140925be49389a11c12260a2e7ced91d39052607789eb068a173c4b78149152112ee2d28439097529b63ce8982923f042462544118822326a077c91f1a9203bc53684b11d420c54700802f0a86047c00882ad189e01f2536c8f7123e03bc45a8543023a39ac4c14a6180fe29e248fc0ef123e1bac867834520fd247e47b81a9124e03bc50581ab116a29840d584e302d20d144c1879d0c021c4c0a4894d186a08d414481dd123d29860d5834520120522077c0ef13411ba67c68c4f1e56090e12186e8943f1c74323907c93f310cc5e540458d160d0476a86c50e261f243ed87df0e9e1c9c6e68044916f019c53c8c5500fd19ee31a83fd0cf6100a441c18311060382072c31503720392077c0ef12e122962ee8a1e858727e45de40ef82e603bc161868f861a0d7e0848f52858703bc372835e81df0b0c50b80ee858703bc18682c306cb1bac76c42c3941a06a4077830d05860d9443685b78682)) (q (ReplayFast.packedGroup 6 0x1866538d6700c2047c0b48b7d18c61d6c38980291f82156e2ea8ef50bf2156c4a788b72099156e82290b31291047e23080850cd2018408380291a5e12c408487f5216a1fe4498892d11163b84142875b0f6a128c82283531232240c17f8077026a19f46268fc10a6e298c60f82fb0baa140446f8a890ab635bc08f8ea5123a00f420082f509f6162a030cca71ace02144c28285005234bc4858169100a200425884dd130e04d47e08ef50bf2175449c898100c202dc21a90b3030e1d6438087d0882727bc8228946877702748608be8870319444454085869202120ecc99d21d6266a042c0290622137404281d90f3e19f409a8ef505ee38f414e88b706520cec36b834f013a1d6420989f0865324c448e852112590766042802909ba04ae258873502de3b3c09a83110cfa3be477a88b705ee0bec14e82a5054604ac19d834f0eb21d34853832512ea1a042b7412b8cfa0c4409a82fb03ce07a417b82a3054a0a7425884e702de1e7c7678ef912621a1c48484fb0ade1334268853319660374389874d065208bc0ec826504c640c41c0906a81bb139c2588ca9172e03c404b83bb02c502160148c5b06221e7c33e89a9122205a471e89a5010a3f9c4cd40858052316c33e83110f3e244471e89a51dea24ec13f81691012203426e87cb0e321c1c030899d07b610fc2fc90230846265c056843b20ad018638984f508a61c743ea86850e321c1c61a80b72166389421a8b6901be377c2ed812d0256037404280610b991f2e273867d062204d417d81e905ee0a8c1528c5b0f3e24440b484b11d9e3be40c4818712c2025c07884fb0ade058c26885330777100c21f83ba8f3f12c476781350cfa3be45a947358dc233220fbc1f7069d1c2638490568be313c43cf44fb8b8a3aea16bc43b086a24648138922805300a427d888f05ae22640b788af0e3a1f541a484db117913ee01482d7113205bc33e83491c7a22f445d84fb10de0cec1428fdf0a422b4c4588e63115913ee1a488bd0d0e19f471e88bb02de1f943f3813d0d220a144588521086a13c4456888508fa139c27d8cdb05fe17c216bc02908c2359c45e82d7023a384444742d7805204a68048884805304a416b846101fa047401487cb0e2e1e342f184a5069222cc85a8ee10f4a25e2014c345005219f409e8349189619a43708acd14462be427f8501179e2bd421d8435219625f46a7898085af04a46538fc11ace17545fd87350bf20b5a39ac4a5130e24c40b486e9a1f232945be42d7894a3b844c2890b130205a439a88ae82533ec409486e905ae0d2445946e98252137416b87cb0e261c5c6318c35197a1e343ad8ac706e622844968cdb05fe0c1c37448a181fa129409387a51af2051c05b805900ce26747d689968dd31a8423089030dd2242216bc1291f4a402416b830712691f2e07e84dd0e2a061c0b4891085af03f425284dd05ae2a6c48442d78e1e32f4631875d030e0d4c0b48f0d125904a609e834917f604a450889a90e2a318c3ad828506a60bfc1838fe312a104a65fd813d0252312c7a484d5034604f47f7826f10f20bfc480412982522fec09e80fd0cfa1a447f7890105fe0c1c450894f1292140421a8af482530b4c09e82d7189604a47a442d3827a19f443c82d305f90b5e09e8fef0cfa1a442308eb317f6129426e890105fe0c1c17b88a11276253c4a482d71d5e14042338521086a29dc3e58b62920303f445b83530eb61d746318cbd0e2a051445cc065127522de142827f129d22d621f8d54916724c43d289a8915f13745be8187115303f444748798cfa3b32436d0fd026e00541e8483d89ba060c5cb80fd11310dee217837a83f707ec58c483984a63e1412b47778bf2005464a42cb820e194416546fb8d0a1d340b484dd08a61a1c7328e1303660dac37d47519a3a2df20a1ccc50876050a2e6d0410d4d0a0619d8169030e1e9c106871318c630d43ad8c77069a0d3c09582810b9919ee1838d208b071c7c26485548a5b1a8427ec5c901511286226903a8923019c21980de86f301147d884fd008a17f40178379116a20ec41b8927141a049c19f8e1d0e521f842c18a0b09d21b9c6a28d3313b2123c24884a10a5a17244b8452d941a249c19f89a112260a7429682ff060e3b1c4a6452d924e049c70e8723197a32840a580fb00d6260c4a6830f1d8d0de650683790ea214b22c0c303071d14b61bc8321107222d427e8045179a343c4b882350516402408e89830cd203ec86585370b0209fc4a681dd13be14b42b885b9039219ec12a822707ce369a06cc30700ca0d4c38480d886f313cc41c88b509fa01144d0833d0d1604f43bb86e71a8a27640338a7b12e20de44f590c91d0d1dde27e89a102de22d441e8839008a282c271897105161ddc13f894d0f52047487489828f530774145830f1e56313c2b58571054a14ac11c89de8eef3fac1a78b911642289404b809d0eb213e4280875713d60f4c81d467b8bfa27ac22685bf15ba2c142c7c5851872163a316c62f0a0218b2277c37f1fb90de62de828b1a8a13a42268cc90cf6154431a8631091e134427785711a4607744eb85e4808b281402284b1005e270c3bb8927008e34bc4d0816f0f522834345833d050a31741a785dd0eb627dc6318fdb06f11ea601780450eee249c69789a1008e12c466a8a0b0a421cb44f547779386) (ReplayFast.packedGroup 6 0x27427c8757115a0f4c25041438cf60ad40a184a5010a13744d48847109605bc345833d0e2a1ab438987170e9a321c3c68327064a1b0c36285870c7219d428841438d02192425280fd010a13cc26e845307d212542fe876702de0cf438a846706120834389871d06d206d40a147679016203c48787a90d4b176c49d449587d203f40428029068a1bbc1b189a5121e1cdc49d828717190fa6252808509e61374229896102de0cf438a846706122ef459987130e3a0dcc27c85011e261f5424a83e912d5050e64387d51ae6050c824446b89d20f6c44b85c7087e191c1fe837308d519ee8048fa5110a3c4407e85db1269194e08388a88adb242c498886f09b71a0c5aa43c3867e2cca1ddc31116a50e9680480a881670c94058c6c3069a0a74338903c810b00a4058893302d2021445f84b1016626245be8713186a0eec50983c313e643ac3b18a0313c617bc6a283a51a3d0f0e0b48b7d0e3a1f5438b878d0e2630d408384dd09ce33243738a151dc2194423d86a508d638942cf837317fa280a1ddc029016224cc0b480b313122df4631875b020e021445f885110aa41144a983c313e643ac3b183bb1406278c05684430ada17cc60443c3805202c449980b3131205a45be8c630eb6336c17f8085117e04d4142834f208a254c0ee82fb0cfe0cec4d58c4f055e1c5c3c68713186a041c428885509ba139c4bb8235050e13ec1388273015a17540c890b308f6280c69a83db087e367a1d2ca15015a3b8423d8190816700a40588933010a22fc0b484dd116626ac19d89770166284c1d289f3013a399c36b87130e2e09fc61a877112a6065470e8f2b1e5a033c06585631a36278a1d2c029016224cc19d885110aa1374230844d09ce16fc036895304fe1b5c5698097016e3554501406d8b7e139c226813509623cac7c68f2d0ae215ac1e1806d0f3e0e941fe84cb07ba2a2c24f40b3805202c4499816909ba22cc4d5833b12ee02141428fdf01661b5c5018a15012e027427489f30b8e22d20b0c5ef0ee902160b4802909ba03f43d28127010a061c4d589890e2e3e9465e867b12a502c6014885110aa1374058810702c212c40d38767135632a4631871d0eb61f5488084db0ca51d9e69781608ca728546a18a1282c302c408382b50052213c23088bf023a12947708a15219603dc50986e71a8a2c244f1844d029a27ca07bc303094a041c26e828519b60e3c3e0875b00ce016c0928c631836060c2f18ac70ca61d9a058c02909ba11842298921135605bc07b88bf0962069c0588a13066e350c4f98a151cce027434387131252280c2238a8f1a6e278a058c02901ee22fc0d384b1026224844d5816f1312214442a84dd22021d6c3ae8c630ee232a473380f113e6057c0b084e71fb6352402c831d0a0a280c4f189530852128c05840f7805224844d5816f09ba114c07e84a50e2a119c35687130e3a0dcc32387d501ee24944f98fe913c6351469b8a1514061a1c494c4f11bf524964ad844d09ce280c2788495142a1b9c73f44958d0e1aa43ab859f03970f4c1fe40f7805203f44c48a130e6e0a144a980f713e6027421c888300b23e344bb40f7805224844d5871518c61d6c5098cdb05fe04f407e873712a6077417d867f093212542478989189e0a9414287190e0e1c5c65e877109ba1294233837310a221541a284e701ee072c2d889e300ce10ec06f88831b72025c67f40f794261bbc600897713c603dc7954921805226240148d2f117e03f48048fa512a63c442ed479b8d160cf408384dd19521c4c3a68bed18c61d6c64386c3069a11e415d879a922f04746e3490f901e202c142827f134a1ea449d4907867a0cfc488490182d205bc48848dfa0122422459c029115f40244bb48a18966320a1f7c16f0d0613cc26e84530eda1dbc3ab8c6318f236741f790488f9f02743a942cb89ba041c7708651094633643e987cf0e361e3c3a3818308d60b2c166809d060200aa1c0c3811bed2096033830316851f4621b80691d591d4e3a981828df70cf4579446986060d4a0fbc16f0d160cf40fb43d98bba44421b5c2f705f60a8c0f390dc85031b14193827d104906ce19f8d2c82871a142344105828e034c8614099a1fe0a1434184f309ba114c0b7833d22223c5c7f5834f0bae17642ee86490c9a02643ac874d0eae06cc1b583d881ef158c0a140b382de0a1426e845309ea0a0419d86d7020a03dc1a78ad31fbe02643ac875b016631e437d47b5867e041c696479f89ce2d6a3bac43f0cdd1a0626e86808e6f0c1c0328d2719b51cd605080a31aea37b2374c4e704b2101420184490df11a063568d6d0bc5176e18380651cd90e0608383808b9b05ec605458b8eb61d122c4c74d190e1e343ad8327064a06cc2c48639094a1374361834d0cea3092234c67507d61cda11dc4dd0ca241843aa411f827e1f1437a823a810b05a425286e880c3396c2344029805202140848fd68053021408f806102d22df4631875b0e260424014855b1b7501861a4811f020e0214030810900521184334858b034e2cf45e782850ee9162e85a89310f4e244208fc08500c200a425884dd08a625e40b7811f0dc217ac39a898112fe13c41ea8e6721d61c4c485875711021a1c4c3411f810a0184014811f121615be4c2828502123f54781411f930a25e425881a71d92261c290872d12fd))))) (q (q (q (ReplayFast.packedGroup 6 0x16cc68343b988fe1b0a1dacd05147d0e9627287a102c6296c1dc807c871f14dc198ca4303c7308c198852a807708740f18a5b007608a21c0c0b7086a138c180904508e6377c3ac43779c161bd40eb43698606177c3ce4355824e0c0c630430b885635fa184c11307110be63bb8cb0859711641aa42c78c8e36d211dc33d20e6162a10ac28508d1083623f8d72839b10ec66541cb828a12f470f870c82970194183814a82e302742ae8fe6829b192c37b4143a02231f41a6848908f234a207bc4591ffa163204cc55f147632b2042c373039501b6251842b0b750006042800102d20cfc07b809920b60a14036879b047626a444c89a51a8a1b9c258899719921d8c4cd406d800203dc0368099050a021419f905b02d213744008805111e25e44c2809b09623b544c387130dce399c664897e81ef0214000833f02d203dc11d87b516fa02a413e8713186a412c80c819481ef01b426e808500022004402809b130e02a42e48985050a440c4c0808500020cfc0b4806d09ba1b4c1a78feb1dce12243ac809d015a321c363897e81370cfc5a4907b018e0a140b8831a8003021400081cd013613a407b84b1034e350c28281430f36202c40789a5191244040b38750828701b404284dd12f226140b7833d050a44447f585dd013a260421f897e81ef01b40428461023a194c0a1879b1132202407b90cb134a3514373899716120534226899a828701b43298461023a021444789790e2a0cf46318b010eb61b9c3a28984813700040e6814301350736036808512161e6c488414380da11843348085034e2cf465b90b88137000403684610cd2021408e865315f21bec85c400180da118400084e90052050c697890b0ff21fd409a809b046a17246068e6f125a059c1578b7d18c61d6c1a9904505fe240c41a828701dd050e000806d013642942e4890b0fe621bc07b892c81372874000409192160c0c43740298d420a1405490a50b9224b2000c06d010a00040148d2f121624c41658381053a0bfc1808c4f120500a6000806d005211841a2811d0ca602444c38847117a0c0c07b90cb071e026c2cd8065051e2542048c08500da15b43298461023a00043348029068a1a0c7138537012208d40e6809b05162b942cd86511006223c4c085db085e10cc49c814312fa07742df857509de277a0e6c0850d0601b43298461023a19a401483450bfa43fc377814316162b9c6008651050e01fc618887f063e29ca048c06d01210006230806d0cd2021426e827d050a09fc04882350002261c49888491422254469788bd1c4e14dc68781dd219628040568f3513be17542dc81c90ae2153483b83730f122b1a000c27f00da02140008d2f1216240c165829d062e313a000c0850d0601b4048827f050a1184334802909ba0d1408e86530ada2f347138d0f015a02f404d8001028602743a981830e261c743bf87d520921a9c2cf8651127226044be83d5085e3e4c2ea840e828725fc5aa88ac800301b43298461023a08d41428085068a0f9c2df844d028621fc1a381dd15fe2b6c57e800115a9050e3298461023a1a0c11a827d064213740a1831f03ba3cd42ea81cd03061c4c38b871d190e32f43ea86c10d4e12243288d21111d073613e809701a2035412a821514ed050e5768ad715de14bc2c7409b8cd21bbc5e78b0a812311843348959015224247078d2f023901b6048814300da0266042833f02d2137464c909d1dce3fac2ea80ad016e02744ce9031133501b6042809b01220264054814300da0734373833f17790736142813506220cfc4d288b70d163c040ee8f8d1e560a7417c80770aa60732036c1430122021404c80a902d2026c23089a91092213476a8c990e260a1413f8e671422254403689f082870e9404cc08501220cfc0b4809b02820ad427984dd08a61a0c5a4860718da41ec04e80c70c9a0a1413f831b06161c843a58c790ee61dec6f990488123050c04d808509e61374230845301320244483890112622444054868b062208347f5834f012e02743ac891d0e9a1d5c2e3832707a608bc374420d88c209f4142827f125a240c6a286e7154a24647ba8bc106ea247204cc1430136021427984dd08a61a0c1068091120e24044888099125a0b1c481827f069e3fac3ac8097013a1d5c48e83d303690b1e04c892d0fea1fe42308f2b1f1a01b4796856300b2247448c83ef086e128c1da4091813612c409881a70622322477781b901820054048420d8d4212c40148345041a069c484420d967e1bbc19b91068287026c69788de81370ad404284f309ba114c0a18169067e026c33d88990d163b5464c84830e260a143b98885107a399c45d83d3012e22b40dac4e70941026e042833f02d2137407e8c85024e39a483a85a90e421c8c6318c1b197a026c5638cc50a6a0ddc3b487af0caa18dc3398bf08287021433d8143036a21bc44c813d067a2ef43738f13117610d421d88b108ee22aa0dac67b02861a8425280fd010a1374230820d015206d40b7868b0e2a119c18486ad0e261c5c63183690b1106d64878b3315e606d47598eaf1276019453a420d8cf6050c07e808508c20cf450e890f0d4a06d6143830f038a3e346278ae105b60b1a0a1c67b010a13cc26e845302861f943f388bd11321a0c0b7833d013222ec442828b0f5221ec13f834f1fd62c845c88759012e) (q (ReplayFast.packedGroup 6 0x191c5b683ef1d260e3c1b983530a96305413e8fcd12d9036668780ad20123e940968f110fca03643fd41d9802a3e1c7ab83e5199904b668780bd017205ec09e84e508b20a84840865b0cc60cc2094c103002a04f427284a9034e41942e981370fae3c746a1844f046637aa06dc0af1f62040c27284a901b626ac4f988bf140605bc270809d085e399c6da87190e3a191c3bc87d51f7642f450a83731a8a198423889e3131203c441240db815e04f427284a901b622b44cd833d016627c43738d4513a2019c53d807f2192296c1478aa31b662e440638ac281670cf4345816f20e641c43ad87db0e9a02ca06dc0af027a040c27284a9013a02c43738d451a86140c21481291b6a195c32e8661161a1794096816702de068c44c8997015a0c2c63480da825b0f5404e84e109e6399c38987190ef242f41b98471043a0e145108aa315561afc3ab412989ca12a4458899d13aa0cf40338aa314f63a0c58d8a348163027409e812902ce12fc0b781a3113226a44ce80ad0b0e02c4381818312c2349407d890f12f104a62708e670e26321c05889a914021a2c19e83b9125102c638e87d518c61d6c38c87790e26321c3a6809d09c204f43418cd90c8e2db41b98c15133a0cf405890a6820703042f784471d1503d678e8a5e815f04a40ec839d06d205a420983491a7a0c6c415882713de27cc4bf8285067e440c0d9909d069e1b4c77389e701e203d408185d50bae17643ac875d08f6121c244812d015a02bc3d08c09190e1dc4361837313a21a2421d83af0aca1bda18dcd3d069205a4733871918c61d6c18d8a1310aa21444c48329208a254a18dc1691cce1c4c61a809d09c20cfc7f5831b019e4382209c4271f823bd462d85d50bf2177c25089ef12fe279c35b8412884f109c4f884fd13e5109e0b484e1013a109c5088a15050a1b7a213c4e109fa05c45094369873a05a40ec8129084e0d247e085f90bbe128445689ef06d225fc804896a8943138c875817113f9109e09481d9073a0d140d6818d0dde1a842a98427078627ca213c28502d2139425484e1013a08347f5833f0b3622fa1cec1d902521394254891d125a13841068171012204d417f891d013a1fd43fc84e5095224c469e890b0602240c1948719030603c4250816286533bcc24c8693025e0a1404e843909521c1c5f480e1015a016402b8fbd02263642106c09d0872138466d875b0ec2318c2dd41d982520764106834906523bd445b839d13e226a4270809d0dad0e76271858d134a05c44cd4329868a06b42e98429065227c4456858b13350ca64808e670e2630d4194842711790ca61ce85a8841b04a40ec8901041a0ca4509420d9202241c106899b06e227ba106c4e10eca08344d24329935627cc142809d067613847f5420d850a3fb20ecc901123a244449684e1013a0ca414283491fd6241c49941299f620764296820d02d204a47d881d915e2176c4f88a1509c2027419f80a90516177c7f585ef04fe3cd40ee89508bb708340b48fb103b204a409784e50952138c27e89f310a2259c733809d07ee17bc2cf8977051608d479b84691e6513f62718169067e31b43418647188603c4629420d82523ec40ec891d041a13f4498420d813a13847d8893309ca12a41068923085e36d43238cd90fa61c6c2ddc77d1b86060a106c7f50ff204bc09a84e50bde111c1069015182504be086812e841b111c2f78fb1126613942548459123210dc670859f12120a2c79a862f03ba3b02094c20d068a06b42e984470a9a3ec40ec85df12ce13943038c6d0b76191c09483ee841b0d144b481ad0ba618643158447089e15347d881d9123a24cc498891912460274341858712121e0479b80ad0615076610685db041a240431b86391a8a3edc69e896703b224044838ed5222a1d943ac897f13ce27441a682b9081918e64f889a9142a399c19d8c63090518de0a084ab135627cc19d858d20e61a1c838809d04fe1c843ad874d0a9e31dc1a6902f064912ae2728c6d0c8e310c25580f10f56427c4bc45db826a240448e89111266138404e89070d162e5c7f5871304fe1d346438903064a1b0c18b829d0ce23b1a106c3450a9a25a40d686e10ba6111c10685db0bbf27c48758a008bb7259c0ec890720e6120a106c901123a244449889331246241c1ea820c8aa728441a48553142516ee271909720de31b22d4c9a50b1622ea2cdc303060e26247d28952812321bc0488fa5060e240a106c68309e6138c83990710fb608343ab458f8d3212a422c8fdb035a255c18481d68b1b0cec8398bb88b1741cc3908c9e8b1330d483841d783ae0e8c37a409b89c6026a2c3c4e318c631e486281648adb0c0c07d8cdb0eb61d746318cbd0306051404b806713c630042248d508abb13a428183fb0d65154e1a2854d13de24b445d84e1212e03c480585348a9b1b9c4b44535917603ec4c24511916203ec4c041d983b22442277c28b1c05103664d80b708660e5c390872518c61e1465484b50819079e089813503ce297a250c0771bc1079e0988113021a055486e81e71eed112e22586da892b19fc80f447f862e20e2234ce831d360952225c3df0abe0df4225810d00dd0c2e1ea830a884f26a464f893086e30a1464c436f86de0dc421344678d2e1b52215c6611ed9103e4968bb512050fbe1a282ff10fe313c78f8e9287d3) (ReplayFast.packedGroup 6 0xf9c0008345035a21bc0488d490a722462031c67d1fb214dc17c405d894e03ec34184f309c61e745a18d170e261c7402e8063090212240928c870faa130434286c119b20f5c2f0864f0299016e00184a91202016c1a4878b012a269448889ab050a440c483828d1339025600184a900b61e2c1a4890109ca02bc09a8d3d012a0cec091812b10aa21441428fdf069e3b9c50187590eb61d7c05683db087e180c3ca874d18c61ee41e0903113c612642ea843b0c1e18342b3859f12a60c5c81b80dd053a12dc5f6412b86920dc4091c33b1426261434584831daa3c0464c8c630eb20a7445b834d206e0ae43388183018e070a04ac00300b60d24057813509521e2c27287f90fea24cc4968095050a241c21f860322220d3c0fb89190baa1d7c14e843b20621dd438380ad0932415c81b8902815f12a43c58901068a06b46a48fdb012a0cec057837102d902be50989fd1176277464c8c5f20aa103445b897305fe2614078842a812b24cc4968923120e0a141ec405b9202000c02d8095015e04d409189a5122226744d484ab016e10d427189ab1dea24ec0958c630f96061c2b780f1200e0e02095c28509521d6c38190451f3a04542b74123812a016c480816b015e025402d800309c641cc3ad81231dea04ac45b858c82573bd449689030256353466d4123a0e61f6c480812309560cec509816d9fbe280a091c933125a363449140af812a016c00a890100060d140d6818d1a921bbc05789a5122222644ce89a9132e0a1405b81230e061242057c09500b62404057816b926228446148a00815f0d1404a81ad031a1bbc33e80031a92016c00a890109ca12a483990710d0e1c843ad87030e9a02bc19d87f5125a248c4378919050a103c033849112120a1c06c8a4d015a296c11b412389c6202c27284a918c60e443ce818712f203c4621846d0cb63f9206cc1dd0cfa0bf47f780b19d2618fc6228c46815f0d3419282ff053a0bdc627812318ee103c437409580b63ec404a8933135628545019073016e1c8482c4095868a000c2548337035a02bc4838345000612a419b81ad026a016c480868b01620c9414e80b31262280464c8dcf04fe19c404a40b18e9e1d3424190711261016e00184a9068a3aac7ed8e0b00b61bbc2fc81ad1b761dd409a8ef502120c4408a83a480b7000c7d88d77015a016c49989ab142a162482c405b80060d14483805a815f244425589a8812b40dc4a8405b9c1605842548fdb035a02946bb80bb00b6126424d83db1dee11042f7843f1d56139422c90131e26025454e8e831c0613bc01085bf0c5a043447a8c43040a18fc81b4095812e035420186251705016e24c849b09520c4408a8ef907120e9401082a3206d000e05784e508b2016c713817b00061a4c26b80950669000e22c84e500b602bc0bd8d0f017202c42548385015a389c00a8d2f00060d1437785030852325c41489ef13e6279c4f888ad025a37644bf8759042902c66268b991f81016e00180b10692016c06c899b13de27cc22b89e681b302bc00180b10692016c00a813d09ca05ac0d38f1d14be202c06c885082d7000c058805b013a0d2427284a902d603644d28899133a083421c83031b6a19844bc416b813a13942548a13140622fc10684391b6a0c0c330898881b302742708b970e26321c3a6816f067a1a2c7f583270d8a09f445b822f10f9016e0588349000602bc09e84a9018211dc83281a30862059c06c882913de2744456805b050a019c2c0897e81b302742708e670e261c643a68c870e0e05b406c89a5113205ac4cb416d9426278c45f816b850a10e435540d9867a1a2c1408fea80b70304777813d08ee402c02d81170a0204ea058c003015e04f406c8015016219f4809816b133627bc4f89073050a1d6c1a9910105fe22b47f18307128d05ae09e867d184e0e54809801509ca12a41a284e1013a05ac4d48a1114022e5c142820d087236d438c8c6315060bfc383875b015a21e47f182f712a24404756909903d2099443f824905b2082c100416b813a13840b889a513fa036e2a7842f058d02c606c8003015e05ac27283450dde1c7c0588a1301b626aa06cc003015e04f427284a90182068c0b38179070a017c06c816b933627bc4f9823b13e103661a286ef013a2a8c06c833d1426036e2908a1481b326947f389a880bf19f4348405b89ca12a4330900b1986045c087851b13ca13544464003815e04a406d852d09521394057812901b6343c05c838502f6040c00a813d000620a4096896b004b005427284a908b20a2c11a802516da3a4c1c78ffd0a963f32012ce0703b1000e25484e5015e04a406d8d0f01720e140bd8103002a3ec404e80d91d32000c4c488bf1406432c6da89771c0e0a2c11a81d88007040c00a809d01b2138468780ad0bfa000c45e8a01130e0f54217830301f636d40c186470e261c5c38c90770e8e32f43838779059e051469283f503fa0092001c4e50952040c00a809d01b23a6468780ad179a04f422c86830b0e1c3c3c08703046612f40b5816d000610bc7ca8d2519c239dc6da839504fa167c2ea849f156218b2001c09d09c20004458882f106614444c081830606432c38c83f7028a1de42d3805f00ce016c00183f28467027434185870eb6005406c84e102f604f427284a908b2399c38c871d07ee1de43ea859f19b2))) (q (q (ReplayFast.packedGroup 6 0xe5c2538a770762322c03f83730ac60a3c23a8eb882130314014813d024604244d280b3142104260018029012a0314091810909520d1402d81170dde3aac09e8285025602cc19e83d9140104ae2548003068a045c3778eab002a139460080d9027a0f9c0008809101a202c4cb853905fe0c1c4b0836b127619fc795812583fe15da091c4a909ca0d140018029012a016c08b86ef0a0610a47558c01018a0f9c0008a131356213c4298a15117e280c4f190730a72019c253876f060e322c4bb8f0f12a5045e25480d9027a116433e805f0e5e404c1b5851906fa41ac17e82d305aa310a06cc117071103160018029012a016c7139009002a1ff40964095827a12a469781a70612419419b8d491fb604dc39680ad002a37ac405884110a2404c41888230d1619c4452405b8052000c254805b012a0d243c580c5021203644bc8985067a0a1488885d50bba42844c0410991762264142833d222217542ee90a111610366254878b060603ec0a180d9067a0a1466d85810eb6019c631899700fb3004224807c81bb22ec21a843b116236b445540c589521e2c50988bf0ada262204ac05b005204f400184a9012a3ec466480c501ba02cc19e8987117a432c78940dd8006113409e84a9068a25e444c90cb060603ec5d28af5063e077406e837d195a15d41e48c4509320bf206ec899132e36c466540c59356285445f898902de138c07d830316861e9c0338647195a278a04ac05b068a00a409e84e5095202543778503031a2ef421480c501b20a147838287005204f44ba8961016625da06cca13067a2692062c34510fe0c7c5d54095868a042406c887f063e22dc8108b7a80b700a42e780291c4e0054687817b027a000c27284a91d32016c22680911c0a3c8419a81ff1ffa09b412f862e8123139425484591fb23a4c1c7405d9c4e0054687817b027a0a2c2df823508d237ac1568a4306721084611405b868a000c0148bfb1c4e0f9c00086ef1802016c4fe882f106622c44c089d5060614e202dc4a909ca0d14001802917f61bbc28184291802343c056805b107e210c5098a111176261429a89dd0606019c1cb81cb00b9016e25484e50a0610a40018c01068a00a45fd8d0f015a0f9c142805b0bba41dc3ac87010f66336c06f860f05fe0fbc43f80590ac6313c7a2822880b700044278853117e278c2cd853880770c440844029800612a402d803b005234f48058b810862045c0bf90030f8a27fa014c05b00761a4c00184e509521164048830900520254755900306ee0db451c86af195502560978003002a0254349900300dd025600a81690952000c184812f0f160d2404a89fd14062754142833f087606cc1a786d31dce03c43ac875d08f6121c24487a1190e1dc41b986c3076212dc0628fea812b1a4c1a486a101ba02548818285016e10d442880a90b8e30347848d91155e0a1c131824b009615f40fd895281bb284c4ee833f086625cc78990ce812b1a4c1a486a122060a1405b843510a202a42e390cf181a14047838d91157a0a1c131824b009615f44a981f114ed00a6254800301220c2402d812f00761a4c22c87f90fea01bc1bb8029124501be272845918020df480a84491aa2023c037402980760d24499800309521e2c49685dd086a016c01486a1012a0634054889b1e122cec1438c3b0c4e2cda04ac03b069224cc00184a90f1624b42ee843500b600a43508095015102be2808a9e812b433c44d85011e0e2f1c1438c3b0c4e2f0a048c003095200ec02d8345035a35247ed809106920f0c45f89e31406166c3c14091921621bc48c802900ce160203ec55f1ce6354201dc05b000612a41a2803b066e06b4048811505423e94188855f071240cc03e892e81230d1400184a900760cdc0d68cc91f62016c2728063012205a404a8a1512a20cfc13f8ee7015a02dc6bb8a00812b05a422684e309fa26244a9827f06020d4c3ad8c63031225dc04b828b0b7e08d47f04091868a12a419b81ad126224cc48584e30d06240c13f830106a61d6c63c858719b22bdc0b280970c8e167c08989091fb2074c1458fcc80c73bcc147831703ba19e412e811302a6075411586171e6900ee02d800309520d14048803b0dde063475581ad012a22bc031409589fa28448818a0080c712a427283450dde140c21480031d5630040c68a131406278c4c480b712ee02bc4a98709208900ee02d8003068a313401d907920123e942e98d4905363c442bf8c2f164d00ee02d8fc10bf2175433e809100061394254803b026a3bd480980630c8e025407880dd142228044c386bd12a103762fc85d502d2138c44581870eb61c4c2ad89852166260204ac4590abe097431f81b08077016c7e085f90baa07e4048800309ca12a41a281ad1d32352403186470b8200ec04a88bd14021e0c4f04095812a037466d403b868a0bfc43f84e509523a647e085f9002a19f4627803b055e081206ec7590eb642cc288888a812b22ec29a89fd0bf62772048c05b000613942548345125a0a1404880950dde24cc281818d18023aac21489230bba2424804890b015e240c3138f1b208902be8048ef3062e0774143867f0cf230b40a9825c812b000c02d89310122138c3fa87f9095211641a28fc10b1e018c16b85d51246191c62d8ef512ae242c4818395208a0c043ac84730efe3a5a048c7f70fe6) (ReplayFast.packedGroup 6 0xb660a0800112c642942e884a908b204f407d86e7059a206c4e382d9060a250c17c846f1ab2341417b868d0e7a19e429583e113a6066460242f78002264c34589c701f626fc17b85dd086a11242f689b885f300040a089b30876019c02e42f7938e26fc21a8af503ba313c07587e285b31b9c00089c7165a3c142808439086a10ec4dc89bf1366171c1ed86da81eb00044dc809d028207dc07a89b285af02744dc415f8002019c4d94025803e057c01242cf948e2ef2100cc230401060e017811d01fa2bea0b8c77f0872027427080010bba0f5477490b11aae0fd43458689073216841a1415f82be242c0af893101f6057c2718171005e42d42528061126505c627180fb02be13944848933059e05ec4968171123a02642248cad06fa24443238cd90fa61c6c3ce818302ce025c79085c508010b3e07d81411232019c167892d08760172167c4a90dda332448e81f703e234fa0bdc6ed19c9057e0d4814102be245c017415fa1da05ec0af895882f705ec4ba81a91912059c09b90ed05ae00bc26e8601059e254216bd0ed02bd05ee876817b05a71a0c34389aa82f72d5401784e509c606a40a08c89026e059c3718a1f0f3903d60f8851e80bb03d402e8501149e36c456640f595ea36c453b40db894a3b82012c01f004a026e0008914804b00044b18141004a0de45e8868113910096000897b0282000407d89c909c6009437789c702e226e460089b300ce017657d8db114f1009600089c909c603ec27284a902823a640068459027a00940818993137e05bc3d380db0c02191c4dc80f51d223a4c7ec81770135009608184e509523a6409e817b1a1e02e402e83850049017625484e5089a0172166c001139503d60008942803f03d400f41bf89da12b409a812f14a608d47378c0d106a0a740bf8e7b17fe11a41298021012e3e1432381bf206a03c40c18fd3059908ce22280910e7903d635080a900020b4c75489151d5212c427486a10152000444090a5034e1b9c282842901ea011426e8993139625ec4e3816f020e3bbc11980ad01820c5c4df89430bba0a0c83b87130f66062c307809d0ace26e422489b281eb069c7548001103e206c07a42d385aa1bac144886f025306a41b0401f82522214484800112c634bc00f42cf8626271207ac13119da03d2094c2cf02520b4c0d4801f02be00bc08e8669117a223c3288ad082bf06a477780c1002a04dc676801f027a0a242548e99031a1b8c52f86ed1c0e1eb47418e9b04a2164412d826909f619e417e41298002245400089c90002138c4ca82d50962069c106855519da141c28281670dde188c227812902be2f443348bbf0d4e28b45188bd30f921d5c1f589b885ab000445142cf859e43b4169c17310dd0b3e0008915000234bc451401f83560c5409a80e515e2007a163cb4b005d0ae64e385a5137108a60e28228856f16fc816429b852a1d020acc1c502b10a360ff857885031abc12c425d8dce111c292423b8dce11342924233837208ca11bcbdf1bf22a9a0afcd7d071a057a119d065134e2d4a03bc0771f1908a61f88f6c84433b4480185b2842b2a3421c80ae825b04b419b420d834e12c410641e183c2277a106c4e7066e1bbc38f414f888614ac2f9814e84171b6c2698ec28403394c19a41fb87b6125452e41f79b62172a0f8c4a909ca3a0c053821d1469078e033806910e9077e1a2887e83b306ac50c41d58a7619920e9c2d91e89072e26e8ac6836712b41844133888a088200fc01f026506c6261849682db400c6c8416b86322a620a7c7bf1825053627284a904b6094c0468384828719fc048412d851616fc31641238c7e097208bc4590f42310c02383871c0e3a341bb408f811e0e1206dc09d01b5042674d825081bb05ec27284a908b20a8409e9003012a1a6c7f840c5913a0cec43840b384da18b204dc28f03ba0bf433f86790a56277c1ee87b08123126433c8d8e808f13943d08c43008e0e1c7038f57012102560f1867f056d02460bf83df1999016e27286e302fa04e4048404789ca12a422c8c43040a0e2433c863f0f8a053a014c1351661000e3318fd8800300a40008003008a3ec45068379124e011c6288cb7134100a60018001008a3ec45068379096220ec41b809b141613a43c586e713d6140c22390eb13ed000e01480030952025402d80c501b2045c05986a10f1610c4330900b195a03c40878109024610a406e812d067a02a40a185c705fe077c68381b909aa1cd2096ca130876278a091c0030052025402d80c50952036405984310cc2402c0878109024604ae19e90e08247000c014809500b612a406c80b30f1610c43308cad201603c40878b6d022e196409e8a1310a222fc4f182850e6e297c446806712a6134c441855d1b46025c280867f0b621b42084c6a11016223426a8897015102ce25480030052025402d80d9027a11640848103089a33240528123025602cc19e884914023c4c21989e10abe32b46ac810f0cb616b444684d30db504ae01480030212029422681030952025402d80d9018a26740968997086604aa096c0c5000600a404a88990212016c2af80f10ece2582095c8991016265c0338a7700fe01ec025828f03ba1ea400782710b2e3582091c003021211340148103012a016c08b80c509ca12a44d58a15140641cc3b7809913c610cc45f89e300ce)) (q (ReplayFast.packedGroup 6 0x14dc5b68e93027205f44dc82b9012a04841c185d50bde26cc6f889be80c312b40918cae801b007c00686a1015201843758ea900c6026c03e82c70b6e221a03ec6eb1d5213a405285b7112602748758aa100fa2252052c6eb0f9a12a4754878b087e22ec44c84111161026e75488be80fb3ed40f840638dd613a47688cb90b86018c335806f8c7e39ba031c6eb219e1a4c27484a9011e0a2411a8c5502123d6a030c2cd05aa0184258800100c625ec0b4800100de01145be88e7132501be0c780010dce332412e80a500de1c4c8758ed51315018e0b4800100c626e43b2899280c7018c000899306823b540cb8713137e01f421f89b308762eda031c18f0002018c04d825d00de43ac4dc409b82d200044c88765136d01be0b48001131a1d944da4063831e000411d89c680c300044bd86a101521a4c2e48135096213a40b4800100c2011426e810716fa207c40d89c70e261c5c61a877f0f1a2a144df82351cde303423582af099e134c4dc84950f9e16cc4d980ef088630141338dfe80c31a840548693026a12c42748001025e018478e806f00c6023c16b8a8c811f1164047406388b21a8405486930b920c842e38a391136352459c865d1efa2cdc2ff860916762c7c1308265181a05b41438b1d1632092c021873b03e62c4a030ca53026a12c4274800100de0184031843b103e26e4875809d137e1e54606822102fe14041c28a9e80c70184037812f0b9204d425884e900c6026c3ca80af202a110c7da8cd3023e06f400c81b703760e141408184823f11bc529814e815f294c34984e90002204c40889ad0b66027421c8ed10d72140432e8c81153e05fc1c2409b94a6116409a84b109d2000400a8817136a26bc04e843908de40546ac85b319023b4404580ae80c7294c22c8135096213a4000840921d610d400a8815135a11bc6ac8221040216cc280809b19e1018603784590d2600042e38a39219e226c0d9850100c2206c4d9843b00c6026e05b85dd157a2f1c133826d08fe06fa037c5c90002271a031c377137d018651c8693041601bc086855e801b007c031809b001a06ac08f802f09ba05cc4ba910b065a128c8498060823f047c0b98974823f06ac27281d90962007c0b9910b074e3a840788e01062a04d4271845902d2061c38e87d519b2191c8728d5f023e397c619411f8ab224d475e804f03dd00364478063001a221202ec235065e0abc74981d31d2a094a006c00d1179011e3768cc8801b05a402e802f01ea22640b4805d005e003402388ad1fce22ea023c4e50dda0a5c6728b8d03ee07c453c80d11541003627184e509523a64006845900b6191c66c87d30e36061c07882050abe0e2431e863b055e011c08f817080bb017445e409b803e018c45f817312ed018e031809a822f02741f1409185061f42031c001059a018c16a89c9012205a4000811713723f9c4e34117896205a40008eab137e00944e3409189620004664809117a233643e9871b014b05a405240918962332400087cd088e26e487589be80c7000416686ef05aa2724000806301222f4466c87c90fa61c6c0b4800116fa3b544c74091800203d44c9406382d20004048806317a233643e9871b014b399c5be89ea80c704d4258800108b22bc403180a51ab2206c4dc90eb137e353c09982330cf215a40c140a5800226ca031c4e50d06138c0b48001137243ac7338437137e1c7422387d50ba6059403181531f8e250a048c4e3026a12c4000896302d2139c05285bf089a02445e8866919b214dc3e9871b0312025c2008403046a0a2c26583dd02b60952048c44d0002258c2df80a5036602446568529089502460d98459089a029409a8001103626cc08b87950882024461181d7184d045e258833709ce018c00089bf09620cdc22680a502d200044a18433036601a408b86471886054c53b411789c6000466c87d310361c6c677811683070e0c5f9417183ae127a07aced520e101763288cf916f9009610f85dd1c4a2a1424487850fba369200fc01f004a03d402e415f80ca2cfc7578a7881eb1bac07a813b0952335c485413b8282060a07ac6eb02820b1c2548cd701f62bec3668edb18aa3abc69d890280bb017404dc00112f5017600f802501360b6417f800112c603ec0a0805d023a2bec85282f880bb050416c800112c6429425482ff09d203ec02e8afb0f9a087421489cb01ea0bdc4dc8385192d01760a090a50952116409e805d1ab204ec373813d00020b3440c881d1326271c4dc816f1cce1c4c38c877902e211dc4df413b88de174427485c70abe32b409d801d19f904ee1be84491b2d017637380fb0282000409d806700ba10ec4e3413b8dce05042e88001102226c40af813b03e226b404e8214827712a422c813d09d2171c21f83db09d63f6c1fe8e83070e07ec0cc813a82bf00044d880fb028226bc0af843500b90c260338065127d0be60a086e706f2137407d8001059a264c4e3816f0d16061c5a187130e2e01640338c87197a1e344d98d21039612241b986c11f5a3b1217bc001138e264c0b780fb18023aac4d9815f137e05145a185dd072e1c3425a8cc685b3000448a814105b2047407d800115f61b9c4e382f9159a140457a8439086a26e46d689be85b303ec274800112c6429416c8bab060a250c4e580f5138e0be47da82f681eb12a46a2878b01e9) (ReplayFast.packedGroup 6 0xbc45e84a511f624c4032819e802f43b411a832f05120c4c17f8315061a3c9417782eb04e202b40d78053005e0b3425282cf002e03f44858a9b17ea35e2167c8c918de236a166c869002e223a029c45909521b6420c80528037138c3004017805e0474708400f8036003c0038017059903de1c285908117022c07b42cda0063d02163c2831c75041607e87210e46318c65e810480af02fc02b42c3800226fa02bc3a300ad020677e801521ba068c26780808113022412d4297899232fa140c0f10c8e0a02090c1eb024103ee27280fa83cf06e441a4115822a079a13acef906d506c622d81b0849b0dbc13a424b849a092a102c4e50409005606080151bd50a0618682e684ef303c4cd4075896601d2133c00111c1099609e86711b45098623381570029095626f853082231c746684075862204d4088807502c509463e6802e848b246c017409b82d2026a034c245018a01a4430416589be0592122c14100ca031211dc6830d16238a099c461000203f409941b39ebe06ca119c3971c2a3ecc3c284890fba35ca116c00111dd088600088ec843f0de447b406380c623ea10ec8f30002270210ac13d1b45082e755848d02c1080623e87cc83f736f46c3405180a20f020f1c2bf186e078a0f9c4a914b601ec0268051184d0596328816518b107be2ee8c8b0eda1dbc3b8817318c61edc3b58d9c828f129407e814683c710d463341d7894a03f48798d46837f23f42fa88e081f302dc07c41b396da08b411183bd0aae30ca0c5c13707a1062645f83411131061e0008868830b000446441839f7235ca011c33f004612e41aa417f800223f20bec00111f505ce21a908682e3049c422405b8e2e1c743c687d50f8e016a050c3df014206d20b2ccf508c9057e282849b0a1d056e21988f0829f1094211848d098a1412069c001119d03264e3800111f1031e06980c70191034e0698a8681932adc0648b8481a72a5c0678a9e818f03540638abc81a303445328a9701a62e120a4c0cb02922992046c08d048a393a0a4c0cd170904ee264910c8273131c3a14133875a2222091c4c91be904860ef8305114503ee254832a819b033455b40d181a203ea073c1b701cd034606b80d1153d047e17e81098cf21792083cab315720af455640cb819629dc0678a4080ab1dd42468eaa80a7030c029805481f728dc06a8a7680a7014c06140e981ae2cd2065c0d701962af2073c5490bc9036e0688a78818b216c03388cc8047008c62c8d1920bd02be2318944814b034c53c4095805a3d52047c89f00d221da042c8e511ba0d04475407d85060b0a037c1ad167d01ae035806f00fa0cf44828065018901f60f1890c80df0c24435406b80de24f44cc833f00d60312037c309114e0d04448405d8002138427189ba803f0f542ee842d003d016e22981cb010a130201bc0fd08a605bc2718ecb0f921f4c3ab871b0f1e062c1f681ca803f13cc3b987810fb642bc205401d8cfe20b2009c0011385003600f800d002625dc4ac80fb0002258c093814102d202a406d879d0f5600bc38b871d09ca12a465e87d519b2191c6218b6d0dc63a4c00e80e701d225841b68459071e33141c189648027007c006805b00fa025401b814100ba261c3758013167e2bec3668ed918aa0b3c757834114f2019449b4013806e01744c386eb028203c407e802f09ca12a462187a111a20a245c6836506260b3c61e834100262d9c49b81fd14f1004e2a3836d08b2296c1df8f6500f639e400987d90cfe3a3202ec14102d201bc02e802f023a04ec26e8acd06b2061c2808ae10e262bd4067814880bb01bc0a084e509520172037c0f101fa00bc27284a918861e841448235065e18fc10286eb0d26433c1ae808f0626422201bc03700de1eac4bc406f81fa00bc07a8978806f05a434184e302820c8403781870e261c7461a8c870faa35e466c86a9015a14bc2cf8289046a09dc197825704a6175401b86c1100a19cc33a82ad0e7e046456c406f8d4203c407e802f09ca310c03782048137315c6bc4095803e003402d807d02d2026c04a802f16fa1c4c61a8d790282047407d813b159a0d642808ae1019e2bd204ac0fb0282025405286eb1db62bec3668c55177a3abc1a088b914f1029607d812713523c641a08ed508f2438459982c30e1a035c0a340958952139407d814100bb0a2411a805d0dd61a4c606835d18aa2bec86789e51aba025204dc0fb028205a435084e301b61e743d5802f0e3a139425487d519b2191c74984a909ca05040b4805d01361804189893a8137313c300893a80fb01f44c4405d8512017203ec01f001a016c03e80fb028228543758afb0d9a315407d8afb02be254a04acf6f04a101f60b486a109c6036c3ce802f0e261c5c61a8cbd1af202b425484e501f6049c0a081690c02389466289531406278c14983131ac217bc6028c0f189e1344047859103a63a4a02dc01f001a0b34000897b0282063c07d805b023a06b4566405b80b605040c784a900c6153403e8141031e00040d689c7132638241a084e1032e26e47ed89be80fb063c0a084a909ca03ec11a8e6f181a3a4c0d684a909ca063456686af0d923a6c01a825880c700044e4405b800225ec34184e3028205a400080db0f3a382440f881b06f21c4c38e899308b213942548c350efe1f546bc8cd90d5202b432386e300b6)))) (q (q (ReplayFast.packedGroup 6 0x35d211dc0a9160505b6054816c846b02a4833421381524202104c0a90ad107fe0548fe483d302a47cf41e58152168a0efc0a90f89075e0548ce6837302a42d941b3815214aa010c0a9004106be47c856711d906ae11a802e833f0ad4006418983be250a0c1c5bd005d05ae001813f827e206a0a3c287005d04fe00087ec826f06ec0de832f00020cf43f4411b84a600ba087c4c71d01041605481bb1c95039600088da815302a4001881e815300043f84003800600ba045c257005d00f63578668806f09640174035869e1d6461a8c87030500be46a802f001a00bc46a800106be258a017c8d50002258c18681470152022c082905d22161ff43ff8961121225dc16980e5026e3224676906d1dde221426986ed12e600d401784a900ce043a01ac0ad110a13cc05488d509c6118407e803712d62b3408d8035007a10141ff859f087e41244b681730f9104161e28962811702a40a388d50002258c1868189027e1ff40b586e5011604143e6418991aa02a40a3800112c60c3482e816b8002258c4b089771daa1eac85687c9050235920a3c8d50002258c647830d1a720a8413590030a8640cc120823f03d209a41b78d13027f41fc4b141299b420bd2082cf49020a0d72087c5ab149d041630e81570eee198c302402f805e258c00088d2820308844d940ff84ce264a07bc0d3128503ce177832e81d710d421989b081b30c0446740bb8ca2236a04ac49905f5022e34a8ff0802f2a94254878a8007000c00b836480a705040f5806520a5011e0dc83ce804b0aec646401b81fe03cc37940038036315400d8003012a1bb400d8003038a0a4c07b40038006006c62a86e50019000e47d801b0526005c01284a909ca03640e281011dca1f34001804701760534310873880071f340e284a908b2014c0458c010006375c0d980eb1efa04fc6c54101803603640e28293004a1bb407bc0530116000c37681c509ca12a422c8293002e0d6c0d5850101d603dc6eb81251efa079409f807b1dfd03de656837d05b60bcc68483cb04260f22075c45905d2157c7af8dd700f604fc7be40d9802e006c149802509ca12a46278f4303563a4c0e9863f0ae607fc33340258036009404ac1c50526005c6278f431d723e6c0d58242804b006c01286ed18a9009600d8c55004a00bc00d8293002e1b943348095035606a42808c4f053a003408e88fd0d06036442e90ad10b1009600d8fa500360a4c012801706b614040d586ed19f6003408e8669005e23f4341886901b3236c252865102022b9458386a30c1623e205dc7cd09ca12a40e28293008e33940a6862102d5022e27284a90116001c07b408b89ca0534045859080fb1be41fe824f0f7901c6038839e80830ba407582e48037006c4a880950352006c4818095003606ac02080d910f601f4104895280fb006c02080d9033e24ea020c01b119d009600b835c803702540d4801b1262006c03e8065035e02540d58129002e05a409380d905123b6427f84f90a021bb44d48a11142a0a0c78c8dcd06822e3c533867108f2041405d401b80fa01940d78095035206ac094801700360a2476c86ed004a24b4141852114ca3c2448e807f086a0264491802f1c16443a012c1a91221006e09484e300fa019404a8017024e03641448ed909fe13e428086ed00361a1c0eb802f20e203d461a8d79015a031c04b854f1b3a191c38b871d195e32f43ea80f1198a1aa450989e30b4a02644f9401b802e3b6437680950a0213e427f8289025206bc03e80d902d2006c09384f509c601940d589ab0d0625e440789a5050600940a3802f00a601042fb828d021e159c4cb8c7b07360f1c7aa83c1070a3a144cd410f972629a421c807f1eaa09da020c1b90082043c11d824c828f114c07e81470e1a1c3c3ab8c6318360f4c8618c1d0396025c71c899a81770b2c017407d812a06a40d5886f002e3b6437680d9035e02540d5818900fa22ea020c7a10372091405d80bf00821f14010801d05460a341718d091e2a1dd41954245849a108c26987c2847702ec05f8d10841303d412241e39e7635920d7c12919f6067a020c07f1eaa3abc020419fa0120032094c01702521bb476c4129812a06a40d580d9002e0a2476c850102524024470886900ca23f411d88f9119206fc1418dcd03c62e3c533872911e210e403f87e111de411c3624129802e02540d582890251036600b80d88253236c43488f9060a3d8206cc6e51db1029e21d82c6812b005c7a14025933a00944d54017861a005c347800c802f005c18988ce802f005c347830d0019014e0e780070952139406c80f68033006400581b703763d8c05385bf04a5005e144830d002e014c37681291f6206fc5de4053802e014c094891f11c223f45c68bbd06820a0c463405386ae2c7c14188f8802f0c3414480170d26003c18a831305fe429460682351cde3c9417782eb04e202543758053052e1e642e1819e812b08d400b8e6f05d609c41778f25181a4294349800f062a0c4c3758053012a0a5a0cfc647005e047433582af065e091c8468873119633dc47f40958c7e273c3358e490b86082404a825a802f0c3418a8cfb002e08d41978289062643b479282ef05d609c40d7805312a200bc16684a512a6233c3aa8938802f0c3418a8017046a0cbc144831305fe43b479282ef05d609c405681af00a6) (q (ReplayFast.packedGroup 6 0x1e60c2833f030a049c0008345035a233c6a4830704fe2f84110404d889a0b2c6d08079009a3d5468686e101a6000447e88e105a6024e19e8710810b1bb4128404781260b2c04a80170126000c18f80ab008e0df408e8669058a236c334811d00020de45e88084808f011c0498017089a000c05286e10019011e034807f00060c7c0238a6e814b0c7c3e68c01014902ae001831f0126113400b80ab015e1f34052c11d0cd2029416280e4815f02ac03f8003063e011c22686e1001a2e945d18a6f018a0eac46240ab8596113427383fd0996000c18f80470126005c1f383a71f2e12bc60080890c5202ac3d086cd1aa600ae5ae8b7b174600ac53740ab80060c7c023811d0cd20b140068ba91746080c575409389ce113461e82cb08020ff420b8f8509962db404984af0111024e08e8003063e011c04940a5808e19a403f8bd1011e29c204ac28b04b5023e184808e812701fc5d18a6f175202bc5754089879a0f246a984990fb1021618f804715de0b1409988d680e70c444bd406b860e21a202ec1c704b5014603386128053111c2f78029084a108c24d84d30346014400088c90bde00a472085eb180e111c028800111de0004476800111fa0cfc21b8bb680a3111c2f7802903f61bb447485ef088e00a421184d31ab617ac2f780291c82111c21183d303f61b9c376805d045e245403189cb09ea06ac07f83410f2603d422989c2808f04844f4403d863a01cc5ce82250c3e0222019c003035a0a6c0ac88a1063a01cc0a98f67185500a6014823904be17bc22381bb00a201ac33c81bb0bde00a4028844704be08e4035851704ea093c0d58047018209a405f80930066126c1cd841b05fa0bec31f8317007a06d43c3838b091a07ac00181ad04b6000c22385eb0a16187c042403d8006111c0168094806702fc13481bb088e17bc12f82390052014403580930006011c060841f098a00cc01e802d04460c5c04ac095035a03a45274093812606ec08281df1399025600181ad163d00f6223825b0c3e140c203815d1796029455040338bde111c20f84d1098a1dd40dd802900a2097c11c806b0a2e09d412781ab008e030413480bf012617ac7cc8633044e0894055803310420bf432281df14b600f2019c45d0a2e07ac001809303760ac431f82ed020a07943c3849f006613fc042c3a9012a0214599409597a22a4c06a8b4c810b00040df405187420142035c243036615c431740518ad636fa014c1ab0472000c023825f018209a405f80930bde06ec01480ab00a206b422382bb0286000c0358243010a0a9418f840702be0bea042c82102be0bf2035c4470742179c2b084c50c3e395a028c4470576050c1658183000603042f584b1026a0bf417d830b062207f45d982431a9e127c15886b1030218cc24984f915d2091c0068085118100a60018093088e17ac0dd86310c5e096c373806b096204d415184f9012a01440f680ed09321dd46d3802902c60bbc16081f5001a021446140ed826a0bf417d830b06222ecc6a781510d62124c07682b280a314ec0ea80510286353a04ac13521e2055404a866e83db310c0f68311185507b600688ce80d7000c0d6825b1aa6111c31886e70c5e000c04985eb0ba63bb45f28ea31f5a294407b81ed00d625145a08acf08c62d1a0f6ca4b149a07b452442a3888e12c419b85051b4e2f942628954848f233c0008e711281011e1798239088e097c2f780930356091c31886ed0c5e0b4413480bf0376050c02381cf020a077c15182fc808f149c61e8a2900123eb4358857b008e1e8c09a831e85e717bc22380bf04d2097c16882470c5e08e40dd81c7042e15ac08281b305620bca168c54505a107ee2128423091a390a0c4c001060621a2090c2b502420622028c53b11e9012e02581fb00f5012e02580508617190c34f41fd892a117c3d1402b83fa00aa182c67d05f9047e137811e83af075c65840d980020362170c00111ed0b7619d8cba85a314fc31741d385c2074c3cb420585c219b43cb411985ba0b443cb407d840a0ab474981191d2a074c7418036805f01f401743019cde00ba00cc019005d0be6522802e84ef09dc0174089811200ba14dc29b005d003e007802e81430284017415982b200ba114c229005d0ade15b802e80ef01dc01742f79f8a00ba13ac275005d0b9e871802e84d709ac017414d829a00ba096c12d005d099e133802e84b3096401742e58b9a00ba0dac1b5005d03be077802e849f093c017424b849600ba171cc75005d0b6e73d802e83cf079c0174243848600ba11ac235005d0b6679a802e85af3e3401741e983d200ba16acf2b005d0936126802e859f303401741b9837200ba166c5b5005d071e0e3802e839f073c01740a3814600ba123c247005d08e611c802e847b08f401741c5838a00ba14ac295005d0a2e145802e859716fc017425b84b600ba163c5c5005d07260e4802e857716e401741d183a200ba0f1c7ab1daa42b407887c903c50a5e09e8d588527295c32e8b6c851b000c0644289a01200ba143c4e90d7102a638d8cd0808f02a4023428181523cca13bc0a90f75062e054818a828702a40a1427581520ed2135c0a907d1037605480dc822b02a408a4267815213ea12cc0a90e69095e054827484a702a41dd424f81521ea2122c0a91515079e05481e6848702a42d742418152) (ReplayFast.packedGroup 6 0x10bc7898f05067a0c7c07f81dd03560b9418082d90d363a4c30a80e702350056000801510d1006625484e50012188c227862b0e16053200ac019002a040c008800111e210bc870401980020d140c2828901fe317c48982ff060e0a7462788ce802b005419f8137067a06141a280ff01ba343c05e80b90cc6084a00bc6e702f90056373834500c6004400a82e1002e034c18784d9068a3e9407f8019191a412414a81c50c8e167c02082e91ff6096a00cc00110d21f2461a8c87193e35cc13288c8802f0004434801505c2129400b87590eba321c65e8d730912052a00bc3070699005619e8345051203fa008c001001223ba005c5ef03f5002600b8fb1005e00d4106800b1146002c0048d49089a005c7d8802f006a08340808d4900ce2cd45278433009626fa005c0091a921134017803500022cd44ad815b02010026004844d002a0044005802f002e3ec401a820d051e01fc02a802a802311341ed83c10846123430d8cc880130064004800b002a00bc00b8fb1006a083422680c7011a052403d801100420ad46d880470092033c5ab8ae105920af45c5804316f1012615a8b6315ea0b2415e8bc900862e6a023c2b5020e217c56080439a1e1eb2010c0171f6200bc01a820d001600242268015029201ec021804f004207ac00c80c7011a0b2c1f385fd009a012455a8ab3008e2afa024c0cf178a2d8c5b881c10e561cc439986fd0a1a0122026c043009e0b2c1f385fd16ae2e1c5b5804783821cac39887330dfa14340ed40198596002c00a802f002e3ec401a820d089a046c00c81c5004301fc02a80cb14c900661658015002e3ec40178035041a113402380190042032c0668a648043005416580171f6200bc01a820d008e046c1078270803307ac08d8b85157a2f145bb80cb0b0a083c10c8b71010e2f0a004c02f002e3ec401a820d05960be402e8046800f001c004400b802e3ec40178035041a008402382cb05160be460080150016185c5f5824c8017005c7d8802f006a0834010804705960a2c17c80a10032090400a844d0016048c0d1400b85960a2c31680171f6200bc01a820d0042011c17c80a1003209042578015089a356c2678177011202041bf81088013002c0048128804302841658015095e00bc22682950aea01c400c805d17d6008200ac02f089a066c16580a1002a0a5400c805d009a12bc2ba807113da0084137826d05c6277c158811e809b00bc1658015052a017400c8199033611340d8804d09fe18c431a826f04da046c0e28b25080d013600b8fb1005e00d410682cb052a01746d9801901423324026826f0c2e1074136822b093e0b8c177811e809b00bc05e895b002e3ec401a820d05960a5402e8db3089a18bc026856b1c350176051805c809b0a54165844d0c5e15c400c804d023608e4122404d842209cc04680d0802b0a2c00b8fb1005e00d4106804705960664273844d003200542818c010c62154431a848b0b2a09b43588276802b00bc22680171f6200d410682cb00ea005402a895b005729dc01780171f6200d4106802b086608744df8fb1000205fc0268864805700bc01a8100802b13fc0178019089a005c7d88035041a0b2c03a8073014606640cd806900f200bc0cc80171f6200d41068047089a0b2c03a8019074e01cc05184e707ce00540d884d707ba0fe41e583cd0932082436582ab03a61e5c16f802a80f3005c7d8802f006a083402384e7089a0bfc0d8825709ae12641fc83ca80d300bc0cc801900e60964165844d09a21b6c0878017005e06647d88035041a011c03a801900d2145426682b50336038c04285230b32164c7a8811b056e04641db89df05e201e45378a6514ea10541a3899280f301e40458b7917062dd45c48b8b053e0c8c35d82308117035c1038edd12850216165844d021e005c01781991f6200d4106804700ea00640348515099a066c34f830b0c820edc08f862c80f32dec06b8f0480d30b2c22680690d36043c34e820906fe1794316406981420cd419982a7047a01a203acda11ea901ce145807280d30aa4034407380ea0b2c226840106fa005c7d8802f006a08340238073039e06dc0da83dd0272022c1368015056e08146ca820880eb005c7d8802f006a0834023807303a206d426582cb089a10040cd86f9095223d414580b3011501ce165809480d31134257820905e90156047800100d100e628e8513051e078201ac1a91b8900be01a902900e600a401c82cb0032046c27383db036a028c226802f08b20b2c5fe854b096205846bb85ef09360a04096810d11ea086410b8de280730f6c273844d1aee17bc02a862517fa100c01c84ee80e7082c37685ef035a3bb2025c3db09ce012a01ac0a51f62113401a8001017e02bc05b80791396206c042819f12f601cc06281e3086603fc4d9810b206601d40498c8e818b00044bd807303c603fc22a8c8f04d22af2042c001010a06b44518d4901fa17ec4d94085889a0de404281ad0ba502fe01a800109ce113448a89230dda05ec4fc8918806b01e446488e91f6223f405780b7067e02942268035176e2aec06b80a11d6e29d2057c07901570b0c47840a580f2005c0314093847e008203cc4e703b21bb41488c5506ba0c34023404d808e01e402680d30002019413f809311c20a84687832f04be2992049c683012501360268c0100fd))) (q (q (ReplayFast.packedGroup 6 0x8600184bb11d1005e001800501fe00544e5891511d2018c0048117001d005600088fd002a000c03e40158006000400280ff06c623f2007c00300a9001600180210192005c13e813f050601d40d583011e8e0abc00a86991faa2b240ff800f0186001417140158006005c00a802311d100860018017002a23a46538022802f000c00b8001004200da01ecc010876021201bc19f051225ea011c289001900860018ca7002e000401089b90d320b9448a813f00e2018c15c80030d3200041bd8fd5137d008614480030042005c000869905ca245465381ab066a19f46588f590baa26fc0238fa71e12025c0a3824b006d00860018017000204fc038806309c6329c064869905ca24540fc859f04ce0b1c166867703ae3d642ea89bf008e03e200bc003035623a402288c9027e0a241808e8f01ca0ab4157801711fa00fc19f80c9032e23c40108693059e059c26784d3008212c409a849503720a1c01180d9028e015c16d80ef1d0605b2011c33f06960d442ea87590b3a30d4011819500d202b401e4041800623a44348189009100860018088802f000c4748045051203944648699194e19f47e08fd5019201042ea88f10d6e0d4a00ac003002a0a1406440158002005c464827d194e002429688fd11de23ec19f8021002a021421b823311e2111c31987cd18323ca447b4017800600043f6827f050a0b940d5807501921a6c00b40459a5e000443485cf05ca23ec34c88fd0512039403684db11ed010617f818901b204d43a4403f800223f41458009004200544778085086e2e5422388f1007e21a469788c9067e2ca411984f705ce23ea01fc00111fa00540108085001223bc21b8b95088e23c40a08ac500ce00444648a6b095213946bd8d0e806b04d433e8fd51ad63bd429980ad00ea0e540408705014d0096001802911d2000c1a480291392000c7d88025008a0184014803f11460324271868702de04f405487d31d961aa44dc859f08fa00d41b981cb02221e4201ac003010a2b7c200813b0082028c0d180671b6629da012c06100063ec4064808d0052023c042843b09ca12a401a8501149e009452d849d1b66068201ac4e5095200d453b802514b61b3c6d9807b009e09e2025c43f009629da047c0030052021403388a2811b08043e68fb100be1142030c13d0962069c2c190d9034201840ce403f80062fec07f4029800200a402f88f08053000c0148bfb01fe3ec401f847d000603240008285010a10cc5c2813d011a3bd47f1886904360732046c0750afa06bc5e1403f800603240008285010a10cc20488ef08a218445c281af028e01d2014c003000204fc47d906909d21b74014803e81173bd403a40898dde2ef2043c2930f9a12a44ae86b307f61e1a042c00302010186267806080fb00543774079800623a41a0868b02d213d40cb8ed5137e1db43808079015a01f42ea86c50fb61f7c393819308f6120424380810202301460783d3137213843b940818ace10ec812407d800623a48188c0913720244080407980063b543808341032a029c0e18729020219c43f084431a9e434c2658fa080ef000c00489b9122a351412e8101053226fa02cc0031daa1db418b81e300c634f400982d505ae01dc2b180590202128c21d83b31a36121468a4075800603da018ce2d17ce0634284801108a100b6016803104b501ce55080db1e0d01ae000806a806b000c0a38034807700ec7bc40238a76008a038c69909d21b7464e803f0a8208ea036c4a909ca06ac18082af00f901a629e8bac80c31b3c7e5405d827a0c12009c01311ed010e6a480090afa2cdc14680030085015611689b880a3191c17b404d8bc6305c8614049824e33ca023c9bf086a0322021c9430ace26ca020c0eb137a10ec4d7403f8dba3ce201ec2eb04f500e6004842f086627cc4dc802113a100d603f808f14ed00ce25484e5016100be07288d6805708d42b580fa80531504130402589ca07ca011c1bd0c7e06ca008c021002a00040048023088e00a4008886710c621841ba8437046e2f7c04b8fbf004900460118447004200541a280090022087c02881008017111c060800a804700840008009004600ac72c886911de000447683d5085e1a0c2798397094e019c5628185043e114c649806d0eda02b43ab81671ab500ae01582e10042005400083450012018c07f88ef02023dc419e837517ad00ae1a2852d00c5009601f8036804300540108ce5098a3bdc011c00111e1008600a844f00122f2c217822c802f0a2c0ee803913be090c0e4811a802b1b9c1a2806300020d140108015119e005c07f8001119209fc64c40178512005a00ac021002e3e9400b80150002232400886e7068a002407f8faf11e2071414a81dd088e00cc01e4021802a00043f68253002f004400b84df02d600542588001068a002446d802109ca008c07f80251192069c09885051e3a113c08a8d68804b0b7476a90ad0f920092011c0150046008427286e7051606ac0978b8321c20cbc59980d700c2236453a402380020d1419f833d119234bc07f4021802e000446d801109be005425886e7068a19a447b80bb02ca28bc4768135089e2f2421788f10052353c450867101b231c45d4833d01e603fa00ac6e7068a018c3418187002a004400083450fd61fbc46d818916aa008c47b818509ca12a408188f10516) (ReplayFast.packedGroup 5 0x41c4009400180060054064800d00c6001407f8001001621a43f787eb000e0044142801702e210d44648029003201d40358065176a3c143ad875d0ebe0c7c63c8cbd0e0e3b2c0a2836701c2003c04180b5004e027c7fb86ff0036004a00cc0030002001407f800b001a018c00a80c9000e21a4142817111923b5c0ee802f00ba33ac0198012802b3ec4003400b8006001c0058fb10191002e001800b002e003403180118006001407f8001000e017c464833b02ea17e41428ee7069e02b43ad903118f23b2c007400d8692001a005c003000e001407f813f0016069c098802919be21b46a4855500c6201c00781670226095422980128017000c000800501fe23240ba8c28800f000c00580c9002a001407f80110002272c0068007122a0d040cb8ed5002e1c3400c84b1026a016403c80748033000c0008915035a228c3468127003233140424019800603c407e900b0025001e0018011000204fc00280ff0016032400682531146005432c813d0032272c345816f09d2008400e8075050601940118d5b17d6133c26984d502f200ac2578477052e005c0dc8cf10f32191c32f82490a02001c61f826b0792004c1c9804d012e1b42003c0030de2004c22984dd003e001c007402b80ca02142be805300fe159c2808a808047000c00580c90022000400c89cb015a030406f801702e61c0200ec659027a0c3c16a82d7042a051c0f3801d091e00b40f481250b8208a2010c0030022000409f800b0192003412988a3002a196409e80191396062c77780ad0182005c8438701004201d418782d7028e079c016402185063932008c00300160324008801911d2001407f812b11f9006621c84350876003c00b8dad0109004600188e9000a03fc47e800b01920a1464c88c88017000c00a84e9000a03fc14580090dce35140078085086e002c00b801911d223f401882991192220400880870cc207dc0f880728033000c004800f002a351404286e70516001407f813f0002272c03b8881114610f4009818305261ad40a6802b04e9005e00180aa8017000c373800b04b9005600180210dde00241458017002a00644df85ef088e030469b80c70292053c0d390c88033000c01086ef0012003c002801511d2003403184e301fe05bc34380390be2000c2298a2b0032004a010c0030042003c00b801500c623a4271800501fe05bc3438a330a42032400589bf125202740d240218006005c00280ff002a23a44e580630012300410680c9010a228c006803d00ce129c0258a79137e01fc0f78147038a17a200bc003000a00544e5806301fe24541a0801701921bbc010800f007a2f2c21f8197137d)) (q (ReplayFast.packedGroup 3 0xc0008011002e02dc474800d00c6138c00280ff00160afa00ac67d1dea01d402182830a023c1c55e82630076403a008c003000e002437080c9001a018c00088e90976003c0c7800501fe05bc2fc843f07b6409c3ba8eed2062021424681ad015a00440c8847b006900463928c350e0e006405380748013001c0048157002d0026001800111d2004448a8007081243ac05b800f001230040648047010a00544518a1b0e02029c045401980061c4c6a380f10f9241c46b2805117a10056001814100dd0046001800111d20034031800501fe05bc003802500be300400b800f085e0f5442b8fb10571002e04d8c3501fa) (ReplayFast.packedGroup 2 0x180070002002c48a805f002e13c401280090dc20324474800d00c6138c00280ff0d0e05bc25d800f09ce35242248099034e004c451805b19a1002e001800700121b84064800111d2003403184bb001e004400b8047016e002c00a88a28017))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25960 : (runProg 6 (evenMask 217) (s25960,get4 s25960 0) p25960).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 33] [40] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 39] [40] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 30] [40] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6593 := (m.poolC false [29, 57] [40] 0 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6595 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h30 h60 h64 h72 h78 h87 h91 h94 h95 h112 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s25960 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4457 u60 60) u124 124),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1003,(R (R Z5850 u60 60) u124 124),Z1003,Z1003⟩,Z1992,Z2843⟩,⟨⟨(R Z193 u72 72),(R Z4959 u22 22),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1219,(R Z6877 u64 64),Z1219,Z1219⟩,(R u43 Z2218 43),Z3105⟩,⟨⟨Z475,Z5202,Z475,Z475⟩,⟨Z1424,(R (R Z7271 u64 64) u95 95),Z1424,Z1424⟩,(R u112 Z2481 112),Z3392⟩,⟨⟨(R Z665 u78 78),(R (R Z5635 u60 60) u124 124),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1770,(R Z7651 u64 64),Z1770,Z1770⟩,(R u49 Z2682 49),Z3682⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4600,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1035,(R Z6097 u64 64),Z1035,Z1035⟩,(R Z2044 u111 111),Z2878⟩,⟨⟨Z283,Z5015,Z283,Z283⟩,⟨(R u91 Z1281 91),(R (R (R Z7008 u30 30) u64 64) u94 94),(R u91 Z1281 91),(R u91 Z1281 91)⟩,Z2242,Z3158⟩,⟨⟨(R Z511 u78 78),Z5292,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1466,(R (R Z7335 u16 16) u95 95),Z1466,Z1466⟩,(R u113 Z2514 113),Z3462⟩,⟨⟨(R (R Z775 u95 95) u111 111),(R (R Z5740 u60 60) u124 124),(R (R Z775 u95 95) u111 111),(R (R Z775 u95 95) u111 111)⟩,⟨(R u107 Z1827 107),(R (R (R Z7733 u30 30) u94 94) u95 95),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2737,Z3767⟩⟩,⟨⟨⟨Z87,(R (R Z4710 u60 60) u124 124),Z87,Z87⟩,⟨(R u87 Z1083 87),(R (R Z6739 u30 30) u94 94),(R u87 Z1083 87),(R u87 Z1083 87)⟩,Z2078,(R u113 Z2930 113)⟩,⟨⟨(R u87 Z346 87),(R Z5057 u78 78),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1317,(R (R Z7143 u30 30) u94 94),Z1317,Z1317⟩,(R u45 Z2312 45),(R Z3232 u64 64)⟩,⟨⟨Z565,Z5374,Z565,Z565⟩,⟨Z1588,(R (R Z7370 u16 16) u95 95),Z1588,Z1588⟩,(R u113 Z2553 113),Z3553⟩,⟨⟨(R Z905 u22 22),Z5772,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1877,(R (R (R Z7781 u30 30) u64 64) u94 94),Z1877,Z1877⟩,Z2777,Z3854⟩⟩,⟨⟨⟨(R u8 Z153 8),(R Z4912 u78 78),(R u8 Z153 8),(R u8 Z153 8)⟩,⟨(R u87 Z1178 87),(R (R Z6809 u30 30) u94 94),(R u87 Z1178 87),(R u87 Z1178 87)⟩,Z2155,Z2991⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R (R (R Z5145 u60 60) u78 78) u124 124),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1353,(R (R Z7229 u30 30) u94 94),Z1353,Z1353⟩,(R u45 Z2338 45),(R u112 Z3298 112)⟩,⟨⟨Z614,(R (R (R Z5461 u22 22) u60 60) u124 124),Z614,Z614⟩,⟨(R (R Z1675 u94 94) u95 95),(R (R (R Z7453 u30 30) u94 94) u95 95),(R (R Z1675 u94 94) u95 95),(R (R Z1675 u94 94) u95 95)⟩,Z2626,Z3618⟩,⟨⟨(R u87 Z969 87),(R (R Z5814 u60 60) u124 124),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u109 Z1930 109),(R Z7831 u64 64),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2804,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4541 u60 60) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1008,Z5859,Z1008,Z1008⟩,Z1996,Z2853⟩,⟨⟨(R u65 Z221 65),Z4981,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1229 87),Z6898,(R u87 Z1229 87),(R u87 Z1229 87)⟩,(R u43 Z2224 43),(R u45 Z3117 45)⟩,⟨⟨Z483,(R (R (R Z5219 u22 22) u60 60) u124 124),Z483,Z483⟩,⟨(R (R Z1435 u27 27) u60 60),(R Z7282 u64 64),(R (R Z1435 u27 27) u60 60),(R (R Z1435 u27 27) u60 60)⟩,(R u112 (R Z2485 u111 111) 112),Z3397⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z5651 u60 60) u124 124),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1775,(R (R Z7657 u30 30) u94 94),Z1775,Z1775⟩,(R u49 Z2700 49),Z3707⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4638 u60 60) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1039,(R Z6566 u64 64),Z1039,Z1039⟩,Z2049,Z2884⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z5023,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1287,(R Z7033 u64 64),Z1287,Z1287⟩,(R u112 (R u107 Z2269 107) 112),(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u43 Z521 43),Z5301,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R Z1491 u30 30),(R (R Z7342 u16 16) u64 64),(R Z1491 u30 30),(R Z1491 u30 30)⟩,(R u113 Z2519 113),Z3467⟩,⟨⟨(R u112 Z813 112),(R (R Z5750 u60 60) u124 124),(R u112 Z813 112),(R u112 Z813 112)⟩,⟨Z1849,(R (R Z7739 u30 30) u94 94),Z1849,Z1849⟩,(R Z2756 u22 22),Z3810⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4722 u60 60) u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1131,(R Z6764 u16 16),Z1131,Z1131⟩,(R u112 Z2086 112),Z2952⟩,⟨⟨(R u8 Z357 8),(R (R (R Z5070 u60 60) u78 78) u124 124),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1327,Z7164,Z1327,Z1327⟩,(R u109 Z2317 109),Z3237⟩,⟨⟨(R Z588 u16 16),(R (R Z5400 u60 60) u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1646 u16 16) u30 30),(R Z7377 u16 16),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,(R u113 Z2557 113),Z3581⟩,⟨⟨Z922,(R (R Z5786 u60 60) u124 124),Z922,Z922⟩,⟨Z1884,(R (R Z7785 u30 30) u94 94),Z1884,Z1884⟩,Z2781,Z3873⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (R (R Z4918 u60 60) u78 78) u124 124),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u87 Z1186 87),Z6824,(R u87 Z1186 87),(R u87 Z1186 87)⟩,Z2178,(R Z2995 u124 124)⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5154 u60 60) u78 78) u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1359 u94 94),(R (R Z7239 u30 30) u94 94),(R Z1359 u94 94),(R Z1359 u94 94)⟩,(R u112 (R u109 Z2358 109) 112),Z3305⟩,⟨⟨(R u45 Z622 45),(R Z5484 u22 22),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z7474,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2660,Z3637⟩,⟨⟨(R u91 (R u87 Z980 87) 91),Z5821,(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,Z1944,(R u87 Z2820 87),(R Z4146 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4554,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1019,(R (R Z5869 u60 60) u124 124),Z1019,Z1019⟩,Z2021,(R Z2866 u64 64)⟩,⟨⟨(R u65 Z231 65),Z5002,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1236 87),(R Z6928 u16 16),(R u87 Z1236 87),(R u87 Z1236 87)⟩,(R u107 Z2230 107),(R u109 Z3139 109)⟩,⟨⟨Z499,(R (R Z5265 u60 60) u124 124),Z499,Z499⟩,⟨(R u91 Z1442 91),(R Z7297 u16 16),(R u91 Z1442 91),(R u91 Z1442 91)⟩,(R u49 Z2505 49),Z3434⟩,⟨⟨(R Z746 u16 16),Z5713,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1781,(R (R Z7666 u64 64) u95 95),Z1781,Z1781⟩,(R u113 Z2714 113),Z3715⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4662 u60 60) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1064 u22 22) u23 23),(R (R Z6595 u30 30) u94 94),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,Z2055,Z2890⟩,⟨⟨(R u8 Z304 8),(R (R Z5039 u60 60) u124 124),(R u8 Z304 8),(R u8 Z304 8)⟩,⟨(R u91 Z1296 91),(R Z7065 u16 16),(R u91 Z1296 91),(R u91 Z1296 91)⟩,(R u112 (R u107 Z2275 107) 112),Z3205⟩,⟨⟨(R u107 Z545 107),(R (R Z5310 u60 60) u124 124),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R Z1514 u94 94) u95 95),(R (R Z7361 u16 16) u64 64),(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,(R u49 Z2528 49),Z3496⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5757,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1859,(R Z7745 u95 95),Z1859,Z1859⟩,Z2768,Z3823⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4726 u60 60) u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1142 u94 94),(R Z6774 u16 16),(R Z1142 u94 94),(R Z1142 u94 94)⟩,(R Z2098 u72 72),Z2965⟩,⟨⟨(R u8 Z365 8),(R (R Z5091 u22 22) u78 78),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1335,(R Z7186 u16 16),Z1335,Z1335⟩,(R u109 Z2325 109),Z3248⟩,⟨⟨Z597,(R (R Z5415 u60 60) u124 124),Z597,Z597⟩,⟨(R (R Z1650 u16 16) u64 64),Z7399,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u113 Z2602 113),Z3593⟩,⟨⟨Z927,(R (R Z5793 u60 60) u124 124),Z927,Z927⟩,⟨Z1889,(R (R Z7791 u30 30) u94 94),Z1889,Z1889⟩,Z2785,Z3877⟩⟩,⟨⟨⟨Z177,Z4936,Z177,Z177⟩,⟨(R (R u87 Z1195 87) u95 95),Z6846,(R (R u87 Z1195 87) u95 95),(R (R u87 Z1195 87) u95 95)⟩,Z2203,Z2999⟩,⟨⟨Z459,(R (R (R Z5175 u60 60) u78 78) u124 124),Z459,Z459⟩,⟨(R u91 Z1401 91),(R Z7256 u64 64),(R u91 Z1401 91),(R u91 Z1401 91)⟩,(R u45 (R u43 Z2393 43) 45),Z3317⟩,⟨⟨(R u45 Z631 45),(R (R (R Z5496 u22 22) u60 60) u124 124),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z7533 u30 30) u94 94),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2667,Z3654⟩,⟨⟨Z992,(R (R Z5835 u60 60) u124 124),Z992,Z992⟩,Z1956,(R u87 Z2828 87),(R (R (R Z4180 u60 60) u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4577 u60 60) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1031,(R Z6037 u16 16),Z1031,Z1031⟩,Z2032,Z2874⟩,⟨⟨(R u8 Z249 8),(R (R Z5009 u60 60) u124 124),(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1245,Z6976,Z1245,Z1245⟩,(R u107 Z2238 107),(R u109 Z3147 109)⟩,⟨⟨(R Z506 u78 78),(R (R Z5282 u60 60) u124 124),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1450,(R (R (R Z7311 u16 16) u30 30) u94 94),Z1450,Z1450⟩,(R u113 Z2509 113),Z3455⟩,⟨⟨Z752,Z5724,Z752,Z752⟩,⟨(R u43 Z1801 43),(R (R Z7688 u30 30) u94 94),(R u43 Z1801 43),(R u43 Z1801 43)⟩,(R u113 Z2725 113),Z3741⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4682 u60 60) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u87 Z1072 87),(R Z6723 u95 95),(R u87 Z1072 87),(R u87 Z1072 87)⟩,(R u8 Z2065 8),(R u49 Z2902 49)⟩,⟨⟨(R u87 Z340 87),Z5046,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1310,(R (R Z7119 u30 30) u94 94),Z1310,Z1310⟩,(R u45 Z2301 45),(R Z3209 u94 94)⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R (R Z5349 u60 60) u124 124),(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨(R Z1518 u95 95),(R (R (R Z7366 u16 16) u30 30) u94 94),(R Z1518 u95 95),(R Z1518 u95 95)⟩,(R u113 Z2549 113),Z3517⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5765 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1867,(R (R (R Z7771 u30 30) u94 94) u95 95),Z1867,Z1867⟩,Z2773,Z3829⟩⟩,⟨⟨⟨Z141,(R Z4904 u78 78),Z141,Z141⟩,⟨(R Z1146 u94 94),Z6781,(R Z1146 u94 94),(R Z1146 u94 94)⟩,(R u109 (R u107 Z2129 107) 109),Z2979⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R Z5121 u78 78),(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1342,(R (R Z7218 u30 30) u94 94),Z1342,Z1342⟩,(R u45 Z2334 45),(R (R Z3262 u95 95) u111 111)⟩,⟨⟨Z608,(R (R (R Z5440 u22 22) u60 60) u124 124),Z608,Z608⟩,⟨Z1671,Z7429,Z1671,Z1671⟩,(R u113 Z2613 113),Z3614⟩,⟨⟨(R Z959 u23 23),(R (R Z5804 u60 60) u124 124),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1913,(R Z7805 u95 95),Z1913,Z1913⟩,Z2792,Z3881⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4946,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R (R u87 Z1199 87) u95 95),(R (R (R Z6855 u30 30) u64 64) u94 94),(R (R u87 Z1199 87) u95 95),(R (R u87 Z1199 87) u95 95)⟩,(R u43 Z2213 43),(R u107 (R u91 Z3041 91) 107)⟩,⟨⟨Z470,(R (R (R Z5187 u60 60) u78 78) u124 124),Z470,Z470⟩,⟨(R u91 Z1410 91),(R (R Z7263 u30 30) u94 94),(R u91 Z1410 91),(R u91 Z1410 91)⟩,(R u112 Z2477 112),Z3326⟩,⟨⟨(R u109 Z659 109),(R (R Z5605 u60 60) u124 124),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1755,(R (R Z7634 u30 30) u94 94),Z1755,Z1755⟩,(R Z2676 u124 124),Z3672⟩,⟨⟨Z998,Z5841,Z998,Z998⟩,Z1976,(R u87 Z2833 87),(R (R Z4244 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4458 u60 60) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1004,(R (R Z5851 u60 60) u124 124),Z1004,Z1004⟩,Z1993,Z2844⟩,⟨⟨(R u1 Z195 1),(R Z4962 u22 22),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u8 Z1220 8),(R Z6882 u64 64),(R u8 Z1220 8),(R u8 Z1220 8)⟩,(R u43 Z2221 43),(R u45 Z3108 45)⟩,⟨⟨Z476,(R (R Z5205 u60 60) u124 124),Z476,Z476⟩,⟨Z1425,(R Z7277 u64 64),Z1425,Z1425⟩,(R u112 (R Z2482 u111 111) 112),Z3393⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z5640 u60 60) u124 124),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1771,(R (R (R Z7652 u30 30) u94 94) u95 95),Z1771,Z1771⟩,(R u49 Z2687 49),Z3683⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4610 u60 60) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1036,(R (R Z6198 u30 30) u94 94),Z1036,Z1036⟩,(R Z2046 u111 111),Z2880⟩,⟨⟨Z292,(R (R Z5018 u60 60) u124 124),Z292,Z292⟩,⟨(R u91 Z1283 91),(R (R Z7015 u64 64) u95 95),(R u91 Z1283 91),(R u91 Z1283 91)⟩,(R u43 Z2244 43),(R Z3179 u64 64)⟩,⟨⟨Z512,(R (R Z5295 u60 60) u124 124),Z512,Z512⟩,⟨Z1477,(R Z7336 u16 16),Z1477,Z1477⟩,(R u113 Z2515 113),Z3463⟩,⟨⟨(R (R Z776 u95 95) u111 111),Z5741,(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,⟨(R u107 Z1828 107),(R (R Z7734 u30 30) u94 94),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2746,Z3769⟩⟩,⟨⟨⟨Z88,(R (R Z4711 u60 60) u124 124),Z88,Z88⟩,⟨Z1093,Z6745,Z1093,Z1093⟩,(R u112 Z2080 112),(R u113 Z2937 113)⟩,⟨⟨(R Z348 u72 72),(R Z5060 u78 78),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1321,(R (R Z7151 u64 64) u95 95),Z1321,Z1321⟩,(R u109 Z2314 109),(R Z3234 u64 64)⟩,⟨⟨Z573,(R (R Z5379 u60 60) u124 124),Z573,Z573⟩,⟨(R (R Z1593 u23 23) u27 27),(R (R Z7372 u16 16) u95 95),(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,(R u113 Z2554 113),Z3557⟩,⟨⟨(R Z906 u22 22),(R (R Z5776 u60 60) u124 124),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1879,(R (R Z7782 u30 30) u94 94),Z1879,Z1879⟩,Z2778,Z3861⟩⟩,⟨⟨⟨Z156,(R Z4913 u78 78),Z156,Z156⟩,⟨(R u87 Z1180 87),Z6819,(R u87 Z1180 87),(R u87 Z1180 87)⟩,Z2175,Z2992⟩,⟨⟨Z406,(R Z5146 u78 78),Z406,Z406⟩,⟨(R Z1354 u94 94),Z7232,(R Z1354 u94 94),(R Z1354 u94 94)⟩,(R u45 Z2339 45),Z3299⟩,⟨⟨Z615,(R (R (R Z5470 u22 22) u60 60) u124 124),Z615,Z615⟩,⟨(R Z1676 u95 95),(R (R Z7455 u30 30) u94 94),(R Z1676 u95 95),(R Z1676 u95 95)⟩,Z2628,Z3620⟩,⟨⟨(R u91 Z970 91),(R (R Z5815 u60 60) u124 124),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u109 Z1931 109),(R Z7847 u64 64),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2816,(R (R Z3962 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4542 u60 60) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1009,(R (R Z5860 u60 60) u124 124),Z1009,Z1009⟩,Z2017,Z2856⟩,⟨⟨(R u65 Z225 65),Z4983,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1231 87),(R Z6920 u16 16),(R u87 Z1231 87),(R u87 Z1231 87)⟩,(R u107 Z2226 107),(R u45 Z3121 45)⟩,⟨⟨Z488,(R (R Z5244 u60 60) u124 124),Z488,Z488⟩,⟨(R (R Z1437 u27 27) u60 60),(R Z7292 u64 64),(R (R Z1437 u27 27) u60 60),(R (R Z1437 u27 27) u60 60)⟩,(R u112 (R Z2486 u111 111) 112),Z3418⟩,⟨⟨(R Z696 u30 30),Z5709,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1778,(R (R Z7658 u30 30) u94 94),Z1778,Z1778⟩,(R u113 Z2708 113),Z3708⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4639 u60 60) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1040,(R (R Z6577 u30 30) u94 94),Z1040,Z1040⟩,Z2050,Z2886⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R (R Z5026 u60 60) u124 124),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1290,(R Z7035 u64 64),Z1290,Z1290⟩,(R u107 Z2270 107),(R Z3183 u30 30)⟩,⟨⟨(R u43 Z525 43),Z5302,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1492,(R (R (R Z7344 u16 16) u30 30) u94 94),Z1492,Z1492⟩,(R u113 Z2521 113),Z3488⟩,⟨⟨(R u112 Z822 112),(R (R Z5751 u60 60) u124 124),(R u112 Z822 112),(R u112 Z822 112)⟩,⟨Z1850,(R (R (R Z7740 u30 30) u64 64) u94 94),Z1850,Z1850⟩,(R Z2757 u22 22),Z3811⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4723 u60 60) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1133,(R Z6765 u16 16),Z1133,Z1133⟩,Z2087,Z2953⟩,⟨⟨(R u8 Z359 8),(R Z5075 u78 78),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R Z1330 u30 30),(R Z7176 u16 16),(R Z1330 u30 30),(R Z1330 u30 30)⟩,(R u109 Z2322 109),Z3238⟩,⟨⟨(R Z590 u16 16),Z5404,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1647 u30 30) u64 64),(R Z7380 u16 16),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,(R u113 Z2558 113),Z3582⟩,⟨⟨Z923,(R (R Z5787 u60 60) u124 124),Z923,Z923⟩,⟨Z1885,(R (R (R Z7786 u30 30) u64 64) u94 94),Z1885,Z1885⟩,Z2782,Z3874⟩⟩,⟨⟨⟨Z161,Z4927,Z161,Z161⟩,⟨(R u87 Z1187 87),(R Z6828 u64 64),(R u87 Z1187 87),(R u87 Z1187 87)⟩,Z2180,(R Z2996 u124 124)⟩,⟨⟨(R u65 Z440 65),(R Z5156 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u91 Z1388 91),(R (R Z7248 u30 30) u94 94),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u109 Z2360 109),(R u112 Z3306 112)⟩,⟨⟨(R u45 Z625 45),(R (R (R Z5485 u22 22) u60 60) u124 124),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z7503 u30 30) u94 94),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,Z2661,Z3641⟩,⟨⟨Z989,(R (R Z5825 u60 60) u124 124),Z989,Z989⟩,Z1949,Z2821,(R (R (R Z4177 u60 60) u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4556,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1025,(R (R Z5870 u60 60) u124 124),Z1025,Z1025⟩,Z2022,Z2867⟩,⟨⟨(R u65 Z232 65),Z5004,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1238,(R Z6930 u16 16),Z1238,Z1238⟩,(R u107 Z2232 107),(R u109 Z3141 109)⟩,⟨⟨Z500,Z5273,Z500,Z500⟩,⟨(R u91 Z1444 91),(R (R (R Z7298 u16 16) u30 30) u94 94),(R u91 Z1444 91),(R u91 Z1444 91)⟩,(R u113 Z2506 113),Z3451⟩,⟨⟨(R Z747 u16 16),(R (R Z5714 u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1782,Z7673,Z1782,Z1782⟩,(R u113 Z2718 113),Z3733⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4663 u60 60) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1065 u22 22) u23 23),(R (R (R Z6597 u30 30) u64 64) u94 94),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,(R u8 Z2056 8),Z2891⟩,⟨⟨(R u8 Z305 8),Z5043,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1305,(R (R Z7073 u30 30) u94 94),Z1305,Z1305⟩,(R u107 Z2277 107),(R Z3206 u94 94)⟩,⟨⟨(R u107 Z547 107),(R (R Z5311 u60 60) u124 124),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R Z1515 u94 94) u95 95),(R (R (R (R Z7362 u16 16) u30 30) u94 94) u95 95),(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,(R u49 Z2529 49),Z3498⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5758 u60 60) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1862,(R (R Z7747 u64 64) u95 95),Z1862,Z1862⟩,Z2769,Z3826⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4727 u60 60) u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1143 u94 94),(R Z6776 u16 16),(R Z1143 u94 94),(R Z1143 u94 94)⟩,(R u45 (R u43 Z2103 43) 45),Z2966⟩,⟨⟨(R u8 Z366 8),(R (R Z5096 u22 22) u78 78),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1336,(R (R Z7193 u30 30) u94 94),Z1336,Z1336⟩,(R u109 Z2326 109),(R Z3258 u111 111)⟩,⟨⟨Z602,(R (R Z5416 u60 60) u124 124),Z602,Z602⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z7405,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,(R u113 Z2603 113),Z3595⟩,⟨⟨Z933,Z5798,Z933,Z933⟩,⟨Z1890,(R (R Z7792 u30 30) u94 94),Z1890,Z1890⟩,Z2786,Z3878⟩⟩,⟨⟨⟨Z181,Z4939,Z181,Z181⟩,⟨(R (R u87 Z1196 87) u95 95),(R Z6847 u64 64),(R (R u87 Z1196 87) u95 95),(R (R u87 Z1196 87) u95 95)⟩,Z2204,(R u43 Z3011 43)⟩,⟨⟨Z463,(R Z5176 u78 78),Z463,Z463⟩,⟨(R (R u91 Z1407 91) u95 95),(R (R (R Z7257 u30 30) u94 94) u95 95),(R (R u91 Z1407 91) u95 95),(R (R u91 Z1407 91) u95 95)⟩,(R u45 (R u43 Z2394 43) 45),Z3321⟩,⟨⟨(R u45 Z633 45),(R (R (R Z5503 u22 22) u60 60) u124 124),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1731,Z7552,Z1731,Z1731⟩,Z2670,Z3665⟩,⟨⟨Z993,(R (R Z5836 u60 60) u124 124),Z993,Z993⟩,Z1965,(R u87 Z2829 87),(R (R Z4241 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4578 u60 60) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1032,Z6073,Z1032,Z1032⟩,Z2035,Z2875⟩,⟨⟨(R u8 Z258 8),Z5010,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨(R Z1253 u72 72),(R Z6981 u64 64),(R Z1253 u72 72),(R Z1253 u72 72)⟩,(R u107 Z2239 107),(R u109 Z3150 109)⟩,⟨⟨(R Z507 u78 78),Z5283,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1451,(R Z7315 u16 16),Z1451,Z1451⟩,(R u113 Z2510 113),Z3456⟩,⟨⟨Z755,(R (R Z5729 u60 60) u124 124),Z755,Z755⟩,⟨(R u107 Z1815 107),(R (R Z7699 u30 30) u94 94),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2726 113),Z3756⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4683 u60 60) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1076,Z6725,Z1076,Z1076⟩,(R u8 Z2068 8),(R u113 Z2921 113)⟩,⟨⟨(R u87 Z342 87),(R (R Z5051 u60 60) u124 124),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1311,(R (R (R Z7137 u30 30) u94 94) u95 95),Z1311,Z1311⟩,(R u45 Z2309 45),(R Z3210 u94 94)⟩,⟨⟨(R u107 Z556 107),(R (R Z5370 u60 60) u124 124),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1575,(R (R (R Z7367 u16 16) u30 30) u94 94),Z1575,Z1575⟩,(R u113 Z2550 113),Z3519⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5766,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1870,(R (R (R Z7774 u30 30) u94 94) u95 95),Z1870,Z1870⟩,Z2774,Z3830⟩⟩,⟨⟨⟨(R u8 Z146 8),(R Z4905 u78 78),(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R Z1147 u94 94),Z6788,(R Z1147 u94 94),(R Z1147 u94 94)⟩,(R u109 (R u107 Z2139 107) 109),Z2982⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R (R Z5124 u60 60) u78 78) u124 124),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1343,(R Z7219 u95 95),Z1343,Z1343⟩,(R u45 Z2335 45),(R (R Z3263 u95 95) u111 111)⟩,⟨⟨Z610,(R Z5455 u22 22),Z610,Z610⟩,⟨(R (R Z1672 u94 94) u95 95),(R (R Z7435 u30 30) u94 94),(R (R Z1672 u94 94) u95 95),(R (R Z1672 u94 94) u95 95)⟩,(R u113 Z2614 113),Z3615⟩,⟨⟨(R Z960 u27 27),Z5806,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u109 Z1918 109),(R (R Z7807 u64 64) u95 95),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2793,Z3882⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4949 u60 60) u124 124),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R (R u87 Z1200 87) u95 95),(R (R Z6862 u64 64) u95 95),(R (R u87 Z1200 87) u95 95),(R (R u87 Z1200 87) u95 95)⟩,(R u43 Z2214 43),(R u107 Z3042 107)⟩,⟨⟨Z471,(R (R (R Z5190 u60 60) u78 78) u124 124),Z471,Z471⟩,⟨(R (R u91 Z1411 91) u95 95),(R (R (R Z7264 u30 30) u64 64) u94 94),(R (R u91 Z1411 91) u95 95),(R (R u91 Z1411 91) u95 95)⟩,(R u112 Z2478 112),Z3327⟩,⟨⟨(R u109 Z660 109),(R (R Z5614 u60 60) u124 124),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1756,(R (R Z7643 u30 30) u94 94),Z1756,Z1756⟩,(R Z2678 u124 124),Z3675⟩,⟨⟨Z999,Z5842,Z999,Z999⟩,Z1981,Z2834,(R (R Z4302 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4459 u60 60) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1005,(R (R Z5857 u60 60) u124 124),Z1005,Z1005⟩,Z1994,Z2846⟩,⟨⟨(R u1 Z201 1),(R (R (R Z4963 u22 22) u60 60) u124 124),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u8 Z1221 8),(R Z6885 u16 16),(R u8 Z1221 8),(R u8 Z1221 8)⟩,(R u43 Z2222 43),(R u45 Z3113 45)⟩,⟨⟨Z477,Z5207,Z477,Z477⟩,⟨Z1427,Z7279,Z1427,Z1427⟩,(R u112 (R Z2483 u111 111) 112),Z3394⟩,⟨⟨(R Z693 u16 16),(R (R Z5647 u60 60) u124 124),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1772,(R (R Z7654 u30 30) u94 94),Z1772,Z1772⟩,(R u49 Z2688 49),Z3684⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4612 u60 60) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1037,(R Z6461 u95 95),Z1037,Z1037⟩,(R Z2047 u111 111),Z2881⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z5019,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u91 Z1284 91),(R Z7021 u64 64),(R u91 Z1284 91),(R u91 Z1284 91)⟩,(R u43 Z2246 43),(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u43 Z516 43),Z5299,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R Z1489 u30 30),(R Z7337 u16 16),(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R u113 Z2516 113),Z3464⟩,⟨⟨Z809,(R (R Z5747 u60 60) u124 124),Z809,Z809⟩,⟨Z1833,(R (R Z7735 u30 30) u94 94),Z1833,Z1833⟩,Z2748,Z3773⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4712 u60 60) u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1127,(R Z6748 u16 16),Z1127,Z1127⟩,Z2081,Z2942⟩,⟨⟨(R u8 Z354 8),(R Z5067 u78 78),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1322,Z7155,Z1322,Z1322⟩,(R u109 Z2315 109),(R Z3235 u64 64)⟩,⟨⟨(R Z586 u16 16),Z5384,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1625,(R (R Z7374 u16 16) u95 95),Z1625,Z1625⟩,(R u113 Z2555 113),Z3560⟩,⟨⟨Z920,Z5777,Z920,Z920⟩,⟨Z1880,(R (R Z7783 u30 30) u94 94),Z1880,Z1880⟩,Z2779,Z3866⟩⟩,⟨⟨⟨(R u8 Z158 8),(R Z4914 u78 78),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u87 Z1181 87),(R (R Z6820 u30 30) u94 94),(R u87 Z1181 87),(R u87 Z1181 87)⟩,Z2176,(R Z2993 u124 124)⟩,⟨⟨(R u1 Z414 1),(R Z5147 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1355 u94 94),Z7236,(R Z1355 u94 94),(R Z1355 u94 94)⟩,(R u112 (R u109 Z2356 109) 112),(R u112 Z3300 112)⟩,⟨⟨Z616,(R (R (R Z5478 u22 22) u60 60) u124 124),Z616,Z616⟩,⟨(R Z1677 u94 94),(R (R Z7459 u30 30) u94 94),(R Z1677 u94 94),(R Z1677 u94 94)⟩,Z2640,Z3632⟩,⟨⟨(R u91 Z971 91),Z5819,(R u91 Z971 91),(R u91 Z971 91)⟩,Z1939,(R u87 Z2817 87),(R (R Z4110 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4543 u60 60) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1016,(R (R Z5861 u60 60) u124 124),Z1016,Z1016⟩,Z2018,(R Z2864 u64 64)⟩,⟨⟨(R u65 Z226 65),Z4987,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1232 87),(R (R (R Z6923 u16 16) u30 30) u94 94),(R u87 Z1232 87),(R u87 Z1232 87)⟩,(R u107 Z2228 107),(R u109 Z3134 109)⟩,⟨⟨Z489,Z5259,Z489,Z489⟩,⟨(R u91 Z1440 91),(R Z7293 u16 16),(R u91 Z1440 91),(R u91 Z1440 91)⟩,(R u49 Z2490 49),Z3432⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z5710,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1779,(R (R (R Z7659 u30 30) u64 64) u94 94),Z1779,Z1779⟩,(R u113 Z2712 113),Z3710⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4640 u60 60) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1041,(R (R Z6593 u30 30) u94 94),Z1041,Z1041⟩,Z2052,Z2888⟩,⟨⟨Z300,(R (R Z5033 u60 60) u124 124),Z300,Z300⟩,⟨(R u91 Z1292 91),(R (R Z7044 u30 30) u94 94),(R u91 Z1292 91),(R u91 Z1292 91)⟩,(R u107 Z2272 107),(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R u43 Z530 43),(R (R Z5307 u60 60) u124 124),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1510,(R (R (R Z7353 u16 16) u30 30) u94 94),Z1510,Z1510⟩,Z2522,Z3489⟩,⟨⟨(R (R Z824 u72 72) u78 78),Z5753,(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z1853,(R Z7743 u95 95),Z1853,Z1853⟩,Z2763,Z3813⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4724 u60 60) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1134,(R Z6767 u16 16),Z1134,Z1134⟩,(R u112 Z2089 112),Z2963⟩,⟨⟨(R u8 Z360 8),(R Z5079 u78 78),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R Z1332 u30 30),(R (R (R Z7179 u16 16) u30 30) u94 94),(R Z1332 u30 30),(R Z1332 u30 30)⟩,(R u109 Z2323 109),Z3239⟩,⟨⟨(R Z591 u16 16),(R (R Z5405 u60 60) u124 124),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z7386 u16 16),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,Z2574,Z3589⟩,⟨⟨Z924,Z5789,Z924,Z924⟩,⟨Z1886,(R (R Z7787 u30 30) u94 94),Z1886,Z1886⟩,Z2783,Z3875⟩⟩,⟨⟨⟨Z175,Z4931,Z175,Z175⟩,⟨(R u87 Z1190 87),(R (R Z6830 u30 30) u94 94),(R u87 Z1190 87),(R u87 Z1190 87)⟩,Z2201,Z2997⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5162 u60 60) u78 78) u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u91 Z1389 91),Z7253,(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u109 Z2361 109),(R u112 Z3310 112)⟩,⟨⟨(R u45 Z627 45),(R (R (R Z5491 u22 22) u60 60) u124 124),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7507,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2664,Z3652⟩,⟨⟨Z990,Z5826,Z990,Z990⟩,Z1950,(R u87 Z2822 87),(R (R (R Z4178 u60 60) u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4558,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1029,(R (R Z5872 u60 60) u124 124),Z1029,Z1029⟩,Z2028,Z2868⟩,⟨⟨(R u65 Z239 65),Z5005,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1240,(R (R Z6931 u16 16) u64 64),Z1240,Z1240⟩,(R u107 Z2233 107),(R u109 Z3143 109)⟩,⟨⟨Z501,(R (R Z5274 u60 60) u124 124),Z501,Z501⟩,⟨(R u91 Z1445 91),(R Z7302 u16 16),(R u91 Z1445 91),(R u91 Z1445 91)⟩,(R u113 Z2507 113),Z3452⟩,⟨⟨(R Z748 u16 16),Z5716,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1784,(R Z7677 u64 64),Z1784,Z1784⟩,(R u113 Z2719 113),Z3735⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4664 u60 60) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 Z1070 87),(R Z6715 u16 16),(R u87 Z1070 87),(R u87 Z1070 87)⟩,(R u8 Z2059 8),Z2892⟩,⟨⟨(R u8 Z307 8),(R (R Z5044 u60 60) u124 124),(R u8 Z307 8),(R u8 Z307 8)⟩,⟨Z1307,(R (R Z7086 u30 30) u94 94),Z1307,Z1307⟩,(R u45 Z2299 45),(R Z3207 u94 94)⟩,⟨⟨(R u107 (R u91 Z548 91) 107),(R (R (R Z5324 u22 22) u60 60) u124 124),(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨(R (R Z1516 u94 94) u95 95),(R (R (R Z7364 u16 16) u30 30) u94 94),(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,(R u49 Z2530 49),Z3500⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5761,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1863,(R Z7767 u64 64),Z1863,Z1863⟩,Z2770,Z3827⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4728 u60 60) u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1144,(R (R Z6778 u16 16) u64 64),Z1144,Z1144⟩,(R u45 (R u43 Z2114 43) 45),(R Z2968 u60 60)⟩,⟨⟨(R u8 Z369 8),(R (R (R (R Z5099 u22 22) u60 60) u78 78) u124 124),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1337,(R Z7207 u95 95),Z1337,Z1337⟩,(R u109 Z2327 109),(R (R Z3260 u95 95) u111 111)⟩,⟨⟨Z603,(R Z5436 u22 22),Z603,Z603⟩,⟨Z1668,Z7406,Z1668,Z1668⟩,(R u113 Z2604 113),Z3608⟩,⟨⟨Z934,(R (R Z5799 u60 60) u124 124),Z934,Z934⟩,⟨(R u45 Z1892 45),(R (R (R Z7796 u30 30) u64 64) u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2787,Z3879⟩⟩,⟨⟨⟨Z182,Z4941,Z182,Z182⟩,⟨(R u87 Z1197 87),(R (R (R Z6848 u30 30) u94 94) u95 95),(R u87 Z1197 87),(R u87 Z1197 87)⟩,Z2205,(R u43 Z3016 43)⟩,⟨⟨Z465,(R Z5179 u78 78),Z465,Z465⟩,⟨(R (R u91 Z1408 91) u95 95),(R (R Z7259 u30 30) u94 94),(R (R u91 Z1408 91) u95 95),(R (R u91 Z1408 91) u95 95)⟩,(R u45 (R u43 Z2395 43) 45),Z3322⟩,⟨⟨(R u45 Z634 45),(R (R (R Z5506 u22 22) u60 60) u124 124),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1742,(R (R Z7569 u30 30) u94 94),Z1742,Z1742⟩,Z2673,Z3670⟩,⟨⟨Z995,Z5839,Z995,Z995⟩,Z1967,(R u87 Z2831 87),(R (R Z4242 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4579 u60 60) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1033,Z6077,Z1033,Z1033⟩,Z2041,Z2876⟩,⟨⟨(R u8 Z262 8),Z5011,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1254,(R (R (R Z7001 u30 30) u94 94) u95 95),Z1254,Z1254⟩,(R u107 Z2240 107),(R u109 Z3151 109)⟩,⟨⟨(R Z508 u78 78),(R (R Z5289 u60 60) u124 124),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1453,(R (R (R Z7323 u16 16) u30 30) u94 94),Z1453,Z1453⟩,(R u113 Z2512 113),Z3458⟩,⟨⟨(R (R Z773 u95 95) u111 111),(R (R Z5735 u60 60) u124 124),(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,⟨(R u107 Z1818 107),(R (R Z7703 u30 30) u94 94),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2731,Z3763⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4684 u60 60) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1077,(R Z6730 u64 64),Z1077,Z1077⟩,Z2076,(R u113 Z2924 113)⟩,⟨⟨(R u87 Z343 87),(R (R Z5054 u60 60) u124 124),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1315,(R (R Z7139 u30 30) u94 94),Z1315,Z1315⟩,(R u45 Z2310 45),Z3211⟩,⟨⟨(R u107 (R u91 Z557 91) 107),Z5372,(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨Z1576,(R (R (R Z7368 u16 16) u30 30) u94 94),Z1576,Z1576⟩,(R u113 Z2551 113),Z3521⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5770,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1875,(R (R (R (R Z7775 u30 30) u64 64) u94 94) u95 95),Z1875,Z1875⟩,Z2775,Z3842⟩⟩,⟨⟨⟨Z150,(R Z4910 u78 78),Z150,Z150⟩,⟨(R u87 Z1175 87),Z6794,(R u87 Z1175 87),(R u87 Z1175 87)⟩,(R u109 (R u107 Z2140 107) 109),Z2989⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R Z5138 u78 78),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1347,Z7221,Z1347,Z1347⟩,(R u45 Z2336 45),(R u112 Z3293 112)⟩,⟨⟨Z611,(R Z5456 u22 22),Z611,Z611⟩,⟨(R (R Z1673 u94 94) u95 95),(R (R Z7444 u30 30) u94 94),(R (R Z1673 u94 94) u95 95),(R (R Z1673 u94 94) u95 95)⟩,(R u113 Z2616 113),Z3616⟩,⟨⟨(R u91 (R u87 Z967 87) 91),(R (R Z5811 u60 60) u124 124),(R u91 (R u87 Z967 87) 91),(R u91 (R u87 Z967 87) 91)⟩,⟨(R u109 Z1924 109),(R (R Z7816 u64 64) u95 95),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2795,Z3884⟩⟩,⟨⟨⟨(R Z190 u72 72),(R Z4955 u22 22),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1201,Z6869,Z1201,Z1201⟩,(R u43 Z2216 43),(R u107 (R u91 Z3044 91) 107)⟩,⟨⟨Z472,(R (R (R Z5191 u60 60) u78 78) u124 124),Z472,Z472⟩,⟨(R (R u91 Z1412 91) u95 95),(R Z7268 u95 95),(R (R u91 Z1412 91) u95 95),(R (R u91 Z1412 91) u95 95)⟩,(R u112 Z2479 112),Z3328⟩,⟨⟨(R u109 Z663 109),(R (R Z5622 u60 60) u124 124),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1768,Z7646,Z1768,Z1768⟩,(R Z2679 u124 124),Z3677⟩,⟨⟨Z1001,(R (R Z5847 u60 60) u124 124),Z1001,Z1001⟩,Z1990,Z2840,(R (R (R Z4358 u22 22) u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4460 u60 60) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1006,Z5858,Z1006,Z1006⟩,Z1995,Z2852⟩,⟨⟨(R u1 Z206 1),Z4980,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1228 87),(R (R Z6892 u30 30) u94 94),(R u87 Z1228 87),(R u87 Z1228 87)⟩,(R u43 Z2223 43),(R u45 Z3115 45)⟩,⟨⟨Z478,(R Z5216 u22 22),Z478,Z478⟩,⟨Z1430,Z7281,Z1430,Z1430⟩,(R u112 (R Z2484 u111 111) 112),Z3395⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z5650 u60 60) u124 124),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1774,(R (R Z7656 u30 30) u94 94),Z1774,Z1774⟩,(R u49 Z2694 49),Z3688⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4637 u60 60) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1038,Z6469,Z1038,Z1038⟩,(R Z2048 u111 111),Z2883⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z5020,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1286,(R Z7026 u64 64),Z1286,Z1286⟩,(R u43 Z2251 43),(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u43 Z519 43),(R (R Z5300 u60 60) u124 124),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1490 u30 30),(R Z7338 u16 16),(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R u113 Z2518 113),Z3465⟩,⟨⟨(R u112 Z810 112),Z5748,(R u112 Z810 112),(R u112 Z810 112)⟩,⟨Z1837,(R (R Z7736 u30 30) u94 94),Z1837,Z1837⟩,Z2751,Z3774⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4721 u60 60) u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1128,Z6758,Z1128,Z1128⟩,(R u112 Z2083 112),Z2946⟩,⟨⟨(R u8 Z356 8),(R Z5069 u78 78),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1323,Z7160,Z1323,Z1323⟩,(R u109 Z2316 109),(R Z3236 u64 64)⟩,⟨⟨(R Z587 u16 16),(R (R Z5394 u60 60) u124 124),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1630,(R (R Z7375 u16 16) u95 95),Z1630,Z1630⟩,(R u113 Z2556 113),Z3566⟩,⟨⟨Z921,(R (R Z5783 u60 60) u124 124),Z921,Z921⟩,⟨Z1883,(R (R Z7784 u30 30) u94 94),Z1883,Z1883⟩,Z2780,Z3868⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z4915 u78 78),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u87 Z1184 87),(R Z6821 u95 95),(R u87 Z1184 87),(R u87 Z1184 87)⟩,Z2177,(R Z2994 u124 124)⟩,⟨⟨(R u65 Z434 65),(R Z5151 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1356 u94 94),(R Z7237 u64 64),(R Z1356 u94 94),(R Z1356 u94 94)⟩,(R u112 (R u109 Z2357 109) 112),(R u112 Z3304 112)⟩,⟨⟨Z618,(R Z5481 u22 22),Z618,Z618⟩,⟨Z1678,(R (R (R Z7460 u30 30) u64 64) u94 94),Z1678,Z1678⟩,Z2647,Z3633⟩,⟨⟨(R u91 (R u87 Z979 87) 91),(R (R Z5820 u60 60) u124 124),(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,Z1943,Z2819,(R (R Z4112 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4544 u60 60) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1018,Z5862,Z1018,Z1018⟩,Z2020,(R Z2865 u64 64)⟩,⟨⟨(R u65 Z227 65),(R (R Z4988 u60 60) u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1234 87),(R Z6926 u16 16),(R u87 Z1234 87),(R u87 Z1234 87)⟩,(R u107 Z2229 107),(R u109 Z3137 109)⟩,⟨⟨Z495,Z5262,Z495,Z495⟩,⟨(R u91 Z1441 91),(R Z7295 u16 16),(R u91 Z1441 91),(R u91 Z1441 91)⟩,(R u49 Z2495 49),Z3433⟩,⟨⟨Z724,Z5711,Z724,Z724⟩,⟨Z1780,(R Z7661 u95 95),Z1780,Z1780⟩,(R u113 Z2713 113),Z3713⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4661 u60 60) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1042,(R (R Z6594 u30 30) u94 94),Z1042,Z1042⟩,(R u8 Z2053 8),Z2889⟩,⟨⟨(R u8 Z302 8),Z5036,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u91 Z1293 91),(R (R (R Z7059 u16 16) u30 30) u94 94),(R u91 Z1293 91),(R u91 Z1293 91)⟩,(R u112 (R u107 Z2273 107) 112),Z3195⟩,⟨⟨(R u107 Z542 107),Z5308,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R Z1513 u94 94) u95 95),(R Z7357 u16 16),(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,(R u49 Z2527 49),Z3491⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5754,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1858,(R Z7744 u95 95),Z1858,Z1858⟩,Z2764,Z3817⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4725 u60 60) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1140,(R (R (R Z6770 u16 16) u30 30) u94 94),Z1140,Z1140⟩,(R u112 Z2092 112),Z2964⟩,⟨⟨(R u8 Z363 8),(R (R (R Z5085 u60 60) u78 78) u124 124),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R Z1333 u30 30),(R (R Z7180 u16 16) u95 95),(R Z1333 u30 30),(R Z1333 u30 30)⟩,(R u109 Z2324 109),Z3242⟩,⟨⟨Z592,(R (R Z5412 u60 60) u124 124),Z592,Z592⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z7389 u16 16),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R u49 Z2579 49),Z3591⟩,⟨⟨Z926,Z5792,Z926,Z926⟩,⟨Z1888,(R (R Z7788 u30 30) u94 94),Z1888,Z1888⟩,Z2784,Z3876⟩⟩,⟨⟨⟨Z176,(R (R Z4934 u60 60) u124 124),Z176,Z176⟩,⟨(R u87 Z1193 87),(R (R Z6839 u30 30) u94 94),(R u87 Z1193 87),(R u87 Z1193 87)⟩,Z2202,(R Z2998 u124 124)⟩,⟨⟨Z455,(R (R (R Z5169 u60 60) u78 78) u124 124),Z455,Z455⟩,⟨(R u91 Z1390 91),Z7255,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u109 Z2363 109),(R Z3312 u124 124)⟩,⟨⟨(R u45 Z628 45),(R Z5495 u22 22),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R Z7531 u30 30) u94 94) u95 95),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2666,Z3653⟩,⟨⟨Z991,(R (R Z5832 u60 60) u124 124),Z991,Z991⟩,Z1953,(R u87 Z2823 87),(R (R (R Z4179 u60 60) u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4562,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1030,Z5953,Z1030,Z1030⟩,Z2029,Z2871⟩,⟨⟨Z247,Z5006,Z247,Z247⟩,⟨Z1242,(R (R Z6973 u30 30) u94 94),Z1242,Z1242⟩,(R u107 Z2234 107),(R u109 Z3145 109)⟩,⟨⟨Z505,Z5279,Z505,Z505⟩,⟨(R u91 Z1447 91),(R Z7310 u16 16),(R u91 Z1447 91),(R u91 Z1447 91)⟩,(R u113 Z2508 113),Z3454⟩,⟨⟨(R Z749 u16 16),(R (R Z5722 u60 60) u124 124),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u43 Z1789 43),(R Z7681 u64 64),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2720 113),Z3739⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4681 u60 60) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u87 Z1071 87),(R (R Z6722 u30 30) u94 94),(R u87 Z1071 87),(R u87 Z1071 87)⟩,(R u8 Z2062 8),(R u49 Z2898 49)⟩,⟨⟨(R u8 Z309 8),Z5045,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1309,(R (R Z7109 u30 30) u94 94),Z1309,Z1309⟩,(R u45 Z2300 45),(R Z3208 u94 94)⟩,⟨⟨(R u107 Z551 107),Z5341,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1517 u94 94),(R (R (R Z7365 u16 16) u30 30) u94 94),(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u49 Z2532 49),Z3501⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5764,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1866,(R (R (R Z7770 u30 30) u94 94) u95 95),Z1866,Z1866⟩,Z2772,Z3828⟩⟩,⟨⟨⟨Z139,Z4732,Z139,Z139⟩,⟨(R Z1145 u94 94),Z6779,(R Z1145 u94 94),(R Z1145 u94 94)⟩,(R u45 (R u43 Z2115 43) 45),Z2978⟩,⟨⟨(R u8 Z372 8),(R Z5117 u78 78),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1341,Z7217,Z1341,Z1341⟩,(R (R u109 Z2328 109) u111 111),(R (R Z3261 u95 95) u111 111)⟩,⟨⟨Z605,(R Z5439 u22 22),Z605,Z605⟩,⟨Z1670,(R (R Z7425 u30 30) u94 94),Z1670,Z1670⟩,(R u113 Z2605 113),Z3613⟩,⟨⟨(R (R Z957 u23 23) u27 27),Z5800,(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨(R u45 Z1905 45),(R (R Z7802 u64 64) u95 95),(R u45 Z1905 45),(R u45 Z1905 45)⟩,Z2789,Z3880⟩⟩,⟨⟨⟨Z187,Z4942,Z187,Z187⟩,⟨(R (R u87 Z1198 87) u95 95),(R (R Z6850 u30 30) u94 94),(R (R u87 Z1198 87) u95 95),(R (R u87 Z1198 87) u95 95)⟩,Z2206,(R u107 Z3037 107)⟩,⟨⟨Z466,(R (R (R Z5180 u60 60) u78 78) u124 124),Z466,Z466⟩,⟨(R (R u91 Z1409 91) u95 95),(R (R Z7262 u30 30) u94 94),(R (R u91 Z1409 91) u95 95),(R (R u91 Z1409 91) u95 95)⟩,(R u112 Z2476 112),Z3325⟩,⟨⟨(R u109 Z657 109),(R (R (R Z5507 u22 22) u60 60) u124 124),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1754,(R (R Z7599 u30 30) u94 94),Z1754,Z1754⟩,(R Z2675 u124 124),Z3671⟩,⟨⟨Z996,(R (R Z5840 u60 60) u124 124),Z996,Z996⟩,Z1968,(R u87 Z2832 87),(R (R Z4243 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4580 u60 60) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1034,Z6085,Z1034,Z1034⟩,(R Z2043 u111 111),Z2877⟩,⟨⟨(R Z272 u22 22),Z5012,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R Z1278 u27 27),(R (R Z7003 u30 30) u94 94),(R Z1278 u27 27),(R Z1278 u27 27)⟩,(R (R u107 Z2241 107) u111 111),Z3153⟩,⟨⟨(R Z510 u78 78),Z5290,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1465 u124 124),(R (R (R Z7334 u16 16) u30 30) u94 94),(R Z1465 u124 124),(R Z1465 u124 124)⟩,(R u113 Z2513 113),Z3460⟩,⟨⟨(R (R Z774 u95 95) u111 111),Z5739,(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,⟨(R u107 Z1819 107),(R (R (R Z7704 u30 30) u64 64) u94 94),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2734,Z3765⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4709 u60 60) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1082 87),(R Z6732 u16 16),(R u87 Z1082 87),(R u87 Z1082 87)⟩,(R u112 Z2077 112),(R u113 Z2928 113)⟩,⟨⟨(R u87 Z345 87),(R (R Z5055 u60 60) u124 124),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1316,(R (R Z7141 u30 30) u94 94),Z1316,Z1316⟩,(R u45 Z2311 45),Z3226⟩,⟨⟨(R u107 (R u91 Z558 91) 107),Z5373,(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨Z1582,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u94 94),Z1582,Z1582⟩,(R u113 Z2552 113),Z3525⟩,⟨⟨Z883,(R (R Z5771 u60 60) u124 124),Z883,Z883⟩,⟨Z1876,(R (R Z7780 u30 30) u94 94),Z1876,Z1876⟩,Z2776,Z3847⟩⟩,⟨⟨⟨(R u8 Z152 8),(R Z4911 u78 78),(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R u87 Z1177 87),Z6801,(R u87 Z1177 87),(R u87 Z1177 87)⟩,(R u109 (R u107 Z2141 107) 109),Z2990⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R Z5142 u78 78),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1349,Z7228,Z1349,Z1349⟩,(R u45 Z2337 45),Z3294⟩,⟨⟨Z613,(R Z5458 u22 22),Z613,Z613⟩,⟨(R (R Z1674 u94 94) u95 95),Z7448,(R (R Z1674 u94 94) u95 95),(R (R Z1674 u94 94) u95 95)⟩,(R u113 Z2617 113),Z3617⟩,⟨⟨(R u87 Z968 87),Z5812,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u109 Z1925 109),(R Z7822 u64 64),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2801,Z3885⟩⟩,⟨⟨⟨(R Z192 u72 72),(R Z4957 u22 22),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u8 Z1218 8),(R Z6873 u64 64),(R u8 Z1218 8),(R u8 Z1218 8)⟩,(R u43 Z2217 43),(R u107 (R u91 Z3045 91) 107)⟩,⟨⟨Z474,Z5195,Z474,Z474⟩,⟨Z1413,(R Z7270 u95 95),Z1413,Z1413⟩,(R u112 Z2480 112),Z3375⟩,⟨⟨(R u109 Z664 109),(R (R Z5629 u60 60) u124 124),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1769,Z7647,Z1769,Z1769⟩,(R Z2680 u124 124),Z3680⟩,⟨⟨Z1002,Z5848,Z1002,Z1002⟩,Z1991,Z2841,(R (R (R Z4360 u22 22) u60 60) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25960 ok25960)
