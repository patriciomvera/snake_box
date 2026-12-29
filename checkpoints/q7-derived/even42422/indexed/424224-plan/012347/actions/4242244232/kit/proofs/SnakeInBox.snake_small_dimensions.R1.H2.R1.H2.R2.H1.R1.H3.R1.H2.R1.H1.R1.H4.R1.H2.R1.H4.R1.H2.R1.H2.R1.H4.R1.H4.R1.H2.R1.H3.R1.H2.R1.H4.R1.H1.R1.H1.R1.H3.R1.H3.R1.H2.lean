import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s25155 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 33874049064) (lf 3589) (lf 3589)) (node (lf 14914708015) (lf 14045636759592) (lf 14914708015) (lf 14914708015)) (node (lf 109141) (lf 15349183967274) (lf 109141) (lf 109141)) (node (lf 13096848487663700) (lf 6203878945082404) (lf 13096848487663700) (lf 13096848487663700))) (node (node (lf 26879528068) (lf 12070928) (lf 26879528068) (lf 26879528068)) (node (lf 24878343847) (lf 14181197181998) (lf 24878343847) (lf 24878343847)) (node (lf 108187) (lf 14311925749768) (lf 108187) (lf 108187)) (node (lf 34021169372) (lf 8389845784776742) (lf 34021169372) (lf 34021169372))) (node (node (lf 109205) (lf 17349552955408) (lf 109205) (lf 109205)) (node (lf 49901744) (lf 17069305282632) (lf 49901744) (lf 49901744)) (node (lf 29151847) (lf 8316586795498504) (lf 29151847) (lf 29151847)) (node (lf 203051) (lf 16386402865212) (lf 203051) (lf 203051))) (node (node (lf 14107824679) (lf 33855393822) (lf 14107824679) (lf 14107824679)) (node (lf 10354461197) (lf 29977240588) (lf 10354461197) (lf 10354461197)) (node (lf 32408705709) (lf 24711819276) (lf 32408705709) (lf 32408705709)) (lf 218023))) (node (node (node (lf 99979) (lf 33874049070) (lf 99979) (lf 99979)) (node (lf 6589012521) (lf 33317503016) (lf 6589012521) (lf 6589012521)) (node (lf 36375) (lf 28366108720) (lf 36375) (lf 36375)) (node (lf 62071) (lf 6486041118662692) (lf 62071) (lf 62071))) (node (node (lf 9432437527680004) (lf 26862440464) (lf 9432437527680004) (lf 9432437527680004)) (node (lf 21456597831704) (lf 17074673999918) (lf 21456597831704) (lf 21456597831704)) (node (lf 114383) (lf 6203737748031496) (lf 114383) (lf 114383)) (node (lf 199555) (lf 13079533877290) (lf 199555) (lf 199555))) (node (node (lf 79499) (lf 23097530392) (lf 79499) (lf 79499)) (node (lf 30791801541) (lf 8883531609600076) (lf 30791801541) (lf 30791801541)) (node (lf 6489412817325690920) (lf 16374323223564) (lf 6489412817325690920) (lf 6489412817325690920)) (lf 207161)) (node (node (lf 5372023466279846922) (lf 24452819998) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 10892383815) (lf 15346760698894) (lf 10892383815) (lf 10892383815)) (node (lf 6597218146260130862) (lf 16243326221324) (lf 6597218146260130862) (lf 6597218146260130862)) (lf 201089))) (node (node (node (lf 51712645) (lf 17344194476104) (lf 51712645) (lf 51712645)) (node (lf 10774259678340642) (lf 12804933317676) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 8670640303869078) (lf 16247775352888) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 33484559065) (lf 14315683870756) (lf 33484559065) (lf 33484559065))) (node (node (lf 54075014) (lf 25189392) (lf 54075014) (lf 54075014)) (node (lf 25684698779) (lf 16517131452470) (lf 25684698779) (lf 25684698779)) (node (lf 124647) (lf 8314937528044552) (lf 124647) (lf 124647)) (node (lf 211217) (lf 8316179847344176) (lf 211217) (lf 211217))) (node (node (lf 85667) (lf 14181197181976) (lf 85667) (lf 85667)) (node (lf 10890807817) (lf 8883536441438320) (lf 10890807817) (lf 10890807817)) (node (lf 28628523) (lf 15964957591564) (lf 28628523) (lf 28628523)) (lf 209227)) (node (node (lf 14641550885) (lf 28479367198) (lf 14641550885) (lf 14641550885)) (node (lf 107089) (lf 15349178200084) (lf 107089) (lf 107089)) (node (lf 29679185) (lf 7330050785432590) (lf 29679185) (lf 29679185)) (lf 33337176080))) (node (node (node (lf 43855495) (lf 16521171361876) (lf 43855495) (lf 43855495)) (node (lf 48581269) (lf 8880641096588332) (lf 48581269) (lf 48581269)) (node (lf 47691) (lf 15352412020804) (lf 47691) (lf 47691)) (node (lf 65922747) (lf 8174891259944998) (lf 65922747) (lf 65922747))) (node (node (lf 9575653213214728) (lf 17344184225808) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 97855) (lf 8740317803096122) (lf 97855) (lf 97855)) (node (lf 28625477) (lf 8597099701624840) (lf 28625477) (lf 28625477)) (node (lf 215327) (lf 16792278825016) (lf 215327) (lf 215327))) (node (node (lf 5299825683971458054) (lf 28479367192) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 7614145052117128) (lf 15352396292104) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 6561611630829422636) (lf 14316489167884) (lf 6561611630829422636) (lf 6561611630829422636)) (lf 220075)) (node (node (lf 31855040165) (lf 24979725352) (lf 31855040165) (lf 31855040165)) (node (lf 15187874321) (lf 14522670142502) (lf 15187874321) (lf 15187874321)) (node (lf 32408720049) (lf 8388193296097294) (lf 32408720049) (lf 32408720049)) (lf 26221245470)))) (node (node (node (node (lf 4650039322884967428) (lf 23128227884) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 14910510631) (lf 17344184225832) (lf 14910510631) (lf 14910510631)) (node (lf 6128138514200037396) (lf 15349989276714) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 65399539) (lf 8174203796737060) (lf 65399539) (lf 65399539))) (node (node (lf 71179) (lf 33317466128) (lf 71179) (lf 71179)) (node (lf 25683650215) (lf 26868748334) (lf 25683650215) (lf 25683650215)) (node (lf 8811378329097370) (lf 5991119685426184) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 64121) (lf 6486041923969066) (lf 64121) (lf 64121))) (node (node (lf 8138247) (lf 26862435352) (lf 8138247) (lf 8138247)) (node (lf 102083) (lf 8883531072729160) (lf 102083) (lf 102083)) (node (lf 64869095) (lf 8317823746088968) (lf 64869095) (lf 64869095)) (lf 201009)) (node (node (lf 14105727525) (lf 23110637598) (lf 14105727525) (lf 14105727525)) (node (lf 14649952781) (lf 28369779724) (lf 14649952781) (lf 14649952781)) (node (lf 34019318445) (lf 16242520911884) (lf 34019318445) (lf 34019318445)) (lf 205173))) (node (node (node (lf 3412485) (lf 13770116599866) (lf 3412485) (lf 3412485)) (node (lf 6588486161) (lf 17350626701352) (lf 6588486161) (lf 6588486161)) (node (lf 114393) (lf 15352406777904) (lf 114393) (lf 114393)) (node (lf 65400551) (lf 8174890991509540) (lf 65400551) (lf 65400551))) (node (node (lf 9434640309819908) (lf 32241635344) (lf 9434640309819908) (lf 9434640309819908)) (node (lf 127673) (lf 8457055581008950) (lf 127673) (lf 127673)) (node (lf 58981) (lf 6907425195051016) (lf 58981) (lf 58981)) (node (lf 207763) (lf 16240641865770) (lf 207763) (lf 207763))) (node (node (lf 113301) (lf 23110637592) (lf 113301) (lf 113301)) (node (lf 8036632260609156) (lf 8742244632813646) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 33483510501) (lf 12664262633484) (lf 33483510501) (lf 33483510501)) (lf 203069)) (node (node (lf 12804953031818) (lf 17342305170462) (lf 12804953031818) (lf 12804953031818)) (node (lf 11759150178276366) (lf 15348102881294) (lf 11759150178276366) (lf 11759150178276366)) (node (lf 32275027174) (lf 16798721298444) (lf 32275027174) (lf 32275027174)) (lf 23128201232))) (node (node (node (lf 69127) (lf 14595960645708) (lf 69127) (lf 69127)) (node (lf 48064147) (lf 7191378906877996) (lf 48064147) (lf 48064147)) (node (lf 31765077) (lf 28371355708) (lf 31765077) (lf 31765077)) (node (lf 17144231350456) (lf 16789594470436) (lf 17144231350456) (lf 17144231350456))) (node (node (lf 10876100109) (lf 24452819984) (lf 10876100109) (lf 10876100109)) (node (lf 33737762475) (lf 8883528656810038) (lf 33737762475) (lf 33737762475)) (node (lf 120515) (lf 6485625043702792) (lf 120515) (lf 120515)) (node (lf 198933) (lf 15966568216624) (lf 198933) (lf 198933))) (node (node (lf 10276865685341188) (lf 17067426214936) (lf 10276865685341188) (lf 10276865685341188)) (node (lf 5912387943877871624) (lf 15346490689544) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 62773995) (lf 11704602217484) (lf 62773995) (lf 62773995)) (lf 211285)) (node (node (lf 8200149541) (lf 33855422494) (lf 8200149541) (lf 8200149541)) (node (lf 13040393801) (lf 15347303339044) (lf 13040393801) (lf 13040393801)) (node (lf 29678161) (lf 8315625528123406) (lf 29678161) (lf 29678161)) (lf 25007256600))) (node (node (node (lf 5507387911) (lf 32255041632) (lf 5507387911) (lf 5507387911)) (node (lf 24742807700) (lf 8881053413451820) (lf 24742807700) (lf 24742807700)) (node (lf 63003) (lf 16798749354088) (lf 63003) (lf 63003)) (node (lf 32828013) (lf 6697697377021990) (lf 32828013) (lf 32828013))) (node (node (lf 47000211) (lf 17344721098768) (lf 47000211) (lf 47000211)) (node (lf 16545327) (lf 17342305189946) (lf 16545327) (lf 16545327)) (node (lf 26511909) (lf 7331012052807688) (lf 26511909) (lf 26511909)) (node (lf 198949) (lf 13494536666172) (lf 198949) (lf 198949))) (node (node (lf 30917873314) (lf 32241664024) (lf 30917873314) (lf 30917873314)) (node (lf 8177645701662856) (lf 28357172236) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 6561611630827837484) (lf 16790399767564) (lf 6561611630827837484) (lf 6561611630827837484)) (lf 202089)) (node (node (lf 16241464267940) (lf 28476202024) (lf 16241464267940) (lf 16241464267940)) (node (lf 32401366729) (lf 29974100006) (lf 32401366729) (lf 32401366729)) (node (lf 16593399697584) (lf 11427313110036) (lf 16593399697584) (lf 16593399697584)) (lf 28505319454)))) (node (node (node (node (lf 83589) (lf 26894700590) (lf 83589) (lf 83589)) (node (lf 8468057615) (lf 17069842143272) (lf 8468057615) (lf 8468057615)) (node (lf 7755433910044820) (lf 16246161070122) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 34022484693) (lf 6485628801799204) (lf 34022484693) (lf 34022484693))) (node (node (lf 40705675) (lf 24441797648) (lf 40705675) (lf 40705675)) (node (lf 8668436978558102) (lf 16520352668718) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 24422989) (lf 7328125834763272) (lf 24422989) (lf 24422989)) (node (lf 62049) (lf 8597104265027626) (lf 62049) (lf 62049))) (node (node (lf 24467285126) (lf 33855388696) (lf 24467285126) (lf 24467285126)) (node (lf 11427678725) (lf 8458845240207436) (lf 11427678725) (lf 11427678725)) (node (lf 62770855) (lf 8601222870259720) (lf 62770855) (lf 62770855)) (lf 202035)) (node (node (lf 7663276553) (lf 24441805854) (lf 7663276553) (lf 7663276553)) (node (lf 31867640517) (lf 29985120268) (lf 31867640517) (lf 31867640517)) (node (lf 8882986311850156) (lf 26324531212) (lf 8882986311850156) (lf 8882986311850156)) (lf 199555))) (node (node (node (lf 5511685) (lf 25007276090) (lf 5511685) (lf 5511685)) (node (lf 5480321169996402704) (lf 23110638636) (lf 5480321169996402704) (lf 5480321169996402704)) (node (lf 108231) (lf 16797529073712) (lf 108231) (lf 108231)) (node (lf 17075645566134) (lf 6697697108586532) (lf 17075645566134) (lf 17075645566134))) (node (node (lf 6316368399) (lf 23110637584) (lf 6316368399) (lf 6316368399)) (node (lf 8202774059) (lf 7473130105772086) (lf 8202774059) (lf 8202774059)) (node (lf 58987) (lf 8385168833792008) (lf 58987) (lf 58987)) (node (lf 201993) (lf 7331428933073962) (lf 201993) (lf 201993))) (node (node (lf 19662099985422) (lf 26862443544) (lf 19662099985422) (lf 19662099985422)) (node (lf 54366919) (lf 17070915895380) (lf 54366919) (lf 54366919)) (node (lf 8742248285587656) (lf 11429454825484) (lf 8742248285587656) (lf 8742248285587656)) (lf 209815)) (node (node (lf 16105366963338) (lf 17344184225822) (lf 16105366963338) (lf 16105366963338)) (node (lf 32132931215) (lf 15352397864974) (lf 32132931215) (lf 32132931215)) (node (lf 32139496654) (lf 7329638468569102) (lf 32139496654) (lf 32139496654)) (lf 27431573520))) (node (node (node (lf 10235399) (lf 14596229081166) (lf 10235399) (lf 10235399)) (node (lf 32664022707) (lf 8880228779724844) (lf 32664022707) (lf 32664022707)) (node (lf 25473561) (lf 31733897276) (lf 25473561) (lf 25473561)) (node (lf 17143959761080) (lf 8389845516341284) (lf 17143959761080) (lf 17143959761080))) (node (node (lf 6581131785) (lf 13768878748688) (lf 6581131785) (lf 6581131785)) (node (lf 17205419660442) (lf 8880230658773050) (lf 17205419660442) (lf 17205419660442)) (node (lf 100003) (lf 8385581150655496) (lf 100003) (lf 100003)) (node (lf 208149) (lf 8317829114798128) (lf 208149) (lf 208149))) (node (node (lf 10280714512909316) (lf 17344184225816) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 31327621829) (lf 14523467587592) (lf 31327621829) (lf 31327621829)) (node (lf 65920747) (lf 13078996995084) (lf 65920747) (lf 65920747)) (lf 210267)) (node (node (lf 14645748269) (lf 23097530408) (lf 14645748269) (lf 14645748269)) (node (lf 13040392777) (lf 15349182394404) (lf 13040392777) (lf 13040392777)) (node (lf 29663793) (lf 13488094214158) (lf 29663793) (lf 29663793)) (lf 25200152))) (node (node (node (lf 9804456457) (lf 17074693664880) (lf 9804456457) (lf 9804456457)) (node (lf 32797444244) (lf 8742240069410860) (lf 32797444244) (lf 32797444244)) (node (lf 113355) (lf 11288257239048) (lf 113355) (lf 113355)) (node (lf 16807942717) (lf 13078997006374) (lf 16807942717) (lf 16807942717))) (node (node (lf 11415071237) (lf 28479367184) (lf 11415071237) (lf 11415071237)) (node (lf 16543263) (lf 14045642004552) (lf 16543263) (lf 16543263)) (node (lf 61196965) (lf 13487288907784) (lf 61196965) (lf 61196965)) (node (lf 207141) (lf 16793084132412) (lf 207141) (lf 207141))) (node (node (lf 6587436581) (lf 17349552955416) (lf 6587436581) (lf 6587436581)) (node (lf 54368971) (lf 29973563404) (lf 54368971) (lf 54368971)) (node (lf 34019333837) (lf 13080339177484) (lf 34019333837) (lf 34019333837)) (lf 200045)) (node (node (lf 6589011495) (lf 33855396904) (lf 6589011495) (lf 6589011495)) (node (lf 32267148488) (lf 15972892725286) (lf 32267148488) (lf 32267148488)) (node (lf 124531) (lf 6696732888421396) (lf 124531) (lf 124531)) (lf 33865660446)))) (node (node (node (node (lf 83591) (lf 51167278) (lf 83591) (lf 83591)) (node (lf 5442533085787212814) (lf 17344989535272) (lf 5442533085787212814) (lf 5442533085787212814)) (node (lf 45639) (lf 16795916888106) (lf 45639) (lf 45639)) (node (lf 66448101) (lf 7330053738222628) (lf 66448101) (lf 66448101))) (node (node (lf 53302923) (lf 33317469200) (lf 53302923) (lf 53302923)) (node (lf 7664849433) (lf 17345794844718) (lf 7664849433) (lf 7664849433)) (node (lf 113365) (lf 10188751906824) (lf 113365) (lf 113365)) (node (lf 32825953) (lf 6697697913892906) (lf 32825953) (lf 32825953))) (node (node (lf 79387) (lf 28476198936) (lf 79387) (lf 79387)) (node (lf 28642218693) (lf 17069842153548) (lf 28642218693) (lf 28642218693)) (node (lf 119401) (lf 12113699413004) (lf 119401) (lf 119401)) (lf 219447)) (node (node (lf 87595) (lf 32241638430) (lf 87595) (lf 87595)) (node (lf 16247379040970) (lf 32002333708) (lf 16247379040970) (lf 16247379040970)) (node (lf 15195754031) (lf 31972685836) (lf 15195754031) (lf 15195754031)) (lf 211867))) (node (node (node (lf 18098693) (lf 14045667956808) (lf 18098693) (lf 18098693)) (node (lf 63267501) (lf 12530055408684) (lf 63267501) (lf 63267501)) (node (lf 126687) (lf 29978818616) (lf 126687) (lf 126687)) (node (lf 16271069753) (lf 8386546981433380) (lf 16271069753) (lf 16271069753))) (node (node (lf 37557382) (lf 24441805840) (lf 37557382) (lf 37557382)) (node (lf 5660817894048293914) (lf 8880504999811126) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 124645) (lf 11425702497288) (lf 124645) (lf 124645)) (node (lf 203021) (lf 8315767530480688) (lf 203021) (lf 203021))) (node (node (lf 20003) (lf 24452819992) (lf 20003) (lf 20003)) (node (lf 54365831) (lf 8883532683341908) (lf 54365831) (lf 54365831)) (node (lf 17074703682760) (lf 22027454476) (lf 17074703682760) (lf 17074703682760)) (lf 204101)) (node (node (lf 6588487181) (lf 17344721098782) (lf 6588487181) (lf 6588487181)) (node (lf 7825252091006094) (lf 16797520160782) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 15195757105) (lf 8314938333350926) (lf 15195757105) (lf 15195757105)) (lf 42778640))) (node (node (node (lf 52236935) (lf 17070130262094) (lf 52236935) (lf 52236935)) (node (lf 64320179) (lf 8880503657633836) (lf 64320179) (lf 64320179)) (node (lf 65385173) (lf 15972899016766) (lf 65385173) (lf 65385173)) (node (lf 63035) (lf 6486041387098150) (lf 63035) (lf 63035))) (node (node (lf 9573450028423176) (lf 14045636759568) (lf 9573450028423176) (lf 9573450028423176)) (node (lf 21732013667372) (lf 8739905486232634) (lf 21732013667372) (lf 21732013667372)) (node (lf 30724709) (lf 6908249828777992) (lf 30724709) (lf 30724709)) (node (lf 217369) (lf 14318368225336) (lf 217369) (lf 217369))) (node (node (lf 85543) (lf 17344721098776) (lf 85543) (lf 85543)) (node (lf 31329723081) (lf 29966235656) (lf 31329723081) (lf 31329723081)) (node (lf 61707947) (lf 12667215434764) (lf 61707947) (lf 61707947)) (lf 211297)) (node (node (lf 14641547789) (lf 16515789248552) (lf 14641547789) (lf 14641547789)) (node (lf 13040392721) (lf 15972892200996) (lf 13040392721) (lf 13040392721)) (node (lf 32409244369) (lf 16374323247118) (lf 32409244369) (lf 32409244369)) (lf 32263430168))) (node (node (node (lf 4758337232222555140) (lf 17350636927096) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 8470687271) (lf 14180660309038) (lf 8470687271) (lf 8470687271)) (node (lf 128735) (lf 12662652016648) (lf 128735) (lf 128735)) (node (lf 34022746348) (lf 16240104994854) (lf 34022746348) (lf 34022746348))) (node (node (lf 76435) (lf 32241664016) (lf 76435) (lf 76435)) (node (lf 50164401) (lf 14595397822536) (lf 50164401) (lf 50164401)) (node (lf 64342725) (lf 16373517940744) (lf 64342725) (lf 64342725)) (node (lf 202023) (lf 15970863194172) (lf 202023) (lf 202023))) (node (node (lf 7663276583) (lf 24979722270) (lf 7663276583) (lf 7663276583)) (node (lf 54367883) (lf 29975139340) (lf 54367883) (lf 54367883)) (node (lf 32408718029) (lf 16241447165964) (lf 32408718029) (lf 32408718029)) (lf 209261)) (node (node (lf 8468586023) (lf 14593515615272) (lf 8468586023) (lf 8468586023)) (node (lf 109267) (lf 14523476500522) (lf 109267) (lf 109267)) (node (lf 65922739) (lf 13076581087252) (lf 65922739) (lf 65922739)) (lf 42778664))))) (node (node (node (node (node (lf 5639) (lf 13425307579436) (lf 5639) (lf 5639)) (node (lf 14911036943) (lf 26868748328) (lf 14911036943) (lf 14911036943)) (node (lf 15727897109) (lf 28364535850) (lf 15727897109) (lf 15727897109)) (node (lf 13097123365570644) (lf 6485353923890212) (lf 13097123365570644) (lf 13097123365570644))) (node (node (lf 26879528068) (lf 24979714064) (lf 26879528068) (lf 26879528068)) (node (lf 24878343831) (lf 24989692974) (lf 24878343831) (lf 24878343831)) (node (lf 128715) (lf 16236078438408) (lf 128715) (lf 128715)) (node (lf 61039) (lf 8390120662685734) (lf 61039) (lf 61039))) (node (node (lf 8139287) (lf 17350626701328) (lf 8139287) (lf 8139287)) (node (lf 35395) (lf 17344184238152) (lf 35395) (lf 35395)) (node (lf 27577895) (lf 8386955540200456) (lf 27577895) (lf 27577895)) (node (lf 204075) (lf 16798721298492) (lf 204075) (lf 204075))) (node (node (lf 14103629321) (lf 23097530398) (lf 14103629321) (lf 14103629321)) (node (lf 14651005509) (lf 29978816524) (lf 14651005509) (lf 14651005509)) (node (lf 34019330765) (lf 13081412923404) (lf 34019330765) (lf 34019330765)) (lf 199029))) (node (node (node (lf 99987) (lf 14182432414774) (lf 99987) (lf 99987)) (node (lf 6589012497) (lf 33855422504) (lf 6589012497) (lf 6589012497)) (node (lf 60951) (lf 29976721456) (lf 60951) (lf 60951)) (node (lf 31780407) (lf 12116655366180) (lf 31780407) (lf 31780407))) (node (node (lf 9434636550935556) (lf 27400359952) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 94903) (lf 17349552955438) (lf 94903) (lf 94903)) (node (lf 24202299093072) (lf 6485212726839304) (lf 24202299093072) (lf 24202299093072)) (node (lf 201607) (lf 13491852310570) (lf 201607) (lf 201607))) (node (node (lf 95899) (lf 12804923349016) (lf 95899) (lf 95899)) (node (lf 28642216581) (lf 8881057976854606) (lf 28642216581) (lf 28642216581)) (node (lf 33483510503) (lf 11702186289164) (lf 33483510503) (lf 33483510503)) (lf 212283)) (node (node (lf 5372024290913567754) (lf 16517131430942) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 14919441935) (lf 14522663851022) (lf 14919441935) (lf 14919441935)) (node (lf 32409245391) (lf 16380765699084) (lf 32409245391) (lf 32409245391)) (lf 51130384))) (node (node (node (lf 43330181) (lf 17344202864712) (lf 43330181) (lf 43330181)) (node (lf 10774259140674578) (lf 8457054238831660) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 111193) (lf 16385214307384) (lf 111193) (lf 111193)) (node (lf 33484559033) (lf 15964957603876) (lf 33484559033) (lf 33484559033))) (node (node (lf 27686409350) (lf 32241638416) (lf 27686409350) (lf 27686409350)) (node (lf 33738815155) (lf 17066889363510) (lf 33738815155) (lf 33738815155)) (node (lf 118467) (lf 8385306272746504) (lf 118467) (lf 118467)) (node (lf 216337) (lf 13080339183664) (lf 216337) (lf 216337))) (node (node (lf 87715) (lf 14593515615256) (lf 87715) (lf 87715)) (node (lf 14112033289) (lf 28355598344) (lf 14112033289) (lf 14112033289)) (node (lf 29152843) (lf 16239836547084) (lf 29152843) (lf 29152843)) (lf 210255)) (node (node (lf 8199099917) (lf 17345794844702) (lf 8199099917) (lf 8199099917)) (node (lf 10892384841) (lf 15349983509524) (lf 10892384841) (lf 10892384841)) (node (lf 29679153) (lf 8174475721856014) (lf 29679153) (lf 29679153)) (lf 33865660432))) (node (node (node (lf 52252295) (lf 16521179750484) (lf 52252295) (lf 52252295)) (node (lf 64320165) (lf 14591639726124) (lf 64320165) (lf 64320165)) (node (lf 47643) (lf 15972903735376) (lf 47643) (lf 47643)) (node (lf 65918651) (lf 8315628749348902) (lf 65918651) (lf 65918651))) (node (node (lf 75283) (lf 27405621264) (lf 75283) (lf 75283)) (node (lf 8471211551) (lf 8881055292500026) (lf 8471211551) (lf 8471211551)) (node (lf 28625445) (lf 12250336224264) (lf 28625445) (lf 28625445)) (node (lf 217375) (lf 8316593237949496) (lf 217375) (lf 217375))) (node (node (lf 5299825684776764422) (lf 16521157978136) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 8177095005538440) (lf 15972884860936) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 6561189211801688108) (lf 15965762901004) (lf 6561189211801688108) (lf 6561189211801688108)) (lf 221537)) (node (node (lf 31856089765) (lf 26862443560) (lf 31856089765) (lf 31856089765)) (node (lf 15192072721) (lf 15347303863334) (lf 15192072721) (lf 15192072721)) (node (lf 32408707761) (lf 8390117441460238) (lf 32408707761) (lf 32408707761)) (lf 26894700574)))) (node (node (node (node (lf 69253) (lf 26217594924) (lf 69253) (lf 69253)) (node (lf 8468059663) (lf 14595931543592) (lf 8468059663) (lf 8468059663)) (node (lf 6128983214411523092) (lf 14526160865322) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 66448115) (lf 8314941286140964) (lf 66448115) (lf 66448115))) (node (node (lf 3938827) (lf 33855385616) (lf 3938827) (lf 3938827)) (node (lf 24608853655) (lf 27405621294) (lf 24608853655) (lf 24608853655)) (node (lf 25475669) (lf 9776435043336) (lf 25475669) (lf 25475669)) (node (lf 64113) (lf 12117460672554) (lf 64113) (lf 64113))) (node (node (lf 14433815) (lf 27669314584) (lf 14433815) (lf 14433815)) (node (lf 104131) (lf 14183617829964) (lf 104131) (lf 104131)) (node (lf 61198023) (lf 8388192490790920) (lf 61198023) (lf 61198023)) (lf 203057)) (node (node (lf 7661177353) (lf 16515789248542) (lf 7661177353) (lf 7661177353)) (node (lf 31864494795) (lf 29980392460) (lf 31864494795) (lf 31864494795)) (node (lf 8882986311862476) (lf 16379960389644) (lf 8882986311862476) (lf 8882986311862476)) (lf 207221))) (node (node (node (lf 5509637) (lf 14044994508858) (lf 5509637) (lf 5509637)) (node (lf 15179469329) (lf 12530044394540) (lf 15179469329) (lf 15179469329)) (node (lf 111303) (lf 15972895346736) (lf 111303) (lf 111303)) (node (lf 65400503) (lf 8315628480913444) (lf 65400503) (lf 65400503))) (node (node (lf 73231) (lf 33317474320) (lf 73231) (lf 73231)) (node (lf 95803) (lf 8879268049220662) (lf 95803) (lf 95803)) (node (lf 51747) (lf 7329637663262728) (lf 51747) (lf 51747)) (node (lf 208131) (lf 16378081343530) (lf 208131) (lf 208131))) (node (node (lf 57750676) (lf 16515789248536) (lf 57750676) (lf 57750676)) (node (lf 8036632797480068) (lf 8882982122217550) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 32407669449) (lf 19879962636) (lf 32407669449) (lf 32407669449)) (lf 205117)) (node (node (lf 16105367230114) (lf 14045636759582) (lf 16105367230114) (lf 16105367230114)) (node (lf 11759150178274318) (lf 15349176627214) (lf 11759150178274318) (lf 11759150178274318)) (node (lf 16524813913294) (lf 16799258171404) (lf 16524813913294) (lf 16524813913294)) (lf 26217568272))) (node (node (node (lf 3936775) (lf 27423195212) (lf 3936775) (lf 3936775)) (node (lf 63794867) (lf 13767005999148) (lf 63794867) (lf 63794867)) (node (lf 23374361) (lf 28374507580) (lf 23374361) (lf 23374361)) (node (lf 17144231342264) (lf 8175853064191012) (lf 17144231342264) (lf 17144231342264))) (node (node (lf 6581132809) (lf 16517131430928) (lf 6581132809) (lf 6581132809)) (node (lf 13081846043802) (lf 13768885047354) (lf 13081846043802) (lf 13081846043802)) (node (lf 120483) (lf 11700580406280) (lf 120483) (lf 120483)) (node (lf 202005) (lf 16241447172144) (lf 202005) (lf 202005))) (node (node (lf 10280714513697314) (lf 17342305170456) (lf 10280714513697314) (lf 10280714513697314)) (node (lf 31325523653) (lf 14522662278152) (lf 31325523653) (lf 31325523653)) (node (lf 65919723) (lf 12116920650764) (lf 65919723) (lf 65919723)) (lf 212309)) (node (node (lf 6588484109) (lf 17074673999902) (lf 6588484109) (lf 6588484109)) (node (lf 10892382737) (lf 14523474927652) (lf 10892382737) (lf 10892382737)) (node (lf 29678129) (lf 12663458394126) (lf 29678129) (lf 29678129)) (lf 26221245464))) (node (node (node (lf 3359904261) (lf 32263430240) (lf 3359904261) (lf 3359904261)) (node (lf 32797451428) (lf 16515789275180) (lf 32797451428) (lf 32797451428)) (node (lf 12182188888462362) (lf 16386969361516) (lf 12182188888462362) (lf 12182188888462362)) (node (lf 32827965) (lf 7331016079339558) (lf 32827965) (lf 32827965))) (node (node (lf 47001235) (lf 27674057744) (lf 47001235) (lf 47001235)) (node (lf 16545311) (lf 8742241948459066) (lf 16545311) (lf 16545311)) (node (lf 62247653) (lf 8175436989231112) (lf 62247653) (lf 62247653)) (node (lf 199973) (lf 15968447265852) (lf 199973) (lf 199973))) (node (node (lf 30913938566) (lf 33317503000) (lf 30913938566) (lf 30913938566)) (node (lf 104011) (lf 29967784972) (lf 104011) (lf 104011)) (node (lf 34020383467) (lf 12255702310924) (lf 34020383467) (lf 34020383467)) (lf 204137)) (node (node (lf 31721609898) (lf 25189416) (lf 31721609898) (lf 31721609898)) (node (lf 32401365705) (lf 15349988228134) (lf 32401365705) (lf 32401365705)) (node (lf 16593399685296) (lf 6204151675507732) (lf 16593399685296) (lf 16593399685296)) (lf 51167262)))) (node (node (node (node (lf 99973) (lf 27431573550) (lf 99973) (lf 99973)) (node (lf 14914706983) (lf 17344721098792) (lf 14914706983) (lf 14914706983)) (node (lf 8600134121530516) (lf 16247771682858) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 66450165) (lf 11704338502692) (lf 66450165) (lf 66450165))) (node (node (lf 44899979) (lf 24979717136) (lf 44899979) (lf 44899979)) (node (lf 8668024526163094) (lf 17070110579758) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 32815701) (lf 8383657005292552) (lf 32815701) (lf 32815701)) (node (lf 57953) (lf 6486179362923562) (lf 57953) (lf 57953))) (node (node (lf 7656974857) (lf 12079128) (lf 7656974857) (lf 7656974857)) (node (lf 5840188786643076100) (lf 8740320219015244) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 64868007) (lf 11289062546444) (lf 64868007) (lf 64868007)) (lf 210231)) (node (node (lf 14107828777) (lf 24979725342) (lf 14107828777) (lf 14107828777)) (node (lf 8318658068976836) (lf 31197024268) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 8882779749193900) (lf 27938289676) (lf 8882779749193900) (lf 8882779749193900)) (lf 201607))) (node (node (node (lf 9705989) (lf 26221264954) (lf 9705989) (lf 9705989)) (node (lf 10703752285149200) (lf 16515789249580) (lf 10703752285149200) (lf 10703752285149200)) (node (lf 126675) (lf 15349186064434) (lf 126675) (lf 126675)) (node (lf 127609) (lf 7331015810904100) (lf 127609) (lf 127609))) (node (node (lf 10611335695) (lf 16515789248528) (lf 10611335695) (lf 10611335695)) (node (lf 8202769947) (lf 14043226085430) (lf 8202769947) (lf 8202769947)) (node (lf 6381115388755739682) (lf 5992768952880136) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 206089) (lf 8316591358901290) (lf 206089) (lf 206089))) (node (node (lf 19662099983374) (lf 25189400) (lf 19662099983374) (lf 19662099983374)) (node (lf 60658375) (lf 17345794850900) (lf 60658375) (lf 60658375)) (node (lf 17074703682788) (lf 11704333781004) (lf 17074703682788) (lf 17074703682788)) (lf 222127)) (node (node (lf 88621) (lf 14595931543582) (lf 88621) (lf 88621)) (node (lf 32132404879) (lf 15972886433806) (lf 32132404879) (lf 32132404879)) (node (lf 123505) (lf 8314800894396430) (lf 123505) (lf 123505)) (lf 27700010000))) (node (node (node (lf 37556871) (lf 27700019278) (lf 37556871) (lf 37556871)) (node (lf 8527424342803602) (lf 7473128763594796) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 23368217) (lf 32002333756) (lf 23368217) (lf 23368217)) (node (lf 128635) (lf 8600951750447140) (lf 128635) (lf 128635))) (node (node (lf 10876099081) (lf 24989692944) (lf 10876099081) (lf 10876099081)) (node (lf 17205014647962) (lf 7473130642643002) (lf 17205014647962) (lf 17205014647962)) (node (lf 8530729332999330) (lf 6486037360566280) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 211225) (lf 8390122004863024) (lf 211225) (lf 211225))) (node (node (lf 45435525) (lf 14595931543576) (lf 45435525) (lf 45435525)) (node (lf 28104297097) (lf 15348101308424) (lf 28104297097) (lf 28104297097)) (node (lf 62772939) (lf 16377544461324) (lf 62772939) (lf 62772939)) (lf 212315)) (node (node (lf 14642600461) (lf 12804923349032) (lf 14642600461) (lf 14642600461)) (node (lf 15187876425) (lf 28362962980) (lf 15187876425) (lf 15187876425)) (node (lf 32409246441) (lf 14312731080718) (lf 32409246441) (lf 32409246441)) (lf 51167256))) (node (node (node (lf 9808650761) (lf 17349563185264) (lf 9808650761) (lf 9808650761)) (node (lf 93751) (lf 8882977558814764) (lf 93751) (lf 93751)) (node (lf 128733) (lf 11700575672328) (lf 128733) (lf 128733)) (node (lf 34023009005) (lf 13491315439654) (lf 34023009005) (lf 34023009005))) (node (node (lf 18969802318852) (lf 16521157978128) (lf 18969802318852) (lf 18969802318852)) (node (lf 16539167) (lf 8458294947518536) (lf 16539167) (lf 16539167)) (node (lf 64346853) (lf 14311925774344) (lf 64346853) (lf 64346853)) (node (lf 208165) (lf 14319978842172) (lf 208165) (lf 208165))) (node (node (lf 7661178405) (lf 17350626701336) (lf 7661178405) (lf 7661178405)) (node (lf 61709003) (lf 28363475980) (lf 61709003) (lf 61709003)) (node (lf 34019333805) (lf 13492657610764) (lf 34019333805) (lf 34019333805)) (lf 203117)) (node (node (lf 8468586027) (lf 24452820008) (lf 8468586027) (lf 8468586027)) (node (lf 32267147464) (lf 16247770634278) (lf 32267147464) (lf 32267147464)) (node (lf 30729779) (lf 8174476527162388) (lf 30729779) (lf 30729779)) (lf 33874049054)))) (node (node (node (node (lf 99975) (lf 32263430190) (lf 99975) (lf 99975)) (node (lf 5444222897855681550) (lf 28479367208) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 45591) (lf 15348380230704) (lf 45591) (lf 45591)) (node (lf 66448085) (lf 8174478674646052) (lf 66448085) (lf 66448085))) (node (node (lf 13904191757451) (lf 33855388688) (lf 13904191757451) (lf 13904191757451)) (node (lf 16255315481) (lf 32241664046) (lf 16255315481) (lf 16255315481)) (node (lf 66435789) (lf 7328538151626760) (lf 66435789) (lf 66435789)) (node (lf 31777377) (lf 6908804147998762) (lf 31777377) (lf 31777377))) (node (node (lf 8140307) (lf 25186328) (lf 8140307) (lf 8140307)) (node (lf 30789702341) (lf 17344721109068) (lf 30789702341) (lf 30789702341)) (node (lf 6489413298765219912) (lf 12663457324044) (lf 6489413298765219912) (lf 6489413298765219912)) (lf 198969)) (node (node (lf 7931189803) (lf 33317477406) (lf 7931189803) (lf 7931189803)) (node (lf 16247378252996) (lf 32807643148) (lf 16247378252996) (lf 16247378252996)) (node (lf 29679183) (lf 32779565068) (lf 29679183) (lf 29679183)) (lf 217471))) (node (node (node (lf 18106885) (lf 14183106911304) (lf 18106885) (lf 18106885)) (node (lf 63005356) (lf 8456779360922668) (lf 63005356) (lf 63005356)) (node (lf 114327) (lf 15349992946744) (lf 114327) (lf 114327)) (node (lf 31773241) (lf 8597653215539236) (lf 31773241) (lf 31773241))) (node (node (lf 27686409350) (lf 24979725328) (lf 27686409350) (lf 27686409350)) (node (lf 5660817894048289818) (lf 14180665039926) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 117443) (lf 6696456399899656) (lf 117443) (lf 117443)) (node (lf 204045) (lf 12668021796912) (lf 204045) (lf 204045))) (node (node (lf 22051) (lf 16517131430936) (lf 22051) (lf 22051)) (node (lf 8106588688450694) (lf 17074673999968) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 17074703681736) (lf 13078728558604) (lf 17074703681736) (lf 17074703681736)) (lf 206149)) (node (node (lf 14642600491) (lf 27674057758) (lf 14642600491) (lf 14642600491)) (node (lf 8389164252632206) (lf 15346762271764) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 29679209) (lf 6204150870201358) (lf 29679209) (lf 29679209)) (lf 51167248))) (node (node (node (lf 39657095) (lf 17344999782478) (lf 39657095) (lf 39657095)) (node (lf 47008405) (lf 14179322862636) (lf 47008405) (lf 47008405)) (node (lf 65385161) (lf 16247776925758) (lf 65385161) (lf 65385161)) (node (lf 66451187) (lf 12116923801638) (lf 66451187) (lf 66451187))) (node (node (lf 9575649051678728) (lf 26868748304) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 42445339194) (lf 8880642975636538) (lf 42445339194) (lf 42445339194)) (node (lf 27576901) (lf 7330462296989704) (lf 27576901) (lf 27576901)) (node (lf 218393) (lf 15967641958456) (lf 218393) (lf 218393))) (node (node (lf 7394316839) (lf 27674057752) (lf 7394316839) (lf 7394316839)) (node (lf 31327621769) (lf 15349980363784) (lf 31327621769) (lf 31327621769)) (node (lf 8812479994762410) (lf 22832763916) (lf 8812479994762410) (lf 8812479994762410)) (lf 213345)) (node (node (lf 14645746189) (lf 17065547159592) (lf 14645746189) (lf 14645746189)) (node (lf 15187876369) (lf 16246159497252) (lf 15187876369) (lf 15187876369)) (node (lf 32409244337) (lf 16786641680398) (lf 32409244337) (lf 32409244337)) (lf 33337176088))) (node (node (node (lf 4758337233296296964) (lf 17350626701379) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 8470160935) (lf 24452820014) (lf 8470160935) (lf 8470160935)) (node (lf 114331) (lf 18269345800) (lf 114331) (lf 114331)) (node (lf 34022746332) (lf 16377544472614) (lf 34022746332) (lf 34022746332))) (node (node (lf 55913107) (lf 33317502992) (lf 55913107) (lf 55913107)) (node (lf 97977) (lf 8458844703336520) (lf 97977) (lf 97977)) (node (lf 64342693) (lf 16785836374024) (lf 64342693) (lf 64342693)) (node (lf 208167) (lf 16245742149692) (lf 208167) (lf 208167))) (node (node (lf 6587436553) (lf 26862440478) (lf 6587436553) (lf 6587436553)) (node (lf 8247326714725514) (lf 28366102540) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 32408717997) (lf 16378886643724) (lf 32408717997) (lf 32408717997)) (lf 201071)) (node (node (lf 6589009423) (lf 24989692968) (lf 6589009423) (lf 6589009423)) (node (lf 108227) (lf 15348110221354) (lf 108227) (lf 108227)) (node (lf 8813030826419378) (lf 13488899520532) (lf 8813030826419378) (lf 8813030826419378)) (lf 51167272))))) (node (node (node (node (node (lf 9735) (lf 14591657289772) (lf 9735) (lf 9735)) (node (lf 8468059687) (lf 16519547359272) (lf 8468059687) (lf 8468059687)) (node (lf 15725791765) (lf 29975148586) (lf 15725791765) (lf 15725791765)) (node (lf 13097123769010260) (lf 11429460593700) (lf 13097123769010260) (lf 13097123769010260))) (node (node (lf 52499078) (lf 27400351760) (lf 52499078) (lf 52499078)) (node (lf 33200369331) (lf 16517668303918) (lf 33200369331) (lf 33200369331)) (node (lf 104091) (lf 5217063493704712) (lf 104091) (lf 104091)) (node (lf 56895) (lf 8601226896791590) (lf 56895) (lf 56895))) (node (node (lf 14430743) (lf 10501144) (lf 14430743) (lf 14430743)) (node (lf 38467) (lf 8742243827507272) (lf 38467) (lf 38467)) (node (lf 29150759) (lf 7331836686534664) (lf 29150759) (lf 29150759)) (node (lf 216367) (lf 16386939738172) (lf 216367) (lf 216367))) (node (node (lf 7663276581) (lf 12530044393502) (lf 7663276581) (lf 7663276581)) (node (lf 10891856397) (lf 55343116) (lf 10891856397) (lf 10891856397)) (node (lf 34019330733) (lf 13493731356684) (lf 34019330733) (lf 34019330733)) (lf 200053))) (node (node (node (lf 6836920372497540) (lf 24470405174) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 6589010449) (lf 17074673999912) (lf 6589010449) (lf 6589010449)) (node (lf 12041175985327126) (lf 14525357128752) (lf 12041175985327126) (lf 12041175985327126)) (node (lf 60983) (lf 6908253586874404) (lf 60983) (lf 60983))) (node (node (lf 4830535838627795972) (lf 27669319696) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 65368759) (lf 17350626701358) (lf 65368759) (lf 65368759)) (node (lf 52837) (lf 11288263542792) (lf 52837) (lf 52837)) (node (lf 203659) (lf 14316489177130) (lf 203659) (lf 203659))) (node (node (lf 49100427) (lf 13766999693336) (lf 49100427) (lf 49100427)) (node (lf 8036632798268098) (lf 17070110589006) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 32407670473) (lf 12114504722444) (lf 32407670473) (lf 32407670473)) (lf 198973)) (node (node (lf 25144153739) (lf 17341768297502) (lf 25144153739) (lf 25144153739)) (node (lf 14918915655) (lf 15347297571854) (lf 14918915655) (lf 14918915655)) (node (lf 32409243343) (lf 16245742149644) (lf 32409243343) (lf 32409243343)) (lf 51133456))) (node (node (node (lf 51718789) (lf 14183643782220) (lf 51718789) (lf 51718789)) (node (lf 10774259677545490) (lf 8738529217639468) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 25473621) (lf 16797531170872) (lf 25473621) (lf 25473621)) (node (lf 33481405113) (lf 16239836559396) (lf 33481405113) (lf 33481405113))) (node (node (lf 2285640201) (lf 33317477392) (lf 2285640201) (lf 2285640201)) (node (lf 25684694683) (lf 17341768319030) (lf 25684694683) (lf 25684694683)) (node (lf 118435) (lf 6204150064894984) (lf 118435) (lf 118435)) (node (lf 220433) (lf 13492657616944) (lf 220433) (lf 220433))) (node (node (lf 91811) (lf 24989692952) (lf 91811) (lf 91811)) (node (lf 14114132489) (lf 29966211080) (lf 14114132489) (lf 14114132489)) (node (lf 29152811) (lf 16377276024844) (lf 29152811) (lf 29152811)) (lf 215375)) (node (node (lf 14645746219) (lf 32241664030) (lf 14645746219) (lf 14645746219)) (node (lf 13040393805) (lf 15346766466084) (lf 13040393805) (lf 13040393805)) (node (lf 29678185) (lf 6486038165872654) (lf 29678185) (lf 29678185)) (lf 33874049040))) (node (node (node (lf 6977933276680327) (lf 17345805088852) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 64320149) (lf 8458840945240108) (lf 64320149) (lf 64320149)) (node (lf 42571) (lf 16248993536104) (lf 42571) (lf 42571)) (node (lf 129661) (lf 12254362756134) (lf 129661) (lf 129661))) (node (node (lf 13380115) (lf 16520084232208) (lf 13380115) (lf 13380115)) (node (lf 16545335) (lf 16517668323386) (lf 16545335) (lf 16545335)) (node (lf 30722629) (lf 7330599735944200) (lf 30722629) (lf 30722629)) (node (lf 218399) (lf 8317005554812984) (lf 218399) (lf 218399))) (node (node (lf 31052353159) (lf 17070915889176) (lf 31052353159) (lf 31052353159)) (node (lf 8177644761352328) (lf 16247762769928) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 6561611630829410348) (lf 16240641856524) (lf 6561611630829410348) (lf 6561611630829410348)) (lf 197987)) (node (node (lf 23667758244) (lf 27400363048) (lf 23667758244) (lf 23667758244)) (node (lf 28105874121) (lf 15348109172774) (lf 28105874121) (lf 28105874121)) (node (lf 32407659185) (lf 8601223675566094) (lf 32407659185) (lf 32407659185)) (lf 27431573534)))) (node (node (node (node (lf 71301) (lf 17065558470700) (lf 71301) (lf 71301)) (node (lf 14914706987) (lf 27405621288) (lf 14914706987) (lf 14914706987)) (node (lf 32939281045) (lf 15971283161130) (lf 32939281045) (lf 32939281045)) (node (lf 64349909) (lf 8385310030842916) (lf 64349909) (lf 64349909))) (node (node (lf 11278859) (lf 10501136) (lf 11278859) (lf 11278859)) (node (lf 6697699689188502) (lf 17344721098798) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 25475661) (lf 6694807132445704) (lf 25475661) (lf 25475661)) (node (lf 64097) (lf 6908254392180778) (lf 64097) (lf 64097))) (node (node (lf 48049811) (lf 25181208) (lf 48049811) (lf 48049811)) (node (lf 100933) (lf 8880645391555660) (lf 100933) (lf 100933)) (node (lf 61197991) (lf 8599298724896776) (lf 61197991) (lf 61197991)) (lf 207153)) (node (node (lf 14107824677) (lf 17065547159582) (lf 14107824677) (lf 14107824677)) (node (lf 31863445189) (lf 28371355660) (lf 31863445189) (lf 31863445189)) (node (lf 8882986311862444) (lf 16792278822924) (lf 8882986311862444) (lf 8882986311862444)) (lf 203659))) (node (node (node (lf 9703941) (lf 14182433463354) (lf 9703941) (lf 9703941)) (node (lf 10699422554935312) (lf 12804923350060) (lf 10699422554935312) (lf 10699422554935312)) (node (lf 126681) (lf 16247773255728) (lf 126681) (lf 126681)) (node (lf 64874167) (lf 8597103459721252) (lf 64874167) (lf 64874167))) (node (node (lf 4165213707) (lf 33855393808) (lf 4165213707) (lf 4165213707)) (node (lf 8471737907) (lf 13768348176438) (lf 8471737907) (lf 8471737907)) (node (lf 54887) (lf 8174062599686152) (lf 54887) (lf 54887)) (node (lf 209815) (lf 16790399776810) (lf 209815) (lf 209815))) (node (node (lf 19657937923086) (lf 17065547159576) (lf 19657937923086) (lf 19657937923086)) (node (lf 101959) (lf 8883531878035534) (lf 101959) (lf 101959)) (node (lf 33481411273) (lf 13076581066764) (lf 33481411273) (lf 33481411273)) (lf 207165)) (node (node (lf 16103487915146) (lf 26868748318) (lf 16103487915146) (lf 16103487915146)) (node (lf 11759150042745870) (lf 29967808526) (lf 11759150042745870) (lf 11759150042745870)) (node (lf 32275027150) (lf 5992632319232014) (lf 32275027150) (lf 32275027150)) (lf 51141648))) (node (node (node (lf 10228231) (lf 27431583820) (lf 10228231) (lf 10228231)) (node (lf 49112723) (lf 8458016311513132) (lf 49112723) (lf 49112723)) (node (lf 25473609) (lf 31197024316) (lf 25473609) (lf 25473609)) (node (lf 8777846451450040) (lf 8316590553594916) (lf 8777846451450040) (lf 8777846451450040))) (node (node (lf 10876100105) (lf 17066889341968) (lf 10876100105) (lf 10876100105)) (node (lf 17205419664554) (lf 8458018190561338) (lf 17205419664554) (lf 17205419664554)) (node (lf 124611) (lf 6696731277808648) (lf 124611) (lf 124611)) (node (lf 205077) (lf 16378886649904) (lf 205077) (lf 205077))) (node (node (lf 5263725831013024772) (lf 26868748312) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 31327621831) (lf 15347295998984) (lf 31327621831) (lf 31327621831)) (node (lf 62248651) (lf 12666678561804) (lf 62248651) (lf 62248651)) (lf 214359)) (node (node (lf 14642600485) (lf 17349552955422) (lf 14642600485) (lf 14642600485)) (node (lf 13040393745) (lf 15348108648484) (lf 13040393745) (lf 13040393745)) (node (lf 29676113) (lf 7331012858114062) (lf 29676113) (lf 29676113)) (lf 27700010008))) (node (node (node (lf 9802355205) (lf 33337176160) (lf 9802355205) (lf 9802355205)) (node (lf 32797451412) (lf 17065547186220) (lf 32797451412) (lf 32797451412)) (node (lf 114397) (lf 16799286225004) (lf 114397) (lf 114397)) (node (lf 32823869) (lf 8175441015762982) (lf 32823869) (lf 32823869))) (node (node (lf 7400970914441363) (lf 17070110579728) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 8470158879) (lf 8882979437862970) (lf 8470158879) (lf 8470158879)) (node (lf 64344805) (lf 8316174478635016) (lf 64344805) (lf 64344805)) (node (lf 202021) (lf 16243326221372) (lf 202021) (lf 202021))) (node (node (lf 15829951136902) (lf 33855422488) (lf 15829951136902) (lf 15829951136902)) (node (lf 20748875) (lf 29969360908) (lf 20748875) (lf 20748875)) (node (lf 32408721101) (lf 12668020744204) (lf 32408721101) (lf 32408721101)) (lf 207209)) (node (node (lf 31720821924) (lf 32241638440) (lf 31720821924) (lf 31720821924)) (node (lf 28105611464) (lf 15350793537574) (lf 28105611464) (lf 28105611464)) (node (lf 16593398636720) (lf 6274520420209684) (lf 16593398636720) (lf 16593398636720)) (lf 32263430174)))) (node (node (node (node (lf 71303) (lf 28505319470) (lf 71303) (lf 71303)) (node (lf 14910508559) (lf 27674057768) (lf 14910508559) (lf 14910508559)) (node (lf 8599858840176788) (lf 16383600024618) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 65399525) (lf 6696735035905060) (lf 65399525) (lf 65399525))) (node (node (lf 53288587) (lf 26862435344) (lf 53288587) (lf 53288587)) (node (lf 8668436978551958) (lf 17344989535278) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 58043085) (lf 8594763239398408) (lf 58043085) (lf 58043085)) (node (lf 32830065) (lf 6697285597029418) (lf 32830065) (lf 32830065))) (node (node (lf 9857674860046344) (lf 24979722264) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 5840189336398889988) (lf 8881057708419148) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 60657319) (lf 11426502024204) (lf 60657319) (lf 60657319)) (lf 213303)) (node (node (lf 14105727497) (lf 27669322782) (lf 14105727497) (lf 14105727497)) (node (lf 15146256012484) (lf 31730751500) (lf 15146256012484) (lf 15146256012484)) (node (lf 8882986310277292) (lf 31165806604) (lf 8882986310277292) (lf 8882986310277292)) (lf 213919))) (node (node (node (lf 18094597) (lf 17067437518906) (lf 18094597) (lf 18094597)) (node (lf 10703752285147152) (lf 17065547160620) (lf 10703752285147152) (lf 10703752285147152)) (node (lf 108183) (lf 15349991373874) (lf 108183) (lf 108183)) (node (lf 31779433) (lf 8175440747327524) (lf 31779433) (lf 31779433))) (node (node (lf 10615529999) (lf 17065547159568) (lf 10615529999) (lf 10615529999)) (node (lf 16524801579) (lf 8458292531599414) (lf 16524801579) (lf 16524801579)) (node (lf 118501) (lf 6203875186985992) (lf 118501) (lf 118501)) (node (lf 198925) (lf 8601227433662506) (lf 198925) (lf 198925))) (node (node (lf 10066995192540174) (lf 32241638424) (lf 10066995192540174) (lf 10066995192540174)) (node (lf 52792967) (lf 8742245438120020) (lf 52792967) (lf 52792967)) (node (lf 16524007557320) (lf 12116652214284) (lf 16524007557320) (lf 16524007557320)) (lf 200005)) (node (node (lf 6588487205) (lf 27405621278) (lf 6588487205) (lf 6588487205)) (node (lf 32132402831) (lf 16247764342798) (lf 32132402831) (lf 32132402831)) (node (lf 15195757161) (lf 5992769758186510) (lf 15195757161) (lf 15195757161)) (lf 28496930832))) (node (node (node (lf 39654023) (lf 16520366055502) (lf 39654023) (lf 39654023)) (node (lf 48588453) (lf 14041883908140) (lf 48588453) (lf 48588453)) (node (lf 31765017) (lf 32807643196) (lf 31765017) (lf 31765017)) (node (lf 64123) (lf 11704606938150) (lf 64123) (lf 64123))) (node (node (lf 10884489741) (lf 17067426214928) (lf 10884489741) (lf 10884489741)) (node (lf 16793237037) (lf 14043762956346) (lf 16793237037) (lf 16793237037)) (node (lf 117349) (lf 12112897269768) (lf 117349) (lf 117349)) (node (lf 213273) (lf 13081412925496) (lf 213273) (lf 213273))) (node (node (lf 60119717) (lf 27405621272) (lf 60119717) (lf 60119717)) (node (lf 31329718981) (lf 15348369744904) (lf 31329718981) (lf 31329718981)) (node (lf 62772907) (lf 12117457523724) (lf 62772907) (lf 62772907)) (lf 221531)) (node (node (lf 8199096845) (lf 14041878648872) (lf 8199096845) (lf 8199096845)) (node (lf 10891858449) (lf 29973575716) (lf 10891858449) (lf 10891858449)) (node (lf 32409246417) (lf 15962004813838) (lf 32409246417) (lf 32409246417)) (lf 32241632792))) (node (node (node (lf 9808654857) (lf 17349571573872) (lf 9808654857) (lf 9808654857)) (node (lf 8470687283) (lf 8883527314632748) (lf 8470687283) (lf 8470687283)) (node (lf 113307) (lf 12112894105608) (lf 113307) (lf 113307)) (node (lf 34021432029) (lf 14315952306214) (lf 34021432029) (lf 34021432029))) (node (node (lf 18977855382532) (lf 17070915889168) (lf 18977855382532) (lf 18977855382532)) (node (lf 50165431) (lf 8880507415730248) (lf 50165431) (lf 50165431)) (node (lf 62245573) (lf 15961199507464) (lf 62245573) (lf 62245573)) (node (lf 197927) (lf 15969252575292) (lf 197927) (lf 197927))) (node (node (lf 5513169417) (lf 12079134) (lf 5513169417) (lf 5513169417)) (node (lf 53843595) (lf 29974088716) (lf 53843595) (lf 53843595)) (node (lf 31871310509) (lf 14317294477324) (lf 31871310509) (lf 31871310509)) (lf 204141)) (node (node (lf 6589011471) (lf 17341768297512) (lf 6589011471) (lf 6589011471)) (node (lf 43603) (lf 16385209588774) (lf 43603) (lf 43603)) (node (lf 65923827) (lf 12114507882516) (lf 65923827) (lf 65923827)) (lf 23128201256)))) (node (node (node (node (lf 75403) (lf 33337176110) (lf 75403) (lf 75403)) (node (lf 5444222897855679502) (lf 16521157978152) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 42567) (lf 14524551819312) (lf 42567) (lf 42567)) (node (lf 8883537143515348) (lf 8315216164049956) (lf 8883537143515348) (lf 8883537143515348))) (node (node (lf 6044260875) (lf 12079120) (lf 6044260875) (lf 6044260875)) (node (lf 16255308313) (lf 33317503022) (lf 16255308313) (lf 16255308313)) (node (lf 113357) (lf 5851894024521736) (lf 113357) (lf 113357)) (node (lf 26404953579616) (lf 8175441552633898) (lf 26404953579616) (lf 26404953579616))) (node (node (lf 15482395) (lf 33317474328) (lf 15482395) (lf 15482395)) (node (lf 27567426181) (lf 8742244364378188) (lf 27567426181) (lf 27567426181)) (node (lf 6489413298765219880) (lf 19074653196) (lf 6489413298765219880) (lf 6489413298765219880)) (lf 202041)) (node (node (lf 5370334616419582986) (lf 33855396894) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 16247379040964) (lf 14521858541582) (lf 16247379040964) (lf 16247379040964)) (node (lf 29679151) (lf 13494536666124) (lf 29679151) (lf 29679151)) (lf 219519))) (node (node (node (lf 39129733) (lf 26894712904) (lf 39129733) (lf 39129733)) (node (lf 91699) (lf 8738254339730476) (lf 91699) (lf 91699)) (node (lf 126663) (lf 15352408875064) (lf 126663) (lf 126663)) (node (lf 33485089513) (lf 13078728570916) (lf 33485089513) (lf 33485089513))) (node (node (lf 27686409350) (lf 26862443536) (lf 27686409350) (lf 27686409350)) (node (lf 5660817893911712794) (lf 8880642438765622) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 117411) (lf 7329775102217224) (lf 117411) (lf 117411)) (node (lf 206093) (lf 7331017421516848) (lf 206093) (lf 206093))) (node (node (lf 26147) (lf 17341768297496) (lf 26147) (lf 26147)) (node (lf 102985) (lf 17349552955488) (lf 102985) (lf 102985)) (node (lf 120427) (lf 13491046991884) (lf 120427) (lf 120427)) (lf 209221)) (node (node (lf 8199099941) (lf 17070110579742) (lf 8199099941) (lf 8199099941)) (node (lf 8389164252630158) (lf 14522665423892) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 15195755089) (lf 6485625849009166) (lf 15195755089) (lf 15195755089)) (lf 32263430160))) (node (node (node (lf 43851399) (lf 17345008171086) (lf 43851399) (lf 43851399)) (node (lf 64317093) (lf 8458428628376620) (lf 64317093) (lf 64317093)) (node (lf 33342990536) (lf 16385215880254) (lf 33342990536) (lf 33342990536)) (node (lf 66451179) (lf 6697147621204006) (lf 66451179) (lf 66451179))) (node (node (lf 9575653213215756) (lf 16519547359248) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 21732013667372) (lf 14593518774330) (lf 21732013667372) (lf 21732013667372)) (node (lf 27576869) (lf 8174887233413128) (lf 27576869) (lf 27576869)) (node (lf 210207) (lf 16242520913976) (lf 210207) (lf 210207))) (node (node (lf 5299825684777029154) (lf 16520352668696) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 31329718921) (lf 14311926571016) (lf 31329718921) (lf 31329718921)) (node (lf 121453) (lf 13079533868044) (lf 121453) (lf 121453)) (lf 215393)) (node (node (lf 23801976485) (lf 17340426115112) (lf 23801976485) (lf 23801976485)) (node (lf 15192072777) (lf 16247770109988) (lf 15192072777) (lf 15192072777)) (node (lf 32409232049) (lf 8386956345506830) (lf 32409232049) (lf 32409232049)) (lf 33865660440))) (node (node (node (lf 35982468) (lf 17350645315704) (lf 35982468) (lf 35982468)) (node (lf 5588619561984091158) (lf 16517131430958) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 108235) (lf 13074970449928) (lf 108235) (lf 108235)) (node (lf 34022742236) (lf 16789862905894) (lf 34022742236) (lf 34022742236))) (node (node (lf 76421) (lf 33855422480) (lf 76421) (lf 76421)) (node (lf 97969) (lf 8881057171548232) (lf 97969) (lf 97969)) (node (lf 60132005) (lf 7331424369671176) (lf 60132005) (lf 60132005)) (node (lf 197931) (lf 16383181627452) (lf 197931) (lf 197931))) (node (node (lf 14105727527) (lf 27669319710) (lf 14105727527) (lf 14105727527)) (node (lf 105037) (lf 29976715276) (lf 105037) (lf 105037)) (node (lf 34020383437) (lf 16791205077004) (lf 34020383437) (lf 34020383437)) (lf 205711)) (node (node (lf 14911036967) (lf 17067426214952) (lf 14911036967) (lf 14911036967)) (node (lf 124627) (lf 14523744937002) (lf 124627) (lf 124627)) (node (lf 125557) (lf 16237689075732) (lf 125557) (lf 125557)) (lf 32263430184))))) (node (node (node (node (node (lf 9739) (lf 14594746656812) (lf 9739) (lf 9739)) (node (lf 6319525391) (lf 17069305270312) (lf 6319525391) (lf 6319525391)) (node (lf 6128983214411523140) (lf 14525355555882) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 34022484723) (lf 7329778860313636) (lf 34022484723) (lf 34022484723))) (node (node (lf 52499076) (lf 25178128) (lf 52499076) (lf 52499076)) (node (lf 25684176551) (lf 17342305170478) (lf 25684176551) (lf 25684176551)) (node (lf 128667) (lf 5780013451320328) (lf 128667) (lf 128667)) (node (lf 26267245665342) (lf 6274935689863210) (lf 26267245665342) (lf 26267245665342))) (node (node (lf 8138259) (lf 23096998936) (lf 8138259) (lf 8138259)) (node (lf 101059) (lf 8882981316911176) (lf 101059) (lf 101059)) (node (lf 62771943) (lf 8177086256685064) (lf 62771943) (lf 62771943)) (node (lf 198961) (lf 8601230118017086) (lf 198961) (lf 198961))) (node (node (lf 6587435529) (lf 12804923349022) (lf 6587435529) (lf 6587435529)) (node (lf 14651005453) (lf 58488844) (lf 14651005453) (lf 14651005453)) (node (lf 31869737645) (lf 15967641956364) (lf 31869737645) (lf 31869737645)) (lf 202101))) (node (node (node (lf 68101) (lf 26220216374) (lf 68101) (lf 68101)) (node (lf 15179472401) (lf 17349552955432) (lf 15179472401) (lf 15179472401)) (node (lf 111315) (lf 15349990849584) (lf 111315) (lf 111315)) (node (lf 65400563) (lf 7330466055086116) (lf 65400563) (lf 65400563))) (node (node (lf 9434640309031940) (lf 25186320) (lf 9434640309031940) (lf 9434640309031940)) (node (lf 65368759) (lf 12806275494966) (lf 65368759) (lf 65368759)) (node (lf 54885) (lf 6696318960945160) (lf 54885) (lf 54885)) (node (lf 205711) (lf 15965762910250) (lf 205711) (lf 205711))) (node (node (lf 79509) (lf 14591636559896) (lf 79509) (lf 79509)) (node (lf 8036082504795268) (lf 17344989544526) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 33481412297) (lf 12251944200204) (lf 33481412297) (lf 33481412297)) (lf 199997)) (node (node (lf 31590275755) (lf 24989692958) (lf 31590275755) (lf 31590275755)) (node (lf 11757088458443790) (lf 12113708605454) (lf 11757088458443790) (lf 11757088458443790)) (node (lf 16524813913294) (lf 16248963387404) (lf 16524813913294) (lf 16524813913294)) (lf 51138576))) (node (node (node (lf 51726981) (lf 14595952257100) (lf 51726981) (lf 51726981)) (node (lf 49114803) (lf 8879266707043372) (lf 49114803) (lf 49114803)) (node (lf 23374409) (lf 29980392508) (lf 23374409) (lf 23374409)) (node (lf 17144231350488) (lf 16377276037156) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 6581132813) (lf 33855396880) (lf 6581132813) (lf 6581132813)) (node (lf 33738815147) (lf 8882978900992054) (lf 33738815147) (lf 33738815147)) (node (lf 124651) (lf 6274518809596936) (lf 124651) (lf 124651)) (node (lf 212243) (lf 14317294483504) (lf 212243) (lf 212243))) (node (node (lf 84517) (lf 16517668303896) (lf 84517) (lf 84517)) (node (lf 5911824443228325896) (lf 15343537888264) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 28087851) (lf 16789594458124) (lf 28087851) (lf 28087851)) (lf 216399)) (node (node (lf 14641550861) (lf 33317503006) (lf 14641550861) (lf 14641550861)) (node (lf 10892384785) (lf 14522669618212) (lf 10892384785) (lf 10892384785)) (node (lf 15195230769) (lf 12113702576142) (lf 15195230769) (lf 15195230769)) (lf 51133464))) (node (node (node (lf 70153) (lf 17345813477460) (lf 70153) (lf 70153)) (node (lf 64309909) (lf 8740315924047916) (lf 64309909) (lf 64309909)) (node (lf 38427) (lf 16386432490600) (lf 38427) (lf 38427)) (node (lf 32831037) (lf 12666679619622) (lf 32831037) (lf 32831037))) (node (node (lf 4938833749578622995) (lf 17069842143248) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 8471207455) (lf 17067426234426) (lf 8471207455) (lf 8471207455)) (node (lf 30722597) (lf 12662653087752) (lf 30722597) (lf 30722597)) (node (lf 220447) (lf 8601229312710712) (lf 220447) (lf 220447))) (node (node (lf 24471487622) (lf 17345794844696) (lf 24471487622) (lf 24471487622)) (node (lf 8177645701663880) (lf 16385201724424) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 6561611424266754092) (lf 16378081334284) (lf 6561611424266754092) (lf 6561611424266754092)) (lf 201065)) (node (node (lf 16241464267940) (lf 27669322792) (lf 16241464267940) (lf 16241464267940)) (node (lf 32401366733) (lf 15349182918694) (lf 32401366733) (lf 32401366733)) (node (lf 16593399697616) (lf 6203739358644244) (lf 16593399697616) (lf 16593399697616)) (lf 27700010014)))) (node (node (node (node (lf 75397) (lf 17068647837740) (lf 75397) (lf 75397)) (node (lf 14910510607) (lf 16520084232232) (lf 14910510607) (lf 14910510607)) (node (lf 8600134121530564) (lf 15972893773866) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 34022484709) (lf 6204153822991396) (lf 34022484709) (lf 34022484709))) (node (node (lf 11279883) (lf 12074000) (lf 11279883) (lf 11279883)) (node (lf 8668436978558118) (lf 27674057774) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 32817757) (lf 6905913366551560) (lf 32817757) (lf 32817757)) (node (lf 62065) (lf 8315629286219818) (lf 62065) (lf 62065))) (node (node (lf 48049799) (lf 33317469208) (lf 48049799) (lf 48049799)) (node (lf 11428729413) (lf 14595934693452) (lf 11428729413) (lf 11428729413)) (node (lf 62770887) (lf 8389841758244872) (lf 62770887) (lf 62770887)) (lf 197939)) (node (node (lf 14103628297) (lf 17340426115102) (lf 14103628297) (lf 14103628297)) (node (lf 31867642573) (lf 29981968396) (lf 31867642573) (lf 31867642573)) (node (lf 8460567284127916) (lf 25517651980) (lf 8460567284127916) (lf 8460567284127916)) (lf 215971))) (node (node (node (lf 18092549) (lf 14594750326842) (lf 18092549) (lf 18092549)) (node (lf 10703752285149224) (lf 14179318127660) (lf 10703752285149224) (lf 10703752285149224)) (node (lf 111255) (lf 16385212210224) (lf 111255) (lf 111255)) (node (lf 64868023) (lf 12666411184164) (lf 64868023) (lf 64868023))) (node (node (lf 4165213703) (lf 23097530384) (lf 4165213703) (lf 4165213703)) (node (lf 8471737899) (lf 8880230121902134) (lf 8471737899) (lf 8471737899)) (node (lf 58983) (lf 8314800089090056) (lf 58983) (lf 58983)) (node (lf 198921) (lf 6909216464862250) (lf 198921) (lf 198921))) (node (node (lf 19662099985430) (lf 17340426115096) (lf 19662099985430) (lf 19662099985430)) (node (lf 20746823) (lf 16521157984340) (lf 20746823) (lf 20746823)) (node (lf 33483510473) (lf 15962810099724) (lf 33483510473) (lf 33483510473)) (lf 208189)) (node (node (lf 8245948021818506) (lf 16519547359262) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 28105873039) (lf 15349981936654) (lf 28105873039) (lf 28105873039)) (node (lf 32275025102) (lf 11289068849166) (lf 32275025102) (lf 32275025102)) (lf 26221245456))) (node (node (node (lf 10231303) (lf 17069861826636) (lf 10231303) (lf 10231303)) (node (lf 63796915) (lf 8739491290320940) (lf 63796915) (lf 63796915)) (node (lf 31769177) (lf 31730751548) (lf 31769177) (lf 31769177)) (node (lf 17144228196536) (lf 8319476771639332) (lf 17144228196536) (lf 17144228196536))) (node (node (lf 10884489743) (lf 17341768297488) (lf 10884489743) (lf 10884489743)) (node (lf 17205419664538) (lf 8739493169369146) (lf 17205419664538) (lf 17205419664538)) (node (lf 124579) (lf 7330049980126216) (lf 124579) (lf 124579)) (node (lf 206101) (lf 16791205083184) (lf 206101) (lf 206101))) (node (node (lf 10280713976038404) (lf 16519547359256) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 31325523593) (lf 12112903299080) (lf 31325523593) (lf 31325523593)) (node (lf 62248619) (lf 22295890956) (lf 62248619) (lf 62248619)) (lf 221527)) (node (node (lf 8200149517) (lf 17350626701342) (lf 8200149517) (lf 8200149517)) (node (lf 15187877393) (lf 15348377084964) (lf 15187877393) (lf 15187877393)) (node (lf 29676081) (lf 13075775780878) (lf 29676081) (lf 29676081)) (lf 42778648))) (node (node (node (lf 5509489161) (lf 33874049120) (lf 5509489161) (lf 5509489161)) (node (lf 32795871380) (lf 17340426141740) (lf 32795871380) (lf 32795871380)) (node (lf 113363) (lf 10188741416968) (lf 113363) (lf 113363)) (node (lf 32815677) (lf 8316178505166886) (lf 32815677) (lf 32815677))) (node (node (lf 76309) (lf 17344989535248) (lf 76309) (lf 76309)) (node (lf 16543279) (lf 8883529193680954) (lf 16543279) (lf 16543279)) (node (lf 61196997) (lf 13074970474504) (lf 61196997) (lf 61196997)) (node (lf 204069) (lf 16380765699132) (lf 204069) (lf 204069))) (node (node (lf 15829951136902) (lf 17074673999896) (lf 15829951136902) (lf 15829951136902)) (node (lf 5948486421909898250) (lf 28362950668) (lf 5948486421909898250) (lf 5948486421909898250)) (node (lf 32408721069) (lf 23638073356) (lf 32408721069) (lf 32408721069)) (lf 209257)) (node (node (lf 31721609892) (lf 33317477416) (lf 31721609892) (lf 31721609892)) (node (lf 32267148492) (lf 15352404156454) (lf 32267148492) (lf 32267148492)) (node (lf 16593130201264) (lf 11702191019028) (lf 16593130201264) (lf 16593130201264)) (lf 33337176094)))) (node (node (node (node (lf 75399) (lf 42778670) (lf 75399) (lf 75399)) (node (lf 14914706959) (lf 16520352668712) (lf 14914706959) (lf 14914706959)) (node (lf 8600133718083732) (lf 16385210637354) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 65399509) (lf 6907841270010916) (lf 65399509) (lf 65399509))) (node (node (lf 44906123) (lf 25181200) (lf 44906123) (lf 44906123)) (node (lf 94777) (lf 28479367214) (lf 94777) (lf 94777)) (node (lf 66435797) (lf 5991532002289672) (lf 66435797) (lf 66435797)) (node (lf 32830049) (lf 12667216490538) (lf 32830049) (lf 32830049))) (node (node (lf 9857679021583368) (lf 27400359960) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 5840189336935760900) (lf 16520084242508) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 8671741968485542) (lf 11701380979724) (lf 8671741968485542) (lf 8671741968485542)) (lf 214327)) (node (node (lf 14107824649) (lf 25189406) (lf 14107824649) (lf 14107824649)) (node (lf 16245767640260) (lf 31733897228) (lf 16245767640260) (lf 16245767640260)) (node (lf 122479) (lf 31703726092) (lf 122479) (lf 122479)) (lf 210303))) (node (node (node (lf 9710085) (lf 17068651507770) (lf 9710085) (lf 9710085)) (node (lf 10703752284622864) (lf 17340426116140) (lf 10703752284622864) (lf 10703752284622864)) (node (lf 114375) (lf 15972895871026) (lf 114375) (lf 114375)) (node (lf 31779385) (lf 8316178236731428) (lf 31779385) (lf 31779385))) (node (node (lf 10615537167) (lf 17340426115088) (lf 10615537167) (lf 10615537167)) (node (lf 8471209515) (lf 8739767510407222) (lf 8471209515) (lf 8471209515)) (node (lf 120549) (lf 6485350165793800) (lf 120549) (lf 120549)) (node (lf 199949) (lf 12255704933424) (lf 199949) (lf 199949))) (node (node (lf 18979) (lf 33855396888) (lf 18979) (lf 18979)) (node (lf 60661447) (lf 8882982927523924) (lf 60661447) (lf 60661447)) (node (lf 17073763371208) (lf 12666410125324) (lf 17073763371208) (lf 17073763371208)) (lf 202053)) (node (node (lf 8200149547) (lf 17069842143262) (lf 8200149547) (lf 8200149547)) (node (lf 8389164252632262) (lf 16385203297294) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 29679213) (lf 11426507803662) (lf 29679213) (lf 29679213)) (lf 28505319440))) (node (node (node (lf 43848327) (lf 16520374444110) (lf 43848327) (lf 43848327)) (node (lf 48588437) (lf 8739766168229932) (lf 48588437) (lf 48588437)) (node (lf 56994505) (lf 15352410447934) (lf 56994505) (lf 56994505)) (node (lf 32831035) (lf 6696735304340518) (lf 32831035) (lf 32831035))) (node (node (lf 10884489737) (lf 17342305170448) (lf 10884489737) (lf 10884489737)) (node (lf 42428822572) (lf 8458430507424826) (lf 42428822572) (lf 42428822572)) (node (lf 28627557) (lf 6697143594672136) (lf 28627557) (lf 28627557)) (node (lf 214297) (lf 13493731358776) (lf 214297) (lf 214297))) (node (node (lf 15691169481860) (lf 17069842143256) (lf 15691169481860) (lf 15691169481860)) (node (lf 31325522569) (lf 15349175054344) (lf 31325522569) (lf 31325522569)) (node (lf 65918635) (lf 12254897001484) (lf 65918635) (lf 65918635)) (lf 207763)) (node (node (lf 14645746213) (lf 23110637608) (lf 14645746213) (lf 14645746213)) (node (lf 15192072781) (lf 15349987703844) (lf 15192072781) (lf 15192072781)) (node (lf 32409246385) (lf 16236883769358) (lf 32409246385) (lf 32409246385)) (lf 32241649176))) (node (node (node (lf 4757210232804084740) (lf 17350626701347) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 7664854567) (lf 12806265531438) (lf 7664854567) (lf 7664854567)) (node (lf 114379) (lf 12250333583368) (lf 114379) (lf 114379)) (node (lf 17419646130396) (lf 15965226039334) (lf 17419646130396) (lf 17419646130396))) (node (node (lf 18977856170500) (lf 17345794844688) (lf 18977856170500) (lf 18977856170500)) (node (lf 50164918) (lf 8880644854684744) (lf 50164918) (lf 50164918)) (node (lf 62245541) (lf 16236078462984) (lf 62245541) (lf 62245541)) (node (lf 200999) (lf 16244131530812) (lf 200999) (lf 200999))) (node (node (lf 14103629349) (lf 24441802782) (lf 14103629349) (lf 14103629349)) (node (lf 61710027) (lf 28364526604) (lf 61710027) (lf 61710027)) (node (lf 34020383461) (lf 15966568210444) (lf 34020383461) (lf 34020383461)) (lf 207213)) (node (node (lf 14911036971) (lf 14181197181992) (lf 14911036971) (lf 14911036971)) (node (lf 42515) (lf 16797526452262) (lf 42515) (lf 42515)) (node (lf 64349875) (lf 8316176089247764) (lf 64349875) (lf 64349875)) (lf 26217568296)))) (node (node (node (node (lf 83595) (lf 33865660462) (lf 83595) (lf 83595)) (node (lf 90673) (lf 32241664040) (lf 90673) (lf 90673)) (node (lf 60999) (lf 15349185540144) (lf 60999) (lf 60999)) (node (lf 126583) (lf 8385584908751908) (lf 126583) (lf 126583))) (node (node (lf 10346570253) (lf 24979722256) (lf 10346570253) (lf 10346570253)) (node (lf 21456597838888) (lf 33855422510) (lf 21456597838888) (lf 21456597838888)) (node (lf 129757) (lf 5992631513925640) (lf 129757) (lf 129757)) (node (lf 197891) (lf 8316179042037802) (lf 197891) (lf 197891))) (node (node (lf 79507) (lf 33855393816) (lf 79507) (lf 79507)) (node (lf 28641168005) (lf 8882981853782092) (lf 28641168005) (lf 28641168005)) (node (lf 6489131342348980264) (lf 16236883745804) (lf 6489131342348980264) (lf 6489131342348980264)) (lf 205113)) (node (node (lf 5372024291182269986) (lf 12806265531422) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 106063) (lf 15346492262414) (lf 106063) (lf 106063)) (node (lf 29138479) (lf 14319173532684) (lf 29138479) (lf 29138479)) (lf 221567))) (node (node (node (lf 43324037) (lf 17069324955720) (lf 43324037) (lf 43324037)) (node (lf 10770410849977362) (lf 8878991829134380) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 126615) (lf 15972897443896) (lf 126615) (lf 126615)) (node (lf 33485083321) (lf 13491047004196) (lf 33485083321) (lf 33485083321))) (node (node (lf 54075018) (lf 27400363024) (lf 54075018) (lf 54075018)) (node (lf 25684698795) (lf 8881054755629110) (lf 25684698795) (lf 25684698795)) (node (lf 120551) (lf 8174200038640648) (lf 120551) (lf 120551)) (node (lf 208141) (lf 8175442357940272) (lf 208141) (lf 208141))) (node (node (lf 84643) (lf 13768878748696) (lf 84643) (lf 84643)) (node (lf 14114132549) (lf 17350626701408) (lf 14114132549) (lf 14114132549)) (node (lf 29153899) (lf 14315683858444) (lf 29153899) (lf 29153899)) (lf 214345)) (node (node (lf 6051088909) (lf 17344989535262) (lf 6051088909) (lf 6051088909)) (node (lf 8389164117101710) (lf 15348104454164) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 15195755057) (lf 11701385712654) (lf 15195755057) (lf 15195755057)) (lf 33328787472))) (node (node (node (lf 52240007) (lf 28505325652) (lf 52240007) (lf 52240007)) (node (lf 64317077) (lf 8739903607184428) (lf 64317077) (lf 64317077)) (node (lf 47699) (lf 16797532743742) (lf 47699) (lf 47699)) (node (lf 66451131) (lf 7330466323521574) (lf 66451131) (lf 66451131))) (node (node (lf 9575653213215752) (lf 17069305270288) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 42445339180) (lf 8458842824288314) (lf 42445339180) (lf 42445339180)) (node (lf 30726757) (lf 8315624722817032) (lf 30726757) (lf 30726757)) (node (lf 213279) (lf 16379960391736) (lf 213279) (lf 213279))) (node (node (lf 5299825134215644166) (lf 17344989535256) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 8177645701663940) (lf 14527762571272) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 6561611630829422668) (lf 13491852301324) (lf 6561611630829422668) (lf 6561611630829422668)) (lf 218465)) (node (node (lf 31856089771) (lf 24441805864) (lf 31856089771) (lf 31856089771)) (node (lf 13040390673) (lf 16385209064484) (lf 13040390673) (lf 13040390673)) (node (lf 32408720081) (lf 7331837491841038) (lf 32408720081) (lf 32408720081)) (lf 33874049048))) (node (node (node (lf 26879528068) (lf 23096995856) (lf 26879528068) (lf 26879528068)) (node (lf 5588619561984085014) (lf 17341768297518) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 128723) (lf 13487288883208) (lf 128723) (lf 128723)) (node (lf 17419646130396) (lf 8316590822030374) (lf 17419646130396) (lf 17419646130396))) (node (node (lf 55913093) (lf 17074673999888) (lf 55913093) (lf 55913093)) (node (lf 94897) (lf 16519547371592) (lf 94897) (lf 94897)) (node (lf 118375) (lf 8175849306094600) (lf 118375) (lf 118375)) (node (lf 199979) (lf 16248963387452) (lf 199979) (lf 199979))) (node (node (lf 7661178377) (lf 25186334) (lf 7661178377) (lf 7661178377)) (node (lf 10891859469) (lf 28366627852) (lf 10891859469) (lf 10891859469)) (node (lf 34020383405) (lf 12668289180684) (lf 34020383405) (lf 34020383405)) (lf 209263)) (node (node (lf 8468585999) (lf 17342305170472) (lf 8468585999) (lf 8468585999)) (node (lf 108179) (lf 14524550246442) (lf 108179) (lf 108179)) (node (lf 13097123769017444) (lf 5992772710976548) (lf 13097123769017444) (lf 13097123769017444)) (lf 33865660456))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3c1ce160ae8df33528df137fca962a68911300c73a30099b5367c45e35acdea3c88e0d317c9a601282ca269804a317821e14a4c03640811a0dc833926ccf2637f473b35a827e26c9e426678d9e67e8c020ab80160b38512672873a15899e51cecd6a26c9e426678d9e67e827e30082ae00582d62889a162a282ce14499ca640811a1399eb61ce99367868e226798d4a0e18e020d14d9f26c9eb63679ea5300c73a64d89f66868d6a26c9e7a27886c67a69e7e6749a0e31c89aa25a9e426679eb66828072181827e0b482d602480ba648811e7aa9eae67e851267281ca2f980123008f0634f5eab139873a64d89f66868d6a26c9e7a27886c67a69e7e6749a0e31c89aa7ad9ea667e85127aa5e4309f9eb20ab896a25b9e417adcd6a09f827609e999e6729eb20ab896a25b82d212383557acc01600682d625f8359367cd6a09f85567ab999e0d5835225b8d9d7abc55e6795eab6728be67868c023878f073c88f057a9c73a64d8d6a26c9e7a6829ea6686880a2729e7e67499e652989ee33585b63948d4a3c38c0a3198c726838a1a2f08a657a9c73a64d8d6a79f99d209f89f60ab801a12e990267299e6072855a13a847e3878d4239285ae0ed8386684999e7a3ca9e0d649b326c99e5786c1ca11f4b2b1028b2a66749b335a85fa786999e26c9a1a7a38d6a26c9a1a27d9e9f09f8d9d7a3c27e0d49e4e12e9e6b091859d2cac4261088b29786c5fa67e997a09c840a15799024eac11a0e185ae0ce9e8e3924f0b09f82ad38fc27e2a79e19367c01a0ab49b365e873a64d8d6a79f827e2fe8d9e67989b268389e279e82ae682804e20299025298bc279a49b36798cd635a9e7e6748c7226c873a64d83022818f0a290867a7a68c0a3c48d4e39c8f0e3528e5228e93aa6728bfa38f9e9d7a8c60e02389fa1935e9f35a9e9e2e29a117a7cb6627b8b1e2a48b766854e3f1ce99361be8e3e682860601c862d38fcb6635a827e183808e27e865224a8b8a6848e3e2638bf233d8b197a6c8022029a0a52cc60e02389fa1944f0b35a9e7e6748c7226c93aa672873a64d827e3b38d463938ee23c28c0a2ff880220289622f89a0a183808e27e86561be99e638f9a122b383b66404ed715f8b5d38fd9e6139990216d85be1558386129999e00e8a9e0d74d9f65e8d6a79f99d279e9a0a27294b26838c72674830228184762d98a3a3b58d4e38f853d354cd5236754b31ce993635a9e7a682880a01c9e7e278990252c9e69529d90268296be684872e1c483b6529893220b5e8f3c88df979ad9e627286066748cd631b8c0a3c38f123528d4e3948e7216f862e0ed83861be9a126678a9e2c754b367999026828bfa2f09a121cb8ce21c483b652c94a624c8d014eac2721ce993635a9e7e67481ca2f984ee1218e1e3508f0679e9a0a272880a31b8c011cecd6a09f80861ce9a1227b82ad2aec27a002809212184e60b6473b640873a667808635a99e60ed9e7a2ae8d6a09f9a0a1cb87120ab8d6a79f99d209f896a25b89e268393aa0c0997a790c2d600a83591cec11a0e39e8e679472f1ce88e21cb4eef790825535ade6a68289fa0f19a1267999020ee999e0a9811a2a083667a3993635a99ca12e9a1a26f9a1a3389936018811a2a083665af9e9a2b3814e3bb8d7b3ab8d797a6c60e1be864e1959e9722b9e9324c882535ac062183811a09d8562072834637e8d4235a8d9205381ea1be88021955e8f2a0827612d84ce6729a1a1588ce20d19e8b37e8d4239285b179ad9020ee999e04683c66848a8209d99e60d989c21c4806a7a299ca158834679a8df97a2c06a18184b612e9936686880a053862e7a1cd727a0cf1a39b5e6b3509e6979fc27e79e9a0a79f801a013808664d84aa13199ca68699e609e81ca2f9880a07a8d923508e1e122855615883526675e7f79e9a0a09f82ae13084aa131896e26a89ee64d99ca68699e668481ca202827a2f98ce23018f063508e1e122855615883566675e7b09f808e27e82ad79dcf1a3765e7302e82d579bcab204c835d79acd6a0534b2b6489a160498aaa0d64b232c8896e2ca5e6736081833cc8db905fc17e00a8181798c2a607e84e1797c8522138242681c13224459a3214884e048812a24459270498a9e0d8591b6469a0664984166685a0710b841a644591b666991a1079a05796ca222a48b61795d97a66d83e26674a7729d896a29c5e530be82e26565e332509e311a5c6aa1a588812d5caaa2d557135c497162205e4f2ab83591b4ccc633089a51b1c6d221586c5792c60e20689f21955e472a98aa22445e4308f82420125e3f3ad9e3b3ca8e9578dc94219886e21f2877178cc6621de5e2f1b8872578ad96a669830266e4b5f2aa83612d6cb5e25f8b59789c22e788cdba3cc8da5787cdca3b08f39166c3520d682462ab8ab22444597166890e1655e1b0ab801a0d65e172b98b0a2695e13085825d69eda166848b7266d595309d841a157833d0a6c26e0a658ff654806601698fd654da7a0149951) (ReplayFast.packedGroup 6 0x258c28a25f898e0b7802e129480768599fa2a2995115acdd67b0845d0fcc28a00a803a0b7898212940a366d828a65e80a20fd9e560fe83f26489a1667e81263b540a366d80a23c88dd267984fb1ce99560e484fa12c9a19159c73a655806664044fb09b89ce0a540a365e99b614b847a0a2873a655826e37a8dfa12b84b264d99e6686839231e8d4a667895215a855e1598cd61ce995609b806e0a48dde3be8f1227396ba387834225689622a382ba0af8bfe30180a2311880613e88d638a8f2a3a94e1f0469901352c73a655826e66d99e60e4806e0a48dda3c68ee62738d4a2aa8a9e3879ebd352c73a655826e66d99e60e4806e0a48dda3c68d726408d4a64881260d85ebf6849a1669e9e4b29f8ac1352c116063814131ec73a655826e66d839264d806e0a48dda3c68e52145495337e8dea0cf833a25680060af451715585ad122cdda3c68e5216b42db046873a655806609b8dd20b6834225382a10b6cdd21ce995601999fa09b8e023528e220b6997a0a8829225489ce0b99a1a67499e615784b267284f612042db374873a655806667e9ebe683848a6728a1a0a0873a655826e5af96c20a889aa27189ce2749a126869a0a2fb860e2698ade2998a6a31e869614580c20b6448b7af9a0e2868282374873a655806609b856e0a8895226a89c627389d2120848a6849a1a68284e613a81ca0b699d264d80163219e4a2c08a657afcdd21ce99560199e9309b89ba0a84ca30229e49324cc922168ca13b4ce163c68ed179fca0e2a48ba62d454a72e59a113c5c93633d4f076848ce22b34d4337e8d4239285ad387cce26844d3f34f8011383c18e1164d4737a8f223838459300c9ee2c649572df8a391c8cf1a3b9471b1c8871a244473b1ce99b62558b8f640839e67949576798d4668689562e3804e0239a0a02199363358c01353cf223874c0320289ca6748d4e39c81ca3004d4f2f98c0312a99c92e3c95667499e63519a1a1ce99b635399363009a1226f8ce233c8b9612a99ca2f981ca3c1990201885be39c8e5e3568b8d3c1c9e20aa8bde5394ef3241873139ccc0607a8d523c54b8f3008d4e64d8d4668688022029a0a18386561be8b8d300cd4e64d895667499e63519a1a09f89ee0ab83c212a999e3bc99ca09d85622f981ca1228c023888f1a3804d6f79f8e1d353c95613099d133cccf22398d01255cd46686990239c8d4e25389562729a0a79e83c26678ef2046834237e8d4239299e66868cd616f4d4f6798d466868cd639c89ee64099e63519a1a3c194a635b83c212d999e3bc993609d811a01885be3928e523958d423528d4e37e8f0e35d834205389621be8c06200880a6829e8b1838655529d9e63519a1a0238086682993620285be3948d4a3c38c6e3024f0714b8d466728f0635b80861364f0709e8e7267983c26678ef27a24e7339c808e18399e63519a1a6848ce252982aa26f9ebe1be86567a8880222b9e9212d99ca2f98f063015e935af9e917afc73a66d99e63519a1a6848ce252982aa26f85be3948e563528d4e3c38eea2b38ad22589ebd2e3cd4668699e66848ce226f873a66d8ace2b48a7a2d98b8e69e9a0e7a0ca0e2d44e731ce99b66798d466869a1233894a60aa89be6409a0a181806a1c49e8264d84b66728be639c862619e9eca3538eea2b48b662e39a7a6839ecf2838a697b2da0a6409a123519a1a26f99e63389e8264d84b66728be63c48c6e2ff4e733519a1a6799a1233889be1ce99b639b8e723528d4e3b98f122b49ebf2ff8b662e39a7a3199a0e7aeca0e2995eab181862e3018e727a9cefa3c45e831c4806a1818ce226f880a16f862e7a08e51529d9e63519a1a79e8d6e682808664d880a5295e8b1589e8a3005e7f3c88e493c1cf0e365cd4a39485bd35bc73a66d827e0ab89e227b9a0e6848b8e0c98bde4ec4d476799ea61ce9eaa0f09e7e6409eba35b873a66d84ce13184ba64d99d2672806209e81ca16b8e4a3938e523508d463528e1e3848d96786845e14c81e535bc5567ae873a7a99eaa0f09e7e66d827e35b81262d78362685897e79c997a09c8a0a13184ba67499ca0bc9ebe3c14d6f640873a66d99220638116133993601881421198d6e7b0cf263845ebb7a9873a66d827e7ae85567b2997a7b082d600a80ba2d799221019a157b2c73a66d827e0fe83f67b1da1664881262d75ec31ce99b609f897e2888362685812610199217afc4e613b997a0b382d200a897e0d85ebb7a99eaa640873a0f09e7e09f84ce13184ba64d99d2672806209e81ca16b8e4a3938e523508d463528e1e3b38d96786848a07984e613b8952257853214d997a28e9eb70b49eaf2869a0d7aadea627d827e0ab84ce13184ba006993667499ca09e9eaa16b8e4a3509eb2387997a13b9e197aac27e15583517a9d99e09d8ef212e99ca679990215893a93bcd99e1ce99b679583ea3bc80ba6484ef3667873a66d827e79583ee0b58a226854d5b3568ef13c1cf061175e9b3c88de979fda122e599b5)) (q (ReplayFast.packedGroup 6 0x25499010fcc48a25684fa3748f2237e828a1ce995609b880267e851225883f22608362648999e0759a1628882d1260c0ba0b3495b0018b8e66d495300399d21ce995600199b60c28951200c00e674800666d873a655830a200999e0da83e613e8dd63c98e12117895a2e19a15256c00e674873a655800666d830a200999e0f9836a13e8dd63c98e1211794a6288800666d880266783e600399d21ce99560da830a13e8dd63c98e121178b662a48b51200c00e674800666d873a655830a200856a6489902254c39606384fa201845915ac48a00399d21ce995600199b60c2828a04999260d48b5e0d99a7a15a84f9201dec23754803122800666d828a10083fe7b1448b1ce995600199b615599e60e4848a13ec00e674873a655800666d830a13e45bb31d8a39001c5fa00145672888b51142c12e244433f2798cf5001c0060cf9901001c0061238006155850a679848a13e451722d8881142c00e674828a1ce99560b9831a7ad9979007ca9e0d5400767e800600399d20a2873a65585160b9831a142997a683999e141992210599e6007855e516451767e8006145999e679801e15793a5145d9fa001828a1ce995614583562a799020ec9a11145c0060a293a20d483562ca802a25f82d665e450b001800e674828a1ce99560b9835665e897e142401f1ce801e655450b0d4802a0b542db0a2851228682d107aca920f641d72a2841e0478341001c00665e81ea02e81d6667836667982da13e8dd23c88dfa0a282d60b38a221448805141ca1a79c42db00399d20a2873a655831a7ab82d507ac00665e81d666799220b6841610781ea67e42db075999e047800665e83661ce995609b99e614182da13e8dd23c88dfa0d08a8a07ada1628881e913ec73a655826e13e42db0d9873a655826e0b6450700399d21ce9956679800665e81d6667836609b831a6838a1a07a82db67e855e0ce8dfa3c882da6404007075999e00399d217e873a65582e60d9826e67e84f267980063c88dd213ec5660a443473be8e550a8c11e103834107ac28a14482d1075d90267983660ef9a12336873a655826e271806667982a23658dd9044c1260d640a324f8cf500bc92e33d400737a8dfa001400f1ce995600b9a1200383ae679400f00b9a121ce995612c9a1a273800e155826e6798ce207a873a0d1995500bc00e028824600b40a300385561ce995609b8592679999e12b84b20de9936686806e273848a0a8402f028828a1ce99565af96c200b86fa1c69a0a64089d201d8112075833f1ce99560ea99e5075c73a655826e05384fa35c4113044811a66783be7a3402f00380a200b83be17c85a100bc00e028873a655802e15f99e667e99020ea80660758bae3429a15075d9e600385562c8833e33281d50cfc73a655826e0cf9a0e2758b1e25f8a663219a1a27382a10d1c06e12b99350cfc73a7a49955071c26e0a8402f66799021ce9956679837a0038556028826e019811a00b8b222f08bae6839a1626e81c500bc73a6558066679837a003855602896be5b08cca00b833e2c78a9a24f89110cfc00e155873a655826e26a81eb0a881d73768f1a39485b900bc11a1ce995601999e60de826e2eb8aee2b59a1600b81c72a285160d1402f1ce99565af96c227489ba6829a0e1c68bc22c7400f1ce9956679800e007c3aa6404007102855e0cf833a25680060b1400f260873a655826e12c9a1a27384ae64d806e0a88de23ab8e763778efa3668dda3c68d723b999e6028828a5af96c2640802e65e800e0bb9a0e3018506129801e01181c607581ea200880a682850a27786521a5865728489a5142c96e2f886fa19545071ce995612c9a1a27384ae64d806e5af96c215285061428a7619e86962a3400f12b993667989821ce995609b84b268689ce01b82a23768f1a3b98dd23c88dea028828a5b0800e2548c4627f8a062829a0e6858c062d583621bc803a049877212986621528a71311c28a1ce995609b836200e81261299922139809e0b04953679873a655826e6678c46254855e31e4c47352999d003d90212b993667989821ce995609b84b268689ce01b82a23778efa3668dda3c68e5235c8ee63748f2237e8dea0288a7a2f886fa0038c466678342352c40a31ec5f267e4c472a79a1233885bd003c99225b873a655806e0a2826e001800e04681ea66788022028aaa6829a161958a0a00782c213984a52f8ca7a1ce9956273814e046999e2a78f052dacb6a792498302884ae64d99e612c9a1a2f8873a655826e273806e0a88dde3be8f123768f1a3b9898231a9a0d19ac66a0124be32f8873a655826e273806e0a88dde3be8f1231149832f8898225c873a65589ce3018a663198c473358bfd301c73a65589ce2d98bb62f09a166848ce27924a8f68286062028629028d9b61ce995602882e265e85020a283127ad451738084fb3c68dda0a840a366d80a267984fa3768f1a394873a655839214540a302885020a2802e26082d100bc28a14084a600b82cd) (ReplayFast.packedGroup 6 0x522823a1719a11296df0e7c98d2649494c6458893e4c48d1e5368a5a66d9471296cd1e53682061fa8b6631285e264994827b88cb23708dc62608d563618f3a1968d0e2cb8b822e18b3652d8c2633d8cf22418cba1df876e05587ca06f8b1e0338a5a27a86c95afc5ea5af5f3b4c69ee252256bf09196bd7cdc2667ccc1625155f2f2799f2b2a489a57c9cd1634994dd7c8c01a24e8eed7c7de86189445711580de06f81c2045814d7bbc1667bb875108cc25a08c82557c6c0de3af8ede08193097c5c16606d5ee308e9ee17c4c0160b75f0f7c3924e22894c57c3c89622292517c2c0de3b75f0727c86497c0ceb22515eff198876d7bec1660985e2f1f39e2d7bdcd9625144a31288bf527ec9fa7a25ef31ec8945784c5c608e9e117bbc8ce0965eeb19887dd7b9ccbe33e5ee31759a113a2c206059822a36b8e892a3ca8e2055edf24187357b6cc263245ed73a38dc5655cbfa6554ef32be8ef22f85ed327c8cf17b2c6e62695ec731684962fd5e97269821b1bb8b461db41db08681d93a2cdc23a29e957b0cc2233c5eb322b8c351d9de461d986f57aac6621dc5e8f4ed9e5367e8cf5786c6ea1ca53bb1b989114eacf3a26082653ccc20230e41db12481d93cac6e21db4007001873a1354a8f2a382293c9cd3e3644f2332f859d3c7c48e1464f1b21e8c9d3c0c7162444eff27786493b8c6621af4edf14c9e8d3b2c9e627a8c8e21e86bd3abc9ca7aa4abb0a08ab93aac2764ea459b0a185992dacc4a4ee42a326b8b69007c286007427309c82a13a9c2f67944ea309e9e1918bc2867ac448709e8485120c27a120447f09e847d0afc2720af42c709c82c50aec2720ae434309d83410cec2760ce4627181862518ac60618a4297181862d09bc26e0a548171fa8815203c7ea203429f09b829d0a4c26e0a44d633c68d6138ecf1a38e4e6b3c98e69393cf263934dd73c98dd53a0cf263b84d873c08d85355cf1e3554d8f3ca8d8d073cf2a0734e633cc8e811b7ce621b74e9f3988efd3a6ce623b74e7b3988e79359ceae35949673c8896534fcf2234f49673b28965235ceaa2354e833a888d5363cea6235484b3a78849355ce9a21246df3a086dd073cd8e073401335580117afca060b0c2720b0495b1fc8959075c27607541130a1811179cc28279c5e4f0a19e4d2d7c2862d7464b1838649194c60e1944bf71fe8bf5076c7fe07642df0a082dd0d4c2860d442d70a082d50b4c2820b442cf0a082cd20bc7f220b48231fc882120ac7f220a46f718586f5193c60e1934773250877119dc61219d43630a183610d5c2860d5435f0a1835d0d6c2860d6477725087751dbc9421db477b25087791dfc9421df59cb00199c9129c28a12945070a0850579bc28679b5e430ee9e417adc08203e4ee724f8c263b98c91209c8b22095eaf24f88b63098c963248cf63148a5a67e482724c87f20808825772ddce2029dc97a5c25a7a4c8ce1d3482730b88257a3c20a3afc8a208b8ebe2585e571b88731792c8b62978c8d30dc9321fc820230d4d032bb8c323405e3363d9a9e0c19b2978ace4636f5a7b1a7888139bcac61c8c72239b5a1b2788a69684c2060975a0f3098c95682d9b651d59fb32e8cb62694e7f3c78e7d674caee2b589a5388cf1a38859b73158c261528c95204c7ea204599f09f84d50abc4d60ab84d9661c9d6269597b037822d655c7ea07788150abc0860ab59531769e11399c1c2362ce66362593768799620bb99853a1cf323a1592732f99033098cf55afccbe36656bb03780e649254a70a19e8d4eec5de13f49531fc895121fc85e21f8c954edcc522918c8d4ecdcc20cb9e2913fc2b613f53af1f49e31382cf02382451f1b88911146c51a21f851d2cacb2a4eb53a723988ea1674c3730d88253fbc76205f4feb1fc9e95391cf2a3914f371fa861e2034e273cc8e252cacb2a34893b53cbcf363a3cf023a3402f30d802d3c4c7fa2444f0f2868a692cad3ae2ca85523248fea3fb8d1a34993ba4ec893e3b9ca463b98f0732d8cf53becc563254ee729489a62b58cba33b4ed722687be2514ec30298101373ce663734e2f3c78e2d3afceba36bcf1e36b4e973148c4e2694e7724f8e5732f8cf536ecf1a3c34d973658db938ac41e7664e1f1fc892a2094dfb1fc8825207c7f22074deb3b08ebd043ca922e9800d042c10a005810d376cc1230a89a5372c48e1654db724f8cf9366c48e1674d973cc8eb135ccc56352c8b62978c9d2cacb2a4eb4c7b3cc8f2d311ca5e2f74c1f1238521301ccbe2f8c9362be8cf92e3c48e15285212d5c4b21674b2b3098d1a4ee4a8f3a58f2a36a4a733a58f2a36f49ab3038c1e26949833b08dc9258c8a2251495b22b8932208495324a8632208480328a8a26220456b2aa8b5113ec99625f80ae0b5448b3b08db50fcc9d6299400f2758b1d001c00e674873a655800666d830a0fc895a1229e560f293a1122c4fa64883f265e848a00199b60a281262d79a160fe856913ec3f265e800666d83f6))) (q (q (ReplayFast.packedGroup 6 0xc19c011d4c752230c8c225154bb2f787622f448cb3718e8e37081661978d56232874d52dc8e623a85a1254c8ae25453131ef931152bce9a379549f34992dd3b6ca3e03c8d663b6549b1119add525cd1e4b4549334791f1523cafe33e548703386c1520c98e2c7547b2608e3128cca3209a52cb19792c951ccd1234895d151acafe0f7533f4cf947251a9d160ea9aa951cc36a0e583926ad546b0de837e6b7533f4cf9c4669a8386707533f4cf9a660e79c25518c36a0e6839275454570de8382765533f0dc836e69c53237679afa0e19d214c5d3164c885e6174933d4c8d32217594ed4c5c5de17285e24c9489f34795c9224c89e22453130388ebd4b2c0e23a2489322488aa4b046b31ac869a2204a132858a12220525b2458815495d2ca2289661403c9da403525355f85e24e1524f178939d492cd2254f85de562524734891f926cc59e7938595256c9b2384463f19887d21b341ff18f81fe2564a8f29785523528c9221e8c2a1b38a8e1af524330c8cf1483c5ea12393a545ac5e2179945535cc54e35c51672918c91458cd961a450ff24d8afa1c9501f22d8a5e1af501b00680fd3bec54e3be501703781bd404c5ea180500f2758cf1402c44e06f4d032aa8359300ca9e3004a337b58755078c1e23408a313d4cc261808f3b3d58cf1340df0e3ce8f523409252458931253682065af9015340d25a51a916a24f948e5af8916340900a0608eb21a494963b587821e68d222f8949e52f901e406890667e86622d2876d402cd227ce4f534048f3a315854e3d4924e43f92564838916352931649292463b5823a1758eb2060826205892413d4cf3a3d4900e40294765324f533d491654c5cc56153893e0918cbe17a8cfa16886022b58bc20d69e5e327516724584e6459931649794867b881823ac8ed652688b66824f3b7c38f3a494916251c901251894d9405d4824059ee1518d31208194627d190173708dae52b501340494d640594771548ee53cecf3a4958f52496cd224964f3b3ce94ca3d4946b34894cd3ced47645a949251a8f3a52d891624f869252587822f88afa2418cf21c98bfa186880e3a48182348947952dc2063ac8eba0608dae51e94af2ca94ab14e997951ad46a524cd224c6546b32f893e5238be239d94963ac818252485c251a54971a487b234894ad51ac20609981623489469524c24616784be095516b3489169523cd22538547751d8f524c54e273898da551dd25e3d48f394e8c7ce1dd4f572f08c913d4cc261548c9233c8a5e2ef8afa2ca810a3d496ba00187b21ef94913d4cf523d58ee53cec20624587ea45994765218c4a32c85e27b8823a36f8dc206089823638d563ac8f3a1b5865a1a48d0e1e0879a2cb876e52e525f24f99252a3c0827a24a5b296925d28cca322a3925f537916f34494d92a3ca32296cd1a34894e928cca324948d1a4974a3352d948e0819f0e45b8a5a1fa8a3245894de525892632a80e22a394827b8823a1758dbe3718d8e78e8d861b593a21e087aa52a893a53985fa51889262ca810a11294d266a54e7249810a67794d3335880e528c61a1ca53a3518816206f844a2ca4a8f315854e7d48c1e0778c962fe8a8d28cc54e24593a228c94a21ef80e23b58eb23b181823629f5e7b8860210f9f5a06f53a30818b2a28c80de5288ed63ae8dae08a81de7d44a5b52d948e29693a251c949608180e25189f667d153a324594a21ef80e23b59f1a3ac8ec60608d8a08193a253486021709f35534c43e7cc81bd4e8c2067d18d1a51b516f07893a21538c5635294d6315854e352916d531c5e67d053a34e894b74c48d1a4c753a34e8948f5348d1a53153a308188b67c381e21fa8a5a4e894d65379472297892632a8c4a178948e15494823528c927b8823a21e8bfa36f8dc22609e3a3638d563ce880e343861a1d286be1f494b5523d4de24982067c394e61e087d21f594b652a81661b682663718e8e1d48b3e51853a308188b6078891645b8a5e4e8878253985523528c9221e8bfa1af861a2038e920609ee252354e729788b609185523528c9221e8bfa1af86ce27c80820339e8a2a3893a51fc1de09553a3297891622d9f1a1a48d4a3248eb23ad887a2fe818278e880e18686ca03393a251f548f346948d51fcd1a51f53a30818ede7d193a145bcd1a5394a5b4588a33346916d1a4c91625145732458ed5115c1823ac8ed5078df0e2969f263499252531916252593127da9f3e51c82061f080e23328c6615396be5209ee208e85d632c8dbe3708dc63918e7e36b8d8608a822e07781e230984da324847a28c85721a4845616f5f6b0389f3e4c4820624f99265209ee27d9cdc236b822e14c8b29115c61e1155f63113816206f5f5f08185c2684826608e9f5b05894597d5c61e77954a334694a17d4c5ea1239f4f4e99f4b0918255115ce523968e3a35e845614f5f471769f4305882657c6c52e7c68b29296ca5a22d8d267cfcd1e5364c1f217885a17a8c1d522c5ce098547b4c6947a) (ReplayFast.packedGroup 6 0x3a68e125c781aa2df97625d99fea17d976e16e97557fac9422ea8b595c7c94211b845a2d98b5a2ce976d2dfc94206881aa5a397622ef971d16ec9ba2808b7e16e4807201985d7e0c8f223d9fea167848e4bb988e15581860d988da16b8e5279d9f867e097ad7fccd1a4f85fef4f58d224f75feb4bc89427fa817e44e9fb65d75feb4bc9f9e5d79fea7f491197fac942058816e4525fd325092f9683d3ee5d2842e60b53ef10684165db4e0f3358c6e5144c5f1549a0d201d7be5db9f862018e0d124c87221d8522124849631753bf7f493be10093ed4efd3be6135fd35db98ba0ff985d7efc4c20955f8312d82555cdc2d600d89a55c8c09a7ef53ef10b84265d49f825f253bf10183fa5d79f825f54db302b81b728882d5061dfd206d836625093be10f93ee061805a0a48de63a68db20f797322a79fba5c989ba2d68b622d98baa27f97365c85fe702682c15cdc68a28f4db310f83c9061d3be10f81b606183c909bc3ea0fd97c5061d3ee4ef9fd20d997365cc968a7ee972626e826e3749e9a36c81867f7d7025ba41872508a060af809202796d6049818536cc94279696ea0fd8db15cdd3be10f81b60f752fb058816a4be571f1ad87e15b6c9422d64ac33798d5a2b053ef4ef9fd20d99fe65b682923758e122e193ed5b6c9ce5cd89ba5c989d25c7805a01b968a7f796d94fbc9424fb5fe7250826e3758e122e193ef11784064fb53bf5be93be17e97157f8c17e5d753c35f181d65d04ac32db8cda2b053bf23d88f217092f2167848e4bbd3be17985de4bb53bf4ef85e24ba52f34bc85e64f052f34bc85d24f0d3c217592e97f7c81a7d75fdb2508bae2d65fd306d96e17efca0a0af5fbb2508ba62d651772509326540816645d5fb32ba89a57eacd225115f9734896797e3cd224625703250913d4fcd78a5ec979a0fd9fb6118513f2aa9fa9400c9422aa8a0e2d84dfb151852906dc1b60f08dfa44f827e25088f221b887221d88da2149fba175971217d8cfa3468d22349943240093e2514944e2cf9fca2aa973144fc5564bf894250a93d62cf816e5cc96d62d7c1262d74dfb2508dfa50a92fe4fc93d537ec1b67e383c237e834e44f53f305b93ed44fc8f223d913e167827e4fc53fb13382554fcc8f22368d2217d8cfa3468d2640094527f2944d44fd72e5c388f223684ba15f848e5cd8cfe5c58ce24c085e24fa4dfb37e968a250913e06593ef05f96d537ec94244f9fb236cd6d60499f9506dc8f623c96f237e80ce5c393f207784b616997027f685624bc922a08188a208a8db2361913e25093ee7ec879a06d53f323d88da0954dfb7ef96f223d88f221c88525c383d67f49fde37e93f212d85a65c09fda15893fe6838d224fe53f35c19fd25a288f223696da0898cf648f4dfb5cd970e5bc82aa0a988f623c88da21484aa13085a65c096da37e85624fc93fe2028b127a2971d7f7dfd25cd8cd65c35fd35c3968a5bc88f623c84c612e84ce5c185a65c096da089856248a5fbf5bc88f623c83c65c39fde7f485a65c085627ef5fd35c3972e5a288f223684b612e84aa5b68cfe5cd9fd25c15fdf5c3972e23c88da7f684ba33f973633894457f6d70e5bc88f623c85a65c085624fd5fd33389fd17f5c17e5d45fd3089923d7f3ceb21a45fc323d88f27f05fcb21c88527f1cc9e3258a46376469322286917f0c48e1695fbf7ef8d1a4ff5fbf23c88da33e5fbb4bf88f22368d1a33e93017edc9424ba81664f35fb325092f205993ed7ebd42a34694317eaca222d85fa74538d1a4565fa312e85217e7c94205f5f9b3a68df57e5c0a605d5f935bc9f8f0ee96f97e2ca2279c5f8701982917e0c9427df43e725083e60ff982e5db9f7f04980ba0615f7b7de987e60f83125e85f7b7de98560c697997dec30a0c997b1725dc960c6831667f530f17485e64c35c97725832e653410722d81057ddc06a1899e860515f732a783be0445f6f019829935ac6a67a844630278a060fd846235a82bd7dac8b224b8c222075f672d2866e1db464324a86e21f38af219087257d7c6ae27780821945f171e39f157d6c8322108946365825d7d0c93a0955f3f6b79c460ec9d957cec3de0d5464f02089de1ab864d7cdca9e27b83c22c75cd30ad85de7345f3311c8b51656df3271a9c120bf99597ccdf320b9831665f5f3367582ea736596b21e885a65a5ed327a9ed165ac7de1af54cb53283120be832a64e54cb532831e0bb9969532d4ca6505f2771683aa6be5f1b6bb9c866ca83967645aef7c69aee0e49a817c6c3aa0e79c517c3df0e720837e6c95f0f0e1837a69f5c337529ac20ea9c31074c4e207484a5534df0e5349ab60e09a71534c38e5345f0f6cb9c8a0df9d51793de4e0e183aa70e5e4f6b2837a6a15d670bb82fa7115d232e983f1682da0a7489d660e19b41748c38a0ed9ab9682ddda750838e6c7597b27b8f095aecc766c041c307094e73628ec5458c88a45854db4038a65535dc826c9839676354d30ec9c25533caaa0d554cb)) (q (ReplayFast.packedGroup 6 0x2d68ac2018836609c96ea5d28a8a5b5811b0468342381834616c855e0ce56eb2508a834618b36349951d09cc3665db97ea60b8e020f198d62a08272381834616c855e17e98b92b0cac253c976e5fa840e60b54f353c842a104974953cd74210797c52b0c3660ee83be38094f25e297e65ba89c629f80662b081c553cc42a5d5942f0b9973d380d7ea62182e65ef42c77e7814a5d4983e5f2830261582c610a840e61790025fd42c760f814a5f28302615806225082c66178b5a2ec85ba614952a54f879a46342c77e797525f2809e60f814a35d80620d988f62368a0a0b181d65fd83c209597ca60f88f221c887623684b613398361498cfe13b94fd0b1ce023818df20d182c616c84e613c855617b984d37ec87221d8df94cac0ba0b340634ca806205288f623c93be53c9f9e5d082f20b897565cf854612a942e5d7859e4c5542f12a854623d88f217b942e169552323c88727b18bf612785ed53cc9424ca80627f553bf2509fd67e793be5d98a1a0b482d615180ae5d583225a353bf0c9832a5d5968e151826d4ccd6b60ca98b14cac47201889422d68e2205f975a5db8cda5da83be5d2841a0cec5fa5d740630ce806211c8e21461c94246193320599521388cd1a3459535018c062388988e0ce89424ef9812107840e62e97d679693294efd88e0ef932b33698b5388c33a2508e2210b841611c8b5a629982e0ef8cda6354e23018932a366894238885e253c816645c532b45d85d6388cd1a4cb4d43250847245d8b5a175932a4cc8b36629855e60b433b01883664ef9862388984e61197f6157811e3508339388c0624ef88f623c85a238893165e1c5461804e23018814a6238e225f582f20b898765eb84c661a4e2301893be604988e052836662298ba0758e02388978661accd662f578762a8d765eb84ca12c83120c3978661a84660728562139847d62ac87221d84c612e85225e0588b623814a250887221d85ae7968a2262d82d233898be1319fa1618d8620ff83ea604586361384165fd578361398760bc83220c984665f553bf0188156052942e35d85ae4ef85525dfcd1a3449539366c8f623c8d995dcd7aa61182e25f453f34fc832e0c597b14fcd6c60c696914f0c07a0404eab1448465384ca1a5cd4d777de8e123aa983e0b9831635d4e137de93c25e64063052806217d8e1210f9f7a3aa93c35e882f20c8978a5c796913aac2e20c2830e5f3971e5ab4e1317d80623aa8e1217e97993aac5fa60f4e1305282e60c585fa35ddf7a5f2971e5a94a3f02b82d5256d7aa33697b9119c2d20b38a1a02b96c509bc0ae0b3406323d88f250b806215184aa16985ed018c14a018987217e98465dc82f25f4406350b806235d83c609b8e125fd985e5be84ba10798361588ea909bccd650b826e6219706600988a1018eaa12e8562619426f50b88f605588ee04d82a605283660bc83220c9895a28f97ea5ba93c209b8b86063846528fc0ae28f495b5a296ce5a6818e1018b860758467256846528fc27e23d82ce0b58986286804a28f84ce0764d7750b814a23d88f221c887638384ba16985ee14993f25df85fa35d542f05283c20ee942e2018e0e131977235d93f25dfc3220c9977e02b82d62868cda632577f33696c95dcd84661c83220c996b2626971f02b946b28682d5383ce0e62a8cd2628542f50b984662882f2334987213198a950bcd760bc8e0e13193f33369881383ccda33598d935dccda6164063052894223d88f22d68472018854617b85ae12a84c616983c240097022018a3e0be8e126114a3f6268cd663448075f48cda5f945af20183ce400970216b48072509fba79685af16b88065e283125f848070be82e25ec45af5e698560bb97c9018c14a2018cda28f9fba7de814a2018cda28f9fea16b96fa614819201845af05285ae063806128fd85a62083220c982f25b298ca5f980ae28382d516bca3e5c182f25ba406305288062508b5a2d9836621c88760458a3e38380620508d7635e834638685ae15585ee14984ba38484660fd8cd65fb4e133359861383ce12383977e33584ce6184e135e08cd61339889383c3260bc97e25dd8cda3358ba613398d928fc9425c09e5a0f5480761198720bc83225f48db25ac45bb23c88da523414b7e08a3e052880616e4b7f2df8d1a378cd125104b7f7ea945116ec5ba45388f22368d1a5239159201c94223d88da201817e17d93fa5d5975a23c887223688525dc8cf63258e0d28fc5fa7e048077f49fb516ec9422d6817e44e911a452915250b816e5db414b250817e05241875e283fa5ef414b06183ca0f78a9e7e0836625085ba0458b7e20190022d697022d89fea2d9946a4fc89fe0199f863788de63758d7a3a68e125c79852615819226e8a3a28f814a344878650c571f063846d201c9425ef985e2019f860638dd6384846e34992fe05b94292dfc94250b8b7e51a971e7ebdff24f5571f2508b3e7eb542f2ce8b364f34b7f25093da2cf942d16ed73e5d49f863798dd6) (ReplayFast.packedGroup 6 0x1548c9e40093ef34298a54ccc42e10898a65c097d14c7df9e4c385fa4c7976a4cc842e10898d65c097e54ccc8da23c8cfa21c8852050977e1548c9e4008d0a635531f7e785fa4c3916a23688f233e83b60eb931e33681414c7d6d610b84227f797be79097e9050c1424ce8d9a175950d4c3c8da23c8cfa17e806262398b63369332250946e530931e2cf816e62e975e4c2caaa044516b018930a4c1916a1758d9a516530b01885e64c28d9a4c353335c5933262353bf12d859d4c2d30617793094ccc3b662d52470d483560068a81461c9423ccc16205a937d0f9c3e65c396e20eb972d3bad67634696813aacf321354e5b396980a0e098a1396c37a0eb98250a8cab6269411b0a88119381c97e0d64e0352b8a3935ec2860d789920124d433508d7a5ec82e65f84d7b0c0831a5e24d435f3987e0bb97a12a0c96e3c249c728682d116ec5b25be970e0e496e116cc5b25e6839e5ea45b30e583aa61145af08e9a1112cc9e2124c07e3c243e70f983b20ea98a1119d3f25e896ae0c7987d100c97e2c743e75ea83b65ee42df5ac830e5ea42a30a896c60c397b10a8c3120a8427325088ee23687821c1872658696361e495e9071c1c609c979a0c596a509cc3220c29691071d83e5e8830e5ab414b34890dd046d79a5a9831e615406f28682dd019c06660f979a0b997c9019c0665e2830a5f340670bc82e25e8406305280660468272018806e0b482ce0718a1a02b85f64cc406f01b806212a8272046806605285f623d88f216793165f582fa0fe83e262c98ba4009811071c40207583e5018c14a019827201b806223d88da4fe81c509cc11a01b827e01888f623c88da09c846617b849212e85a60f0834e33e834254f90427f284af3499545124c06201b827212444670528062019806e046827210f88f623c88da5e09316050859e16884ba0f08cfd09cc4c623c88da1548465046c06e019843e018814a23d88da15182724ef811a09585461338491046c4060fa811a5c08a2260082d60c880ae5a6411b621811a0c889c509cc54601b806221c887614984ba09c849323c88722368852325846733d834109cc14a019854601b887621c852612e8062071c44a23c887223688523258cf6061d246481411b6338326621406f019843e0528d761518066052811a06182e210f977235d80620d9827223d88f25f59316155859e16c84b212b8e525fb977679d89ce01b81c5061c14a019811a10f85ae35d806223d88f2236818609c97ae4c581420d1c59e12c8cf509cc43e17d8d75046c11a0b482ce28680ae09c97b20a8c32a5a442730c4830e119411b10f854635d406701985fe04680661548546018814a250985e2d681d65f285ba0a882b60d041d728882d1046c0661548546018814a2cb85fe04685ba0a8834207582b65fd82725f2434354f82a734895490a8d592348958909cc2d20b38a1a02b98562f496a60f0831e5e641d710784124ef97c9050d33a17894fd046c06615485fe250817e5d4811a10b85f6613411b25091862cd951e3489525019c06205289427e7811a5d6984611c8b5a6298066602841e2a040672508b5a62998720d983ba0ef97aa01982e65f4411b7e78062052836609c811a5d48d7660f82a66178142615832e5a980ae0b381d65fd83c261682a23ba834616f414304682a6617814a35d9f9e5d48272018836628682d20b580ae5a981d67e48116014818a050433b3258a65050c5be0508d7a39641d70758e060d185b21578562613851260d42a70469f9e5d4827201889422d6970228897f60b49fc216e8602144983615895b6543816e4d4411b09c9f9e018814a25084722d68342380811a62197be0a9833a633832e5b382db02b80f9046df9e09c8e0205280620d084720468a1a0b49fc20ce97920b1841e35091765eb85620b6979d0ceca1a0b5803600a80160b489422d6828223c88ee0aa83c62998ab637697365488491046df9e09c814a018834225084722d683663aa974a5b58a8a04693ee0ce4eab05280627e7827211c83423808eaa0f1942e10b968f10785fa604542f25088f223691862cd8cfa54a4eab5e482c650b97b1380c14a018834225084722d6828e0b18ac2380968e0c6831660784661079fc2350917662c85623aa986d5a3d80261f942f1078b764614e03052894211c8b5a2b08a1a0b482d67f080ae3808316600841e350917661d85620b69865380d69a1078d4245d96b615882da5aa4ac32b098850d0c94211c8b5a0d983ba0ef82c60d098865ef8ac30c6831663389c75c796cd0d0c8f223680665ee85fa5eb8cfa10b8b6e55140672508342620970629f89c601981c63798d5a2b386fa1c387de61e4343250831a0c5834202b82d62869726632806629f89c60718de63568ace1be870e1f798c50d0c9425a296ca0198a7e27181c63798d5a2b386fa1c387de5b042c75d5973e0c683165d9971e5a342737e7814a25082c611c8b5a2b082720ee8e025ba975650b974109cc14a2508472)))) (q (q (ReplayFast.packedGroup 6 0xa2828616544ff08585da13f57832658b195dfc20678982595ddc9a63069ec55dac20608592795d9c05a0a7575f47b91c218791d15d5d52a059918d5d4c34a5b2574b08e8df95d0c0ba05c573f21889115cdcb021cc570705986da5c1573327a86495cbc93e7d2465b1968d555c9cc3230589a55c1c2667b597051bdcab21bd57171b48911057c15e34f571377987126c957071e3874d19ac61219a57033638dbd5bada0616656e31b6942d5b3c8e65b356d724282555b3c90e09551632618612264861645856cb029817127ec08e27e56c77b486490d1c24624f8cbe17d8345201c9e620141d307484d55b0c93209556b725e89962c756b30b382d203088015abc1320d8548325c94815aaca9e0d756a709f82860f2554f17585e2553569b02980f930ec96e2638c393fac9321318fe95a4c5aa4a2568f17585e654154bf24c8feb3fa94bd5a2c9e630e561b3708dae4fb552319c877d540c3ce32e9f3953cc93220b54eb11c8601537cade26941db08f81d9532c6ca7ba86c5399cec61ec8e65530c7761df86621f954bf7a8882d52ac27e13451bb1e891b908cc206077823115dc33615d547f005801a05c546f715925674743f30fc89d610054676be880a692424309086f204d545f7629d9e2029be9516dbf2774880a77854571b386c22779e8950bc7ea2488d8d3f8cfe23f980494fcc2825cd4e130a08e11118c2fa11853ef22a94a904ac8e204a4ecb2758ec9201ca9e201533301e80f9495c36a5154f5322492551fbc5523d446df0859f45073c7ee073460b18286dd071c9f2071531f2839d21307c546307531b24e9e191d9ccbe00b412b04a8765402c0e2402530776e9b021c49dad45dcc2633c516f228889642f4ea73a999360c1831e706516b2508745458cb521df50ff2438cf93a9da1e74082ea728487353288723a99c120c3997d422df0e70c4ebf0378ebd41cc16268c501f0a394d20eb9e4d162c58a2444ee331d9c35396df3a0f3474724f86161fd874537ec5d67be4d771f388d9256c78221b88da256878a1e89075256d08a1e49071236c60e18590fd1e1c7867d548772bf8cf121cd4ca66e9c520ba9cc121bc60e184901d119cd261194853458825d119c466269481b24f8745201c3be2c7474732f824624444671198d1e4368c2624f8e7633d90662438fd63dd8fa60819ee23708dae24f860e7da90be51f889608a80de3fd446734590dd0b7c6d216742c71f48ee1071c81a19441873088e75046ca0e2a889a5019c0620198b2a05085b9019c14216e8062050811a019855223c81860b1802e0784187346916d046c142061811a28681c615182d10b1d4ea34894dd09cc2de611418702b818615182cd061cd76050c18623d88f21d185c216893161518dfa7e7828221c8876148849645a92f205082c609c98025e48316396831a5a6981e13e89d6384427323d88f217085a24bc8416201827202b82d628684661579175119d872626831a5ea427311982720de96b20c5987109cc9425ea97be0e2855e5ee95022f08b36542414306188f623c874617085a24bc80624c5854637e9f9e21c8876148916a236930635084ba68382723c289ee33f8e0e050427301f8272214886e0cb98720e1970521bd68a0e196b1214d7260e1989909cd69a607832e600418706185fa2509fe1061c74621b887221d885209c818617c981262383865c4418709c874625681865a39319061c95a09c8746018894223c887223688522d69fda2ed8e5a33e8c9e4c7980a6098cda46181854c7c40e4c7838a5f493065ea531f7f697e64c197b94c6d82e62983865cc495b09c88f2236895a12b8cf6309930f2b0953a34795352b0cd22349954112bce2212b953d256c74620188f223b88722148ac23258c9e29189da3098c122f08e5a2ad915e2568d1a09f9032269515f40f90422694ac32508ac2348932e4609003059951d2b0c94254993360599189201c94223c887223688522d69fda2ed8cfa32783435df834109cc746018894240085f2457815625088722148272201841e53c98022b08c9e6078c762cf94bd2b0ca1a35082d62ca979202b83165a6480760b840e5fa880635097be2b08b29350ca1a2788f0a00582d5201d886250887221498ce3278c7652f816e4c642732508b5a7f68bba2ed8b2a201827210398020c0981d201cd4236c846509cc8da23c8cfa21b885279e86be4c197e620197de09c97d94c1c9424c350030188746250981240097ae4c1841e10398ba5f5930f28882d62d880162a05307250915d400c062250828e400915f5179306059915d400c062250841e10398ba5f58b5a2888bb62d88b2a13e81d615184651d1c06217e90027dc8a9e7f683560d68d9a00a801a65e930e5eb988e5d798ba5c583aa1d1842a0b397d51d1dfda62e894251787462cd98ae2f194654c3d0027f680622a7835a17e801a65e916a4c38d0a5cc83aa5ef530f7f693ed400c5fa23c8872236885233e930e7e7931e5d69332050977e) (ReplayFast.packedGroup 6 0x3ac864200b966a24586923b5879a582965278d97da07181562cb94e210d8ac100bcd26348802e7ac960900bdee23708dae2288206038822a077802d190c1f624e86332f88afa5f48cf107fc79a1a441f734682321758cb208e893a348986a38b90f208188a27b88dbe3708dc60608dae3828eb219096121f581f659c891e1fa8692363879a1b5965a78d97da55281562cb84365cd81e107dc63207f895222b931a07781f619a948608a46433738f3e0608eb23708dae39f88a20818d2261a8d1a24e87be0388ed608a88be24781de329965a1f38642387882e215861a3ca868e2cb865b20f8d0d190c6421b887ce7d981de43e90f2306890e26995920868c4a196490f19086e21f39f6624e890e52a8e932b68731329c7be059971508cc7523488d2634682324a48f963e4928e4a588c256c92824a181661e686923ac8e865f99532210958d08ccd1a349875224e820622882323a488b641a8ef257695be5428eb21a495ae5f68b2e4cc8dce3cf99b655485e23128d0e3299901542cd26060933353195093bcc7523498d1a08c82062288e9241a893a1f58ef235c8a5e22d8d1a571955617893323ac86921e695b618fde360b1863e18e96994cccd1a06097e6099979256d506b4cc86327da95d93a4cd1a349875224e8d2241b95d657787d62f88afa41a890633c97e65ef98122fe8e925f295c108cc8a20818d1a349875208c959e568959a576977656f80e21a48eba36b986f08a81de30998675b380a1568cd1a56898632be9175568c20656895c61ef86923ac8182531950d567c82608ccd1a349875224e8d2241b95d6577959e08c90692adc6e62ad585b22c985956bc7c61e695ad057c15a057585b3088ef95ddc7c61ef95993c6c8563c6533322c87d6297863225486c61af80b24cc55b32be9ec141ad06a23095b1243c93a243820209554ab15194aa5dd55270598162549585728885695f8c79a5cfd5327f35717197874d563cd0a1d5557f2c0873554cc79a60f53a32cb93a13a2cb021f587311e4c2467d04233197879222880e20598e8a1d3823154ac3a669c543344587be4a8525b2938c9d40fc616183873534cd156038940d217c54a2174cc747f8d32481475324e8d223319872331903e24e992661b882622882063498d1a59b954624581625318dbe3708dc60609e3a36b8e8e3ac86921d4878259586e22049f52563503f3318d22619986a5f888a20818d262b0966a5318dbe78e9259331c24624e8d223018cc638b85522098d1a445926e4b38fba179888a245973e4af879a60f9f0138bcd1a4b94cc730182465c5855238b85ea307848e3be859e1468c12331985938bcc065c58d1a1548206091893a40f8f86463919e5cf85e6615816e0998dc238b8b6a456503f20985522288206301824624e88c640f94c636f8dc278e94321b887ce5cf90ca52a8916204543338b957a2da943140fd52a40f973d231c79a05997e63ac89461a488c655f95326548b3e5ee57e71e681823a1983e34297e55f2c61a5fb5717091893a348986234688a2081954a43e90f205894c637181823a38eb21d4965a5c597ca2478ed658447532cf879a1d44b6b14c8b6961cd49e649960f3498d1a4b845733498d1a59b8572583558f2288d1a563985e51356573498d1a595586f3498d1a480586b34696833499681594cd2659455231b89521619cd2647f565b3469659618cd1a481491f247891659c585f037985d217cc561358c9232589e221788b63c385253b7c0ea3b7585f14c822d5cfc9421b887ce7d9973e6148f122948af232489f21c9585b1518c563be8c9e30a8e11615cd1a477573f3318b465cf585300d804218481721dc583f3a18182059826609888427a45837081826560bc552180573f25086e21f3973e3ca4a5707e8255292ca56292582711281bd292ca4a269525b5cb8e760778bfa496581f1cd872e1b887e1604cafa1f5872552ac28a52a58033b39f415fbc91620357eb1b887ce1cc53a305586e24e857171fc89421b887ce7d99715147c94214746471918821528c16e4774ecf24e890a1cd481324e81de528881139ace6a3b357e71e69eed5f7c1665f74d5724c8d555f8c93a35541db07c81d95f7deee2108755522c23a52257db1b887ca7bf41c71b8893e2c48cfa33c87321f281c5230c93e2be86e21f39e2e7d98be27b499f91d3cdc60608e8e3ac88c21d357d72509f663c4443717384355f4c9061cc87d6071c90e24181c609557cf2469ef15c5c6425c557cb1f386e27d98942198821a3c48af218d9e2d3c4c9a61b48f115f1c8c625157bf24e86321ca4437111833610d425b0969eee2318e863ac89615eecdc60608e8e3ac87515ecd29644592ce4af823a1e68851522c1625224d570809f491d0c74235557af24e880e205861a07797ab5b587295e8c20200bc02e24396c15e7de1e09a4ef72848a653a7c9ea7a241c71cd808b02281c537dce9e37d4e833a08ef5365cd9616b579b0bd97215e4c15678d578b)) (ReplayFast.packedGroup 5 0x82f2049af20ea9f3d204c3ae0ec839a6b7475b1d6881269a83b67cf48130e895291d6dc566a1839e722474f2ab83551d2c93e7b947275b38cf91a3c7c2402463f1ec9ef61b7463320e874a36346230998262210884623388d21d68f2e34344a33ac84a1182cab20d6457335d88c1128c26609888365f144973a181825f7443737197ba3a388321d54233058843504ac90a04a421322d8ec9083c88a5fb41ff31684a107dcab25ab415722d8a8d036c796232402f3449249004c23208e8d26175802e07d8572209801203692c6222891605692ba78d97da07181562cb81e20988dc6382843649a415b175823a059879a12540db00b801222d823234981f615c88261758cb27b88dce3cf80da5f68b2e3438c3e31740db036879a42b90aa1549ead036c20622d85d608e893a21490c24318c2633c8cf62c199fa3148a4e323401308c8d2600b81f615c88261758cb208e86fa18c8fae3ea92c64a787ea22289161ef81fe3b59f5a2148eb23ae8846084820e0608c7a3988e7e34382622a1815a182801218880da1a3463334982062289ee23708dae18c80e261b46337b88dbe78e88a208185d632c823a57d87ea245885236387821b58c2602888125b3457307d986200b449737e9f5a1d341f700b8d1a08c85d632c875207d960e12592ce15c8d7249e976a7848c4a5ec8dce5f68f3e2cb8d0d15cc9161758cb208e92a250c81fe3b588524af8eb2211818231e8d0e4e88261125c82600b41ff226823a3298df907dc02e34682321758cb2349823a24e88a27b88dbe0608dce78e8eb23cf81f643990ea209857259b88b61fa89161a48d8e1e0879a1b5965615497da2cb8d0e30f8c963278bfa3048c2a29397ee269861a2a4872507dc23200b882607d88b6297863e1f5886e35c8a5e7b88dce3cf88a20818d1a1758cb207f879a42d957a3128d0e1548b2e3528c922f38c522b68dd907fc1823ac8d1a1a488c659141f708c802e2099ee20608eb23708dae228820634681fe1b887ce7d981f612587be038869208b90ce432852e376810a00144972289ee207f81f61b887ce7d98dc236b8dbe78e820657e89162048632420908615484da3248a5250489a6037849608b85325574633420908637641ff0608eb207f87be329869259141ff57b81fe57e41f71f386e224e8e9100bcd2624e8d2207d802e18c92dd190c89a329402f07d82323498d227b88dc60608e0a)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,8599305172590600),(3,8460567285438636),(4,27540078097),(7,31858448555),(11,33870639679),(24,114349),(25,114340),(27,31320526470),(34,32935873173),(40,66450676),(54,2649236575264828042257),(65,17140310936708),(66,102537),(67,16455825725612),(68,31452124815),(70,4530145099213014178),(74,8424348892370575),(80,114353),(82,33874049145),(85,8777498552801481),(86,1750639675584560657),(87,3589081871039508782596),(95,105615),(96,211743),(97,34022468283),(109,62738054),(112,12425587352410120),(113,34011454125),(115,14675322630318099),(116,8601641915870372),(117,62745767),(118,93843),(120,55662636),(122,16455541544100),(125,53310635),(127,17212682106551),(131,23380216818244),(132,17143019446473),(134,16592989691590),(140,5444222691562503697),(144,27827707019),(150,692025925243704703637266958),(155,47795849),(156,7858231651104809),(164,20072003291652),(165,11406619798702596),(166,10280714513697284),(167,20079519484420),(168,605607921918219961953244322),(169,17350626689582),(171,8600679573182626),(174,10351222040580135),(175,10351220965264902),(176,10351222039006726),(177,8495405637407428),(179,47795846),(180,60386471),(181,60378758),(182,43848324),(183,2125489690186791601306),(206,2273353494594457809080),(207,17419644291804),(208,66187310),(209,66418361),(212,25009673866),(213,31455795371),(214,31452124810),(215,16105367230090),(216,31455794826),(249,31733925933),(252,8742248823232684),(256,8460566881474732),(269,10105486972067342),(277,19735533097489),(280,2021310365301481487),(281,8530729332982897),(287,21035958691346),(288,21043475934259),(289,21043474884114),(290,219929),(292,30646815369),(293,14538715573272081),(296,7432001592866913806),(297,16655125669522),(299,66183214),(300,31317904009),(318,61689481),(319,5588619149530911263),(321,61165199),(322,4511425704497862283),(325,4494255868357217430),(326,13081444705446),(327,8811239547181722),(345,32275027111),(346,32275025067),(348,17418428455586),(349,2898338761752725707290),(354,2309849960702910756523),(357,25550480554),(358,7826077119501962),(363,19662107328025),(364,15348108646925),(366,29976774701),(386,27291375242),(392,10070300179316238),(393,11406618723912196),(394,11406619797654020),(395,23130361477),(396,7516304312079519258),(399,896327513761323433489),(400,10104591201091089),(401,7755433908709509),(402,15696548434117),(403,31326309001),(404,15696547383940),(405,4458087161577702562),(406,26267243548222),(410,7085755747341444),(413,15833181032070),(419,4903897251461734926),(420,47270111824),(421,4439755275991616150),(428,4439755275993715350),(433,15970888681608),(436,8847113526539938),(439,19661164658193),(445,14183645927050),(454,4511953607518947994),(456,187205),(457,34019063956),(459,31730014916),(462,14315832778760),(464,3885168428410612782614),(465,34015381179),(466,66443451),(467,33737496747),(468,27563704863),(470,16241461844516),(473,66431675),(475,16383207118022),(476,14321487285390),(477,16383207117966),(478,16383207115918),(479,16383071587470),(481,3753896878680609340),(484,53835412),(507,34022482622),(512,8142874722520726),(513,8636695699350187),(515,11970670340647492),(516,23650916901),(517,11970670340647444),(518,17415879103675),(519,16797136956100),(520,15147331848340),(521,127701),(522,16796599290004),(523,8315628465183269),(530,15207769473322006),(532,1750392832935080982),(535,17143961841330),(539,17143550808771),(540,8174891275718697),(541,34021171885),(543,33484271767),(548,55636569),(551,16517670682682),(565,15208044888101914),(566,17418428717763),(597,3322579573783420494376),(598,4566420320642974289),(600,24202299088921),(601,7011619336587609122),(608,219935),(618,4566420599288202402),(620,6697905174951050),(625,61172903),(638,28507736741),(644,8213862748890262),(652,520199608483262426000398),(655,60378761),(658,4367979984651125922),(661,57750661),(662,33887967276),(668,174879),(669,33349030600),(672,31586339460),(685,8812479994763946),(686,10782245783102983),(712,17349582624940),(714,45111336),(725,8812954844492442),(726,63037134),(727,32126883471),(730,10910941237752342),(735,66187304),(739,8777839191879318),(765,17212950832818),(768,8882986295580325),(769,34020367035),(775,56981175),(781,66433237),(782,17350658479828),(785,8777501774025392),(791,34022485208),(804,33484296376),(808,32936921749),(817,8883536440377872),(828,66447596),(832,32123213450),(844,8739484290003465),(847,7009925527627107332),(848,31317905061),(849,10382763206135824),(850,17144230548152),(851,199475),(852,207637),(853,109243),(854,208749),(856,203529),(857,207625),(858,14389802781321),(859,162611),(860,33483494071),(862,3356741605425482884),(865,217873),(866,221969),(867,14680279306769434),(869,24266312269337),(870,29980456631),(871,10387092936349736),(875,215833),(876,62738057),(877,66450668),(878,203637),(882,25550483114),(883,221983),(885,201509),(886,8777776389260450),(888,33318813736),(890,220001),(892,203559),(893,188199),(895,8354875116201114),(896,5282448598629926952),(897,31049471626),(898,217903),(899,32811105917),(900,16661581514919),(904,62978606),(905,159513),(906,4293623424367744527),(907,17350625640984),(910,203577),(911,16317162804901),(913,213819),(915,201533),(917,34021161147),(918,8319617181244068),(921,6362500855786379272),(922,185157),(923,5858627669931890732),(924,1145809835097247196164),(925,66447547),(926,208709),(928,188269),(930,8494579525980845),(931,217935),(933,8777913827689634),(934,208745),(935,16315023723140),(936,21035958691349),(937,4295601049061874729),(938,2328765854428584036501),(939,2237909832024754692),(943,896327230841352891409),(944,26881102468),(947,31729223835),(948,185137),(949,24202299085329),(950,271296174662301883736263684),(951,1750639125022396953),(952,4185333083704415268),(953,8918789685604514),(954,17350657110128),(955,7753915220167812),(957,2291727934438850536598),(958,33484288183),(959,16040145817797),(960,2310120247737570400922),(961,34021172956),(962,30646815364),(963,16524007018663),(964,566865534806481813436712090),(965,34022746317),(966,33481133752),(967,13081847623334),(968,17411578094746),(969,4992312894565125124),(970,16383207119558),(972,8880634633921039),(973,6128983214411520585),(974,8918790100578481),(980,33341616724),(981,8777708611137713),(1016,4544774844022061086),(1018,14664677542548),(1019,62759567),(1024,7254583902216719),(1027,66441957),(1028,25147043504),(1029,4902734448390578702),(1030,26880053894),(1031,31719971365),(1039,31733160643),(1052,3175533623356695052),(1058,14316511207469),(1087,34019063963),(1103,32132126375),(1111,4548159153722423342),(1112,32266618510),(1113,17143962128056),(1114,34011449019),(1115,28505322009),(1117,66450156),(1121,8881802865025551),(1134,4330500226315229712),(1155,58029751),(1168,66443493),(1169,25009673893),(1171,8883520871104055),(1172,8881054755629119),(1173,16241430648357),(1174,8777844702417592),(1175,66450107),(1202,813100675710062962705),(1211,47742504),(1212,48791080),(1214,14162530935311),(1217,8317005546682424),(1218,32123213455),(1219,65134638),(1220,1750638641696484369),(1221,48852031),(1223,33348770537),(1224,8597104265027629),(1226,47795855),(1231,23666968621),(1257,29712021170),(1258,26327889226766),(1259,16593392079502),(1260,1097289300864635915751974),(1261,17143962128088),(1262,4511883240118262426),(1263,8809174864835733),(1264,26882675334),(1275,9859944751049745),(1276,16661580728487),(1278,32941099674),(1291,14680278365934618),(1301,1996074744839839223940),(1302,4402422449830132796),(1303,4402421487757457456),(1304,16240626391589),(1305,4401715867710414860),(1306,61165190),(1307,4257602202076471341),(1308,33871688250),(1309,17419511104674),(1310,159519),(1311,73349),(1312,16731107334316),(1314,19661701529105),(1315,17419645335725),(1316,32244023312),(1317,32244023320),(1318,6196578976277004),(1319,17074673992216),(1320,4546884932571242511),(1321,31854777994),(1323,185125),(1324,28506688165),(1325,29712021162),(1326,8495682662785167),(1327,16796194261652),(1328,8460632373433486),(1329,19660086717457),(1330,4331633287440468104),(1331,32126884011),(1332,16240656545837),(1333,7330466055092269),(1334,17419376644838),(1335,2236405857491958192802),(1337,181009),(1338,32396374189),(1340,32805062804),(1344,4566490343100471972),(1352,16383072345223),(1353,8739896604500495),(1356,14537822081400337),(1363,12806275497503),(1375,8494579525978285),(1411,33885831704),(1414,10106235355671569),(1440,8883536441438305),(1442,8883537143519956),(1443,24989695519),(1444,6552896044030488),(1446,37556868),(1449,46226083),(1450,16311525660298),(1452,15284770008231),(1453,16524537583779),(1454,12660651620364),(1455,66418359),(1456,55915668),(1457,17414535352517),(1458,37557385),(1459,128660),(1461,57775764),(1462,63037151),(1464,14680278366460442),(1466,4511425704489997978),(1472,10106310935221274),(1473,1425851497592925201),(1476,7331833062660668),(1479,61165193),(1480,10351839440555529),(1481,8918513877615778),(1483,66418324),(1484,16315023724741),(1485,8494579929420973),(1487,1750392835224911377),(1488,43851402),(1490,19664389029393),(1492,12873806716553),(1493,8880634633666063),(1495,4547101556921633296),(1497,20079519484425),(1498,17341768285719),(1500,7858231926880297),(1503,1587239527471389704),(1504,8882986310260899),(1505,49901232),(1506,49903267),(1510,10351839844781577),(1511,13479879285156878),(1512,129749),(1514,15146256009364),(1515,6132227945704501333),(1523,24202298038801),(1525,298910405483810527054027113626),(1526,31998188233),(1528,3418735867608593),(1530,16593127055053),(1536,31729223828),(1540,4566137402424922820),(1543,8460496679571652),(1545,4902734379669003272),(1547,65371312),(1549,19662099984910),(1551,14536653850295825),(1556,27971654851),(1557,32274994855),(1558,34022468279),(1559,5047131592479484945),(1561,66447508),(1562,17350657110113),(1599,13491064834053),(1606,4294123577359228424),(1609,34022471867),(1621,11979542804607061),(1622,4185825808144715817),(1626,4458016651764404932),(1633,4367839247170372770),(1639,32797451427),(1640,17209454042763),(1645,34022469815),(1650,14311925769224),(1652,4566174034208326818),(1662,8918925657080994),(1666,16243342474285),(1668,19662099985433),(1670,16524007542949),(1694,2273154701721233337481),(1723,8174890991516205),(1829,4186036773160776233),(1844,3429221056229695017),(1881,6203733590430247),(1906,2254761083836634001429),(1925,4566173758381447842),(1928,147225),(1929,10103969626205192),(1930,161567),(1932,8174200027107852),(1933,27836912270),(1934,213845),(1935,181077),(1936,23801450149),(1937,8425243860378778),(1938,17144231355081),(1939,8315216164059693),(1940,4566243645827679394),(1941,16247379041997),(1943,17209454057099),(1944,32797448837),(1945,147217),(1946,33604335282),(1947,27295045803),(1948,60378767),(1949,203557),(1950,51730597),(1951,62773993),(1952,32275027177),(1953,166669),(1954,15696548432516),(1955,1197059743811564690572450),(1957,1145039672863351646028962),(1958,199463),(1959,30646815371),(1960,27432946341),(1961,204661),(1962,14321487286926),(1963,8918784316895394),(1965,51712646),(1966,17074705257188),(1967,10351428197436934),(1969,33618519735),(1970,4367592540483716258),(1971,16524813650120),(1972,66439877),(1973,171807),(1974,34022478008),(1975,17280321821380),(1976,38401752601),(1977,34019063995),(1981,19735533105232),(1983,16383207118025),(1984,28325467697232),(1985,16864779538629),(1986,1750639122602799633),(1988,30917873285),(1989,4902701255539038216),(1990,15966583967789),(1991,9471478259026436),(1992,7226149638837894),(1993,4401716971380695085),(1994,4367909821669803170),(1995,4422058708693517474),(1996,16455422272173),(1997,16524537583269),(1998,8319617181243044),(2000,53818516),(2003,25550480532),(2004,49114772),(2005,3753896878814827068),(2007,31328406153),(2008,4903897732499644936),(2009,16592452820682),(2010,34022468292),(2011,10280714513697293),(2012,31856088719),(2013,1804118820294498826),(2015,27693764239),(2017,20072003291661),(2018,62738063),(2019,33311448080),(2021,17349552960112),(2022,185127),(2025,66080784),(2027,66083880),(2028,2236333553466789681826),(2031,29576481434),(2033,2301059674753244688546),(2041,10351222039006729),(2043,65035304)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s25155,get4 s25155 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s25155 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x59879a10d8259128cf8205984a25db87462ff44a32cf9039036c0da22a84a252a90e1128c8aa0368f663418f463ed90da228893e18386161759ee20608eb22de909e23698123e08782128907d3d1c8aa0368fdd341c8aa03690da2ffcd1a43e4a330818f6922acd2222a8fa5256cafe2f448ab1e78d223d98c427b88dce3cf90fe40c484b34890d51e7cd223f5414b34481491b6c20253c465b22a853a2ff415b24e860e185957d036c84a3d9899226689a2261897603686da119815918cc0123f9415b18c8fbe22888263f990ce245815918cc79a155860e7da86323ec90c6228891619646db34680d9196c15a3f64633154860e009899201089767da91763098eca324835e3c28bbe42281e1036cf662128fa60368f9a43791763f58cb25d286da196909a2be90d5036c79e3e9882645b8fa62128f663f5823a17582065d28632413865a4358d7241e8a3234180d9196c16632c86591e7c926411465b1e78659212c95a3d646333128206175823a32c9ee236f8dce3cf8d0e18c882645b884a42f495b3d28f763d185d208e8d2608189593dec4663de495b2568d1a3e2501f264899a268898625d8fe31198fd93f4ca5a2a5d01e2a547571838026011804200d8fd27da8fe11b6c6da08e942e36f9ee1196cdce3cf8dc63a38b36175865a1d5504720990bd3f3c60e4319f6a43a495b1839f6a3de8cae25688512dec78a2de4f9b18390de7da90bd3d9d0a63d98d2242c4f6753290a242994be42e925e4168f664118f9a0828fce172823a42b4f6752f90ba497905a3d990a653290a266d8fce3e688b608e85d6081933241d50af2148d2625690ad532c60e7da90ba52fcd1a42954ab26689a225d89922618465251c8fe23c888106ec1ba25153a732f93a633e54876e69b620c59921520db1a31d9b5151ecaf653754773489535498c4c63235227498922603893c5498c0de039926124bc92e1839f6924bc8b224b42af66782ad0a9cd1a0a9524b65282f6702451f24d851d305c2e675f468f305924909ac206058868e09a484b1fa8849518c87a3139e9550cd00e29a46431ad87e5128c166190953212853c33148a4632753bb3148c4e4d153a34e89d7a73582e271953a34e89c4e0bc9c0d4e8c2e60c29cbd4d1cbde7cb8bd92dac20a2da4a5b4d18a5a20981e13c5ccb63c594811a3de661a353475e881e14ccc7be214463f246863d4c6dcda0c49cb14b1cf3a65c491f176891d3a6dcb66e3840e7454e6b2288c23082985d24bdf6a308892e7b49e8d379c20a2da947a53144ff13f947a1b74ddf1f49efd34fc7b27c24bff037823a5df4b7b24689451e1c67a5cc878528dc9b619f8b7a1898e6a28d4abf2a48bae2c74a431dc8b6109dca060c0809e10382bd047c276047809634f49cf0d99e79121c1ca12140ab02a80f9257c7222af456f27386860c7856e3778de67a98e9a2ff895e290400f2f0800d4aeca060af52af1c281a646c529f4ab813e4445287089871220292a54a0c20252f52771c291b149ac98e2c95257202807235d508324f908120ade7a20a465f19787961d5524b32d9ec5490c9362c49ee547bcb3e34351eb05882631798261479d48a1ec9ef5478c3a667b519746593465608012560934649d820655a88d23ac818253194f943fc5d22cf8cb234350f322d86cd1d8c7622d6472724f8725439c4ba1654ef72788ef5432c28a0a08519430cd26345944542dc95e0b050ab0b9831a0c59b6a6e1971e64442bf0af9f9a28e508701798fd420cafe7b9506b1e88691406cd1a47d500b79b8a9e142835d3ebc0ae4f04fab26384a5053de860534f971a19f75048c12205d4f930e39c1d15bc9ce5d944f715b840a13d94ed145ca6a2998c561454f6f3db94624959d153dbdc4672283767094f6b037889678985ad3cbcc763cb4f3b0c582fe7024f2f31b9e053bccaee4904b472d19efd28cc65e1e5816628c4ee701e969930ac3fa2d04c1f1538c56148434b0d280490b7c5ea1548f1e315848e3078efa3278c2a0918a1a0b74caf4788f6e3da8d1a3498d2247b91e651d91e915dccae16a85753b2cafe45d4ebb4ee89a52e3cc562e34e931528ee53a1c93e43f4e7f2c4917539ccaf22694e6330a89d632442a31fd87fa23e88fe0a84e2f0d98b1d387c0c60b54dfb25b8b5135dcbe60728e71329c02a4064c7b4e38d124e44c3f4b68c1b34492d52f8cd2238b4b073488d1247e4ac300a801a03e4a975349e4e0ed838a6994a8f7629c7e0b89ce52a1c6ba042429f26e829d121c4ee12149530b9829d247c16e243c21609948d324687b225841e707281e5233c8ca53287e5199c6661b248cb22d87e5231c6ee1df48c34e38d1e4e248bf346939d22bc1260d8489b211944a3499441211cd22347943d06ed4e606e44877a68d4e7f9895e121484308e82161718269204c93a1b887ce5cd475b204875920fcc263ce483b2a78a9616846731db877619c817120dc02a0b5482f7109c6a0be9c05204c81220b83920e59b2d) (ReplayFast.packedGroup 6 0x5de428f00297f2000978e09f931e0a3982a5f082c20fe8d450a3c7fa1fd8a1a51e8a6504dc00a5fc80025e38b2a0ca82f60c8981a5f097fe2788a1a1519f123c2400b0ac80025e3828e0f1982260196ee04d969624088fe237852660c8cfe33882a20f484b65fe85a64ff855a603800a45642a3000978e14997fe04d969609f886621382fe0cb97c26068a1a27882a20ce4527000978e120c90223793f90a3c0025e3890223793fa04d828e0f4429f12d97f90a3c0025e3808660c969621888662139e7a1308f0a60597fe278981a32686ca31c832e0a741370f48ee60ac97fe000978e23f8866237884e0f484ce60c813612484b225a89ee6068c9a6018cfe6088c7233884825144137000978e0f484ce60c82b201f827e24088fe23e87f61fc87fe23783c604d980633f98220128ce202b828e5f098225bb97fe000978e23e886621a88de60587361c484b614997fa13b9571120c30228f97c10acc0025e384c20f4428f27e94b21a98731000c2b20a380020f2447f0208e9d0f4c90223782550c2cefa27142a32f08bb60a842c30fe979901dca0e01d42b30ac800300085fe5ff42b35fc98060e48a5901dc7fa1fd89d67ca400300097f20c298060e4828e0f28b29000d80600097c20a087fa1fd82b260a8a2236c969601d8a9226989d627989ea60698326058c72335856d01dd8060a38f3601d42b334285fa603429f1a1940d078c3d229640035bb828e00098060ea87f217e83ca07840770f68a59002c1a217e97f1000c2e60008dee37596ee7e183aa601400360384f20b987f20028d4e37480027af82c2606894a254807601698167d79695000c2e61fc800202689520a79696274981a7d79815002d80660384f2219852e21a82b214a82e624088fe1fe87fe16884a65fe855a11f848200290b53cdc3ae0de98212d0cdf62d04ec70db9b2d0e6c39a3b19aaa0e29add3b1c3b60e39d150e6daf27478386765436b0da83960e9837270e436b0e69a860da9ac90e6c3760e69a6537ec4ce2a54deb25a8df9362c7be1f195e534fc0360108171343c88a18f488f2238f35341c1265d04c5b31687b61eb91b5316d1b21f195e1311c6824ab41eb2d4856a07a458b1638589305db3272383b278246573168655300d4666b94bff5d58162528420f0838c1640e420f40c80da2ff892a1f390262468f5a1f490221838616184804200d8c027da902a1878ed63ad9e3a0838bfa05c877e2ea8cf1300cc024104c173489031300cd1a40c4bff52a90352d3c1265b24b472729255059c8a60594b372468d3d00fc04200f49a30f08c01033c0ce42146ef1bb8b4524ac61624a495f45880d904ac8fa04a46f704c86f5182c132182495b79c897e044403f00f9f2124ad852036487b0808fe921bc7d631141ff33081fd212c75a0f78a5920bc93a24c9e89208dc6a31a9c75207dc6a0c19c05191c92a191479f430943d1d5c7561e793b20c9832265f479f1d5996e72c832a73647571d5879e0bd82fa675479f1d599a60c19d7d1d5c2f20c082fe66e47471d5874620b82f20c09c511d5c7564c6830a0c69cc11d5dc06700832670447470b882ee3054297270895e0a54693211944918ec7321f8863a1cd466b19a9d061019b7119ac3fa0fd9bc518cc3a618c83fa0fd9a4118cdaa61019a29128da966bd842a68c425b7319da610a9b91032c04a19a80c903fc87a43c40db03f8d2203684a203f41671e592c9036c0da18c81664208a59059c632036825a03f8f66010803605d81663018d2242641671d1972e39d874a34884ce3dd85ba059878e2f1976118cc0fe18c8849036c0fe0368d22419463334780fd128cd12437449720784ce208425b1e780ff12580fe03690660968caa3f58f6612885c217a9032413816e0858c4a4ea8d0d128c0fe1258fd63d98992010898600d81763dd816640c8b621799bb9125c0fe3d98b3e40c425b09680fe43780da497906510dc3260c6994103fc0fe0968f6618c84961e68992266898625d8d1a3f9843645744971288036010817618c80da3d9860e18487561f688b629786ca03384960598691125c4961a4d25e3f044971839f6a497879a415905e1a48eb23b184963628b2e7c581be04f843e25690051d5c60e7da879a21b87560599bbe5d88746415905e18790511d5ccca1838fca3f087563f1861e6308745128c7de00d804205d8f6618c89922618b4e128816640744a31e6899226689a226189766f084661288fd9236c8b61b248ab11c982d18ccf623d9878a3d284363d6462337a896110dc16e2cf85e610d862103fc99226689a2261897622a80fe3468f8a3018f79128cb361e68d1a342973e3f340ff03f88aa1d48f8d03fc25a128802600d80fe22a8f661e687523f180e22368c063468631236cf6626489862d387e23f68b3668544a322a899226689a2261897612887523f848ab0368f5e0048fc1128c7d621b426305b8261096cfde3d980da41b804200d81763e08fb6436825a2cb84a1096c206)) (q (ReplayFast.packedGroup 6 0x44e93d64f397e24f443ef0fb845d31ccc720fb83ea6ec5033764831a75d4ed33429d850c3c30e652832a721430f0c4830e67a4a03492830e0b89971255c3fa1019b6d117ca0231d89563b4845d2d0c1ae0659ba5282ca0a2d0972140aca7e37d41e708981e5409cb962e19e09408d00e36dd9fa36d501f0ee84751abc6ae1cb47bb1ad87b9401c6a27a847bb2ec87b9190cbbe1904feb2f286411ebc7ae362c7b23624df70b08df623b4fe727b83c612446270ee9309054c06a06a870a7c78151053c06a0538625014c06a0e98712014846d1eeca0e68647af1ee87ae46e4fe31a092753e5c9ae1c48f951eed1ca1ee91b13f5c0de3f548af2ab88ad1e9c7a64714fdf1fc921203992093f6d17a03a91391fcc0de1fc4fd703894053f3d10e03992993f2d36218793853f1c23a5c04fc31b983593efdb02717837e74b4fb76c09c5e0ec9db925cc97249a4fb37239b320df9d553e6c44e112943d3e4cd124e34f8f75d83967174f8366a8f7b0629b8d30ac91a47948ef2828c290a6c05a0a6446f1c4846d1a9ccc21a9445b313845900fc02a00f412b23b81291e1c6fa1e14f6f3149461121c2fe1214f173c58cf13dad5263d9d33605a9379197cb3e1974d6f184861635b4f6376f9d2e1079b953aec6d23ae4edf1e88edd3d7d51a55c82b65094f5b54595660ad94191dcc7720364f5337f8b193d2cb022964f477d989a51bbc7d21bb9f665c94e1f38784d53cdcbbe2f288493c3ce967f14ee73148c4e51e4edb0629b01287ddf272082ee73a46cf29788b679286ce2f68c0e28793452c3cb0e18dc72e1cc86367b24e1f65584d1200c8822008e1d3b1d6b272e4b0f2c39fb12deceb62de4e2b7a783590dadb8e38a9d150acc2b26e342bf26d82bd078c36a0784a372808a353a8df3a0a74e9373b8b8a73c465f05a865d39cc2e27204e3753087dd18ace7a18a4e1b241890a1674def3088e262da4dd77e29e35115c45647a4dd32b68e7135bc77e0364d674ee8c9114ac546309887e14a47ef359936514ac54631599b61fb8c2645d8c9214a88b63988f0d359d61e35995a64a98d1a58a9ee23708dae348962622890924238d6e5888cae5058c223a4956135bcd265874d675878d225898d1a497962903fc7d603f4d5f3578d6672183b66a04d670eb83b26ca4d5f6d39c9e0ea9dfd353c2ee65b44977a88495351c2ee7334cff74b840e6e545a723a85a5338cce233f83920e59b3533fdf267674ce37249c5a0e79a8d026c09a2818ed9326d9aa0de9989216c8562168a2d31cdd561019b7d2dcda4a63a82266b64b3332f85a52cadd8a6b983867464aeb6659d560b09ca92b3d8f66cc82c26a74ac718486161db80d90ddc3762964abb2ae8ac66b683a26c44ac70ed839e7604abb75d9b020e99db9298d30a182877111fd0f211f86bd277c5527b649d36c79ae20e49a75248d2aa4a6888f248888d259c01e1d38cf921ac86a5a385d24cb49533099165252d3222529b360dc9d59252c39e0db9ad10e6c39a61196fa0e197f50e6c39a602839e5bc439b0dc836e5c343770e6837625283723b1494b0dd9d520e79ac90ddc3a20e983766ad48930fd9ca921ad68e4d348673a58c951a5c532734436b0da8695218cc5621f85291a5c69621883b23e4486369a83826aa47ff35281091feca4626a47f721a886614847f303892f51e7d152349914d1c8c72245487ae45147231f187b250746cb1e78d1a51346a71278bf503fcd4a29780fd1a5c36a51b456f270846e1c88acd092c35a18283560928911149d72667e80a111bc9c201a86250a6c9ba0c78299100c96a100445b3038bf50f4c9de1a5888229888b219440b702d81710f3c9361ca43cb3d4889222288964b5433b67d8cd267b413704d99710afc09e28183f60af413704d9ced0aec40e1079cf50acdcb610a9d990a8c3ca4cf8a590a7c3ce3db8a590a3d9aa0c19d9104dc31e70240f345a80d901bc3fa01b40ef2dc8a7e1c48ac501dc2861fe87f601d409323e87f223789fa52c86a21cc40772a7998501bc2f213b8a0a0ae405339e8d7e054400b35b8ea1000c0025e389022379fbe014800a5fc97fe024806e0bc971e5f0406f000978e09f800a5fc98065bb839e01497fe01b83d6024807660a80025e3805201f96ee00297f25a682da5d197c2063842a44e40935ff80025e3805201f96ee00297f2219884e60683260f484ce60c8c9a31c969a5d1818e455406f00297f2000978e12c8b2a0c99819014d6ee5a5805200297f206898060e780025e3886621381360f582b25ff83220f484ce12d98325fe806e6068c9a31c915501bc00a5fc8322000978e0aa827e0a38c6601d982a03b97c228680025e3827e01d982a00297f20c8828e3198be61fe87f61fc89a651e8a7a2ba8a6a27e867a6058606272829e3578e3603c853e02484e601b429f09e8d4e2ae896603c8d66386845a2cc846d03bc00a5fc80ee7a682c103bc09a00297f20c880025e38d5e38d80ee14f822613b829e) (ReplayFast.packedGroup 6 0xbe9c85118dc0a0c49ced046cbb224a811902cc3660d54053014808e0dd846202c88c5118ca0e15a43eb4988c9d02ccb962e79dfd014c08e0fa805224e884a0dd903e02c8461258c27e24e903e37644632aa846200f87920d848374638d1a460446313384c2324405302383762aa884a0fa80522f78462192c7d225844632f783762d987da52e8b4a192854e075810a06384627e9464b042883606387567e9449712593050a5d116346910d014c84a0fa8a5e0428296294808e28383761a98836192818e7e9908e321805242748372aa81d620d854e40483611a9ca522ec8a0e2aa827e2d7892a2698e9637686a5258cb6222d8961290ddd277687126c744630ca9036406997211899e9258d3c213193b5152c54a324489300a83590facb060d0844a2df43e30fa9b7e0f89b6d0fac3ea22442db38391865d641af06b81a26c9419f28389e229b41972d78aaa07d8a41051cb42679819e64540931648bf2129408f0658146024884a25891767669d962db85521b2893a7659d761ae8a7e0b68cd27649d9e27884ce20982562428ece1cc808e1a8865129fd67a0049399258c146024884a41d8a7e76541972128092051896276591767668b6e06585527648a7775d86ca0b6c32e0c099aa72d81c301f82d9065dd9a2db86ca1ae81c2346962e0659add070d63e59e92e206587b223480de070496305180922128a767649d967668b6e29f874a41789612d1c4c6258dd761808c7647f85c258e967657587b24b793962468d962584a7f7668b6e3ba4a7705180927659d9a2db884a6b7819611bd63a348962d065c7121c39d8a4019d8d051c84a2f58bd205181961f380da02cca4629780b1065cbd2051884a2f580927659d9a29f8b6e4019d8a11b8c861309d9e6fa9ade334819511bcbd22978bd64019d8a2919d9675d86021f6810a66a9ade0dd90761c490ae72d82fe451905250941472128bd602481461f387d66b790762c1810a66a817e3de41472128bd22f5809276581462d19ea276284c229d9be9051c84a41d809275d884a2f58bd27658d7619e87d21a886b676299aa0179ade1c4846e05f8e7a6e38d7e06281160514d772f489e229b810a28699aa72d8b060bf90392d1c4c26fa86a27628a77270807213184aa7678d7675b4957023873523bd0763ba4093024884a41d9026231c6ba1b2844a03b46e759b8d1a59746bb4808d1a47c46ab1cd869f20994b1145c93a33c872633e808a7b740932f580921f380da1f58bd2212817e145810a063451741d8b0629180b327880b224e827e20994b21cd8ece1b982563a589a637684b62fd40b324e89065b3873602182021944093212809202c851503bce2255140b341d8bd20dd902602c85523ba40b301f827e2d38d6e04280fa02c80ae03b906632488b627d8c9e2098e9627e88c665a45170248bd221290764098eea15483261b2415320989f9024c84a0dd809223b84b20188366193807e278827e21e8ac602a8956154810a180867a1ae869e293815214586aa220495729d8a6619e86ba28481535c2989e6249896270815123bc0922f5887b1ad81091aace960d385ed125c4960899085125dbfa69587126fd429722c893212540ef2559cf60fd9bb1024c84a02480ee21e89f903bc84a02484c203b867a4098e6e0a585521c98b050a5c1a26cc85f63429b1d024c0ee2128376409829627e9e7a1a886aa02480622f588263bd80b60638c3641540b704980b50a5c0ee19e90262128e6e2d190920c89152297904103bcdb6154884a2789ea229d8a6e2f58a1a03b904201498f667b99e21c491c634891cd014c2f66a79cf273980521c480ea44240ef7a8902603b873e1f641971c4806a202829503bc19663d99ee67c901a678997229f89c223b8e8203b4db72129ea227890264298b4642c8bd636d87d942cca6a4548a1a4234db721283761808b46278827e29190ae4238f4e36d9fa542bc50627182d617a80c607d877d2d1c18e1418b45429dea22788a6e2868b46410908f42399ce0bc9971423c3224234b47409818e05f873e0658b4663d99ee67c99e265c87120fe93c9428dcfa739880a6f4509f678833a5d74e6f63d99ee67c901a678846e29f87122708e6d424db0276e805276b508f73393060bd9145421d8f667b8712678502b63d81aa1ce41970689b326cb902a6a7418f06598f6063991541fc1a26c843770f58375406d1e263d4b072c1901a481419706581a268e507b06899f1367cd9e4b9507733c906f1338725419d476550432b0ca82f673b4b47419997267882f267384c613084aa0ce99f664c8b4667150670bd832273c9ce6733805e27084c613084aa73e9bd27328d772028cd235d505f1318cf1416d1f234891fd3baceea3449f95415d20247c8d2e47f503b414903a51450534118d1a3f550473469235410d14e348915540ed03a0388d22581503b34892d9367cd1a4b542c30b083fa3675037645832a6ea43270c999ea0c89db50c9c32a0c999cd117d2ea))) (q (q (ReplayFast.packedGroup 6 0x2e08b92782402f014802e24e809e0229e4211c8d4217f9e7a3a887361cb890a2ee87d6095810a1338c92045408b027802e24e97ea01483da11c8cd2296860a0f987321cd82762f287d60228fae145854a0f6913e3059f7e0ec83422c1842e4be8d76143859d09dc93a095803e2408599027c02e24e805202782760ee9e7a182873509dc09e00b893a5fa8b66014847217f9e7a05f872e2ee8bca1f5810a19f8275027c02e24e97ea2d980520f68472296860a05f870e1cc83b22ee8bca1f5809e24c8d5e14588e20d08c664ae810a04d4933305842635f473b15481c51a9c5fa102411733c8b060d08b960679ba26ea9bb60459bad19fce0e06d462719f8a05108d9962d899f1071cb420719db60b99c85105d14650080e248b440f67998f606499150aede0a73c8426776411b0469ce909dd97267b99ea678991667399962708c7609d420336d9e026ea842e77541b74898fda440402f014802e2ee8bb606d84722969e7a0ae9df277d9b26779838e75286260809ba629b87390aec4722ee8bb610585fe79e840e0ae849239b820227d8c9236c8bb611c8a5a29884162c1834224c86a60c08421298ddfe753838e6ca42bb79e86c60ae867e77a8a071a299e1103c64a77b864a381440b102840d1a0ddea739830276b467f19f868267a41171a18115108ccfe73341b7014802e11c83da2aa835a00a81b6105847229683da2aa835a2ed870e29d847229683da4c283b20278bb635788e22ee8b667e98a0631992ba1088d7617c8f1a29892f9281c932281813e6c94a772b08135281c9321ec89bb378944526cc6a626c81926ea82ee6d749b369c82ee6ca49af68e9b6e6ea8a3a6d7429b28e8a060a698f5238c9ae26e9c89105d076238440b1059b6e1029b7d105c4221059ca9238c74a11c8a5a5338a95103db9e738840e75041c70718b4100bc02e41d802e24f8cfa1d2805211c8a5a1d38a95236c42e1059d55167c59e721994a0cb9c5d167c59e0c5831a67a459f76d831e673442b7809d4e1079ba9071c3020bb9c5d00bc05236584722969e7a00b89e23508f0a006808617e947e23692460918d567d489b212e842a38087ee07190a110ac3422c1842a04f859d236cd422968a7e2a88e021f6d51a346951500bc052365847217f9e7a2f387da790924618288e2080802e3c688d900bc02e2c14203124896e2b0835900bca5a0d0842a04f85fe79e85fa167802e12d851900bca5a0d0842a04f893279e859e08083ca00b49335098d12508402f0d08a7600b8d9e37b956d167c2465b38256167893212e87ee428945a10884266ec442b10a9a9d238c11251f8a811f6cbce0148d9611c85fe2968e7a0b38ea22a88c921f684ce23896d52a8c3422c18ef604f8f5a0588aa13d6dbae0e39b7d3bddb326ad841e68e4ea379c947e25a8f0939ec05217f8a5a39e8c9212e85fa165851a3a0d3166824e7b38383410b3c2d20b3896a0058f0939bc07e5a64e236cc9a9e1049ab5383c5fa29f476f1929df61db9b2d381c70a6cb4e032f284b2297864a4219df66cb8c4677b4d9701484723654db72d1831e67c991610b99dd2d1dc8e6d7842e71e4a3b28189ba28e94ae7db41372d181351f6c54e35c8f1a1df87d9365ca5a3058a5a3428d7f17e8d750ecdbae68e83b26d74d7771e9dda35ac3b26c74cd30b382d200a8e051c3c70e73c4b472d182ee0c1994932dcbfe4ce4bdf4708d1a46d4bb3411923d0a6c9ba0c78e020a64b9766599f210799152d8c41265c4b4772199ea0ba9ced29fcb4629f9cf61029d552d1dd4277784127384b4373b9c0a0c69ccd29fc4261069ca929dddd6738830667748db1df88da1f6476f1c29ded1c3da9e0ec9c0910adb3210a9a3902fc60a049817202f876e05f43db0f68fd11a9da9e0649b6d192d7121c387066c842bb5788d1a57a414f0539cf672a841e6db414f05382ba1049bb1053dd5610a9b7d046ddfa10a9ba5045cc6a3349611023c1160534053046864a014884a0239d927658b8a45d855229d408f0238a0e15a83751a7c93a1a7981d192c11a1a98bde0149d92023884a7659ade0dd8aaa3fb9b8e192869e0429d8a66a8a6f045818a3e546a70238052046884a297869e7628bb27639ade0dd872e04286a666a9b8e0668fe1071cf5e3468f59067c1623f7411b014808e046819e6109d966118a6e3a18cf21d2893e7918b5a2d48a0e7648b8a0dd94ce0718b4529bdd9637a8eea2e29eba764429f0ba99a9067c29e7658a6e1d2856a3ba8a0e2e29d91065cf826b7411b02380520468bde2129d9641d83422c18b421f38b95046c08e2128a7e278819624f8cfa32d8119065c0520238bb2212819e2788a0e2c183767638aaa38a8b626b78662069819206599aa5d49b8d2fcc19a6e34b973fb9b8e05a81624df8d123d94b433fb9ade6e3818a05899aa2d08d6a7624b431c48aa34db8d124dc4a7f09f82860a74a6f0a78aaa3a848c706b9029014c08e014907624f8cfa2a8874a3a8446311882e2) (ReplayFast.packedGroup 6 0x53829e06546af0a3930d0fedcaa0fe9d55166c28e0d0456b16685691a8c6a22e08ba276646a37638b8677e433f38d86a224f89060cf46a73038f151a8cb1e2a68e3513dc4f60a8469f2c9863b1548e6113dc4f618e8a6e24c467b7219b2a0df9d4d198dc7a750837e6c7463b11c8a5a00b8bc613d8e0e4f5913a42287b21ef879a4f293c65f693cd13dc2a213d855219885fa3428639198dcf672382e676f44f713d864b383930d18eddaa73882e671e4637348949d166cd26416456f47c8d1647e456b52491f5152ca5e04244f700b82a22f0867d090c46205497726109cb67118242071448324f8481125dcb67458412766448329187fa79444677638e7273a44631189cb67599d91054c1522809cb5032c716032440f28694d90dacc720da440b4198692416844a0da43270c99d9275d832e66a43e34198692416844a40c9c450c3c30e71199aa0c79d910f4c8be4e3430b10b9d850aedd8a1a19d91051c1460ae99a90a7c29e1034203167850e08042fb25a896e22482d50bdc49225a8a3d041c1060fa42db17f8eda6e542cb2b2894e2b441974628d22460418f06381950afdb2a68e96ba0af42bb2fc9d8d0a7c29e6c9818a6e9429f069819a68e40ab2a180aa284428f0f88e99090cc7e32280aa69e810907cc28e0be82f667a41eb07a82f60bc99cd07ad9aa0bf9d75071c2e60b89d75054ca020a79c45045c4663fe40ef27d8c91032c77e1f8409f22c88b652c408f43086c9022c40a29893d9014cb8a3ba404b73a9db20c09df100bc05203b804a00b808e0f6808a28881d62a882d65b6854e31580c6030809e22d81c5027c30a1208881023c05200b9856022c02e014804a2a880ee2d08b6e141946a27180c2315808a1a886b223788fa1cd8e35022c7e254887e5014c11600b80524078052045802e02285fe2d6804a41d90c203b84760d980ca0278e922d88fee07187ca0c0867a0549dfe6ca9baa77a89c21c4808d032c052045802e0228dea17f8b5a41d80ee0128a0e7b38b5226481ea3fb87ba1a887ca09080ca2e485fa125840a3459519032c27e02184ce21f81f203241eb2838b522a98b5a37a9ece19888b6281947e5a688261b0945620b8731022c05217f804a2d0808a00b80ee04581c61ad86a229388b619e805211d836641d90c2278827e07a8c96313846629e85fa29f8b920ae80de421833a67b99e215b98f50aecd1646341eb2d0808a07186b61a890c21338b9217e84ba1258a7e439851a13d80de600917d071c69e1f9411704583da03b9176012802e15a90c22838739045c0ee45d804a430804a0228b4221e811503bc04a00b81c6014802e03b83da226804a1a98b89071d0762e240ef00b804a2e2802e012805224f8cfa41d8cba17f854a22681c61928599012c05200b82ba07a82da79080ee1a788b617f830a0128dd62d6404b1a797da22d893a40f828213396ce7d0803e2ad890223d890a08f89625ac863a0b2804903bc02e07a907603b80520ae82da0548bce1db88ca1549e420c284ce07085fa1258a4243985d24a3430b0c28c910b6c02e23b81eb0f682ba014802e1ab91761ae86ca03b8a961538c56341895e07a82da29d859d0b6c93a00b80523418c5615391760a08a1a51a801603180c217e85220b689da2fb8a6a4fc86362ac86a21cd42db24e8c5600b82da3be884e22d83d260741eb1ab802e01482ba45d8a9615380ee1b286ba07a8bcd2a5c26e07589c64ca8a9507ac1ea1678a3e2898a7732788af22d810907ac3da014802e45d847628685065c7946a27181ea00580c603088ae2768c8229a85fa3078bee4fc8ab238d882651548af31582da3be884e23283d21db46af00b80520ae83da3ba86921a9c74a24f8cfa22b8cba17f895e0d88a762b0859d0aec6ae0ae802e01490761a9869e24e847603b83ba3838b5a2ab9e351a9c0520ae802e305901e1ab815241d8bce1db80ee1d886a5305c05200b82ba41d84760ee8e0e03b4aaf05f8fee79546af00b88ee0aec3da0ae805200b8aae45d84762aa9f321b28a0e19f42bb0148aae45d802e1b282ba17f864b071827604286b61ab42bb00b8aae45d805203b85fa0ae85fe1b281c609d8fea193864a2f3d62e346963d2abc02e3ba802e0f680521d2893e33e86922ab85fe0d88ac209d4b935838d164b64b8b347986a345967d2d0cb422e24b6f6288b6e6294b8b77f8b6e7804b6376e8b8a76d4b432dd8b8a7824aa3022809e1418a052a5c0ee1b28a8308085f21674a770a08a1a4084a6f3838a6334993d513dd99665c99de13d99c5281ca0e2d68b5237a8aa67aa9ecd24cce0e4f6438374b9dba0e09c5d238c7e629388cd1f0c5fe09d470f1c38d3634a91f91c3ccc647d467f17f81c5166c02e0148fea4039eba045454b0229e8202745171f08c5909dc2764b19ccd09dc2760ba8f3a717427765282e667341170458b6e7229cf20ba99ed045dcf672382ea67c409f0279df62e29df1027cb922e69dfd022c08a77e8b6e77d408b)) (q (ReplayFast.packedGroup 6 0x9f807a2ea81020558ee62eb83c20a38b022bf8ba615483ea0279fae1f6804a0bc870a1a0415700b807a2eb80ca05383c20a38afe0d0414f00b80ca2bf807a2e98bae1188b7e3198b020b883662ea8b661548c9230b81565cc9fae26b8192084814e0fd870a73a41773468ff1032c02e05d81ea01e802e2eb8a5a4cf80ca05dc02e01e81760908bae2ea8ba61ad81f27e9424305d802e01e8bae2ea8ba61ad81f2277904105dc02e01e8bae2e981f22ea83ce01e802e2e98bae07c8a5a2ea8a922bb8afa4cf9f1a05d82863d39042451892e3a58cae1b396c645086267d542136c89ce671f8a3a77a41eb27b8491071c13e52641af24e97a9064c7166b7410318486161dc407b00b8102046807902dca9e0fe801d01ec07a064846201e80b622681ab277808d064c02e04083be02d8475054c4c61309865053dade6a782be6c840b700b810202d811b0f089ee38f40b7046802e02d8b0201e8bda1f584622be81027e9810a053411b040802e02d8afa2c080ca05440b700b8192040836602d807a04684622df8c662d99fa606a85520a18b4e1ff8d6e3b941ab11881aa16681ae06882c26a741af65299720a699e906ac46272d9c460a69d91064c0b601e811a1188b7e00b81022a7869d046c02e0408a9e02d83be2c99f722f1807a046821200b81020ef815232994a5054c10200b9f722f1807a04d829e7e9411b2df8a1e26c8b0502dc07a277802e2bf80b601e8bda040811a296811616e815232f893e09196e9054c02e0408a9e2b0835d046ca5a01e811616e8462410802e0408a9e0638356206875e1bd40b700b8bc6040807a7dc8afe18294a62b0877604d829e451914e44e914a1e2811901ec02e040807a275802e0f08e3d01ec02e02d81920e581ae07a8b12023815221e808e01486a211986ba06a81c60908a86321807a020864651786e507ac0b6193802e27581920408a9e2c583960a186421a881ea226846e05484661c28a8d024c91233980921354397040819200b83be11d419302d802e06b8afe0408bbe2f0854a06442e35098d1a50641c772d81c671141932df8b06054846606481aa2d39b8d086c5ea0d541af00b80b60328101054dade6a782e269c40cb2b094a502dc21a032815206b810202d8459045d7a661083965c240b700b808e2758a9e0a1879e063814e2c487e61f788ca293869a250807604580b6220445b05d879d086c0ca054802e2ef821a2bf83cf05d9fa5086c1ae0328152040802e2a782860868afa0539fa5086cbbe2b189d61208b25032c1ae00b89d60408a9e0a18bc20ef9f720038b1a35b86a62698a4e28580ca00b81022a783be2c68936259860a52981860f3801a19441af08681ae05488990feccbe09241af08687c2226417705d83fa76381ae67943fb06981aa66a421b00b8bc205481022df8afe053904105ddade06b98f5053ca9e0d6812606341231a486c1040c4f600b814e3f9821a0408e6e05d41030fe84f600b814e3f981222f6807e27b827e3c285521ff8ee600d80da1f481010fec21a13d802e0538fe601f8122152969a05d42f36b79a9e0bc9b01086c122277802e13d812205389ee09f84b22c48ae607ac6422b18e9622b8c5d05dc28e12b414f07a8176053812211a808d07ac1760538e0e12b417b349856d05dc122277871200b84f605381221c38b122b9873200b89ee09f81ea1e786b640188ca2388c5e045cc4e0458e95053c1220fe814e07c89de7e99fae05d8495053c3fa00b84f604889ee09f83c62f18f0a2b1801600685521168c923c6814e05e8f6e0868a2e376414f053829e20d43fb00b84f60488bc22ef86b60fe9fa611ac55207a43fb2f08bbe1ad8ac62d9827e2be8ad624b8afe0ca87fa27e8cae296808651784220fe85520dc8469041c07e041432b27b8afe3c241f307c832a72d47331308c866194717762870a763470f048802e1c384f51c4c02e13d81220f1870f27b8f0a30986cb0219865116c9ee09f8ad620f8c263a584aa323885628b99d267e84591b0dd9a2dd9d911a4cb862e79e010cac1f20ca464b1c39055166d07a6cc4123048864a15a859a21186924f7844e125459b15a859a112930d166c4964c3446b72a82f274b432b0ca9971108da566c8880a6cd43fb0fe846a3858df22b383722ba41eb07a9972733832272d417738881a2108412319284f600b859a04881762df8b0639b81f278c99720689cb505dc4f600b89ee2bf8f0a01f808600680161928a5a0fe81221668b666198176131873e1d590421b086ca0dc81a266546cb6cc9a9e6ad98f62a28df51b0dcb67459d9a66a8a8a282412300b84f6192859a2ef81222c18e6e1adc8c666a9ade0699d8d048c02e2ef8ac613d864a16689ee09f8ad62bf8f0a0058086048459b0a3859a7fb81962bf89ee2968f0a114807e72d99aa6b781f20698bbe76343fb1258e220dc83f91acd4964b5464b192802e13d83c627b8f0a51f86b1048c93e14982562429f6604846b300b84f62f18fe6) (ReplayFast.packedGroup 6 0x3499399075ccbe12385ea1518d9a4838dca1fd93a653a8ad609241c73528a5e35941c334888bd03dd06a78f888d025c09603d41bb0a2999d06acd2246641a751c8d1a577414f346814d068c1d227b82ad066cd26465417b3498179065cc4a17791ed064c96e0aa8af639640cb1ec80c9063cb662e4418b1ba8fc1026c30602641874cf96aa1d6417b34895d5055cd26576414f3489591051c33654d41236128ec5032c91a04f81b9031c7ea2498d8d02ec5c608e816215d9e2a21040af29c888d029df063bf8c91027c53203a8b6a389822d015c056079407b1979ed6098407748785d64a4404b0129ac20669a2d012c18a0699b8100bc04a01d802e02e947e03e402f01d802e01e804a029809e2eb8bc611c9e7225a897e28a8b263ca817d027c0a6027804a01d85064ca81f201440a7027807600b807a7dc804a14180ae2f184722be932a29680a619e908a1a280c617f867a1678fbe4108c7651087b250840c71538d72167940610587b245040af027807601e804a14180ae0a3889902bc04a01d8506277409f012807601e802e0f18ea101ec04a01d809e0708079027c04a01d932a151860201280760319f8a02e946a2f6932a0328b661438d0605f83260a887ce1f49fae7e982e27a881c6027905202b9411032c0c601d804a00b8afe2568ea20a840c7031804a01d80ba4ca946a014808e1538325031c04a01d9f8a02e802e79c932a51a8a2604880ca226930e15a844a03199a9032c54e3248c9e3398cea6688171031c0de05340c32468edd02bc0ae0ae81a26ca40af0ae868641f409f67a99aa66599f267399e226d83ed01ecb4e0a8407701d804a031802e3f9807a02b808201484720278db203040c7012807628f8a2202b946a01e802e02083422df8b060da844a0469b8e7669d92711842e0c69d8617d9d75020ca3e28980ae51a826e1538a7501ec04a01d80ae00b807a36c8fe60208afe02780c32968fb217e8d0a1984083012807601e8db235b80ae51a826e13e802e3f984760ef8082226930e05e842a0c685fe3d84083153821101ec04a01d80ae00b807a28f946a28880822bf8a3e25a849202b82a2027c62e03e4083048889a102930e046809e0f8407b012807602b802e28f84fa09b946a2618a2228a8212070850e140810a2b080fa22d82a20d88082529924238686be2bf8e3501dc02e01e80760308b060148bc60a740c301e80760638b0501dc0c601e804a00b80760308bc60a780c904ac96a06a40cb7e988362f0847229680ca046820233440cb06181ea15382cd030c076031807a00b84760ef83c602384ae0228b9605e83160b64077031807a012802e0638d6e0a09fa620d836a2a7811a09c830e28689d651a89c63848076195802a03088020d88c8207f40c701e804a00b8a22032931e04a8bae0318649032c04a288802e2a4815601281d601e802e0328ba62ea814615383267e941572eb8b5104dc246168412b2a48b522c18baa051407b00b8156012812a2f18afe2eb8bc2296807a0a790420658a827908192061412b00b81562bf8a5a2b58aee01e804a063812a4108196110836a6e39d9a04d8309055c07a012802e103856a031c18e11d85fe22683c6167407b00b807a2bf804a0a0892e2b58afa0318bc22eb8bc6055829e17f8cae35b859e3c6824245191421de878645240c700b807a01280c651a89dd031cafe005802a0ca94a60a8407b012802e2778a1a275946a2718a6a0058036031985a15388b601e9e7e2b88ae60cf94550a3c5fe16742433988e9635242130a08e623a58a7507cc54e167808d07ac67a3bd817a061837e0c79b7e2e588da09b850e19841ab25f8b25064c5460b3417b05e9c8d01ec2822868a6a22d8079061c42a3d8832e0c68b960bd8fb205edb5e1079c25055cd42277409f0c3826e1438b460279b8e0c49ba9053c6364b441370868cd104aca22075868e4fc41076df837e6d740cb012802e2a48565029c14e63d409f0278ed2766409f10183fe777408b05e86b901ec9aa219404b012802e01e8a9202780ca04a9e7e02280a60418c522d4408b00b807a012809e0229e7e07c81a904ac0ca022809e319804a01e802e79f846202382a24c28b5e0d98b122d68762061876a04a813622d847d04dd41e50e940a5cc861e08440cb012813602780ca06a412b04a8ba22e69d9104dc0ca022809e012802e11881f227b807e3c283c20a389de12b412b7638b9e77c408b01e804a00b8a920228b522d6866e1d880ca027812a055813606a4157042969a22d80821af408b00b807a2a4804a02780ca04a867e05583be17e8089055c04a11d414f665837e652412b27b83c62778b19032c02e79f8079027c02e01e931e012889a027846227b81f201f8f0a0f0969a01286ad027c89a4c784760f1867d012c14e00b807a2eb80ca5a98b02012812a2bd8baa2e9809d053c0ca00b807a2eb8ba62bf8b7e11881f201f969a012409f2a48552324817e3049f6624a89a5012c02e032814e)))) (q (q (q (ReplayFast.packedGroup 6 0xd7823a36f8dc636181960238f9a03781be06c8d1658b965e1bf80c5065c1da0568d1a07c808a081968e0d78dc63618dbe78e882612b816200b8cd63378d1659788965eb8782065420f24e812201884ae084808a22d837e3be808e3e68c1203781be1e08b0e43285fa5a940af16b80ae46d41f334681da00b8cd601881f211c8d720e582964a292664a6823a522807a2098dbe4ad92c278e881222392a907ccd1a06341db00b8cce3378062027829a34691f654e95ce4b5816208e85ce5228dc63738e8e36181da580826a59d8472197964a20481f1076c09e34691f6018953a0a695ce5228dc63618dce00b823a05892d63338cde014847207681f358c8b7e037844a06f81b21bf88d65d3836a5a741db24e8b023a281f60dd41c714595fe1ea962d065cf9a405943d059c91a4ac415b018812217a90ca01881da04885ea09194ea2e3920e37282120878a560d2409f319809e0d88062319809e0a68d2247e92da574953e058865a511409f3198d2e3e48d2e0188c660a68b0651c83420588c1a1968b7d018c062027958a467934a004957249e976a2348eb206094c653f409f0188262346809d030ccd600b409f464934204894f6179816249c98363718d86345919611c94ea17b809e55980c24f9844a40540c3413904a1e087aa0719559027c4722c088121e4886e55d81de0599559018c0c201893924b682c2511406308580c209882a604894ea170847220985ee018809e056932e4e082be4bf415b056952e3799435056ccaa056941a4f58ff23fd86de36f8dce00b8cd678e8f3e223819650181f250a415b22585320378de6308802e40b820e5458daa0c19e3a5478cd622381f2544409f44b8cae45388964608f723dd820a2da809e38c91b626081f20a34063091812253a8472209806224e8b0205687925a9886e0f783d652c84ce0aa84b60d3858e1cd8c923a58bf623e8a463ae42a703082b6085808a12b8de6023428f460891e47542170308262085910e48688264b0926632a81223e98f9e11c86de00b8cd636f8dce78e8f3e06592b620481f2248421706380c30858d1a03082620d99136079802e16f8e5e356828e4dc8b364c0428f209938624584722d9913604883661be8b020b2886e0ab9301085cd1a48880c309880c208588a2346828e17b88aa0f3428f346821603087520a3951a2cd9fad0a3c8a20a3863e0b84217098882634682161d482a5030c262209812232b89160f48d1a463808a11c88aa17b87527e98f8a3e180c22da81c638c878218843d334691150f3c01212b863e0f0cd2658f4217085823a4a542af08285320ab80de04293124d599da2c0935d085d222445926e17682164b382a65f888524af87c620492e10efd1360ef85ae46b42a74b392b24889116343926d098c3c209895864e392d60a991f5098c3c22c18d9e22882610f0cd222c18c3e09283ce37083c231e43cf0828dae4fb8b7d0f0c6de0d042a70d08de62df426305381c2004826218f82a50d7c5ae0d782650a7cfc616b422f08b911e177829d0efd1ae173918d0e9c44a66c429b0a6839704890110dfcc5222d92590dad47e5a6435f54191a6058934d0c4cd160c442b7345938908bc5e20a7412308b82b624f948e2bf8cf232e847204884c639642cf24689161fb422f154822d07ac1ea230422f08b88c207a822f226856a048830a0b382b614b835e4b585d60819ee20378a32370966236b822e2218c350d7c56a048830a0b3823a0d782d90b3c2ce14b889a0aec36a34992de0ae96390dacd3618d82ba11b42cf0ad8b1217f82cd0c2c17a0c295c90adc5520ad8b7d0bcc1a60bc42b715482b50c1c2061e3983e5c18da620c822d0adc52e0ad83064e792064b9967e08180120ab96410c1c2b604883060d8c1c24e4430734895d247e83064b6433f3d08e4e16f42b734483d23678b060cf85460ad83410cfc012151833d0d7c54655383290cfcbe20538b36098432b08193ee788825d0c9cd224a4431334695c90c3d1f64b5966251095ce4e385c628c430b34795cd0c1dee208196190bdccda68842f351c95cd048c5f60bc812232f82462d542f339d81210b6c6361ac42cf33c84c60f742bf2258ded063c18e4b4426f2258815048c5f6151826e15489ba15485fe0af826e04883420b082b72c18d123799585048d32e44b934237b844a0ad85de221984e04842c354f958a37991f90afc26e1548c3d030d19e47480c247042bb08182ad09bc26e15381c234682ba09b854e14b87520818b062df82ae34896410aec26e1538be109bc52e346826e0ae934a4fa82061d4957246782af24682ad0aec26e34682ba4ce93022da8e321228e6a44d42bb1548b060d0828e2df426f346927a3469222346852e49b923e09b91150abc7b23af429f45c85e6448429b11c8051092c24a561428f22882731b79e22308426f31284fd098cd1a590424b3449589084cd3e257420313884da12d882907fc3a676341f31f481c507acd223499395079cd1a) (ReplayFast.packedGroup 6 0x12484ce00b8f0a00687265cb96aa2969e7a0548c2612e80c60ae856215682b60aa82be6aa9ab20c88d2248e42bf01882a613387262968c2603186363488afa4a742b733285fa00282b66ae42bb0c9928901dc07634888690addd5e0b68afa2f18bc21b18c46758429b0188a5a0b68bc62f086c60ad81b60cd829a6ae40c701882a627d8492133802e3c2801a1c9972e5aa804e0058c2612e815279e8cca29682ae17e800a0ae838603182266c19b0a6bf855e18181ca16d8e4a047817268d40c70188a5a0e19a4e6949a5a15880c60af9a5d0aec0625aa8a5a0ab82ba0899bda6f8855a0319be60afc32e4bc42bb01896aa74d9d32749855a031830a74e8bc61a181721b1804a468400b0188a5a0ae8386664992e663999a13a855a00242bb63b98e663c98de63e856213a800b00285b50abc2ae0aac2aa0e7836e63942af0ae839e0e182ad0aecb720db9ab20899a450add10648a80e649f42af74482266f542ab63a838666242a70188cf227b86ca3c2409f252809e51784220dc9bde2029d45031cbc20c2409f02780c6300429b1569aad0a4c01e1d38ced090cbe230f402700982410a3c0263c3426b00986ed098c026374424b009852508ac026674421f0098f6d085c0260b742130098a49083c0263c441f700997d507cc02667e41eb0099ead076c0263bb41d300986d1071c02626941bf25e9781068c3b671b9c160bf995d065c3ae06599da0b99981065c3160ba9cdd064c1920eb99060c59b11064d8e269882fe69b418f0c09a61059c31a0bb9a99056c15a0c68d45056dc0a0c09c5d053c14e09241570eb83b669b40f303c8d1a055414b5a492d9040dc3e0ea9acd03cc31257440db583818d011ccbe1d340430ea9c35009c1020098042346814a43e4043009810205290d900dc546129402703c8212009804601080360188d7a0368616184892a34f877e2ea8bba0dd41030408166018860e009861626489763c2815a2c98b1a24e8bc61ca4103018899201081020d68375040c1660188992010897600d8b2605c8101059c04601880f226691761548c2605984a60684167018802625d852a17e8f0a03c80420618a59056c992010835a0f6412376a9c620de9d31040c0da25787ce04040cf0339a260ed9b65033c3ae0ea9a3d031c36e691880a6af409f0e783866f5880a746407b6999ab20c69ac5018c0c60188eca0318062048893e309992601e809e17e852901ec12201880c630998660d98cca00b85be3948e3a79d91762c2882639f9e627a28c66180815a13999b621788b6232847a12d851201e810a67293a2033853e0a49c65056c0620488602031893e64985ed01ec07a1eb91b61e991f1031c062071856a0d98062332802e16f8e5237c97a206480c604881ea0b683ca081815a139868e4c38212058818260d8dc236b816617e889a43280de06f822a0778725059c0c6018815a06082124c3868e13982da07a856a0d98cca00b85be3948df224f81925a981be3a18cf233e819630c99fa13389fe7d0816506fcb1278589fe05941834c381ea21a85ce05e416705898363718d86382818259d96322ce844e1ed843a06f80de7f9415b01897a206480c605682da07a856a2268532059830d064c19201881c721d893e11c8afe41b8195066c162400419306481e9027c09e33c41930318d220b6856a5a38192226419703180625408cf9031c06242080c601887665af82da0f2856a4c3815a37b8899031c06242082da15a930e03181e9064c32a08e889d060c17a2288d2630a846d059c0120ae415b0669585031c20622693ee36980a706094c5027c3c6023cf06074407b36281c5018c062048809e01e808e4e791364ce922220980c611c8d7207d9372029930204287f23f283a5031c07a02381e64e4408f01e809e01881220238472346938e44b8d724d6921a038932e07d936a209938202992fe042861e0e9408f01e8d1a0ad407b02780620d9802e01e808e2d984720e580c635c81f6056833e34e415b056816606481823ac882623482ce3b595e9064c2065319ee2543416722883be47091d206087a22469f01056c2964a5926e4a8816608e8455031d67e481954a36781a600488a230a9641023c07a031819247e953e59e81624b6815a574823a173948a09a8dc65818d86083808e58d80de1ed9f61064c0c601e960e228815a02284ae00483c23498c2a57640c701e809e5a0967d01ec122018802e3378cda3338cd60768d1a07c8206065847235c94ea0e585c20d78dbe3719e3a361821607d8826064821e08e8fd601e9516544888e54b407b058807a78e80c622387aa6099435031de3a57c940622580c6112880e1c081b101ec16242690961fb95e203180e201e86d6585810a0b8844a06f99be67087822b78c123d1421f56a959622395b907dc4720e58d7224e8b020dd83de07d86a9085d1b6229882632b880e09b888e18681de4719f422c08ecd065c1f20818d1a076802e333808a12b8162209815a5a38312)) (q (ReplayFast.packedGroup 6 0x2c183420129919010c3860ea89ee27a804101ac02e018838600083aa17e85fe091832604d94b620e81ea23c96ce0038bae2f1833e0f480431029c2e0408042422806a0d3415b17e8062279815a091832620e81dd056c06217e89e60b0802e0e185fe08f8bc20208fe600283d209784ba04a80160b5851a4c5818d020c06208f83860ea85fa17f83e270a80420f392f2066815a042835202093ae0df9b59063c18e6f89d326669d2a1218d9201544272ca83720e79d45054c1520a843f70fd9a91108cb2a0db9abd0fdda960db9a9d017dac66399abe012805d0c4c3120fd9ae1107c6626ae837a69d441b17f82a1103c44641c43c35bd83925b743830e083c20ea840b2088c6e31d9ca50efc3be01844071018f8e0ea839e71044076b69b020e49a6d100dd8e0ea9c4d0ffc25e018410304083860de9a890fed44616a93f50fdc39e0db9ab90fcc32e10d43974ce85aa4c9419b066831a0de83e1066c19a0e183960cb98e1066c3e20cb993d05ac19a4cb816a4dd43970e59b010fbdc9a6d083aa77643630d88bfe44d43eb0558d5e0c6832e638859e0ed995d063dce20e19cad02ec72202e941a1ed914d059c00a268415b05681660ea83860f883026ff41670e58166063410704183d50f4c9ee021825d055c1563ed404319e80420e183d10f8dc226ac83aa74b43df627972a0ea97b50f5da2e689837a68e43d30de9a810f3c0620ea83863b843c70a9858a0ad43c30f09b5231b9b0d0f0cc6a52043bf3388c6a7c643bb0c396890ecdb326a283926bd43a76ac9ada0db9b01055c1566c483aa71b43976ac837a69b43833cb9db631a9dc10adc2a60ad850a08c42770648275010c0426b141a32a78229033c0ce0ec419739d972e12f8f21064c19206581a1011c93e0118cf907cdb7a42a9b59026c97e26381f1017c05e026418b0628061086c21a018422b0618061028cc2633c895206e80a102fc0be01841f308a81f233e437f3da91da44c816e462436b23985a50bbcea60da994e67f82ee65d436b109841a6594367485879648443633cc8cb50d7c9ce1cb872a0c5890a295433b0e0833a70883ae74f433b0de838a71b42f70ce8cd60bd426f0a9826e19c435b64a990a202991d07dc6e22bc81f50d5db4a0e89ae90d4d6ca05f86f23778ca50d3c70a28d434b1c78f010cfcdfe27a81dd0cac88a5b88b790c9ccbe04d431727b825e3d243137619b1e0dc9d41026c9b61a18099080c8b230b8201011c366011430f0d9897106fc36606f42030d98201018c062296412b0d981290bec3660be40b70d980b5086c36608643070d98cd102fc36602f418b0d98189043c36604342eb0d98f510b9c36652942e30d98e290b7c36625942db0d984010b3c36640242cb0d996a9003c36600342c30d98abd0afc36612442b70d9874d0a9c366182401f0d9801d0a6c3665ad42930d984b109ec366491426f0d98d01044c36604442670ee8a59097c3663c2423f0d9847508cc3660d441eb0d98b21077c3662c941870d98359051c3662c640c717a8dc902ec0c601480ba46580c659e806229690d200b85aa08595c902ed38a031967a54d806229691f202e95ca355965e24985da05892d2082826636f9e3a091844600b8cda335826e077825624e962e2c8813e6bc85fa6d040d30189176277855207a840250c40c703180d20518232061802d08cc0d224f80c601882322019ee62594233018893e0348e560a441870318062296875a2a78b1e40389e66bb8ce231a863a59d41477cd9075034c062296812e5728146034415312e84b6027412f0918e765cb84be2cc40d30188a5a002933e17f80c6018800a0f6840250f8a5a43492d202896760fc853a01e802e0ea9c21028ce6230981f202840c74e280c657292d25e8965e034852e151943e46585c628c91f1034d2d24e2820603195ca08e809224d8062296860217091f20978dc638295362598336111816208c9b762cb947e05f97da57f8ec20389989031d2d202489360188a5a32f992609196be59d938a46591f20d1853654d8446058983a6e2851e05f4093018847500dc24608f803501dc00a0188a5a1d680760249042226813e2be941a3489421024c062296802e0ea800a0e797961d6933e2a785b260b835a086803a04b8132031893e02440c717d982d01dc062296800a4cf875a2a78076086978501dc00a01d80d21d188720188a5a00280c5034c00a0188a5a334933d031cac20d1818501dc9c60188a5a00b83aa002839e700933e1d68a9e01d83460d540770188a5a00b83aa0e7800a4cf875a2a79c420d682fe00a801a03e9941002c0620a989f63c2801a1248c2612e84ce0549e7a3328a5a1c9972e5aa802e03180d204e85fa002829a0e180760ad413b04e9ad60db9aad04ec39e0e19d0d034c0620a98c2613389f63c2972e03182ba124802e00687265aa804e12e815279e8a5a09e856215682b60aa82be3e8923644380d21149d126f59aaa01581ca04e8f250afc0620a989f6) (ReplayFast.packedGroup 6 0xd9407b656831a01e40e72be800d034dbf26779de27769dd24a19b1d02bc4be79a403b00e8661028c4026ba409b1098421025c3d2273893a095835e2f18ecd01bc0de01b408f63e83b668040830fb80820ed83ae69d408335a9c7901fc01a097407b0c0832e64e406b01a81160e783aa5e5406f4a880e648f405701b8552015806e002917649780a200d40732aa8bd1015c06e154807a01c805601dc5fa212405701b808a0a588367e9807a00b8072018807e14c805635c90ca0428bde01d80ea68083ae653407f055806101ec07201e9fa60a5806218083762ae827a14c85ea015407b01b883609f80760a580727e9806217e9a0a09e9e420858696015407708b85d2179821644940730a5808a018800e2bc893a01c811a0af83d200b835e2f182ad01cc00e24e806e20d80627e984420a5808a019807214c805635c810a2f780ea01d994217e8bc22eb9c96342996101dc31a01d85fa2f08bae7258d0a6874077018860232696a20f1407301b802e003808a01880760ea840602288362f08bc62eb8f1a3ca80722cf9b1501ddc4217e8bae7188d0a71c40734778d1a475406f2c1856a01b912e01b910e01d919201691a6172807a475820a47d8c4201c918101ec05a4698ef23dc893e026824a5e88cae15c8b4a471800e33c8cfa2fe890644b8dde02b4077018805a01b91a63dc893e47d8c42443854644b82de460886a081807247585720039042002853a0ce407308e90fe05b979d01bc05a0188d2244491aa2288cb25e88cae245806e06a854644c9f8e175823a684833636f8e4678e857a11e800a387406f348805a46a97a232b8cb24448f7e312820a172806e15c91da24587ea228913208e9a12214829e1d08dc101bc05a46a97a232b8f7e24f800e4738cf233e8bfa24180f644c91be08e826a0ca91d9016c74a301800d015d192346919d000c90223f88de17e82564ef88de240825601883d209e8002015989e0e39709015c38a0e19729012c002012970a0db96f5012c3860dc9841010c01e0a8403b0129c2a0ea841d00dc062007823e0a8400f018804200d800e07a8806016400f00d85fa00d8062010801e01b82e600682460a980562f18a9e0039f722b0802e01c80763a786c6065802a00e82222eb8bc61dd800e04a830e07786762798e62138838222e8c62094837e2518142244973a0ea96d101dc0420188d56007407301b8062010801e0b9802a075812a0b58f1d01bc5fe00dc0420a1806201c893e00d81a200a801a07684ce016ce76007403701080622a7807200d893e0168e2e279860239d821a023406b0f08115016c07200d80a2010803601c81a204c8126018802e2bb8a9e16e806a093840624f8cca0a1807a1558e5632f881a0838ca279785b63948d6201b9f1a31d8ac201d968619983f25b496de5c6805a34c8686025406f01e855600d8072018802e332893e0108602068813216e881a2a7806a09385b63948df22bb8286083857e101810e28680765b983b25bd806e5bf403700d807224f807a1328e5501ec042007806101cc07a01880560108a9e07789e633889d6030807101ec1a20104037018805616e80422a785f600b806a0c381de27589e627a83be33884de33580365b0807a0e783aa7129bce202855259c407b00b8cd601889d21548546493814d01cc1262b082fa21c915a50993e24c0813e103406b5b3893e5cb825624082cd015c0422a7806227b800a077404301082a201a84c601082a201a806213384ba00b813a01c807a6919aaa27b83a60af82aa0ab80560c892363548d22390854101ec04201d806a01082a201884ce00b84c627b807e01e829604f8d1a4aa407f018807e0a8407b445813e4ac407301880720db802d01cc07a01082a201a84ba6b5806201082a201a84ce01e9a4a6b789ee07284c60e980d204a808230b89fa2ca860601c82be0aa8b720158bb236482fe04783f679c9a31034c04200282a1020c2a2131856213389ee0ee8d560ae807f0af82ad01ec0620e1802d01ac06201082a20f480420a880624a089fa252809e1fb8cae04f806a17d8312002802e1518cd6494406b01080620a889ee097806201082a24a089fa0278cae1fb813e252804e01f806a2dc8b2a69298ea07b923227280e618a8da101ac06211492320ab802d017c3d60ea9b59012c6620e1841d010c06217f85fa00b8042012812a07a8bae0178082107405f2f18bc22eb8b6627b8fe627383d209786c65b3801651f81360b5806a0179a9101ac06a21a855e4c5851a12e8c92069406b6d198fa6a8841206d404b010802e17e85fe01a8ad6012406b17e8326010802e17f8062002841e21a806a157807a2eb8083342810101ece2e398817901ac062003807a4bc404b01881ea002841e04b82da0a6896e0348a660c2889a1578079010c02e01883860ea85fa17f815a01a804224f8cf632e800e324800a70a81822eb8081010c15a01a85fe00b80620e185fa07a8bae2f08bc63d580420208fe6097947e))) (q (q (ReplayFast.packedGroup 6 0x25f82d62aa81a20a4800a00b817204584ae20d9fae2978452489810d01cc04a000807601f80720c5801a068407f05985520188c9227d825e062893a25540770128002154806201d860217a827901dc06201280960008552003807202783061d54073154806201c8c9201d89f601f409f0038096000806227388ce02e8129025c002154806203b82bd021c0e2040404b018804a00383d20259f41012c002002837617e801200e8595000c04a00482460009fbe021408b59f87524e740870188012027804a021825e02889ce1b683ca0028089028c06203182fa3c7409f01889ce01286da0f2801200285ea022cb7e2c18342053812609c8241000c01209480027d385f6136404b004824600284ba13384c609580363559f420da8c3a0038049021c08600084d9012c062000800a1808aba170821a012407708a837501bc3623468169012cb0600b83760cc8342049814e11181622438dc6382843213b9ad60ed9d71000c01212e8e76004849a12384aa000806e00b807600e84ba12d847a15580620918d5609585b60f2893a3948e4a27e8dba012808a0279b126c69b0a26f880a3028d22599409f0ed809e77287ed027c3b604f9dca32b408b6fb83b6694404b01280d101bc062180806e0dd404b018843e051976a348964243d90ee48192e65f380ca04180d60898eb605782360734003004800200384aa12d848e1268062180806e1608586012839a0d2871a06b400317e80120268142000407712e84aa004848e1268076050808a027809a000c246000409f00b8cd6336808a004849a12384aa12e807600e80627739b56783838675a9e4274284f2053409b27b8a9e02840970918011000c9ee00394b6000806216882ea2418bc62738729022c012126848e12a84ba17e8077018860201b80c2252403b12e84aa12d8062324829208089ce00e803e12d84aa0188292273823e00e403f3248bc2001403b00b8012123849a018860201b837605482ae0aa800e00e92c100dc5fa7d3401f07880360034013007807600f808a0268fe600b800e018809617e8166004814a0fe80de03c85aa4e485d6666838663e401300481e5022c01e01d803e018809a0038096022409b01d80be003403f007800a00f404f48d8056004920900fc07600789ee00386fa018802e02c860212a84c613083fe273803e01382ca026813a252809e2f98cd63ab40b301d801e00b89ee003806217d83d20af803e0b282ae0aa814a00ec0562f880da00480fe3f7401f00e82a2018801e01d403b01d80620078039008c06200c897a2628282008899626781be3ee8ffe2eb8bc203e8f86457807a03785f20bb403b00b807600380b201885fa17f812e04c85aa4e485d600e41330038062418802e0fe80f20bc8ada2f0802621a810a048dc96048412f3468076003812e004805504bc5fa00b807600380b2018935204d8039041c8d204f8e6501dc10601d812e04c41474e7922214e930104cc02e018813204d814634685e64d44147346950d04dc5d2175839504cda0a09e808104bc5fa018837609e8849043c10e66f412b04a812e07f9b2504bc3b60d5412b00b9da20e79b49041c0620418cf237e8725041c04601840770418076018812a17e8107018810609e886a6824107018886a02040d356292da14d967d02fc06224d82de02c40b73528a5e22d82c61f4821e27c8c9102cc00a00dc2a20f68afa00d8cbe02a405f0f581060e1805d02ac5fa04d40a30b8826501ac0a253540671808552014800e0108af218084c20198546154978a79a81fa338806a074802e2c18126090814e2df8cd60048452037967e0ef85e202a99ad010c9e613382a216e806a2a7808e077804206280b2133808e0a88a9e279893a0774043133804102cc58a1328601028c0a20e4839e69f408f13382a216e8cea01a80b501bc57e3ea80b100ac84a01b83da00a83e600b808e09482b500ac84a0f682a60f9802a17f825200b84d61648912023c3de0eb83b65b7406f17f84e100ac8ea24082460ad4007324802a0018a522f28f360dd825e02184da15f812d00ac02a2948bb60dd884a2aa82e100ac00617e8bd5001c1ba2978a46294802a1808bb62f282d2051829209789ce02182021cb812e074806e00184164bb805604f9b3a6d087066cf400733c80060bd942645687aa504406f05189ce1cb808601b813203480be0bf808d02fdcfe0ed9aa101bc14627380860068cf200b824616880be09b822e0558362494806e0d641570bd8cd633681b60679bc9051c0824bb810a09d402b2948c5605183da21f8862148946a123802a08c41470978086136848e04b41336c19daa0ed9dc504bc9e2097801604a946a097801a08c85fa2188e8104ac27a0dd407b01e995a04a8d4e651412b0c7881d049c1c231e407301c8375047ca9e051411b098800d045c11618c82b20ed84a1045c66a096410f0e883b663a41033f7875250140f7453875244640eb03d80de03a91b61d4912903dc0563f38012) (ReplayFast.packedGroup 4 0x2df834209d83ea05885060334017004874a002c012003806224e8246095800a32f8e7601085fa02b400b0048246003893a09580060008062002805213580160108bea17e9e69005caf23aa400b001805200b828a0058a9e018801215f8602044843e091800e24e80060008bc607d81860028b7e2c182422b083aa037806e6434017001801200080620a880aa2418cc20148b060468bc67d9806e05f805d002cb7e0498b060d0824205880de08181b20298d81001c01200080620028006007804639d808e5cb4007002800600080620a8884a398811d002c092001c00600486020008062002857e13484d60108849002c0020a84007001800e2b68bc62f0800a03f806200f8c2e00480160858e620a38bae30481c6216932a0c1802e3c68f2a039801a004800201885fa048822e01b81f2521837a03a990d006c0124bb845e17e80f601380866464017001800e2b68bc62f0800a03980020a08286008807a05d400b3c6810a22d80261af80327ad4007004874a01880020f6802e0a182160c185fa02092ee08b81922b0810a5b280b601b80cd000c0620028002154804a005801200e809a00680061338035006c092005c06201c89e209780160128002006822a)) (q (ReplayFast.packedGroup 2 0x58012016824617d85fe0028286018884a0038a9e24e82560108ce23358056006808a04983be1d48bbe01a81f6593879658182121278065006c5520014017001855200180120d18051002c002106800700280020f680020028012018802a00580060068d562b08c3a061401b2c18126) (ReplayFast.packedGroup 0 0x2001802e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z147:=zu 3 0 [2,7,19] (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z154:=zu 3 0 [1,7,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z250:=zu 5 0 [4,7,21] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z302:=zu 6 0 [7,4,14] (by decide)
  have Z305:=zu 6 0 [7,2,14] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z374:=zl 7 0 [6,5,3,15,23] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z698:=zu 13 1 [12,15,9] (by decide)
  have Z710:=zu 13 1 [15,9,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1169:=zl 22 0 [23,20,18,30,6] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1452:=zu 27 1 [25,31,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1474:=zu 28 0 [29,20,12] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1542:=zl 29 0 [28,31,25,13,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1657:=zu 31 1 [30,27,15] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1668:=zu 31 1 [27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1746:=zu 33 0 [35,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1947:=zu 37 0 [36,39,5] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z1997:=zu 38 0 [39,36,34] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2008:=zu 38 0 [36,34,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2174:=zu 41 0 [45,57,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2365:=zu 45 1 [44,61,13] (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2758:=zl 53 0 [52,55,61,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2794:=zu 54 0 [55,50,22] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3162:=zu 61 0 [60,63,29] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3174:=zu 61 0 [63,45,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3201:=zu 61 1 [57,53,45] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3216:=zu 62 0 [63,58,54] (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3265:=zu 63 0 [62,61,59] (by decide)
  have Z3266:=zu 63 0 [62,61,55] (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3269:=zu 63 0 [62,59,55] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3275:=zu 63 0 [61,59,55] (by decide)
  have Z3276:=zu 63 0 [61,59,47] (by decide)
  have Z3278:=zu 63 0 [61,55,47] (by decide)
  have Z3281:=zu 63 0 [59,55,47] (by decide)
  have Z3290:=zl 63 0 [61,59,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3376:=zb 5 3 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3380:=zb 5 5 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3403:=zb 8 1 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3415:=zb 9 2 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3420:=zb 9 5 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3436:=zb 11 3 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3522:=zb 20 3 (by decide)
  have Z3540:=zb 22 3 (by decide)
  have Z3545:=zb 23 0 (by decide)
  intro h16 h63 h64 h70 h72 h78 h80 h84 h87 h90 h94 h96 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u79 := (R u96 (R u80 (R u78 (zu 15 1 [14,13,31] (by decide)) 78) 80) 96)
  have u76 := (R u96 (R u80 (R u78 (zu 15 1 [13,11,31] (by decide)) 78) 80) 96)
  have u112 := (R u96 (R u80 (R u78 (zu 15 1 [13,31,47] (by decide)) 78) 80) 96)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u32 := (R u96 (m.sepC 31 (by decide)) 96)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u47 := (R u63 (R u45 (R u43 (zu 46 0 [44,42,62] (by decide)) 43) 45) 63)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s25155 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(R (zp true [19,61] [32] 0 1 (by decide)) u84 84),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z1157,(R (zp true [19,35,37] [] 0 0 (by decide)) u84 84),Z1157,Z1157⟩,⟨Z2155,(zp false [20,27] [46] 0 1 (by decide)),Z2155,Z2155⟩,⟨(R Z2970 u26 26),(zp false [17,18,23] [] 0 0 (by decide)),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R (R (R (zp true [7,11,22] [] 0 0 (by decide)) u72 72) u76 76) u87 87),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1388,(R (zp true [22,28,38] [] 0 0 (by decide)) u87 87),Z1388,Z1388⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [3,5,39] [] 0 0 (by decide)) u70 70),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨(R (R Z3210 u94 94) u128 128),(zp false [18,51,54] [] 0 0 (by decide)),(R (R Z3210 u94 94) u128 128),(R (R Z3210 u94 94) u128 128)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (zp true [7,55,61] [] 0 0 (by decide)) u72 72),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R (R u96 (R Z1673 u94 94) 96) u128 128),(R (zp true [35,47,59] [] 0 0 (by decide)) u112 112),(R (R u96 (R Z1673 u94 94) 96) u128 128),(R (R u96 (R Z1673 u94 94) 96) u128 128)⟩,⟨bk49.2.1.2.1.2.1,(zp false [3,30,53] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3521,(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),Z3521,Z3521⟩⟩,⟨⟨Z998,(R (R (zp true [14,19,61] [] 0 0 (by decide)) u79 79) u84 84),Z998,Z998⟩,⟨Z1950,(R (zp false [5,24] [46] 0 1 (by decide)) u70 70),Z1950,Z1950⟩,⟨Z2776,(R (R (zp false [5,27,29] [] 0 0 (by decide)) u70 70) u94 94),Z2776,Z2776⟩,(m.conC 9 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(R (zp true [22,61] [32] 0 1 (by decide)) u87 87),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z1202,(R (R (zp true [19,47,59] [] 0 0 (by decide)) u84 84) u112 112),Z1202,Z1202⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨(R u63 bk43.2.2.2.2.1.2 63),(zp false [17,23,27] [] 0 0 (by decide)),(R u63 bk43.2.2.2.2.1.2 63),(R u63 bk43.2.2.2.2.1.2 63)⟩⟩,⟨⟨(R Z268 u14 14),(R (R (zp true [7,19,35] [] 0 0 (by decide)) u72 72) u84 84),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R (R Z1439 u26 26) u32 32),(R (zp true [22,55,59] [] 0 0 (by decide)) u87 87),(R (R Z1439 u26 26) u32 32),(R (R Z1439 u26 26) u32 32)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [3,17,23] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3318,(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),Z3318,Z3318⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R (zp true [11,21,22] [] 0 0 (by decide)) u76 76) u87 87),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1774,(zp true [37,59,61] [] 0 0 (by decide)),Z1774,Z1774⟩,⟨Z2652,(R (zp false [5,6,54] [] 0 0 (by decide)) u70 70),Z2652,Z2652⟩,(zb 27 4 (by decide))⟩,⟨⟨Z1065,(R (R (zp true [14,26,47] [] 0 0 (by decide)) u79 79) u112 112),Z1065,Z1065⟩,⟨Z1997,(zp false [6,18] [46] 0 1 (by decide)),Z1997,Z1997⟩,⟨Z2810,(R (zp false [5,30,53] [] 0 0 (by decide)) u70 70),Z2810,Z2810⟩,(zb 63 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zp true [35,61] [16] 1 0 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R Z1276 u26 26),(R (zp true [21,28,47] [] 0 0 (by decide)) u112 112),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u107 Z2241 107),(zp false [27,53] [46] 0 1 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3092,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),Z3092,Z3092⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R (zp true [7,22,47] [] 0 0 (by decide)) u72 72) u87 87) u112 112),(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨Z1504,(R (zp true [26,47,55] [] 0 0 (by decide)) u112 112),Z1504,Z1504⟩,⟨bk113.1.1.2.2.1,(zp false [3,18,53] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3392,(zp false [23,27,53] [] 0 0 (by decide)),Z3392,Z3392⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [11,28,38] [] 0 0 (by decide)) u76 76),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1850,(zp true [55,59,61] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [5,17,51] [] 0 0 (by decide)) u70 70),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,(zb 36 5 (by decide))⟩,⟨⟨Z1102,(R (R (zp true [14,41,47] [] 0 0 (by decide)) u79 79) u112 112),Z1102,Z1102⟩,⟨Z2049,(zp false [9,27] [46] 0 1 (by decide)),Z2049,Z2049⟩,⟨(R u64 Z2848 64),(zp false [6,20,39] [] 0 0 (by decide)),(R u64 Z2848 64),(R u64 Z2848 64)⟩,(R (zp true [7,59] [32] 0 1 (by decide)) u72 72)⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zp true [41,55] [16] 1 0 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R u90 Z1347 90),(zp true [21,38,61] [] 0 0 (by decide)),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨bk45.1.2.2.2.1,(zp false [33,39] [46] 0 1 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨bk109.2.2.1.2.2.1,(zp false [18,23,51] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨(R Z379 u16 16),(R (zp true [7,35,61] [] 0 0 (by decide)) u72 72),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1572,(zp true [28,41,59] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk49.1.2.2.1.2.2,(zp false [3,23,57] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3463,(R (zp false [27,29,57] [] 0 0 (by decide)) u94 94),Z3463,Z3463⟩⟩,⟨⟨Z960,(R (R (zp true [11,41,47] [] 0 0 (by decide)) u76 76) u112 112),Z960,Z960⟩,⟨Z1885,(zp false [3,39] [46] 0 1 (by decide)),Z1885,Z1885⟩,⟨Z2756,(R (zp false [5,20,39] [] 0 0 (by decide)) u70 70),Z2756,Z2756⟩,(m.conC 10 (by decide))⟩,⟨⟨Z1128,(R (R (zp true [19,22,28] [] 0 0 (by decide)) u84 84) u87 87),Z1128,Z1128⟩,⟨Z2068,(zp false [18,20] [40] 1 0 (by decide)),Z2068,Z2068⟩,⟨Z2879,(zp false [6,39,54] [] 0 0 (by decide)),Z2879,Z2879⟩,(R (zp true [14,28] [32] 0 1 (by decide)) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (zp true [21,47] [16] 1 0 (by decide)) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1161,(R (zp true [19,35,61] [] 0 0 (by decide)) u84 84),Z1161,Z1161⟩,⟨Z2177,(zp false [20,30] [46] 0 1 (by decide)),Z2177,Z2177⟩,⟨(R u90 Z2976 90),(zp false [17,18,51] [] 0 0 (by decide)),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z194,(R (R (zp true [7,11,59] [] 0 0 (by decide)) u72 72) u76 76),Z194,Z194⟩,⟨Z1397,(R (R (zp true [22,35,47] [] 0 0 (by decide)) u87 87) u112 112),Z1397,Z1397⟩,⟨(R u109 Z2328 109),(zp false [3,6,20] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 (R u63 Z3265 63) 64),(zp false [20,23,27] [] 0 0 (by decide)),(R u64 (R u63 Z3265 63) 64),(R u64 (R u63 Z3265 63) 64)⟩⟩,⟨⟨bk43.1.1.1.2.1.2,(R (R (zp true [11,14,35] [] 0 0 (by decide)) u76 76) u79 79),bk43.1.1.1.2.1.2,bk43.1.1.1.2.1.2⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [35,59,61] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.2.1.2.2.1,(zp false [3,39,53] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 23 1 (by decide))⟩,⟨⟨Z1002,(R (R (zp true [14,21,47] [] 0 0 (by decide)) u79 79) u112 112),Z1002,Z1002⟩,⟨Z1962,(R (zp false [5,30] [40] 1 0 (by decide)) u70 70),Z1962,Z1962⟩,⟨Z2780,(R (zp false [5,27,53] [] 0 0 (by decide)) u70 70),Z2780,Z2780⟩,(zb 57 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zp true [28,35] [32] 0 1 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z1213,(R (zp true [19,59,61] [] 0 0 (by decide)) u84 84),Z1213,Z1213⟩,⟨bk107.1.2.2.2.2.2,(zp false [23,39] [46] 0 1 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨bk107.2.2.2.1.2.2,(zp false [17,23,51] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨(R Z273 u14 14),(R (R (zp true [7,19,55] [] 0 0 (by decide)) u72 72) u84 84),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u96 (R u90 Z1452 90) 96),(zp true [26,28,55] [] 0 0 (by decide)),(R u96 (R u90 Z1452 90) 96),(R u96 (R u90 Z1452 90) 96)⟩,⟨bk49.1.1.1.2.2.1,(zp false [3,17,33] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,⟨Z3326,(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),Z3326,Z3326⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R (R (zp true [11,21,47] [] 0 0 (by decide)) u76 76) u112 112),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨Z1781,(zp true [38,55,59] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨Z2665,(R (zp false [5,9,27] [] 0 0 (by decide)) u70 70),Z2665,Z2665⟩,(zb 29 2 (by decide))⟩,⟨⟨(R Z1089 u87 87),(R (zp true [14,28,61] [] 0 0 (by decide)) u79 79),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R Z2020 u47 47),(zp false [6,23] [46] 0 1 (by decide)),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R (R Z2835 u87 87) u127 127),(R (zp false [5,51,57] [] 0 0 (by decide)) u70 70),(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩,(R (zp true [7,21] [16] 1 0 (by decide)) u72 72)⟩⟩,⟨⟨⟨Z88,(zp true [37,41] [32] 0 1 (by decide)),Z88,Z88⟩,⟨(R u90 Z1283 90),(zp true [21,35,37] [] 0 0 (by decide)),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨(R Z3100 u128 128),(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z357,(R (R (zp true [7,26,47] [] 0 0 (by decide)) u72 72) u112 112),Z357,Z357⟩,⟨Z1510,(zp true [26,59,61] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨bk113.1.1.2.2.2.2,(zp false [3,20,27] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3412,(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),Z3412,Z3412⟩⟩,⟨⟨(R Z904 u26 26),(R (zp true [11,28,59] [] 0 0 (by decide)) u76 76),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1863,(zp false [3,17] [46] 0 1 (by decide)),Z1863,Z1863⟩,⟨bk113.2.2.1.2.1,(R (zp false [5,18,20] [] 0 0 (by decide)) u70 70),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,(zb 41 0 (by decide))⟩,⟨⟨Z1106,(R (R (zp true [14,47,61] [] 0 0 (by decide)) u79 79) u112 112),Z1106,Z1106⟩,⟨Z2054,(zp false [17,20] [46] 0 1 (by decide)),Z2054,Z2054⟩,⟨(R u64 Z2854 64),(zp false [6,23,53] [] 0 0 (by decide)),(R u64 Z2854 64),(R u64 Z2854 64)⟩,(R (zp true [11,28] [16] 1 0 (by decide)) u76 76)⟩⟩,⟨⟨⟨Z147,(R (zp true [47,55] [16] 1 0 (by decide)) u112 112),Z147,Z147⟩,⟨(R (R u90 Z1354 90) u94 94),(zp true [21,41,61] [] 0 0 (by decide)),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨bk45.2.1.1.2.2.2,(zp false [51,57] [46] 0 1 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨(R u64 Z3169 64),(zp false [18,27,30] [] 0 0 (by decide)),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [7,37,61] [] 0 0 (by decide)) u72 72),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u63 Z1587 63),(R (zp true [28,47,61] [] 0 0 (by decide)) u112 112),(R u63 Z1587 63),(R u63 Z1587 63)⟩,⟨bk49.1.2.1.1.2.2,(zp false [3,27,39] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3488,(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),Z3488,Z3488⟩⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R (R (zp true [11,47,55] [] 0 0 (by decide)) u76 76) u112 112),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1889,(R (zp false [5,6] [40] 1 0 (by decide)) u70 70),Z1889,Z1889⟩,⟨Z2760,(R (zp false [5,20,57] [] 0 0 (by decide)) u70 70),Z2760,Z2760⟩,(zb 51 2 (by decide))⟩,⟨⟨(R Z1144 u70 70),(R (R (zp true [19,22,41] [] 0 0 (by decide)) u84 84) u87 87),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z2081,(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),Z2081,Z2081⟩,⟨(R Z2888 u128 128),(R (zp false [9,18,29] [] 0 0 (by decide)) u94 94),(R Z2888 u128 128),(R Z2888 u128 128)⟩,(R (zp true [14,41] [32] 0 1 (by decide)) u79 79)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(R (zp true [22,35] [32] 0 1 (by decide)) u87 87),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z1165,(R (zp true [19,37,59] [] 0 0 (by decide)) u84 84),Z1165,Z1165⟩,⟨Z2203,(zp false [20,53] [40] 1 0 (by decide)),Z2203,Z2203⟩,⟨Z2984,(zp false [17,20,27] [] 0 0 (by decide)),Z2984,Z2984⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(R (R (zp true [7,14,26] [] 0 0 (by decide)) u72 72) u79 79),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1409,(R (zp true [22,38,55] [] 0 0 (by decide)) u87 87),Z1409,Z1409⟩,⟨bk45.2.1.2.2.1,(zp false [3,6,39] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨(R u64 (R u63 Z3270 63) 64),(zp false [20,23,57] [] 0 0 (by decide)),(R u64 (R u63 Z3270 63) 64),(R u64 (R u63 Z3270 63) 64)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R (R (zp true [11,14,61] [] 0 0 (by decide)) u76 76) u79 79),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨Z1746,(zp true [37,41,55] [] 0 0 (by decide)),Z1746,Z1746⟩,⟨bk113.2.1.1.1.2.2,(zp false [3,53,57] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zb 24 2 (by decide))⟩,⟨⟨Z1006,(R (R (zp true [14,22,26] [] 0 0 (by decide)) u79 79) u87 87),Z1006,Z1006⟩,⟨Z1986,(R (zp false [5,39] [46] 0 1 (by decide)) u70 70),Z1986,Z1986⟩,⟨Z2784,(R (R (zp false [5,29,33] [] 0 0 (by decide)) u70 70) u94 94),Z2784,Z2784⟩,(m.conC 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(R (zp true [28,47] [16] 1 0 (by decide)) u112 112),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z1224,(R (R (zp true [21,22,47] [] 0 0 (by decide)) u87 87) u112 112),Z1224,Z1224⟩,⟨bk107.1.2.2.1.2.1,(zp false [23,57] [46] 0 1 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R Z3047 u127 127),(zp false [17,27,30] [] 0 0 (by decide)),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z308,(R (R (zp true [7,21,47] [] 0 0 (by decide)) u72 72) u112 112),Z308,Z308⟩,⟨Z1471,(zp true [26,37,41] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨bk49.1.1.2.2.2.2,(zp false [3,17,54] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3353,(zp false [20,30,39] [] 0 0 (by decide)),Z3353,Z3353⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R (R (zp true [11,22,35] [] 0 0 (by decide)) u76 76) u87 87),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [41,47,59] [] 0 0 (by decide)) u112 112),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨Z2675,(R (zp false [5,17,18] [] 0 0 (by decide)) u70 70),Z2675,Z2675⟩,(m.conC 5 (by decide))⟩,⟨⟨(R Z1094 u87 87),(R (zp true [14,35,61] [] 0 0 (by decide)) u79 79),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2032,(zp false [6,39] [46] 0 1 (by decide)),Z2032,Z2032⟩,⟨(R (R Z2839 u87 87) u127 127),(zp false [6,17,39] [] 0 0 (by decide)),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩,(R (zp true [7,37] [32] 0 1 (by decide)) u72 72)⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.1,(zp true [38,41] [32] 0 1 (by decide)),bk1.2.1.1.1.2.1,bk1.2.1.1.1.2.1⟩,⟨Z1293,(zp true [21,35,61] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨(R Z3104 u128 128),(zp false [17,51,54] [] 0 0 (by decide)),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z365,(R (zp true [7,28,35] [] 0 0 (by decide)) u72 72),Z365,Z365⟩,⟨(R Z1516 u94 94),(zp true [28,35,61] [] 0 0 (by decide)),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨bk113.1.1.1.1.1,(zp false [3,20,54] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3420,(zp false [23,39,53] [] 0 0 (by decide)),Z3420,Z3420⟩⟩,⟨⟨(R Z908 u26 26),(R (zp true [11,35,61] [] 0 0 (by decide)) u76 76),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1875,(zp false [3,23] [40] 1 0 (by decide)),Z1875,Z1875⟩,⟨bk113.2.2.2.1.1,(R (zp false [5,18,30] [] 0 0 (by decide)) u70 70),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,(zb 44 0 (by decide))⟩,⟨⟨Z1110,(R (R (zp true [19,21,22] [] 0 0 (by decide)) u84 84) u87 87),Z1110,Z1110⟩,⟨Z2060,(zp false [17,27] [46] 0 1 (by decide)),Z2060,Z2060⟩,⟨(R u64 Z2860 64),(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),(R u64 Z2860 64),(R u64 Z2860 64)⟩,(R (R (zp true [11,47] [32] 0 0 (by decide)) u76 76) u112 112)⟩⟩,⟨⟨⟨Z159,(zp true [55,59] [32] 0 1 (by decide)),Z159,Z159⟩,⟨(R (R u90 Z1359 90) u94 94),(zp true [21,55,59] [] 0 0 (by decide)),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨bk109.1.2.2.2.1,(R (zp false [3,5,17] [] 0 0 (by decide)) u70 70),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3176,(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),Z3176,Z3176⟩⟩,⟨⟨Z474,(R (R (zp true [7,41,47] [] 0 0 (by decide)) u72 72) u112 112),Z474,Z474⟩,⟨(R u63 Z1591 63),(R (zp true [35,37,47] [] 0 0 (by decide)) u112 112),(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3495,(R (zp false [29,30,57] [] 0 0 (by decide)) u94 94),Z3495,Z3495⟩⟩,⟨⟨Z990,(R (zp true [11,55,61] [] 0 0 (by decide)) u76 76),Z990,Z990⟩,⟨bk109.1.1.2.1.1,(R (zp false [5,17] [46] 0 1 (by decide)) u70 70),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2768,(R (zp false [5,23,30] [] 0 0 (by decide)) u70 70),Z2768,Z2768⟩,(zb 53 1 (by decide))⟩,⟨⟨Z1149,(R (R (zp true [19,22,61] [] 0 0 (by decide)) u84 84) u87 87),Z1149,Z1149⟩,⟨(R (R Z2100 u72 72) u112 112),(zp false [18,51] [46] 0 1 (by decide)),(R (R Z2100 u72 72) u112 112),(R (R Z2100 u72 72) u112 112)⟩,⟨Z2893,(zp false [9,20,30] [] 0 0 (by decide)),Z2893,Z2893⟩,(R (zp true [14,61] [16] 1 0 (by decide)) u79 79)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(R (R (zp true [22,47] [32] 0 1 (by decide)) u87 87) u112 112),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z1169,(R (zp true [19,38,61] [] 0 0 (by decide)) u84 84),Z1169,Z1169⟩,⟨bk43.1.2.2.2.1.2,(zp false [20,57] [40] 1 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R u90 Z2990 90),(zp false [17,20,39] [] 0 0 (by decide)),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (R (zp true [7,14,59] [] 0 0 (by decide)) u72 72) u79 79),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1421,(R (zp true [22,41,61] [] 0 0 (by decide)) u87 87),Z1421,Z1421⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u64 Z3278 64),(zp false [20,27,30] [] 0 0 (by decide)),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨Z618,(R (R (zp true [11,19,41] [] 0 0 (by decide)) u76 76) u84 84),Z618,Z618⟩,⟨Z1768,(R (zp true [37,47,59] [] 0 0 (by decide)) u112 112),Z1768,Z1768⟩,⟨Z2628,(R (zp false [5,6,23] [] 0 0 (by decide)) u70 70),Z2628,Z2628⟩,(zb 26 4 (by decide))⟩,⟨⟨Z1042,(R (R (zp true [14,22,55] [] 0 0 (by decide)) u79 79) u87 87),Z1042,Z1042⟩,⟨(R Z1993 u70 70),(R (zp false [5,54] [46] 0 1 (by decide)) u70 70),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2794,(R (R (zp false [5,29,54] [] 0 0 (by decide)) u70 70) u94 94),Z2794,Z2794⟩,(m.conC 6 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zp true [35,37] [32] 0 1 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R u96 Z1242 96),(R (zp true [21,26,47] [] 0 0 (by decide)) u112 112),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨bk107.2.1.1.2.1.1,(R (zp false [27,29] [46] 0 1 (by decide)) u94 94),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z3067,(zp false [17,27,54] [] 0 0 (by decide)),Z3067,Z3067⟩⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (zp true [7,22,26] [] 0 0 (by decide)) u72 72) u87 87),(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨Z1489,(zp true [26,37,61] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3375,(zp false [23,24,53] [] 0 0 (by decide)),Z3375,Z3375⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [11,26,47] [] 0 0 (by decide)) u76 76) u112 112),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨bk107.1.1.2.2.2.1,(zp true [41,59,61] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R Z2679 u84 84),(R (R (zp false [5,17,29] [] 0 0 (by decide)) u70 70) u94 94),(R Z2679 u84 84),(R Z2679 u84 84)⟩,(zb 33 3 (by decide))⟩,⟨⟨Z1098,(R (zp true [14,37,61] [] 0 0 (by decide)) u79 79),Z1098,Z1098⟩,⟨Z2044,(zp false [6,57] [46] 0 1 (by decide)),Z2044,Z2044⟩,⟨Z2844,(zp false [6,18,53] [] 0 0 (by decide)),Z2844,Z2844⟩,(R (R (zp true [7,47] [16] 1 0 (by decide)) u72 72) u112 112)⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zp true [38,59] [32] 0 1 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R u90 Z1337 90),(zp true [21,37,61] [] 0 0 (by decide)),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨bk107.2.1.2.2.1.1,(zp false [30,51] [46] 0 1 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨(R u63 bk45.2.2.2.2.1.2 63),(zp false [18,23,27] [] 0 0 (by decide)),(R u63 bk45.2.2.2.2.1.2 63),(R u63 bk45.2.2.2.2.1.2 63)⟩⟩,⟨⟨(R Z374 u16 16),(R (zp true [7,35,37] [] 0 0 (by decide)) u72 72),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R (R Z1541 u26 26) u32 32),(zp true [28,38,59] [] 0 0 (by decide)),(R (R Z1541 u26 26) u32 32),(R (R Z1541 u26 26) u32 32)⟩,⟨bk49.1.2.2.1.1,(zp false [3,23,33] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3436,(R (zp false [27,29,39] [] 0 0 (by decide)) u94 94),Z3436,Z3436⟩⟩,⟨⟨Z936,(R (zp true [11,37,61] [] 0 0 (by decide)) u76 76),Z936,Z936⟩,⟨Z1880,(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),Z1880,Z1880⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [5,20,27] [] 0 0 (by decide)) u70 70),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,(zb 47 0 (by decide))⟩,⟨⟨Z1114,(R (zp true [19,21,55] [] 0 0 (by decide)) u84 84),Z1114,Z1114⟩,⟨Z2064,(zp false [17,51] [46] 0 1 (by decide)),Z2064,Z2064⟩,⟨Z2872,(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),Z2872,Z2872⟩,(R (zp true [11,55] [32] 0 1 (by decide)) u76 76)⟩⟩,⟨⟨⟨Z164,(zp true [59,61] [16] 1 0 (by decide)),Z164,Z164⟩,⟨Z1365,(R (zp true [22,26,38] [] 0 0 (by decide)) u87 87),Z1365,Z1365⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [3,5,27] [] 0 0 (by decide)) u70 70),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨(R (R Z3206 u94 94) u128 128),(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (R (zp true [7,47,55] [] 0 0 (by decide)) u72 72) u112 112),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u96 Z1656 96),(R (zp true [35,41,47] [] 0 0 (by decide)) u112 112),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨bk113.2.1.1.1.1,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3501,(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),Z3501,Z3501⟩⟩,⟨⟨Z994,(R (R (zp true [14,19,28] [] 0 0 (by decide)) u79 79) u84 84),Z994,Z994⟩,⟨bk109.1.1.2.2.2.1,(R (zp false [5,20] [46] 0 1 (by decide)) u70 70),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2772,(R (zp false [5,23,53] [] 0 0 (by decide)) u70 70),Z2772,Z2772⟩,(zb 53 5 (by decide))⟩,⟨⟨Z1153,(R (zp true [19,28,41] [] 0 0 (by decide)) u84 84),Z1153,Z1153⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [20,23] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [9,29,30] [] 0 0 (by decide)) u94 94),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩,(R (R (zp true [19,47] [16] 1 0 (by decide)) u84 84) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zp true [21,28] [32] 0 1 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z1158,(R (R (zp true [19,35,47] [] 0 0 (by decide)) u84 84) u112 112),Z1158,Z1158⟩,⟨Z2174,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),Z2174,Z2174⟩,⟨(R Z2971 u26 26),(zp false [17,18,27] [] 0 0 (by decide)),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R (zp true [7,11,28] [] 0 0 (by decide)) u72 72) u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1389,(R (R (zp true [22,28,47] [] 0 0 (by decide)) u87 87) u112 112),Z1389,Z1389⟩,⟨bk109.1.2.1.2.1,(R (zp false [3,5,53] [] 0 0 (by decide)) u70 70),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨(R u64 (R u63 Z3216 63) 64),(zp false [18,53,54] [] 0 0 (by decide)),(R u64 (R u63 Z3216 63) 64),(R u64 (R u63 Z3216 63) 64)⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [7,59,61] [] 0 0 (by decide)) u72 72),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [35,47,61] [] 0 0 (by decide)) u112 112),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.2.1.1.2.2.2,(zp false [3,30,54] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3522,(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),Z3522,Z3522⟩⟩,⟨⟨Z999,(R (R (zp true [14,21,22] [] 0 0 (by decide)) u79 79) u87 87),Z999,Z999⟩,⟨Z1955,(R (zp false [5,27] [46] 0 1 (by decide)) u70 70),Z1955,Z1955⟩,⟨Z2777,(R (zp false [5,27,30] [] 0 0 (by decide)) u70 70),Z2777,Z2777⟩,(zb 57 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zp true [26,38] [32] 0 1 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1204,(R (R (zp true [19,47,61] [] 0 0 (by decide)) u84 84) u112 112),Z1204,Z1204⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R Z269 u14 14),(R (R (zp true [7,19,37] [] 0 0 (by decide)) u72 72) u84 84),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u96 (R u90 Z1440 90) 96),(R (zp true [22,55,61] [] 0 0 (by decide)) u87 87),(R u96 (R u90 Z1440 90) 96),(R u96 (R u90 Z1440 90) 96)⟩,⟨(R (R Z2457 u16 16) u47 47),(zp false [3,17,27] [] 0 0 (by decide)),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3320,(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),Z3320,Z3320⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (zp true [11,21,28] [] 0 0 (by decide)) u76 76),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1775,(zp true [38,41,61] [] 0 0 (by decide)),Z1775,Z1775⟩,⟨Z2659,(R (zp false [5,9,20] [] 0 0 (by decide)) u70 70),Z2659,Z2659⟩,(zb 28 1 (by decide))⟩,⟨⟨Z1067,(R (zp true [14,26,55] [] 0 0 (by decide)) u79 79),Z1067,Z1067⟩,⟨Z2006,(zp false [6,20] [40] 1 0 (by decide)),Z2006,Z2006⟩,⟨Z2816,(R (zp false [5,30,54] [] 0 0 (by decide)) u70 70),Z2816,Z2816⟩,(R (R (zp true [7,11] [32] 0 1 (by decide)) u72 72) u76 76)⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zp true [35,61] [32] 0 1 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R Z1278 u26 26),(zp true [21,28,55] [] 0 0 (by decide)),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2242,(zp false [27,54] [46] 0 1 (by decide)),Z2242,Z2242⟩,⟨Z3093,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),Z3093,Z3093⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R (R (zp true [7,22,55] [] 0 0 (by decide)) u72 72) u87 87),(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨Z1505,(R (zp true [26,47,59] [] 0 0 (by decide)) u112 112),Z1505,Z1505⟩,⟨bk113.1.1.2.1.2.1,(zp false [3,18,54] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3395,(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),Z3395,Z3395⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [11,28,41] [] 0 0 (by decide)) u76 76),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1853,(R (zp false [3,5] [40] 1 0 (by decide)) u70 70),Z1853,Z1853⟩,⟨bk49.2.2.1.2.2.1,(R (zp false [5,17,53] [] 0 0 (by decide)) u70 70),bk49.2.2.1.2.2.1,bk49.2.2.1.2.2.1⟩,(zb 38 0 (by decide))⟩,⟨⟨Z1103,(R (zp true [14,41,61] [] 0 0 (by decide)) u79 79),Z1103,Z1103⟩,⟨Z2050,(zp false [9,30] [46] 0 1 (by decide)),Z2050,Z2050⟩,⟨(R u64 Z2849 64),(zp false [6,20,51] [] 0 0 (by decide)),(R u64 Z2849 64),(R u64 Z2849 64)⟩,(R (zp true [7,61] [16] 1 0 (by decide)) u72 72)⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zp true [41,55] [32] 0 1 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R u90 Z1348 90),(R (zp true [21,41,47] [] 0 0 (by decide)) u112 112),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨bk45.1.2.2.1.2.2,(zp false [39,51] [46] 0 1 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨bk109.2.2.1.2.1,(zp false [18,23,53] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨Z406,(R (R (zp true [7,37,47] [] 0 0 (by decide)) u72 72) u112 112),Z406,Z406⟩,⟨Z1584,(zp true [28,41,61] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3464,(zp false [27,30,53] [] 0 0 (by decide)),Z3464,Z3464⟩⟩,⟨⟨Z962,(R (zp true [11,41,55] [] 0 0 (by decide)) u76 76),Z962,Z962⟩,⟨Z1886,(zp false [3,51] [46] 0 1 (by decide)),Z1886,Z1886⟩,⟨Z2757,(R (zp false [5,20,51] [] 0 0 (by decide)) u70 70),Z2757,Z2757⟩,(zb 47 5 (by decide))⟩,⟨⟨Z1134,(R (R (zp true [19,22,35] [] 0 0 (by decide)) u84 84) u87 87),Z1134,Z1134⟩,⟨Z2069,(zp false [18,20] [46] 0 1 (by decide)),Z2069,Z2069⟩,⟨Z2882,(zp false [6,53,54] [] 0 0 (by decide)),Z2882,Z2882⟩,(R (zp true [14,35] [32] 0 1 (by decide)) u79 79)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(R (zp true [21,47] [32] 0 1 (by decide)) u112 112),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z1162,(R (zp true [19,37,41] [] 0 0 (by decide)) u84 84),Z1162,Z1162⟩,⟨Z2178,(zp false [20,33] [40] 1 0 (by decide)),Z2178,Z2178⟩,⟨(R u90 Z2979 90),(zp false [17,18,53] [] 0 0 (by decide)),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(R (R (zp true [7,11,61] [] 0 0 (by decide)) u72 72) u76 76),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1400,(R (R (zp true [22,37,47] [] 0 0 (by decide)) u87 87) u112 112),Z1400,Z1400⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨(R u64 (R u63 Z3266 63) 64),(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),(R u64 (R u63 Z3266 63) 64),(R u64 (R u63 Z3266 63) 64)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [11,14,38] [] 0 0 (by decide)) u76 76) u79 79),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [37,38,47] [] 0 0 (by decide)) u112 112),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.2.1.2.1.2.1,(zp false [3,39,54] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zb 23 2 (by decide))⟩,⟨⟨Z1003,(R (zp true [14,21,55] [] 0 0 (by decide)) u79 79),Z1003,Z1003⟩,⟨Z1972,(R (zp false [5,30] [46] 0 1 (by decide)) u70 70),Z1972,Z1972⟩,⟨Z2781,(R (zp false [5,27,54] [] 0 0 (by decide)) u70 70),Z2781,Z2781⟩,(zb 57 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zp true [28,37] [32] 0 1 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z1220,(R (zp true [21,22,26] [] 0 0 (by decide)) u87 87),Z1220,Z1220⟩,⟨bk107.1.2.2.2.1.2,(zp false [23,51] [46] 0 1 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨bk107.2.2.2.1.2.1,(zp false [17,23,53] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨Z300,(R (R (zp true [7,19,59] [] 0 0 (by decide)) u72 72) u84 84),Z300,Z300⟩,⟨Z1466,(zp true [26,28,61] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk49.1.1.1.1.1,(zp false [3,17,39] [] 0 0 (by decide)),bk49.1.1.1.1.1,bk49.1.1.1.1.1⟩,⟨Z3327,(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),Z3327,Z3327⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),(R (zp true [11,21,55] [] 0 0 (by decide)) u76 76),(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨Z1782,(zp true [38,55,61] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨Z2666,(R (R (zp false [5,9,29] [] 0 0 (by decide)) u70 70) u94 94),Z2666,Z2666⟩,(zb 29 3 (by decide))⟩,⟨⟨(R Z1090 u87 87),(R (zp true [14,35,37] [] 0 0 (by decide)) u79 79),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R Z2021 u47 47),(zp false [6,27] [46] 0 1 (by decide)),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R Z2836 u87 87),(R (zp false [5,53,57] [] 0 0 (by decide)) u70 70),(R Z2836 u87 87),(R Z2836 u87 87)⟩,(R (zp true [7,21] [32] 0 1 (by decide)) u72 72)⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(R (zp true [37,47] [16] 1 0 (by decide)) u112 112),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R u90 Z1284 90),(R (zp true [21,35,47] [] 0 0 (by decide)) u112 112),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨bk43.2.1.2.1.1,(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨(R Z3101 u128 128),(zp false [17,30,51] [] 0 0 (by decide)),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z359,(R (zp true [7,26,55] [] 0 0 (by decide)) u72 72),Z359,Z359⟩,⟨(R Z1513 u94 94),(R (zp true [28,35,47] [] 0 0 (by decide)) u112 112),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3415,(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),Z3415,Z3415⟩⟩,⟨⟨(R Z905 u26 26),(R (zp true [11,28,61] [] 0 0 (by decide)) u76 76),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1866,(zp false [3,20] [40] 1 0 (by decide)),Z1866,Z1866⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [5,18,23] [] 0 0 (by decide)) u70 70),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,(zb 41 1 (by decide))⟩,⟨⟨Z1107,(R (zp true [14,55,59] [] 0 0 (by decide)) u79 79),Z1107,Z1107⟩,⟨Z2056,(zp false [17,23] [40] 1 0 (by decide)),Z2056,Z2056⟩,⟨(R u64 Z2855 64),(R (zp false [6,27,29] [] 0 0 (by decide)) u94 94),(R u64 Z2855 64),(R u64 Z2855 64)⟩,(R (zp true [11,28] [32] 0 1 (by decide)) u76 76)⟩⟩,⟨⟨⟨Z152,(R (zp true [47,55] [32] 0 1 (by decide)) u112 112),Z152,Z152⟩,⟨(R (R u90 Z1355 90) u94 94),(R (zp true [21,47,55] [] 0 0 (by decide)) u112 112),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R (R u45 Z2312 45) u47 47),(zp false [53,54] [46] 0 1 (by decide)),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨(R u64 Z3171 64),(zp false [18,27,39] [] 0 0 (by decide)),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (R (zp true [7,38,47] [] 0 0 (by decide)) u72 72) u112 112),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R u63 Z1588 63),(zp true [28,55,59] [] 0 0 (by decide)),(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨bk113.1.2.2.1.1,(zp false [3,27,51] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3489,(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),Z3489,Z3489⟩⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R (R (zp true [11,47,59] [] 0 0 (by decide)) u76 76) u112 112),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1890,(R (zp false [5,6] [46] 0 1 (by decide)) u70 70),Z1890,Z1890⟩,⟨Z2762,(R (zp false [5,23,24] [] 0 0 (by decide)) u70 70),Z2762,Z2762⟩,(zb 51 3 (by decide))⟩,⟨⟨(R (R Z1145 u70 70) u94 94),(R (R (R (zp true [19,22,47] [] 0 0 (by decide)) u84 84) u87 87) u112 112),(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨Z2087,(zp false [18,30] [46] 0 1 (by decide)),Z2087,Z2087⟩,⟨(R Z2890 u128 128),(zp false [9,20,23] [] 0 0 (by decide)),(R Z2890 u128 128),(R Z2890 u128 128)⟩,(R (R (zp true [14,47] [32] 0 1 (by decide)) u79 79) u112 112)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(R (zp true [22,37] [32] 0 1 (by decide)) u87 87),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z1166,(R (zp true [19,37,61] [] 0 0 (by decide)) u84 84),Z1166,Z1166⟩,⟨Z2204,(zp false [20,53] [46] 0 1 (by decide)),Z2204,Z2204⟩,⟨(R u90 Z2985 90),(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (R (zp true [7,14,28] [] 0 0 (by decide)) u72 72) u79 79),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1410,(R (zp true [22,38,59] [] 0 0 (by decide)) u87 87),Z1410,Z1410⟩,⟨bk45.2.1.2.2.2.1,(zp false [3,6,54] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨(R u64 (R u63 Z3272 63) 64),(zp false [20,24,27] [] 0 0 (by decide)),(R u64 (R u63 Z3272 63) 64),(R u64 (R u63 Z3272 63) 64)⟩⟩,⟨⟨Z579,(R (R (R (zp true [11,19,22] [] 0 0 (by decide)) u76 76) u84 84) u87 87),Z579,Z579⟩,⟨Z1754,(zp true [37,41,59] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [5,6,17] [] 0 0 (by decide)) u70 70),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 26 0 (by decide))⟩,⟨⟨Z1007,(R (R (zp true [14,22,28] [] 0 0 (by decide)) u79 79) u87 87),Z1007,Z1007⟩,⟨Z1990,(R (zp false [5,51] [46] 0 1 (by decide)) u70 70),Z1990,Z1990⟩,⟨Z2785,(R (R (zp false [5,29,39] [] 0 0 (by decide)) u70 70) u94 94),Z2785,Z2785⟩,(m.conC 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(R (zp true [28,47] [32] 0 1 (by decide)) u112 112),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨(R Z1225 u32 32),(R (zp true [21,22,55] [] 0 0 (by decide)) u87 87),(R Z1225 u32 32),(R Z1225 u32 32)⟩,⟨bk107.1.2.2.1.2.2,(zp false [24,27] [46] 0 1 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3052,(zp false [17,27,39] [] 0 0 (by decide)),Z3052,Z3052⟩⟩,⟨⟨Z309,(R (zp true [7,21,55] [] 0 0 (by decide)) u72 72),Z309,Z309⟩,⟨Z1474,(R (zp true [26,37,47] [] 0 0 (by decide)) u112 112),Z1474,Z1474⟩,⟨(R u49 Z2505 49),(zp false [3,18,20] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3357,(zp false [20,30,53] [] 0 0 (by decide)),Z3357,Z3357⟩⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R (R (R (zp true [11,22,47] [] 0 0 (by decide)) u76 76) u87 87) u112 112),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [41,47,61] [] 0 0 (by decide)) u112 112),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨(R Z2676 u84 84),(R (zp false [5,17,20] [] 0 0 (by decide)) u70 70),(R Z2676 u84 84),(R Z2676 u84 84)⟩,(m.conC 11 (by decide))⟩,⟨⟨Z1095,(R (zp true [14,37,41] [] 0 0 (by decide)) u79 79),Z1095,Z1095⟩,⟨Z2038,(zp false [6,51] [46] 0 1 (by decide)),Z2038,Z2038⟩,⟨Z2840,(zp false [6,17,53] [] 0 0 (by decide)),Z2840,Z2840⟩,(R (zp true [7,38] [32] 0 1 (by decide)) u72 72)⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(R (zp true [38,47] [32] 0 1 (by decide)) u112 112),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1306,(zp true [21,37,41] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [29,54] [46] 0 1 (by decide)) u94 94),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3105,(zp false [17,51,57] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨Z366,(R (R (zp true [7,28,47] [] 0 0 (by decide)) u72 72) u112 112),Z366,Z366⟩,⟨(R Z1517 u94 94),(zp true [28,37,41] [] 0 0 (by decide)),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u113 Z2521 113),(zp false [3,23,27] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3432,(zp false [23,53,54] [] 0 0 (by decide)),Z3432,Z3432⟩⟩,⟨⟨(R u90 Z926 90),(R (zp true [11,37,41] [] 0 0 (by decide)) u76 76),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1876,(zp false [3,23] [46] 0 1 (by decide)),Z1876,Z1876⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [5,18,54] [] 0 0 (by decide)) u70 70),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,(zb 44 1 (by decide))⟩,⟨⟨Z1111,(R (zp true [19,21,28] [] 0 0 (by decide)) u84 84),Z1111,Z1111⟩,⟨Z2061,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),Z2061,Z2061⟩,⟨Z2867,(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),Z2867,Z2867⟩,(R (R (zp true [11,47] [32] 0 1 (by decide)) u76 76) u112 112)⟩⟩,⟨⟨⟨Z160,(zp true [55,61] [16] 1 0 (by decide)),Z160,Z160⟩,⟨Z1360,(zp true [21,55,61] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨bk109.2.1.1.1.1,(R (zp false [3,5,20] [] 0 0 (by decide)) u70 70),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3189,(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),Z3189,Z3189⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (zp true [7,41,55] [] 0 0 (by decide)) u72 72),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u63 Z1592 63),(zp true [35,37,55] [] 0 0 (by decide)),(R u63 Z1592 63),(R u63 Z1592 63)⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3496,(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),Z3496,Z3496⟩⟩,⟨⟨Z991,(R (zp true [11,59,61] [] 0 0 (by decide)) u76 76),Z991,Z991⟩,⟨bk109.1.1.2.2.1,(R (zp false [5,18] [40] 1 0 (by decide)) u70 70),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2769,(R (zp false [5,23,33] [] 0 0 (by decide)) u70 70),Z2769,Z2769⟩,(zb 53 2 (by decide))⟩,⟨⟨Z1150,(R (R (zp true [19,26,47] [] 0 0 (by decide)) u84 84) u112 112),Z1150,Z1150⟩,⟨(R (R Z2101 u72 72) u112 112),(zp false [18,53] [46] 0 1 (by decide)),(R (R Z2101 u72 72) u112 112),(R (R Z2101 u72 72) u112 112)⟩,⟨bk49.2.2.2.1.1,(zp false [9,20,51] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩,(R (zp true [14,61] [32] 0 1 (by decide)) u79 79)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(R (zp true [22,55] [32] 0 1 (by decide)) u87 87),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1172,(R (R (zp true [19,41,47] [] 0 0 (by decide)) u84 84) u112 112),Z1172,Z1172⟩,⟨bk43.1.2.2.2.1.1,(zp false [23,24] [46] 0 1 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨(R u90 Z2991 90),(zp false [17,20,51] [] 0 0 (by decide)),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R Z244 u70 70),(R (R (zp true [7,14,61] [] 0 0 (by decide)) u72 72) u79 79),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1423,(R (R (zp true [22,47,55] [] 0 0 (by decide)) u87 87) u112 112),Z1423,Z1423⟩,⟨bk109.2.1.2.1.2,(zp false [3,9,39] [] 0 0 (by decide)),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,⟨(R u64 Z3281 64),(zp false [20,27,33] [] 0 0 (by decide)),(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨bk45.1.1.2.1.1,(R (R (R (zp true [11,19,47] [] 0 0 (by decide)) u76 76) u84 84) u112 112),bk45.1.1.2.1.1,bk45.1.1.2.1.1⟩,⟨Z1769,(R (zp true [37,47,61] [] 0 0 (by decide)) u112 112),Z1769,Z1769⟩,⟨Z2649,(R (zp false [5,6,27] [] 0 0 (by decide)) u70 70),Z2649,Z2649⟩,(zb 27 0 (by decide))⟩,⟨⟨Z1044,(R (R (zp true [14,22,59] [] 0 0 (by decide)) u79 79) u87 87),Z1044,Z1044⟩,⟨(R Z1994 u70 70),(R (zp false [5,57] [46] 0 1 (by decide)) u70 70),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u63 Z2795 63),(R (R (zp false [5,29,57] [] 0 0 (by decide)) u70 70) u94 94),(R u63 Z2795 63),(R u63 Z2795 63)⟩,(zb 62 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zp true [35,38] [32] 0 1 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R (R (R Z1250 u72 72) u84 84) u87 87),(zp true [21,26,55] [] 0 0 (by decide)),(R (R (R Z1250 u72 72) u84 84) u87 87),(R (R (R Z1250 u72 72) u84 84) u87 87)⟩,⟨bk107.2.1.1.1.2.1,(zp false [27,30] [46] 0 1 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨(R u64 Z3070 64),(zp false [17,27,57] [] 0 0 (by decide)),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),(R (R (zp true [7,22,28] [] 0 0 (by decide)) u72 72) u87 87),(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,⟨Z1490,(R (zp true [26,38,47] [] 0 0 (by decide)) u112 112),Z1490,Z1490⟩,⟨bk113.1.1.1.1.2.2,(zp false [3,18,30] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3376,(R (zp false [23,27,29] [] 0 0 (by decide)) u94 94),Z3376,Z3376⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [11,26,55] [] 0 0 (by decide)) u76 76),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1833,(R (zp true [47,55,59] [] 0 0 (by decide)) u112 112),Z1833,Z1833⟩,⟨(R Z2680 u84 84),(R (zp false [5,17,30] [] 0 0 (by decide)) u70 70),(R Z2680 u84 84),(R Z2680 u84 84)⟩,(zb 33 4 (by decide))⟩,⟨⟨Z1099,(R (R (zp true [14,38,47] [] 0 0 (by decide)) u79 79) u112 112),Z1099,Z1099⟩,⟨Z2046,(zp false [9,18] [46] 0 1 (by decide)),Z2046,Z2046⟩,⟨(R u64 Z2845 64),(zp false [6,20,23] [] 0 0 (by decide)),(R u64 Z2845 64),(R u64 Z2845 64)⟩,(R (R (zp true [7,47] [32] 0 1 (by decide)) u72 72) u112 112)⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zp true [38,61] [16] 1 0 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R u90 Z1341 90),(R (zp true [21,38,47] [] 0 0 (by decide)) u112 112),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨bk107.2.1.1.2.2.2,(zp false [30,53] [46] 0 1 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨bk109.2.2.2.1.2.1,(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩,⟨⟨(R Z375 u16 16),(R (R (zp true [7,35,47] [] 0 0 (by decide)) u72 72) u112 112),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R (R (R Z1542 u14 14) u26 26) u32 32),(zp true [28,38,61] [] 0 0 (by decide)),(R (R (R Z1542 u14 14) u26 26) u32 32),(R (R (R Z1542 u14 14) u26 26) u32 32)⟩,⟨bk49.1.2.1.2.2.1,(zp false [3,23,39] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3437,(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),Z3437,Z3437⟩⟩,⟨⟨Z941,(R (R (zp true [11,38,47] [] 0 0 (by decide)) u76 76) u112 112),Z941,Z941⟩,⟨Z1882,(zp false [3,30] [46] 0 1 (by decide)),Z1882,Z1882⟩,⟨Z2731,(R (R (zp false [5,20,29] [] 0 0 (by decide)) u70 70) u94 94),Z2731,Z2731⟩,(zb 47 1 (by decide))⟩,⟨⟨Z1115,(R (zp true [19,21,59] [] 0 0 (by decide)) u84 84),Z1115,Z1115⟩,⟨Z2065,(zp false [17,53] [40] 1 0 (by decide)),Z2065,Z2065⟩,⟨Z2873,(R (zp false [6,29,57] [] 0 0 (by decide)) u94 94),Z2873,Z2873⟩,(R (zp true [11,59] [32] 0 1 (by decide)) u76 76)⟩⟩,⟨⟨⟨Z165,(zp true [59,61] [32] 0 0 (by decide)),Z165,Z165⟩,⟨Z1371,(R (R (zp true [22,26,47] [] 0 0 (by decide)) u87 87) u112 112),Z1371,Z1371⟩,⟨bk109.2.1.1.1.2,(R (R (zp false [3,5,29] [] 0 0 (by decide)) u70 70) u94 94),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨(R (R Z3207 u94 94) u128 128),(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨(R u78 Z492 78),(R (R (zp true [7,47,59] [] 0 0 (by decide)) u72 72) u112 112),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u96 (R u80 Z1657 80) 96),(zp true [35,41,55] [] 0 0 (by decide)),(R u96 (R u80 Z1657 80) 96),(R u96 (R u80 Z1657 80) 96)⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3506,(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),Z3506,Z3506⟩⟩,⟨⟨Z995,(R (R (zp true [14,19,35] [] 0 0 (by decide)) u79 79) u84 84),Z995,Z995⟩,⟨Z1939,(R (zp false [5,23] [40] 1 0 (by decide)) u70 70),Z1939,Z1939⟩,⟨Z2773,(R (zp false [5,23,54] [] 0 0 (by decide)) u70 70),Z2773,Z2773⟩,(zb 54 1 (by decide))⟩,⟨⟨Z1154,(R (R (zp true [19,28,47] [] 0 0 (by decide)) u84 84) u112 112),Z1154,Z1154⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [20,23] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2942,(R (zp false [9,29,33] [] 0 0 (by decide)) u94 94),Z2942,Z2942⟩,(R (R (zp true [19,47] [32] 0 1 (by decide)) u84 84) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zp true [21,41] [16] 1 0 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨Z1159,(R (zp true [19,35,55] [] 0 0 (by decide)) u84 84),Z1159,Z1159⟩,⟨Z2175,(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),Z2175,Z2175⟩,⟨(R Z2972 u26 26),(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (zp true [7,11,37] [] 0 0 (by decide)) u72 72) u76 76),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1390,(R (zp true [22,28,55] [] 0 0 (by decide)) u87 87),Z1390,Z1390⟩,⟨bk109.1.2.1.1.2,(zp false [3,6,9] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨(R u64 (R u63 Z3220 63) 64),(zp false [18,53,57] [] 0 0 (by decide)),(R u64 (R u63 Z3220 63) 64),(R u64 (R u63 Z3220 63) 64)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (R (zp true [11,14,19] [] 0 0 (by decide)) u76 76) u79 79) u84 84),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(zp true [35,55,59] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨bk49.2.1.1.1.2.1,(zp false [3,33,39] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3540,(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),Z3540,Z3540⟩⟩,⟨⟨Z1000,(R (zp true [14,21,26] [] 0 0 (by decide)) u79 79),Z1000,Z1000⟩,⟨Z1956,(R (R (zp false [5,29] [40] 1 0 (by decide)) u70 70) u94 94),Z1956,Z1956⟩,⟨Z2778,(R (zp false [5,27,33] [] 0 0 (by decide)) u70 70),Z2778,Z2778⟩,(zb 57 1 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (zp true [26,47] [16] 1 0 (by decide)) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1207,(R (zp true [19,55,59] [] 0 0 (by decide)) u84 84),Z1207,Z1207⟩,⟨(R (R u43 Z2225 43) u47 47),(zp false [23,30] [40] 1 0 (by decide)),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R u63 bk43.2.2.2.2.2.1 63),(zp false [17,23,33] [] 0 0 (by decide)),(R u63 bk43.2.2.2.2.2.1 63),(R u63 bk43.2.2.2.2.2.1 63)⟩⟩,⟨⟨Z270,(R (R (zp true [7,19,38] [] 0 0 (by decide)) u72 72) u84 84),Z270,Z270⟩,⟨(R u90 Z1443 90),(R (zp true [22,59,61] [] 0 0 (by decide)) u87 87),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3322,(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),Z3322,Z3322⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [11,21,35] [] 0 0 (by decide)) u76 76),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1778,(R (zp true [38,47,59] [] 0 0 (by decide)) u112 112),Z1778,Z1778⟩,⟨Z2660,(R (zp false [5,9,23] [] 0 0 (by decide)) u70 70),Z2660,Z2660⟩,(zb 29 0 (by decide))⟩,⟨⟨Z1076,(R (zp true [14,26,61] [] 0 0 (by decide)) u79 79),Z1076,Z1076⟩,⟨Z2008,(zp false [6,20] [46] 0 1 (by decide)),Z2008,Z2008⟩,⟨Z2819,(R (zp false [5,39,53] [] 0 0 (by decide)) u70 70),Z2819,Z2819⟩,(R (R (zp true [7,14] [32] 0 1 (by decide)) u72 72) u79 79)⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zp true [37,38] [32] 0 1 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R Z1279 u26 26),(zp true [21,28,59] [] 0 0 (by decide)),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨bk43.2.1.2.1.2.2,(zp false [27,57] [46] 0 1 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3098,(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),Z3098,Z3098⟩⟩,⟨⟨Z354,(R (R (zp true [7,22,59] [] 0 0 (by decide)) u72 72) u87 87),Z354,Z354⟩,⟨Z1506,(R (zp true [26,47,61] [] 0 0 (by decide)) u112 112),Z1506,Z1506⟩,⟨bk113.1.1.2.1.1,(zp false [3,20,23] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3399,(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),Z3399,Z3399⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [11,28,47] [] 0 0 (by decide)) u76 76) u112 112),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1856,(R (zp false [3,5] [46] 0 1 (by decide)) u70 70),Z1856,Z1856⟩,⟨bk49.2.2.1.2.1,(R (zp false [5,17,54] [] 0 0 (by decide)) u70 70),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,(zb 38 2 (by decide))⟩,⟨⟨Z1104,(R (R (zp true [14,47,55] [] 0 0 (by decide)) u79 79) u112 112),Z1104,Z1104⟩,⟨Z2051,(zp false [17,18] [46] 0 1 (by decide)),Z2051,Z2051⟩,⟨(R u64 Z2851 64),(zp false [6,23,27] [] 0 0 (by decide)),(R u64 Z2851 64),(R u64 Z2851 64)⟩,(R (zp true [7,61] [32] 0 1 (by decide)) u72 72)⟩⟩,⟨⟨⟨Z139,(zp true [41,61] [16] 1 0 (by decide)),Z139,Z139⟩,⟨(R u90 Z1349 90),(zp true [21,41,55] [] 0 0 (by decide)),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨bk45.1.2.2.1.1,(zp false [51,53] [46] 0 1 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3158,(R (zp false [18,24,29] [] 0 0 (by decide)) u94 94),Z3158,Z3158⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [7,37,55] [] 0 0 (by decide)) u72 72),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R u63 Z1585 63),(R (zp true [28,47,55] [] 0 0 (by decide)) u112 112),(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨bk49.1.2.2.2.2.2,(zp false [3,24,39] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3465,(zp false [27,33,53] [] 0 0 (by decide)),Z3465,Z3465⟩⟩,⟨⟨Z982,(R (zp true [11,41,59] [] 0 0 (by decide)) u76 76),Z982,Z982⟩,⟨Z1887,(zp false [3,53] [46] 0 1 (by decide)),Z1887,Z1887⟩,⟨Z2758,(R (zp false [5,20,53] [] 0 0 (by decide)) u70 70),Z2758,Z2758⟩,(zb 48 0 (by decide))⟩,⟨⟨(R (R Z1142 u70 70) u94 94),(R (R (zp true [19,22,37] [] 0 0 (by decide)) u84 84) u87 87),(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨Z2076,(zp false [18,23] [46] 0 1 (by decide)),Z2076,Z2076⟩,⟨Z2885,(zp false [6,53,57] [] 0 0 (by decide)),Z2885,Z2885⟩,(R (zp true [14,37] [32] 0 1 (by decide)) u79 79)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zp true [21,59] [16] 1 0 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z1163,(R (R (zp true [19,37,47] [] 0 0 (by decide)) u84 84) u112 112),Z1163,Z1163⟩,⟨Z2201,(zp false [20,51] [40] 1 0 (by decide)),Z2201,Z2201⟩,⟨(R u90 Z2982 90),(zp false [17,18,54] [] 0 0 (by decide)),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(R (R (R (zp true [7,14,19] [] 0 0 (by decide)) u72 72) u79 79) u84 84),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1407,(R (zp true [22,37,61] [] 0 0 (by decide)) u87 87),Z1407,Z1407⟩,⟨bk45.2.2.1.1.1,(zp false [3,6,30] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨(R u64 (R u63 Z3267 63) 64),(zp false [20,23,33] [] 0 0 (by decide)),(R u64 (R u63 Z3267 63) 64),(R u64 (R u63 Z3267 63) 64)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (R (zp true [11,14,47] [] 0 0 (by decide)) u76 76) u79 79) u112 112),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1731,(zp true [37,38,61] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk113.2.1.2.1.1,(zp false [3,39,57] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 23 4 (by decide))⟩,⟨⟨Z1004,(R (zp true [14,21,59] [] 0 0 (by decide)) u79 79),Z1004,Z1004⟩,⟨Z1975,(R (zp false [5,33] [40] 1 0 (by decide)) u70 70),Z1975,Z1975⟩,⟨Z2782,(R (zp false [5,27,57] [] 0 0 (by decide)) u70 70),Z2782,Z2782⟩,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zp true [28,38] [32] 0 1 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R Z1222 u32 32),(R (zp true [21,22,28] [] 0 0 (by decide)) u87 87),(R Z1222 u32 32),(R Z1222 u32 32)⟩,⟨bk107.2.1.1.1.1,(zp false [23,53] [46] 0 1 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨bk107.2.2.1.2.2.2,(zp false [17,23,57] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z302,(R (R (zp true [7,19,61] [] 0 0 (by decide)) u72 72) u84 84),Z302,Z302⟩,⟨Z1467,(R (zp true [26,35,47] [] 0 0 (by decide)) u112 112),Z1467,Z1467⟩,⟨bk49.1.1.2.1.2.1,(zp false [3,17,51] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3328,(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),Z3328,Z3328⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R (zp true [11,21,59] [] 0 0 (by decide)) u76 76),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1784,(zp true [38,59,61] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨Z2668,(R (zp false [5,9,30] [] 0 0 (by decide)) u70 70),Z2668,Z2668⟩,(zb 29 4 (by decide))⟩,⟨⟨(R Z1091 u87 87),(R (R (zp true [14,35,47] [] 0 0 (by decide)) u79 79) u112 112),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R Z2022 u47 47),(R (zp false [6,29] [46] 0 1 (by decide)) u94 94),(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨(R (R Z2837 u87 87) u127 127),(zp false [6,17,20] [] 0 0 (by decide)),(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩,(R (R (zp true [7,22] [32] 0 1 (by decide)) u72 72) u87 87)⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(R (zp true [37,47] [32] 0 1 (by decide)) u112 112),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R u90 Z1286 90),(zp true [21,35,55] [] 0 0 (by decide)),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [29,51] [46] 0 1 (by decide)) u94 94),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3102,(zp false [17,30,53] [] 0 0 (by decide)),Z3102,Z3102⟩⟩,⟨⟨Z360,(R (zp true [7,26,59] [] 0 0 (by decide)) u72 72),Z360,Z360⟩,⟨(R Z1514 u94 94),(zp true [28,35,55] [] 0 0 (by decide)),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨bk113.1.2.1.1.2.2,(zp false [3,20,30] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3417,(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),Z3417,Z3417⟩⟩,⟨⟨Z906,(R (R (zp true [11,35,47] [] 0 0 (by decide)) u76 76) u112 112),Z906,Z906⟩,⟨Z1869,(zp false [3,20] [46] 0 1 (by decide)),Z1869,Z1869⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [5,18,27] [] 0 0 (by decide)) u70 70),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,(zb 42 2 (by decide))⟩,⟨⟨Z1108,(R (zp true [14,55,61] [] 0 0 (by decide)) u79 79),Z1108,Z1108⟩,⟨Z2058,(zp false [17,23] [46] 0 1 (by decide)),Z2058,Z2058⟩,⟨(R u64 Z2857 64),(zp false [6,27,39] [] 0 0 (by decide)),(R u64 Z2857 64),(R u64 Z2857 64)⟩,(R (zp true [11,38] [32] 0 1 (by decide)) u76 76)⟩⟩,⟨⟨⟨Z154,(R (zp true [47,59] [32] 0 1 (by decide)) u112 112),Z154,Z154⟩,⟨(R (R u90 Z1356 90) u94 94),(R (zp true [21,47,59] [] 0 0 (by decide)) u112 112),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨bk109.1.2.2.2.2.2,(zp false [53,57] [46] 0 1 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨(R u64 Z3173 64),(zp false [18,27,51] [] 0 0 (by decide)),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨Z455,(R (zp true [7,38,59] [] 0 0 (by decide)) u72 72),Z455,Z455⟩,⟨Z1589,(zp true [28,55,61] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨bk113.1.2.2.1.2.1,(zp false [3,27,53] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3491,(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),Z3491,Z3491⟩⟩,⟨⟨(R Z986 u84 84),(R (R (zp true [11,47,61] [] 0 0 (by decide)) u76 76) u112 112),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨bk45.1.1.2.2.1,(R (zp false [5,9] [46] 0 1 (by decide)) u70 70),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2763,(R (zp false [5,23,27] [] 0 0 (by decide)) u70 70),Z2763,Z2763⟩,(zb 51 4 (by decide))⟩,⟨⟨(R (R Z1146 u70 70) u94 94),(R (R (zp true [19,22,55] [] 0 0 (by decide)) u84 84) u87 87),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨(R (R Z2097 u72 72) u112 112),(zp false [18,33] [46] 0 1 (by decide)),(R (R Z2097 u72 72) u112 112),(R (R Z2097 u72 72) u112 112)⟩,⟨(R Z2891 u128 128),(zp false [9,20,24] [] 0 0 (by decide)),(R Z2891 u128 128),(R Z2891 u128 128)⟩,(R (zp true [14,55] [32] 0 1 (by decide)) u79 79)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(R (zp true [22,41] [32] 0 1 (by decide)) u87 87),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z1167,(R (R (zp true [19,38,47] [] 0 0 (by decide)) u84 84) u112 112),Z1167,Z1167⟩,⟨Z2205,(zp false [20,54] [40] 1 0 (by decide)),Z2205,Z2205⟩,⟨(R u90 Z2987 90),(zp false [17,20,30] [] 0 0 (by decide)),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨bk65.2.2.2.1.1,(R (R (zp true [7,14,35] [] 0 0 (by decide)) u72 72) u79 79),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1411,(R (zp true [22,38,61] [] 0 0 (by decide)) u87 87),Z1411,Z1411⟩,⟨bk109.2.1.2.2.1,(zp false [3,6,57] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨(R u64 Z3275 64),(zp false [20,24,30] [] 0 0 (by decide)),(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨(R Z587 u16 16),(R (R (zp true [11,19,28] [] 0 0 (by decide)) u76 76) u84 84),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1755,(zp true [37,41,61] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [5,6,18] [] 0 0 (by decide)) u70 70),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 26 1 (by decide))⟩,⟨⟨Z1008,(R (R (zp true [14,22,38] [] 0 0 (by decide)) u79 79) u87 87),Z1008,Z1008⟩,⟨(R Z1991 u70 70),(R (zp false [5,53] [40] 1 0 (by decide)) u70 70),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2786,(R (R (zp false [5,29,51] [] 0 0 (by decide)) u70 70) u94 94),Z2786,Z2786⟩,(m.conC 7 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zp true [28,59] [16] 1 0 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨(R Z1226 u32 32),(R (zp true [21,22,59] [] 0 0 (by decide)) u87 87),(R Z1226 u32 32),(R Z1226 u32 32)⟩,⟨bk107.1.2.2.1.1,(zp false [24,30] [46] 0 1 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R u64 Z3063 64),(zp false [17,27,51] [] 0 0 (by decide)),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z310,(R (zp true [7,21,59] [] 0 0 (by decide)) u72 72),Z310,Z310⟩,⟨Z1475,(zp true [26,37,55] [] 0 0 (by decide)),Z1475,Z1475⟩,⟨bk113.1.1.1.2.1,(zp false [3,18,23] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3372,(zp false [20,53,57] [] 0 0 (by decide)),Z3372,Z3372⟩⟩,⟨⟨(R Z750 u47 47),(R (R (zp true [11,22,55] [] 0 0 (by decide)) u76 76) u87 87),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨bk107.1.1.2.2.1.1,(zp true [41,55,59] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨(R Z2677 u84 84),(R (zp false [5,17,23] [] 0 0 (by decide)) u70 70),(R Z2677 u84 84),(R Z2677 u84 84)⟩,(zb 33 1 (by decide))⟩,⟨⟨Z1096,(R (R (zp true [14,37,47] [] 0 0 (by decide)) u79 79) u112 112),Z1096,Z1096⟩,⟨Z2041,(zp false [6,53] [46] 0 1 (by decide)),Z2041,Z2041⟩,⟨Z2841,(zp false [6,18,20] [] 0 0 (by decide)),Z2841,Z2841⟩,(R (zp true [7,41] [16] 1 0 (by decide)) u72 72)⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zp true [38,55] [16] 1 0 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R u90 Z1335 90),(R (zp true [21,37,47] [] 0 0 (by decide)) u112 112),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨bk43.2.2.1.1.1,(R (zp false [29,57] [46] 0 1 (by decide)) u94 94),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨(R u63 bk45.2.2.2.2.1.1 63),(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),(R u63 bk45.2.2.2.2.1.1 63),(R u63 bk45.2.2.2.2.1.1 63)⟩⟩,⟨⟨Z369,(R (zp true [7,28,59] [] 0 0 (by decide)) u72 72),Z369,Z369⟩,⟨Z1528,(R (zp true [28,37,47] [] 0 0 (by decide)) u112 112),Z1528,Z1528⟩,⟨Z2522,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),Z2522,Z2522⟩,⟨Z3433,(R (zp false [27,29,30] [] 0 0 (by decide)) u94 94),Z3433,Z3433⟩⟩,⟨⟨(R u90 Z927 90),(R (R (zp true [11,37,47] [] 0 0 (by decide)) u76 76) u112 112),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1877,(zp false [3,24] [46] 0 1 (by decide)),Z1877,Z1877⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [5,20,23] [] 0 0 (by decide)) u70 70),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,(zb 44 5 (by decide))⟩,⟨⟨Z1112,(R (zp true [19,21,37] [] 0 0 (by decide)) u84 84),Z1112,Z1112⟩,⟨Z2062,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),Z2062,Z2062⟩,⟨Z2869,(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),Z2869,Z2869⟩,(R (zp true [11,55] [16] 0 0 (by decide)) u76 76)⟩⟩,⟨⟨⟨Z161,(zp true [55,61] [32] 0 1 (by decide)),Z161,Z161⟩,⟨Z1361,(zp true [21,59,61] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨bk109.1.2.2.1.2,(R (zp false [3,5,23] [] 0 0 (by decide)) u70 70),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3201,(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),Z3201,Z3201⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (zp true [7,41,59] [] 0 0 (by decide)) u72 72),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u96 Z1599 96),(zp true [35,37,61] [] 0 0 (by decide)),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨bk113.1.2.2.2.1,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3498,(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),Z3498,Z3498⟩⟩,⟨⟨Z992,(R (R (R (zp true [14,19,22] [] 0 0 (by decide)) u79 79) u84 84) u87 87),Z992,Z992⟩,⟨bk109.1.1.2.1.2,(R (zp false [5,18] [46] 0 1 (by decide)) u70 70),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2770,(R (zp false [5,23,39] [] 0 0 (by decide)) u70 70),Z2770,Z2770⟩,(zb 53 3 (by decide))⟩,⟨⟨Z1151,(R (zp true [19,26,61] [] 0 0 (by decide)) u84 84),Z1151,Z1151⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [18,54] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨bk113.2.2.2.2.1.1,(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩,(R (zp true [19,21] [16] 1 0 (by decide)) u84 84)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(R (zp true [22,59] [32] 0 1 (by decide)) u87 87),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z1173,(R (zp true [19,41,55] [] 0 0 (by decide)) u84 84),Z1173,Z1173⟩,⟨bk43.1.2.2.1.2.1,(zp false [23,27] [40] 1 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨Z2993,(zp false [17,20,53] [] 0 0 (by decide)),Z2993,Z2993⟩⟩,⟨⟨Z250,(R (R (R (zp true [7,19,22] [] 0 0 (by decide)) u72 72) u84 84) u87 87),Z250,Z250⟩,⟨Z1433,(R (R (zp true [22,47,59] [] 0 0 (by decide)) u87 87) u112 112),Z1433,Z1433⟩,⟨(R u109 (R u78 Z2364 78) 109),(zp false [3,17,18] [] 0 0 (by decide)),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u64 (R Z3290 u32 32) 64),(zp false [20,27,51] [] 0 0 (by decide)),(R u64 (R Z3290 u32 32) 64),(R u64 (R Z3290 u32 32) 64)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (zp true [11,19,59] [] 0 0 (by decide)) u76 76) u84 84),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1770,(zp true [37,55,59] [] 0 0 (by decide)),Z1770,Z1770⟩,⟨Z2650,(R (R (zp false [5,6,29] [] 0 0 (by decide)) u70 70) u94 94),Z2650,Z2650⟩,(zb 27 2 (by decide))⟩,⟨⟨Z1063,(R (R (zp true [14,22,61] [] 0 0 (by decide)) u79 79) u87 87),Z1063,Z1063⟩,⟨(R Z1995 u70 70),(zp false [6,17] [40] 1 0 (by decide)),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u63 Z2796 63),(R (zp false [5,30,33] [] 0 0 (by decide)) u70 70),(R u63 Z2796 63),(R u63 Z2796 63)⟩,(zb 62 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(R (zp true [35,47] [32] 0 1 (by decide)) u112 112),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1254,(zp true [21,26,59] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨bk107.1.2.1.2.2.2,(zp false [27,39] [46] 0 1 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3080,(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),Z3080,Z3080⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R (zp true [7,22,35] [] 0 0 (by decide)) u72 72) u87 87),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1492,(zp true [26,38,61] [] 0 0 (by decide)),Z1492,Z1492⟩,⟨bk113.1.1.1.1.2.1,(zp false [3,18,39] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3378,(zp false [23,27,39] [] 0 0 (by decide)),Z3378,Z3378⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [11,26,61] [] 0 0 (by decide)) u76 76),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1837,(R (zp true [47,55,61] [] 0 0 (by decide)) u112 112),Z1837,Z1837⟩,⟨Z2681,(R (zp false [5,17,33] [] 0 0 (by decide)) u70 70),Z2681,Z2681⟩,(zb 33 5 (by decide))⟩,⟨⟨Z1100,(R (zp true [14,38,59] [] 0 0 (by decide)) u79 79),Z1100,Z1100⟩,⟨Z2047,(zp false [9,20] [40] 1 0 (by decide)),Z2047,Z2047⟩,⟨Z2846,(zp false [6,20,27] [] 0 0 (by decide)),Z2846,Z2846⟩,(R (zp true [7,55] [32] 0 1 (by decide)) u72 72)⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zp true [38,61] [32] 0 1 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R u90 Z1342 90),(zp true [21,38,55] [] 0 0 (by decide)),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R (R Z2294 u76 76) u112 112),(zp false [30,54] [46] 0 1 (by decide)),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨bk109.2.2.2.1.1,(zp false [18,23,30] [] 0 0 (by decide)),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩,⟨⟨(R Z377 u16 16),(R (zp true [7,35,55] [] 0 0 (by decide)) u72 72),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R (R Z1544 u14 14) u26 26),(R (zp true [28,41,47] [] 0 0 (by decide)) u112 112),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨bk49.1.2.1.2.1,(zp false [3,23,51] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3460,(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),Z3460,Z3460⟩⟩,⟨⟨Z958,(R (zp true [11,38,55] [] 0 0 (by decide)) u76 76),Z958,Z958⟩,⟨Z1883,(zp false [3,39] [40] 0 0 (by decide)),Z1883,Z1883⟩,⟨Z2734,(R (zp false [5,20,30] [] 0 0 (by decide)) u70 70),Z2734,Z2734⟩,(zb 47 2 (by decide))⟩,⟨⟨Z1122,(R (zp true [19,21,61] [] 0 0 (by decide)) u84 84),Z1122,Z1122⟩,⟨Z2066,(zp false [17,53] [46] 0 1 (by decide)),Z2066,Z2066⟩,⟨Z2876,(zp false [6,30,54] [] 0 0 (by decide)),Z2876,Z2876⟩,(R (zp true [11,61] [16] 1 0 (by decide)) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(zp true [59,61] [32] 0 1 (by decide)),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1383,(R (zp true [22,26,55] [] 0 0 (by decide)) u87 87),Z1383,Z1383⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [3,5,30] [] 0 0 (by decide)) u70 70),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨(R (R Z3208 u94 94) u128 128),(R (zp false [18,29,57] [] 0 0 (by decide)) u94 94),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (R (zp true [7,47,61] [] 0 0 (by decide)) u72 72) u112 112),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u96 (R u80 Z1659 80) 96),(zp true [35,41,61] [] 0 0 (by decide)),(R u96 (R u80 Z1659 80) 96),(R u96 (R u80 Z1659 80) 96)⟩,⟨bk113.1.2.1.2.1,(zp false [3,30,39] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3517,(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),Z3517,Z3517⟩⟩,⟨⟨Z996,(R (R (zp true [14,19,38] [] 0 0 (by decide)) u79 79) u84 84),Z996,Z996⟩,⟨Z1943,(R (zp false [5,23] [46] 0 1 (by decide)) u70 70),Z1943,Z1943⟩,⟨Z2774,(R (zp false [5,23,57] [] 0 0 (by decide)) u70 70),Z2774,Z2774⟩,(m.conC 3 (by decide))⟩,⟨⟨Z1155,(R (zp true [19,28,59] [] 0 0 (by decide)) u84 84),Z1155,Z1155⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [20,24] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2946,(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),Z2946,Z2946⟩,(R (zp true [19,55] [32] 0 1 (by decide)) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zp true [21,41] [32] 0 1 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨Z1160,(R (zp true [19,35,59] [] 0 0 (by decide)) u84 84),Z1160,Z1160⟩,⟨Z2176,(zp false [20,30] [40] 1 0 (by decide)),Z2176,Z2176⟩,⟨Z2973,(zp false [17,18,39] [] 0 0 (by decide)),Z2973,Z2973⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R (zp true [7,11,47] [] 0 0 (by decide)) u72 72) u76 76) u112 112),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1391,(R (zp true [22,28,61] [] 0 0 (by decide)) u87 87),Z1391,Z1391⟩,⟨bk109.2.1.2.1.1,(zp false [3,6,17] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨(R u63 (R Z3237 u47 47) 63),(zp false [20,23,24] [] 0 0 (by decide)),(R u63 (R Z3237 u47 47) 63),(R u63 (R Z3237 u47 47) 63)⟩⟩,⟨⟨bk43.1.1.2.1.1,(R (R (zp true [11,14,21] [] 0 0 (by decide)) u76 76) u79 79),bk43.1.1.2.1.1,bk43.1.1.2.1.1⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [35,55,61] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.2.1.2.1.2.2,(zp false [3,39,51] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,⟨Z3545,(zp false [30,53,57] [] 0 0 (by decide)),Z3545,Z3545⟩⟩,⟨⟨Z1001,(R (zp true [14,21,28] [] 0 0 (by decide)) u79 79),Z1001,Z1001⟩,⟨Z1959,(R (R (zp false [5,29] [46] 0 1 (by decide)) u70 70) u94 94),Z1959,Z1959⟩,⟨Z2779,(R (zp false [5,27,51] [] 0 0 (by decide)) u70 70),Z2779,Z2779⟩,(zb 57 2 (by decide))⟩⟩,⟨⟨⟨Z35,(R (zp true [26,47] [32] 0 1 (by decide)) u112 112),Z35,Z35⟩,⟨Z1211,(R (zp true [19,55,61] [] 0 0 (by decide)) u84 84),Z1211,Z1211⟩,⟨bk107.1.2.2.2.2.1,(zp false [23,30] [46] 0 1 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨bk107.2.2.2.2.1.1,(zp false [17,23,39] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨(R Z272 u14 14),(R (R (R (zp true [7,19,47] [] 0 0 (by decide)) u72 72) u84 84) u112 112),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u96 Z1446 96),(R (zp true [26,28,47] [] 0 0 (by decide)) u112 112),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨bk49.1.1.1.2.1,(zp false [3,17,30] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3324,(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),Z3324,Z3324⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R (zp true [11,21,41] [] 0 0 (by decide)) u76 76),(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨Z1780,(R (zp true [38,47,61] [] 0 0 (by decide)) u112 112),Z1780,Z1780⟩,⟨Z2662,(R (zp false [5,9,24] [] 0 0 (by decide)) u70 70),Z2662,Z2662⟩,(zb 29 1 (by decide))⟩,⟨⟨Z1077,(R (R (zp true [14,28,47] [] 0 0 (by decide)) u79 79) u112 112),Z1077,Z1077⟩,⟨(R Z2018 u47 47),(zp false [6,23] [40] 0 0 (by decide)),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R Z2834 u127 127),(R (zp false [5,51,53] [] 0 0 (by decide)) u70 70),(R Z2834 u127 127),(R Z2834 u127 127)⟩,(R (R (zp true [7,19] [32] 0 1 (by decide)) u72 72) u84 84)⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zp true [37,41] [16] 1 0 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R u90 Z1281 90),(zp true [21,28,61] [] 0 0 (by decide)),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [29,30] [46] 0 1 (by decide)) u94 94),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨(R Z3099 u128 128),(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z356,(R (R (zp true [7,22,61] [] 0 0 (by decide)) u72 72) u87 87),Z356,Z356⟩,⟨Z1507,(zp true [26,55,61] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨bk113.1.2.1.1.1,(zp false [3,20,24] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3403,(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),Z3403,Z3403⟩⟩,⟨⟨Z883,(R (zp true [11,28,55] [] 0 0 (by decide)) u76 76),Z883,Z883⟩,⟨Z1859,(zp false [3,6] [46] 0 1 (by decide)),Z1859,Z1859⟩,⟨bk49.2.1.2.2.1,(R (zp false [5,17,57] [] 0 0 (by decide)) u70 70),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩,(zb 38 3 (by decide))⟩,⟨⟨Z1105,(R (R (zp true [14,47,59] [] 0 0 (by decide)) u79 79) u112 112),Z1105,Z1105⟩,⟨Z2053,(zp false [17,20] [40] 1 0 (by decide)),Z2053,Z2053⟩,⟨Z2853,(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),Z2853,Z2853⟩,(R (R (zp true [11,14] [32] 0 1 (by decide)) u76 76) u79 79)⟩⟩,⟨⟨⟨Z141,(zp true [41,61] [32] 0 1 (by decide)),Z141,Z141⟩,⟨(R u90 Z1353 90),(zp true [21,41,59] [] 0 0 (by decide)),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨bk45.1.2.1.2.1,(zp false [51,54] [46] 0 1 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨(R u64 Z3162 64),(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),(R u64 Z3162 64),(R u64 Z3162 64)⟩⟩,⟨⟨Z429,(R (zp true [7,37,59] [] 0 0 (by decide)) u72 72),Z429,Z429⟩,⟨Z1586,(R (zp true [28,47,59] [] 0 0 (by decide)) u112 112),Z1586,Z1586⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3467,(zp false [27,53,57] [] 0 0 (by decide)),Z3467,Z3467⟩⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R (zp true [11,41,61] [] 0 0 (by decide)) u76 76),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1888,(zp false [3,54] [46] 0 1 (by decide)),Z1888,Z1888⟩,⟨Z2759,(R (zp false [5,20,54] [] 0 0 (by decide)) u70 70),Z2759,Z2759⟩,(zb 51 1 (by decide))⟩,⟨⟨(R Z1143 u94 94),(R (R (zp true [19,22,38] [] 0 0 (by decide)) u84 84) u87 87),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2078,(zp false [18,27] [46] 0 1 (by decide)),Z2078,Z2078⟩,⟨(R Z2887 u128 128),(zp false [9,17,23] [] 0 0 (by decide)),(R Z2887 u128 128),(R Z2887 u128 128)⟩,(R (zp true [14,38] [32] 0 1 (by decide)) u79 79)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zp true [21,59] [32] 0 1 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z1164,(R (zp true [19,37,55] [] 0 0 (by decide)) u84 84),Z1164,Z1164⟩,⟨Z2202,(zp false [20,51] [46] 0 1 (by decide)),Z2202,Z2202⟩,⟨Z2983,(zp false [17,20,23] [] 0 0 (by decide)),Z2983,Z2983⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(R (R (R (zp true [7,14,22] [] 0 0 (by decide)) u72 72) u79 79) u87 87),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1408,(R (R (zp true [22,38,47] [] 0 0 (by decide)) u87 87) u112 112),Z1408,Z1408⟩,⟨bk45.2.2.1.1.2.2,(zp false [3,6,33] [] 0 0 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨(R u64 (R u63 Z3269 63) 64),(zp false [20,23,53] [] 0 0 (by decide)),(R u64 (R u63 Z3269 63) 64),(R u64 (R u63 Z3269 63) 64)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (zp true [11,14,59] [] 0 0 (by decide)) u76 76) u79 79),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1742,(R (zp true [37,41,47] [] 0 0 (by decide)) u112 112),Z1742,Z1742⟩,⟨bk113.2.1.1.2.1,(zp false [3,51,54] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,(zb 24 0 (by decide))⟩,⟨⟨Z1005,(R (zp true [14,21,61] [] 0 0 (by decide)) u79 79),Z1005,Z1005⟩,⟨Z1983,(R (zp false [5,33] [46] 0 1 (by decide)) u70 70),Z1983,Z1983⟩,⟨Z2783,(R (R (zp false [5,29,30] [] 0 0 (by decide)) u70 70) u94 94),Z2783,Z2783⟩,(m.conC 8 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zp true [28,41] [32] 0 1 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R Z1223 u32 32),(R (zp true [21,22,38] [] 0 0 (by decide)) u87 87),(R Z1223 u32 32),(R Z1223 u32 32)⟩,⟨bk107.1.2.2.2.1.1,(zp false [23,54] [46] 0 1 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z305,(R (R (zp true [7,21,22] [] 0 0 (by decide)) u72 72) u87 87),Z305,Z305⟩,⟨Z1468,(zp true [26,35,61] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨bk49.1.1.2.1.2.2,(zp false [3,17,53] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3351,(zp false [20,30,33] [] 0 0 (by decide)),Z3351,Z3351⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R (zp true [11,21,61] [] 0 0 (by decide)) u76 76),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [41,47,55] [] 0 0 (by decide)) u112 112),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z2671,(R (zp false [5,9,51] [] 0 0 (by decide)) u70 70),Z2671,Z2671⟩,(zb 29 5 (by decide))⟩,⟨⟨Z1093,(R (zp true [14,35,55] [] 0 0 (by decide)) u79 79),Z1093,Z1093⟩,⟨Z2026,(zp false [6,30] [46] 0 1 (by decide)),Z2026,Z2026⟩,⟨(R (R Z2838 u87 87) u127 127),(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩,(R (zp true [7,28] [32] 0 1 (by decide)) u72 72)⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zp true [37,59] [32] 0 1 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R u90 Z1287 90),(zp true [21,35,59] [] 0 0 (by decide)),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨(R Z3103 u128 128),(zp false [17,51,53] [] 0 0 (by decide)),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z363,(R (zp true [7,26,61] [] 0 0 (by decide)) u72 72),Z363,Z363⟩,⟨(R Z1515 u94 94),(zp true [28,35,59] [] 0 0 (by decide)),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk113.1.2.1.1.2.1,(zp false [3,20,39] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3418,(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),Z3418,Z3418⟩⟩,⟨⟨(R Z907 u26 26),(R (zp true [11,35,55] [] 0 0 (by decide)) u76 76),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1873,(zp false [3,23] [40] 0 0 (by decide)),Z1873,Z1873⟩,⟨bk113.2.2.1.1.1,(R (R (zp false [5,18,29] [] 0 0 (by decide)) u70 70) u94 94),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,(zb 42 5 (by decide))⟩,⟨⟨Z1109,(R (zp true [14,59,61] [] 0 0 (by decide)) u79 79),Z1109,Z1109⟩,⟨Z2059,(zp false [17,24] [46] 0 1 (by decide)),Z2059,Z2059⟩,⟨(R u64 Z2858 64),(R (zp false [6,29,30] [] 0 0 (by decide)) u94 94),(R u64 Z2858 64),(R u64 Z2858 64)⟩,(R (R (zp true [11,47] [16] 1 0 (by decide)) u76 76) u112 112)⟩⟩,⟨⟨⟨Z158,(R (zp true [47,61] [32] 0 1 (by decide)) u112 112),Z158,Z158⟩,⟨(R (R u90 Z1358 90) u94 94),(R (zp true [21,47,61] [] 0 0 (by decide)) u112 112),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [3,5,9] [] 0 0 (by decide)) u70 70),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨(R u64 Z3174 64),(zp false [18,27,53] [] 0 0 (by decide)),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z459,(R (zp true [7,38,61] [] 0 0 (by decide)) u72 72),Z459,Z459⟩,⟨(R u63 Z1590 63),(zp true [28,59,61] [] 0 0 (by decide)),(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3493,(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),Z3493,Z3493⟩⟩,⟨⟨(R Z988 u87 87),(R (zp true [11,55,59] [] 0 0 (by decide)) u76 76),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1913,(R (zp false [5,17] [40] 1 0 (by decide)) u70 70),Z1913,Z1913⟩,⟨Z2764,(R (R (zp false [5,23,29] [] 0 0 (by decide)) u70 70) u94 94),Z2764,Z2764⟩,(zb 51 5 (by decide))⟩,⟨⟨(R (R Z1147 u70 70) u94 94),(R (R (zp true [19,22,59] [] 0 0 (by decide)) u84 84) u87 87),(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨(R (R Z2099 u72 72) u112 112),(zp false [18,39] [46] 0 1 (by decide)),(R (R Z2099 u72 72) u112 112),(R (R Z2099 u72 72) u112 112)⟩,⟨(R Z2892 u128 128),(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),(R Z2892 u128 128),(R Z2892 u128 128)⟩,(R (zp true [14,59] [32] 0 1 (by decide)) u79 79)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(R (R (zp true [22,47] [16] 1 0 (by decide)) u87 87) u112 112),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z1168,(R (zp true [19,38,55] [] 0 0 (by decide)) u84 84),Z1168,Z1168⟩,⟨Z2206,(zp false [20,54] [46] 0 1 (by decide)),Z2206,Z2206⟩,⟨(R u90 Z2988 90),(zp false [17,20,33] [] 0 0 (by decide)),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (R (R (zp true [7,14,47] [] 0 0 (by decide)) u72 72) u79 79) u112 112),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1413,(R (R (zp true [22,41,47] [] 0 0 (by decide)) u87 87) u112 112),Z1413,Z1413⟩,⟨bk109.2.1.2.2.2.1,(zp false [3,9,20] [] 0 0 (by decide)),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,⟨(R u64 Z3276 64),(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R Z590 u16 16),(R (R (zp true [11,19,37] [] 0 0 (by decide)) u76 76) u84 84),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1756,(R (zp true [37,47,55] [] 0 0 (by decide)) u112 112),Z1756,Z1756⟩,⟨Z2626,(R (zp false [5,6,20] [] 0 0 (by decide)) u70 70),Z2626,Z2626⟩,(zb 26 2 (by decide))⟩,⟨⟨Z1009,(R (R (R (zp true [14,22,47] [] 0 0 (by decide)) u79 79) u87 87) u112 112),Z1009,Z1009⟩,⟨(R Z1992 u70 70),(R (zp false [5,53] [46] 0 1 (by decide)) u70 70),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2787,(R (R (zp false [5,29,53] [] 0 0 (by decide)) u70 70) u94 94),Z2787,Z2787⟩,(zb 62 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zp true [28,59] [32] 0 1 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R Z1227 u32 32),(R (zp true [21,22,61] [] 0 0 (by decide)) u87 87),(R Z1227 u32 32),(R Z1227 u32 32)⟩,⟨bk107.2.1.1.1.2.2,(zp false [24,51] [46] 0 1 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨(R u64 Z3065 64),(zp false [17,27,53] [] 0 0 (by decide)),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z320,(R (zp true [7,21,61] [] 0 0 (by decide)) u72 72),Z320,Z320⟩,⟨Z1477,(zp true [26,37,59] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk113.1.1.1.2.2.1,(zp false [3,18,27] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3373,(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),Z3373,Z3373⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [11,22,61] [] 0 0 (by decide)) u76 76) u87 87),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨bk107.1.1.2.2.2.2,(zp true [41,55,61] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R Z2678 u84 84),(R (zp false [5,17,27] [] 0 0 (by decide)) u70 70),(R Z2678 u84 84),(R Z2678 u84 84)⟩,(zb 33 2 (by decide))⟩,⟨⟨Z1097,(R (zp true [14,37,59] [] 0 0 (by decide)) u79 79),Z1097,Z1097⟩,⟨Z2043,(zp false [6,54] [46] 0 1 (by decide)),Z2043,Z2043⟩,⟨(R u64 Z2842 64),(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),(R u64 Z2842 64),(R u64 Z2842 64)⟩,(R (zp true [7,41] [32] 0 1 (by decide)) u72 72)⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zp true [38,55] [32] 0 1 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R u90 Z1336 90),(zp true [21,37,59] [] 0 0 (by decide)),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨bk107.2.1.2.1.2.1,(zp false [30,39] [46] 0 1 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨bk45.2.2.2.1.1,(zp false [18,20,30] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨Z372,(R (zp true [7,28,61] [] 0 0 (by decide)) u72 72),Z372,Z372⟩,⟨(R (R (R Z1540 u14 14) u26 26) u32 32),(zp true [28,38,55] [] 0 0 (by decide)),(R (R (R Z1540 u14 14) u26 26) u32 32),(R (R (R Z1540 u14 14) u26 26) u32 32)⟩,⟨bk49.1.2.1.2.2.2,(zp false [3,23,30] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3434,(R (zp false [27,29,33] [] 0 0 (by decide)) u94 94),Z3434,Z3434⟩⟩,⟨⟨(R Z932 u84 84),(R (zp true [11,37,59] [] 0 0 (by decide)) u76 76),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1879,(zp false [3,27] [46] 0 1 (by decide)),Z1879,Z1879⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [5,20,24] [] 0 0 (by decide)) u70 70),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩,(m.conC 4 (by decide))⟩,⟨⟨Z1113,(R (R (zp true [19,21,47] [] 0 0 (by decide)) u84 84) u112 112),Z1113,Z1113⟩,⟨Z2063,(zp false [17,30] [46] 0 1 (by decide)),Z2063,Z2063⟩,⟨Z2870,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),Z2870,Z2870⟩,(R (zp true [11,55] [32] 0 0 (by decide)) u76 76)⟩⟩,⟨⟨⟨Z162,(zp true [59,61] [16] 0 0 (by decide)),Z162,Z162⟩,⟨Z1362,(R (zp true [22,26,28] [] 0 0 (by decide)) u87 87),Z1362,Z1362⟩,⟨bk109.2.1.1.2.1,(R (zp false [3,5,24] [] 0 0 (by decide)) u70 70),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨(R Z3205 u128 128),(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R (zp true [7,41,61] [] 0 0 (by decide)) u72 72),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R (R (R Z1624 u79 79) u87 87) u127 127),(zp true [35,38,61] [] 0 0 (by decide)),(R (R (R Z1624 u79 79) u87 87) u127 127),(R (R (R Z1624 u79 79) u87 87) u127 127)⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3500,(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),Z3500,Z3500⟩⟩,⟨⟨Z993,(R (R (zp true [14,19,26] [] 0 0 (by decide)) u79 79) u84 84),Z993,Z993⟩,⟨bk109.1.1.2.2.2.2,(R (zp false [5,20] [40] 1 0 (by decide)) u70 70),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2771,(R (zp false [5,23,51] [] 0 0 (by decide)) u70 70),Z2771,Z2771⟩,(zb 53 4 (by decide))⟩,⟨⟨Z1152,(R (zp true [19,28,38] [] 0 0 (by decide)) u84 84),Z1152,Z1152⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(zp false [18,57] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨bk113.2.2.2.1.2.1,(zp false [9,27,53] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩,(R (zp true [19,21] [32] 0 1 (by decide)) u84 84)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(R (zp true [22,61] [16] 1 0 (by decide)) u87 87),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z1201,(R (R (zp true [19,47,55] [] 0 0 (by decide)) u84 84) u112 112),Z1201,Z1201⟩,⟨bk43.1.2.1.2.2.2,(zp false [23,27] [46] 0 1 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z2999,(zp false [17,20,54] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨Z263,(R (R (zp true [7,19,28] [] 0 0 (by decide)) u72 72) u84 84),Z263,Z263⟩,⟨(R (R Z1435 u26 26) u32 32),(R (R (zp true [22,47,61] [] 0 0 (by decide)) u87 87) u112 112),(R (R Z1435 u26 26) u32 32),(R (R Z1435 u26 26) u32 32)⟩,⟨(R u109 (R u78 Z2365 78) 109),(zp false [3,17,20] [] 0 0 (by decide)),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3317,(zp false [20,27,53] [] 0 0 (by decide)),Z3317,Z3317⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R (zp true [11,19,61] [] 0 0 (by decide)) u76 76) u84 84),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1772,(zp true [37,55,61] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨Z2651,(R (zp false [5,6,53] [] 0 0 (by decide)) u70 70),Z2651,Z2651⟩,(zb 27 3 (by decide))⟩,⟨⟨Z1064,(R (zp true [14,26,28] [] 0 0 (by decide)) u79 79),Z1064,Z1064⟩,⟨Z1996,(zp false [6,17] [46] 0 1 (by decide)),Z1996,Z1996⟩,⟨(R u63 Z2807 63),(R (zp false [5,30,39] [] 0 0 (by decide)) u70 70),(R u63 Z2807 63),(R u63 Z2807 63)⟩,(zb 62 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zp true [35,59] [32] 0 1 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R Z1275 u26 26),(zp true [21,26,61] [] 0 0 (by decide)),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨bk107.2.1.1.2.1.2,(zp false [27,51] [46] 0 1 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3087,(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),Z3087,Z3087⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),(R (R (zp true [7,22,37] [] 0 0 (by decide)) u72 72) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨Z1503,(zp true [26,41,61] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨bk113.1.1.2.1.2.2,(zp false [3,18,51] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3380,(zp false [23,27,51] [] 0 0 (by decide)),Z3380,Z3380⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [11,28,35] [] 0 0 (by decide)) u76 76),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1849,(R (zp true [47,59,61] [] 0 0 (by decide)) u112 112),Z1849,Z1849⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [5,17,39] [] 0 0 (by decide)) u70 70),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,(zb 35 2 (by decide))⟩,⟨⟨Z1101,(R (zp true [14,38,61] [] 0 0 (by decide)) u79 79),Z1101,Z1101⟩,⟨Z2048,(zp false [9,23] [46] 0 1 (by decide)),Z2048,Z2048⟩,⟨Z2847,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),Z2847,Z2847⟩,(R (zp true [7,59] [16] 1 0 (by decide)) u72 72)⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(R (zp true [41,47] [32] 0 1 (by decide)) u112 112),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R u90 Z1343 90),(zp true [21,38,59] [] 0 0 (by decide)),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨bk45.1.2.2.2.2.1,(zp false [30,57] [46] 0 1 (by decide)),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,⟨bk109.2.2.1.2.2.2,(zp false [18,23,39] [] 0 0 (by decide)),bk109.2.2.1.2.2.2,bk109.2.2.1.2.2.2⟩⟩,⟨⟨(R Z378 u16 16),(R (zp true [7,35,59] [] 0 0 (by decide)) u72 72),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R (R (R Z1545 u14 14) u26 26) u32 32),(zp true [28,41,55] [] 0 0 (by decide)),(R (R (R Z1545 u14 14) u26 26) u32 32),(R (R (R Z1545 u14 14) u26 26) u32 32)⟩,⟨bk49.1.2.2.2.1,(zp false [3,23,53] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,⟨Z3462,(R (zp false [27,29,54] [] 0 0 (by decide)) u94 94),Z3462,Z3462⟩⟩,⟨⟨Z959,(R (zp true [11,38,61] [] 0 0 (by decide)) u76 76),Z959,Z959⟩,⟨Z1884,(zp false [3,39] [40] 1 0 (by decide)),Z1884,Z1884⟩,⟨Z2755,(R (zp false [5,20,33] [] 0 0 (by decide)) u70 70),Z2755,Z2755⟩,(zb 47 4 (by decide))⟩,⟨⟨Z1125,(R (R (zp true [19,22,26] [] 0 0 (by decide)) u84 84) u87 87),Z1125,Z1125⟩,⟨Z2067,(zp false [17,54] [46] 0 1 (by decide)),Z2067,Z2067⟩,⟨Z2878,(zp false [6,33,39] [] 0 0 (by decide)),Z2878,Z2878⟩,(R (zp true [11,61] [32] 0 1 (by decide)) u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R (zp true [7,11,21] [] 0 0 (by decide)) u72 72) u76 76),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1385,(R (zp true [22,26,61] [] 0 0 (by decide)) u87 87),Z1385,Z1385⟩,⟨bk109.1.2.2.1.1,(R (zp false [3,5,33] [] 0 0 (by decide)) u70 70),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨(R Z3209 u94 94),(zp false [18,30,53] [] 0 0 (by decide)),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u78 Z503 78),(R (zp true [7,55,59] [] 0 0 (by decide)) u72 72),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u96 (R u80 Z1668 80) 96),(R (zp true [35,47,55] [] 0 0 (by decide)) u112 112),(R u96 (R u80 Z1668 80) 96),(R u96 (R u80 Z1668 80) 96)⟩,⟨Z2575,(zp false [3,30,51] [] 0 0 (by decide)),Z2575,Z2575⟩,⟨Z3519,(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),Z3519,Z3519⟩⟩,⟨⟨Z997,(R (R (R (zp true [14,19,47] [] 0 0 (by decide)) u79 79) u84 84) u112 112),Z997,Z997⟩,⟨Z1947,(R (zp false [5,24] [40] 1 0 (by decide)) u70 70),Z1947,Z1947⟩,⟨Z2775,(R (zp false [5,24,27] [] 0 0 (by decide)) u70 70),Z2775,Z2775⟩,(zb 54 5 (by decide))⟩,⟨⟨Z1156,(R (zp true [19,28,61] [] 0 0 (by decide)) u84 84),Z1156,Z1156⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [20,27] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R Z2968 u26 26),(zp false [17,18,20] [] 0 0 (by decide)),(R Z2968 u26 26),(R Z2968 u26 26)⟩,(R (zp true [19,61] [16] 1 0 (by decide)) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
