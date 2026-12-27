import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1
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
private def s40104 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522847) (lf 8560172052492199690288) (lf 57349)) (node (lf 837756402512576650) (lf 7379382255796850196496) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 483381) (lf 8265096208204882935862) (lf 483381) (lf 483381)) (node (lf 15101272277) (lf 8707529812508821061644) (lf 15101272277) (lf 15101272277))) (node (node (lf 9731907719) (lf 3473749) (lf 9731907719) (lf 9731907719)) (node (lf 12282290311) (lf 6862900447727854010392) (lf 12282290311) (lf 12282290311)) (node (lf 117111747322053) (lf 950373879980359692) (lf 117111747322053) (lf 117111747322053)) (node (lf 942183) (lf 7231889366900686536718) (lf 942183) (lf 942183))) (node (node (lf 113809185431687) (lf 878307490117713936) (lf 113809185431687) (lf 113809185431687)) (node (lf 1062946280693907596) (lf 927840484519739420) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 59928820162573) (lf 950357389050527782) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040960235) (lf 882795697656070180) (lf 16040960235) (lf 16040960235))) (node (node (lf 46731190509573) (lf 810742494416699427) (lf 46731190509573) (lf 46731190509573)) (node (lf 31339638464533) (lf 7822320294045380313118) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436416017) (lf 1099008065611399276) (lf 5436416017) (lf 5436416017)) (node (lf 2023655) (lf 9002812838871671652388) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1335443) (lf 3457327) (lf 1071961176864702514) (lf 1335443)) (node (lf 87421577519247) (lf 6641539514444890226704) (lf 87421577519247) (lf 87421577519247)) (node (lf 35738356211743) (lf 7822320312737077985344) (lf 35738356211743) (lf 35738356211743)) (node (lf 1827037) (lf 7010501415318493364236) (lf 1827037) (lf 1827037))) (node (node (lf 2885787659) (lf 3514795) (lf 2885787659) (lf 2885787659)) (node (lf 127555161342116) (lf 7822230218754297856024) (lf 127555161342116) (lf 127555161342116)) (node (lf 13893181639) (lf 1004417075643023374) (lf 13893181639) (lf 13893181639)) (node (lf 1597603) (lf 1071961174448783374) (lf 1597603) (lf 1597603))) (node (node (lf 44533509398543) (lf 918841536568459288) (lf 44533509398543) (lf 44533509398543)) (node (lf 1360121175547887630) (lf 900825483422728220) (lf 1360121175547887630) (lf 1360121175547887630)) (node (lf 130306960662733) (lf 1098994318964588586) (lf 130306960662733) (lf 130306960662733)) (node (lf 130307900154029) (lf 936842191719497770) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7822230218758660702340) (lf 927848737702264884) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 34638441930803) (lf 7600878308063751618604) (lf 34638441930803) (lf 34638441930803)) (node (lf 696403) (lf 7674512142180183867400) (lf 696403) (lf 696403)) (node (lf 25636552766) (lf 9003074047650059616292) (lf 25636552766) (lf 25636552766)))) (node (node (node (lf 11074084997) (lf 3178813) (lf 8707800055974254477374) (lf 11074084997)) (node (lf 123708011454617) (lf 7822230214356251344912) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115691405471) (lf 950340894362599432) (lf 106115691405471) (lf 106115691405471)) (node (lf 1810525) (lf 7231916387398939181068) (lf 1810525) (lf 1810525))) (node (node (lf 24740957921293) (lf 3482023) (lf 24740957921293) (lf 24740957921293)) (node (lf 1053944578863022218) (lf 7822284261949826400280) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 99135754527527676485861384) (lf 1098994317488193556) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443613413) (lf 1062937482922655764) (lf 16443613413) (lf 16443613413))) (node (node (lf 97317584773263) (lf 102259078152220) (lf 97317584773263) (lf 97317584773263)) (node (lf 1466419) (lf 6715389548831227346974) (lf 1466419) (lf 1466419)) (node (lf 12322785372643846045710) (lf 1044951123972915250) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 7315529777) (lf 114359947362360) (lf 7315529777) (lf 7315529777))) (node (node (lf 12282159239) (lf 878307492936286266) (lf 12282159239) (lf 12282159239)) (node (lf 1107986125593821334) (lf 8265069181109560524844) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9002984002601856041108) (lf 6494019600652427411464) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3514795) (lf 9002803834970951778346) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355786375) (lf 3375433) (lf 13355786375) (lf 13355786375)) (node (lf 10773132750418740527108) (lf 8265060158517142978576) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12953575601) (lf 1098994316682887176) (lf 12953575601) (lf 12953575601)) (node (lf 1827023) (lf 9003074034455920082956) (lf 1827023) (lf 1827023))) (node (node (lf 918813498284261508) (lf 3441023) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3020201997) (lf 954849988058529820) (lf 3020201997) (lf 3020201997)) (node (lf 1663051) (lf 15973736608) (lf 1663051) (lf 1663051)) (node (lf 15503777959) (lf 801722101290909716) (lf 15503777959) (lf 15503777959))) (node (node (lf 7674638256168252850312) (lf 878296495940796446) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8929061901273753084066) (lf 7379517371482252951582) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1712209) (lf 1098994320306765886) (lf 1712209) (lf 1712209)) (node (lf 7852679221) (lf 130857722708076) (lf 7852679221) (lf 7852679221))) (node (node (lf 7969714099905612644488) (lf 954870336271843392) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 105015911276699) (lf 7822320306140008218676) (lf 105015911276699) (lf 105015911276699)) (node (lf 2023635) (lf 8560226073697495678984) (lf 2023635) (lf 2023635)) (node (lf 3178773) (lf 9003074050948594499626) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1106053) (lf 3260709) (lf 8707800048277673082928) (lf 1106053)) (node (lf 1302559) (lf 711647907975233552) (lf 1302559) (lf 1302559)) (node (lf 532533) (lf 7822284280641524072506) (lf 532533) (lf 532533)) (node (lf 15101272265) (lf 765699906978791436) (lf 15101272265) (lf 15101272265))) (node (node (lf 84122371432581) (lf 3424599) (lf 84122371432581) (lf 84122371432581)) (node (lf 1035927981061849222) (lf 7822131139562495524888) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 117111478853765) (lf 1098994316951322636) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925349) (lf 7010555459613533536270) (lf 1925349) (lf 1925349))) (node (node (lf 711647915559436422) (lf 878288798956634136) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 4228259883) (lf 864791188308672540) (lf 4228259883) (lf 4228259883)) (node (lf 100344827885064449117683724) (lf 130856045035558) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16846282987) (lf 130852890869796) (lf 16846282987) (lf 16846282987))) (node (node (lf 83418980840616371454885892) (lf 878307491996762156) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 7852171285) (lf 7822347315643144585246) (lf 7852171285) (lf 7852171285)) (node (lf 114912858316945) (lf 6493884492663606050824) (lf 114912858316945) (lf 114912858316945)) (node (lf 2023669) (lf 1098968476816965668) (lf 2023669) (lf 2023669)))) (node (node (node (lf 872488965) (lf 3195187) (lf 130854634897464) (lf 872488965)) (node (lf 8191210140627843104918) (lf 7822131135164449013776) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4362592287) (lf 8265060184905422045248) (lf 4362592287) (lf 4362592287)) (node (lf 1810587) (lf 8707601870102859120652) (lf 1810587) (lf 1810587))) (node (node (lf 9597722763) (lf 3228003) (lf 9597722763) (lf 9597722763)) (node (lf 127555161325704) (lf 7379517368183718068248) (lf 127555161325704) (lf 127555161325704)) (node (lf 13893165191) (lf 116009215361044) (lf 13893165191) (lf 13893165191)) (node (lf 7047258181) (lf 8560226076996030562318) (lf 7047258181) (lf 7047258181))) (node (node (lf 44533509398537) (lf 107212987154460) (lf 44533509398537) (lf 44533509398537)) (node (lf 401453) (lf 1008911876090232860) (lf 401453) (lf 401453)) (node (lf 121509793800333) (lf 950367285326413872) (lf 121509793800333) (lf 121509793800333)) (node (lf 1067481769849749676) (lf 1098971778305130538) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1677910035) (lf 864791194952532022) (lf 1677910035) (lf 1677910035)) (node (lf 93696104730989123407855638) (lf 7379535393577343860780) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1990867) (lf 882793497022201864) (lf 1990867) (lf 1990867)) (node (lf 1843393) (lf 7674701309857208188966) (lf 1843393) (lf 1843393)))) (node (node (node (lf 13221601413) (lf 3350935) (lf 1071986466437824574) (lf 13221601413)) (node (lf 1008911880453079192) (lf 7527091316375616405520) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 105565935583414) (lf 950352988990685192) (lf 105565935583414) (lf 105565935583414)) (node (lf 6510321693) (lf 1071953477733056524) (lf 6510321693) (lf 6510321693))) (node (node (lf 80999653353768227677749252) (lf 3252619) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055131661) (lf 7822338305145354944536) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311039013061) (lf 122606687879206) (lf 119311039013061) (lf 119311039013061)) (node (lf 16443547813) (lf 738671706507608084) (lf 16443547813) (lf 16443547813))) (node (node (lf 97316510998665) (lf 109962102112284) (lf 97316510998665) (lf 97316510998665)) (node (lf 92487031319406406334308386) (lf 7600833264370896437278) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 114912858300559) (lf 116011227922488) (lf 114912858300559) (lf 114912858300559)) (node (lf 202317387923504) (lf 936853186835775550) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 31337759285257) (lf 954865381221548067) (lf 31337759285257) (lf 31337759285257)) (node (lf 31339772813337) (lf 7600878312461798129716) (lf 31339772813337) (lf 31339772813337)) (node (lf 729111) (lf 8707628889501600137224) (lf 729111) (lf 729111)) (node (lf 3293449) (lf 8707718980185845383210) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208417415) (lf 3391821) (lf 11208417415) (lf 11208417415)) (node (lf 88255274414894044026257412) (lf 810731499300290584) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1597507) (lf 122606285062156) (lf 1597507) (lf 1597507)) (node (lf 1585320401323098192) (lf 7674512145478718750734) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 918828891648401540) (lf 107214866432035) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318390292645) (lf 837764092583575580) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893214411) (lf 950356289404665892) (lf 13893214411) (lf 13893214411)) (node (lf 7047258185) (lf 1098959680723943444) (lf 7047258185) (lf 7047258185))) (node (node (lf 10134659219) (lf 819741997224189982) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 8264961087021922041886) (lf 1482805) (lf 1482805)) (node (lf 5436465225) (lf 1098994320709419076) (lf 5436465225) (lf 5436465225)) (node (lf 16443662517) (lf 7674611236765148987428) (lf 16443662517) (lf 16443662517))) (node (node (lf 972865490711117960) (lf 1008918479804039244) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 102816351084699) (lf 7379535399074901999670) (lf 102816351084699) (lf 102816351084699)) (node (lf 1826967) (lf 8707908112678497615880) (lf 1826967) (lf 1826967)) (node (lf 3375385) (lf 855780690384846896) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1597573) (lf 3211559) (lf 1071984266475012144) (lf 1597573)) (node (lf 1288063580368977934) (lf 837748699420655632) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 434221) (lf 8265042167208377647162) (lf 434221) (lf 434221)) (node (lf 14564270233) (lf 882793497290637324) (lf 14564270233) (lf 14564270233))) (node (node (lf 13490004101) (lf 3473755) (lf 13490004101) (lf 13490004101)) (node (lf 11879637129) (lf 6862963498122637312024) (lf 11879637129) (lf 11879637129)) (node (lf 8412670172896167502018) (lf 950350790370050062) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925351) (lf 1071953477867274254) (lf 1925351) (lf 1925351))) (node (node (lf 927828394321764486) (lf 878300893584719896) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 4228259855) (lf 954863182198259740) (lf 4228259855) (lf 4228259855)) (node (lf 130306155323595) (lf 116009885696042) (lf 130306155323595) (lf 130306155323595)) (node (lf 15772246187) (lf 936839992696242214) (lf 15772246187) (lf 15772246187))) (node (node (lf 117110136283283) (lf 819754091852234787) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702322458773) (lf 6862999537914772619308) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709085556937) (lf 720654014831771656) (lf 123709085556937) (lf 123709085556937)) (node (lf 1908953) (lf 7674728330355460833316) (lf 1908953) (lf 1908953)))) (node (node (node (lf 1409392645) (lf 3424567) (lf 130855843004472) (lf 1409392645)) (node (lf 88521357598865) (lf 6862963493724590800912) (lf 88521357598865) (lf 88521357598865)) (node (lf 4228341791) (lf 7600977402648716738632) (lf 4228341791) (lf 4228341791)) (node (lf 1826971) (lf 6494019602851450667020) (lf 1826971) (lf 1826971))) (node (node (lf 10403045515) (lf 3178857) (lf 10403045515) (lf 10403045515)) (node (lf 102815948431499) (lf 7084387477402337886232) (lf 102815948431499) (lf 102815948431499)) (node (lf 40136939708425) (lf 950356288330924052) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693605) (lf 1071984264193310734) (lf 7315693605) (lf 7315693605))) (node (node (lf 10035389090457605734408) (lf 98966985670684) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 4362477613) (lf 1008916274136809500) (lf 4362477613) (lf 4362477613)) (node (lf 8117504253868195217548) (lf 1044957720908464176) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 131407344877774) (lf 1044931881311469616) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 10268893331) (lf 918841538581725238) (lf 10268893331) (lf 10268893331)) (node (lf 105015642841239) (lf 7379562415175108132908) (lf 105015642841239) (lf 105015642841239)) (node (lf 102762974726248130400632900) (lf 1098966279136378888) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3195139) (lf 9002947947960004640806) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7231862348606289805445) (lf 3522881) (lf 8707908145663846449220) (lf 7231862348606289805445)) (node (lf 319523) (lf 7379535378184181071888) (lf 319523) (lf 319523)) (node (lf 105015844192414) (lf 116007603994632) (lf 105015844192414) (lf 105015844192414)) (node (lf 761933) (lf 8707718963693170966540) (lf 761933) (lf 761933))) (node (node (lf 95117487743115) (lf 3375485) (lf 95117487743115) (lf 95117487743115)) (node (lf 3020251149) (lf 774706000279355420) (lf 3020251149) (lf 3020251149)) (node (lf 128106595131529) (lf 14161281080) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047274535) (lf 6494019607249497178132) (lf 7047274535) (lf 7047274535))) (node (node (lf 114910844559501) (lf 113262784528412) (lf 114910844559501) (lf 114910844559501)) (node (lf 100617462112403) (lf 6862999530218191224862) (lf 100617462112403) (lf 100617462112403)) (node (lf 113813078204559) (lf 15973638200) (lf 113813078204559) (lf 113813078204559)) (node (lf 7852679219) (lf 1062957274937262148) (lf 7852679219) (lf 7852679219))) (node (node (lf 10330573028832560988168) (lf 1008913531397734458) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1405158271937331252) (lf 7379535397975390371892) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 974871) (lf 8560081958509419560968) (lf 974871) (lf 974871)) (node (lf 3244301) (lf 8707746001783609655338) (lf 3244301) (lf 3244301)))) (node (node (node (lf 40133315338247) (lf 3408207) (lf 40133315338247) (lf 40133315338247)) (node (lf 12148056197) (lf 900803493189877784) (lf 12148056197) (lf 12148056197)) (node (lf 1630403) (lf 1004393985764278284) (lf 1630403) (lf 1630403)) (node (lf 15101305041) (lf 936836692953399310) (lf 15101305041) (lf 15101305041))) (node (node (lf 43432789811215) (lf 878288798419763216) (lf 43432789811215) (lf 43432789811215)) (node (lf 130303739125925) (lf 927836086473162780) (lf 130303739125925) (lf 130303739125925)) (node (lf 13893197963) (lf 950363985986175012) (lf 13893197963) (lf 13893197963)) (node (lf 15638257865) (lf 1071971070456234004) (lf 15638257865) (lf 15638257865))) (node (node (lf 12013756563) (lf 878304192522305566) (lf 12013756563) (lf 12013756563)) (node (lf 64325255864371) (lf 7600896314765679738910) (lf 64325255864371) (lf 64325255864371)) (node (lf 5436465169) (lf 130856045379664) (lf 5436465169) (lf 5436465169)) (node (lf 16443416757) (lf 7010555471708161441828) (lf 16443416757) (lf 16443416757))) (node (node (lf 2080595987) (lf 1008922877850550356) (lf 2080595987) (lf 2080595987)) (node (lf 1126004372998078618) (lf 7379562420672666271798) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9076798002143725928598) (lf 6493893502061884063756) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3391773) (lf 130853695324208) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1597575) (lf 3162411) (lf 1099009162774216752) (lf 1597575)) (node (lf 105014166282395) (lf 927820693310242832) (lf 105014166282395) (lf 105014166282395)) (node (lf 1564735) (lf 7822347331036307374138) (lf 1564735) (lf 1564735)) (node (lf 680011) (lf 130852622270476) (lf 680011) (lf 680011))) (node (node (lf 13490135177) (lf 3408225) (lf 13490135177) (lf 13490135177)) (node (lf 15637815461) (lf 6715425574329711493144) (lf 15637815461) (lf 15637815461)) (node (lf 8412670172895966150788) (lf 950356287928270862) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990891) (lf 936826793187803150) (lf 1990891) (lf 1990891))) (node (node (lf 26939175854093) (lf 878304192119652376) (lf 26939175854093) (lf 26939175854093)) (node (lf 4228177935) (lf 918836583665713180) (lf 4228177935) (lf 4228177935)) (node (lf 130305886871693) (lf 1044951123436044330) (lf 130305886871693) (lf 130305886871693)) (node (lf 893029) (lf 801734202898137130) (lf 893029) (lf 893029))) (node (node (lf 117110136283269) (lf 837768497676632116) (lf 117110136283269) (lf 117110136283269)) (node (lf 1098977826827436180) (lf 8264952087519248678956) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 941365585509941392) (lf 7674485120582419595272) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 138004951548090) (lf 1071971071529975844) (lf 138004951548090) (lf 138004951548090)))) (node (node (node (lf 4630683653) (lf 3227961) (lf 130857722282040) (lf 4630683653)) (node (lf 123705863954577) (lf 6715425569931664982032) (lf 123705863954577) (lf 123705863954577)) (node (lf 516151) (lf 8265069198701746569292) (lf 516151) (lf 516151)) (node (lf 2056395) (lf 8707628891700623392780) (lf 2056395) (lf 2056395))) (node (node (lf 13624500363) (lf 3285391) (lf 13624500363) (lf 13624500363)) (node (lf 837764100167843978) (lf 8264979098121896673304) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 57729796874249) (lf 950373880517230612) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906709733) (lf 765699907515662356) (lf 15906709733) (lf 15906709733))) (node (node (lf 114908697059469) (lf 100060054863900) (lf 114908697059469) (lf 114908697059469)) (node (lf 11879686289) (lf 954876376337989660) (lf 11879686289) (lf 11879686289)) (node (lf 8707854109071898083468) (lf 130856850423856) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040902862) (lf 936846589766008882) (lf 16040902862) (lf 16040902862))) (node (node (lf 10671546515) (lf 954863182198366262) (lf 10671546515) (lf 10671546515)) (node (lf 135802505322663) (lf 8265006130714777223212) (lf 135802505322663) (lf 135802505322663)) (node (lf 134704470204565) (lf 8560027915313891016712) (lf 134704470204565) (lf 134704470204565)) (node (lf 3285391) (lf 7674638261661448142890) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617368583) (lf 3227973) (lf 1071986467645784144) (lf 2617368583)) (node (lf 1368227) (lf 7527136352371890192400) (lf 1368227) (lf 1368227)) (node (lf 35738356228145) (lf 1044951121154342920) (lf 35738356228145) (lf 35738356228145)) (node (lf 15101305037) (lf 8707800028486463782924) (lf 15101305037) (lf 15101305037))) (node (node (lf 112709673787525) (lf 3506557) (lf 112709673787525) (lf 112709673787525)) (node (lf 26941055082509) (lf 864777994168942620) (lf 26941055082509) (lf 26941055082509)) (node (lf 8560226109437932765320) (lf 127557510103144) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257831) (lf 7674638249566820237332) (lf 15638257831) (lf 15638257831))) (node (node (lf 6493974569610265067656) (lf 123156241842204) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 102816619585683) (lf 7822230222052832739358) (lf 102816619585683) (lf 102816619585683)) (node (lf 8191291231262545068174) (lf 1044951124778221630) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846315699) (lf 130855843659856) (lf 16846315699) (lf 16846315699))) (node (node (lf 88520954912905) (lf 900827140743299136) (lf 88520954912905) (lf 88520954912905)) (node (lf 4228341811) (lf 7527136372163099492404) (lf 4228341811) (lf 4228341811)) (node (lf 1777863) (lf 936823494652919816) (lf 1777863) (lf 1777863)) (node (lf 3440913) (lf 9002947950159027896362) (lf 3440913) (lf 3440913)))) (node (node (node (lf 9739988966106397196292) (lf 3539279) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8412526040113556504708) (lf 1008889885857382424) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 46734143692805) (lf 1004399483322499084) (lf 46734143692805) (lf 46734143692805)) (node (lf 15101206689) (lf 7674584203072756809742) (lf 15101206689) (lf 15101206689))) (node (node (lf 5301854223) (lf 837748699420712976) (lf 5301854223) (lf 5301854223)) (node (lf 130304007577741) (lf 837768490630152220) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928551710789) (lf 1062972118612672548) (lf 59928551710789) (lf 59928551710789)) (node (lf 1908937) (lf 9003074038853966594068) (lf 1908937) (lf 1908937))) (node (node (lf 46731190509587) (lf 918841536971112478) (lf 46731190509587) (lf 46731190509587)) (node (lf 64324987412501) (lf 7527136360068471586846) (lf 64324987412501) (lf 64324987412501)) (node (lf 53331750395921) (lf 130857454690408) (lf 53331750395921) (lf 53331750395921)) (node (lf 974963) (lf 8707655926492527198244) (lf 974963) (lf 974963))) (node (node (lf 10671579275) (lf 6641512492847125954576) (lf 10671579275) (lf 10671579275)) (node (lf 4362559541) (lf 8265006136212335362102) (lf 4362559541) (lf 4362559541)) (node (lf 5973385241) (lf 720657313635139596) (lf 5973385241) (lf 5973385241)) (node (lf 3408159) (lf 8707718983484380266544) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 155655) (lf 3178789) (lf 8707746005082144538672) (lf 155655)) (node (lf 1946378253) (lf 7526956208386795044880) (lf 1946378253) (lf 1946378253)) (node (lf 3959791645) (lf 7379562422871689527354) (lf 3959791645) (lf 3959791645)) (node (lf 14564368585) (lf 1071938084570038284) (lf 14564368585) (lf 14564368585))) (node (node (lf 10268778631) (lf 3490133) (lf 10268778631) (lf 10268778631)) (node (lf 15503646887) (lf 7084261376612771282968) (lf 15503646887) (lf 15503646887)) (node (lf 125907840344261) (lf 1062965519932293132) (lf 125907840344261) (lf 125907840344261)) (node (lf 942147) (lf 7674611224670521081870) (lf 942147) (lf 942147))) (node (node (lf 113810124972175) (lf 1008913528579162128) (lf 113810124972175) (lf 113810124972175)) (node (lf 1062944631225090188) (lf 954862082686615580) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 59928551661581) (lf 116009617260582) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846266603) (lf 936838893184614436) (lf 16846266603) (lf 16846266603))) (node (node (lf 46732801187861) (lf 864785690750451747) (lf 46732801187861) (lf 46732801187861)) (node (lf 64325255864357) (lf 8265042151815214858270) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510223377) (lf 134156392325236) (lf 6510223377) (lf 6510223377)) (node (lf 2023607) (lf 936838887815708708) (lf 2023607) (lf 2023607)))) (node (node (node (lf 1597587) (lf 3506479) (lf 1071984266609229874) (lf 1597587)) (node (lf 105014032031887) (lf 6715326490739862650896) (lf 105014032031887) (lf 105014032031887)) (node (lf 4362592311) (lf 8265042170506912530496) (lf 4362592311) (lf 4362592311)) (node (lf 1810643) (lf 7231862344203410636812) (lf 1810643) (lf 1810643))) (node (node (lf 5033271307) (lf 3539297) (lf 5033271307) (lf 5033271307)) (node (lf 1044931881714614408) (lf 8264952076524132401176) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 15503794375) (lf 1062965520066510862) (lf 15503794375) (lf 15503794375)) (node (lf 8929278100447367282850) (lf 9002866869972572291086) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 26939175837705) (lf 927848735823216664) (lf 26939175837705) (lf 26939175837705)) (node (lf 1360121175145234446) (lf 918839882200645660) (lf 1360121175145234446) (lf 1360121175145234446)) (node (lf 121510062301325) (lf 950357389721616432) (lf 121510062301325) (lf 121510062301325)) (node (lf 130307497500845) (lf 1044928582776586282) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 954862087049461892) (lf 1008905283517022260) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 31339772796967) (lf 7822239236948668891180) (lf 31339772796967) (lf 31339772796967)) (node (lf 942163) (lf 8707529810309797806088) (lf 942163) (lf 942163)) (node (lf 3129406) (lf 1071950180942954534) (lf 3129406) (lf 3129406)))) (node (node (node (lf 13221568645) (lf 3244349) (lf 1071971073274806334) (lf 13221568645)) (node (lf 123708011454609) (lf 8264952072126085890064) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115691372703) (lf 116009215262728) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510321749) (lf 7674638245168773726220) (lf 6510321749) (lf 6510321749))) (node (node (lf 42333143965709) (lf 3506545) (lf 42333143965709) (lf 42333143965709)) (node (lf 1417261) (lf 7527172385566955733016) (lf 1417261) (lf 1417261)) (node (lf 114912455614661) (lf 116009483894820) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906676933) (lf 130852622336020) (lf 15906676933) (lf 15906676933))) (node (node (lf 114909770817679) (lf 107214866432028) (lf 114909770817679) (lf 114909770817679)) (node (lf 32439284441139) (lf 6862963501421172195358) (lf 32439284441139) (lf 32439284441139)) (node (lf 1504246261309063182) (lf 1062965522482430002) (lf 1504246261309063182) (lf 1504246261309063182)) (node (lf 7047094321) (lf 129753110380600) (lf 7047094321) (lf 7047094321))) (node (node (lf 6715326495144419672198) (lf 900827140340645946) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1107989974220062870) (lf 8265096202707324796972) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9003002017000365523092) (lf 7231889363602151653384) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3178761) (lf 1071954579257966634) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10134610055) (lf 3408201) (lf 10134610055) (lf 10134610055)) (node (lf 10773348927599370608674) (lf 8265096187314162008080) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12953575585) (lf 1004380791624548364) (lf 12953575585) (lf 12953575585)) (node (lf 1826975) (lf 720657313769357326) (lf 1826975) (lf 1826975))) (node (node (lf 7527046280383705464964) (lf 3473791) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7315234853) (lf 1008893184392282140) (lf 7315234853) (lf 7315234853)) (node (lf 5302231115) (lf 134154579869812) (lf 5302231115) (lf 5302231115)) (node (lf 9076870068535266164902) (lf 8707664924895688933396) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7674638256168252833928) (lf 810734797835231262) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8929043885775664726162) (lf 7527091324072197799966) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5436465229) (lf 950373883738456132) (lf 5436465229) (lf 5436465229)) (node (lf 7852564565) (lf 1099008062188847212) (lf 7852564565) (lf 7852564565))) (node (node (lf 972865490711134356) (lf 1008913531800387648) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 138001528610995) (lf 7822338320538517733428) (lf 138001528610995) (lf 138001528610995)) (node (lf 1728663) (lf 8707800026287440527368) (lf 1728663) (lf 1728663)) (node (lf 3195157) (lf 801737494453698608) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1138821) (lf 3309861) (lf 1071971072335282224) (lf 1138821)) (node (lf 1288046537603203086) (lf 774698303697944592) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 532525) (lf 8265006138411358617658) (lf 532525) (lf 532525)) (node (lf 1843417) (lf 792721504743063564) (lf 1843417) (lf 1843417))) (node (node (lf 9731907717) (lf 3490135) (lf 9731907717) (lf 9731907717)) (node (lf 11879637157) (lf 8264852997332330070040) (lf 11879637157) (lf 11879637157)) (node (lf 125907571875973) (lf 950340894765252622) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990885) (lf 7231916388498450808846) (lf 1990885) (lf 1990885))) (node (node (lf 7600770206283894702214) (lf 878296495538143256) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3288686607) (lf 900819985864507420) (lf 3288686607) (lf 3288686607)) (node (lf 100344827939109294114947084) (lf 950356289807319082) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943819) (lf 1098968479770247204) (lf 16040943819) (lf 16040943819))) (node (node (lf 83418980840616371656237060) (lf 918841537910636588) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 99517816152213) (lf 8265069173412979130398) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709085573321) (lf 7010393326728413020168) (lf 123709085573321) (lf 123709085573321)) (node (lf 2023657) (lf 7674701308757696561188) (lf 2023657) (lf 2023657)))) (node (node (node (lf 1409359877) (lf 3227955) (lf 1098982770468175928) (lf 1409359877)) (node (lf 8191210140627843104910) (lf 8264852992934283558928) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4228341815) (lf 7822347334334842257472) (lf 4228341815) (lf 4228341815)) (node (lf 1827027) (lf 1071946880663191564) (lf 1827027) (lf 1827027))) (node (node (lf 10403029131) (lf 3260771) (lf 10403029131) (lf 10403029131)) (node (lf 1400875) (lf 7527091320773662916632) (lf 1400875) (lf 1400875)) (node (lf 15503777927) (lf 950349691261059092) (lf 15503777927) (lf 15503777927)) (node (lf 7047258149) (lf 8707800029585975410702) (lf 7047258149) (lf 7047258149))) (node (node (lf 82209907429028706310520840) (lf 94568939094044) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 4362477585) (lf 918844280247222300) (lf 4362477585) (lf 4362477585)) (node (lf 130305886822541) (lf 950373882396278832) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307833036972) (lf 96767761121328) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 2080579607) (lf 878307492667850806) (lf 2080579607) (lf 2080579607)) (node (lf 93696104730989123407757334) (lf 7527109346167288709164) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728659) (lf 936836692550746120) (lf 1728659) (lf 1728659)) (node (lf 1835200) (lf 1071961176059396134) (lf 1835200) (lf 1835200)))) (node (node (node (lf 11074183301) (lf 3375425) (lf 1099009163713740862) (lf 11074183301)) (node (lf 1008911880453079184) (lf 7822239221555506102288) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 864796144299327646) (lf 1004396184519131144) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6241820749) (lf 9002803818478277361676) (lf 6241820749) (lf 6241820749))) (node (node (lf 81000834017446539126980612) (lf 3449251) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 59926672416811) (lf 7822347312344609701912) (lf 59926672416811) (lf 59926672416811)) (node (lf 128107132035269) (lf 116009886548010) (lf 128107132035269) (lf 128107132035269)) (node (lf 15369543845) (lf 7674584206371291693076) (lf 15369543845) (lf 15369543845))) (node (node (lf 114908697043081) (lf 109964249595932) (lf 114908697043081) (lf 114908697043081)) (node (lf 92487031301390908245950482) (lf 7822194193255813709854) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 131405666967751) (lf 116011630624824) (lf 131405666967751) (lf 131405666967751)) (node (lf 202317119488048) (lf 1062953976402378814) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 10330573011789929414664) (lf 954865386523361338) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35737953558553) (lf 7822239241346715402292) (lf 35737953558553) (lf 35737953558553)) (node (lf 974931) (lf 1071950178929688584) (lf 974931) (lf 974931)) (node (lf 3326217) (lf 1071961176327831594) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13356032135) (lf 3457357) (lf 13356032135) (lf 13356032135)) (node (lf 12148121765) (lf 819738698689249304) (lf 12148121765) (lf 12148121765)) (node (lf 565315) (lf 950349690724188172) (lf 565315) (lf 565315)) (node (lf 193520556802136) (lf 738678309348737038) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 1171471) (lf 878285499884830736) (lf 1171471) (lf 1171471)) (node (lf 97318390292621) (lf 864785690750451740) (lf 97318390292621) (lf 97318390292621)) (node (lf 15772262603) (lf 1004399484933111844) (lf 15772262603) (lf 15772262603)) (node (lf 1621353597059760200) (lf 1071961174851436564) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 10403094675) (lf 819744752982736926) (lf 10403094675) (lf 10403094675)) (node (lf 3825639475) (lf 7084387480700872769566) (lf 3825639475) (lf 3825639475)) (node (lf 44535523123217) (lf 1044951125986181200) (lf 44535523123217) (lf 44535523123217)) (node (lf 134706483601589) (lf 8560054952304818077732) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1269787) (lf 954876383787122766) (lf 1269787) (lf 1269787)) (node (lf 138001260109995) (lf 7527109351664846848054) (lf 138001260109995) (lf 138001260109995)) (node (lf 2023623) (lf 1071984263790657544) (lf 2023623) (lf 2023623)) (node (lf 3408153) (lf 936845484885475376) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1138823) (lf 3260711) (lf 9003056039848619868208) (lf 1138823)) (node (lf 10551816850382935736334) (lf 864770297587531792) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 434205) (lf 7600977394952135344186) (lf 434205) (lf 434205)) (node (lf 1777817) (lf 936836692819181580) (lf 1777817) (lf 1777817))) (node (node (lf 10268844169) (lf 3490139) (lf 10268844169) (lf 10268844169)) (node (lf 15637815463) (lf 7084324427007554584600) (lf 15637815463) (lf 15637815463)) (node (lf 7822338331541218279556) (lf 1004393985898496014) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990887) (lf 9002803819577788989454) (lf 1990887) (lf 1990887))) (node (node (lf 927828394254614662) (lf 819738698689306648) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 4228210727) (lf 1008906378532012060) (lf 4228210727) (lf 4228210727)) (node (lf 114912724082829) (lf 950363986388828202) (lf 114912724082829) (lf 114912724082829)) (node (lf 9224444023324234301610) (lf 1062940782262845478) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 99516071190661) (lf 819754099167117364) (lf 99516071190661) (lf 99516071190661)) (node (lf 99517749035156) (lf 7084360466799689891884) (lf 99517749035156) (lf 99517749035156)) (node (lf 114912724066449) (lf 6493893499862860808200) (lf 114912724066449) (lf 114912724066449)) (node (lf 135256306680024) (lf 8560172045895129923620) (lf 135256306680024) (lf 135256306680024)))) (node (node (node (lf 2483134469) (lf 3522871) (lf 1098992666072973368) (lf 2483134469)) (node (lf 106113677910169) (lf 7084324422609508073488) (lf 106113677910169) (lf 106113677910169)) (node (lf 516155) (lf 7822338331533634011208) (lf 516155) (lf 516155)) (node (lf 1728715) (lf 7010528436916257636364) (lf 1728715) (lf 1728715))) (node (node (lf 11476787339) (lf 3211625) (lf 11476787339) (lf 11476787339)) (node (lf 129205167038635) (lf 7379535382582227583000) (lf 129205167038635) (lf 129205167038635)) (node (lf 57729796874309) (lf 950357387842568212) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852564549) (lf 1071986463216599054) (lf 7852564549) (lf 7852564549))) (node (node (lf 79724190736521) (lf 107214463729692) (lf 79724190736521) (lf 79724190736521)) (node (lf 3288702993) (lf 927853678659469340) (lf 3288702993) (lf 3288702993)) (node (lf 8707800064226900869260) (lf 1062965522348212272) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040935654) (lf 1062946279820984368) (lf 16040935654) (lf 16040935654))) (node (node (lf 10671562903) (lf 927841589735833654) (lf 10671562903) (lf 10671562903)) (node (lf 135802505322675) (lf 7527136367765052981292) (lf 135802505322675) (lf 135802505322675)) (node (lf 102762089264516544363790356) (lf 6272631650169745866760) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 3219847) (lf 1071984265803923494) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1105927) (lf 3547567) (lf 8707908152260916215888) (lf 1105927)) (node (lf 352291) (lf 7822257235954015617040) (lf 352291) (lf 352291)) (node (lf 1581121) (lf 950367282642059272) (lf 1581121) (lf 1581121)) (node (lf 6241755165) (lf 7674728317161321299980) (lf 6241755165) (lf 6241755165))) (node (node (lf 112709673787531) (lf 3391869) (lf 112709673787531) (lf 112709673787531)) (node (lf 7315234859) (lf 810734797835190300) (lf 7315234859) (lf 7315234859)) (node (lf 128107132035209) (lf 122608298491966) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040927463) (lf 8707628896098669903892) (lf 16040927463) (lf 16040927463))) (node (node (lf 97317584773257) (lf 116559171977244) (lf 97317584773257) (lf 97317584773257)) (node (lf 133602945179827) (lf 7084360459103108497438) (lf 133602945179827) (lf 133602945179827)) (node (lf 131405532717199) (lf 134154579509304) (lf 131405532717199) (lf 131405532717199)) (node (lf 13651122103080490516530) (lf 130855038353476) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 88520954929301) (lf 900825483422728227) (lf 88520954929301) (lf 88520954929301)) (node (lf 11511056563710617616408) (lf 7822257255745224917044) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 12618104419557378146326) (lf 8707655911099364409352) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 3293453) (lf 8560226092389193351210) (lf 3293453) (lf 3293453)))) (node (node (node (lf 40133852209159) (lf 3440975) (lf 40133852209159) (lf 40133852209159)) (node (lf 15369412773) (lf 918817891967795224) (lf 15369412773) (lf 15369412773)) (node (lf 1663171) (lf 950352989259120652) (lf 1663171) (lf 1663171)) (node (lf 15101304993) (lf 1044923084010487822) (lf 15101304993) (lf 15101304993))) (node (node (lf 5301739535) (lf 810737552788455440) (lf 5301739535) (lf 5301739535)) (node (lf 130303739125901) (lf 954857684640038940) (lf 130303739125901) (lf 130303739125901)) (node (lf 15772246155) (lf 950373881590972452) (lf 15772246155) (lf 15772246155)) (node (lf 15638241481) (lf 1071984264595963924) (lf 15638241481) (lf 15638241481))) (node (node (lf 7748434236364146507923) (lf 864780749256523806) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3557187621) (lf 7822257243650597011486) (lf 3557187621) (lf 3557187621)) (node (lf 5436448841) (lf 130856850686032) (lf 5436448841) (lf 5436448841)) (node (lf 134705544077493) (lf 7231916400593078714404) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 2080595979) (lf 684626310076760080) (lf 2080595979) (lf 2080595979)) (node (lf 1126004372998013082) (lf 7527136373262611120182) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1777753) (lf 7010402336126691033100) (lf 1777753) (lf 1777753)) (node (lf 3440925) (lf 7231979457584931782704) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1204363) (lf 3244331) (lf 855781789896474674) (lf 1204363)) (node (lf 88521357582479) (lf 954842291477118992) (lf 88521357582479) (lf 88521357582479)) (node (lf 4362592315) (lf 8265096210403906191418) (lf 4362592315) (lf 4362592315)) (node (lf 679963) (lf 1098966279404814348) (lf 679963) (lf 679963))) (node (node (lf 7379382255801213173892) (lf 3440993) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15637717129) (lf 6862999526919656341528) (lf 15637717129) (lf 15637717129)) (node (lf 1630279) (lf 950357387439915022) (lf 1630279) (lf 1630279)) (node (lf 1925315) (lf 130851413622798) (lf 1925315) (lf 1925315))) (node (node (lf 44531361898509) (lf 864780748853870616) (lf 44531361898509) (lf 44531361898509)) (node (lf 1360121175547920422) (lf 927843783054671900) (lf 1360121175547920422) (lf 1360121175547920422)) (node (lf 121510062301381) (lf 1062965521945559082) (lf 121510062301381) (lf 121510062301381)) (node (lf 893005) (lf 93469226237994) (lf 893005) (lf 893005))) (node (node (lf 810731505810817156) (lf 837768491234181172) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1098977826827436180) (lf 6863008545114027376684) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1008921229322190992) (lf 1071934785766670344) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 958573) (lf 9002947946860493013028) (lf 958573) (lf 958573)))) (node (node (node (lf 4630814725) (lf 3277113) (lf 1099008059235991608) (lf 4630814725)) (node (lf 123708011454623) (lf 6862999522521609830416) (lf 123708011454623) (lf 123708011454623)) (node (lf 4228309023) (lf 8265096220299510841420) (lf 4228309023) (lf 4228309023)) (node (lf 1663131) (lf 1071950179198124044) (lf 1663131) (lf 1663131))) (node (node (lf 7453250302387237781643) (lf 3375473) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1053944578930204834) (lf 7379562404179991855128) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 99135754527527676485877828) (lf 1044951121959649300) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443580645) (lf 87970862792724) (lf 16443580645) (lf 16443580645))) (node (node (lf 88520417992841) (lf 107214597963804) (lf 88520417992841) (lf 88520417992841)) (node (lf 106114751766673) (lf 1008919572671741980) (lf 106114751766673) (lf 106114751766673)) (node (lf 1695823) (lf 1098994319367241776) (lf 1695823) (lf 1695823)) (node (lf 131407344877774) (lf 1062947379332612146) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 12282159251) (lf 954870335600754742) (lf 12282159251) (lf 12282159251)) (node (lf 855784546461073558) (lf 8265042159511796252716) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9003002018649834406084) (lf 8707601867903835865096) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3293443) (lf 8560081977201117233194) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9597689991) (lf 3260741) (lf 9003074071839315427408) (lf 9597689991)) (node (lf 1400995) (lf 7600923328666862616592) (lf 1400995) (lf 1400995)) (node (lf 4362543153) (lf 1062965519663857672) (lf 4362543153) (lf 4362543153)) (node (lf 14832804045) (lf 1071971069919363084) (lf 14832804045) (lf 14832804045))) (node (node (lf 112711552868493) (lf 3359103) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288702989) (lf 900806791724777500) (lf 3288702989) (lf 3288702989)) (node (lf 8560262138234951729288) (lf 129756533358700) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577847527) (lf 8707655917696434176020) (lf 16577847527) (lf 16577847527))) (node (node (lf 7674566190327676371080) (lf 123151745310748) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 133603213631667) (lf 8264952079822667284510) (lf 133603213631667) (lf 133603213631667)) (node (lf 8781650092566125297806) (lf 1062965523287736382) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9224480056519836713138) (lf 1098992669026058320) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 119307817394325) (lf 918839888039215168) (lf 119307817394325) (lf 119307817394325)) (node (lf 4228341803) (lf 7600923348458071916596) (lf 4228341803) (lf 4228341803)) (node (lf 2023641) (lf 7674701293364533772296) (lf 2023641) (lf 2023641)) (node (lf 3457297) (lf 8707908131370195288106) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9740205138888510980100) (lf 3375445) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1368103) (lf 6346391613663047041048) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 950357387305697292) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8302034753247350751392) (lf 8707601871202370748430) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 87420906365067) (lf 837748700024881168) (lf 87420906365067) (lf 87420906365067)) (node (lf 130303739076749) (lf 864790088797028380) (lf 130303739076749) (lf 130303739076749)) (node (lf 42336231399437) (lf 130856045019172) (lf 42336231399437) (lf 42336231399437)) (node (lf 1925227) (lf 765702107344224292) (lf 1925227) (lf 1925227))) (node (node (lf 29139004497941) (lf 927848736225869854) (lf 29139004497941) (lf 29139004497941)) (node (lf 3825639461) (lf 7600923336363444011038) (lf 3825639461) (lf 3825639461)) (node (lf 5436448785) (lf 130857454788712) (lf 5436448785) (lf 5436448785)) (node (lf 974951) (lf 1071953479343669284) (lf 974951) (lf 974951))) (node (node (lf 12550660251) (lf 6715299469142098378768) (lf 12550660251) (lf 12550660251)) (node (lf 4362559533) (lf 7527172402059630149686) (lf 4362559533) (lf 4362559533)) (node (lf 6510288969) (lf 6272559594774731063308) (lf 6510288969) (lf 6510288969)) (node (lf 3440927) (lf 1071961176730484784) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 155659) (lf 3195173) (lf 1071964475265417264) (lf 155659)) (node (lf 1946329101) (lf 7822104113566684741648) (lf 1946329101) (lf 1946329101)) (node (lf 483373) (lf 7527136375461634375738) (lf 483373) (lf 483373)) (node (lf 1777877) (lf 738678309214519308) (lf 1777877) (lf 1777877))) (node (node (lf 110511187370119) (lf 3539285) (lf 110511187370119) (lf 110511187370119)) (node (lf 15503515783) (lf 7379409281792660979736) (lf 15503515783) (lf 15503515783)) (node (lf 112713432342661) (lf 130856044822540) (lf 112713432342661) (lf 112713432342661)) (node (lf 106994141370981130044981282) (lf 1071950179332341774) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 113810124955787) (lf 89620398440472) (lf 113810124955787) (lf 113810124955787)) (node (lf 1062946280693858444) (lf 1008905279020367900) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 100344827939109294114947140) (lf 1044951123167608870) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726091) (lf 1044925284241702948) (lf 15906726091) (lf 15906726091))) (node (node (lf 83417800140907063963435012) (lf 864785697394393132) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3557072917) (lf 7822338308443889827870) (lf 3557072917) (lf 3557072917)) (node (lf 114912858317001) (lf 5239505895649074839560) (lf 114912858317001) (lf 114912858317001)) (node (lf 16577880247) (lf 1062939679261130788) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 7158066364012550996100) (lf 3522863) (lf 1071986465632518194) (lf 7158066364012550996100)) (node (lf 105014031999119) (lf 6862900443329807499280) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362592287) (lf 7600977398250670227520) (lf 4362592287) (lf 4362592287)) (node (lf 1810635) (lf 7674584201973245181964) (lf 1810635) (lf 1810635))) (node (node (lf 2885804043) (lf 3162467) (lf 2885804043) (lf 2885804043)) (node (lf 127554490237064) (lf 6863008534118911098904) (lf 127554490237064) (lf 127554490237064)) (node (lf 13490512007) (lf 130856044838926) (lf 13490512007) (lf 13490512007)) (node (lf 1876069) (lf 7674728318260832927758) (lf 1876069) (lf 1876069))) (node (node (lf 44531361882121) (lf 954870333587488792) (lf 44531361882121) (lf 44531361882121)) (node (lf 1450033) (lf 927847081589604380) (lf 1450033) (lf 1450033)) (node (lf 130306155323533) (lf 116010288349232) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307833233612) (lf 1062942981286101034) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 954862087250813060) (lf 1008913530995081268) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 34638441930791) (lf 8264961094718503436332) (lf 34638441930791) (lf 34638441930791)) (node (lf 1745107) (lf 765699906710355976) (lf 1745107) (lf 1745107)) (node (lf 25636552766) (lf 1071953479477887014) (lf 25636552766) (lf 25636552766)))) (node (node (node (lf 10000375941) (lf 3277117) (lf 9002947961154144174142) (lf 10000375941)) (node (lf 864779649745617040) (lf 6863008529720864587792) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 105015911309471) (lf 950350789967396872) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510321741) (lf 8560081960708442816524) (lf 6510321741) (lf 6510321741))) (node (node (lf 42334217707533) (lf 3539313) (lf 42334217707533) (lf 42334217707533)) (node (lf 26941055131685) (lf 7600959361861928157208) (lf 26941055131685) (lf 26941055131685)) (node (lf 128106595147973) (lf 122606553661476) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906676901) (lf 1098966279941685268) (lf 15906676901) (lf 15906676901))) (node (node (lf 114910844559503) (lf 105564055535644) (lf 114910844559503) (lf 114910844559503)) (node (lf 63225610018867) (lf 7084324430306089467934) (lf 63225610018867) (lf 63225610018867)) (node (lf 1504246261309030414) (lf 130856045133874) (lf 1504246261309030414) (lf 1504246261309030414)) (node (lf 202317388120144) (lf 15973220408) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 1253401) (lf 918841538850160698) (lf 1253401) (lf 1253401)) (node (lf 9076653868811560468630) (lf 6863008549512073887796) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 729159) (lf 7674611221371986198536) (lf 729159) (lf 729159)) (node (lf 3211529) (lf 130853292671018) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208351879) (lf 3424585) (lf 11208351879) (lf 11208351879)) (node (lf 10773348923200854310916) (lf 711652306021744664) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12953460897) (lf 950340894631034892) (lf 12953460897) (lf 12953460897)) (node (lf 1843297) (lf 6272559595874242691086) (lf 1843297) (lf 1843297))) (node (node (lf 918828891648401546) (lf 3506559) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 59926403915789) (lf 810742494416699420) (lf 59926403915789) (lf 59926403915789)) (node (lf 7181295691) (lf 950352990869733412) (lf 7181295691) (lf 7181295691)) (node (lf 1908841) (lf 936830091722686484) (lf 1908841) (lf 1908841))) (node (node (lf 1204243) (lf 810734798842003486) (lf 1204243) (lf 1204243)) (node (lf 8929061900174174208146) (lf 7600878300367170224158) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 44535523155985) (lf 1062965523690389572) (lf 44535523155985) (lf 44535523155985)) (node (lf 7852433461) (lf 134156391809140) (lf 7852433461) (lf 7852433461))) (node (node (lf 972861642219094152) (lf 927851487487967304) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105015911211163) (lf 8265096207105371308084) (lf 105015911211163) (lf 105015911211163)) (node (lf 1827015) (lf 1071971069650927624) (lf 1827015) (lf 1827015)) (node (lf 3277077) (lf 7010564485504485965872) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204357) (lf 3326245) (lf 9002947953457562779696) (lf 1204357)) (node (lf 1288063580369010710) (lf 810727101253779472) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 532509) (lf 7527172404258653405242) (lf 532509) (lf 532509)) (node (lf 15101272217) (lf 87970325921804) (lf 15101272217) (lf 15101272217))) (node (node (lf 110510650499205) (lf 3359067) (lf 110510650499205) (lf 110510650499205)) (node (lf 11208532105) (lf 6641602569237720039448) (lf 11208532105) (lf 11208532105)) (node (lf 125908377247941) (lf 116009215311886) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876163) (lf 7674638246268285353998) (lf 1876163) (lf 1876163))) (node (node (lf 927820697673220230) (lf 810731499300347928) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 4228259879) (lf 918834384642424860) (lf 4228259879) (lf 4228259879)) (node (lf 100344827939109294114897932) (lf 1004399485335765034) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040943787) (lf 765703206855852070) (lf 16040943787) (lf 16040943787))) (node (node (lf 99516071190675) (lf 1008900885470511148) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702322573477) (lf 8265096195010743402526) (lf 134702322573477) (lf 134702322573477)) (node (lf 114912858284177) (lf 7674476113383164837896) (lf 114912858284177) (lf 114912858284177)) (node (lf 2007273) (lf 8707718976887310499876) (lf 2007273) (lf 2007273)))) (node (node (node (lf 2483101701) (lf 3277107) (lf 1044949469739221048) (lf 2483101701)) (node (lf 8191210140627843072142) (lf 6641602564839673528336) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 34638576148511) (lf 8265069192104676802624) (lf 34638576148511) (lf 34638576148511)) (node (lf 1827019) (lf 8707610877302113878028) (lf 1827019) (lf 1827019))) (node (node (lf 11476770955) (lf 3309923) (lf 11476770955) (lf 11476770955)) (node (lf 3959791659) (lf 7822239225953552613400) (lf 3959791659) (lf 3959791659)) (node (lf 8486430125394151096454) (lf 950350790772703252) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852630117) (lf 1071971070053580814) (lf 7852630117) (lf 7852630117))) (node (node (lf 10035389090457605750796) (lf 94562496643100) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 532529) (lf 927851479636181020) (lf 532529) (lf 532529)) (node (lf 130306960629901) (lf 1004417077924724784) (lf 130306960629901) (lf 130306960629901)) (node (lf 1067481769849749676) (lf 855780696961564720) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 3691192343) (lf 900819985864507427) (lf 3691192343) (lf 3691192343)) (node (lf 93696104730988573316399126) (lf 7822257251347178405932) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1744981) (lf 1062937482117349384) (lf 1744981) (lf 1744981)) (node (lf 3162371) (lf 8707800042780114944038) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221666949) (lf 3440961) (lf 8707800059272789360708) (lf 13221666949)) (node (lf 1008911880453030032) (lf 8264961079325340647440) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 105565935583390) (lf 950356287525617672) (lf 105565935583390) (lf 105565935583390)) (node (lf 761941) (lf 8707664920497642422284) (lf 761941) (lf 761941))) (node (node (lf 81000834017453136196747268) (lf 3187075) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 3020251173) (lf 8265069170114444247064) (lf 3020251173) (lf 3020251173)) (node (lf 114912455598217) (lf 122606956314666) (lf 114912455598217) (lf 114912455598217)) (node (lf 9003074085041038983332) (lf 8707601874500905631764) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 97317584773261) (lf 112161125400604) (lf 97317584773261) (lf 97317584773261)) (node (lf 92487031319405306755432466) (lf 8264916051025648255006) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 114912858267791) (lf 127557509644344) (lf 114912858267791) (lf 114912858267791)) (node (lf 1657384043480219696) (lf 130854635700286) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 10330573028832560988180) (lf 954865381221621818) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35737953542169) (lf 8264961099116549947444) (lf 35737953542169) (lf 35737953542169)) (node (lf 974919) (lf 7231916385199915925512) (lf 974919) (lf 974919)) (node (lf 3178765) (lf 7674728333653995716650) (lf 3178765) (lf 3178765)))) (node (node (node (lf 7305658333200028598407) (lf 3490125) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11611185285) (lf 837753097467166744) (lf 11611185285) (lf 11611185285)) (node (lf 614467) (lf 1004392886252634124) (lf 614467) (lf 614467)) (node (lf 193520556802128) (lf 765699907113009166) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 1140973579) (lf 89619861569552) (lf 1140973579) (lf 1140973579)) (node (lf 130304007577771) (lf 900814488306286620) (lf 130304007577771) (lf 130304007577771)) (node (lf 13758980235) (lf 950357388916310052) (lf 13758980235) (lf 13758980235)) (node (lf 15638257865) (lf 8560226080294565445652) (lf 15638257865) (lf 15638257865))) (node (node (lf 12013707411) (lf 878301993499017246) (lf 12013707411) (lf 12013707411)) (node (lf 31339638579237) (lf 7379535385880762466334) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510223439) (lf 1062965524495695952) (lf 6510223439) (lf 6510223439)) (node (lf 16443547861) (lf 8707628904894762926116) (lf 16443547861) (lf 16443547861))) (node (node (lf 2080612379) (lf 1008919579315667022) (lf 2080612379) (lf 2080612379)) (node (lf 855786745484361882) (lf 7822257256844736544822) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1630359) (lf 1071986462813945864) (lf 1630359) (lf 1630359)) (node (lf 3424537) (lf 1044931877552980016) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1204359) (lf 3309863) (lf 1071986465498300464) (lf 1204359)) (node (lf 88521357615255) (lf 900799095143366672) (lf 88521357615255) (lf 88521357615255)) (node (lf 368669) (lf 7822338323837052616762) (lf 368669) (lf 368669)) (node (lf 761931) (lf 1044923083876270092) (lf 761931) (lf 761931))) (node (node (lf 110511187435657) (lf 3318163) (lf 110511187435657) (lf 110511187435657)) (node (lf 15637733513) (lf 7822194189957278826520) (lf 15637733513) (lf 15637733513)) (node (lf 8412634141899923931268) (lf 950352989393338382) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892547) (lf 7674647253467540111374) (lf 1892547) (lf 1892547))) (node (node (lf 1187857) (lf 878301993096364056) (lf 1187857) (lf 1187857)) (node (lf 2886000655) (lf 864793387331960860) (lf 2886000655) (lf 2886000655)) (node (lf 130305886871749) (lf 950367284923760682) (lf 130305886871749) (lf 130305886871749)) (node (lf 1941613) (lf 130853025087526) (lf 1941613) (lf 1941613))) (node (node (lf 117108257235077) (lf 819754092724666420) (lf 117108257235077) (lf 117108257235077)) (node (lf 134152566751396) (lf 7527082324569524437036) (lf 134152566751396) (lf 134152566751396)) (node (lf 123709085556881) (lf 7010402333927667777544) (lf 123709085556881) (lf 123709085556881)) (node (lf 16846315707) (lf 8560226089090658467876) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 4630618117) (lf 3178809) (lf 1062977062656868408) (lf 4630618117)) (node (lf 123705863954585) (lf 7600833256674315042832) (lf 123705863954585) (lf 123705863954585)) (node (lf 4228341791) (lf 8265060189303468556360) (lf 4228341791) (lf 4228341791)) (node (lf 2056403) (lf 7231889365801174908940) (lf 2056403) (lf 2056403))) (node (node (lf 13624270987) (lf 3342697) (lf 13624270987) (lf 13624270987)) (node (lf 129204227498123) (lf 7527109335172172431384) (lf 129204227498123) (lf 129204227498123)) (node (lf 44535120437257) (lf 116008409301012) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852564517) (lf 1099009160492515342) (lf 7852564517) (lf 7852564517))) (node (node (lf 88520417992845) (lf 100059182293020) (lf 88520417992845) (lf 88520417992845)) (node (lf 4362477585) (lf 954875276826345500) (lf 4362477585) (lf 4362477585)) (node (lf 8707854109071898132620) (lf 1062972119417978928) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131407344877774) (lf 130853696176176) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 10268893319) (lf 927848737836482614) (lf 10268893319) (lf 10268893319)) (node (lf 100617327796375) (lf 7600923344060025405484) (lf 100617327796375) (lf 100617327796375)) (node (lf 102762974726248130400632852) (lf 7231862342004387381256) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3227907) (lf 1071986464827211814) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1006706695) (lf 3178821) (lf 1071984268622495824) (lf 1006706695)) (node (lf 417827) (lf 8264979093723850162192) (lf 417827) (lf 417827)) (node (lf 4362592313) (lf 950373879711924232) (lf 4362592313) (lf 4362592313)) (node (lf 761885) (lf 8707745985290935238668) (lf 761885) (lf 761885))) (node (node (lf 112711552835723) (lf 3416479) (lf 112711552835723) (lf 112711552835723)) (node (lf 59926403964941) (lf 819741997224149020) (lf 59926403964941) (lf 59926403964941)) (node (lf 8560262142083443769540) (lf 116011631378500) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577798375) (lf 6567833605142233874452) (lf 16577798375) (lf 16577798375))) (node (node (lf 114909770817673) (lf 116561319460892) (lf 114909770817673) (lf 114909770817673)) (node (lf 102816485367955) (lf 7379508364282998194206) (lf 102816485367955) (lf 102816485367955)) (node (lf 131405532684431) (lf 950367286265937982) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846332147) (lf 1044949473497514064) (lf 16846332147) (lf 16846332147))) (node (node (lf 84122774184073) (lf 900825489529700416) (lf 84122774184073) (lf 84122774184073)) (node (lf 1405158271937314840) (lf 8264979113515059462196) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1777875) (lf 1071953477464621064) (lf 1777875) (lf 1777875)) (node (lf 3326221) (lf 8707800044979138199594) (lf 3326221) (lf 3326221)))) (node (node (node (lf 40133852209157) (lf 3457359) (lf 40133852209157) (lf 40133852209157)) (node (lf 99517413499013) (lf 927825091356753944) (lf 99517413499013) (lf 99517413499013)) (node (lf 1613893) (lf 1004396184787566604) (lf 1613893) (lf 1613893)) (node (lf 15101272273) (lf 1062937482520002574) (lf 15101272273) (lf 15101272273))) (node (node (lf 2080497671) (lf 878300893047848976) (lf 2080497671) (lf 2080497671)) (node (lf 97318390243469) (lf 1008900880973791260) (lf 97318390243469) (lf 97318390243469)) (node (lf 8634004080183119200394) (lf 1044951123033391140) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1908965) (lf 9003056024455457079316) (lf 1908965) (lf 1908965))) (node (node (lf 1220629) (lf 878307491057238046) (lf 1220629) (lf 1220629)) (node (lf 3557187605) (lf 8264979101420431556638) (lf 3557187605) (lf 3557187605)) (node (lf 44535388905489) (lf 1098994321514725456) (lf 44535388905489) (lf 44535388905489)) (node (lf 1103514964915290292) (lf 7674638258362913259556) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 3959676955) (lf 5829855753602429288464) (lf 3959676955) (lf 3959676955)) (node (lf 1126002723126591642) (lf 7600923349557583544374) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510288981) (lf 7674485122781442850828) (lf 6510288981) (lf 6510288981)) (node (lf 3473693) (lf 7674701315354766327856) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1335435) (lf 3326251) (lf 130853829541938) (lf 1335435)) (node (lf 105014166282391) (lf 1008885487810871312) (lf 105014166282391) (lf 105014166282391)) (node (lf 4362592315) (lf 7527172407557188288576) (lf 4362592315) (lf 4362592315)) (node (lf 614427) (lf 6272631652368769122316) (lf 614427) (lf 614427))) (node (node (lf 1138699) (lf 3473761) (lf 1138699) (lf 1138699)) (node (lf 15637815433) (lf 7084360455804573614104) (lf 15637815433) (lf 15637815433)) (node (lf 5302198343) (lf 116008006647822) (lf 5302198343) (lf 5302198343)) (node (lf 1925283) (lf 7674701296663068655630) (lf 1925283) (lf 1925283))) (node (node (lf 26939175854089) (lf 878307490654584856) (lf 26939175854089) (lf 26939175854089)) (node (lf 1360113478563840014) (lf 954865381221548060) (lf 1360113478563840014) (lf 1360113478563840014)) (node (lf 130306155323589) (lf 130856045068330) (lf 130306155323589) (lf 130306155323589)) (node (lf 892973) (lf 855777398426681386) (lf 892973) (lf 892973))) (node (node (lf 954846693886673028) (lf 864790095440904244) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 134152566636692) (lf 7084369473998944649260) (lf 134152566636692) (lf 134152566636692)) (node (lf 1008921229322158224) (lf 720657313366704136) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 208914994790492) (lf 8707908128071660404772) (lf 208914994790492) (lf 208914994790492)))) (node (node (node (lf 9463472261) (lf 3309881) (lf 7674728344649111994430) (lf 9463472261)) (node (lf 106113677861009) (lf 7084360451406527102992) (lf 106113677861009) (lf 106113677861009)) (node (lf 516127) (lf 950336496316022792) (lf 516127) (lf 516127)) (node (lf 2056347) (lf 9002776796880513089548) (lf 2056347) (lf 2056347))) (node (node (lf 1155085) (lf 3408241) (lf 1155085) (lf 1155085)) (node (lf 1053936882281627786) (lf 7527136356769936703512) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 99135164195684672269221896) (lf 1062965520469164052) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638241477) (lf 882793497827508244) (lf 15638241477) (lf 15638241477))) (node (node (lf 97316511015049) (lf 102258473984028) (lf 97316511015049) (lf 97316511015049)) (node (lf 12953460881) (lf 1008922871206674460) (lf 12953460881) (lf 12953460881)) (node (lf 44535523139599) (lf 950367285460631602) (lf 44535523139599) (lf 44535523139599)) (node (lf 7315726417) (lf 130853830393906) (lf 7315726417) (lf 7315726417))) (node (node (lf 10671546503) (lf 1008913531129298998) (lf 10671546503) (lf 10671546503)) (node (lf 1107989974220161190) (lf 7822338316140471222316) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8117540287063797563540) (lf 7674593206973476683784) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3318163) (lf 8707655929791062081578) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10134560903) (lf 3293509) (lf 1099009164921700432) (lf 10134560903)) (node (lf 1466531) (lf 7822284257551779889168) (lf 1466531) (lf 1466531)) (node (lf 1441187619047669808) (lf 130856044789768) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 123160135106764) (lf 1071984264059093004) (lf 123160135106764) (lf 123160135106764))) (node (node (lf 112711552835717) (lf 3383707) (lf 112711552835717) (lf 112711552835717)) (node (lf 7315267629) (lf 918821190502694940) (lf 7315267629) (lf 7315267629)) (node (lf 8560262142083443769480) (lf 129757338665068) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040911047) (lf 1071953478269927444) (lf 16040911047) (lf 16040911047))) (node (node (lf 7674638247921714299016) (lf 123158389325852) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 133603213598867) (lf 6863008537417445982238) (lf 133603213598867) (lf 133603213598867)) (node (lf 8781650092566125265038) (lf 130856045232190) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2007157) (lf 1062977066146562152) (lf 2007157) (lf 2007157))) (node (node (lf 119307817394313) (lf 918841539252813888) (lf 119307817394313) (lf 119307817394313)) (node (lf 3959840811) (lf 7822284277342989189172) (lf 3959840811) (lf 3959840811)) (node (lf 1777815) (lf 7674728314962298044424) (lf 1777815) (lf 1777815)) (node (lf 3490065) (lf 1071984266072358954) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9740205143286557491204) (lf 3391829) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 6912663591) (lf 6641539518842936737816) (lf 6912663591) (lf 6912663591)) (node (lf 97926681115941660810297348) (lf 116007872430092) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 843877) (lf 1071946880797409294) (lf 843877) (lf 843877))) (node (node (lf 113809185431691) (lf 878304191582781456) (lf 113809185431691) (lf 113809185431691)) (node (lf 792728653582860428) (lf 900818886352863260) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 59928820162629) (lf 950352991003951142) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315742763) (lf 792723705108496420) (lf 7315742763) (lf 7315742763))) (node (node (lf 46731190542357) (lf 954870333990141982) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825639445) (lf 7822284265248361283614) (lf 3825639445) (lf 3825639445)) (node (lf 6510223433) (lf 130857723125868) (lf 6510223433) (lf 6510223433)) (node (lf 974903) (lf 801730897383931940) (lf 974903) (lf 974903))) (node (node (lf 12550627475) (lf 6862873421732043227152) (lf 12550627475) (lf 12550627475)) (node (lf 532539) (lf 7822338321638029361206) (lf 532539) (lf 532539)) (node (lf 6510288921) (lf 6493920523659648335884) (lf 6510288921) (lf 6510288921)) (node (lf 3473695) (lf 9002866888664269963312) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3227941) (lf 8560226095687728234544) (lf 77978150488493595035746308)) (node (lf 10478164980977407000588) (lf 8264825971336519286800) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 483357) (lf 7600923351756606799930) (lf 483357) (lf 483357)) (node (lf 14564368537) (lf 747685508469276684) (lf 14564368537) (lf 14564368537))) (node (node (lf 13490004103) (lf 3359063) (lf 13490004103) (lf 13490004103)) (node (lf 127005875298439) (lf 7526983234382605828120) (lf 127005875298439) (lf 127005875298439)) (node (lf 125908377215173) (lf 130856850128908) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892581) (lf 9002776797980024717326) (lf 1892581) (lf 1892581))) (node (node (lf 113810124955783) (lf 107212584484888) (lf 113810124955783) (lf 113810124955783)) (node (lf 3288686631) (lf 837769590141796380) (lf 3288686631) (lf 3288686631)) (node (lf 100344237589254090412032012) (lf 1062965521677123622) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726059) (lf 1062939682751217700) (lf 15906726059) (lf 15906726059))) (node (node (lf 83418980840614172431630340) (lf 864785690951942188) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 7852171301) (lf 8265060166213724373022) (lf 7852171301) (lf 7852171301)) (node (lf 123709085573325) (lf 720652915320127496) (lf 123709085573325) (lf 123709085573325)) (node (lf 16577781943) (lf 130852890017828) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1089541) (lf 3162419) (lf 1062953972912341048) (lf 1089541)) (node (lf 8191075032088930599054) (lf 7084261372214724771856) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 532543) (lf 7822338327135587500096) (lf 532543) (lf 532543)) (node (lf 2056413) (lf 8560027917512914272268) (lf 2056413) (lf 2056413))) (node (node (lf 5033287691) (lf 3195235) (lf 5033287691) (lf 5033287691)) (node (lf 127555161342088) (lf 7084369463003828371480) (lf 127555161342088) (lf 127555161342088)) (node (lf 15503843527) (lf 130856850145294) (lf 15503843527) (lf 15503843527)) (node (lf 7315726437) (lf 1071964472983715854) (lf 7315726437) (lf 7315726437))) (node (node (lf 44533509398541) (lf 1008913529116033048) (lf 44533509398541) (lf 44533509398541)) (node (lf 3288702993) (lf 954868679756480540) (lf 3288702993) (lf 3288702993)) (node (lf 130306960629957) (lf 950363986791481392) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307833233580) (lf 130853293522986) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1237015) (lf 878304194132918326) (lf 1237015) (lf 1237015)) (node (lf 34638307680295) (lf 7084387488397454164012) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728707) (lf 792721504474628104) (lf 1728707) (lf 1728707)) (node (lf 25636552766) (lf 1071954578989531174) (lf 25636552766) (lf 25636552766)))) (node (node (node (lf 11074117765) (lf 3309885) (lf 1071984267414536254) (lf 11074117765)) (node (lf 1008894837821472912) (lf 7084369458605781860368) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 864796144299327646) (lf 1004393985495842824) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 794717) (lf 8707655913298387664908) (lf 794717) (lf 794717))) (node (node (lf 42334217805837) (lf 3391859) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288703019) (lf 8265042148516679974936) (lf 3288703019) (lf 3288703019)) (node (lf 114912455614601) (lf 116009618112550) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443547845) (lf 6567779561946705330196) (lf 16443547845) (lf 16443547845))) (node (node (lf 88520417976457) (lf 107215269134364) (lf 88520417976457) (lf 88520417976457)) (node (lf 92484965266054652776169490) (lf 7379472335485979164702) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1504245711217672206) (lf 1098994319501459506) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 202317388120112) (lf 134151156957240) (lf 202317388120112) (lf 202317388120112))) (node (node (lf 31337759301641) (lf 927848738104918074) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737953558581) (lf 7084369478396991160372) (lf 35737953558581) (lf 35737953558581)) (node (lf 974937) (lf 8560054936911655288840) (lf 974937) (lf 974937)) (node (lf 3227913) (lf 7674701312056231444522) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13355835527) (lf 3375437) (lf 13355835527) (lf 13355835527)) (node (lf 10773348927598900822020) (lf 774702701744455704) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 106115624206496) (lf 116009215295500) (lf 106115624206496) (lf 106115624206496)) (node (lf 1585320401323098192) (lf 6493920524759159963662) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 918828891447050372) (lf 3539327) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7315234829) (lf 819749693805658140) (lf 7315234829) (lf 7315234829)) (node (lf 5302214667) (lf 1004396186398179364) (lf 5302214667) (lf 5302214667)) (node (lf 7047274569) (lf 1062930883168108564) (lf 7047274569) (lf 7047274569))) (node (node (lf 3422724115) (lf 878300893987373086) (lf 3422724115) (lf 3422724115)) (node (lf 8929061901273685835922) (lf 7822239229252087496734) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53331750412361) (lf 130856045281348) (lf 53331750412361) (lf 53331750412361)) (node (lf 16443662549) (lf 6494019616045590200356) (lf 16443662549) (lf 16443662549))) (node (node (lf 972865490711134344) (lf 1008916280780783688) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 138001528610987) (lf 7084387493895012302902) (lf 138001528610987) (lf 138001528610987)) (node (lf 2023647) (lf 9002947931467330224136) (lf 2023647) (lf 2023647)) (node (lf 3293461) (lf 1071954579660619824) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1335429) (lf 3162407) (lf 8707908134668730171440) (lf 1335429)) (node (lf 1288063580369010702) (lf 819734300642738192) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 3557138461) (lf 7822320309438543102010) (lf 3557138461) (lf 3557138461)) (node (lf 1777865) (lf 855771899526365196) (lf 1777865) (lf 1777865))) (node (node (lf 10268778629) (lf 3391835) (lf 10268778629) (lf 10268778629)) (node (lf 15637733541) (lf 6715389545532692463640) (lf 15637733541) (lf 15637733541)) (node (lf 117111747289221) (lf 122606285078542) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876131) (lf 8707655914397899292686) (lf 1876131) (lf 1876131))) (node (node (lf 927828394321764490) (lf 810731500307120152) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 3288653839) (lf 927841584031383580) (lf 3288653839) (lf 3288653839)) (node (lf 114912724082885) (lf 950357389318963242) (lf 114912724082885) (lf 114912724082885)) (node (lf 16846250155) (lf 792724804620124198) (lf 16846250155) (lf 16846250155))) (node (node (lf 117108257235091) (lf 1008913530458210348) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702322573461) (lf 6715425585324827770924) (lf 134702322573461) (lf 134702322573461)) (node (lf 123709085573265) (lf 1071933686255026184) (lf 123709085573265) (lf 123709085573265)) (node (lf 2007257) (lf 1071961175925178404) (lf 2007257) (lf 2007257)))) (node (node (node (lf 4630585349) (lf 3326259) (lf 1062963868517138488) (lf 4630585349)) (node (lf 8191210140077751713934) (lf 6715389541134645952528) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228341815) (lf 8265096213702441074752) (lf 4228341815) (lf 4228341815)) (node (lf 2056415) (lf 1071947980174835724) (lf 2056415) (lf 2056415))) (node (node (lf 13624254603) (lf 3342691) (lf 13624254603) (lf 13624254603)) (node (lf 90068884532266470469812234) (lf 8264961083723387158552) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1646665) (lf 950352989795991572) (lf 1646665) (lf 1646665)) (node (lf 7315693637) (lf 9002947934765865107470) (lf 7315693637) (lf 7315693637))) (node (node (lf 10035389090457605750792) (lf 107213926793244) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 401425) (lf 954873077803057180) (lf 401425) (lf 401425)) (node (lf 8707854109071898132676) (lf 1044951123838697520) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307430383788) (lf 936845490254381104) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 3691241495) (lf 900827140072210486) (lf 3691241495) (lf 3691241495)) (node (lf 105015642841255) (lf 8264979109117012951084) (lf 105015642841255) (lf 105015642841255)) (node (lf 64327135043605) (lf 130852622237704) (lf 64327135043605) (lf 64327135043605)) (node (lf 3187075) (lf 1071971071664193574) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221798021) (lf 3473729) (lf 1071971073677459524) (lf 13221798021)) (node (lf 303139) (lf 7084387473004291375120) (lf 303139) (lf 303139)) (node (lf 105565935550622) (lf 950357387037261832) (lf 105565935550622) (lf 105565935550622)) (node (lf 6241820701) (lf 7674701295563557027852) (lf 6241820701) (lf 6241820701))) (node (node (lf 81000834017453136398098436) (lf 3219847) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 24741897609229) (lf 8265096191712208519192) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107668906181) (lf 116010289201200) (lf 128107668906181) (lf 128107668906181)) (node (lf 1892455) (lf 9002749779680795328532) (lf 1892455) (lf 1892455))) (node (node (lf 114909770817677) (lf 112163272884252) (lf 114909770817677) (lf 114909770817677)) (node (lf 102816619602099) (lf 6715425577628246376478) (lf 102816619602099) (lf 102816619602099)) (node (lf 131405666967695) (lf 129756532932664) (lf 131405666967695) (lf 131405666967695)) (node (lf 1990771) (lf 936856485370658884) (lf 1990771) (lf 1990771))) (node (node (lf 84628054252196339615170568) (lf 954870335869190202) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 11511056563710617616408) (lf 7084387492795500675124) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 581655) (lf 7674638242969750470664) (lf 581655) (lf 581655)) (node (lf 3195149) (lf 8560172049193664806954) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1122313) (lf 3359055) (lf 1122313) (lf 1122313)) (node (lf 15369347237) (lf 864774695634042904) (lf 15369347237) (lf 15369347237)) (node (lf 1614019) (lf 950350790235832332) (lf 1614019) (lf 1614019)) (node (lf 193520556769360) (lf 792721504877281294) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 2080514063) (lf 107212047613968) (lf 2080514063) (lf 2080514063)) (node (lf 95119232770189) (lf 918828887084204060) (lf 95119232770189) (lf 95119232770189)) (node (lf 15772278987) (lf 116009483042852) (lf 15772278987) (lf 15772278987)) (node (lf 1908967) (lf 8707800032884510294036) (lf 1908967) (lf 1908967))) (node (node (lf 12013723795) (lf 837759151492251678) (lf 12013723795) (lf 12013723795)) (node (lf 31339638579221) (lf 7527109338470707314718) (lf 31339638579221) (lf 31339638579221)) (node (lf 53331750412305) (lf 130855843029072) (lf 53331750412305) (lf 53331750412305)) (node (lf 16443547829) (lf 1071950180808736804) (lf 16443547829) (lf 16443547829))) (node (node (lf 3959660571) (lf 1008922875703066708) (lf 3959660571) (lf 3959660571)) (node (lf 1126004372998078634) (lf 8264979114614571089974) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 2023575) (lf 720654015100207116) (lf 2023575) (lf 2023575)) (node (lf 3375389) (lf 1062946276330897456) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1335431) (lf 3326247) (lf 9003074054247129382960) (lf 1335431)) (node (lf 88521357615247) (lf 918813493921284112) (lf 88521357615247) (lf 88521357615247)) (node (lf 11658630516849915559964) (lf 8265060181606887161914) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 761883) (lf 1062937482385784844) (lf 761883) (lf 761883))) (node (node (lf 13490069641) (lf 3375457) (lf 13490069641) (lf 13490069641)) (node (lf 11879620745) (lf 8264916047727113371672) (lf 11879620745) (lf 11879620745)) (node (lf 8412670170696942895236) (lf 1004396184921784334) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892515) (lf 1071954577378918414) (lf 1892515) (lf 1892515))) (node (node (lf 9346855575561) (lf 837753097467224088) (lf 9346855575561) (lf 9346855575561)) (node (lf 4228210703) (lf 900822184887795740) (lf 4228210703) (lf 4228210703)) (node (lf 112713566560397) (lf 950373881993625642) (lf 112713566560397) (lf 112713566560397)) (node (lf 893035) (lf 792727003643379754) (lf 893035) (lf 893035))) (node (node (lf 117110136316053) (lf 837768490630152227) (lf 117110136316053) (lf 117110136316053)) (node (lf 134152566751380) (lf 7822230229749414133804) (lf 134152566751380) (lf 134152566751380)) (node (lf 123709085524113) (lf 7231763262812585050120) (lf 123709085524113) (lf 123709085524113)) (node (lf 16846250171) (lf 8707800041680603316260) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 2483200005) (lf 3211577) (lf 130857453813816) (lf 2483200005)) (node (lf 106113677910161) (lf 8264916043329066860560) (lf 106113677910161) (lf 106113677910161)) (node (lf 4228309023) (lf 8265069196502723313736) (lf 4228309023) (lf 4228309023)) (node (lf 1728667) (lf 7674611223571009454092) (lf 1728667) (lf 1728667))) (node (node (lf 11476885643) (lf 3359083) (lf 11476885643) (lf 11476885643)) (node (lf 129205167022219) (lf 7822257240352062128152) (lf 129205167022219) (lf 129205167022219)) (node (lf 57729259970569) (lf 950367283447365652) (lf 57729259970569) (lf 57729259970569)) (node (lf 6778560549) (lf 738678309751390228) (lf 6778560549) (lf 6778560549))) (node (node (lf 97316511015053) (lf 100066497314844) (lf 97316511015053) (lf 97316511015053)) (node (lf 12953460909) (lf 1008918473160097820) (lf 12953460909) (lf 12953460909)) (node (lf 8707854107422429315212) (lf 130856045117488) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040935630) (lf 855781796473192498) (lf 16040935630) (lf 16040935630))) (node (node (lf 12282175639) (lf 954863182198259747) (lf 12282175639) (lf 12282175639)) (node (lf 105015642742935) (lf 7822284272944942678060) (lf 105015642742935) (lf 105015642742935)) (node (lf 134704738771141) (lf 7674584199774221926408) (lf 134704738771141) (lf 134704738771141)) (node (lf 3252619) (lf 7231916403891613597738) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2617319431) (lf 3195205) (lf 9003056057440805912656) (lf 2617319431)) (node (lf 1351843) (lf 7379562399781945344016) (lf 1351843) (lf 1351843)) (node (lf 4362592305) (lf 1004417075240370184) (lf 4362592305) (lf 4362592305)) (node (lf 15101305045) (lf 8560226075896518934540) (lf 15101305045) (lf 15101305045))) (node (node (lf 95117487743109) (lf 3441021) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288703013) (lf 837756396002066460) (lf 3288703013) (lf 3288703013)) (node (lf 7969930299079227113608) (lf 116012436684880) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257863) (lf 792714902036152340) (lf 15638257863) (lf 15638257863))) (node (node (lf 114910844690577) (lf 123151745048604) (lf 114910844690577) (lf 114910844690577)) (node (lf 133603213615283) (lf 7527082316872943042590) (lf 133603213615283) (lf 133603213615283)) (node (lf 8781650092566125297862) (lf 950373883335802942) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16443662515) (lf 1062963872007028816) (lf 16443662515) (lf 16443662515))) (node (node (lf 88520954929289) (lf 900825483422752832) (lf 88520954929289) (lf 88520954929289)) (node (lf 1531963) (lf 7379562419573154644020) (lf 1531963) (lf 1531963)) (node (lf 1827033) (lf 7674647250169005228040) (lf 1827033) (lf 1827033)) (node (lf 3375377) (lf 1071971071932629034) (lf 3375377) (lf 3375377)))) (node (node (node (lf 40133852274697) (lf 3490127) (lf 40133852274697) (lf 40133852274697)) (node (lf 125906229502117) (lf 954846689523630104) (lf 125906229502117) (lf 125906229502117)) (node (lf 46734412161093) (lf 950356287794053132) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101272225) (lf 130852622286862) (lf 15101272225) (lf 15101272225))) (node (node (lf 43432789794823) (lf 878301992559493136) (lf 43432789794823) (lf 43432789794823)) (node (lf 130304007577765) (lf 819754091852234780) (lf 130304007577765) (lf 130304007577765)) (node (lf 1679437) (lf 1062965521542905892) (lf 1679437) (lf 1679437)) (node (lf 15638241481) (lf 1071986463619252244) (lf 15638241481) (lf 15638241481))) (node (node (lf 46730922074131) (lf 900827138461597726) (lf 46730922074131) (lf 46730922074131)) (node (lf 7852171315) (lf 7379562407478526738462) (lf 7852171315) (lf 7852171315)) (node (lf 6510223437) (lf 1062977069569114216) (lf 6510223437) (lf 6510223437)) (node (lf 2023543) (lf 8560081973902582349860) (lf 2023543) (lf 2023543))) (node (node (lf 10671579283) (lf 6346364587667236257808) (lf 10671579283) (lf 10671579283)) (node (lf 9224227823600260169882) (lf 7822284278442500816950) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 5973385289) (lf 1071934786035105804) (lf 5973385289) (lf 5973385289)) (node (lf 3359007) (lf 8560145030894435418160) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1597579) (lf 3359023) (lf 1098976173398360114) (lf 1597579)) (node (lf 105014166282383) (lf 6346391609265000529936) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362592311) (lf 7600959383852160712768) (lf 4362592311) (lf 4362592311)) (node (lf 1558296054108602394) (lf 6493992581253686394892) (lf 1558296054108602394) (lf 1558296054108602394))) (node (node (lf 1006739467) (lf 3490145) (lf 1006739467) (lf 1006739467)) (node (lf 96768164659336) (lf 7527082313574408159256) (lf 96768164659336) (lf 96768164659336)) (node (lf 6912860231) (lf 950363984509779982) (lf 6912860231) (lf 6912860231)) (node (lf 1990851) (lf 8707718964792682594318) (lf 1990851) (lf 1990851))) (node (node (lf 44531361898505) (lf 900827138058944536) (lf 44531361898505) (lf 44531361898505)) (node (lf 1360121175547920398) (lf 1008908577555300380) (lf 1360121175547920398) (lf 1360121175547920398)) (node (lf 114912724033677) (lf 130856850374698) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315497005) (lf 882798996190953514) (lf 7315497005) (lf 7315497005))) (node (node (lf 954862087250813074) (lf 878307492533633076) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1499191) (lf 7379517379178834346028) (lf 1499191) (lf 1499191)) (node (lf 1008921229187940496) (lf 7231790284410349322248) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3129462) (lf 1071984265669705764) (lf 3129462) (lf 3129462)))) (node (node (node (lf 10000343173) (lf 3326265) (lf 8560226103384309628990) (lf 10000343173)) (node (lf 123705863905425) (lf 7600869285471334072336) (lf 123705863905425) (lf 123705863905425)) (node (lf 106115691405495) (lf 1004379691844468744) (lf 106115691405495) (lf 106115691405495)) (node (lf 9224371956932425629850) (lf 7010555458514021908492) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 15944059559947) (lf 3457393) (lf 15944059559947) (lf 15944059559947)) (node (lf 8633913990596238000266) (lf 7600923333064909127704) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99135754527527676485877768) (lf 130856044888084) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638241445) (lf 936836693356052500) (lf 15638241445) (lf 15638241445))) (node (node (lf 114908697059465) (lf 102265520603164) (lf 114908697059465) (lf 114908697059465)) (node (lf 105564995944592) (lf 6641602572536254922782) (lf 105564995944592) (lf 105564995944592)) (node (lf 1504246261309063238) (lf 950373882530496562) (lf 1504246261309063238) (lf 1504246261309063238)) (node (lf 7315726385) (lf 104464342564920) (lf 7315726385) (lf 7315726385))) (node (node (lf 12282224791) (lf 864793393975787578) (lf 12282224791) (lf 12282224791)) (node (lf 1107989974220161174) (lf 8265060173910305767468) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9003002018649834406036) (lf 1071947979906400264) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3350935) (lf 1071953479746322474) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208302727) (lf 3342661) (lf 1071986469256396904) (lf 11208302727)) (node (lf 1351717) (lf 8265006115321614434320) (lf 1351717) (lf 1351717)) (node (lf 106115691323553) (lf 130856850096136) (lf 106115691323553) (lf 106115691323553)) (node (lf 1843423) (lf 1071986463082381324) (lf 1843423) (lf 1843423))) (node (node (lf 774698310208405636) (lf 3408255) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 59926672416781) (lf 927828389891653660) (lf 59926672416781) (lf 59926672416781)) (node (lf 8560262142083443753096) (lf 15973638304) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040911015) (lf 9002803822876323872788) (lf 16040911015) (lf 16040911015))) (node (node (lf 7674638256168252850316) (lf 774708756708950046) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 6863008549520194945170) (lf 7084369466302363254814) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8781650092016033906830) (lf 130856850538558) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679253) (lf 130857454272616) (lf 7852679253) (lf 7852679253))) (node (node (lf 720660063086346376) (lf 927848738507571264) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 105015911276715) (lf 8265006135112823734324) (lf 105015911276715) (lf 105015911276715)) (node (lf 1728711) (lf 8707745983091911983112) (lf 1728711) (lf 1728711)) (node (lf 3522833) (lf 1071986465095647274) (lf 3522833) (lf 3522833)))) (node (node (node (lf 84122371432583) (lf 3424597) (lf 84122371432583) (lf 84122371432583)) (node (lf 10847144912192639614982) (lf 6715326495137909162008) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 97926681115943859833552900) (lf 950367282910494732) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 876645) (lf 1071947980309053454) (lf 876645) (lf 876645))) (node (node (lf 87420906365063) (lf 864780748316999696) (lf 87420906365063) (lf 87420906365063)) (node (lf 1062946280693907620) (lf 918833285130780700) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 44535388872717) (lf 1004396186532397094) (lf 44535388872717) (lf 44535388872717)) (node (lf 1630362445917274154) (lf 90170691354660) (lf 1630362445917274154) (lf 1630362445917274154))) (node (node (lf 46732801155093) (lf 1008913529518686238) (lf 46732801155093) (lf 46732801155093)) (node (lf 7852204085) (lf 7527172388865490616350) (lf 7852204085) (lf 7852204085)) (node (lf 53331750363153) (lf 130857723224172) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023667) (lf 1071954578855313444) (lf 2023667) (lf 2023667))) (node (node (lf 12550627467) (lf 7084234350616960499728) (lf 12550627467) (lf 12550627467)) (node (lf 3959857181) (lf 8265069186607118663734) (lf 3959857181) (lf 3959857181)) (node (lf 5973286937) (lf 7674512144379207122956) (lf 5973286937) (lf 5973286937)) (node (lf 3490079) (lf 7674728336952530599984) (lf 3490079) (lf 3490079)))))))
set_option maxRecDepth 524288 in
private def p40104 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16e48825123849e1ad41c38262a243027c08c80c8a18b01342dc81a2a1331b842f84de1809a42623a7c7010e4d062686281891b9e379436f828f1bc21cfc3a78732a23f07fc0fe8024a237366436f911780ca0a22862d0c5031242da886c05300491f3e46787cea2171a6439947ad8f5a001a862c1891b9e376422d911b221a06246e78257218a376c88b8dbd2216004c05680b31b1a05746cc81191466379438686df057610fc144511d8f5e378a862d10b0312373c05990c4a21743fc885911b8312373c1788de3222e36f4147873f1bc144660fe83f0a22f062413d82a71bca44563869082a22709441d18348a2231b14393510f9192210a886c2c30312373c12b82db058e0b746c68dc51bc602b43d7510b84ae0af2884c70f0c7d441e23791058a561262881c46b0d6616bc23f51018a4e145431f4827919a209a878c6390a6943be2378498a1bf01ac2f850d59bca36640598738915f15542f8480f919a203a40ec81d0f7f1a143df88aea18b0c446cc482d8e4a20ae38187050c7d20a638087328f7337146e790b706120ebc6ed47b783820f0a3d9c01b05620d923d8c2570d921d5c13c800d06c51d3e3808de2831337643a78da106fa0a2c0c447af8e0e0af226fc31309be3712341c7b91059137e18c90c4831336f4128874f1b4206246ec90ef1bc6137c6e282d30d06009c023804f1b1a3774299820501421abc2818b9521be03346eb87cd02ce0e8c1ee87af104e0d1a341d0f11bce43bc6f184df1b8a0b4c37e86c91b7a09443a78da10312376412b8279071a375c0b383a307ba0d1c41587b71036435415744dfa1e2379c3648dbd04a21d3c6d081891bb2095c881827905320e346f08dd702ce0e8c880809d016602b46cc8d8d00b200c426f88110f661ec441480070d060d2a881c2570016440615e90ff8e1a3792877d0f11bce1b240c490eea1e306243cd90f0a1fb11bc02786cb092943ee237804f0d96125a87cc3df0e7143ce8798daa8fcf18142e047bd8f7a1f9a87bc8cd103143d63838728a1e7050419f474f83121d3c878cde30d8a43be39390ed8e023792872c811119e20a2871c14d1b551d3e871874ea1b7004c15e474f8096062412b82790d92438229cc5dd078514ce29c86250a65062616182f705ea0ba46f18d8d1b8a1bf405090db0e9e3774365818905160a6419c83371b7a37648728da121da068c2dc90e0a1db094c0b2816d1bae0f741d182af103623241b5882b068d43ae2768534a1d3184426e50e59bb211bc6c682c302ea0814018837d21ca13dc24a84990c0613742f69095062a0c4c6d58d991bb6439e10f8244a1cb028437e8253019a1f343d78819055e0ff457d41898e9e377436582f71bc60bd46c682e91b8a436c37e82c306d2438c6d081891bae0e3487047d3912a1f4a0c4c031040a11bc050825307ba059c15788190f5e1f343f080cd031213dc2d68498a1c70e44870c79b1bcd1d3e17a8d8d05d2371405082f71bc61bf412982c30d5e140c01a874f21be375c1ee82af10321ebc3e680cd040a1e6c6d083911bcd437e01a846b07160e346d08de7040a16bc066847f21bb1f4442cc8c910b11d3e17a8d8d006a0bdc6f185030d5e11ac1748dc521b60284161825705160a6419c8dbd1bb23784368874f0f5e1f3441a8855019a11fc10285ad081a104c6d083d5038a06923a7cde31b1a140c357847508d6028437e82531032229418a82af0d0a36641eb83dd0e9e37946eb8365002a006c0b6810d1b42154c102837d0a662bfa86dc0a10dfa094c1618257001a009c0278275009637746d0846b0d5e140c10280cd0f9a1f443d787b710322164157847f07ae0f742d78dd71bce43663ab8364a1af081406650d58626376c0508d8d05ea434e0528d99026e434619f90cf88be36aa866c8c9100d432e38880b9057d43263e68855019a060c23f50c7862a3662454c7b711521a12862cd991bca02cc861c70d05791cbe32b86010cf51cae39586890e5d43063eb811191ba1fda087c10f0026044285fc0b90c7d42f60598707058142ee36f90b98e021cea85bcdbd1b9e0c1c6e250b58cbe18242cb867aa167197c2d286010be142c632f858709d21562857c0e10cb2092a856cf7909fa3dd2855c0ad05d6037a267c4cf098a17c2854c70d0e69429e1ef83670d320b0281ac70f05793fb67f687430e8240d27f6cfed0e7a3fba852c70b0e61428e1fa90a18f2e1e54351509fa0e208bc84ec1f90049426e25184a50511137e368827e89b3137c2ec84d8a13311bc2dc86c709311c2e38587090c7d425e277863f0e12157a84ac61103c9424e30881e6a1232264847c8d510f942360fc80ba8fe7193c2d9820710fe232c3f9508b8c92081c33487f111aa2262844c4e30a0d421e278855e90ef095c12c82a48f831f0443b508584822b6283dc6090b16128483c907b09ba13bc841c6d30e6542060cb81e4a0ff17443d0507d8cc2128427485850ab141ee32f858b0942157283cc4a10cbe162c2ac507789d214ba39cc70d05811cde39c86910e6d41d630981e6a0e71e841f7c7ff114223920f4c7110c7d077e0f485dd03bd0fb61f7863d07d941c60dc81f7045d41be0fd8228a0db11ac2be857708f541ae2fa86430cd541a60d7820ca0cf160c2fe866ea0cb17f433340af815602bc31f506382da0d8a830c24f04c9) (ReplayFast.packedGroup 6 0x237446d51458f0606fc89ac34f077d44be3be84230f41447644b906aa2371df421d87a0a22f11140df906ea21f17f4335510589421372469c8d511a521f639580c30e36385a260c4c110fa218e46a8862a1db184c876487f919621fa87fc5a10bea16d4848906aa1f321f446a87eaa1e741fc10650ed8466438e0d981e2a1c306dc0f150db8b4a1db438586a28fff22843ff50d5883208323f8c8d50fe1434646e884aa18f06cc83750b783fe4266279863e8e5f197c3974de783f208a2132c03b04c9376632d84810b7936f6278907898af02b486148198e1a1cca403c78121311ee634c869d02e20d921c1c04501cd0b1609b80de81d303a487c82c501d206241c18ddb075e449c6f290830551116638380ad05e60afa1c1c0e91b9e0e0c1848dc487070b140748dcf04ba0c4486a42c59bb206246db80e91b9e09741628ddb08b20dec16b8383100a233c41b830d062236f46f28d990dbe0194144839f07a1126636c9116870737640c48db706f6431a162c3d707be0f8c1f08de51bb206246db837b01d2373c6e282c5218e200c466881918aa315c24c86fb0dfa378c8a38383227a0bf224cc0e91b9e06246db8dc5058a097412782af014a42dc3dc911a87071bec37e8de304c3451439340e99bb206246db837b031236dc1c18d8d006603a424c824f1bce0f5c1ef91491b8a09840508803100e233446488190fa20abc37d86fd1bc6379486d84f70196045486850dba28a1ca26f3d0db1bce371286dc49904ba43fc15d4de781d2118424c833f1b5605046cc83151b7a37941d79127219d0ed605b863e870709741da8de704ba12641da91351b8a0e0c09b80e9093243421c1d0db1bc60ed41c190c71006233440c80e90932097462b8d99014a0c546de83af21da379436f82890e6a005403583670ab21a2c28c8728a1b71bf40c48db7076a0e0c8638803119a20640748499049e11848798d99014a0abc869c3fd080e2baa1dac0e9093237640c48db7049e0f5c1ef8dc506f60b348638803119a20641da8de30dfa434c15743b598ae315407483e307c244f424c90e301c903a61da81891b6e0b346e283b52292363424c825d031236dc05682e322390396072800b01d142be20b910f100d0ed685783b51bb612646ec81891b6e0dec22a8b93069e10e45ce44df8dbe1c3486d8288876b376c24c8dd904ba062462b84df054a11546f390af174e26241ed8dc505760ae48938013001602cc21883b5213e2d1286cc7070575137e24c825d0526137a857c4651b55379e0c4912f1b6d0e0e6ec81891b6e0e041c18da1215e379a24cc4991bc942be12e90d8893342bc6e282c305da378c1758d8d093207140c48db7049e37641bd86b1006609a440288cf106e37640c48db706f6315c8708ddb08aa0f52870c70d04ba0f7c16087330e6e02cc05c86dd0ab142be6f28339066e06248708dbd22a60c546cc82ab18aa315c8ae8701060602a46d5821f089a04241f08009215e1c2a873c701060543868708499038a0b0c6ec81891b6e0dec8638805119e20dc8738803119a206419b825d049e0a240328d99014a0c5c6ed8de508920f5c15786fb0e65439e6ec81891b6e0dec1cf83af079e11546ed50e18dbe379224cc4991b7a439c6f290cf8dbe1cca863c1891b6e093c8704499893237148a990cf218d4386131912304c21ac46f391051bc5433e86790e11b55457684182a4a2b302d42a8810922af018c2f848459172211286cc16d071e4362873c4991b8a439c6c691571b7a0c4c6ed9159062a366409b90cf22ba11141228daaa2bb36ac8adc21f0899456624c8dc522ae36f41898ddb066e36ac18a8d99043e113a8abcdd9031236dc8738d8d06f60be46f186b109323714161824f04c61bec16181891b6e093c40188cd1032455c15783d721d9455e40288cf106e37640c48db706f61a4412e80a51b320194144839f075e455a876c6fb031236dc12782af07b645646ed50e7a1ce43b46f15159875e449a8a8c24f04c1439e24c8189017a1c5418150e18282439a6eec7e51172202242ec6570b7d1ece3c185b78c1e1be43c9449985860bb41758de31b1a21748a884990eae438224cc2eb1b1a368410281891b6e093c16182ed1bc61ac40198dd906f609a440388c90fa209748ac800b003e027415a87b3019a0e7427b85031bba1b1c24c84950d4616dc25184dd0da637928acc25d0e7237928abcddb08aa0f446ec515185da378c8a8838f21c145460b682c305da378c1758d8d10ba097486c90e090bb06246db824f0d6200cc6ec837b04d2202c44a885d100e232442183d707be376c22a84170f3608146f38da1071e05b40cd819f009a45428aac0b30579454e1898ddaa2a337742d6846b0a0611fa8a7c63f015e145c073514da1ee200a8a5c89510b945260c482e11b6d451e39291458d0e1cca8a1c80f100545063559060a27f039c89ec5190a5a18fa89dc4a309b9137e26f8dbca27305b4022819aa26f1b44375512f85c20b341718d8d1b8a378c0568707225d44d605682b8a26714a431f5131895e1baa897c2eb057d44b62528024a2570284066512988d616bc23e512784ba1a4434c8289002a0d9a892c25d0026006c144869306cd43e66e7825d1b7a0c3c85b830d1b3237946ed80b321f1441636081891b6e009c01d8037006637746d08d8d08de)) (q (ReplayFast.packedGroup 6 0x484a864c7711725429e3ae879ca13f00fc02185bca12f01842f85085891a45f2840c65b09d205340a085350a62156c246874e91bb1cac38d8f5691ab1c543ce48cf83760092466c65b090216ec29985310d8213ac39348cb89ba1364918849b08ea12045da8bb309c623262b1871b0a0a14fc4378866918f1d9c86d48c188d6432245cc607244922de3808728916b198c84f47f38b421fca456c64321fd229e3309096914b097485342658d6e0992450c25b21b1137e12d84de912b181c8404893846a42121a5c25506950d2612a8348869b09541a6434784aa0d1a157c253055d11ee235847a88fb11ac23e447f88d611fa131c24f04c509a612782688b6b16842da45b18b4216c2133c24f04cd2236450888c8f6b22843da47dd91421f72003c8c9000d1f1e46487c69073232441c488f919e223a42bc8cf10ad1f8e46787e2900b233c402486b918221aa3edc8c10fb5174e46585d28ea723543a9488991aa2222434c8d510d11bfe46e86fe91172374445481f91ba207a424c8491169217e424885e8f9322543e4483b917220ea3f2c8b90fc91a1646686848f5b23343d64753918e1d4a37fc8b70dfd1a164528684912322b4342488f914e1a1230fc8910c3d2236449861e9117223430f4889911e187a2e9c8890ba51ed644585d2800f1ed400351cf83ea473a13fc6d104a3094413f524180360d922ddc6030cb616ea91fc1b30451464e32f91929bcf198c6f351038072440a24cc2590931455612d915498af096c62b50bd84b642f23d8c38d0f61426e12c909aa47b1b7c854503584b640d2843c661210d1ce612d873884f3095c13c449188de124224bc46f092d1d6e2d4875a82e716ac0b9428984b20a2215cc25b057119ee32f867a8b8716942e145bd8b4a16f22e0c5a50b8113d623984f4892711bc249449588de12522acc6610ab112b623884ac8583096c16042bb84b60aea15fc25b057d0af612d82bc8ab719842ad45578cc2155a2aec6610ab9157e330855e9b6f06246db4dd781d2375a1b2c25d06c90d9e12e836686c709741b1435f84ba0d7a1b0c25d06c1418e12e9062a47706dc83a422d8cc608b2113c663044d41be331906e8453198c114422b8cc608aa90cc6092431472e22291ca88b3096c22c50cb84b6432a838c66320e108be331822ea4731cac38d8f42a46f128c2f85235841648ce30e8540a46312842c684dca45f17f40e8918b20c948b62748534a457198425085f0a4531d743c9522788720ef2912c1e303ce063c8dc515f8cc6457a911c06f08ea135a910c445037e0efa90fc4e1017a14d290ed1691739486e2d78d3aa433197c32c85910cf5485e2038ba7242b111489a521388262e4a908c1ed22d121b6450886ca113214c46c4863893a422425e886310d1483e2038ba6a41b03ec07f8024a41707b483452098bda13728b1c4e90cb2161c29744f98b421e848b188df11ba235443d88d1111e16c43ce861f08ea13e438a84e10a5e2eca903c235222d431e32f8235218d48160d5820ca407434422e48659196219246dc8dd11b61e82900c89723ff237446d91fd88661e8a8fdc42f23f31df43d051f78c9207bc8fac43522cb45942e485c7238547ce0a7852ea307198c250858d230547c606c80248b6716842d951ef91761d2a3ecc12f10ca232c3ec51ed90de1f5a8f5c23f216947a612b83948f77001c44a87baa3cf19240f69194a187096c86151e583fe478e276863ea1ab1ddc2e890d5077d47861c38f82a3bf16840ba85b4910717b40f048539142220a3efc8530fbd21be46e886ea3bb1b4c39851db807a037a3d7c25b0f5d47668a388ba8b7716942dd51d7818615940964dd98b4a376245fc8c1117d4756425845ca36717e48d951d38366198c118822703ce078c07d818d237120964298824a3a30c844718821918220822dfc5a50b7d473e21a91c2a39b06640c88024a397198c0df81fb045d472621987a0a38f17b42f583bea38b13a431f51b18c7614da1dec64723610eee1dd85ef0779470e839820ca383181c0f151bf8c4e18a41f851178cc6445a8dec607230146ee04a9092a373022403f8024a36f168423b85b0910f237444385d290a3214c42851b591c621d64608874a36705f40e65169887645a2834c43720d146c63d091490cd546be46e88db234116fe0cb85bea35b10f43d151ab869e0e5a333c5fb0afa199a8d4c10320f9469e1a783c0a34b16a431f48ab90761a1445c88aaa34701dc0e551a18efa46428cdc663233545a68b49068a33f17ec2bf8668a33b179c2f7919b888241ba8ccc649221d465e305885d8b4a21728cad10f0356228c106880190a620028c9c6590b2a19ea8c8c4390f41463e1d48831919620c28c6c6490bfa443c0e6918b91361fb646587eca3131e043bf86a2a2d30fbc88d50d1a1a2236a3fbd1690fed461e022819b230b006c07347e78b4a1f9a8c1c1030ab146062d2865b0b7d45fe2d285be8b7712042dd4f3f8d721c9a796cf3f08b63cb28bec5a50b75227e450889ea2f712942f85179879611728bbc0ef042145d63b4876f0d4545ce196845ca2e30d3c1f6516f869e0fc28b6c61303c545ae1e483a8a2d3237444b51678cc6110c0df8228a2cb19ac44b88dd22c71fdc46d90f2a2c3184c870515f83f203ec113483390a620ca8aed06b22a7446c8a4c897228f) (q (ReplayFast.packedGroup 6 0x1bd43608792a4871b043934bb989d618fa039d24317662ee403985730ac62ec45da8609012e4a4a467c1c1119d490e5dc9243254b182c8c952a391ca4a763ff8210a4872a4c9218bb5177208e45a28aeb00e615844c28989253a02f409a80d301b242c42f684a9004a19540f68a932522081c3f79169080e04448a3879f173a2e9c1ac90d4a53b13a411c8b4515d6196429a85310d861c9c380855b253a4a863ff88e52359490e5dc80730ad22ec411c8b4515d607b454981ab01f2082c3fc908f012e01cc2b08a9324864a449228bb708ea17e432685b2a53f10f48f3529d81d6040c5a281ab03da082a94dc1fb174d4a66324866b03da225c088820a97732ee4039857d0ada2ec45da9295812e4a5294bc79f0ba2072a94ac60f25271be4918529182fa2edc32d90c8a51f423c44c866aa50746d429f528190d6220292fc545247346d43d148dd8b66423c44c8668911b223447247c18a7e1d140e3c7c1118501ce46e87ab0b1e2ed42ca8bb30b2e01cc549898513121cac38d92811d82497c0d381ab168a457c91c81c725060204045813f004a05ac113525f8e3619445d8849d0bfe138c94781cb24be1fa2947c49d09c614fc438886f10d222ec28284b70e894a360dc8024a517089c0fd8448a5131c6c3a45287973a2d14942d117241d3af623b8ebca5032a4c0ba8aeb02fa05ec5db8b930c0a43243b8865b0b824a0404b926ca5032a4c0be8bb72192196c94081c900e64a0e5d9872b0e3636b2940ca9300e62bac0be8bb72192196c91cd2391765237603987ab0c16464c46e8bb2a4ff01bc0e5527d8eee49ee3728792a4f31b1c24a527789d2155a93ac49d0a8949ce21691c2a12319a484885b4a4e306e40b9526f8dbe0a22936d0fd073949ae84785b28f771eec448526981d206241ca52678d7a1252932d0f903951ede14087b6a4c71c6c3a2524fa49e074292ac04f0d9609e2927c7ed113619ba924c8970cdd4896271853e91970e2c14783c080e7489403947f58dca0aa21ccc64920c901ce03987f515d62a4c32a83991772195c11c90c9168a06ac4658bb1248f17fc9244e99869e0eea465c605012e1be4465439995d619540398a930cca17f48328249112e226c43787ed0732072c2e792471d310e665498aeb0fea1954832889b10ca17f4039860502ea05ec8648b930c4a196c3b885c108ea493c5d890fd097a0e6424d849d01d22ed409d8558a49f025c37c925909b901ce0399225835219e45dc5081a2fa45fc0cc84949d33495454949878f2611d437284ba80e701cc0d48bb880e701cc5d98aeb0fea19543028a930cae08e48648b4503da1cac38d91691dde2e743c189870df21e3437a898322f9261e5d9871b00de181482988cb0f262ec46f084b72099260e0268494835319943d5407395d61fd432a806f1526490c5d885ff15261fd40379243176201d4575865b219213dc3028115130a26240398bb904722d140f681ab080e45a45d38b9d0f06492c3f487ef039a081c20980bd17260f443b8834f106e46043c983950f9e0a3c14c80cb0782057404e8063239901ce54987f500de490c5d8807500e62bac32d90c909ee04544c389830cca4194124889710de498c84081c7035a06a45ce924723963a645d381ef2116027c91280caa1031fd49218bb115d6199412492631526419444e88bf11361fb4432889710de196c8648605039a493c5c9877122fa11d4840524f87920ffc5ce8ba7248e472a840d2431762498c25d86e510de196c302924f210245f406c814d0ee21db413c82a8a4c7126c24e8bb5020649862748558a49f1234247886f24862ec430284bb0dca420405e814d21160aa430d8279110e1dc43bb8792a1034204923815ca1030c9432d9081176a14fc3a484e10e2a14d2921c48124894326302817502f643248bf47f58fea2bac5498bb702fa17e49218bb904722d140d592498396492c3f452438fea2bac5498bb702fa193c2fc866520ca092444b889b10de1fb40e585cf035a2e74923924e8feb2bac5498bb702fa193c2fc806f0fea2ecc9248157248619a45dc85970b1e2ec45da8477093a138c2d9887b24bf21bc29f524397662a4c5db817d0c9e17e444c908f0b6616d492184770eba2ec492ec60f0df2496e26d92598bd61e4a924caeb152605f432785f9249216cc43d908f022222643348bb904722d140f69257835610f4106524988ea11dc9228bb08feb2bac5498bb70fea050c2ca85930b122ee41248bb1176a12749249255835a2e74927d1cb241d492632785f920ca225c2d08887080e2e9c8e5877d17391fd60378aeb15262edc0be864f0bf216849248bb90cb208e45a281ed249e11d49228bb1096212dc92985310a5e02f438a82070fea22fc3a2525389c213a430f8bb524a321d429f524f8c9e16cc926c87b2497451c8d6524980de2bac5498bb702fa193c2fc85a10cca419412488971132423c2d98475248a2ec42589249017a04d484581ef174e472c5ce81ad0efa221a924caeb152605f42fc864f20ca226484785b300de11d49228bb1096e12c4299871515d62a4c3279065113a22fc44b886f0cca0924923815d064a1d32923c0eb020615145da52458df21362921cbb7152611d42d9817f1726490c15486f90d7a1242921c27304e243ba912c0070fa143fe3c18792a1b7128426a50d98ee2) (ReplayFast.packedGroup 6 0x1c04351521d9122452c23d52138dee120c26a50e381e24a1c2a14bb7a3f62ba25dac0f104152a4e03781c9152649725d9c1f525e52ec638d8aee968b06b40d58a2f046e2d02575caeb152a17f45e14aeb8bf217d454b4a3384d2262642f880c911b1b0c24a44f983f20414113407380e613e4446932f15d526160f6820c911b223499348cd895a17c2446c0730f5613e432b860d0ee245fa431c1af24e513e64668bb309f201cc4468b4503662bac4c4921300e606cc5db864b0f5618344c281e722be07e403780991466089c5d880c30aea04142fb847710c62ed24c4c0730f5618340f1488d95d6484c5db88cd131205d43d58073032622345da90e31762124c5d984f908ee1c6c3958f50a1c718342c5809909422e7626b92cb09b9223657581ed1766192c2d084f900e6138c5ce85f7111a2ec25cec64b0b422e745d884770b66222c43d4b9d8c96168427c8073111b026484981b7111a2e7286cc8d10f3943562d892810a1921b643688e49313233427c8bb3176e01cc57581df012602640478a3301ca2ec424980c308ee3842446c88d2235233627c8073176e193486a817521b22d140d988cd264e261603987ab0c1a26144c4818d0326009404181e6919b01cc0d984f90f5648645d8860d0cb219ec2c38bb5093a17dc2b09193146613b40fc822701d602a4197854510e221bc84788bb0b6623343a450d995d607b43d584f900e6183432c867b0b0e2ed48c98a3301e248645d8849d0ac2151421e88791002083a86acbb709f201cc3d5860d21c613e43d59219176201cc30686590cf6161c5da849d0bee168427c807322c22e745d3c1af22362e4e3be85d311c1233638a84750a6d13e657584f921b21eac32b807315d61834997917e8ff31b1c24844f9974e1d7403987ab15d62edc32a8235168a07b43069169173a06dc27c81e502ea1fe420985b5172621ec1c7843d0222451c86a87a08ff301cc3d58235168a08fc51985c90b8e483a27cc0730f562bac5db8ba7047e28cc04c808f176217dc2c0841317261dbc24b86790ce601cc3d58aeb046a2d140f68bb7087a2e9c3ae85a10caa08fc46684f90ba2173410692530ff214bc46988d4974f1eac33980732666074c3d58aeb046a2d140f6823f1466183432f89851312487437c86ef0dea104c5c9818d0326125c8b48407173a2e9c3c1834f21420f0433c829305022334953802501520cbc0778c99015d4cce0398aeb26664bf42098b93243a0a6c1ce521d80e61eac5758235168a07b430687930f064872999c0730f562bac11a8b4503da06dc90e533189da14da997c19724254cb605480dea65706dc0f353298942155a993d21315d54c962af81430aad4c8e44f866ca643020c0da92fca63f1dfc3ad531d8092124a98dc5ef03c54c6631d8534a62f1b1c24b5315893a4892989c10100494a3e94785b4a623125c3618534a61f0194144530d8e2a1d32985c09303bd438e8718b44a613024c0f3530786b61d6a982c6870d121cca981c5d90bda0792980c6f50d454bfe274855ea5fb184c0f252fb8d9643ba97cc5ef03cd4bde43a889ca5df06cc0f3529b8eba11d492e52878c3a082a942c4a10b35432626b8a9388ea16ca43ed14710de1fee3cf85cd0a891fae02f82a080e71eac3f5807314661fec2c0857b176248645d947fb8f561fac43e865924322ec49438bb70e5e161c5da849d0fd62a4c2ff8073146601dc57590c90ff62d1494281cb0fd221bc8a392ef080e4a6a942ca9315d61fac0d69284a50f2bac549817d0b421fac3d59219176217fc0398a3300ee1964305867b0b0e2ed424e87fb0f6a4a1a942d285173921f60398a3315d61fac5d980e510f94bd643a88e30f49130623b864b098216ca979c43524094bc60248494a11342243ce52ef893a15143d180eb083208aa3dac1ad0efa1ed4472879ea57b4af447152ed8a7e4bae8da879e8ff706ac07881cb0fda1fea932d2650b694ba6326817f0eca16d2973c6390a6d4b9614187870dc54b8e021809aa573180c3b6848722f91fae3f5867925714b8643d92dfa28e1e7a96ec6f924cd49ce0fa9272a5b7016c04d52d9802a066a96bc8750ff945ee031917aa5ab1d748ef52d3865e1d2a968c6e5097d4b3e021803d0a654b362978049092d4b2e37b90eea593011406f52c789d61a8a962c78506a61d6a961d14722354b060fd834f23960fc41f6879722a94af643a8542a5230fac31f520f81de10f483982108fd74ae40398245119a1fac5758a932522483a90ac1fb045d483e5498bb100e628cc03b8aeb08262e4c95e8b9d0f0606fc90a920f15d54afe01f809aa57b17fc956c1ad0efa072c8c8c7e9228e4642466ca33176615ec5758a331766039439580c30e3639623f5c60915d601cc54992910fd62edc95e88cd1bb216ec06f8771242f006c0cd47eb8caa2a4c2098b930fd62e743c181bf242d1fae2fc85a10df206b43be92ad00de072c3f487eb110e423c24d85b308ea1352956c5a10df24ab426e887b0936221a95ec0910912491291ac03d0a6121ce05990c28ff71fec4399234a5771c643ce52a388764a8c88d52b980e6093295bc5cf09794ad638a87488aa71c2c2a984f4a56703cc75652b189da14c2957c88f11654ab6307924509ba11d42f592290b614aae2ee822ea5530cbc09752a78a6214cc27587272527)))) (q (q (ReplayFast.packedGroup 6 0x50962fd85670cd1508e0b580b1004950862fd866ea83f2aec2dd8abca83b06fc22182370459506e2b694190f3e171c2e6866925ee14faa0cc8e311ca21d444f853f0b8a19a2a0bd3150efa4bd2a0ac5fb0afa0692a09c2bb058202b418254118dea1e4a889c7512225503e3c181b70f260794a06c0430d7a134424a502da05e3fac39f902ca8171c1c36282f10e513d7e7b08f350e7e3d7aa04c2ef008e039aa03c14702aa14c27ddc2c105f93dde45f889c9c8b391416382d71ed539167bb82cd1f75389ea038e4505ae389aa03c2e105b63ddaa02c39d02da0d9aa01d40305a20b847b654039c720b347145401826e05442ac53ff8016006c0ce53fd801200540ce53fb842e02c40844fc9803e00440734e339c663f241688e509c670b4c1738e329f1b4fec16b82dd1f194fee7b882e31ff1279e4f3856913d942462fa9090a7f31f7c45153f7846608a29fac0c302614fce70482cd1c094fc605792c8a7df1c3415d53ed815e4ec406f53eb808a068a987c6df261d280e2c1857714054fa60268024a7cf150c30a8668a7cb191433453e38c8a15dc33453e1820e041401253df80924f7605480e0a7b71d742dd53d9815a03829ebc04b0b854f56025804f0b794f4e34a869b0e694f463448734a2a7454c33553cf917e1d229e6c3ed07e207fc15e499984ba096c1f68998a797238c43a931490db138c285886d0f3d4f269088a7ca78f180432b93c1a2fa4f048bf53c583f6091a9e1d17f22fa05b49e0c04d03354efe313862907e54ef64038288a77741c49dc822f116a18ec2548558a77317b40de8559276f13c40124dd98c0637629dac30b1e4d4ece1878f14a50710e494153b1808a01242de5283893a138c94187a6a41b4e7c906909da73e08b411581bd21394ebe045808100494dce0239372a75b02a408653ab909220329d4c6390a5d4e9e0fd822aa74b17742f684daa74712a40808558a7431df41de539f83ee06e4114539d8eca22b2947c643251d0ea63be83a8a7370ddc1d45399931211ea938c1f724e14e5e0dc919aa72b153c2cd539389c6150a9c8c0ef065e04b29c7c75906c54a360de928ca62b15cc98a538d893a14fa9c5c57324494e260d681ab15a9488e24d9222a69303e49a48212a1ab192c23b90d4a70f0ae49c05385a19a1f429c1c2fd217a0c129c0d38105ae0b341708e30a7034e0470f82d11ecd4e0616382db1c394dfe0b481c2a6fb392c1688fc0a6f7012c9bcc6c904f14dde21c843d08662d7236ac6d70daa17c2563c5f50bf217dc56353758efa06960d28668a6e71b1417d8278a6e306b40e6536f88ee16ca9b6c3f1206a0fb29b5c2f30f5d470e30b91c2a6d30cdc182536785661a8a419c83311cd463e3be918f11c14d966f78d91024639ba9b1c5830cd94d8604c81b721254d169a284d4a6bf10fc1a791be886f06bc21b41a591b6225a0cfc1a5001a067a9aec5790186422a9adc17d23194d6697b8544a6af1b64144534f86b60d3c3ba53358016026a41cc83925831ea403952af808e037a94bc75d0b6a21ec0889256975302cc0124b97810e0092575c3250e91260622192c0907320e499a807313022a545e18b4b2332225c8a38aeb172e47f45d64b9788861e0c0df83bf069e104c5cb4aeb97862bac549d2271745260641c8aeb266a01cc4c08a9714f641ac44b9147244e2a3c3c18443037e0efc54991fd15212a4e1a784131519260641c8aeb266a01cc5498981169a110c3c181bf077e4d4c1a78b9f88262e624c0c073233222645cf823700e6466444c8b9f0c9e05f484785b50b661acc235875d113a22fc45187df11361fb444b9147080e4ba43af898114624a5c03b87b3175146463078ba893031e0c22181bf077e451c8e5834f01d628b44c08583065e1e7c3a4812f0e961dec38b8077255e1baa5cfc64f02fa423c2da875d080e4ba45a18b3f168b10fc9a74a9390722bac99a8073168a2d345d2823702fa193c575877d173e2a4c3ae92e10b692e7e5758b9e952728dc0d691af0fd221ec0e5807715262eea5cfc77d035a46440e64b4580e62d148cc8897228e4d545178b9f0ba21e7a5cfc64f02fa466444c908f0b6a1d7444d87ed231a072c03b8a93173d4d568cc9351a35e225a5a2c64f02fa466444c908f0b6a1d742d9889b0fda225c2d08115046e2d145a0918d03962a4c5a3877d0962221a9a5c707222120e699a8839152a4a7c5e14839a66a082412381ed15d6193c41c8a97087a459241cd34b073e01cc231935110724d4e2038baea6a301cc0be864f26a2104c5cc934f0eba49342da5351873e20e60d5817d0c9e168408a81ed2332463444b889902221fc4847820b040e16d42d98035013e0dfc44584fb01961f4441c83d0a69f1e0c993834f0f260eec9a6c28f07294d2e908929f17494d2696b8544a68f02b415e5345808643ba9a1c4730c7d4d06451933f8fbe04ba8bbc43d22ed4cf60798544a677190c334533580e61ea499a8af4a6730cbc077812ea44f1df4913533595e62bac533906b1132423c9748ae5112e451c03993350f0646b45688443037e0efc1a79337a3fa2ba299ad06b112e451c8d08ae6a6671b4c35d86a2886f10dc8bb532f8e2202e415e53278bba176c21f9134a5e710c410752cb90624a9e470911aa3eb07d48fa5287808e09e237bc6f10dee1a8a939c6c124a7) (q (ReplayFast.packedGroup 6 0x34406b8024a96f0d54a5a4e4b9c9616bc6fe54b5836205caa59cf7305c6400aa58c5d50bc6078a98dc5db263552be12e8259078152b62f085a906ca0f02441c5d9110552ae35e90eea95316843258888a94f254c4aa8024a94b24ec49b8024a9471e948da9392a94306dc984549f873a0e4c3ab836692d725ac4b68024a93b47643a4549b8c12162c33d54998bb219eaa1dc5630e9150ae2c7867b0bb217742ac863b044d4dbe325936ea05b19248a94fed9fda40b2951c1af254513062fb84c0a22715b4a15437186e2444a848c643212150e60dc943a8ea71aac13145a38b461d4a9fbc6c7287142360d993f683ab01740ea44f189e24232a04c0ad28114ba605982b884cb17e4974424f849e099246ec5f50c862372a4ac1b32929512e300944aa6f70e449bd53b78aba156c25493b6a92f199c2be889d117e1d32a37c34f04e609c4a3754958466466a9c6c5672719154e31f80b50aa5524e04c88949193138c32888c8a92307ec113515f80ee4aa2796c2310366079c8af91b89e573cb422a84571e55523e7ea82c7201140ee2fe85f913e13e867d0837f070e3e127d0d03b06f63e82a46c77d2829262e38d871d1315522e46f948991a61e72436c56310d9521e300865722f95216239869b08e21a542c79484a8f7164ca3d54858e66155aa41c7330abd520623784710c22136a879c43521e551fe12f82e328050f961f2863ea1ab15d486a5413a8260bfaa3ec86b113951ee2378471012a184426b54798c0a16f2a3bc6130b4e11c43c1901d836e17c27c3c26b066e0aa27bfcf7f06d60dcc7c34f7f9efe0dec80e547393ba11dc4f0546f87760a04141911f21420fc2a36c26b0729517e07e84f10ab14e2e24e86530bfe11dc0be85b310f621bc9c550898c9a42242da52898af64a22a25c6570b7950e62dc8496a6031bbc98053cd8da61c24351536b8666477638e8748946b03e40778a3499ff0264675c6f90551325e6758c9719fd441e0f691649abf200447387a299ff510ca1c8d5e99d731a46738c6d015a4dac67c4ce799d60b1c16b8ce699d733ac1668d0c99f333e416b82e31a6933e667582dd19f1334e02486c3220d332634d82bc994f03c46534cc580de04c2634c6610c6218bc6348cc508320fcc67f8cd30e6e3322669c6610cc6334a66ec0090016044a669c33d021d3316a2f944b18d351b4a218d5f189631a4a36943909a6510c38382bb0c5e4f341ab82bd003e3314056846523b9331614c946e98d3312c232946d19a63374a1c8cc505ce31a4023833d215550e62698663087a51cc6709438a8eb0e2c1f854738cc610e45a0547185120a92a37c70704b617942f3828b0d8a1b8c351546d88c2312a662ccdd05c63312a35c25d04b60fd2a34c0ad26d5519e38986a2a87f50fc1335465815a0ae28eed1dd18d1518e0a0810e869b1d441a64c6da8c631e416b8c6ca8c70b8416d8ceaa8c30e443c9545b869e113aa2bc2990f255116a22880aa8a314045774ddd830a3774a2054458f9201e2a1fc7c9101547761708cc4a177114c6254d83962210bc58e4d7b89c6506a623cc4704d1323e0788c8e99ff10cc2138663087a2daa670c6310c5e45ba269c4d3192f312ca218ce09927015403d44d39896134c05e826b066e0bf42339443192602cc64b4ccd822e015403c4cc99a3e0c5c65348638efa218a64bc6610cc650fc14f813b2889324e6538d5f062234e2643d23d0545318e32391f4988f4e140644287850e0f02269c66128c2515c269826b188e01bc1928c6328a247741514c7180ae0942631d45704d6311c1798d7f0e7e35ec3c6879b1b05312e32f87aa988f0c9417f82fd0cc2198c63880a90226043c032813519920c1c66644d3a8ae0c9413586610cc6134c17f82fd18e202a46318113189601941838c4698e3198463890bb190e325c1838c92990f0c2c67f4c719a3e0c2c6534c638cc2198ca2d4c5f822a043a269d45709a60bcc6438c3f0cc2198c85d8c71061e318c059946289a7515c192826b0cc2197c182944318be35fc39f87411af635cc269814b0b3933862318ce0a8c7016c089545d822a0382a2bd45d28ae0bac33094618e6e321aa2bd45d28ae512ca2fd4431abd512e23086632896113aa2ed4431a71516e099810ea8b3017c012545784d618c4317841928ae0fcc1f8834f28b234e48ee94510541516617682eb087a10e43319369084e2d7aa2bc26b28ae516417682eb087a10cc331842726d22daaa2cd45718f202b439c8d38a8af1984a2b87371a71515e33087370cc2198c6438d1f062e329c09b810ea8ab206c35890cd04c5512ea25844ca8a71c8435154518cc248f28eec6610e1a4772a27c0b30e7151360f68649040d512e318862f2895503e3b8940ea67717d499d544b869e0fd2a24c419288f451c3d14cff861e33fa40bc849102d511602d810aa887198439b544180664542a1fc6610cc602cca1ec065022550ee8388463044d50e6219843d168507560ea937ea86f0e542dc8392a86b01ac0328558a8671c1c1769154a86300cc8304ee1a8623b841c28f7ca8630dd41b98ec8a85f183411f9192a85b1d5c1b153dd807a04cc9ee4c318aee30c2a15c5630ad230d2618c56d0afa30c2a14c7010e494236082908ca84f134435e8043092d503e30981972302503c2e0525b8c1e496a86ac5f721a9) (ReplayFast.packedGroup 6 0x4b5ca825643816655eaacec5c92b39590630b866cab3b03c4ace8542ac7f109419580ef06411f66961962c897f1f6425f563da84e010c24b86c70f25470e2e485c7238558ee2bf9420ac7315bc3369233112d58de376963589461352b19c56d0cd958c6a238896ac5f1b243ba507fa28e044421e907f22ed58b644b866cac574c0415456298d7e589e0258278a317462c0e556258d821dd2b11c359077d58863ca879726024284b0fc7810f255876239846f0a6d586e1bf879cac3337d40918e8ca5ef10f497b56178b5616a41b155f781f257da97bc7a3253a23942e4889f2add4a763d188e501f24a722a0d2f70a8158562538558ac271c2c39954e389d2538aae7c57d2b9d584698083390551583e21e960d8f462394b05c89f0ffe443c30b9204ac1317f40d5843b0efa470c8a956078c0a4602991d32311c9581630784a10b0a1372b01c75f0ec62242b00c019003e11c40848558a46721bc08880f10422083c2e79232abff06ac10855fd8bfa55baafcc0992bf151f6a3e8508aab703bcaad55fb804a534e2c694d281c7011c07155f98c224e940f255f7884a0842afac26b072557ce27680baa687169c9a155f183b20a9aab0c6cb2ac2125aaf7c5830cdd57b605e8cc4abd70d64a5a54cf84ba533aaf4c4e90ab5579e3f2885aabcb190c2d855e38b5616a41b351c58cc24712af0c48f0b79493e2bf8077249d577e19780ef087a0c7aaeec4650551576e2f5806cabb30cbc94455d780de3e1a95ac4e90b0a4ad429a50e381de438c2e78544a5e707d497955d589d2161499455d380ee04ba8d2c6a321424692ae8c6170cd1419610590e30c2e21bc44b9064a7cf1ff40888875112e4f9a979c0ef25e5432684790c8ab9f15b460f55cd894e17c297cc04d09ad176e2ed92f8ab971b943a255c982fa16d2ae3c00f0042066aae2c0970672569aae1d17f0b86180c87e55c18d8643baadfc16d2b7b012c0d153f7809a4fdaadac57d2b6956ee23b8b0cab7315f433755b78bb21562adac8972841112e0db844aa4f316f493c917eaa5f54bc55a5311831a4c42ad9c15902c6163408955b18c22065402855af84ba09641e247bb9eee1d2a0c0c1810f7556b613a82fcab5716ec55a55a984ba096c1f655a78b2655daad2c43d041d568e36186c122f95686022819cab3f15cc7a7559d90f22004105559b8d861c9a930c58924c156663488726ab2f1a74393515780ce455aacac76b258946563239194a96f016c01247f3818611dc3f9531183fa52da8a1d3110a611d4e3a9914304fd564e049833903ce0aa414f81b526ad5646047819303bd563e28f931cab1b1654397558b8b12517a860d0c1041d5626195812eab0f15fc098558589d2162429a55838d5609a2ac0c2b107e955fe1358a66aafb1adc134557b80ca0422aa3d3b101c1427e28295470f390146244909f27624f54028557981b614caabbc0db02c555d62c3867aaae7165c39755718c1a19ea246c48d290d55be323866a838f1d2c0e3854486630cc48ee556d884a083aab5d2fb09b522163ef8884aad31e1c91b40e385de038aab3c6c3092155960db81e4aac712842c68b9caac306dcaafc0992129557605e82fc89eb1c4427a555b865604b2aacc34f28d9555e30484a10b16135a896c4712259555605e8508aaa715d409855518fae04baaa7cead0cf239daa65c57b065e532aaa6c33f29894d162c584a10c124d14a6347cf8f9e1f12426c84d08b9552e37282a4a183430409655498b1e4e8aaa3c4750eba521aaa2c58f0e5d547e13583392a3d550e27194a8a8b70fd4a2d83f2aa83158c07c9392aa7f025c26e461f90ea187aa9ec1630a9e0562a87c3851f113be614484a70dbe157a77ac6872a1d3b7e76f8ef90e7e3bd2a9dc29f09320aa2a41c69508e21a6c2399482aa7302a4a995537836e0f0aa9ac2ed0e5554ce02d8108aa630f0c1dd878506c94bee02792faaa5f11dc55b552d809653aaa95c26b07395016a028394aa5302a408455278d121a2c3cc520f8356483a42ec60110ba49e4a255525899a427c24a55238e3e0ccc0628e46aa4302e4160551f81020a0414f450d84ae096c17e45098a1218542864fe386ea3f8aa8ec3df05fd4da61359368aa37544c361863f0f2e1c92933c4cb24cd54660b683f0aa2f09aca36951587be0bf2a89c6c30e0a1c92a88c7070e49543e3488724aa1b1c1c160550b8bb617741df55098eaa1e62a83c4a5010e136aa82c0f10a815406a808f42aa070bec39555019d8207246d654ff875e0d9aa68c2a129a20aa2a7ec6c7009243baa7dc3b3076217c2a7cc32f140d53de1998a4ca9eb0be439554f38bae18faa78c6c10d86170aa77c68b0d321c92a76c57b1ead53ae362827881c702b4071531381fa4c4aa74c2b107e5539e14182a6a9cb044421b54e38952157aa70c45108cd537e15487eb007a4da23f5c7eb055153761d782a0a9b709d418245398bb614e2a6ccf8704d61fae3f5809aa9af0e4c1f582fea9ab1a1c144528589b64a1426c54d38942517aa68c05f0511533e12b8392a99b427c0f054cba726071c3a454c98012002c08454c78c12162c88241cd835a073496187e8a98b3ccc33c9008a987236c45d54c18f0e129c85946f78dee2e5e304858b0942135426e8043172d52fe7bc82cd1f7952f6135829ea97711c42d385f0a973))) (q (ReplayFast.packedGroup 6 0x1fee40088e70ffa21d407887faa5434a84ad2573391be46b2b98c6b708fa26264c4824eae5f127492f53d7809e4f5ab96d28d0be14ce683f87d726715cae19e809302b15ca624e856b0a895adeb5b933aa84b1df496f4825904a21e26bcc73f1af14b7ea1292df112d5c9e0be85b2ae4b183c26b5723867608dc233572183f618fa948c3e92521572632795c8ae3f0664028571d8c0a45f2b8dc7712c0d5c661928466ae2f004c07057158b0e14c2b89c64f02fa081ab88d1cd22fd5c3e079887cae1b184c8e9531d895e11dc2ba8e13263a3d3ab85c08f03c9569607795a48b7f1dc42df4f2d8c263cb2b84c4750eba544aac3c0772b0d5c1e305867aaab741fc3eb955a909b1fb442657059132423c13257038c1e48aab80c1b122d95bfe31d86290b26121406c8530a7bf147c9ef56fd8a9e1cdab31c1b32cc55bee12e82590775597e354965eadf31a041284ea79fae0c547d74d999b323aa2752ceb11d4e12dc6cd4d999b3212dc7524fcd9f9a12dc6e24f91896e3e42b7bc6b90e495bd621e91ad07de2612b79c09921255bc60d8818d22d95bbe9c082fd00e55bb61a7843f1d320e54b75c28b08cd432e8658707076a0afab74c017003a0432b73c1b3044d071e07981c6adcb02d40864da79c16045c6d356e3a8e6276286ed0dd01995b860da9096988f0b943588c46ab331a1cacc56df898e01842565145888a4512b6ec0eb2cc95b6e306823f29415b663028496adaf040ca0e56d583f2089aa87c44108860d9a519c03b146611ea764cec90712543a7bec3871ef95b4e1bb8f80ad8f009488f94e8abd715c4af556c58d4642843b48357263d518e10f9462ad871ac41729430aaeb06cc11a9490a57b03cc95e879e94c715c494488bb14bb21bc8a38a53ab3a4892525c783077d29062fe83bc945306dc1df4a1b8cb255d2502ca532d6a2974b638a41143610fc1a78783226a48840db8a29140a591cb614a1bad8a298c5258a1b140a5b462fe92269437294cb5a8a1b14b95b3e2bb866cad9b458491d803f0345286ea4a8a292422286ab65c6870db25b263ba8792ad8f104c50d56c3ad8a5b0c53156c5ad6a1ea452e5349893a4d22529ca5314355a16b42822cac17582c47291fcad87466450d56c183460792529c40714a55afe135930105415af65dc86a2ad77161caf45663846a1834b5d9662a26b1e0c89a56bba84608a2b5cc56d2d6f21f444b56b5881a286aa78c1b5010a424aa33c5e30baa0792978c0d501ba009290ec46b2439180ea7885c322fe14ac30192f09e8f169c2d486330c6a519a762cf471d760dfc7624f4786fa0e247a356b38d7a125ab58c4cb09213c761ec83dd1e395abe37e82aea5174a2c22753b39e6a4ecc73b54038236382a70ed40305ce0b4c70e418782ce061ab56c6ab04cd5a1e1d19686ad57410c33c8f4ca6e30f2c9b856a9835e0842b53c43b282d5a9619d8162ad47016c9d656a183ee089ab4fc69306c9172e38d84e30caa127498a92ed10e2172c43488892b63080c285542b8b1e50aa958c0950c22196c2408dd90b2656c426b818f225a034c958552583be5494397569d82ce0612b4dd6952d334a142cf5697871e418ab4ac60f0c16167ab49c26d03455a4632186450c922cd2b47c25704b20a7ab46c23921695a2eb379689a7f204b2b43c80f104e31c4340834aad0b184ca11c1e703c6016c01f9422ad0716ac2d281a2a99b181c0ca94cc885b07d40d7842d042559d605982c0a03f47348cb4e1facea387a2dfc6070b7d014630180508ed710fc7c4834f07da0eec1c9839505060a048e687730ed60adc3514f89887e51ba7c0cf891f020dec80f4f8986d60dcc7c45681885259fe3d183ef240959f6383870307e559ee2ab855b09520422b3cc031040a0322b3bc09f019559d616b82e305c2391a70fd67505ba0b9c70f56759ef20b6c7144f0b9e163adc2d78f00919b201c46656738efa0eaab38c70f0575436e2c290daa56b41f40758335256959be32285790cd959b645d88c310de227c336866f0c2a171429f51d789c61594079854323da475ab35c16b033559a62d285a90ee9599e21387a4accb08d40d9928b2cc5457e2c0915eac831be404c94c6aba715fcae95173883e45caacec5cd0f3d50ae081942b0472189431485590bda089a97ac56f2bd6225cb20959c8a8f084410785cf0ba2187497a8546acc706cc11a822cacc300a435385032cbf12dc23d565d87be1ce2987c3af261d596e17894ea9dd34c8c8d04ec99dd20e1c76451d3a3a607dc79656598e0e4552b2bc23d294159560f3829108cd594e324866aaca306dc3c194aeaba3084410785c92ba157ae437811121c54f9e3fe93e710ea17142a2559d8cda19bc30a959ca5af191c3365233a466225c96b55e580c64dfa842c76d0c0a42129c9c563272550ae11c942aaa4307f4af555138bea5792983c785260d50e628a9512a6df17dc9b7512783ee50e2388c7112a4144961d783df224a449c160546f84ae51ba9f6c5a527d9230601a88c0a5071df494153b983724ee2932c5f924c9566eacd85308e2713ac389564f8df2136ab26c38d2c971d5c3ba5649a0fe225a879c1f5228e04448795647887a58c2b22c429288d4ad609680bd256958e61f983c32a0b1b7c40c51c38b064d8c8e1866ea5af03c42b796390cde185c30a85c5041e) (q (ReplayFast.packedGroup 6 0x188635086132f260ff4443801f0032188448089ab28ee5e2c4ba810b0496323a310c6a12f26221c34d86950c42262ca3b873b1afe16746b9856d13cd35fe04c86f92901262e20c888700221a6c011801f0d2a00644de88f70ade48cc4b5823303661cc4b79810d21751886443979307ae1a8431089bd11ee15bc008869b0046007c34a80192f2e25ac11981b30e625bcc2ce8f588c4311bc00884730d361a7c011801f0d2a1a340db94770f060efc310836509a61cec06f87270a6e262c6bf5797886a48caa0cc6470caa2572350d1ff112e5e4c44383fd2f2208f430997950c8e199ca0d86a109c650640db978b237625dc8fb894aa83326bca3d89b08d4347ec2b6933b0d42199ca0c84e3080e25544a792b112955e56203895cacaf184cb2b579387fa1ea4bc8c407128d5e3e11c9192af1b27b44f057638f522772ba7c2312ef95d3620e87a2a2d7101c4834b93835a2e4c8fd50bb8b3a4aca670c407125127b623780110046512ca4389eb8ee2066a4bdc78312f52796302878329752546302916a910f221c4a849dfa6a241aa443c887081a277a4d0c7711341271e85d9476936b198c0fd93429343181cbb1497b8cbe182ca5d4887910e2682491d74d2e9d221e4a88887080e271a443c951110e248c4da843f19c251da491d495242225ea443c9512f1a27ac00880231246067444387a913d9221e2fc817d0c9e16842379199251e225c44c889b0eba423c3f683972e4e0d3c4da877d035a221c0e5806f096249744f2578d88de18144d0877112a2521c8be85c113da065c49185fd080e271c9af922713695e2e3c18663037e52ea4d0c9a108262542bc4c43d220d5a2631a862f0be1574eb448668a7f34fe4ae957878d821a8a904c2e9067d424e84986112411232624e847711915936364964c9e5317dc794936e9b0f04646c3486b90d6141a8e0c19723815e16ab785c70f415e0e2fe93a0af034db415e869906c54d5e14f935705515dfe19e8466aefb06ccb9b577b95ce445c2198ae8aef317f40d257778cce2bb2bbac3cb22e55dce2b696b6906710bc3be883323f5460e113863b23055dc647087ed234521360d6884caedf069c90a43f78af60fda426c0770bfe0f2c42681d0aedb0cd421191d5a88e47522a5c5f10a961cdabb5c7371eb15da631d852eaecf002c13c483390660d0a8b5c7710b810d0e0d6834322d55d96b24906aaec7065c2e05761836e5b341ac8a4aa23b591488e5655acaa3a62bafc1972e354b2e0d792cb2ce55d7621192c307964752ba9c5712ea55d6e3b89196aeb303ac8e5575787fa2ba2baac33514c55d4e2149686aea3238c45f9288ae9706cc8dd56878ff603c42a354eda9da1ea4039840d15d955363cd8748a9db486430487a900e653b433d90b50ac21034395807315de282c19a871b2a9953b63d494eca30b01148c2819ca9db53b42068072a9db48643958aef0e3619c4a768a0b1eae158c94a8af0a7eb1cdc82c51a38bfe468a9ead3d526f1437e12c82570541233686f88cc910b05f403b936f110a4fd21fbc1ed01de5a1a0f4c1e907ed453e326914ead2f1d5cb4b5741847a282a9f4c095237653c40ef81b127d1597e017965ea61308f49845687865e030c86055e78032008c0e194baa3db01dc24e80f30ad604bc8f68544a29f17dc2da51298b2614d287cc04d09253ca687c81ce9d7359ec08747ad8a3e499a356c049229d0b2e303917c830f0b4c78d86ad1e3e061c25787ad1df61c5416182dd1e2e0a5c1458da51e1a00bc02b8eb905964dec1c683692ea93ae63d68efb05ba3c5c356829724ba061a3f0c03922511ab63d68efb0d5a369414b97408d5b3c6c3d68efb009e0b0c365827906d2061c25786ad1e524dec1c68eb91e3200ac0e482dd02ce3c5c1458f0d00ae5d4a356c7ad1df61ab4786828b2e811ab635687ad1df6061c25780570fc23ae401581c900fa1f2c42482dd1e2e0a6489b8f22902f059cb4347e18d5a1eb477d82c3009e1b2c13c8187095e0e2c78c82dd07463c5c14c8f230da2205c13f41878f5a3bec16195e71b4a5d041458f0d1e365d4478f86cb009e09e4ba58369009e1b2c24b85ad27ee0e3475c8f19005607240b381872d0e1f82ba8d7410f5a3bec14c8f2305163c34af38da500ae3c6c161802f096e5d441b4879b1e524dec1c697559d723c640e481672ea701f4b4387c2aea31c543d68efb05965d2e3cd8f28a7af196c9eb55e7abce5d0616e8f16abcf1eb414b8efa98e3440c01c85af2bcd1eb638a974c869b004c06f42df82ce0d32162c0a905890b2e161937b0d924de49438027009e010416582df2e960a6414597511e4a3b047a897411eba54047898253014211ac368805700fa1f0c40787ad18e2059c1cf87b11e755d4616a8eb91e3e3c8c78d8f0d096e59840e480570e3f217c3e5807c859737e41658e171c22361c14c828b0d5e38547038e0d096e015c0e4807d0f8a215c38f847aae7f5cfc70482d31c2d5d3e77d82d31e0d5d3617182cd1e495d2e6d682d51b495d263688c70ae8f0b441708efaae8b1a643ba4817902e1baaba1c2c30e555d067ae84b71ea15cfe17382d11e495cf61638e08ae770b0c07255e7abce062ab9cc4af01350b7eb9c82df05aa3c5ab9ccf2505923cca165ce0b1c2e0b2c7045737812641d2b9ac239222d56966f284b7209d) (ReplayFast.packedGroup 6 0x440118e5b0b3627ac4f8819d02fa380a4c7c3bd1af625744bb890300221a6c00f8695131e037c060873106663a5e2328e489af70ef419189d1088207ec4bb801f003204341154977877a0c8c4bb8d7b13a2278c73fc4411cc708dcbbf4d7b8c1608e48c98323110e1a6c34a87312ec6158c6bd87a9138135ee11c868d0d36182c8c987252f1635ec2cb871b20b135ee6bd893b0b9626ba6bdc43925062764220871b209125de1de88871af625da6bfc40d127535ee2b1832d0e3629744e2c8bb2875270e206890691b70ef44bc47e9a366236c3f4497792ee08e44bc497792ee25e6206895c92ef182c8c9840d129d23a6305978e877b0ef4474897912ed269e43e962c92ef25dc2b6888692ef0c8c4e288870c8e3ba433689b1112e472c075887c91d30ef44bb88e9110d25e6234888691e35084b22889691d311a44bc46e78366007c00c88e889cf107c8bc44698c8a35ea1dec6e70c8e11a41de8e9711e10ef62738469077a23ac2fe956f112e22648a3908f134e23d413289eb1409269e8a291a111ed0ef6331846f292a51dc48088f70efa108c20483bd11ea17d44d08a0492cf24a4a4a89468dcf1994443856f28321b9c33648e9821a5242373d70f112d159e086888701e6398a273c4690646221c47e856f09ce270c96b889b0fda159c48c86e71cfe25c2373c5fd0c1e11bc238978b134e06b437c84db00de072c0ba8eeb139e05f44a14567864611a42738d7f1385139e3328323110e23f42b784af0b3a0c8c47e8887003e006408693d3256511a64b383230ace246444380110d36008c34a856d08d2270c2c9894313d606744e7817d08f31cc477844698646259c4a188870646259c2b68567123217f4474811509ee11a4324963313d659b444b8899139e21bc847817d2b925c9c35984790ebe15b49c6861d09ca139c845841501961e6c3e887450dce22a24e3c40d1285159e4b386650646221ca3d89c30bf6159ca0c8ec3138219a444b9147138e44bc4d34ec38c2608f4a5086650646259ca0c947b134e221c19194251385259e332896728323a5e443856d2c8e19b24b5c2651265259e74b896b0022008c49489671e7a24244f5897d033a05f434d86950e623b0a79ec6132941259e74b896b1e7a3a5c494896b0022008c11e890913d617f44be819d082605f494789670eba46aa79ec66512ea271c124496b92d625de97b888692d71994a0c8e970022008c00f8019125225ac3be879f11ca227c8cc8667121251ec4bb4f37881a25d24f5c46f0022008c302865b22fa27ac775c65b28f13a5e443869b0d2a3a5c39d91171dd63cdc79e89ab292a110448a93a7233203acb5c4f818ada21f279ed1171dd63cdc3be8665283210e496f87a311ca227c8cc8f3d28f652544ec4f3d923a247c220856d0b26410a79bc66528320044011801f0032251c2b694a5292a1df421c9779120d3bae88b866528320044011801f003210342b694a508461df496f9375129617f4a3d89069d2f08dc0d44e7f835603c42b793e720c938767618ce18cf23bc24c5cfbf05ae3dba4b0cfb905ae3da2492c2312e95242e03b890b0c1e2762485c46f08e201bc03b964f13b114f643797288647242c32391f519c214f48b5890b0c8e221c191856f0022008c00f80191316249420394a4924b242c44383230ade5e4c29e8925022a004400c978b088606fc3078a4b0136101c4a580770b3a03a2492c3fd2f21242ebc997948f4f1dc42dd46a19e3a3cda191c3fd06465e42310c435073307d4b3f43238a7a5e4c443869b0d2a10cc39d83990c42249c35086630f4e03ac19181bf2f1627943078925123e159cb5b432388660f5c34f80230d2a00641b3891505121df48e488e310420c8c156890b067625841ee8fa692c30c1c7f383a31fe10c8e34d83d7003e0b0419189611f851e9e34d83d7003e0b0434f80230d2a0064a0e8367122a0a247be87a71f863e8c4b0c3a31f891e9e15683150616242c19d8fa48d431a5434d873b07ae007c160853d110e0064484811301f21e9c7508e85055a242c19d8e1c8c431a5434d873b07ae007c160888708665e4c00c862102261e9c35089611d423a1422f8e1d9d220f741838e97075e39fa4b0c69b07ae007c16080f912c2118c7e54961855a0c54185896106763fec7d283af07ba3f9a3d3c69b003e0b0434a8019051211447508fab062a3f2a350c6210d360f5c00f82c11e4e39dc15680f9276a258419d8f348c4310cc11b862108863d32310c23707ae1a7c011869500320d9c14486211e8a3cf41d18f148c4310cc0088023003e00644de87a311ca227c8cc94a4873318841cc88f08c435e4c481853d11d610ccb0543998a7a1a5434d873b08660e6433188eb0022008c0df844313ca23bc502819d02fa3baa1ccd793120614f447588f70efa4724472889f11de221c2b683988a7b5e4c1eb888708de1a6c34f8023003e1a5400c86130d4218841cf83672832387433181b329761ddc7c0890311de07bc21787a707fe237c47a89a1140a16842fa88890512043439d8f7d0a7a06927c0c3d700461a7c310839f06ce1a84443869b003e1a5400c8289021a1cec0798f7d9d2e3a6c1d18e7e9c3b5e4ca0c86210d42221c70e88630c4138764bf88f10ade262a6b9d47f1c39323e7d583a32051279e7c08f7d06fe3e024c5d32323f5))))) (q (q (q (ReplayFast.packedGroup 6 0xb9c1698e3087ef391c1688fbc816b087c0a0845f089e0e7c05a820f85860cfa05ac0b5041e518c274821f08be113c0a08245036e092ca6085a5089a19cc30692830cc248ccb288fa721424ab2107c21f08be113c0a08245036e518c12594c10b4a113470e8679220a19cc30692832992198442e81d910ee48cc8ac8793255a1db485040b5843e117c0a08e1d048a092c30680b524661e4a05ac21f0282518c70e845f048a092c33c9105083202d43ae832501d6083c1fb8a0515c2194443f43f78c960fdc8db8adb142a21fe83f871b21b10fde43f88d70e361e72107c65309ee10348d3820f236e28141fb8b7c841f21ec4408111117e083c9448a26816b087c0a094c928c6387422f8245049619e4882844f0ce6183483b833f21ce02a405a9143081a2de452c917983da4a8283bd463043e0504a64845f049619cc33c8e1d048a441499193170eba183496f93070e2a41dc56e8b35142e2c3459185f70c9a16048bc973300de423c8ef9564a6470b1457784e922854c1e22f8141043e092c122860d1c3a4c1c873844ea60f087c0a094631c3a117c122824b0cf2441433994c9015202d48a18add166a5ccc3269488a1cf439ca6495332af65594152826b03454b7ea648b2b15da13a48a180a91f8a0bd4abd82a4a56717e484452ad8be218fc03393faa2b319843199158a53b140c6b1528f8a023592941c019003e04228dbc5f7236d469e60e8b2116ee0fdc52b51058c22026488245518cc2177c2a8863ea2b718cc2ab50e7802a006c08449e7ada6279a767c7331032439a764cec906fa0dec1bf8ece9c3b117c0a08299053a0cfca31821f048a092c306915b03ca178c03193fb021202a405980b506061ae49278e1ca2b7456c22f8141043e0a6419f94c928c6469c05480b3016202d418186b9249e387431a945b2d05469e22f8141043e09140e9915b04960a4c941928f0bc2469c227528f843e0504084806708be0914125860d28c6198491985f0a507042403380152992068c91990b2a2b7117c8ad4e1d8496198494187210b0e196470e85572cf6129c00e91a508994a0e12586610ce620b28a6d14d055d493e3809082a4671e0c22743e587ce0f928e4c029236b049403d51ab82da0672725ce4b1c8145e6195907f01de55426f1c4b71bc511f625b847c988f00cc623516b8bfe493a871c32f14c526c601d89b0999b00a466643238bea0c8a85dc03b2e61422e11e972aa10b17e4b934ec38b563b0a6bfc6b71afd0de6178934a85bf0de416f50658e023cfa81dc13927bd3f1609995389f8717e4ae447e18d661f8270ec4731c393eaea4180f089eb521407840b9817213d27d3c65b21090c9e195832700e53e8e19b94d89ecb5284ac94f3d8ae2438a79bc04f2ac13bc607994ca9d87178ca564e1dac0203c2701c5fb2b7135fe01d847e9af71e7c653d1b52e51294e2bc968a938f1f5c3ed8111113a57424e0c03d265926ee3ca9306936b072403e46fd8dfa028442a885f21ee1f541578407019926c635b9399049d26be32d95e0931f198c31f85e3045125e6344974492ef096c005801f0166427248fd2e9123d249e7ab85031e9d248653983ff1569247e11581f90571245678a83071e4d240e3cd8f6491ef12bc25648eb8882040c9d348db884e1e8a45cc61304664bba443c1a3004a06d445c47fb81f255b239dc34f28da0af2398c43d253916f68be83910b790ef61c5838d0b850c8e0be928e81e30ef43d4832301e23cdc494442181f23ab2078c3bd0f520ef407886590842221c4ee856308420ef4078865713c2251c0f688870cb2277427194a911be21c452940f188420ef419188870d36007c34a80190ff61cc439d810b120203c42b8954e8e77182c32f873b11b651dc8f5942f13562764b5389dc8e7711bc23984710ac2158c2b4867b13ba1cec4ec48dbaf1a24744a385ad0022008c0be819d1c391fee3d483bc8843221c21483bd084225ec0d38d5f2bed1ceea0384d6884310846bf46e78ae25a1a107c1ed041d108644380f9003e0c8c00c81130842114c34d86950e76113c75043bd877a1b9c493832312fe25743f4c1ab2de91b9e1de832312fe25740f688db13c61a6c34a87310dce45a44de46e7877a0c8c4bf8887003e0064b2b94770216329c48144798ae21fea191c3bd08f20c8c4bc4567830e3cca191c323046a27b4305978b08f225dc443869b0d2a1cc42b388f72d6a23ac47784230efa0f2c0d687e88acf004411a8023033a15c419a8ce10ace24544838423288e1f5c07982050259159e2cd893b02fa26ea191c47912ee0c8c4e385670c165e2c443869b0d2a1b9c39883350022006453189212432026c19a857108de3d4c6d7898f122a247c21184b7288e47ba4c7c0770b3626ba490c9211362166e1e5976c8acf1034477447992ee166c3d48323138211e4373891d12020044011801f0032251c4f689e1033a05f42b344799202221c2b88011004608d448e89ed033a251c4f0817d0d361a5433c84788b370ef44f1898f077a35ec4ae832313a2525449389771206221c008869b00461a543988571136a166c06189e913d627c40ce903b02fa104c4d28465228a3b744de8123255926d64ae9495124e0044011801f01c227ac4f8819d02fa104c77889a508ca148c29289b504d6535a2cdc3bd1206221c2b8895d124e) (ReplayFast.packedGroup 6 0x16a42d583651a1e192c6398d110056342c22d800319ca1f241478cfd07462f1c401c46319951f260158d0b000633949b98d1b0e7e34623d6c5a50bbe175426d84dd0a3e4bea367d077192a0a341878cfc8c9716a42d583651a1e000c672864b18920a3467e8d1107460dac6668caf040a2bda325c5a90b560d946878267093301bc0018ce50bc61754688838f195e079410281c914d10e3e2d285ab2b79099e1b58d108057000c67285a90b56099c624802b05ea31cc1458337067209ac67e8d1109320d947618d0f071e0dac1d187ad147112661338c49000633941458cfd00ae0a6468c802b04d60bd4639802905ee346c31b86350b5216942d583f307ea1eb41b1839f04fe204440a88570f92598403d8d15095e43ea015c2671892000c672849926f632bc015828b053233f46888d1900ae1b443258d15096e26d43e1880f04a20e7c1d187b11a1d192e02b800319ca4dec657802b0b4a43ec92a84af06d20e344da864b1a1d12660018ce50bc21754a2b43818d921e4a133c003052e3392001c0031a2106163698266813b16941c04079a296580a001c25f000633f412c837b0d9e342c22d82d700f21b6404e88091076061464a83111a3a344c13382ff04c6332a133c5a90b4e1ae4929426388c601ca0c2cd0b08b6169424c839f052a0f3c62481c5039232bc665887705fa20e204ec6cf1a160b5c1bd915104c606143588d1a80f31b3c6858d1900f2061404e8cca830b169401d80331a2a334c639409d800633f44018c4900be1b3c685837b05ae3464355826310161f4c12c85a70b4a16ac1338043030a1334ae08cd3004a345c27b8c73013a049c0654267800633f44018c4900be1b3c685837b05ae3464355826310161f4c22d825904be169c2d285ab1a2a21fc63982fd1072023c0ec95f9004a32bc133809d21ad21fe01e8147188a32bc43f84af0966345c292803690ff1b3c685837b05ae1aac131880b2296000c67e82590b52169c3f08d1d1a421b7c93948038d9e097c03782a88d9f1b3c40186330bbe21fc22a8ccb1a2602d470e487f800633f468e86df04b216a42d385e10baa21fc38092930d4521fe12f887f00e60c0c0018cfd052231241498d19005a0dec8a8880b2296346c3cd8d210b4a1cf438d8d172cbe345428f94fc90071cdc68e46cf88ca332a1c7cd1308aa17842f18d0f077e0f641d08be6870312bc25b84b91a2a563c68b426789ee13fc68b8155006d061602185a5092e1b0c03cc73f1a3500de33c859e800b17842ea879280070dec00185a5006e202c3e480050d6e1ac435a86ab1a2a346c6908d1919a6509c6398c490066015c3d6807b00f212bc0e493f7195d00160018267000a02d46654005800a31cc0c283a31a1e0974133907704f6097c14f426784ce332a1a4c4612515099e64a8fbd061e342a0c2cccb000a31cc01b88091076200c4078185079e071443b8caf11ae07246249077192a016413f8d19061e0a746854185800618cc2ef845308b6342c05a8e30800b00dc404883b1006203c001825f017a0d24002839f0d9d0016665834904be00142d585a90702343c1b1839d007e16944c9400584be00dc40587d304ce345401d834910121f9417083811a1e21142d485ab071e4364657839f040a0d9c1eb84170796061400280cd09ee140c68d8d1d1dea20a286cc25f000600dc401880f0692202441d80bd0d9f332c1e8845308b6342c05a8153192a016419f82511a3a0c0c3678828871f16942d5803f071e068a1c0c27b0c6e18d42d285ab0bc2178c1a083a307820fd41c08caf007e06740ec8cca999b00fcb4143818b5605d4102949f15ed0d2601b82671a2a00ec40587c90fa6000c13d8c4900ae1eb403d8ccb189212d468b87ad0076097c2d282e1053e055c05a8a05192a11dcb3b43478c661694311834884cf202c3e4826718e633342d283470702312426684970d0e1a243998d1c870300cc00185a50b56015c3d6838100f232bc0e2819c8f5b045c3d64ccd8006010c0268c49195e015c0e48381199a1eb60918c95199602d4685434784ce31cc0198d17068e010c0268c49195e015c0928380868f345c639880d1092202c3e486330b4a188c1a38d190da21bac2578349a286124a1a3c5a5284e5acc62484af00ae46d2133c80d1092202c3e485a500920d1c68b82671a32509cb598c49095e00b402b807d136a071443b8cae868f01242d287ad0a3e346424986d12261099e2d28cd30e7a346a01bc267006d000e00182678d6a1aac690878d1a31000e0018811100a17842f1827b07860d1c01bc267004e00b401b8c49195e311466540038bc2178c13d83c3068e344c1d285a50006209c401834904fe094468c867d04ce00ec0168d15284e31221a4c5a50002015c13396ad18921adc68c94271a290d1e1b4836d2c2e343a001cd13074a17842f1827b078618dc31a85a90b560dec1f983671a1e0f641a3834900065be27dec46504f618dc31a85a90b5617842f18fbd016a0fcc1e18d1306ce11541d28d0f07b22f9a83bc03d0b4e16ac05494b69f7b18cc2ef8e319a3a1cdc70ec5590cf21eaa622c5a50b56264e0ec819c91af17842f1825d04b2533ca578d0f19fa0e8c4c9487f85c60b3468d48778b4a16acad0485d988a072465648178baa53ca1c0c02d07020724a2282668c97205c3e143f787ee)) (q (ReplayFast.packedGroup 6 0x116c10280731f122b9c186830f0746327c1ef8c9a859305dc02f800104d64fba129c30f191505de02f80010e1a096c19280bd04a60e74182817704c61b7c1504267995a116c102841684bf32f42818cb684a7017c000870d04b60c941c9839d27de0d3c26f82a102ef16a42d3933280bf05dc02f834b06165bf4645417784be0b241b4817704ce510440587d304a50f3e380924284a70b24050832f2cf105de05e83cf04ba0d2c1558325071a05dc1808185000905de1e7838d04be017c1a582c904ba02841558253064a1694184820508b62bcc039817700e618dc31a85a90b4a16ac1f98d6108ce0d9c2d788391e6e35520bbc5a5040a2bcc4968031064a02f431b86330b4e16ac23196fd000652c405d96791416299c3e8815902ee0104886800684cf02f415583250612116c67896ef08c6330a12fc3cf00be09741a582ab064a02f42d485a704be0bf413b83010e021a8c36f8d032dfa0c5464e425f85920f3c12f8cb500be0d2c2d28cef040a0e3457996fd0cfe327497d90fb0232164c505425f80be0f3c1a5825f196a0b2401980a106d20814b7e8c9d0232448462387d11a9e4334ac187ac84bf097c15583252ab903260198031195502762d285df0baa099a02fc3cf0696017c064809c84cf5704ab3804309b9032665c825d030a1d0c65d409d99721d0465e405f840a0b2405e862305560c9406483010c6614d457783cf06d2169402f8267071a4bec3678d6b1aea02746b146cf89fe4a3a133c0310592028413381270a0259e467b87d1219a4542133c5a51ad635b46798c470a06048c6b1942718a9017e18482c9017a188c155832501920c04319853515de0f3c36786e5079e0d2c192839d05420aa402f87bd04ce14046ab47bd875e49ba367c6e50bc2175443b40c9879e09741a582c901420aac1b485e10baa06140648d6b0612355c43b8031064a02f4679958310161f4cb3c833519ae118cb7740c9879e0d2c10280a10062049c16480c90fa2433405e86cf0e861eb612e81850e020da4888915119e91b3e15583250d010f3e1a583cf05920aac19280bd0b52169c65982050f5a34fc3de87010f920bf413b82570d9d1f2649581850e8635023decd3f017a18cc3118d43060214d4a2847ad879e0d2c18596fd19351b3e35186df060e340233fcd530b5e352a1a5c34b0cfe116c6a846b58d6a09a233fc3cf197e0c2433f83d70d9d19fe1028031059202841b484171086210442390cd21ee1f4c15796790cfe048c1348c5d051a33ea367c5a90b563514a7f8d5c879f0aac31b863506820f741fa86cf197e0f7431b80bd0c6a0aac1a083f50d9e32d422d94cf072e0b241928ca90f5a1b7c1e747ad8eba169413187ad06022eb441c88ad04822eba3d6c5a90b4e01ccb77827724a60c02367c2c905560c9405e820515d21a0613582fc879f0c1c656434b860e3422133c2591aba356c36f82638b52169c93941a18dbe1a8a04ec09d00020a3c183879b1a0d027600082c90536095c2d285e30baa0614147826b1aa202740ba85af03ca2a54183885c813b0004164826b051e000431b86350bc2178c65f8d0911960e2c1fa8d4507ba02720b3c81d055d000e08c8c8c8003000c67281a100020e4413182570bc217540b3879284c7000c67281a100020e44690879b1a35059e0c28d1c813b0e8c5cd40018056342c000845b1a210006000800319ca06841358073080a32bc31b86350bc61754688809d1a320a6c62481e50392059c1318ab0813b099c0158d0b0002000c67282570d9e0272131c3f5071a348204ec6e51a2232bc0018ce50bc6175462481e50f5a072404e8aba800332bc0018ce5034200041c68d211a22114c0018ce50bc217540b381c918920a6c3c9416784ce000c672879b1a360bec2d28cd31a2a16bc0b3803903420da40c587bd107a0f520b3c6370c6a169420a84071996098c1f98bac800332bc0008d1104ce00ac685800319ca095c0e486cf189100063e48caf1a1e059c688845303420da44018cfd07460f3c41a8837101e209c3f1834b2d3a1a04000825090071f24133800319ca178c2ea828d051e31240f287ad1a32027453847c9880e105431a863707ea343c68881a1000633942f085e304d6200c68983bf07422e6a133c2670056342c63982db0342000c67285e10baa09ac146829b0f9232bc102881510ef0e343c9481599fa34442f085e31a1e0f041d18ae68f93000c67285e10baa5182133c26708a600ac6858c7305b606840018ce50c6e18d42f185d51892048c13582710f920e2c68783f510224c240f38a3104c60f6468948118b4a16ac0ce47c9989200ac6858d1118e60b6c0d0800319ca178c2ea8caf03ca192e1028499839255fa133cc73000633940d0802b1a160b6c688845b04d601ca0d0c00319ca16942d595bd0b5616a431a863704ce0fd41b183f3087e0ebc67e81a118e600ac6858d1108b632bc1be820515f506860158d0b0006339412b81a120ee0c3c64a41a180063394023802b1a16344422d85a50b56312424c81a1195e07241be8a9c893316942d585e30baa5b02133c5a90b5617842f183651a1e099c68983d91a220efc1b583a11789099e2d485ab06ca099c3258d1118e6343c0018ce50bc2178c1b583c109320a34624464b800633942f085e307820a3c3e442678b5216ac1b28d0f04ce) (q (ReplayFast.packedGroup 6 0x155c0784d119a22344c16382dd1ed9344e7bc82d31ecd344616b82e3297d343e57180f9167534361aa91189a0702b46814d0baa5e2aca684c00f00420674a674d05a6fa0b6c1638e3c98f3341463c8ed69a0b3f8c63cc37d06d63b5263acc7518f20b446864c75858e0b6c63a43f787ee0b1c16e82db1c71340e01e80e69a032e645728b9123ee2cfa67ec0150012068a67dd6fb2dae03c49064cf58ae611dc2844cf3830e3c92678c0b7044d33be15d82b90d125d9a672d3d522f933360068171227d332e00d800d01bd32fe0ec803f03350afe344868b24820afa65cc32502520474b0c4caf9eba3d442598f56993f160c9a09066993b191c3cf87490ba21df43bd87790e321c5c91788ab91560f4264dd327036e595264ac6592ae132461f7917699170aac18f4c738b061d32624c737260a4d12623c57722924f92622c105210d30d6349910a986741fc5dec8bb0e912e76a4591ac97370fb49c783f291cf239c77f83851d75239e1bd837d1d6d0db67818f4106da3ce2350c6a11e3a0f6c78c48019002239c8d04089847a02240ef4b7f86ae1d6a54ac65b2e3928d6079925e943f08cc0d99685247d26d630892309327002419e827126ad260e081815e925b15dc9314927812e4972408c79f0f9f47643a247c9a28e227cbc247c7833e46ac1ca46af857a4cbc15d81ff0c7d154e2a9822e8d4b178438591888a9f521c4c191968a0308d40d9916c868f1abc01a847a824702cc08640cf9e5e36ac0918e128193153c2cc409d852e1474064402b8be2249c49681410be204f404e802b009a079c408402b8b4a051409e802b019343ec14c84dc805705043118137028a18cc29a9433000213dc08a802b052603240508cd919860b3c3e491408057050409e8c43019205043118137028a18cc29a94330002028427b811519be14041a384af198e015c0a08145022a335c01580ce8a030324a198001014213dc0078185198e015c66b802b19b212e4067c0cb0f9e472204ec92d028217c40a28137027a26d400780cf19ae140466d809d030a337a172c57714f1033e0a085f1125a169497d80cf0057330c16782e5005650cc66d40cf828204dc0a2813d136a013401381150d4a1f44067820519511a964c98141026e051409e89b5004e169408a90cd0f8e310c35284910d120ce48aa46a58b4a4bec26e8293198e1a9466149b58b4a2e741a34993822a04f40a08145026e264a352c05700f6418425786a50921264e00085a525f611d4311867b13260c0c5df8bbd15de5a442fa866b11320814935499381421694ae09567013a003c01384af0526061406587d10f8e331c62e805700f524b60a081450be2335c2f88927026e051431986230a6204f426b81410cf60cf42d28c4319aa12d427f8c33183a30d46188103223a2dfa493c1370282319a46bc1372759232e35e84cf2db217c243fc65b2389211e30285f09083196c916483d8e025bda40ec9271c2520563b9917e9007002496c47e381b614d23e4d38501951ef614183c28f5b002c90b43c5900e0f12367c0eb22bd1aee35e86bb22f912669fc84988cff08f40db91ba893319248cf44578b1e23321cdc1b3046a08a21a5c06527790c363b694108593566c3954285881a0ff457c42678b0e13a4966922c84bf23341e1417786fe0df4456405f8d9e4a746b64003800605dc02f800104b616a42d385df0bc20a1438382c904be0e4c89286e32f0e0e7212fc1771aba0a141b480030192099c12f9151101221140bb805f00020c4465f8ca5040a115c18642c980061e341ce428586d2000c064826704be454440587d302ee0c9405e8305059235f405e86230c6616943a08cbf1ae208141428aef019e14dc091942718b90c3620b82d987ae42f2142c5a509ee140c6b386bd2d61099e16c825f800605dc67d400385b609ac31b80bd04be05dc02f8001064a18cc2d285df0bc2178c18681a10dc64b941429659051a3be46a8946708b620e4113800302b2099c50f430d84be0b260bb8d791af9099e0ac8a351919098e65e8d810b5e359212fc0bd04ce098c0bb82db0592097c102830d0536316ca3384991a9d0c362818d6685930b6c05e862304ce18cc131853702ee0b241028cbe859309ac577426780be0004383825b0b52169c98042638c66169431192fb21f6132c29a41a184b616a42d387070d8a1a8a0bbc1a102ee32d20d0c05f0002096c0d0826710e60c9405e8305059205dc1028d03061a098c0bb81a10192017c00088730586513c1eb8325017a0c141b48cef22a242bc8a8834b09ee3bd21a5c80b0fa60cac067426380be000412d832510e6068405e8305030a02cc13190a90736153cb2e8d570e863562164c6df04c60e72133c20505b60684064817706d2327489087d1219a5104677425380160b020d0c1770342352465a805f00020c942d282db040a115c129887300e6327423381192e8220e2129c25b0e1a16a42d382770d461b7c1868d028343017c000817704d61c3412d85a90b4e21cc9f78c9d07be0c3c1cb8d030d9206820bbc2db02ee017c000870d04b616a42d382530dbe099a129c17700be0004386825b0b52169c129826784e61a8a129c17700be00041b486d305920f5c1298cad1a0a099c1028031108e1f4c8908c9110e60bc439f8d0684a70b240bb805f0002169c135887304a6) (ReplayFast.packedGroup 6 0x26de3d48246883b07d495043f98f52101c59e4229959226dc4e38f37045229dc20e8b110efa47ec4729147113e360c59389cf140a254c4aa970d07f1273e2c189cf26c657bc59c86150b8a4bb26c1cf37045229dcba78a05083a2c448fd85831e6e08a453b823311ca227c0d994212de62cba20ec22914ee3cdc6c18b27083a47f44729147113e3d9c5028eff07f30fe45814f678b06273caf78b390b8a28d26c1cf37045229dc4a989550886287a114c229166a2812114cd8304520ff459342299e6e06fc4a9895508865074b6b8237241a08a40758b392dfe10cc2b6972f165d360e2fe8f3707ae2c446c1877d23f60ff44728b27113e419c50282370c8e10140d28af30ac215b406d833b13062ce279bcc6315c13c9687988972bde17242e391ce9e3b0254ad34eff8cc65944a3b970c9daf184c3c981e5052a0f0a76ac64926c53b0e31386390a6135fe3248583240219b24e6c275119d271e20389b7959226dc4e689c697c3452496b49cf8b061f5c44b88bb2c764d8c59786412569271e58e8ec3164e273c5f08a050b06271c570914508122c0a4e3c66504121094077824b138e5624037923a97c32c744e78be1163a3b0c593842525ee511c59c88971c0635fa761d49515c2273c21f81b7149644d41ac843d2d9a08f4a238a05112e3aee2c192d6939f2c444e78a051833160c3238ee8939f2c4460c8b272342273c47287ff113e06bcafb8e03167235fe94a8b2e98332c44a4a8ae12342239444f87ff086e281411e86470cce2cbc04a85930df2424a5f0cae10462445a4e7d74f15c127364e68649136e2b245f08b73183230244e7866d193b225c613d14711b530665f089cb16e5273e2c1857d0ada281460791a91831272e4e789cb0c92287c2218bed2342239444f8667181e24946134be197c2192464e8d7f17d938e607c92749aff10f4a2388970cda199c2c18c0f0cfe281264ec6492416044444b89cf139619b433385610b0615b46078a051832025411e84a129a64fa4b9249cd939a06a25e5c0dd29b50e0635f8380939b2b244db89cd087e06dc89a8a4b06b25b345e59495036e10fc89a8b5988262d625e5c23d140a2e163248b8496970374ad649cda92a2ab45b3877d0c9210e4a0a8b81082a2d2c77485830ada28145c4823d012a036c19d953d2ba927262c9809501b65a924dbcac9136e272458e89cd164e19946bf8a77164e2b84214960c939b29dc5e59117239608dc50285fd2ade227445f88a30fbe225c0758583065e457c43e92d3025e2cbc59c86e513992f2e53b960f15c127264e48bcb17c310346044bcb939226dc5e59145081a2f825e5cbcb1392103494f8b7c97c3104c5ee49c9979626dc5648be11c723aec2fe956f113a22fc45187df112e3b0c50289c901d6160c19792d322be21f464f86e5181e30644e6c06f2c0927262fe956f112e451c437836908a60cbc3cf89c90b06173499e8c18939317f4ab7889d117e225c8a389cd139241f4607857f00ee3272761d6d7283a30640758f809d772f845e9c41317a538e65f08e3917952f865e589b715923aec8a29117046e472c0fd81bf0bfa55bc45187df087e1e0c1e195af149628140758ec305062f8439987092c712f86aea841322be2f82761c065087e114c07893ad02460fcc3cb8ec3082a20e2761c35b05060cdc351826f05f93aee4db8bcb1d7625f621f96fb069e0eec1f69135069e4a7c4be841516960acc15888cf04ea0e5414191749d772f2c75bd199112e451c20991ad16b138e694f8b729aff445c8e58445049a050408184270e6e0cb47fd4bcb936e2adc54491451afd2a265448aad887a2616a2388972ca617242e39073130926de5e58aad136e5b44588840d17ed2e8e06991f09373228c4289774936f2ab44db96d117d926de5568eb70bfa55bc44e88bf112e451c3238b11136e26e422983692f122d9c2208e63140a10541978583193a2e8c71c92d28feb0cdc13587f49d6f5b445564e3d8a3e0c12556cab7155a38c653b840d15812ab65568e3115972b2c53b86491dd22ab2565c5830ada281456588eb846e23aa718ca7724222a225e5ce3117965b445884bcb9c625b442098bca9c6329dc6bfc413154135d62118d7e98774d44af74c27940a30562c18ee897fb4a7c5b34b35a402419a564cb351592101c60a4be3a292199a5c2c5832c9219b2564cac9166a104c5f14ac9959238c461d9691166a5e248a28b8495932ff459a8d75184e38f45c281fb088242345648e3126aa30ea71ed211166938e637295d69c6335d43d48c26936b02544da4e1dac465b326bfd12f0796480a6bac40d166935ae18282fd2b46544205cc0b907c9359ea328e1e9ac70edc1dc88cc8b7b43f42de4d618efa06bc21d911b11be238446988310f3a586c9cd4d5d893a356621e80f924bd186697686190f693556328871b09c6297443388d1213d354621a87a283c3183411a81b303c1154632c91c480cf019c2ef863f0aa25b926a4cffb043e3a424c4c9891afd35166a2893f081a26fa6a2c3fd080e251269fc2851a7d0d7e331836306be585c3ac97209a7f2f3c2038afa9a334e8c2748d189a4303c433093429a2f18a41fa496192c20b3468b4d1d847a4c2a68dc2cd1f6d3466004801301cd345e4b082c71ee9345668a82cd05ae3c5a68acefd058e3bea689c47108e6)))) (q (q (ReplayFast.packedGroup 6 0x48a60e08281078107a685081e90d45487e88f91d8a3cf08fcaa24e03812e4912542c6130ee2065cbaf89a103be4c6c8f349e581e219844f2497b882648445e648cd8bf62a12336c66d1c0615dcad58ab2898f08d40d98657299a1cbc90f85a50c16198c3c1897b2ca2458491d90b3031e2e3426388cd2dbe5a7c1e0521f832e1402868d0d108b9485e3058591090216ec3b3878d2c6a4762901c4190f4547ee30287712e2147c62f785b6a3cf50343c951df900e47662d28fa70cb64284b5e4bb98f0246248508bb8a3af47143cb90a123125732840c77121021aec87f51cf8f0618142d287b304bd47269e587a2a2e70f2c211877d22e6434686887a4a36f1694ad1882ca36b1bb43c951a7804a063ca5a519f8ab203c260dc71b18353eee3908fbaa2b3164cb1b514990561c9a89fc5dd044d44c664d867a910b15d4442509fa13e0e52143c2b305621a8c0128787050d329e0c98275072529860638a60971b06cc33184f9171a329c01251258c4618cc29b5121a4520c8a514c78314513b5e3c181b71dad44660459356a22300fc9ab510d8dba4292885c583034901fe0da807f03cd43ce5b6847716dd439e8a3912ea1b305d42804ca7994e5b8286bd6d5004943367b390bd8a6614d424192c684cf19641334bbd8ae2511c5de50af84d651b484fd2d50725424e2c39276a11b158493a508b8f8e0e72839c1cb01d65dba838d27b0e99418632c83030a6e14d42c890fa945729349088a2a9fe71e8caa188de9fc71654abc4fbd8382233c88f95809c3b06dc3c191351c393dc614182a09edb183411f8ace8fe717dc3f94f678e46514a792c1932e1538e62b48e389dff1964773c58724593ade838836299e34ebc14f47398e72513c67845138a26148c31f47358d261cd2662c175040a331497e4d8381e615c4190812f0e9609ec037954a994f18dc1134c9b8c52089a0c1c18327391cd634c87349867040c9304c1b8aee1d22607c4131545300638d8746971b13e4083802496cf108c4264b5981e65ca24aac5712d55254e33c8ed88f430cbc8eb45798ae203cc3a48543025a1c5490f43f9877e0f0c07482950522401a114c3f90af22b843d0895512a6287c221974f140a2c443be841904522b241978bd28af315e4502822915922cf62bd89cb8e362a4a408c75d24f515e61fc88110f42184c1148ac90e36194411e87a9167a11a459c89cb162210ec6b0877d160650540448579165d272e21f8be52ec120464088a0507f22c743d48f25167920461fc8b1d0f42082411e89cb080a20424e5d6570f4126d647188bf2bb12046579833b29c115e604a956287f30fe43d089cb292a08a45648811140a030c2bc966f11461f7c4da939116b126d61148ac907f2272c4088a050af21e84a4a8653171a26d47748b66971b272c3d08b89836e10fc89a481187f2272c3d0949504522b244088b59136b2ab41fc4811847a52543298be5155a2d9c38d857708d21df421c8b89282a20445c086e5136927be38d8d6087f3272c3d089ef0f5252541fc8b8c93df1e844e581b7087e44d4bb0824113dd2ff6135936927b20bfa5f6c1b503cd02260c98088975b51dc50f49cb880e2eb43d087a913952f4ea6192889397272c60d4bad975a2814203917916e52eb63d0823d04522b24329840716e646b4472889f082a2eb419d846708a219fc60786670f52306a567c26b1ec92b2e92588d095270cbc6194a8980125c5a529c32f0872530c3a449f18e7e3d524bec5631eb1172e2b185ca8f431ea43d08a77167a17f41148ac927c6225c8a3897d23422c424bec9f112fa07ec33187a1167a08a45648a770bfa4f8c44c88d30e3615dc32e8645222e451411b819f16061e0c3ce961b0eba0e2465a8ee51d923b9cb4a8381105925f63d08ae1167a08a45648a770bfa591c9f147a194a627c44be87a1159627c41148ac90f42466420a889d117e17f4529897d08822a4cb918a888f4327c4529897d088208a45648c0108721df43d088e3117e398c544d5d91409294e11489f112fa2a2488b8237140a472c0758ac901860cbc5294a8993e225f48a289ee92fb25f45448ace92fb25f456796d117f92f0e31c863b07e125f65678eb7159e25f44f84acf9b062b3a4f8c9f1167a29dc2fe8b1d167a08a45648ab7a4024f8a4f8c407194e08a45e18bd315922adc2fe8bed156e466444c88d3082a2eb42fe8653193628144f8935d0e3605d43ce875d2a552f0e2038ab7194e466444e88bf0bfa08a45648b7323ce06ac94c85770e362f0a653c4071835326e11b833b139d2fb69138bec97870c443a449f18ca218740f78ab7233215dc38d889910d256c24c4c0f3194d08a63d4822887f34844600422989ee08a41fc8c1b167a26244f89495171a07b421e9179235a281447287ff082a2f0c06d833b08ce10fc60081af042603ac8454be5887e326a4f8c989047a281427b8229167a0fe460d949522f22e324c4c3f909ee08a460d89891dfe110459e8467082a0cdc5e1498989ee08a459e83f918363bfc11b8a0508ca26244f7c41317c9262622081fb0cc627c44f784f7228a300420a8bc308720cbc7fd8d27186a1cdc98284e904d63dc44c48ff31ece14a429393689ecf1c2c8d28f378dbe5afa77fc4f704522b3c59e8d838fd22e324e7c44308cd071e24e832f038d0fe627b822907f1) (q (ReplayFast.packedGroup 6 0x2eac37285d126661e4c8d191909233110c0df878314960d448a2959d139e119413587b7080e27f448c85831daa227445f92890e922ad438a936905fe0374ab149cf866e273a336d59b0cda466444b91472406398a336ce7f0c92568c20391a1244e23942fa889f04521dc433655a3880e2a92acec4071521566e2218e62ab2b1d743b88323045129de2fa85fd14ed564e0c38f4a904b0c7c4128544ab1f13a42c4958527462e8a86bc1b32de2435a9a5c1b3269648fa4f1c95d081a278aac4cbf9081a2c4aac1d21117dd56060db9134aaff2ab454049938116264a3e4c8d10f9223628d8c629236155eeb23906aaaf308a4ab6d20120d50b961728a72aacf3b6c80185af202d558e12d8ba911692b3607c8accaac34cec7bb91dcaabb1dc4aa9c60521fd4b163b492c4aaa3205c3c947478e3a0ca43a349878c0a261c54a48898b42193444455478cce2c2a440c103186617b4116486b910218744354eb7a3963adaaa2c0c30e3633d21e6c3cd14d20f1c535554388122bf21e6c3cb079a2bdaa9ec0772aa554e63c181b7078154ce0fa8b14aa5f12dc2d852e3865e47b229ec4bd10c203cc29e5235a5c648d25becb7916ee2dec4648b7c80c3018485854538c9a514aa2cd4af28b250ea859c7831021017602e8061216554969de82a0aa431b9487f55198b2a14caa7fc5f902fa072aa79d21915f9276e32b85be929b276c206894c95c32df42068ae0a9d3103456b54e1949e103450854db944e103450454d996ee103456d54d794ae103450a4d5d8ac235729c7c87d117520563068657032e20549c74d5183ea3542a65cbd907922fca6d7c7371b5d53260f68b6aa98718349774435886a289aa5fc0eb254552de0d58730a96352c450654b58b0201dc19f8dcea963099450254ad8ae24daaa54c57110f910d621a8a4ea8a719445644d858242049c6c24df1824a37c2a03d4071bee04947565407823e045c72d50cf8a4a501a84ec701219d11f6017847c826704ccb514c3784b642749459453089130c66188c36a33f06e4b50447388e211cc8cf54a38bda1b8a99ac01326690aee21f82ba99fb33f4990434d80120d32a50c2c3057952262f795daa55f02b417792aea90b0bd4943509780ba425aa41c2c301bd52063149768a8f74cbc39b881910e651eaa3fc6050c1e43ea878c62721e14b9e31392e6a63318a498c51338a2e44ca384c7090e6551ee36e855886c350141b0547989d250d2a31c45f1245518603288d6a1bb028486e517ba2f64eb2423c5a5108d517e23b894a83bb07740eb85f0a8a70ac4946545185860aeaa25c6632e595116946822ea8830a8436f94d08fd71fac154543b919e0f02a12c6610a920f94b3a4599895e166224ac4af0929042608a8108a2570b3c89542618e020bb4130542381420b5406654218e1a4d1a9c2d12b270a50c2895c03322554d1e1759346a8230bbc62b540782a20be407250dd806a437423d53fb942a11dc50253f9865e289a9f6c43d16ed4fa60798b2488574fa458a842b16114f2e21393caa7d3106c20f8b06a7bf0cbc1968a12a22715ec2b98a14987320cc5824c37a22630dc2b98c38a7b34f6407780f914b54f6651380f316f543ce07780f914312dce8798b72a7ab1c1c38883b505814f4e21493cb88662c529e0c71b16f12ec638e8bb0a2131c4488453b78e362cda70dc71b1851384638e871b177d37e66fc8e110b5e386a9dac68b0d321c9a9cec70f0f314e6e271856327213546aa188df1aa14ade03b85ff10ca1fb495b5391911221c446f959d0a7d4e3ea2586010cae54929c6c19b2cd654623f5c03d0fd543d616190f4a6fb08dc88b5365882629f29aec72b1c3d43d670f93812b4643d29a5d42304592fa68d18be8a68b4f0c9e081bb14954d0e9088ba49ecb3d940d896929e7b447c01290a129d1369e21f84668d77195c305854f0d761e4a5dacda709ad11e623c8bb51e7a4bae2e892eaa683085c83c533da60a4b2e85092caa66705d40be960704514466004826d22314c8e3929412a56f4adc8d151df8b4a477a30cc5690bfe1df430c4d558ac6355230cc49d0c311e163c2835b24414c7647091a08acb159407994a2a63710349604bad88865bec3318bac94a71df438d857b14a548e691c93928f7b1e1c3de45538cc6154a98bc34f215d4c261378304a3df57ac2b891eea60f03c40818faa94c306341a892708183030453052ed81ca196c9f6488d911a0c1296ac00b25a94b968c090fca5bf2aa423b8aaaa0f7026483d52d99e8a19e481852d589da450a966cf670a654b2e9b383f2a58f10ec96552ad9a264eda94ec76f2821131e90384c6a53310241425293826a4cb223ec6a908f94a3e0169140868f140c1a34b7f8f2a2dfa4e0c133138142163279084964f08a4593527b8b5a4c72939c6932d95379eb47962a9b4f11bc9f44d87845a379c086411da6ca369c08e8d86a4df195c300830505fe02b4aa3512da25a13720f4c1fb0cae180432f85a5069e06fc22295a903d21e54aca43c5804a041445a41e983d21e1c1e2526b83fe13b48d252638ee6121ca43448d8ee61232930c3e90c7d497e0cc89aea4a7063ca9052458aa212a488f5241869e4882917c6610f0e57324d3c56f134d15362a685f0a32f26ec8cb9487009a1e0c305865f245e1e4a918c5ed28bd48be377921f25b9) (ReplayFast.packedGroup 6 0x5d4456875d0bea5bc430994950cc6427ca02890d04ba1e2c34985a90d3e17c45c684ac911f06f447a806f00f208cc0d9822d01d6223a486c613238208a4456875d0f261dfca0248f5917201e2479c9151e691ce603c9495046606cc76a8583065e228c39c933e916722e40379495046606cc2c1832f025e118439cc0eb1e1e4ecc18a87391e2d223e76a858311461f7cb8c812e910f002400a888690ff1cfc18f41bd80f221fca4a81bd0826101c51d487f837a01e40dc9495046606cc8e082290bea101c9138a44837b06f403c44998f0248da0dec2332ef906e65d680798cca01e43d54167ab5207ec0dc80bf251903ee30284412b525e2c0b340bf85622e6a03cc0fb037a104c22080bf2332227445f88a30fbe226c3f68897228e17f403c8499244e21fc4c889950b060cbc969879f0e921a9c3bc877b0e2e223c4598c9f00ee1baa43fc605088207ec33181bf13ca1e0c1e187852df6477c0b38415065e4a245ca41678c0a169422081fb0cc606fc3c183c30f0a201c0b34499817e466444e88bf04520c8c18ec583065e553207dc1bd082601e407d80bf0bfa489c51c91cb01d606fc47988f5088207ec8cc8897228e10547c08a2d0f3e28fc3bb85d1020e0414525878506b2009418e85a50c0a48bc0b3431d91e623d48cc889b0fda17f4114817d039601bc19b87bd04da379c96541bd88260c7405f8079037a110c03c80bf10fe08a403c80bf037a06fc3c18663078618142d285f100d65bec4f285832332227445f88a30fbe225c8a38415121a0cdc203899b132e0cbc969879f0e921f2435387790ef61c5c1368685116a22c407584990dd524368fe8b9090ff06f43c183230eba05f42c19199113a22fc44d87ed112e451c20392d30f3e1b942e887932346183c5e8431d817e466444b914701f601e420991fd14750c362d2887e817f104c05f8079153203ec4d989f8817f104c3c18a9b088206fc1e196fb0f0a07ec03c8663122202fc11485a50c0a201c20a8a8d02cf0c3496540bf95361e0c22081bf078609ec835889d117e225c8a3881f0bea01e407d89f9121e24348e580eb07ae19242c18415065e1e7cae98749063a1de43bd80bf0e321c5c0b349b38c923052475c56d0afa2b1207dc0fb035106f68cc8897228e46848ac40fb846e01e407d9199112e46340fd844126fa23ac8cd822b034e06f407591af2332226c3f688970bfa2f240bd81cb00de03c411b8f8113661054906833d26ae09b45d04bc99f022f228c6c0fb2b364d5403c9199112e451c2099159a3fa2f1207dc0fb15361104b914a9b80f2104c2038a9a991f10e4548cc8f204103ee11b80792b362a440fd8441272e08ac07d9158952301e45485159af022e6a548d1591522103c54d515987fe100c5464e7f881a39fa85ec40d080e3022840c40d080e3012839c40d080e2f9a446d0fd1119379e3448de691f3036c47c4e7f880e2ac203cc66500f21eaa68cd3170ed608a264fc5fd0b0604c464f820520e529762b18a5c99f711cc9dc4ceb88e64eea1e6c40d079933363079158983734641a649fb846e27ea5f4c23529852b861148ae0850f096c1434bb98cc2475a2bcc32f0af1221e443819a975717845dc4ab5803a49aa547c47124892946b0e90bc9463197c90b46fd80363332352c5e70d490b5616a86fc945f13dc93d4a038f0249ca500c6052101071e2c081c680cf179403349fb888633ea04ec09d25f523f65bf93010f2523ee13a839d008a0bf247ccf6706091f262c1832f13ed19b62b6904280f319b43e4919911361fb444b91470bfa01e44fd88f9065e47f4913879f148a17441358aa9149249fa47cd199113a22fc44b91472b2a0c942068369073e110c0df914514961e0c1a98407065e23f447d88f90f3e09ac3d987b70ba21de43bd8a49073a294495f918d0552379c1e886e50df620d43a287190d0927ee33687c90bfa01e420a89fb13020cbc9138a2e93f7466444b9147065e47f451847c980f22a3c3248ab5065e27ec7749227087215f43a08a030bea1f24500879d27b608a255ad145065e101c4fe4a8f80f20c9420a823708ce1064220959d0c921e8c472889f0cce101c5598097156929260ba817d073a26b63b8822892330cdc13589f69227025c67540798cda105448c8913151e11048cc889d117e228c3ef8899211e225c8a395950bfa489c3cf87770ba21dec60d8a490b064b4c3a486e50e2e1e4c2ee86050c1e485411480eb210a0c8c097849908d6597c4d680789493466444e88bf1836226c3f695950bfa28bc5249333039601bc554c44104d60cdc5544ab58df23e1a554d3572a76273a547d5952332227445f889b0fda225c8a385fd23fa489c3cf8a450eee17442c192d325121b945f587932666183c5f44913882a19b448c891293ef1d2c3a486e50e2a0aa4af68304922719244fb89130872489c774877d282a17d42c18a0314021e9c114491393f6160c76a8897113222748a3908f117e1e7c96992890e921ddc3bc877b0dca1c5438c8717122612bc135833729bd244e4898aa90c1e1e4c3ae87710452544c4568039243927de4fb8c15151d273e0de92149233110c8a2878312324664aca889d117e273c203826b0f6e1ecc1ce92bf1f0e1b943a58a518b0615f452849cfa332227445f889b0fda225c8a384071462160c94492d30f3e))) (q (ReplayFast.packedGroup 6 0x101c55684ad16de1fd425680890c0a1dc4a078a8109f64662191d211178905e61918b8502f10c8e256840306461f42201cd7f02f10c8e044975f06450f4e9088aa4864712b40bc80890ee216ecb8d8175152a11d42038aad15022db48338583256e226a18ec605268905e655681790112196c2568407144a0c742df87d0863b12b40448a810bfa466444b889b228e2194191841316a21dc42dd8b6d0afa18143b8925f09a625c44b78783130e126c24e884716e2562c4674317890216ec66685930ece43320bccaad095a0c5c0bc84ad0cca100c1ff8d0082f30224baf831d23ee4a7c0bc431d895a101c18bc4151685060e3dd866a811308a40c18088814f1d743cd95cb0f25022611485f50c9219acb238089063a12b4197858312c6259411485f50c920c5c335889d117e22644698897228e029c0e2840d182a4b4c4cb87a3169e1e7c3a486e508321ddc3bd87790e2e184c70e8a290f261efc232934f107e4c141e98ff0863b0c7405383170c261924256822901122e242bf84e5065e160c2fa866b113a22fc44c908f112e451c60a88b325a62d94372879f25121ddc5b187932e12436a2bfc649095a08a42fa80890cd62e2444e88bf11461f7c2bf92270dfd1d8e27494e30abe4d5c77c849b00de4b4415046ff882a0cbc48c8b4089cb30545b04317814e13940448583045217d4324866b036e228c3ef832f198a0c5a272c2290bea19243358897228e12b4191d3770f45029e11480892eca029a18ec2292eca0222053c0a70cca12b40448115048e192418e8415167e0c8c236cc15169d0c8e19b8da6863b192411485f50cca12b40448115048e19ac44c908f12120c7411484ad0bea0224324866b112e451c3328115048e0cdc272431d8c9202242568415182a2d02053c0a7062f022411488ad0bea1924335889d117e0c72053c2290bea19243358897228e12b40be91fd15010226114957b011212b405384131441029e114957b011208a405384ad03061d8c5a740a7845202240539657033e12b49b283230bea19243358899211e4214359846b02fa226c3f68897228e0e7c256840d03061d7c4b1846d082a187459f879f0f460cec6d385d10ef646cc45587170dfe0c5c18482031cce04d46fe4917832621640ef4909869e10fc74c96eb213d2376075977291170d3c84f843f22e24c5c7c4801f19912166020803f073903de8d08a7e8113022405382292af603da27dc89d117e225c8a3879f24fa24b207bc5f501ee2e242569227144503de256866513ea091caca96ed0ec6288a044c0892af608a2044c0a7045203dc27d823d0c265bc442c877d047a01fc04485f5095a192421c81a5282a15842b6890f082a2b3c445489184ba095c84f488b92be2d1cafd8b4890b308f42fa84ad10b21e8c20c8467067610545a04859847a12b432488e5113e10549f1866716822d8c4e48b608ec717d432493510cd513ee11489df045217d432480a701ee19ac44c908f095a2164842846b02fa0c8c3af87632b2a225c8a38d0906d210344b4896d082a2d043d1879f067610642e8877b26b611b430e941b16ca1e6c45586ff05560c5c18483ed11f60d540ce93131ccd11b62fa86490cd6225c44c87f10646105484790850b425c4c445879b09f611b242cd22714fd03de11485f5095a19241a7843f2df60fb489a95810cd62264847909f01ee10fc3c18e99264e0a3c89040f79212105453d82b11399029e053957901ee216411485f5205a2244b2b8413147522462098bc490b355e405387f5895a1f462098b5081ef55e405382290fa212b48358897253e03da3e8c4ad20d622648478a8104ca2d42129c4a129a62ed2053c229095a029cabc82532af62892129c23d2de20224309823d00fe17d4abd84ad0c9225bc4b8802504a6225c8a3841516860cec272d20308cd094e33486670ada2db4a698b7081ef492c54040a7845203dc053956d132a0cec0bc9595253e12b48358899211e05e4842847504a613dc4938b7284a712b48358899211e05e4842847502fa0b0c5b7858901b614cc38a872108da080c2728b6d0afa37fc13582fd04a61f1a272d5d5199a1cca236c3230ec641ac44c908f210a05f444e88bf11361fb43f88897228e17d42d0864911165c4c01a80a301961f4442c906d08f61e7c3a285d1096e072a0bcc4ad2afd029e114899108d2029a07bc4ad080e27f494f8a24814f08a4ab68995058641ac44e88bf11361fb444c88d30fe2225c8a385f50c9215b4bb9941b0f3e029c23684e50ba21dec3bc899701ee05f419181cb0f3601bc3fa874481ef12b448b8a8101ee22443e98179289a237401a80ca932f1d8c95d4995845212b48358897228e10548d68b42932312b48358897228e101c8d68b70922b1dbc1ce49118c2606cc79290752de22e32487c6950d361ccc689490d8eba16da47ac66328ee184c0d991cb24a6041c0828025032a5c2a459c0f3134d0606309930723a505e60bc818082c3065c3b889a12ebe49b207fc0ff02c1223e19780f3025d1ce612e91e8895b01e40d441b98206460a03cc88f08c201e447a808f010601bc0d981bd0372198c30990ed095a5a0c9de87388d3f0a843c689e6895b01e447a808f0106223c0d982332de606f40dc8649238208a483588a30fbe12b414688b2895b08cc0d991c1045241ac44c908f21da) (q (ReplayFast.packedGroup 6 0x2aa4ad484e50dc21d743c687710fd608a49b48ac70e2a1e7484488d11492451c8d08aae8dc30e7442c92bf25b6273a272c06f0882525432a860f0df20244a2094d105421a4434a87810dc223f43ae87710452139438c843923f2237c8478fc329f23fea38ccaaf065e292469b8edd27fe512a272ca07149a29240d6826c893309ac19b86f90b76534477a8bfc84db1d743b892650451059e05f826b08da03b419b8167048e119c20c8a2b14fe295490891f9149206b4470832f0fda3cd48d194410df22e0a0b3c0bf04d611b4076833709ca33fc114833704d628ac53f843923f2237c47088e311ca21a44328875117e1ffc9058b83065e1604aa285f716b21d2c3a48b8717161b9438a944105420bfcb218762817f11b40768927082626944d18bcd066e0cbc51284390cc607eca4a84411ff602fc6939305186a4b2c37786df28820a9c1368167288a126496d446d81da0cdc04484ad0b4a11b4269826b09ca1dc4123946d073a119c1ef83e107c627e417e913d15123bd49ab94d10df24afa236c0ed0e321d842568655220e11b23b0c4ad0826288238cc0ed095a10e425ecaad08262d3a216c43912c51076984883e84fb2c4c61c8b1e83070e740b6839481db0cdc0c1827d083a110c0df96fb0f7a10b4076895d163e0cbc21991fd1ff6238c61a88bf0f06292c94487b707862cdc13d8a4301d6449c45a8a8d06c903b6216818304fa10742c18bad073e0b0c229832f1d76225c44d88a3113a451c43287ed0fbe22fc8fe879f25a64a243a48941127a29b42e885c70b9a1dec3bc87170e321a1441a88b10dd6457c03b958722d6468c07684bd11820f42216c18304fa107450e8a1123fa239444f8bad2bfa27ca20ec42d0ec22b8c20e8b1e8ec3160c96b8897228e41fc51f442d9412287451c8647235a27cc54d88e526c2227c3338a1484fb060c19b843f2b521e0c3db827d037e48840fd878523964514a4a80fb0f7a0d640758229033e10b44ae8a1d14f22c14965832f02fe1b3e9828edc885b41ac44c88a3211e1f7c1ad86cf085a01bc2c192a88d9f25ac483442dab524b2c1a18de686b752c44f9427d866e369c21f95a9111a091c0db8a290f7a0d6c13e8ae3143a0cbc950843d1ff607ac99e427d866e10fc3c187b7111a06dc3de8a2906b20d0c1ad827d1d76228c44e87df117e1f221a1d5a904de09b479e427d8c8e2234ad48a09087a492c8b2889703d6199c9658a1504de33fa0d7c26b2705060e19b81af04fa060c589832f0efa468421c88e111c620c443a88bf25122cdc2168a790d9e2c7c1a18b0504d61d8496987490dca1c54a68869128251d862c0857116622cec37c94412ba91b3e21c895912ba0cdc22081fb1ff63fa461a930507924b2c58286911e6d10b64ac895d046652540d990ed11720d14047808316622d6459d84f9004a06344c3418384fa06bc3238c1903062c1c59a91fd14d623941a2889f2a8d060e1978583126a24e449d89370c8e0cdc22081fb292a29ac83385fd112e228c44e8183228e1f7c45f879f0e9227dc3bd87790e2e1c64135826d0d0a02fc45894450d9e1baa1d5d201267509f60d78a1d141e191c3be8439282a285413e8345813222e213ed78313e506be0d78ae315aa306450441af911a0cdc161843d07562a94589895712b625640d7877d23f203bc907832f11be238c4728a79104222fc3ff95df06424a242168213055609ec13e8b37163e185c0f98345160a4c4413594bd05fa020c97843458efa358438b87192d5e206c45483450ec2168a552c5832c924b5a1d5c43d143a283c51c8647035e1df48fc89f3282a238450a8831013233fc37c826b054e283413d83ab06d60eb254dca3b046627ca546cf671795126630784989503265c203917916e928962098a2494ff45e45b44a21955a288252ad179151529163f694fe948710cc8e891fc934f269c57c4a3fa3fa2b5a51dca111412318c50e4a399412583c50e4a2d8826249c512d17916b511b6209846c94475d448fc49fd8bb217b40f349f9aa3a0e524e6cb0b10662bf24e4d58316e926ce0bc897a934f47d4569499b880229a24cbc40714a926562038bee93232c1c2008af6930f2c7c2008b0492f7104c2038bd492e318ec314853105f614ba4b7c5590ab6129c40c496da3422bda4b4c51d1c7902fe0ff801b017d25962fc85b492c710f4511495f835e10ec8c7911a925b104c4bd8b5a924f104c5214919803e004c005801b0fe922b62b09577186122ae2b68583143122369418faa907f56a4180830505620acc13686a3119e1ef22dfc1970ee205848f8955e89cb065c3b88a850b7e0e741cb846308ca13949df47f5ab525b1a239cfc5029611cca5c47d185fa0c1415987248f7717f40d5918b221d1bfe1c592e50b8101a63c586d9051201a403588468aff3eac0a1890e89cb0acc1f483570ee21ce4302838b04ea09dc17796070b82223423792cb231246d2201c52f28d214c21e9c43f069e0eec3b8934d2ab90c8e2bb892d1eee4b5a0bcc407080605e425687d108260c8a0bcc403080e05e404484ad07a62a144d0823d08ea15fc9088b6f09ca28922bfcbeb148a13962bb871b1daa030ca3e43d38806101c0bc84ad0c920f4c5b78b5d15021df42fe857726ee06921e9c407080607b41e984e5232913eea77940489cb12b49bb440382f2) (ReplayFast.packedGroup 6 0x65c0c7819506ba133c09f87650caa03b44f4897f134a27bc4de413f8b4a184c03f80db0cb63e9c28683b10932162409f80f10226079c88f82b109da17a431f83012c421c543ae85438caa522c3d144cf832e02fc19d8467087e184c03f84190a861d9407680f1121e163426745439e3a133e4c286490f46239444f866708262d521aec08b08da06540c780bf0676119c21f861300fe10643d484cf01b63c741ae850d1662257424c87a301d64c4c4718093167622b443a9274899f065c05f833b08a61d940769419129e259c49989ef127503b60ca818f032e0094a5c82b105fa0c041378ef529de418c076435d811611b40ca818f017e0cec233843f0c2601fc06d850d093202fc19d8f1d08ce1064323835d0c8e02fc19d8f1d297e2c2c5f191ac88db02fc3098acf08d9126606d87b702b111b605f861301163d94b9b43b18126058a0fac57d1615022e05f833b08ce1ea404586050a8607d40bc897b09a65c6c3b885c1072e0e7487e83b108d907d6045893d03e90ec62d287832aba0ec4267446994e611a453a41f58932150c05f833b08ce1ea44c3841903ea191c48388fa83eb10645368a6503ea191c8b244998932150e04580bf0676119c20c87a9087e22e449a8543127a24b22a1ca7915c62c4c3d1938911c2238c472883110ea1ffc2a1893d1609150e1e4895f2ce60d0463c830f0426185c30e8d610e2a4edc3a080db0cb6150cac28b3a926b022c45c80bf0676119c20c8935127a250655693652c62466249ac0bf0676119c21f808b083222e449a8939127b1dc4a9549398c8e230456e8a6515aa15dc2fe93749183191c46049359bb2249e32389112c62443a488ca6b291a29c2454c0bf0676119c20c87a91152139405f833b0f52119c20c88a9276e2c7ca2991fd11be234c3ce875d066d22a6114817914ee190c47d91f5156e2b72272c40715721fa45ba408b817e22a4272808b0676119c228833704d61e34a6e8392920f480488748fb94da583456b48a98116126232ecb07291a2c5a272c08b04521ea424c865d02f2190c27289a72e0a443a32ec97b130d13964cd8a6c893302fc19d846722c21142045c7a901161d9432e8499017e0cec233826b2bea22a41ce835507c20f8c068878d1a424ebc7c34499817e0cec3d4808b08ce10fc20c88b90932139447d9453125a2c1458993b71ac123ee044969111832304475d647221d2306539871b1181126630780970df20a9c24c909b2ad5022e05f833b08ce036c04588a984d65454afa47b781b63eac8dc911f056257ca045c8a9017e036c19d8467087e10643d488b909ca022c0ac816301d616243db44e58452193447d808906bb2b54a468ada811702fc040808b06761ea445488b901b61434233843f0832139409f890f223e02fc09f890f01d6036c114864d0f6e13a4989835d0aae4c1424b85330e2a23ac4968b051ac22c4a475c2290c9a0224b0688c194d23584535435d8bb217b42f584a702e658f41ae92cc8f6f08a43268ac70b42241c04488c10f6e443a460ca7511d65ada272c8b9115202fc06d833b02be15842c480bf0676119c39b82290f522b1c21f85a10c9a241c04488c1051a13947748af6920f24b459d8a7916622c4c24e87b491f724b457148c1817e0cec9d948b9a61602fa454d5c5017d219604b95b286233aac8208311201120fe5568a7c906b1bbca73481b8dde0a9a1b5cee106f60df41b58ec6900303bc0798ade87ff29e455c83ff15451fde8fe8af88feb208464547eb8eba50123e8c801086d1f26053879c8f6f1fdcaff4785936a47f23bdc27b034e0f023bcc4390ac91d96347825704b61a74ad4872508c20bfa3b1c76502fe4aca3b0cbe123591c6637c96f319fe026497d93a48dc3423c4b246cfa6a2419a2e8d76504511396764878f09c9152e34986ef0f025b22272c78d09330a8450194d085834424160433784d60cdc1ce818327fe1f1cad088fb2a1a4da205fc7a9017d10eea6886f50fa10fe65e1840307d90d0e238846f09a909b657b843b15a5059e850911f004a0fc41ae92ca81f7020c5f640eda23e428c15891a6817f03b407d8179017e059c1a18663037e110c4d9826b07f23e1caae806f04521264203875d0caa2ae4524826d1f86174497044999f0e1ecc42c8fa287f30cdc0bc878307861b9437c8791052a265c2038c1115720cbc2c080771baa31342a583f8868703b407d81791501059e07680fb02f202fc5d68a8081f702fc19b8da701f62e248a2824681f702fc21f95a9066e369c0768167048e4f1403c80fb037e1e146078229033e1ef4209892702fa269419786cf2595059e19b843f175a22340b380891459059e0db87bd0f061edc51483590686184cad4816705521e4c047876d1e79059e51483592b521bd43c690a11dae06543fa40bf81da02fc0bc816709ca1b841358655066e265c4ca84070e322ae437c832f149206b47c394411dba01bc048826d09321f1a38cc179132e26542038439157230448fc8a49035a5dc2370c233066e09ac26988b9068a184c0d996f1150a564404186e121be534415086870d221a543c0880728261c9401289110c464bc42ce92d48dc35bc40d9861309a61e343c5873929762e3486b93ad2705139607680bf02f211b620389c882cf03b44d980bf817e09ac23680ed0caa0cdc0b394950882)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a749914069800e02fc19d82372e4604fc221844100d207040b480bf000e5c8c22084430676036c09f806901da07061ff89b304f904feba780be80d302fc19d80db0a1a001c11b9723260e11040348075027e05a6b8d826b093104fe05f80072e464c1c19d823701b6143403480750c8e04540de841908861104ae289110cba27345f187a280eb43b40c78f2c80d302fc0039723022a06f419d80db0a1a08dc20c8443088208a4034807501db09ac0e04075ab8a04fa034c0bf000e5c8c08a81bd260e106422184412e1a249409f400781da01d405f80690486073c00340f78ac6297445d874481db01d405f8069048607cc0b48b870e3608f400380f701da0b943c183d303e208a45c585f902fa4e2c844890d17050b9605f8069048608f4003807501ee07cc0768169170e1c6c19d8b6904d606b421c91a10efa150c470875d106251b41a083ad04f60a8414f86ef028e10ea0f9c00700d202fc11e824300ea1fa407b41f1817e10fc1a791711d32471c5e19505264903de6078a8b0d0210fc89a80f5834e5bd2045c767137501d6003808902f205a432a8aad00ea03d41e985fd0116466444e88bf1132234c44b91470c0a15dc38d879d0f3e1ddc05340f5800e01d455680890c0a05a432a84bd0f06466444e88bf1132234c267841316ad022e9138b6280eb001c0bc80bf00d208f4556808902d22a1c2bb92d7112e451c9b283d301ed001e05f8069048608f40458a7915c6001c3108b1e800f022c05f8069048608f40b48ae3166e194453c93b712b22574172800707a608a492585f910f63462003c36907ae29e40d5895b12ae02fc161845316264a9c961916925461fb446881f303e21e7439880f504d6105c3ae8b3b073a210c94a8175000e2cc403a85ff03950b9659b865115c629e49db8b050ec635841148b130c0a1e0c21f843d249623443ce961b0eba409c814883d0f25022e05f8069047a11cc03481690116191c05f8243047a15fc17285fd2ade2264847875b087e5bec68c408b8c8e02fc034824302d208f420e878305ca17f4ab78899113a234c45f808b0c0a583c56e84cf8e3615dc3e442e594ca0b943b0441d8bd217f4ab78897228e230434f416980d2133c2698169017e090c0e7c23d09c907061ae801b27fe527a0b4c0bf00d2073c2bf833b01b61434121823d02d210fc1a783d3226a45c411481c103760ac4012827517960e541c987150eba1e340ba803f009a4e94563908882d302fc03481cf0afe0cec06d850d047a09ac9b4899305fa1c84158841d072a0e4c3b881688d032a2c9088aae89a7133c0e780bf01b601a411e817901121694302877113d6196c7d38a9509a602fc19d850d04d64da4a36962105fa50e493044cf839e02fc0348243047a133c5718a79035602fc06d833b087a46b439888e516761ffc2c484e92bfe03ac4b78680899f02fc034823d08e6191c05f8069039e0cec06d850d047a15fc2f485fd2ade2264847826b26d20bf439082b1083a0e5484f89ac883b09ac1ab8355275e58420e7c0bf00d2090c0e789b3130e02fc0348243039e26cc11e8472839f133c03481cf017e090c11e80ed181d073e03480bf047a133c044865b0eca1edc4f580db067612f421f831d0eba1d9c0e78715083912f68cc8897228e468425e4803a49656d23dbc413107d1d9624085931c05133e05f833b01b614340348243047a133c4ae8b0514f22b8c0d587650452196c7d391ad087a1cc44728b3b0ffe19842c484e92b0a57fc902872101d607acb0a91a48ecb493413244cf817e01a411e84cf0bd217f432d89eb017e0cec06d86472ade2264469875b087e0c743ae876711aa10723adc5fd2ade225c8a3960f0d3f468456a45e994ca492c32392f7112e29d4333929514e1133e05f8069047a08a4045906a88e7191c23985fd0cd6225c8a388eb147d11ce53691f514c9073e32480bf047a2ab43ce88d9113e4664466956e81db104c3f48b5a811708a444c908f112e451c8d68ad304ca2992034c1cf09a603b404580bf0676119c03484510f0609aca8f84991152169430281910ee2557494e8739072a1bbc1a983af29f60a7c2388473239a1a8c15a82fc8933036c9c1835d02be4ffc4b483b18ee22a520b4d3fd033a46ac9bf85ab076101a605f833b09321d940b48467087e073c26980ed0116264c135819d0c0a1dc4a3689f907be3bd417e94d101a21e2c03495e719e1126605f80db02d20cec233843f039e03b404584990ee2545a24cc0bf132606720b4c0bf0676119c21f81cf011600542d5816906aa0ec6269826b28da1e3c3c69524839f03b405f833b08ce10643d481cf13660ec2236c00d004605b4a1d43b1930e191c47d8401134d0d767dd8304839f03b40458803017e0cec233843f039e066c0259110839f02fc19d8467087e1ea40e7892d039e02fc19d846701da10644a041cf811605b40fe8023017e0cec233843f01da571c40187ad02ea10643d4835d14f22c1458987a327120f2447087ed106259cc13d869f04de0ec494a8b310bfe073c037881b054e4284851878d0f161d6c9b343b195c61cdc0898b3b01f23df21aec08b01da200c05f833b08ce10fc3d684191272036c432892681db03b405f833b08ce595c228413f8c8619742008af7291a2bf2076c613017e01fc045833b08ce10643d4843f08da) (ReplayFast.packedGroup 6 0x1d743cd9070867f451cb3341a58c8e0692193c473064e2bb450583ff15ea01ac0398c9d2c750c9e505841d112e0c9c83f8ad0864f0ffc57a8a0b078a128424c8661097a06cc42383ab0bea0c9c61d8ae6864f183c1ff8af5086e01cc20e88a30fbe227445f83c5097a12642508661036617c450586230b064ad4193833f1a56225c8a38d37272a472c99b44bd8c1e0ffc21b8073083a228c4288a0b064e0f1425084990cc2299c12684e715ce06fc2f8833f199d10de1ff8af5141601ac573841d112e04448a3843715a212f43678a66897b52545db44998f0611ce5739351083b0ffc57a8ebb14150ffe960975707fe2b4420e8ae7228a1024572441d94160cac1e283ff15a2182c89788e3117e35d4533823529da286c2c08bb10e910ffe505832b084a0ff4574840915ca282c07792a315ce0d3c3c180ef235a238c47288210ffe0c843bd9176878b2bc450583ff14ce107457a92f50789107650583ff14ce03cc20e856b29da08d41208ad100e610a4234d1ad07de151a20eca0b07fe299c20e94ed046a2b446ac85cf0e61107650583ff14ce12746ac83c5878a2b421ffc57101e60ffc57a887d0fae22ec20e8d7b0f3e4af457688e309c621d45778659087716442bc441d81e60ffc57a94b715a217343be8a3515ce109c21981bf00e62ba411d919a87ff15bc2fe887d24910f1650580f3078a01cc5d68ae70efa35ec1a28aec878b282c1e28af507a715bc21388b30c2a28d42e692bc878b08d4a76856b093a109c51a43ad8e36167c3958e58875708a4039840d15e50b2e16582e486b730a42068b36867710345994337933a1034498432384b64d9a18ecc6d19f2339c1ef8458862f4044805873d20290b9682a874120bd0b2e3a19058806f055c01b427d887a2b62112c22505c60b8470b42259c0a0b9c78341f3858e37ec2d78e3483e30b6c1688ed10b5e3eda0e0c567058e33ca0dec1bd05ae0b8c79941bd9dfa0b7478341b99c160b5c702406b837a001c0358089038208a40dc96d7283a237457841b9800e01ac04481bd15a2070404480072cae06e20dec1c12b3606f40f8806b03e506f603582290bea191c8358899211e222c0de41f1acae07060f8806b0112001c0e0822515d2282c1148583075508960038453222e525441c41f180d60224114827d03e241ac44e88bf044909f60e08bad00d608a40448007130241ac44c889d211e22fc1ad82258b064daa0e0c06b0112001c0e08a0b15a201ac2e841c18cca191c0e0824700d608a42fa81bd20d62264847890903e7022423941f1880a28420e0c06b045241ac44e88bf1132234c0de80890c8e19943098b8914761c741998c730dca429c87f41bd80d608a4044906b112e10449258ad2835f02cc99790350c7d05a61c686fe827f359c68840bfa4aa339203cd74727e501ae05f8bad088601e403586050f06001c0b4813f0f260c74372865b06462bba09fc007017e01e4035816915ca06fc30284430f060f0cb7d978b0ece04fc38d8aef035e100457441af8cc618140fd91de82d302fc035871d027e110c3c181bf07862eb43318605000e1e4c18e91cf051e0a4c313865b2dae4bb49ae413f8b4a02fc0df86630c0a110c3c183c3100e292cb7d978b175a01e4035876d0ece04fc351823726fa1ee48b3413f8c8e1d743ce88d9113e191c09f40bf817e2ab403580bf000e10542098b3e817f01ac00381af017e01ac3238007037a07043ae8411159605a20e0c0bf037a18143c187930dca46b447188bf0e8d06f63238007235a2a944728a0b113e19fcbbb40bf80d6001c0d78007037201ac20880be8373583c53341af95a21044569416995ca1c743ce413f9d76443c4f9406b8c0a1e0c2d287712aba1ce409f8663088606fcbc58a4b078617c41a8806b051e473c1ce8199078904fe1e98179281e11ca07fc43308722c1a076ca6d2c122c1a05fd60f14d1029e06d865b062d01a632d82ca800f1ea40538007017e5c8c0348441027e106422180ff038205a42038c170e3603b42a14169817e001cb918419088603fc2208069027e029c3d188df11a6070459b93b704d64da4328879d29de1faa07fc0a7000e02fc19d82372e4601a4220813f0832110c08a81bd0c8e05a407f85fd04fa17f4323877d034a15840d7815e81ff11a407f898282d3191c05f80072e4604540de80a7067608dc0348441027e106422181f3044a057c0f880ff9222163423440ed8eba09ac27d9368814f02fc00397230882110c20c833b00d203b409f930701ae034494681f301fe029c2038c170e36150c3ae826b030650141ca88a529de0bfa053c0bf0676001c11b97230832110c07f87a311c622fc46f88d3088201a4076813f260e035c068928d03e602f45898b37276e09ac3be865110da1e7459d875d03720cdca028b310c0a1dfc2b980a681ff02fc00397230882110c20c833b046e01a4076813f260e035c068928d03e604540de864702d217f407f827d961a311c3d140ff8bfa191c05f9723022a06f409f833b046e4c1c20c844123f21df446f81a5211e15840e7826b04fa1dc41ce8183239a4ebc07f427d84d602fcb9193070886110411485a11726126c19b909f0f121e3caf1944a83e708dc4d981c10c8e05a40f8c9910bfa1df40d281cf106615dc57f41cf8aee2c620b4c911037211a2076c68f04ae)) (q (ReplayFast.packedGroup 6 0x167c18086f92d360a5c1fb44738d1a001c34d87270f5211cc003869b003e0af400880df06020a5c14c890f111a3eac039846f2d36587424c84bd086638cc10f973e897b250c04489d0893311049df44738d36001c346872707ef001c008801f01be0fda20ec2bd06010ffe1ff87a907fe107421bc007082a01ca20ec3ff000e01cc20884051266250ca4a843687ff0ffc20483ff0826251a1ffc473083a184c078866128ee11bc1ff89011356251c4cf89a113c212644f184ad22ba25d224cc0f108de1a6c3468a1b13ba1c94061857b0e36396472a858b2dc50ffe239861301e21984a3b80110046007c00c840d11de529449983ff1436253c1e2842314450ffe011840d0032004400f846f1342529c078866128ee52944f1906b07fe225ca72892888e7223411a823313c612b44a383ff8022007c00c80f10cc251dc01184ad294a108c23793a1081217d41ff89a1294d10dea0c80f10cc251dc23780110046007c00c89a1045210dc04485f5294a454c494443792fe26f4908895c87ef1a6c00f82bd06050c061fb830100e51076078866128ee004434d8471003e1a5406f80e1000e2234399909313c612b40088023003e0064a0c88ef182a52921ffc9a5095a24ca1e2c947066a23ba1d6cc09180611dc6024303860635cc03943ab89d620ac2974327887a109c5b5430f8ede0e041ce4243a5f653f41ce4207878a1e720bcc42902f1073683e80eb1abe57fa0bcc49d0f465a04471861d24a1039637c928480eb0f2c963830f254501ce03a8243081a01cc2038179039a110473183ff048601d42068073039a198c103898d0756101c0bc81fb064e2e643b88b45174a18142378a3701ca1e4c3bf878123b2294c5df40e5883a039439583ac883b090c1ff832717320eac3b88075081a01cc103898d080e05e43c58b7f039a198c0fd8b45174a16fc54b86050b4a11bc92f848123b22eec36986d70c32512c6228bc0875b0ffc1218a3700ea081c5df8e11018615ec72c84cb0759073612183ff064e2e6403a840d00e60eac3b8840702f22d140e68ba48757090c1ff807526a6090c1ff8327173201d42068073083a2e941d5949503990eae12183ff083a2e941d58a9700ea081c23a9085235e21ea20ec3ff00ea10340398981171220e420e432787fe0da419343ff886e0ffc03a443780ea1034039808900d612b4239420780ea1034039820701120c9c1218075081a01cc1038089086e20e41198b4d268601d4206807304862e249a9443780ea10340398243040e022420e8437040e01d420680730112090c20e8ba5080e05e4220919b233a525423381a7152e0cf451b91a100ea0eac0be840d00e6022412188df11c2423c3f68fc323461d742db8bba883b090c03a8b4d2686090c5a68075081a01cc20e817917ca1fa454b441d880e01d2103c605040e1074193877122fa2a541218075081a01cc24c8b4d2422101c5d2935f02f11266314824300ea10340399167174a10e42038e110e5605e42208f4a883b01d42068073095a01ac20e84738b7e1262103c075081a01cc239806b040e08f411b8499955a29ecb688b4088e701d42068073040e08dc3028243169a0c9c9088771174a45f49af9352840f090c03a840d00e610742df8771048e2a5425680e5146e081c5d2843793024d4a103c075095a090c3b88a95177e030c20680730b7e2a5c302917d0c52189c2e081750caa16b40d691a111be23843f888690fda101c10391a302f2187422094750af6141c21c90bb1c41107603a832707ff1034039806b082612b459f9211171d0c9e1218b9f00e9090e98d807482f310340398179175d07369088b4c80eb0734039842700e9073603a8327039a2b4411b977b087201d20e6c43d00eb073420e8af500d62b9c32391f911ca227c03a910f14cd01d620e8af50c8e0ffc1d5843715da07340358ae704860c9c497892b00ea2a149588ad115ca27bc57743ff886e2bb430781cd083a2bd40358ae70efa090c19386430bea0ffc568960914ce02548dd81df0bda05d488d81a511be15848644437839a107457a806b15ce1df42fd857d034910763d481cc87ff0ffc0d24243864e073411e8a6704862bd40358ae7046e582456841cd839a2bc40d48af5064e10dc2cb859515da2bbc6aa841c886f06a457a81cd15e20c9c21b942f11d2299ca5b8ad0886f073421b872b17624fd220ec8c90755073621b81a915ea01cc19381cd14ce50bc1968bb1293a236a0e6c1a915ea0c9c21b858f0c1650ac5688073083a07348c984732b3220a4193858f2d760504196900a88e701cc0d48af5086e0c9c2c7942b15a2182c20e81cd09d219648c985ff0cbe24bc4958eff0a5e563c09a84750b565aec858849b094e511cb40886103d6186c20484bb0e162e9c57286e522ea43fc57341cd8bfe12bc577872b17623d5c204867315ca11cc1d5975b140205d457383cb039911ce25785ad08ee41343fc92fb21f20e7221bc47315e206a457a90d315d2182c039843715a21584193892f125610742b98aef285e13a453381ab065a236c6ba88e508125a0457387ff15ca07ac3c18211069e4a7407590b112de129c851441d883a0c9a239c1a915ea10dc56883270ac62bbca1794b714cd10de1938239285653b42b48af0883b4a5457643ff864e15b42bb857d15e22bbc8d48aec878b) (q (ReplayFast.packedGroup 6 0xb0c861490185864cb247ec2c325d123ee161937a91f30b0c8c348ef858645521c1c2c30705137e16184de91d70b0c62b48b7858622da3d8c2c30f61237616190348e431c8403942fb85f601ca17bc2f700e509d613a807284f30b0c13c42ef85de01ca17ac2f500e50be617c807285e70bcc03940dd81ba01ca178c2f100e50ba6174807285db0bb403942eb85d601ca159c2b300e50ad615a807281ab0354039426b84d601ca15cc2c305711cb6161872c860b0c1403947238e4601ca137c26f00e509de13b807285fb0bf4039472785861c9a068c0d100e5035e06b807285630ac403948c1869e1e0c94e946d24520a0c3b485c1118123568578072919f01bc94d48cd837e55a2463d0f51ad601ca460c01108a101d603a8d7481b7036c03948b98c6e18c431e80ab27e2476c0ef43a988460ea23fac7f50ff9037e1a680df0b8202b41f948b5adaa0092459c7310f2522b600082c7059a33a2454c34f0729228e70582dd1c2d0c8e0f981df05ce3d0c76095011e960e841028a6a83e70b9c79d41f183e20b6c16e8e551cc216bc70040e781ce34120f8d56705ce392a073c1f103e6392a03ec43d16b5015600381bd00e5009e00380731a22387c05680f11a060e0c0738027009206f409a814f00aa01f416e94b3215a105457f407d800e01cc70f8d111a0602f41918dbb1f2e3e140e48aa30aee2a7a02ac00700e6228c16b94b31db63a3c8048dd30d6e015425a8fef039250fc03e48a3800e0b8c039489b94d22a6425693c891331c3411e43239c52461c766401180220c8a446c0112199029e00880a682cf00440b3488b80224bc2443c01127c1219600890d690a3004447e4843802223e241fc011269520f6008958e90730044a2c481d802230da40dc01128751fe6008944a8fe30044a2247eb8022477a3e4c01125951eee00891968f73004490f47b780222ad20f4c01103d10a1e00882868ef700447b3477980223ef23b5c01114611d9600891fa8ec300445d5475b80222ee23a3c01117451cc600891888d4b0044352472b80224eba394c01126251bfe00896628def004494646d780225b12351c0111f111a7e008876a8d37004480f469580225882346c01123491a060088b968cff0044a5c465d80221bda321c011119d185600893cc8bd30044a3745d180224c022e0c011223d16fe00891748b4f0044463459f802242822bfc0111169114600890a2847b0044351402580220092078c23d067a03c423396572e9e1142078c011012608f483a81b10c2603ec91d85db067a5a3c68e800701e2264c9ab8273223e00941c5937b2c4223f415b83f48adf1a3cacb456b8baa178c0f345678ace3e741668fda8acf0b8c1698f6a883b107417182e71c4904fe003813f00e5151e28691e12065150e86183028a1b0dec1bf8f9a8a0f1c6c5f944fb96f2103456e44f59c224edc003840d1c351396ae78c230ad230b2269c8070781133e3098792897b17842f3913c893334a490d8cb088e71adc01d84b327325ab2110d3a7131e08848374471884e4fb2237cf6f05c238ea20ecf9705c239621ffc2e71c250fde003832900e50f160039464868b001c39540ed81da2b5a19bc03f25f10ab61568337133a104c4a24343881a24fa19bc2ad08120cda19cc40d126d0bfe12d82570a1a4e0403942bd85fe344403942ad800e01cc208800700e60af44cc869d04b61a5c39982ad08663f2a15ec00700e61a7412d82570d1e1c9ca318d1083eb1df43bc41cb8d0e4f420bdc62727510516008825b175103c611e8007067a3474049814501e24d5ca6a9626828b0044009888681e30a9cb14829e804708cc1a2802301cb001c2088072804701ac003807300462bdc0fa8a85065255841144023802252543be80e515f22c5c49f8a850bf6287cb8682290832190c01140e5800e10140394023a216284200fc465124500460118007003e1a6c34680110e523f24072841c802300440788589121d03964878011028a3eaa011c0230f55038619c8072804713d4008c2bd07fe00444e1891c803303bc73a4011857a0ffc23780110046007c00c81cb01ca05d40bd8343294e0384305860f049a026c4a580771b521e3c2d78db081c30af40e580e502f605d41a180230032004400f94a7128e0f141ff80f108de1a6c34683f708e203844a787250af61c6c2398245103a3d442c5945e88e75e2c6ba893a88e303c42c3890e87ef0af43d54343857a251c23786050b821dc4204893282f705d4237840d02fa05ec4f08951133d072e477840d1201039615e83ff01e2198400885a708e20064072806f0136183c37c83430ac2162c4f194190bfa19a444d87ed0396069c0d685f10f0624ec20689aa81cb0af4072840d12160fdc4f19419095a1eec4ba43f7857a0ffc078846f0022008c4f69557033a27646cf858128e6161c6d040e5857a0ffc078846f0022008c00f8019128e0394126824513da182caab978b033a529c4a5893b00ee16041e581ad1b423ca42c3894e81cb0ffc078846f0022008c00f801901ca27b43058a1b2aae0674a53894f1d7a252a072c2bd128e0ffc078846f08e2278ca0c85fd26c6226c3f6937112760fdc4a5860f01ca135a1fbc011004601dc8d18d9d034e27940ce40e58b0a039215ec3ff08de004434d801f0d1a001c06f82bd121e11cc4f689eb0e4a) (ReplayFast.packedGroup 6 0x158c57f4285881a0a14580942b141a0cd40fa814314d235d457b4285881a0a1457f88e9081a07d4534814315ee28341428aff066a196420684e725c6212c4278afd10de1f6c45f843a850b0cb4206814315ee1c6c3a490e7117508b657e91a9160107d620681f52e9e28320fac40d02862bdc0fa8b050b06305461d91a107a6190432285fb11c62c0457f8afd0fb622fc95a41f5881a050c57b82350c1a103419691a111c621d445f822d160207d45ac94f315fd08b650d928915fd050e2068285239607ec1168143141a2adc0df8663055a114c3c18321049a182c213866d0fee15ec2c08aff15fa57543b59305186a1dd43d947f7ad565bf42aa8d570be119b6580873712a90c860df8ab70f060f0c13d840d050a481c58291cb01d6050c5068335055a0f4c2138b01064223d44e78822845b114c88b89c1081a106c0df8ab7045a03ac9cf8143141a0cd43fb88e310420c8413d95308287114c69f840d156e472c88b97350206050c5828b010e6e109c3364ab98c8a5b3a55bc453088a34fa34ac7390d290b3e167938491671ce4459446d803611b24cac0e1132909f6213827c911f15c44474ab58dde3dc2011c4ad0045224644882ac94cf1d645334aaf807655f251dc2591475226612d889885770aec0034aa99a120ab2552d4a1000d2a8e9c082fc8e731ce41564aa1a99e0ab254fc25d0eae08f254dc32f1b051fae12c87ea951f1034aa1481d800e20723e4d5a90f911d862ef8a8e8bcf179c3b046fd8b561bf2234c0f908d10c1670f8304952f167c84c823c951b189c68b4a89983e10345964a8780022a1616382d31a652a063cd8fc294a3096c34886990e0e2942525c40d1495026e2748659013529fe036802494f70e2c4874a799d92279c0cf816d278d29de25984b91b860b346da4a6787d64e7252aca5519d20b7467b4a5585ae0b8c6994a4d88262c82525c41316a528ae02d814493c7278c5158def024e39ba515c121280527ae49489072cf526f64de8189145627ac6c94a4994d208fc50649e9949240224dec9bd13d129261718f748373292416d81b8949306e41708efc9487396416e8e42947f02cc48e88fc947702a40328024947317041fa4a2b945632e40c44a37925218fa518cc3d187e18fa516cd2f1a6218fa515ccb91b092266369889893330d3c4cc4a29869e0e4a512c783099d288e5fc84ad1611288652f84ad1425287e49485349417384c1708f02930f0ccc32c84af022a07142748587130e026e03092350135018602d8060941350b4b4b970094073c641d18f1a93f327e47f38ff106de3b724fcc9f90e7e3bcc811836f206d27e681c902506de3bda4fbc7590f3127be0ec824c93db281452b847714b1233633188cc93d7048408d8d88937b047c4de49e9ac3204a46f8432788660c9a4f2d4790511271e98f823c8fab00d400391030b5e217c3ea80cd081a271c61749e39e5e384c08c8e7089cb139420689a28e5b20ac361872c93c3103458349dd831e0092129c0950c261634129454b8d0e152a4ecc571271e52b24e8c92f0a6d273e44f89cda0d62c0a4e4c5f50bfa2a824e1ce7f14dd270657c840d179d26f665c9619022e390a4ddcc0b081a2c7a4dac6c50e4d26ce1968b24934b26947fa49ad879a29bc57d83c9161126ae80b900d0e7a404a4d2c73d1fed230646089a4934f04d40a08300934b2ca41fe8b1e918310342038c0a8ccf1b143a740a78c8e199cafe8a712ade102c0538a76862f14cc29886c509d61c9a0fcc317046e0fdc4d28589020613a461993a312de449c0fc88c10bda326a4d2c317067a1cdc11b8f349347268c59d85691661268e2be856d165926863a68f770cdd0c5e47487aa85cb1bdc11342cb862e0b2c39f82e4933f1cc44234833961229bc57d8833162907e606981f92be52676371823c9337105420584051629230612b80250e8e013c298438187021dbc1ca48b9a2e20ac432143a991c220c41d441698c0a1dc41cb839d0df205a2039c8c100e50b0e16188b881bf0b0c06f4999abea01ca2a1c2c30a851d3e161874e8adf0b0c2b741af858606ba3f1c7e300e5265e1619386932b44640394011802201ca446c88d00e5029e053807286bb0d7403940bf858602fa0b3c16700e5264e7f1807292e325c40394991a70601ca445c88b00e525a64b48072923324640394007800e01ca421c84300e5263e1619598931b0b0c8ed4987858652d24c1c2c328f50d36161834c85770b0c15d481d903a01ca4c0c2c31c2125fe16193b492f70b0cb13497585864b224b5c2c323091f263e4807292cf329c0394965a62e01ca4b1d26f00e50a1e143807292bf4184039477b8ef601ca4aed55900e51de63bc807292b70b0c8a447af85861eba4accf6d00e5255e1618c1a92a32d2c03942bf85860afa4a7c2c327e1252e1618cee8d5f0b0c3574947858627024a1c2c319951bf616186fc928354ac039491f8586247a49ec2c3219524ee1618f3e92730b0ca3249379d9e01ca49ac2c325250f3e16183ce85930b0c164493385865962498c2c320c90b1616182c48d5b0b0c356492f85864952496c2c3250d24ae161967092530b0c997492785864de2492c2c324852476161936c92230b0ca75490f858654b2450c2c311412436a5e80728cff19fc039490ba8da01ca484c2c327dd21ce1618872920f)))) (q (q (ReplayFast.packedGroup 6 0x3c400f8aa305130da44f391391d9109fe15e801f867a007a130cacd1515088634e873283eb15642ad84a70e65007e0fa86610f520984029846108ca0c94003973b069a13a400f80ad284224e485588dd131a25d4aea8321044254a44f592ff11ce158429185d90bda17ac2ef863f135e0fa41148393077e2b1c77c82a50dca073438e89a0844324e411093a70a4609fa00fc00704c20d344a1805308ca0a24054952912ea007c867835f11ce2b2c1d0806b095a160ca4f8a0c8743001c232805304c2007c8678acb051202a44ba88e72e7607d43d483bb073a0f3caea82c886bf0984003973b003e14b41a682892a5207d427489430cc2118423283ed2336445c8ce81fb06be17742f1929d12b50a26232800700a609840fa973b124613a486785592bd21b74414401f800e014c00f41f583ea1ea4130805308c211940038923000e0d34b9d80ad12724d1c855898d12ea1a24348869900923bac144859d05922922144c6f924b64e941528775226a0a2215cccdb05c6330a0fac7a904c2014c232946929ea149421b800703ea2b2a130c7a904c20ae4003805308ca263c1d094f101324d8414486f905490e8615c82610742014c232800700f21c1c3d78727124a002c36185bb04521f1c5674261800e014c232826100f10eee21b8b0485930b242c18581082a2cc2164cab70afa105450e426185721c1c00382611276263c1d085270a421194a19892909ee014c40c896f059207d45628f091ea6103c23942c980a61194505800684c30ae4a1980070e0e24a41d0893b124a0b242ce826125fe176492c43a1868a0ae6003805308ca0892110c929123e25dc46e822084ff24a412d88fd01663ae415c906f001217b42ab812280a71194230805304fe0a2c00383a105a63c4c00383132b250e86232805304fe33cc0034323896e597c017871e856f37a41698dc684ff0a2c029846108ca001c3338f151e4e0c4c7a641f595a222ac2b88b3a81c7061ca804053867a001c0fa887308ca118402980e328160a2c13f82e71c0e001c23284610516014ca0580e303ea21cc13f82e707760c646f7427f9e260eec18c8e7483eb001c232805301c6502c7b082e71c31014e19e8007255e07d42d2865b04fe31a402983b484ff24a414289d080a7169400382970532095c13882730d3e09fc483805284ff0adc3b881f38c0a22ca029cc6907ae001c494828b04ae118423287af11ba2a4c686863f004a0fa4029832311f60eec70c81f305ce0e847898f5d1ec609fc872837087773d2c1738e0e857341bc4bb86f683eb001c2328297053207d40ef85db11f6133a0fac42d000e119423092af052e0a6414585e911420ae40fa93ff0a720eec19145398572006ca28869905160d9c1c685388bd308a4003846508c24abc14b89290bd20a140cf892f0a6e46fcb268ec51bf219b417395008bd3001c12b846104e217a41c593ff27fa170448e45e988c2001c2f48273045210b456d8465255e0a5c14c892904ae0de45718ae52c9a0fac40b851b1bf20b9c7b04817902e179c3c94ae588c21194191800695c7001c230846507d20c8a56eccd5195216bc671442d800e119423092af120e02dc1148977001624244398adb052e24a41bc8737260a161413c84970bd214dc97391bf28ea59346fc82e71e9639d46d6811708592b6e003846508c24abc14b829905162b6c32d83790a661b2c027849713060de430784dd0bda17ac1e185b711f65934191c3231c312b6e49483790a6914e629c90fe95a322ac50e4acf9e160b846fc4acb9e420b347814ac59e0a0b8470a4ab7882a2852549cf4305ce383253fcf9505c6414a524cf0305c63d5a4e7c5e30bbe16ac53f49cd8bb2177403649cb93960b4c1718f6893973f541668f96937336cc1698dba92ab39641688fd492970b3466148f1ae76520c29680ab12b5213e49483e50769208e71582d71c910ed6494892b076a0ae23fbc0a715f519be1148bdc8cdb105453444e78382139c16d82d7058e3bec9b98e0889cf3c5c16882cd1c164dcc77e443b822a520a190c03d008a077a142c7af0016596a116c5f503a107d64a588a104490746569915315ed073620a8b0482f302b4a504143a6de4a0467a40a7881a050c5698179014e2bf42be88f0814f050c0bc840d15a6029c50696470852470a053c179081a073444b89cd081a05e40e6889715722bfc15692b1014d07360a1840d2c8a2b4a0bcc40d160a050c569817903a25d4c58081cd2c8229a20e6c179081a050c56981d12ea62c0421481cd167a2bfa0e8c40d02f2050c5698429141a4a542348b0082f305e40a1840d160a2b4c50697531602074457e858103ea1c5477f80bd2ab507d6206814315262b4a0e8c40d02862b4c0bc8a0d15fa16044e58afe82f304542068afd160a050c56984290f46238c43a88bf02f229a4524942f15fe1c6c2b993150e922c0422d858f1e8105e6206814315a610a43d188e50ffe238c45f88e10fda237c4348b05055a06acb408bb32bfe102c0f586170c3a2be407581d115fe036c0fa8b010ad205e20fac6590c1642c477f85ed0bbe1c8c3ad41d18bfe1c6c2b987490e8a141422d84b703a1050e206814315ee07d45348285160a17f411689b90cdd08b62bb85830afa15b457f822d14190a16142840d03ea29a40a18af70b362834a1588e91602) (q (ReplayFast.packedGroup 6 0x2aca15cc2d305e9061e17a804704ae0a2c05688fd052e273a0c2c229181104e631186370b4a000c87d86350c6614dc49182e900020fd409c894b0f3623c46a383dd163104e62d289771a86098c1ee8b1c813b177c2f08184807332241738d80800700e43c685df0baa027426e80390006169497d86cb04ae18cc2d485e10c460ae414b8139051a061c9578a510a6a08f41e786e2857300e400186cb0b5216941358774813b00e42d2800325f616442c984cd0a3e178c15c8391212a0274003824d19a2310c633864b1951027600185a525f6147c2c885930a3a0014029824d01390ae600185ab218a000c49780070b4a4bec2c88593099a147c2f19095049a0ae216ac01f041d061e2d28001150e334c0c341398bbe17542c9953e810b1e6c630403598fa00d46a54005800a320c16e8c76800b0b6c1738d32800700140018391007317842db40038bbe1754001964e80630b4c1688c82800700141358031000600e414b86c9010a22dc69b4039800600e414b8d33150e0b9c16f8c76807309ac0024035806a140c16a8346800700141928003000200e409c8a8504d504e616382fa807300140018001064a061c13540038072001400180310d9202142ef85e105be04e464181a105e20a6c14688b70dc504e600282dd04d500e601885d50bbe1e3426d4031827200e401882df00020fec69d4139806202142ef85d505320bd426d81492e7500e60188085095e12646588d290fc200e442f87cb0b0a5cec08a88e7012e04e46268c931931161617d879b1a65126601882df00020fee00282c704d50b7e0429408830b1b8c7a34031800a12bc12b85df0baa0b7c26d84990b0a216c0188827030a3212018c5a5000632c41028b2700620fea42dcc89000634ea2c2c5d50bbe0b7c2c248278f36320a24cc0050baa177c16f84db104e0a6424c4827864a209a16fc005095e0a5c4c582df0932209e48f800319110b7e2d28b2705be0fee58e83fb04d50b7e2d28b27052e00c4001845b18f900c61eb85a5164e0da463b8d3b196234a43f0803110aa216c41387e505be062c691834f1a4a0f2c588498b800a1054135491f8932000c48f49779906081465e4951924609aa4a5c9390a061e6c6b449398f363222491c4151272098c49182e7191124e62d2840b164d248e13182e7123f31942d78c7e8de302ec0124005800a1b24b3440058de20a6c00248f1998208146444389871233041be8d5287130dfc1c48cb48de317542ef964e8d5318dc31a85a90b560fcc1fa844506c5161614c84da810b021447385850c66177c2f086230baa1aa429b86f109b60a5c0c3828d000206843eac7370dc51bc614c818700021bc40d046a9810a239c2c985250d520a649578a868d53239c2928047010a095c2d585df0baa136c14b8a87015a541c012438f8002061e16882c718ed02160c3838f0c66188c04285370b4a16a40c396250d520bc400088e70b2213dc2d28c6719aa338c65480a10fa9061e35486330c46021429b82f704ae16a43bd82f1000e239c2c88593095e177c2f185d512a223c48b686ed030e136a478c5a50b5617842f185d5033a0e440f3829b099d1aa63198623010a14dc12b85a90ef6001c47385910b26177c2ea86a913de1bb426d46a991ce164c0038591049a071412586330c46021429b82f70b5213dc2d2826b2c4a1aa49ef840d095a104c5ef46a9996234a469d8c7707120814638408584ae16ac2f1888b0d52021484a85a50b5609ac9f546a985f6001c47385910b2612bc2ef85d5049a061c66d84db0f361e346714187849a335412b85a50b56010414d819d19b232a4354818711e24abc17a90770002333c1858c8c91e3335427b86330c4614dc63382f10002081486e4187830e0272473c5df0baa135c14d84d4915708a471848a180d60d8a411c0a715390ae66338cd1195208141be87f6813b16942ef85d518ce0b9c16882db19b60004667809d052e50cc6218c8d022e0a646218cd50bbe175466c84db096e535a0c3c187008e4abc4808001191a0b1c667828b062a331a0c3c1871296208a0c3c2b9255e061c66d4823a8d20002062c8a1000d03060608b37018a287240bce3b058e392238fd3ff0f5d1a7e63b82d718d516762ce866d85b60b847bd45e985c23dd22cec823000d14e616b8e228a47039c114446f88de0b441668e2a8a43347c1638d3888e736e41668dc688cb10542058a128643256c3a78d3683e71a4434381f284ff09fc190801f1546001cba1852512c20f3c3c68e4506bf1d0c290432184fe001c00f88ad06be339c232832115461ea423988f10d725cec295852508c6250ca4180ab085a02bc291839d03b2136416489608a47549c5128b9a88e7007c0038aa32e7614944b0852b007a011498180072e4a0b22190c465000e09fc00f8aa306be22b4673832111e2119413f86b90d0e007c51294d088cb007c003827f154610b41af88ad19ce148c2338465129e18f4239952707c60e54273452386be26da290c3a1131511ce216895a88cb0e7427343a1859a3dea1afc35f07420e72207c3e307c244f21ddc01f08cd0e8600f8aa301e201143e3800704fe007c55183bb2e850d7e078801f04fe001c207827f06be0e82216c52d2e85103e55188f9033e0eee2958a94874303c43d480072e860734b03806b0112272432381d086bf) (ReplayFast.packedGroup 6 0x196450d92192e0e296c52b85610c32127452391171ab2289a107c5a1148e1834039820f0cb2286c90c957114b6295c2b091a1093a17dc4718ba710ea289cb6e9274841f284c2098a3d00e65bc452c8407149e061c30688ff17d220fc28081b3292200fc20c80eb110e48e452d40739426104c51e8235144e48445238407149e0d3c30688ff006a54e40c9841500e506a62038a12830f4844513417f82fe2f6c0c381a91aaa2f620d4d2190b22376424085bb03b206863c684d8830f05fc5ed8bd70fee061c11f958d0b962f620c3cbd702fe2f6c3fb8a3d030e2f1c0d0921116a5068669f877d2aea03ac6bd4187947a1fdc263818682ff1fdc8f38a3d02fe061e8bc8b5282ff0ab43008657046a06cca4d8a1b299a49e40c788872aea34fa09cc9b905c60b346e440e3822a0b52064c0c919660e1467640c986ea0dcc65540c78e36435205dc69f05b60b8467440858e1a1c0415e405f94220ff420280071425014e2008413162900e601c80530f52281a029c05313ea10f44c289f280a712b44f9403993fe10344f940378812029a01ac1b725fa0d3c514828d2a7100c622981a88057020c01240298b4a00a41148297006a00ac0a6820f05e900ae01a80310b4a000c87d86330bbe188c2ea80390a5e19ec0158037280230c466b402b806a00ac17a40398ad600d42d285ab02a2568401bc03505ea011c01880290ad6169445590ab01c500d601880290b4a000c87d86330c4614dc56480350f5600dc14b9467115619e438d9500806f0a5c02582990b4a000c87d8029006218cc3118537159200d412b808502ae00dc064820f05d209bc145809c806f095c1459209007100d602f8c7f190613f46404031806200d414c8d4c806b0a5c62885a5000643ec6a58029096e30842068b2e806300c414b80290b4a000c87d8035006e014c0e48cb7096e11f4610885505160f2c407974910b9014e14b9467005216944554037852e0bdc362874f18b900d614b80350532316201ac2970062519c17b80290b4a0a6465d81c908162b02018c2f7005717842ea88fb28ad00a602980290056266c17b402b80520bdc0158037131e0682015c03100520a5c01582f70b4a000c87d82570c6e18d4023937305160b144e780ad07ea0e3456e403180520bdc12b86350062011c0a680df08be083a018c02905ee1b1401a88b70b4a000c87d86330c4614c40ab8030806b00a417b80350016011c3d78037805600a417b85a5000643ec31b863500020fd4b2682d118fe00dc632403580520bdc31b86350bbe17842ea891105320a2c37181a110ee0fd2015c029052e16942d5804b005600d40a6803105ed02162d285ab006b15ac0ce402b8bc200ac014403180a6083a015c25705ee0a2c2ef85d50bc618ac14b804b006200d401c802b05a900e631b8633007100d6145829905ee177c2f081a112121b8a018c5e10bc60bdc487838b05160f0414c804b0d8a000c31b86350c6616942ef862328ea0fd4a1981a10dc622dc8a1801f041e055c1a440298b4a16ac0148031006900e605d89ce806b00a42d2800321f600e41c68951006a095c02382f505a6000414580ad052e273c09b92ae807300d401c82f5125a1a241699347000100e601a85a5000643ec01c964d005101b620694d9223a2cc201cc6230c6614dc49180070712029c38d8bd8806f16bc64440358052169400190fb006a593413140358b4a16ac018c04b0716068a014c0291a86353c2d2800321f63594319862300da14dc2f085e30062000414583c11a0e0e8c01a89772b762c2a01ac28b1a0e02146a783a305d209542d2800321f6359423588fb00721acc3a8803507ae0dc4417868310261efc01b86fb11de328a042c5a90da235f46bb86bf113100de683805904a100d64848d7c8063350c6a78c830b4a000c87d8d650c66188c29b86370c6a177c155803107ba0fd400383ad08aa356c66d8037016a017c2ac8d6d181a15a4609402985160a5c01a806d027202140148938810b012c2d285ab0722068a014c5a5000643ec31986230a6e252c04280290c6a18dc17483f5018e000209cc03500da23ec1738938818f0284003908128461f3487b96af07ba1e6c6a34035852e18cc31185a5000643ec03685370c6e18d4a3380c705d200041fa803518fe31f46328c7b14620f740e48d0a806b01b431986230b4a000c87d8537018e04e431b863505d20fd4a3385e10bc60f040bf8035196e314c0e48d4a806b0ba400080070b4a000c87d850304d60a6401a83cd299505fe003946702fe09ac41140359a9631446a684b7006905fe31194670bc2178c1e086330b4a000c87d85370f1a24840bf85031a9505fe0bf83c90572061c63d42b986de0e8c65641878b4a000c87d8d3d189e350428184b7158505fe2d2800321f6061c15c817f06de4b7c69e42b98b4a000c87d8cb71976310428184b717f5061e2d2800321f631fc632817f25bd031ea3385e10bc60f0431b86350c66188c0c382b905be0e8c06382e718ca072451840c78b4a000c87d8a6b15564b7c0638c7e85bf0b9c63e42b985ce31ea0c3c2e718dd01b60c382f5008e095c31b86350b56177c2f183f5051602b40128297058a01b20c3c2f5053217842ea818711f61e4a0c3c18700020a642d2800321f60a5ca3382b91aca353c65e8d431aee316c25b81c907ba))) (q (ReplayFast.packedGroup 6 0x1d5c1c6962f125e3baa013c01f000e009c02a8aa3060a0316383892480ab009c3ab801f000e031402a8467063a51a413f84412a1e0dbc37e4055803e0154062c007018a5cec013878d05750316013801f000e031415e8cf914aa02b414483eb07d208b4a5042bb828e5772116c70d04590a2600f80c5078a0af2116c01f0a261e3416540c5804e007c003852d0a561494062845919ce22b4116913d07565422116c45904fe08dc00380ab131a1e34aee40c5800e031409f81fb04fd03160138463000e59f44924027804e0d1400f8007045a169432d82bb08c60afc3318237018a2a8c2958603008a253c8be89010c7a4aaa062c2bb057e118c0138345045a196c003813f018a45f42ee8288857f08b4013827f057e0316003813f068a196c2d2801f0a561454636863f07d6031215fc27f000e10ac1168027068a196c8be85d7000e09fc38385a50d5d0a26499822e845b0b0c3d48027003e001c4bf822d05760afc13f8aa3046e0a244a195a1073a22840e642bf800e009c4c783450e0e04fc533893b057e146425e9550857f0d1400f8007017631b48e290a50b390aee013800712fe007c23382bf04fe1c1c15d42bf8882110c1b0422d804e001c1a2801f0a5a08b40dc42bb88ce0f7c15d8360845b009c1a2852d003e001c55182c30f52118c116871f000e009c383872712fe0e7415f89331d6d08b6320800708023b241ce83fb0459100600f83450a5a001c38f8aa285871ea40138345003e001c16186410a5a196c5518707127628944bf836107be5254233822d03b20aa2116c229000e3b241ce81cd086e08b2161c01f000e0b0c551840108570fac4954401804e0b0c00f8aa30e0e001c63680bb0d5d0b0e0139469068a149429582c3003e001c673827f115a0eaca4a89f722790b0e078801f000e18a409f827f154608cc161413f8c7a18c431b862907d224f2013c01f057a04fc1ef83e907d60c14056800714aa33e4013804512ea0e0c07887c70cb628da013c01f000e295467c8305004e189435685c30f5208a4764839d000e007c7c6846708021c74ab38333086e09b411b8a0c804f0e747648007003e3e342338a5519f20c1431f86410ce610040e6802701e208cc309973b04da46040444027800e073444d85fd0cd6225c8a3896d011212b4b038027048d100600383fb80d6073209fc01f027d0f3e0ca860701f50f362cf86dd2d110f1e330854c867f177c2d4899c839f183cb81917a834b440439640ff8bb6133a076c0ed1632008c58a912f11ca227c55c40ed81da277c58e40ed80461df41cf842b01da284449f8a410c8e505453692b1162d03b62c183fb00462c5419a841f1876171c2fe85f50bf629b458e8b17036603b419f884a81db008c58a845d078e524c3fb402380462b5c3d48b1f00d62c1c07681cf079d008e3d48b1f00d62c1c0118a6d0bfa03b43be81cf01fe0692076c7a9163e01ac58380ed1422160c1e683fb95ae0f3e3ec861722d10f360768a110f522c7c0358b0700461b3c53640ed8f522c7c035893f01e229b407685fd079a1ea458f8b1b0ada01ac583877d087206921e6c23709d2162408188812746467c3a3846102bd07be1e681ef29910f36a998ad8832b06544ee43c9808e1afc13c43ad8366112a1d1c6f921f50e662c3873682571f5c09540f78e3603da1c4c41508221fda05bc0b7217d031e06180c686e3030c32987f326de11dc435436f8e061e6217ec2fd27aa0c121a4d0490f36412a1a3c3771fc90b7e12b825b05790b16292974285732c8c2b18b24852b27a416e82d71f2d083e2f48e428353291c2b88bf4830f15c42c08c1e80e701cc52f8a13041e2ab4513407380e606a4502820f144e284c9088a47082628f432a81ed0072061c2fc817d252d06a65098413147a083c5139211148e06a4527834f11fe1dc43c192290f75061e14a8187149d0a564ae84151425061e10783d70072289c21a839880e701cc0c34263887a11a212ac7cf0f49061e5098413147a061c4ed8a04830f284c2098a3d030e291c12a8a250c1a4cac14a9539069e101c5274255841e289cb99860d030e291c870875d02ea423c8a7936129ad061e5098187041f0ae45098263140a28842098a3d228a083c01c8a131442098c5028413147a451452382c504a9098e16f8263057306a45274263948e28841a389db144200e415c825584aa098a1a3c34714250b7e50982df068f104c51e42df8352451452742b99442180415c925f091a195c2d288ff0352293c0fd86792eb61dac0c88a570c32296c3ad888719f50b1651082350b5a00e450985f90b42104c51e81ad058a423c7e19085082a1d7423a826b12160e748d5803f24ba295c8d087b511c212c452242c58efa237c3cf42b99442296415c8d5514b50ae651086570cc6180452c8a13080e293c0fd91b7082628f438d88ff23421194471826b117e258c192975b0ee21d246008183033215cc372888729ae36f4340426394262964510877d2342237c1318a5b082628f420a826b11c622fc2038a4f03f6198c38d82c50572195c300872f236e158457589628573423c5029085111227b4270858b05710b165098a590efa468446f826314b621a438d86550c3a080c28585610ae61cbcb8394d70c4a0ae699486f91891098e38d86551aaa138c4368a050406222212ac60b0072) (q (ReplayFast.packedGroup 6 0x95c0038935255e0d344a1973b01be0fb431a862f0b3e01540ed802f003e090411d86790cee070c23386d50e6e0b2a0edc00701824abc1f681d10d461ec40178047126a09cc12b80df0f2a1e5c01781db048e07c62e88731099d076e90a85dd0d29074606080070f5224b434592af12860fb41b1806b80d607320b4c9ab20ae1cfc82d40c18f52008c05f83ed01ce1c3c0038089003e26d413982570e621e542e886a3018200bc123861301ca137c1e681d7054d03060178007047608cc01180bf278a0fb451f802f0476008c0738795017e0fb404486a304e209cc11993c5003e095c00387f1242a17742f781d109be185415393350f26199c39b89830ee205a483e856104520304835889d117e0fdc8ee40c1930203047168e471c9a0e9ca7b41d1805e08ec0728023017e0fb404482730576001a072c01f01ca0eea0b4c01f000e123423e40e7803e0eec05f802307da001c1f881ff120e1ebc07240bf81120e341c5801f005e01541808273017e05a430288b30e1a039600380e51d2e0b7472f40e585ce0b6c80a40bf81120e2c1c6801f00aa008c18083e904e209cc12b8007045207c497d84970b6e1be42f387310a361c341654089803e03940448229000e24bc32680e70602073420a802f08c602fc0ed964d03e1039e497890f06f226d44bc80e6817f08a42fa806b0046001c0178463237e2f0c29b8aff2a46283411b81d0811302fc003808908c600bc18081db039a01ac13641cd88220732136c0bf000e24bc3d887e683b7008c1f58007125e012c4bd88fb02da4e3434586bf197e01a4078949503b6418caf8806b2c8613d4942969905920c4205fc00708c6008c8df8605017d0226003892f068a243c775407d84da022403e438f936a0de4381870518ea0e3c31f4171897a05c46e944bd85a60b746e0449989320b9c5214499a0120b6c72c448d85ce0b6c7fc447d9c7e0b74728404586d601144f3446388c600ba23dcfd3059a3e5203cc24900f111ae30786ed2275119e274961488cb2a8c29282bc88c30e141be8f8288bf12b48488b2688bb1fdc05384ad17bd11663559136824704cc02d8123060500ae988802a806300c450e445780664502225c40d16610eae25793f68737103416294db0736285c1d5911329ae112c22b8a0f0f06114c35d8a0488af103416294db0736285c1d591130e36446c47193df279d114e91d9161144a01bc0ba86e50981112e20682c529b60e6c50b86510e36114a1d5c3ab0895114e3ae8b9c8897103420487f68757103416294db0736285c38d89db0756590450c8a5d13890eae192871887371034306865914364864ab88a191aba535a162c2c507fa07eca7042c5846a5b9c075839b083210349ef87a311c621d445f82c5142e1c6c91c8c010e9228643728561220a444a162c60d0cb2286c90c957114324234a6b404591f601140628aa2845b08b40178463237d083e10782d705b63892022c04511f651a4ba1856f124a0b1467388ad0a5614b438183ab015e05ac01288ad19ce1e243c7878d212e0aa2221c27f067f08dc01742798bc20cfa029cd3f2532014a0bcc04704f21a240bc84e6888311441f681fb089d10d688095c08857038415444018dee5242034c19b00d2068a1fdc05b2dc90f1e2f286dd0b4d0d4e2df835307290f162c7858b29ad0ef6962823c876b197c85a84570cf50dbe347869d0e4a0b7a103c8bb11a2081a1b0cead016a3d62190c6f50d990c761e3810c85871c1c062893b21fd0afe00d8929076a23740fe863e85771c1c393428992aa0b9c1698e36850b3e446db4261909e001a128cd7d1af234da106c2d31f7105c61638dc88047008c003412982520af4180896b25f60b741638fd10b5e3b4a011c415080a008a094c2dd058e3f8203dd5670f360b4c7e040579f720b44721402f803e015c0178171015a2a943868f3480af05c4017946902e200bc0568007154a1c3416e8f60805f007c00381c1068a13dc0b885250a56015468a820d058e3c8478f82851b4a04a425a802f1e1a0a3c130402f805e015c501807b0f861f14407885704a219f423d4285853609863a18f22841b007c0038171041a0a347878261128e39ba130c01f062a3c5a106c007003e0704106828f249e23ca106c2a7213a3cd20b8c01f000e05c40fcc1f905b60b4478b41f9ae7a382a0b8c007003e04fc1bc81b8827f04fc79982db1c2d04fe17388a282230e2cadf40aba5f6486487d4055851205c4013822d008e09740558025000e04fc0f5834500aa29ec29686030a4a14ac9b980bd003e08a41a689570f5203c415d81f904020f842338135050a0afc1308d0f2e261fbc0889147041a46845b4420d8356083421c80f917fd0afe114808920d6225c08882bf0586495c56a42c393be08a215fca6520d229aa15dc171069e27ec1004289804e001c1a2822d28d214b4362801f0cce14841948320850b0a141638e931d1616bc73342859d023a1c2d78e64845b001c0138285045a0e2c1a2805505125c6c3d990fa8513009c116801f000e0a1402783450a3a149c1c5825d136a25fc1bc870318ea0e3c0d2817106ce07fc2e0804f28fe5c6c87d80870df244b2142c22d004e0e2c003834500aa0a1400f800704520de407342858cb60ef2116c345004e001c02a891127ae243c497801f0a460a14003405591f6) (ReplayFast.packedGroup 6 0x1024053840b0ee2257202ac0070c1601fc206822900aa01d453880f122c21e0c0db932b222e09f401f94d9065a46b420488e3014e2084988834f107254e40ff827b063658fc1558a1528b62a3431a83b481e3001c03f840d065a2c2c205912f11c622fc03a8a71151e08a4988860b129201544ac959101f609aca6b802525120ac4595865901aa4b5418185610e2a03c203ac00700fe1034597822900aa1024053807529b2445c585912f11be423c11683410bf2193420588d480eb01fc2068409014e08a4104807508162c2c0b081d0845301fc2068228846f001c224423383b60d3c1f392c50ef20a1a0edc8b92269074603f88db0816237c8478187170205dc50241878bf219344b24177835602fa060d08f12c902fe64888da81770d4c11e4055800e01fc20680bf162e015405d82350472535c06080a700fe103453891450b362c2a05dc07f0816001c03f840d017e2c5ca6c80bb14e20154122816100ea2c2a0b0c07f081a182c4a487830182029c1a783812d0207ac4ae826b01c21da455a801108a102ee03f8055081a02fc58b823f000e535ca6c807f01de0cac214840d0fa22c2c03f80c1014e0d3ca9c87a304f64742036c00700fe10344ed823280ab001c03f840d00aa09240368b2f02c208ca02ac00700fe103405f8b1703b6015411894d707a602ec0e8817718322c2a0bbc00700fe10344a4914511ea1fdc0bb8b2e80ab001c03f840d017e2c5c1968a71049a35d458591cb0206015205fc3fd00fd008e2ef863319ae355c0118d2a80ff001c4ea818729ae090455d807f030208da03fc007164253640f68471030e535c11d8241157650bc60e8653047e18344ea841317ae0584b788c2100fe3fcc38d91ad03a2237c2c788d32ae2101c20a879d0c4e18a4601875d28b6245c05f4241800e061ca6b823b048230741218b77285607441308d55184109860038241183a08ec0c394d704862ddca1581d109c62c8432a85a10e36158c123d39b14ba219cad84243800e090a120c00704825364121c1ab2dea2c82120c007030e535c474823a830f001c11b8007065e091c0c381d101e621f445d874925a61a9c43d8b2104863084327824116ee275c4e991dd0e2e098446f88e310ea15142e285cd093e1bac13588b1213e1a141a0875f0b45098600391a123fa0982123c24704da13a4003824116ee2c8420a827f17e245142038c0284ff001c5908243184209045bb823b0cb2182c33d823515761df49708fc3210a09ac3ae847503060e74ad0853084db001c1208b77183a1e145298261980645145f84247800e09045bb823b0cf2161c60e80070f0a294c601911717e1090e003823b1642195c2098bd70486091c2c38c1d1402294c5f84247800e090c590823b08262f5c32b85a504822ddc32f89d50e5e1dc4bad81990322221c67592ad043230d4982870b0a9e119c11e4243800e2c842098bd70486001c0e880f3030e1cdc197887d0ee222ecaa6905c8487001c0e880f3164208ec2098bd70ac219e439b887d11760cbc3b889030e9109060039179164108ee00387aa846f03045eb423381821fda116d12f079606b41d441db800e112c6114055881a0744598805503b6225a02ac40d1662015496b422987fa2c5a0edc40d228e3e04ba680eb23962c5a0e8c00715110736003824c82ab237c470908f0fda04a60d685a10bf24214a7f92230f6903c6196874881cf00f4020830481cb001c2b88b24818b001c20480728183001c2048a4c817f0ac401240bb866a109c8ea4089836e06c41b1407d873a2a543e3407b800e0e22035c467105257a202ac00709c90116003899a805f0d1c7fe4027800e111a011c0b50ab1007e4f390631d91001e23187a90046009c00f80bf07da0de43d48027003e022403e8023017e46fc5e180070a6e1b2c89490fb0ee251fc34a80e6800f00bc1a2801f00fa1ea401380892efe001c19e80230d4602fc1f680e509be0a9c0aa8982805f1ea4013801f068a02fc01183ed222a039200fc02700fa007ca089469067a00bc0a782cb004e001c00f9469282201f4017814f026a1ea4494855b0df210dc4d1871d20b1007e022802700fa001c00f802f029e01541e4892d260a0b2a02ac01f008a001c2318023277e0fb4013807d01e20e341c580552b86090c114812900f50156011846307da0d5c1aa838d277e01f4017814f003e095c41e873705961afc3c885d10d2a1c4a022c02300aa0742013c7a9003e118c017807d01760c140a7800714aa0af40358045015a008c64b807d01e2001c01391bf17860e4c1c1852f286e0afcad040bb80d6011400380bb018a009c1ca40bb888601f2035c33f00f90116231802300d600bc03e80f1000e009c8df8bc3008a279c1b58305033e16e48f988f880d701f4078806b017603045698b4f26aa29f2060c07d01e2583c54c921114d102ee0e6800680d701ac003407d8f52007c03e8023018202ec231802707d902ee003898f0e0e51a449d80bb18da08b4130802703b6534203ec0c1003e0af418280ad000e00bc011834d131a4d5c03e843f278a009c48e41dbaa160b0a03ec023292a076c30980c1000e5cec056898d12ea520c0f289af036e51a423180071f1a009c1c9836b00f9076e060827e83a3118c1f640c188c6030206fc2d11f7d030601181d10d4609cc0608047005e))))) (q (q (q (ReplayFast.packedGroup 6 0x136436080548a73186c29c8e40896f12dc6ea4215842a15fa360d0071ba212d480041a18342015216bc2d71e011afe78282d71e611aee78182d71e5d1ad64b08e450966346c7b946b3a5f643ec28e90e888f71474ae042cd8f1a0a92142c47b09b201547e682cd05090b4e7e982d320a51abe14c89ca8d5b092479082d11c2515fe10b82190afd16f6494896e871b0e34493447394ee11cc25a8f93059a3f3a291c55b0aae0504a4c42b785320a5c29182b70b7a12d41698fce86770cec22646a7888615b41a946158ae215ec30a840d08991a8ea0481c08d3f394c6c68e57018b1364062420d841a523a342c9cd29121e4a341c2c9069e0cfa33ec9a7000d19ae07591308cd306ccb78907522da00fc443464b8b160152324c7d1000d18c611f80068c5f160403b915f0e9204c40758715017a0c0c33c871112dd18ae2068a6d2eba2c1a30ed3771e91186e16d82e11ee518463088054858708f42cf82c282cf56a40b346158af615c459940bb8db2096455183050e0e1ae405d432b95aa10341954603881a29922facfcd05a617d2171c4d900aa29fc2fa82e3050917d66f1904c8bdf17bc25c84b31b6a0b8c6ef45ef8b7a0b8c7cf45bd9bd212d48284523897212cc6ef82d31b85148626c80551b3212e42598d9689eb105419e402b811e00aa25bd011096e40121bbd02b06ee406a269c78709a511a67ff84b7200d0f4e1e9840d1675044e8ab811288470c1436080a687231e4c3b78391014d057e0af89e3000d05663948006823b056408e8006866306cc19843bb8e360eea198d19f11690b162218569057215b402a921906a507a61c386b481571cbc05540c5896e0152060d0e900a9029e18295111545021e07c8eaa80e7531c02a405f810e0152028c2f70a6500e62d587f88063128402a400780e6001c1fe8522800f1034003805f141e00e429082450852031420580a7249611a443d8a19006226644ae8175032e1d74502914f2c82015201cc031058a00e402880c11409017e018877d084607a416280390796017a060c0c50816030405341e9881a00c429092c310ce001c12280c522d2029c95186170c36187407590f320f601544ed8a050bee2e9c24d90b1142e1c6c88993fb0a09001e204840b014e001c01c80c1140a1dc420684f51aea25745074007800e00c2060c5f90c9a103427a88db1aea237c0608a0e80bf01cc20684f521a10146206805f066201440f443318662014402a4331858a00e420684f503f6180432b88ed0b4a3e9c46d88e310ea22fc198856914321d6c6ba81bf141d0cc620688ed06621d2438a83c51432186493a9759141d0f167d381fb0c02195c2d28eff0eb64ec406a86f683d3103450b81fb058a00e430086570cc646dc6aa8a190816102405385bd12c60c940f48d75141d07a61148445239607a48b88797020a1dcc39d405183f6180432b8663081a23b42d284af0bde285c95c8d5514320f14250840900a2029cbad8191110e229c67d899e8bdf07ec20688ed0ed517a630480548bc715842b981d0888f111c03b83ba87d70fac2068ade8bc35c7c02a45dd94e610341dd42bf857e194432a8346873708d4ab84007800e0e6a220c00708810b1600382c4864f001c1934079800e01e222ec00708b9175e0038d3e878b001c1e241ef800e07ba1d6c00707590ae600382b88bab001c4114073800e01ca0d4c007035105fe003817e8b9f001c4c345cd800e4fa22e2c0071445170e00387f68b5f001c52545a7800e20ca2d1c007137513ee00384fa8b3b001c4d9459b800e27022c9c0071385161600388c08ad7001c4d64507800e141a1adc00706b509f6003827c8acf001cac4454f800e42022a6c00720e5151600390bc8a83001c5be4523800e5382290c00729b5144e003894c8a17001c9fc4503800e4f0227ec00727b113d600393de89cf001c9e944e5800e4f2a26fc0071a89014e003805289b7001c91944c7800e4a2a260c0072cc912f6003945a893f001c625448d800e507a125c007049511f6003894488e3001c4b94249800e0922122c0070489118e003891a889f001c4d4444d800e3092225c00717b111260038bf2888f001c52c4443800e2c9221fc007185510de0038bda87ef001c55f43eb800e2dea1ecc00717e90f4e0038c2c8793001c5fb43bb800e2af21dac007154d0ea60038b14874f001c5e74389800e2f9a1c1c00718090d8e0038ab086af001c4df4353800e2ca21a6c00716110d1e0038b22868b001c5374341800e2f1a19fc00708990cf60038ad88657001c5af4311800e2daa173c00715050b26003844e85870d5c51c42bfa9161e7a018c00700e610340184195831e196c0ca888b21d502263ab964b01122a7c36e884684ff05acad0426d85be14ac17f41398272272c25c856684c3169400190fa82f306f40bc813e812b025402a424d8b7e43fa121c4d900a909060038b1b081a301a04cc09900a9084621280f90ada4f9c10887fb2ba2173c30e8540845b486402a420b83da19249f3820b0b92173c9ac866880a30cdc028422983f611148b7420989d20746994805482c31964b8340f19bb60f646eb407f84d60aa203ac30115461b14392406d843e5bc44434055800e1eac03f840d00aa01d40368a7080eb01fc206807516160154116840908160d040538771121501d602a807f0452) (q (ReplayFast.packedGroup 6 0x195c091840d080e1e9c164841307f20e9a094c123035204a490885ae825308ec32b81a90246104c20682c9087204a40aa91eb0c02169432f971f2eb606440c08135028257941b788c706961ca41c587371521060611d840d0246195c3b881a908260b2421c812902aa4ae40c092950e6d060609182c9035210e40c0841506921c943838fcb061603847fd41819d461e6c74f94291d410556003824513b60afa094d49b216a1cdc08784fd1d41048e0c08007065e06a409181ad0252015403b85812342238447187ed0fb60fec8d14129843a060400381230252195419781a92342238c45f928904aa2b22094c21d0302001c0918655047606a409491a104aa1512094c4130c121644094815484ab05f42fc81ad11be238484787ed1f8616cc46794fe825307ec2c892190cb218240e2840d2342237c47088e3211e1fb443a87db117e1be40948567155210fc250907d2baa484c10d821f020a1a941e68d0d0d010556206866f02aa468210ec123030208ec0d4825503f608741dd848107620ab43b543bb8cae16942098007065e197c20682bf24c6468421c88e30fb6208445f8415251209ac3b886f90a262a6c0c185b703e61134340877f152d0876209800700aa160410e82bf0ee25d6c1dd9486857f1034529844a843b001c02a92e303f6180432b85a5038a0cbc2068fa7078a0ab421b8a1b0eb608742e742558476104c0c08007024606a42eb8255057e01541e2c5812eb60ec41ddc17508ea4adc98e42bf88261e9c2eb4255880e10345298382824709540c08007065e08ec0d4840d0826048c1dd91a111c622fc94485011592065c22541238476104c0c081a90c160afc0d982350982486450d812300a90afe11d860b09ee104c12a8181000e0cbc0d4840d1156118c2ea975b0ee2497c8d08191091a238c2c08875117e10543a48b590e2a0fdc2c383c5110e08dc67542558302001c11d81a9081a182c12a8055057e196490c8591046a118c8d088e310ea1f6c45f857907ee41f4aea81050436085c98286a524561be42d58680857f095402a823b0302001c0d483bb036608d4b7942558302001c0d48255057e0eee52985dc857f17dc11d84130c1619540c08007065e06a420681b3046a13048d088df11c6048c84788bf25122244334844a84ab0604003823b0826182c2d681a904aa1d7415f81b3046a130450d812381d6001c2c0832f081a1df48d088e3082a35ec45f843703ce1d24135871502450afe32c858108260cbc20685d52342238c20a8875117e09ac5ac8749073a060c1fb87152b423b9a12ac5f7047619540c080070352103412a91a111be238c84788d310ea16c43ce8b5908ea1c548b183f684ab17dc11d86550352468446f908f21b216d20c0c23b04aa08e42cb957311d250ac0d4873703021be415f4181882610348d088df211e25f4289844b159206042ee908508ea380a12ac23b11d250ac0d4805504aa1b94ba782bf0872505c30c85dc857f08ec209860b081a06a421b82bf0eba1e4c3c0841501c209aca68425587760cec3be84390ae61c6c12a43bb877646bc45d42bf881a0cec38d877d057d0eee20685690e8a5d3c30c83ba87f7081409843c9882611721a0c07b132a068a105d2110353103410585c5035208e4a1583d906820cac95284488683103410585c5035250ac1ec82392432165c22485632ed50cae2e580548353001c197820b081a1714209834106560ed41fd83d90352438c8f680f32952112402a887b11761e9c3a48a8107910fee003840d04161714209834106560ed419783fb0892141c061857b251222f446188690fba1424098953d08ea01bcaab805487f7082c20685c50a9a10cc1c481fb0832001c209834106560ed4305832f089e19641fd858709d2173c83e95d504364c1461a85e70eb610541e685ab0f920fcc443846b0086100a2e7c587000e015404d858100ee173c0748de51b9e0fb41f8942105da43c22a6c007081a082c2e2841306820cac1da860b065e113c3d188e310ea1f6c41088bf251211241fd856707b2161c27486cd00aa026c2c0915f00ee03ac0748de50a9a25bc233930508811b3620685c50cb2182c22784a120fa575407582170436087c982831f0d4a5a2420382ab07e60e222b3c659065e47b42bc843d8b2201521fdd2191436015497183d88657001c197844f0a0206cc11a84c113b65bc40c9907501d6221c37f813314560fec1ec841921c627645de84490e2a257a105c32b0d9210f4195840d0ace0ed4105823f0d9d159e0f6967e84171b3421e832b081a113c36885670416094c1ec46d18c1e113c2cb919308921b44129856307b11b3619586cd0d9f2ab42b346cd80aa10f419581ed081a1b341ec8e390ad24bac9a446cd80aa1b3421e840d0b1e1b3c22485730da3141c16490411dea20a482146cf887a0cac0f6840d285e59fc1da46cd86561b268bc8006887b10f4195456d865e47ba105c56d01f2082a092c1251b16046c6ca4125823e04946f946c19d3a393c08b8dda8c374eac22c457f937a05760ae8006828b0c040a2811c88c311842bf837b1d9515fe2308ee480af015c16d82c71c6d000614d80030002015416386370c6a34a469584b31459136631982610a5d10d602785c108690b0e2e0882b058511a626c80550afe186c2348dce8c3712cc25c8dcc8aff) (ReplayFast.packedGroup 6 0x46fc20c87a311be234c20a80c30f3903d60918023018e019cb6d810f02460d3c2c780f517863a648e391712a0a155a07ac10502460d3c33b81430f0603d41e04143820a04a6091858f076e050c1dc8259069e0e04339812908a205fc0fe81ff2a9200943958271082a10ac3c688a88287129c91786df22b504a62c7834f07720e041db82592a0a04a40a184a722b648ba0a1c3e7258a163c32f86d7002205fc383884f0a460942094c78d051e22a2082c123069e000cb6d81ed0b1e197c39781612e0e2aa431186250c4e18a4aa4860b0f064b141f883f5070204141db8807082a0042082c62512de03f4075878307020f0440d81a70bda06ec2ab870d222a241c08288b30cfe09d41928422821f10343f48362820b188c20c94fb067e084c3fa8a8c80cf008c0338123081a0414b6d83f6820b000c03387e907d5031e08280c708261fa42ea410580465b6c091402380461b24063c0030b5d008e0118003081a1b241888003000e048c0878245018e13ec2bd840d0a06142c3a488bb28920412087c123069e000c20684710a16001c3069311020a10643d188e3117e1054944896709f6161c3c19539070251e411985c105061142082c34f22e2471c74c8bc32c8654142af40c78cb2161cb8340238046001a061c75d12b9008e001806722f20faa001c067024604a400184070045026e0df872f24ce0a9421583af0502361a011d1450481000e0918023021e050c0948003037e53042c384e9061a1c242ad87830ee2041408394af0d35000e32b80031401008e091810f0252050c0aa942b000e06fc331840d0c161e0c8a2832f000601542c080c70046188c32c85f10a8a126c2fb809b0eba43fc33986e5044e03ac0618447097d030e0618a2e818f043ca158007024604a400180550b0245140df8783295e182c0a185870a8a19e427c8227020e0c742d5888701361d7420a8275073a05d41b8854e8137103406384070705008e087942b000e048c0948003065e182c0a1809b004505fe31c84ef0779026e087809b2e0d008e02a8581037e1e0ca578663045e1064011922f2c26156c31c84ef258a1744126409b821e50ac00381230252000c02a8581065e45143c1814302aa06fc206821f077e101c2c9854500ee2214074809b0705000e0df8783295e182c250858b245616ac319800320f204144438337073a1e343404155837e183411a8a6121c2089c0c99651110d050e08781290cc6048c31b81430c1a08d4870932b03261e0cb288669212e21920a1c10f02fe01540fb81fb285605540ba818104fe067402681a9000e15142a780c30e36050a0d4c63b0c525c520c0c10f02fe18a40948123037e1804a6081991402161c50d8219042e33ac11096ba82ab043c0aa817f8c7618a49a0949a82ab043ca158007065e07ec31e86370252048c0df840d00aa01142c984df080e182c3c192c52eb648bc1878545047a22141c1872104cd04a6091810f02520554a158007065e06fc206805300f6104c8e5844503f6175407581050c161e0c0bf80550b9e457c22587df118a4a220bfc2ad245616ac2d486a9056619720aac067081a104c21b4129821e048c9038052821f0f240919145095a1612033c0670475032e37c8054814701542cb800680cf019c05180cb0b2e0caa065c53b0e6e019c2b18d6f0e36158c2718653048d028e00387a100cf14ec39b8067014604542b880f3021e553a051c00700ce028c094841504d6032a094c2630b5d032e0708912814704a432c80070b2a5c1c29d87370c16104c09180550ad2105406d8e5b040a338405180cb132641649fb879b20b9032e6b8865f05ee0de48058fd7060e0c247d78d632d55028e02a8569000e165420a80db1cb6081467082031ade19547cc803302aa4fdc82e81e910161f4c06596770146187c93a41558ad2001c2ca80db1cb600cc24e8659073e1034a8c8531209e1c542708aaf0f82202440595a510761f4c1e8813b2cee3a6a033c12900ce23a40034067881a048c094806700aa15a40df853b0e6e0cbc0798b59038e21c443c86e50c161e0c84787df21fe1d7432a8413080e055433c91170bae1dc46bd888f030a171ca9741558cbe402c6b8836104bd019e0df853b0e6e196432f85912d1a182490c8007065e15c4079900b1ae23ab416a8361119a085cb748783039e17c41df888d0eb2019a094c123081a104c225826309f645142a740938126001a091c129024608ec0d482c902aa05fc3248155025208ec11f930b2e6e10540d88959068105fe21c91a111c621d43ed88bf02fe01540c084fb0cb21644a1780070af259041f54181881a11c421c820b047e094c0c0856307d5082e8d088e3117e1034003850b251106062cb823f04a61cdc821417f881a12bc0bf823f285e150427d858f0ae63d220bfc4af081a001c285858116b21d241f587150a06161c1339305208505560948123035210341058ae105ce16842fc81ad0efa468446f88e1211e1fb42e9908502aa015425894fe82ab193c12a4129824608ec0d4812900aa055490886010cae103423882e7035a468446f88e10b5e21a43f687712eb6105430c948702ea01340c8826b07d611d48d180070b1e1ca407092ad02fe30d4233884282ff103427d8503118e15ccaaa4155847610344ed841302fd04a60948dd90b765a5c11d84810b22))) (q (ReplayFast.packedGroup 6 0x1dc4a43975b0816054c0a3813b0302231ca068d5504ee22cc1c8824109de17ac2ac40f580fe025c03f81c90b5a03d40c0865902c208e40a382370a6214d402186c3061908de0a1864d0b4213842748241093a15a429f939110ea07bc47184290f4503d603f84f70ae61c6c23b81c90b5a08dc8268ef500a6182c07a904f0e020d242df96f7047243fc013937720790d2623b81c92b3d08de02182e68393028c1a5834303022324120419980de066403f41ad8bd20e020d0c34b077d06660368077019617a40cc811d00060cbc1d484e522e605543c187930c9a236c8ea875d11be0724370419980de01b400183a900fe01dc8b98155019655741a4417d81461cba076c6010cae01bc03b843d04ce06848be407f80fe0d22036c17d0332168c076806d02aa1df411b81ad0cb210f41cd814326ee1b9c1208031216203ac3d283ef2d5106b611b81990b4606041d3864b0482000c0d683a8874f05f4036815501da0e9c3e88142874f01b40be81990b4608d41cd8629074d08de0be81990b4603b411b83ad046a1cbc64a811d030211dc2ba8f4f03c20b9a1d6c06d02fa03b40a187d102a90786021804d03c108de2b0817d0332168c036815501da08dc21c87d102865aacb7e84c082b326248d0406d82fa06642d180ed07761034036818102b2158421e8587048212742728a3482b306642d1817d00da060432c83bb081a1e0c076839b028605643d188e310420cfca9b827b2c7d06b60be975501d901b61dd817d0332168c076806d066a06b41a8c64b14c609020d6c1990b4601b42b0867902fa06642d1871b22c205d40d6811d0bee114c3ae9088835b276c029406d82fa06642d18651077606dc07a860d01da0cd42bd871b14c609040d682350dfe2fa42809131007e01b402941ad82fa03b41dd83350332168c20687830c1a0564a2382068333199411d4185a5f62454877415989ce050a03fc07f0475047658e840d030901fe03f80ed02fa182c00183a9163a1dc4a43847501761cbc11c8143023a060413385ff02b20904b2286190ad2127443081552a4212ea0acc045023a060406d807f00062c7407a80bb0e5e5d6c0cc8191108205642748721028207d208ec07f00062c741d480bb0e5e08e40a187710c1603b4196924b0c5622ec87f86e5180102ee1a1834b048235540c0407f87760114076817d01ea1034272811d02aa193446d88df211e03842fc804504d62434140807f213e02ec1a883c8823b46841e581ad11c220c4b39827b01c2243203fc0e100fd03b60018093075a0ea407681550692011407a80e1121a09ac14082a9023a035c0688025031a0f121a4c59b000610241d44159869205640ae421186f63faa08ec6e500060ea40498045075a168c4c88305023a057438a82310ac2050c1968211134209042fd82548793035c0688024878b184cab243bf81b6001a1d6c0930c620ef40c083ad01460d0c120860d2476055497796a702850eb61de81810c62024cab88629247641d41df83a7075a15cc30e43bf8c62028cab886410c521cbc1de81810c1a024c91d8155074e050c38d8d610b3641d42f681df03260d721dec631069632521ddc00307510ee6363830c876f026483a40ed8b46103407643b5812641d21d3c237247d0e5e01882d4871707f416a438983da032c87f4383806215721c0c0a30cf50dc6065836983da0d8e018805486bb0154a5582be86af00c42ac4115822a5ce2125c1150b31042e08a810a821b04540864245822a092a0e6c1150399058e08a8244800f058c003415b82b6001a12ac255000d02360468006812f025c0034095812a001a06dc0db000d036606c80068697165400343498b12001a1a1c58f000d053e0a7800682af055c003414d829a001a09ac135000d05460a88006826f04dc00341418282001a0a9c153000d05260a480068297052c00342398472001a070c0e1000d020604080068203040400341038206001a068c0d1000d035e06b800681a7034c0034147828e001a118c231000d03f607e8006827704ec003413d827a001a1a0c5e522190ce66cc824283e31ce40f8433786d229e2195c797216d0c7637285208043008423643118c461362187c4af09210c36257849685cf12bc249405589ba015216ac4d500a90afe26b805484ff122402a427589960152138c4cd00a9099e240805484bf121402a42558b1a0152046c08d00a9094e262805484a3130c02a4097812e0152048c09100a9091e2438054847f120c02a423d89160152110c6ed00a9087637980548417134402a4203899201520ffc4a500a907f6251805483db183c02a41e9870a0dcc77141db855a08f20e7c449081a2c320e3c3b5081a29aa0d4c60305cd06061c1840d163105f61b1840d14d905564f08388828753a4188412987ee103453a412387b21034587410f88c6103448241058672113a07ac34306ad031e30287ea8187510c8524067932e0d72025c3551519000e11d84070005008e462874a8007000c2068023018e019c2c780f508e20c44061823f05ce19cc08284e900961d743b88ae10bf205f484484150e2a1f8a082c003081a163c061823f05ce11c428181050097048c1a7858f0c161e0c4548397009610540ed8129078248c440d41058caa1d743ce88d910a63f0c3b88ae08187000c091834f0caa10340b097070a06) (q (ReplayFast.packedGroup 6 0x17a40a14127847219ec31281030ab217b489841218cf6008c2c085e8806b00d4036411f8b02047c0658240823f046c12780e305d6049c08f812104b637b439e8dea84b70a4c6e583151b7d093e197824f023e04846ea424f865e3a42120c11b1d621d0c39e8e91024e3aca090c11b0ac216041c1857b0ae20484120824f05964044a34825b200a34dc69c803d00be09a42b7898f027e10b41af86c504ef0b0c022425b8a561852127c0e30522049c175824f0e7a3ecc18a8fdc849f3ed418a8fde84830a742c0857b0242090401e824f015a10ec105900505de096a127cfbf057a0a3c1274241841651a409390051f7e0904134c2fb04b726c47bd424f862a3e92120c29b0741049e07182f88237093c12081270236048472480e305220a747178e5d0e7a0c5472f82ed1c75049e001824f048215ec6fb81271d22038c14b829d1cfa3ac439e86ab1d660b3c1768e84849f1584a0342419b1e046c6cd423780da375c62a83dd0c7e1c446e24125824a1b02102c24502c617a4981805483f33a747e383151f51070614c8297038207b40f1d25900a9070614c8297061a07042fa82d283830a6414b82b7048506f614284730485062e0fe8054827f102c2088436825f011c21d410b87ae2642062d1570215027e0e088eb027d001e04b800680b3000c1a94027882a102c1a940238046009c02c8acb1e42031479780e11eb2062c78883151ce20594097809f0dca1b4c3a58937118602f43ee812c825f01bc9ee812f06061f7c38a88c50e91062e01182930522027a062c32d018905960b0823a818b01640138f0300463d3c565824f10122114790816500060c2c1848307082e39c47a48f591e224c3c0f1402380b2009c0c58023005b0af42958aa28047009c02c818b09ee03143728acb1e063c8419280e1053a0a4c6d58f411e2200b41bd831522a2202c3e98003225604b43ef80228317016401381bd018a062c18141bd818a009c02c8acb037a0be47ac86d3126d06f6062802700b22a8c0c5c04925b903160138059018a0af455186c30a5606f2062c059004e062c18186c3018a009c02c8303037b50a47ac40c58316016401383031eaa031429381bc83173d54062818b0a5206f6048823a837307fc84b805483173d64982804921de1cbc11d40c580b23c0c35580c502f3009c02c8acb05f23d5c0248f0302ca1e6c7ad815f8d8e0c343b88206818b009c02c8acb1e063c841818e130d8650c4404880b0fca1f4c06284f7019b000c16740c580b23c0c01980271e4202845658495061e013402185ad1d7e36ac1c282052cf201dc0c5405980b20a5c062809f015608ea062c29900b1027e7aa8dab018a3d3a02ccf2f02f2027c0de82fb1eae009c79080cd051e0162066c1b91e5d027e79780271e420a3402cc3071e21009e066809f1416009c1768f2f1e06057c4c883d71c26016440488451e820dec22d81c98006105a02cc03302ca4542013c0271eae1e6c7ad8f59013e54141664027813e3c0c7a0837b004e033402c4027819a027c5058f03060a3d047ab8e132d860a747aa8f59289e0c9403780e101d604bc38d87d7103e016c0598109222e203442482911e220aac0e492cf004e11620e4c1cf074a21fa04fc0cd013e0ba41788f2f037a3d5c14d81b8813f027c066c0cd1e5e05e41798f57039244540dc418d80060d1a0b2c37b1e810336a108f5880b339c40af805905d2027e1ff83791ead0166709809f00063c0c505803305da3d5c358826910161f4c38d80cc804f3c0c505825b022a059415880b302be39c41988291053a3c447aa8f4100b20dec3a98319073e009c7a44165838a282c7818e1304b600940b281f91d7e05b40c6836d040f000c2e141f980660e141028ddc837b033c00341b98e8227c20bcc1b902f209040de81f90a56081c04b8947058e3c840908e6c840f032c12141bda8d224cc0af41b9837a06e4351813e8373081c0de4179837205e40ded743037905e60dc827704fa04fc0bc8237008e09cc24a427d837209dca0586c503f2011c24a82c71e3e12cc25a8f230536369213bc6bb05ba0b1c7ab940b1e4106e60dc82dd058e0b6c7ab8f2128d2384a0dcc1b9048304fc0e080ad120e072211bc2dd195e3d4414d84b51b5906e60dc82078d8a0aec33382c71e4d06e668a81b9037a1c1c295893b0d7e12cc16b41e39e420f7479c41c99eb23cd43a08f60833306340d881e2830b000c13e41818d4205561f6806c828700c412a82be823b1b0c3a740918bd210f433d406d80da08ea03fc4e906ad01b6022806d077601fc19a81c91aea055402980910b02182c0cc826b2672236c8f6814311c609040df87db117e457c317866a8123014c03f806d012206041dd83351aea05540cc80cb071255743ae811d11b617e432688df11c6423c46987db0b621e7444784750e2a458c120409180fe0eec19a806d039235d40aa860b09ee298c120803100a6032c1c4805505aa55746f080910309072603f83bb066a07240c08351039206042b0807f07760cd4305806d16ce05543c1871b0ca2236c8a38206839301fc036843d0b0e4b8c12040f590b201f205dc043284e082c08a878b00b901fe1dd806d0c1603d408e80bb0cae19ec11c814303560664204859b0ee25d6ca43817500fe491c133407f81ea0474305807f0176195c33d84090b36) (ReplayFast.packedGroup 6 0x7f40e1402f8cbe06e412b863f005e009437b87f902e600c41a086152062014c1ac833c805f02bc27980b703b601d414b818a804308ec055801f0026058c33986cb009e0c2c32f826b04c2095c97d830d033e032c01087892c9a58bc0dc92710eaa08548f180248043013c135801f0d960c34065823b25f602ac339830b116643fc34c8721067a063c17a8fec802708ec05586730d96013c185826b00260a6c0a38097092a0c34010802f0d32068a017c8b30ece076a010c23b0156004c09d86cb009e025c24a802121620a3414d87810fa90086365804f04d608ec0098097061a125404080ab028e0a3414d82390ce60c2c32f801f04c2095c2f685eb0f261d9c0c7877b0dba061401082c9067e0f042e083e3220100861e1833d2051004e11d80ab047209ac365804f0616081c00f867300260a3c06583a30f161e349e381452786008419e818505920dda009c23b015619cc11c826b01c21b2c027830b003e095c0098369092a0c3406d8eff05e200bc2539093213a0a9a017c185040e1dec3b3955327860b24220802f065a0d1a009c23b015619cc13580e10d96013c185865f003e098412b81690026006c3d680d106ea15fca1c80b10c7e20ac4168731032a06c40c581c38b3e014a0d8c5ed04c223dc40382a6832b08ec055823901c21b2c027830b0cbe007c130825700aa17c4186814503861d9c41a877a82d308ec0558673047209ac07086cb009e0c2c1308257032a015424a80db0afe05a4398877f03471c840c74195847602ac339823901c206542bf943d054d06562f5826b01c21b2c027823b0616197c130825705f6036c16584950dba429402981b90b8105a632f8112828b013c365849523020c32088c2490045007e11d82830d96013c163826b04c2095c32f8659077a007c1338099045a10f40658cfd17d20da402a8285040a17ac0d1811104a605acb1783410eaa440416582e90501007e13582830cbe1b2c02782c704c2095c1868145192a007c8de81d903a605a417d82f70e4215fc459873103e2267c02986ef22ae1e543b088f682d30a0c0a28c950d96013c186801f237a074c0ec865907360b1c1de858104d6197c12b819502d20bd414c828b1dfe317c3424169840e013c365826102d21e2c8ab88cb0afe12a428b805308121a5416e816d0c7e07ac23c416982d20dfc7f6401f85061b2c02782c7028a0c3432f826b04c2095c2dc8767264206c400f87b900a506c699086590ece0ef432f820704ae0bdc390877b0362009415a942d05850ad60db84d30f7a0d941f191e48363081c0d8899f094e014c204925305ba05640ea418f803e0e0429a414585061b2c027830d04d6081c163851d0a3e05142dc86790b0e43840ef878d14120a5c15b414584ae46f40c78679079e03ec0a2829705360c0415a88b2828b176c0a28299099d0e0627581da8507013c96e823b0d96013c24a8099058e0a0c6f084cf070217ac33c8054850702640ef81e50cf20a12140ca3900a5004614082830b82004422883af0f910e0604c80cb0bb6133c6f081de82ff00c424f87832aba211c110864302fe03f42ac437b87fa05bc310816c84a71e4c12985f086eb0c04059857e86db1cc484b43538b0615c41e943518e0e24ea162c01d0219000e00182c4869b000c35340e58006039215cc00305710d2600185cc868f000c2d343458006167219ec0030ad50c7600188008613000c27243078006224a177c00308f90b760018442855b000c59c41d580060d320cdc003164d05be001834482db000c19e40898d861c9a034c26f0609007e00186930d0e007c3ba865b0c0a1e043779669055a170c03d806901c205bc9d880d502da1fe40cd808904ce0b52044c003055a1e0430287f910021604044419b8d221a1c3308467133e018e031810881130ab43c086050ff21a4434382db18be267c0448ea90c860eac0ea831c82db000c25584a70dba07f4086858102d905be001807b00d203842e186930d0e007c3ba865b2cd20ab498c85330a6a210424782670b7218b42768581011212ac1e3810d02db3ab420485cc8113000c2e186050f021a4434382ad133e1fe40b78c5f10023a541ba8e6880d31a4c343801f0eea1bbc165806910821cda034c00300f6036c37782cb0dba1b7c2e18fed05420df416e858100d23bbc776873f1db101a600f86ef05961b7416e807b05de014c34986870eea196c3c08691075605eca40852f07ea18b40449138803f000c184817b290214cc1a385c300f6037400f830700a60bbc1fa8fed06fe0df476f816d00d1007e00183090a6601ec06e85c3068e1a1ca42801f0006170c4f3819b1d910d1e34982ad0d221742184c6930d220ab42e88308863303842c0850d20650c263488687061251fc459403980720092185c5e90c020c32183c00300f6170c18280db065e0c1c4d543098006170c764800300f6170c00f804d13ce066e156816d0336068c0ca80830549007e3498283003d0c1e3cd83871ef107b60f682d485bb07b416a82670a950b6e001866318be200465042d78b020eac23042d38b020b3e0e680228193000c2e1968301910b3639b8f7e858f1844303830c85870cbc63c42b78e6e27e20b7c2ad02de190ca1642858bda075c02a427d80ba0452134c64b0af6008a12dd46b0dad093e274922d0e4614c4021830c8483)))) (q (q (ReplayFast.packedGroup 6 0x42e4333870100fe2a8c07e94a0810f000c18082cb10e60342002c3290e3a021c2999319060a0c0424c80051a6a082c2bf8873035e102c0f0408786521ae449882bb0097037c40b400381b6012c001808701221c741948135081602ac03f834d05ba08e427a80f91d2224c474740918006012c06d871d0652024406d8003010e08b4205804b038624c404f4087810e000c02580db01571c741948091a01224c4805408781b603640438135008a102c177857d0ad2009c16e84e92bd2119c2ac87090ec1021e06d857d02c2009a001c04b01b6034c06c8137029a011420582ef080213d4043800300fe13a42ac857d0bb2286c02c4087810e57a421082dc810f241c49886ae8097036c06980d90122012c09b814d029201ec2058087015609cc011857d00060164af4874f22c502ae0de942128d217bc171408788160114177840109ea1c7429580ab027216f416e8003010d02ae05580270afa05e2025c0db06521c7404880d301b207c4025852904da14ac016807b201e402436584b9061a05c404087648097036c06981f10652012c23441f1a8d2241c165404b81b60244022807b08160bbc19486b5093e034c06d80d9010209cc01285c10b560d5402583f512b64ea2048c0db01b2025c20582430a52099c194819b03e204dc0a6807f0122000cab0802683e3102c19482430a561c74165900903d224d41b4800283d301fc39b41e3841e0de402b41e18cb2070a0edc611012a0afa0e9c6230c6614c202ec0ed066e00fc10381c700ba1a6a0e3c7c701d9070e02c857d04120d320cbc1970a6506e600983028363083c29c84b31c4d06a684b915702b9068e158806c833f12a40808558832f004c1824157802e010c0ab830c832b425c08a41918d1a0cfa0c7c2450045062682183db1fad06062e086f082d314a432b90ee82af1cc402e40d1812e0572050c6c30d7a0b2a04dc18d14c60b72006c00d0476192c39b800d047605a404d86790146192c21e80d103020ff403680a1222e3d847a2871b02ad06062ee90e30251028662f81908137003411d864b0e6e08ec33c8715001a08ec051843d01423bc404d818c8143003411d864b05ba026e361818f001a08ec21e865f28721c94381809b0ce218fa04dc6c3001a08ec21e87250df653bc0c482ed05f2028c325827504e2004c0ca827f0142317c0a2822303f6060404d836681430ff403681fb063a39cc6c88e6d1bde39ac94780a122990656006823b0146192c23d8009001604341fe806d03f6064618e8e76831f08ec006864b0cf21cdc66f4189802600341388275055105a611d800d0146192c1288271040605a20b9c1851d4105a632f873717d2317c18e81851d42329416484db2039055e1e581ce82a346840ea414fa22e01b2031c6f700c50516058801503ee0422076cec9073a081a006c00d047500be1f3833e801b11d4017800d0a3a147c28d850f0696161c009830305560c942b081450e6e053c0a8849d069235644128d7b02b205b420c83090eee0754863924101d9054632f856107fa01b433c92d908aa337c1f296aa829f0b7421388db11c6208445f831b0e9609ecaa54145805e003428e851f0696161c009830300860a74083800d0a3a147c28d850f0696161c0098303028a1e6c32f8737029e0eac1dc814b0b4a081c029929106d5053e3058eb521fe0c7433c881c82971dc41dc41458e6e19e47b041078166016e02d810c80332d6416e400d805e038400c804d009200bc32f8013020e1d74363830f0b4a195c00683030e2a20b4bad820700a610240fd818d02da19445ce400d8d8e0c3c02680132a6a5d6c363830f0c020134021800d001600241038409031a1c6c0a2807702de0784ab2816d021250b407781e91cf505166dd83851b45041e00c804d0026041c7648206820f01344a04019805e0c940098475092a0b9c344868f0d861b1c2d286570c0245fc0ba81450606052c20483fd040e01b40cb8191056200940a7824b0e76054438d82b10e7615840ab81c7083e0064083942502c63d2a00cc16902c600640d4416985621bdc90a83df1215055e95b88e111b505462ee8b67039d053e070802e829700bc070818d0e36004c24a86c3028a0c0c36382e70c02195c8bf85a50d1e1a2c933824b1f42081c0cb943702de197c3c990ff14ce19e43bb9405016e4a441f4854905ca483c0b64145892a1b1c1739267005e054481d824b28ba18043c985eb260a421a017c01312d2051436186bd060a0af402480ad28ba0d0c017814b054648f47af4145892a0124053402f829e055c18286c3014d007e19a8129093a03cc2138824802711d4365804f04d6007c11d80130ac200bc24a834b0b0e03b6103840902de0b742ff8077093a14f2017c013047609ac103843d0c9600bc97d40d1831a438c16e402f881200860c68d5505b9004e365804f04760c2c32f801f04d6098405586730026058c010802f278e07dc0688267019620b4aa9833d01da0a5c7f640ed8196078a068c23b003e09ac010802f278e00540098207009e1b2c24a81150b0206240768074805f00842dc8013047609ac103801f009e1e343c48767005e160403a807704fa062203ac40902dd00be010823b0156007c00981630ce61b2c027830b0cbe09ac130825704ce06e410a882d005e01d402a85f1052e06fc19e8fec80eb) (q (ReplayFast.packedGroup 6 0x19e411d401b8476161c00580030036072c1a48e7680370014006800b0e4619649988587087a006c1828325060644948d885610006197c15581cb058239dc18e95750456445c00f8419109a03cc091401b80160014137400b801608ea00cc45f00b1005e00b82c4801719e4005801b087a000c03880770b0e0014006856109ee1cdc00c83231ea5006600c802b865e1d2c014cc271175006600c816f10ea183499588e302a1006e00585871b5d003e00b836c801719d433c800500521c8421e865f0006006c0078731008200ac14d819500161e3402e4041805200143908003087a006c0078731065e14440278041073234da020c003065e19d433c8587087a196432f81950016010402d806708ca0f949d3831d030a3a22027c0050e42000c21e800f0e620cbc33a86790e2a161c32f85610522013c0ca800b007e016c1cc8749117621bc00c840907fa081c03686d713321b8c2f69491098e0c740b9404f800a10f400182910e42003c1cc827880570cbc14e8cce8037000c19786790b0e020c047801b05360a7423282ff020e0cc418e8e6e8037000c21e8587005200143908675011e020c19787150ac2013c17688b30f12006c3a4805b117621bc00c840907fa081c036802b2b5255d4b2882c88037007400d8003065e144438a8587087a001400685610f261d743a488bb117a21bc469801908120ff4103806d0762060407597290f3a1934156404f80060cbc33c83991e6900a60148659000a003499891b10b0e000c33c805b2dce1cdc18e805b1ced00a621e80030052003c32c8005001a14dc2758633266246c497385870cbe19e433a8731032a039c02082910606016c1cc8e77063a0d2411394a3013d00a614d829d0609003e00b800f0229009e37480cc800f0f84036400584761584001843d0b0e4dac45d840b10de0062001c003069608ea001c029004e001c0028003009e0b742b480e1131e42e472d82d105c23f5c1bc8f98809f001c017c40b01c100a60028007004e00a4001853301c201ec38e840b05ba15a482c841d051242a40e5804f061a052c0f94029804e001c002800301c20a6420e856908160b72013c4e9000e0c940028003005e00a4298865b01c2102c013819b0afa5582014c007005203840038297027a57a402180050006024c025811d1081012e1dc81c6805313a40cf8661000e022405586c30a4e01e412b80130052263c0254079800e000c0ad94330102000c0ad8103005e001c93b85d90bda03840f380788157000c044815b01fa040c017800521e24c6442080c9061a01340278303015649dc25388830222089404f81c28157000c05580068193000c0ad80070d121b2c18188ef01c10226274800700060504af485590bb217ac04480c90d121a3c36386cb06060344484885100f5034607080068193000c0448841000e0504af48005061a002c02780ab8a860382044c007028257a436180818e9e0382017c00700063bfc0b0814100d5001e00180ab04761964b83802f0d86001c39b874f213a493c035801302760a8a003c0ab000608ec32c802f0a2a1b0cb83865f05fe001caf4819f24ee03f409d85df094e012c551806705521c1c948859f0f1a271a025c6c300260de40278277125d001e05580030476196401786c301a6197c17f80050102057466e830d0b4a012c39080130e622a8c059800680970ca4044804a8103000c11d83bd01a619641bd806d015600bc36181850cbe0bfc0028043061a03244c7897f01021ee2064c6c300860c342d285150cb2197c17f87210026055c55182b125220f943b290211f1e0dcc10340ab8476032400180050cb2034c298818509d21cdcb5580ab1ff50326001823b01a60b242998ec301b2032432f81d30cb20bf455180d10c7613a41ef8ab50e461c8412d82cd040d032611d8003019214cc1bc8ec301a60cfc16483f507660d6400186590a6213b40648ec303a61544b8380d30cbe036417f8677000e06a4020802481b3000c299800501122a8c064838f0cb208ea069c23902c10326314831712e102263838379127602240d840ab8ad20d12043c26b040d00be1808a1f032d001e00181a102ba19dc08940058006001405582ff032e1c8c0038087002600b412f85270a2a08ec32f822d047200bc0c280d3067e034416483df0b5608cc064402f847608b411c80050156021c009802d000e061401780d39ff6410c3a180cb208d03461f293d4810f032c04b8242800f001400180070cb217a406881d30a6218ec27480c3010e0e2a068c7370006001405581970a2a097c00980070bd208b432c94430e461c8417f807f0062040409d899100aa1704369868c800f001400180ab032e034403f80310206001c3088095249e0152003c249000d034605580050006021c04b82430026321c01640ab800a0382028c01300a1027e1fe840900da081c159825a81230acc036408783961cd43698899217206e42994005800600141928097008a102c043853321e24c6411f826704be066c04889290a6a1964013809f2ac20d34439807e813f070cab0409186060fd41c681c0810f102c177849f008a021c38087030e0e082423782990052090c1338527034a10d40fd81ff00aa1acc2f4834d0d59021e49d8089048500160018329000a021c0488e4905a219b41bc8fbe8123000c0028087131e) (ReplayFast.packedGroup 6 0xf610c87090aa100960008005002a0bac17c82f500061cdc012803d008b0ff407283491d5900f600280010006047c1b08f991fae41641a480a50e2e1024a2a82ae804b1cdc000823b0076005417580d501ba009406c80d30ded00ee32c80050076000a012c005000600940c440158002005401e82f501aa0064001805b0549005611d865900020be406a80dd000a000c8b180150d0e1a5c253830b008a49dc33d85ab0db61fe40b140158476000406e80150b561694022819d1541005611d8005002a01140b080b50202034a022c659000203740028003110e00ea00ac23b0006000417c91630cbe03740028015028a44cc0b080b50e12082408a8001000a08ec0b082eb01aa0374001820924ee19dc2c085eb031204f40aa929d01d2081c03b8074807b08ec32f800105d60be417a80d501ba0014001825928c2019451d806322c604242d581f702c244cc05a803d13ca1c2410485810096062404580c6807b197c343830b100d00ce00c800501320302000c033003200140018333008a0004165803d0b0223ac1064047803200144d2403d808a001400c8001059600f439b8049000a000c02b807e807b00140008003066605eca408047041a0af42b8803d0bb217ac018813f080a006443b8066808f00040028019059623ac0224001808a51a4022800500060ccc00c852b131e000435a89611c8a0d7c01e8031217100f600c800503d90006022800500060ccc00c852b08d200f428c852d136a127c0008703015e10ea022c019000a000c02282cb09320c04205858110e601fc0724045800a000c0f18581008a199c551887300fe011a022c0030b02001410480468077058c090402587fa039200cc003065e0114002800300ba021c02c8583031e06cc323802500761b94029889501964bf4a4b81750f36006202ec00300ba021c0128005008a19641cd814d2ae20c1c372800500060cbc21880ef25e615b486087fd05ba02f445f930d2459021e1fe8024808b00ec012800500061e34065858100a60ff40a4807724d100ee001832f0536000c065858100760a7401280051fd63dd402283fd010e07143c683d5201a20dc4029122810f001400180cb0b020b3c14d803b040e1e3405d80f480fb001400982f10a650096012800300bb16040654057815210ea023c40b01c900960028003004a0ccc0198d2d1a5601744b0820d00ae011c29689b502f210ea02ec025006600141a88499015a00940018005006604bc14a403381c6000a012c02500660bac17c8325017a1b9400280030f1a01747ea874d11861f741498fad062a04b202ec0050f363f6400282931f620c541898eaf208a02d40b2403b800a00ec7c183870f1a40ca01dc0050f1a1432019c03300060cbc0028feb06fe0172019c20704d600943728003006601f415e832f0e2a081c24f800509ee34ac7ba8feb1ffe1d3435b8aaf007628cc45e88091016423c422914b039211fc22a864d0bee3fd40ae909e80fb001400182f3065e40243cd805d8f1a4032019c025040e127c00280030a52145c016832f1a560312012c6e5000a000c012871500fa0244103849f010e2a8c04e832f1a56390c3a68033117a423c02e8fff0a4e1454062c1710f1a0e5202ec0051fd613dc35b8aaf1466202440588452296072423f84550c9a17dc7fa805d213d024603e8025000a000c048809d05e2004c4b8829b03a63b0c034857f019e087c122865f0cb215443c5867702a2031204ec00500060cbc7ba4091800a000c197821080fb0014028807d0f1a151a03ec025040e1e2c3c6873901fa1c842e8406d800a13dc7ba89b11ffd00960028197000614cc009830301221af487893190192032c37780df040e0b5c18c879b1f4100362f482d480171e34a4381c6800b009411d843d0b0e197c00580050a4a02f406e80d5001a000c305832f0e6e01b417582f501f60ec4554807d0ede182c32f86790f1a1e2404e82a528c23a941a4831d07fa055a04ec291013a065207dc561040e1024197816f05ba0d2403b887d025501b680a8d370f3640643c68789032a12da012c23b087a161c0018025040e1584029840905ba12740ac8a3503aa020c0c24025847619e4005823b0c1a161c292800501ba03540cc80fb004a097412c82df2ca2235c1cc810509820b24647400d800a0032008c01100d9061e1eb8236830349040364179865601b20b9c3d7064d05c6948806c82cf061c036415d881e01b20adc22900d9055e200806c82a34794036414d87ae07ba0a5c3cd00d905261eb8592808b0f5c022408b811601b20a0c95d00d904f60b3806c82772464036413987ae0c22063c0c700d904de4b2806c823b1edc03641138ec201b2088c28700d904061eb84de80a70f5c02940b9817201b207ecb7f00d903e61eb937681e70f5cb3a40e787ae501206fc6d700d9036eaba806c81b3485403640d3ab5201b2068c4bd00d90326a35806c8157546c036409fa62201b2047d3bf00d90226863806c8107481c0364081a39601b203dc59f00d901e61eb820080e307ec036406987e601b2033c3f500d901761ef806c809f0d3c036404187ae0cfa00dc44500d9002e002800b0e460104002800b001a1c8c00d804f01660ba419080050016000c00687230036127c892878f0f12455c08685870475013e3918068808309bc181401b8036))) (q (ReplayFast.packedGroup 6 0x6dc3c185f12d1216ac2d486330c6e07442048207009e00d40c980d1260a0442002c001000a15ec2b085830b0218540c6835b066a04843128357000206341fe800101d618a43138513031a236c21388e323aa208418f82ab011e034400d8669039e0f2c2ee4005800215ec01b818c8007106404481848003005c001823b000a005493b84a7041257a42748661001e000432c8eff073614c43918721007a004c00e80b1016604740c881730049000e00b8009000a000c00c8c5f047619641cd4019847600140018015023e0b6c197800f0002006427b8659073600b401c831d002637d47468ea91cf20bb435580cd1d09005e0048015001e006400280030082015c32f865902c219dc00f820900aa177c0ff8017060643c405b810d0065005e004801500ae00ec00281610082007c1048027003219dc02a85df0bd617b4121818b0cb2197c00780030a2a18fc00b821f0067047ca038de4804f0054002800300e2085c02240178002001401d81610cee0064001863d045e005c3bd87550f25007e002801500ae00ec0b0800f0002000c2c0801f1dfe57a493b87230e42085c10f85df094e154401380f101e601dc012841b02dd009e069807a803f000c2c08015001e001427b80270dd23e6472d8de5019a01dc00f816e804f000c2c080150032001482a4009802a009c02b8027002a19640048061008d002601380410012001401d800f0002000c3c487830f021dfc07683370e721dec01f820706064c640c1839501ce041c0d188a50fe1002632f80270082012c148800f00320014305879300a2002402f90970066074a028c005007605840258015001e000c028805b0ae2046c07281290436087c8b983c30245016e00780010032001482a8f991cb63ebc30d845680a3003c0008019000a000c27b8581022a41547cc8e5b259e1ba406682ed1fad012e001832f002a003c0008005032e0bfc69b8aa30e461c8424f80570e6219640b08677212e011c083811f2015011e0078001000a000c2748209049e14c424781148083000c1978015001e0004002801300a201f44b8826b1d86074c103805300ae1024034803b0aa20d2420c8d4902c1009e001832f001e000400280990b0208ec64a81d9004e014413589531fd60df41034027802a026411d80050cb20e6c01c8c9503b22a840eb8613093e000c2c0832f0002006423080ed040e0e4c3ab877b004e34dc40382a0804f026411d80050cb20e6c01c8c950522009a01cc015001e3bfc025402783b203b400280030b02118410383930eae2a8400a849f001e000400c84f70e461c843bd82ed04f21cc40ee84a718be0c747548e791d06009c6fa403380020014001801305ae057a00ac015047500b600780010032001400185331d8614c419c869f0c76046408b818708d203a41768066802b1cdc32c800f000200142748eff0a621c8c009801500860c2c33d802d0072042c05a803280730014007806b1dfd00ce0168659000a003c274853100023bfc391801500860c2c03080130e42000c2aa82d90e6604e434b86db004a00e401984f1007500b632c800f1dfe005400284e90a62010c0008723061600b42aa867b0026510c00c8041016a427415040418cb2001400784e90a62000477f872300860c2c33d80610e42000c06987310072068c09d84f10c6a077401d403980720422016c00500d500560008005001e196427485310026006400a86df08ce5c1c15180b50002003c77f8019000a196427485310026005436f80410006160402382a305da5c1c0aa802d01d2061403b8235084e05ba023c659000a0054b838001001e13a4298801308ce3bfc08582d9016a04e40164041803200142f48362805b0004002800f0cb213a429880130032000c09280250aaa17a402a4025801e0064002800309ee160481f8e4f1f8e009c7c540158002003c77f87210e65003e0008019000a000c00a800f065e00942348013005a54141514025800208ec001832f0cb2003c00a80d501ba02f400c800500de00942c08737026201843ef8115118a0e6c3a48109030a437c23390b1008e1c240208112804b08ec32c800f0002006400285e9004a004c17d831112e20e2c8b180c2804b08ec2f4800f002a000406a80dd00320014001808500b604cc2aa800d04da08fc398802480b7003c00281e8804b19840319077115d003e0128005002a0064165852b0002000c19784691a6e127c39082fb0e46037402b81610cee003c08a82090266047c0364057800a000c16982cf04120d4a012c23b000a005400c82cb0a56000c19784690a5a0e6c7e296bb023e0c747464015804a001411d8659002a0e6c00080d5009600f493b404b800a000c62f831d023e3ab201ec0032d7612a40844025800a08ec32c8015192a0e6c00080dd004a1cdc05a84e92162119c0fa870900821a7408940258e6e08ec00280150cb20e6c00082f501aa006400184e9004a04247e2943505490096000823b000a035406e90b108ce12a401293050279009611d8003000a01fc2c090b10bd617b400a865907360004175802505220f0c07c81f8804b08ec00290b10bbe17b42338659002a0e6c306800101aa1c248e2807902d6079200ac23b0cbe000406e80050006005401d8161004a42c4b5d807f08ce17642f685eb0bbe16040ca803d19d603640788077021d) (q (ReplayFast.packedGroup 6 0x4004823b0ae61c6c196800f1e6600742b0840b028e04d412080730706004c00b401d80120004007871b065a3fbc22a8ff90812081c11d8f330ce634cc1fe865f081600ec13582bc80370ff4000401980aa1ae41544017810a420a007c001001e00ba00ac00900021c6c11d8015000a08e400c87371ec1005600080330476001411c801921723d14000840b0476001411c8019006642e400a800108b63cd200ac001000a0382007c0050001000e982801e8003000c8ff8009000205bc007823b0006014c022819b10f600540d9850102ea4dbc1db4015801200040b7800f0476000c0298045033621ec309816d029a45a46a881d505ba4584995817526de09a404a400f801200040b7823b00061e143184003801200040b7871b0ca208ec00187a311be238c46988bf0f3a1d74aec800102de18c40078095014605f40ef89fd03b6013400a400f801200040b786310ae61d14372809301fd00060048001038a003c0e68059049215dc2fe93e5112e21bc8a38017003647f4040401b8012000400781c5049201642bb86451dd2171200bc00901d6040c9c982dc801f002400b800f05ba006c2ec85eb0936489443888d3001203dc38d865110221e7200dc009001e0b7427180170002182c33c80f70e36194401086e514ba066c43388c90a0a11d416a400f8012006c00b80010cee003c11c816d030a492cb5588bb11a20b2438d86510f3a42cc3a2400f8002006c00b86790cee19cc0e2816300120cbc8058d710cbe003c6f2871b0f0a4a2414e829120b201c4461802d006a1f741cb8ea722bd006e0008679002e0004004930505de182c00f871b1ada40bc339801b235a1e8c8d0879f23fa05b420c81d50eee01c40df814b007d006e00486510e36237c47188d3117e1e74b0d87450e921d7410386e5064a0ca413590ff2881005e00486510e3600042bd823902da013c2b980310ac2197c0e2801b002e081c2088d6103aa1e0c42381bb278e1e343b6802906d2004c0a3815300a9005e32b85a502da00c42f482ef0bc21dc4a43824702fe0754951886322d203ac0f5855d06ae229c31c80168037002438d8001038a066c3b182070c4200743b7801a803b0024027857305de007411080df001215cc2bd85610d3213bc2f18357003e226433e401d8012013c2b9856100520da4021801c803700242b98561043a00a401c823d2115005e0689305186a22644594001801200040b681ab002e006c2b0857b0ae6013c39785e9035a008c01881850336189431386290c8203ac2ab9305186a1c6c8d6876311be239410388d30ffe1e74109875d029a034440c88992c3d006e0048017000205b40e2871b0ca246b446f88e3211e234c43a88bf0f3a55043a487450eba0b7419783290dca0d0c397819b04ca182c01b8206802f00040b6960f00b10006004800100b215dc2fe93e5112e451c8d091fd029e1712000c0170002006c00c40238c9619ec31283568033040c00c401b8f0a002200cc0190c760d0cadb81268003002400b82dd003607540df81390002008c07582270c5247240d64023a472002200dc00905ba013c00b842f282e006c004842f0efa159200bc071029e075400b8019009e0b740048439282e006e051802280330d0c081913f024d005e004814f14a60752000c32f00010056308805a801300541fe800900ae0054030804b065a0014020975d003218c411d400980c2012c00a840b2496102443d8207001200640b381410ee2006a004c01500c2012c020924b112e098c00b8005081618c4023956f100617cc12a800880c300540028041047208c40238019193a57f2020c015081600140708041002a102c79580610096018c20482070c1609ac34182c9065a242c55a8f350f1a02141264061802a0ff400a800500c2053c02b823b07960cb43058ff10e6e0d0c093406380c2583c02340618032005400283b5002a001420581b7036a102410380e104d6024c9ab400d8062192c006405d800a102c070805c805300542b98577009e00a402c405d800a025c154402980620032002c029000900ae02e900a800b0184025800507fa00ac2058409040e1f44b9992a1017e4ce402b908f0c2e069c2e4806f026e225400d406187fa010411d802b046a020c06d80572342238c43a8409040e027c5f49591110e02645ac8016805700ac00c8029866a00a4944405f8d8650e400f81d08057109c0154037a1fe25043c9878100c500ae19a802b0dca00dc02f86510e3608ec30580610f3a1d743c9877717a5018e13581c727fa2164a384061984e234202fc3351aea015c3c183fd030205dc025405d8cf23cd2015c00500550006000809a80430004010405b80020d7202bc001039d015600080a680a300041b7404f80020ae2025c00109f5011e000835a808b000440a40418002144a01fc0010aa500f600091b68077000405c403980024bea01ac0012a6900ce0008ef4805b00040554027800253ba012c0012a05007e0009428803b0004877401b80022b2200cc0010bb9005e000833a802b00040c6400f80de01dc1b840058af60014000840b0319001600085810af6160c1ad85e9001e17740028163031a0cd430a80311aea073c3c181bf2d1210241fe815b040d003e00085810af6160c1ad85e9031a18540028561046a13ec00487d1039d00261fe80310cc2) (ReplayFast.packedGroup 3 0x80050012000438d800f04760cb400394c5000600040078007065a00ac11d400780120004007832d0476197c00a85610ae6158c2f480170066004c00d800b07d642e42128409040e003405080550092334c0b48ffb007a001ca1b400d80360042005c0090026005c2b985610476017c2f48031028600340ed808d0015004600480010026005c013823b0ae617a42b0800f00a2102c02e8097053e087400c82bf01ae07fc0089356802700240008017001e0cb401286c5003e004c27f8e48802700042058013001e0cb4802401780020024007832d08161c6c00b83051c8e004c27f9002802f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40104 : (runProg 6 (evenMask 217) (s40104,get4 s40104 0) p40104).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1.H4 := by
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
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
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 54] [40] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6704 := (m.poolC false [54, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h30 h56 h62 h63 h64 h78 h84 h87 h92 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u63 (R u56 (R u23 Z2796 23) 56) 63)
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u62 (R u45 Z3108 45) 62) 63)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s40104 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3467,Z7668,(R u1 Z3 1)⟩,⟨(R Z665 u78 78),Z4742,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u62 (R u30 Z1526 30) 62),Z5693,(R u62 (R u30 Z1526 30) 62),(R u62 (R u30 Z1526 30) 62)⟩,⟨(R u107 Z2269 107),Z6913,(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨(R u84 Z173 84),Z3712,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u84 Z970 84),Z4926,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1768,Z6078,Z1768,Z1768⟩,⟨(R u49 Z2496 49),Z7100,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z333,Z4012,Z333,Z333⟩,⟨(R Z1145 u94 94),(R Z5120 u78 78),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1959,Z6358,Z1959,Z1959⟩,⟨(R u113 Z2708 113),(R Z7300 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z477,Z4317,Z477,Z477⟩,⟨Z1321,Z5279,Z1321,Z1321⟩,⟨(R u56 Z2068 56),Z6694,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7442,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3540,(R Z7709 u55 55),(R u65 Z31 65)⟩,⟨Z761,Z4771,Z761,Z761⟩,⟨Z1578,Z5755,Z1578,Z1578⟩,⟨(R u109 Z2313 109),Z6938,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3763,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R u84 Z1037 84) u92 92),Z4985,(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨(R u107 Z1815 107),Z6148,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2520 113),(R Z7149 u55 55),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z363,Z4092,Z363,Z363⟩,⟨(R (R u23 Z1173 23) u55 55),(R Z5148 u78 78),(R (R u23 Z1173 23) u55 55),(R (R u23 Z1173 23) u55 55)⟩,⟨Z1983,Z6442,Z1983,Z1983⟩,⟨Z2770,(R Z7326 u16 16),Z2770,Z2770⟩⟩,⟨⟨Z509,Z4444,Z509,Z509⟩,⟨Z1361,Z5447,Z1361,Z1361⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6758,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),Z7484,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3598,Z7804,(R u65 Z64 65)⟩,⟨Z822,Z4832,Z822,Z822⟩,⟨Z1601,Z5962,Z1601,Z1601⟩,⟨Z2329,Z6975,Z2329,Z2329⟩⟩,⟨⟨Z261,Z3830,Z261,Z261⟩,⟨(R Z1094 u87 87),Z5015,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1863,Z6226,Z1863,Z1863⟩,⟨(R u113 Z2553 113),(R Z7184 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z387,(R Z4147 u78 78),Z387,Z387⟩,⟨Z1254,Z5210,Z1254,Z1254⟩,⟨(R Z2018 u47 47),Z6514,(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R u56 Z2856 56),(R (R Z7356 u16 16) u92 92),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u107 Z558 107),Z4516,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1410 u92 92),Z5489,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2205,Z6806,Z2205,Z2205⟩,⟨Z3337,Z7576,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3652,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z904 u20 20),Z4878,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u128 Z1660 128),Z6022,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7032,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R Z295 u78 78),Z3883,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u30 Z1112 30),(R Z5067 u78 78),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z1890,(R (R Z6284 u16 16) u55 55),Z1890,Z1890⟩,⟨(R u113 Z2617 113),(R Z7238 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z404,Z4196,Z404,Z404⟩,⟨Z1302,Z5249,Z1302,Z1302⟩,⟨Z2049,Z6622,Z2049,Z2049⟩,⟨(R u62 Z2953 62),(R (R Z7392 u16 16) u55 55),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z613,Z4568,Z613,Z613⟩,⟨Z1504,Z5619,Z1504,Z1504⟩,⟨(R u107 Z2233 107),Z6869,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3412,Z7628,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3493,Z7674,(R u65 Z19 65)⟩,⟨Z724,(R Z4751 u78 78),Z724,Z724⟩,⟨(R u62 (R u30 Z1532 30) 62),Z5711,(R u62 (R u30 Z1532 30) 62),(R u62 (R u30 Z1532 30) 62)⟩,⟨(R u107 Z2273 107),(R Z6919 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z178,Z3719,Z178,Z178⟩,⟨(R Z988 u87 87),Z4931,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1772,Z6094,Z1772,Z1772⟩,⟨(R u113 Z2507 113),Z7110,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z347 u87 87),Z4056,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u23 Z1150 23),(R Z5128 u78 78),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1966,(R Z6390 u55 55),Z1966,Z1966⟩,⟨(R u113 Z2718 113),(R (R Z7304 u16 16) u55 55),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z484,Z4332,Z484,Z484⟩,⟨(R u30 Z1326 30),Z5292,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2079,Z6719,Z2079,Z2079⟩,⟨(R u128 (R u124 Z3079 124) 128),(R Z7451 u92 92),(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3555,(R (R Z7745 u55 55) u92 92),(R u1 Z36 1)⟩,⟨Z773,Z4778,Z773,Z773⟩,⟨(R u63 Z1582 63),Z5763,(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R u109 Z2317 109),Z6942,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3769,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R u84 Z1041 84) u92 92),Z4993,(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨(R u107 Z1828 107),(R Z6170 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2525 49),Z7158,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z372,(R Z4124 u78 78),Z372,Z372⟩,⟨(R u56 (R u23 Z1205 23) 56),(R Z5152 u78 78),(R u56 (R u23 Z1205 23) 56),(R u56 (R u23 Z1205 23) 56)⟩,⟨Z1987,Z6466,Z1987,Z1987⟩,⟨(R Z2783 u120 120),(R Z7330 u16 16),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u43 Z516 43),Z4474,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1383,Z5455,Z1383,Z1383⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6772 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u128 (R u124 Z3309 124) 128),Z7540,(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3613,(R Z7812 u55 55),(R u65 Z68 65)⟩,⟨(R Z826 u78 78),Z4841,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R (R Z1620 u87 87) u127 127),Z5978,(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u45 Z2333 45),(R Z6979 u55 55),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z268,Z3854,Z268,Z268⟩,⟨Z1098,Z5030,Z1098,Z1098⟩,⟨Z1874,(R Z6240 u16 16),Z1874,Z1874⟩,⟨(R u113 Z2557 113),(R Z7192 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z391,(R Z4154 u78 78),Z391,Z391⟩,⟨Z1276,Z5215,Z1276,Z1276⟩,⟨Z2026,(R Z6538 u92 92),Z2026,Z2026⟩,⟨(R (R u56 (R Z2864 u55 55) 56) u64 64),(R Z7371 u16 16),(R (R u56 (R Z2864 u55 55) 56) u64 64),(R (R u56 (R Z2864 u55 55) 56) u64 64)⟩⟩,⟨⟨Z579,Z4529,Z579,Z579⟩,⟨Z1416,Z5591,Z1416,Z1416⟩,⟨(R u43 Z2214 43),Z6814,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3357,Z7608,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3672,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z908,(R Z4908 u78 78),Z908,Z908⟩,⟨Z1678,(R Z6040 u16 16),Z1678,Z1678⟩,⟨(R (R Z2457 u16 16) u47 47),Z7047,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩⟩,⟨⟨(R Z299 u78 78),Z3930,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1122,(R Z5091 u78 78),Z1122,Z1122⟩,⟨(R u109 Z1918 109),Z6302,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u56 Z2640 56),(R Z7255 u92 92),(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨(R u65 Z434 65),Z4205,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1307,Z5253,Z1307,Z1307⟩,⟨(R u56 Z2055 56),Z6646,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u124 Z2976 124),Z7417,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z617 u92 92),Z4632,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1509,Z5654,Z1509,Z1509⟩,⟨(R u107 Z2237 107),Z6874,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3432,(R Z7644 u92 92),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3500,(R Z7679 u55 55),(R u65 Z23 65)⟩,⟨(R (R Z749 u16 16) u47 47),(R Z4757 u78 78),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨(R u62 (R u30 Z1537 30) 62),Z5720,(R u62 (R u30 Z1537 30) 62),(R u62 (R u30 Z1537 30) 62)⟩,⟨(R u107 Z2277 107),(R Z6925 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨(R u84 Z183 84),Z3738,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1021 84),Z4955,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1778,Z6114,Z1778,Z1778⟩,⟨(R u113 Z2511 113),(R Z7115 u55 55),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z351 u87 87),Z4072,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u23 Z1156 23),(R Z5132 u78 78),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z1972,(R Z6410 u92 92),Z1972,Z1972⟩,⟨(R u113 Z2726 113),(R Z7314 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z495,Z4421,Z495,Z495⟩,⟨Z1353,Z5432,Z1353,Z1353⟩,⟨Z2086,(R Z6732 u16 16),Z2086,Z2086⟩,⟨(R u128 (R u124 Z3095 124) 128),Z7468,(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3575,(R (R Z7756 u55 55) u92 92),(R u1 Z40 1)⟩,⟨Z808,Z4802,Z808,Z808⟩,⟨(R u23 Z1586 23),Z5789,(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u109 Z2321 109),Z6959,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u65 Z231 65),Z3793,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1076,Z5002,Z1076,Z1076⟩,⟨Z1841,Z6186,Z1841,Z1841⟩,⟨(R u49 Z2529 49),(R Z7164 u55 55),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4138 u78 78),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u56 Z1216 56),(R Z5160 u78 78),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1991,Z6476,Z1991,Z1991⟩,⟨(R (R Z2834 u120 120) u127 127),(R Z7338 u16 16),(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩⟩,⟨⟨(R u107 Z542 107),Z4484,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1398,Z5464,Z1398,Z1398⟩,⟨Z2176,(R Z6777 u16 16),Z2176,Z2176⟩,⟨Z3319,Z7555,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z87,Z3619,Z7823,Z87⟩,⟨(R u49 (R u1 Z846 1) 49),Z4850,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1624 u87 87) u127 127),(R Z5990 u92 92),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z7012,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨Z276,Z3873,Z276,Z276⟩,⟨(R u30 Z1103 30),(R Z5058 u78 78),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z1879,(R (R Z6254 u16 16) u92 92),Z1879,Z1879⟩,⟨(R u49 Z2579 49),Z7215,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z395,(R Z4164 u78 78),Z395,Z395⟩,⟨Z1283,Z5236,Z1283,Z1283⟩,⟨Z2035,(R (R Z6558 u55 55) u92 92),Z2035,Z2035⟩,⟨(R u49 Z2902 49),(R Z7379 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z590 u16 16),Z4536,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1435 u20 20) u60 60),Z5599,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u43 Z2224 43),Z6824,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3375,Z7614,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z148,Z3682,Z148,Z148⟩,⟨(R u84 Z923 84),(R Z4912 u78 78),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6048,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u128 Z2475 128),(R Z7062 u16 16),(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨Z309,Z3984,Z309,Z309⟩,⟨Z1128,(R Z5095 u78 78),Z1128,Z1128⟩,⟨(R u109 Z1931 109),Z6318,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u84 Z2664 84),(R Z7280 u55 55),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u65 Z449 65),Z4212,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1311,Z5261,Z1311,Z1311⟩,⟨(R u56 Z2059 56),(R Z6662 u55 55),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u124 Z2988 124),Z7426,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u45 Z631 45),Z4676,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R Z1515 u94 94),Z5663,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2241 107),Z6889,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3452,(R (R Z7649 u55 55) u92 92),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3517,(R Z7685 u55 55),(R u65 Z27 65)⟩,⟨Z753,(R Z4761 u78 78),Z753,Z753⟩,⟨Z1572,Z5732,Z1572,Z1572⟩,⟨(R u45 Z2306 45),(R (R Z6929 u16 16) u55 55),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u84 Z187 84),Z3759,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1028 84),Z4979,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1782,Z6122,Z1782,Z1782⟩,⟨(R u113 Z2515 113),(R Z7131 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z356,Z4080,Z356,Z356⟩,⟨(R u23 Z1165 23),(R Z5140 u78 78),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z1979,Z6430,Z1979,Z1979⟩,⟨(R u62 (R u56 Z2745 56) 62),(R Z7321 u16 16),(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨Z505,Z4426,Z505,Z505⟩,⟨(R Z1357 u92 92),Z5438,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R Z2098 u120 120),Z6742,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R (R Z3153 u126 126) u127 127),(R Z7476 u55 55),(R (R Z3153 u126 126) u127 127),(R (R Z3153 u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3583,(R (R Z7763 u55 55) u92 92),(R u1 Z44 1)⟩,⟨Z812,Z4826,Z812,Z812⟩,⟨(R u63 (R u23 Z1590 23) 63),Z5818,(R u63 (R u23 Z1590 23) 63),(R u63 (R u23 Z1590 23) 63)⟩,⟨(R u109 Z2325 109),Z6967,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3823,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1089 u87 87),Z5007,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1856,Z6210,Z1856,Z1856⟩,⟨(R u113 Z2549 113),(R Z7175 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z383,(R Z4143 u78 78),Z383,Z383⟩,⟨(R u84 Z1239 84),(R Z5172 u78 78),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z1995,(R Z6484 u55 55),Z1995,Z1995⟩,⟨(R (R (R Z2838 u87 87) u120 120) u127 127),(R Z7347 u16 16),(R (R (R Z2838 u87 87) u120 120) u127 127),(R (R (R Z2838 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R u107 Z551 107),Z4491,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1404,Z5468,Z1404,Z1404⟩,⟨Z2201,Z6788,Z2201,Z2201⟩,⟨Z3324,Z7572,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3635,(R Z7837 u55 55),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4860,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1630,Z6010,Z1630,Z1630⟩,⟨(R u109 Z2357 109),Z7023,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z286,Z3878,Z286,Z286⟩,⟨Z1107,(R Z5063 u78 78),Z1107,Z1107⟩,⟨Z1886,(R Z6274 u16 16),Z1886,Z1886⟩,⟨(R u113 Z2605 113),Z7232,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z400,(R Z4170 u78 78),Z400,Z400⟩,⟨Z1292,Z5241,Z1292,Z1292⟩,⟨Z2044,Z6610,Z2044,Z2044⟩,⟨(R u113 Z2937 113),(R (R Z7385 u16 16) u55 55),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z602,Z4556,Z602,Z602⟩,⟨(R u30 Z1467 30),Z5609,(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u107 Z2228 107),(R Z6842 u92 92),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3394,Z7621,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3688,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z934,(R Z4916 u78 78),Z934,Z934⟩,⟨Z1746,Z6056,Z1746,Z1746⟩,⟨(R u128 Z2481 128),Z7076,(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨(R u23 Z320 23),Z4005,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1137,(R Z5116 u78 78),Z1137,Z1137⟩,⟨Z1949,Z6336,Z1949,Z1949⟩,⟨(R u124 (R u84 Z2674 84) 124),Z7288,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z466,Z4224,Z466,Z466⟩,⟨Z1317,Z5269,Z1317,Z1317⟩,⟨Z2064,(R Z6678 u55 55),Z2064,Z2064⟩,⟨(R u63 (R u43 Z3011 43) 63),Z7430,(R u63 (R u43 Z3011 43) 63),(R u63 (R u43 Z3011 43) 63)⟩⟩,⟨⟨(R u109 Z659 109),Z4738,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u30 Z1520 30),Z5667,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u43 Z2246 43),(R Z6901 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3462,Z7663,Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3488,Z7669,(R u1 Z9 1)⟩,⟨(R u30 Z679 30),Z4743,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u30 Z1527 30),Z5708,(R u30 Z1527 30),(R u30 Z1527 30)⟩,⟨(R u107 Z2270 107),(R Z6914 u55 55),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨(R u84 Z175 84),Z3713,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u84 Z971 84),Z4927,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1769,Z6086,Z1769,Z1769⟩,⟨(R u49 Z2502 49),Z7101,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z335,Z4032,Z335,Z335⟩,⟨(R Z1146 u94 94),(R Z5121 u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1962,(R Z6362 u92 92),Z1962,Z1962⟩,⟨(R u113 Z2712 113),(R Z7301 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z478,Z4329,Z478,Z478⟩,⟨Z1322,Z5280,Z1322,Z1322⟩,⟨(R u56 Z2069 56),(R Z6704 u55 55),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z7447 u92 92),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3542,(R Z7724 u55 55),(R u65 Z32 65)⟩,⟨Z764,Z4772,Z764,Z764⟩,⟨(R u63 Z1579 63),Z5756,(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u109 Z2314 109),Z6939,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u1 Z201 1),Z3764,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u84 Z1038 84),Z4986,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u107 Z1818 107),Z6154,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2521 113),Z7150,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z365,Z4096,Z365,Z365⟩,⟨(R (R u23 Z1174 23) u55 55),(R Z5149 u78 78),(R (R u23 Z1174 23) u55 55),(R (R u23 Z1174 23) u55 55)⟩,⟨Z1984,Z6450,Z1984,Z1984⟩,⟨Z2779,(R Z7327 u16 16),Z2779,Z2779⟩⟩,⟨⟨(R Z510 u78 78),Z4450,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1362,Z5448,Z1362,Z1362⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6760,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R (R u63 (R (R (R Z3235 u47 47) u55 55) u61 61) 63) u64 64),(R Z7498 u55 55),(R (R u63 (R (R (R Z3235 u47 47) u55 55) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3235 u47 47) u55 55) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3601,(R Z7805 u55 55),(R u65 Z65 65)⟩,⟨Z823,Z4833,Z823,Z823⟩,⟨Z1604,(R Z5966 u16 16),Z1604,Z1604⟩,⟨(R u45 Z2330 45),Z6976,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z262,Z3831,Z262,Z262⟩,⟨Z1095,Z5021,Z1095,Z1095⟩,⟨Z1864,(R Z6234 u16 16),Z1864,Z1864⟩,⟨(R u113 Z2554 113),(R (R Z7185 u16 16) u55 55),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z388,(R Z4148 u78 78),Z388,Z388⟩,⟨Z1255,Z5211,Z1255,Z1255⟩,⟨(R (R Z2020 u47 47) u55 55),Z6518,(R (R Z2020 u47 47) u55 55),(R (R Z2020 u47 47) u55 55)⟩,⟨(R u56 Z2859 56),(R (R Z7358 u16 16) u92 92),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z559,Z4520,Z559,Z559⟩,⟨(R Z1411 u92 92),Z5494,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2206,Z6811,Z2206,Z2206⟩,⟨Z3351,(R Z7585 u55 55),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3653,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z905 u20 20),Z4889,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u128 Z1661 128),Z6032,(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7037 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z296,Z3884,Z296,Z296⟩,⟨(R u30 Z1113 30),(R Z5068 u78 78),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R u45 Z1892 45),(R Z6286 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2626,Z7244,Z2626,Z2626⟩⟩,⟨⟨Z405,Z4201,Z405,Z405⟩,⟨Z1304,Z5250,Z1304,Z1304⟩,⟨(R u56 Z2052 56),Z6630,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u62 Z2963 62),(R Z7393 u16 16),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R Z614 u92 92),Z4572,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1505,Z5626,Z1505,Z1505⟩,⟨(R u107 Z2234 107),Z6870,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3413,(R Z7633 u92 92),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3495,(R Z7675 u55 55),(R u65 Z20 65)⟩,⟨(R (R Z746 u16 16) u47 47),(R Z4753 u78 78),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u62 (R u30 Z1534 30) 62),Z5712,(R u62 (R u30 Z1534 30) 62),(R u62 (R u30 Z1534 30) 62)⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z6920 u16 16),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩⟩,⟨⟨(R u84 Z179 84),Z3722,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1016 84),Z4932,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1773,Z6102,Z1773,Z1773⟩,⟨(R u113 Z2508 113),Z7111,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z348,Z4064,Z348,Z348⟩,⟨(R u23 Z1151 23),(R Z5129 u78 78),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1967,Z6402,Z1967,Z1967⟩,⟨(R u113 Z2719 113),(R Z7305 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z485,Z4340,Z485,Z485⟩,⟨Z1341,Z5293,Z1341,Z1341⟩,⟨Z2080,Z6723,Z2080,Z2080⟩,⟨(R u128 (R u124 Z3083 124) 128),Z7462,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3557,(R Z7746 u92 92),(R u1 Z37 1)⟩,⟨Z774,Z4779,Z774,Z774⟩,⟨(R u23 Z1583 23),Z5768,(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u109 Z2318 109),(R Z6943 u55 55),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u65 Z225 65),Z3771,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1042,Z4994,Z1042,Z1042⟩,⟨(R u107 Z1830 107),Z6174,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2526 49),Z7159,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z376,(R Z4130 u78 78),Z376,Z376⟩,⟨(R u23 Z1209 23),(R Z5157 u78 78),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z1988,Z6470,Z1988,Z1988⟩,⟨(R (R Z2784 u120 120) u126 126),(R (R Z7333 u16 16) u92 92),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R u43 Z519 43),Z4476,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1385,Z5456,Z1385,Z1385⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6773 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u128 (R (R (R Z3314 u120 120) u126 126) u127 127) 128),(R Z7543 u55 55),(R u128 (R (R (R Z3314 u120 120) u126 126) u127 127) 128),(R u128 (R (R (R Z3314 u120 120) u126 126) u127 127) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3614,(R Z7815 u55 55),(R u65 Z69 65)⟩,⟨(R Z827 u78 78),Z4843,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R Z1621 u127 127),Z5980,(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u45 Z2334 45),Z6980,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z270,Z3861,Z270,Z270⟩,⟨Z1099,Z5036,Z1099,Z1099⟩,⟨Z1875,(R Z6242 u16 16),Z1875,Z1875⟩,⟨(R u113 Z2558 113),Z7196,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z392,(R Z4156 u78 78),Z392,Z392⟩,⟨Z1278,Z5216,Z1278,Z1278⟩,⟨Z2028,(R Z6542 u92 92),Z2028,Z2028⟩,⟨(R (R u56 (R Z2865 u55 55) 56) u64 64),(R Z7373 u16 16),(R (R u56 (R Z2865 u55 55) 56) u64 64),(R (R u56 (R Z2865 u55 55) 56) u64 64)⟩⟩,⟨⟨(R Z587 u16 16),Z4530,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1419,Z5592,Z1419,Z1419⟩,⟨(R u43 Z2217 43),(R Z6815 u55 55),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z3359,(R Z7609 u55 55),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3675,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z920 84),(R Z4909 u78 78),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6042,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z7053 u16 16),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩⟩,⟨⟨Z300,Z3976,Z300,Z300⟩,⟨Z1124,(R Z5092 u78 78),Z1124,Z1124⟩,⟨(R u109 Z1924 109),Z6304,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z7269 u55 55),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z437 65),Z4206,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u30 Z1308 30),Z5258,(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2056,Z6654,Z2056,Z2056⟩,⟨Z2982,Z7418,Z2982,Z2982⟩⟩,⟨⟨Z618,Z4652,Z618,Z618⟩,⟨Z1510,Z5655,Z1510,Z1510⟩,⟨(R u107 Z2238 107),(R Z6875 u55 55),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3433,(R Z7646 u92 92),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3503,Z7680,(R u65 Z24 65)⟩,⟨(R Z750 u47 47),(R Z4758 u78 78),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u62 (R u30 Z1538 30) 62),Z5725,(R u62 (R u30 Z1538 30) 62),(R u62 (R u30 Z1538 30) 62)⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z6926 u16 16),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩⟩,⟨⟨(R u84 Z184 84),Z3739,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1022 84),Z4956,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1779,Z6116,Z1779,Z1779⟩,⟨(R u113 Z2512 113),Z7116,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z352 u87 87),Z4073,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u23 Z1159 23),(R Z5133 u78 78),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1973,Z6418,Z1973,Z1973⟩,⟨Z2731,(R Z7316 u16 16),Z2731,Z2731⟩⟩,⟨⟨Z499,Z4422,Z499,Z499⟩,⟨(R (R Z1354 u92 92) u94 94),Z5433,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨Z2088,Z6736,Z2088,Z2088⟩,⟨(R u124 (R Z3102 u92 92) 124),Z7469,(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3579,(R Z7757 u92 92),(R u1 Z41 1)⟩,⟨Z809,Z4803,Z809,Z809⟩,⟨(R u63 (R u23 Z1587 23) 63),Z5790,(R u63 (R u23 Z1587 23) 63),(R u63 (R u23 Z1587 23) 63)⟩,⟨(R u109 Z2322 109),Z6963,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3794,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1077,Z5003,Z1077,Z1077⟩,⟨Z1849,Z6190,Z1849,Z1849⟩,⟨(R u49 Z2530 49),(R Z7167 u55 55),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z380,(R Z4140 u78 78),Z380,Z380⟩,⟨(R u56 Z1217 56),(R Z5165 u78 78),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1992,Z6478,Z1992,Z1992⟩,⟨(R (R (R Z2835 u87 87) u120 120) u127 127),(R Z7339 u16 16),(R (R (R Z2835 u87 87) u120 120) u127 127),(R (R (R Z2835 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R u107 Z545 107),Z4486,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1399,Z5465,Z1399,Z1399⟩,⟨Z2177,Z6780,Z2177,Z2177⟩,⟨Z3320,(R Z7558 u55 55),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z88,Z3620,Z7833,Z88⟩,⟨(R u49 (R u1 Z849 1) 49),Z4853,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1625,Z6002,Z1625,Z1625⟩,⟨(R u45 Z2338 45),Z7016,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z277,Z3874,Z277,Z277⟩,⟨(R u30 Z1104 30),(R Z5060 u78 78),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z1882,(R Z6264 u16 16),Z1882,Z1882⟩,⟨(R u113 Z2602 113),Z7223,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z396,(R Z4166 u78 78),Z396,Z396⟩,⟨Z1284,Z5237,Z1284,Z1284⟩,⟨Z2038,(R Z6562 u92 92),Z2038,Z2038⟩,⟨(R Z2916 u61 61),(R (R Z7380 u16 16) u55 55),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z592,Z4553,Z592,Z592⟩,⟨(R Z1436 u60 60),Z5602,(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R (R u43 Z2225 43) u47 47),Z6825,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨Z3378,Z7618,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z150,Z3683,Z150,Z150⟩,⟨(R u84 Z924 84),(R Z4913 u78 78),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6050,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u128 Z2477 128),(R Z7063 u16 16),(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨(R u23 Z310 23),Z3998,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1131,(R Z5096 u78 78),Z1131,Z1131⟩,⟨(R u109 Z1936 109),Z6326,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u124 Z2668 124),(R Z7284 u55 55),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z455,Z4214,Z455,Z455⟩,⟨(R u30 Z1312 30),Z5262,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u56 Z2061 56),(R Z6664 u55 55),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨Z2992,Z7427,Z2992,Z2992⟩⟩,⟨⟨(R u45 Z633 45),(R Z4733 u78 78),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R Z1516 u94 94),Z5664,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨Z2242,Z6893,Z2242,Z2242⟩,⟨Z3454,Z7660,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3521,(R Z7689 u92 92),(R u65 Z28 65)⟩,⟨Z755,(R Z4762 u78 78),Z755,Z755⟩,⟨(R u23 Z1574 23),Z5738,(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u45 Z2308 45),(R Z6930 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z189,Z3760,Z189,Z189⟩,⟨(R u84 Z1031 84),Z4980,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1784,Z6126,Z1784,Z1784⟩,⟨(R u113 Z2516 113),(R (R Z7134 u55 55) u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z357,Z4082,Z357,Z357⟩,⟨(R (R u23 Z1170 23) u55 55),(R Z5141 u78 78),(R (R u23 Z1170 23) u55 55),(R (R u23 Z1170 23) u55 55)⟩,⟨Z1980,Z6434,Z1980,Z1980⟩,⟨(R u62 (R u56 Z2748 56) 62),(R (R Z7322 u16 16) u92 92),(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨(R Z506 u78 78),Z4427,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1358 u94 94),Z5443,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R Z2099 u120 120),(R Z6745 u55 55),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u62 (R u30 Z3176 30) 62),Z7477,(R u62 (R u30 Z3176 30) 62),(R u62 (R u30 Z3176 30) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3585,(R Z7764 u92 92),(R u1 Z45 1)⟩,⟨Z813,Z4827,Z813,Z813⟩,⟨(R u63 Z1591 63),Z5823,(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R u109 Z2326 109),(R Z6968 u55 55),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z244,Z3826,Z244,Z244⟩,⟨(R Z1090 u87 87),Z5012,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1858,Z6214,Z1858,Z1858⟩,⟨(R u113 Z2550 113),(R (R Z7178 u16 16) u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z384,(R Z4144 u78 78),Z384,Z384⟩,⟨Z1241,(R Z5173 u78 78),Z1241,Z1241⟩,⟨Z1996,Z6486,Z1996,Z1996⟩,⟨(R (R Z2839 u87 87) u127 127),(R Z7349 u16 16),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R u107 Z554 107),Z4492,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1407 u92 92),Z5476,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2202,Z6789,Z2202,Z2202⟩,⟨Z3325,Z7573,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3637,Z7838,(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4861,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u30 Z1636 30),Z6014,(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u109 Z2360 109),(R Z7024 u55 55),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z289,Z3880,Z289,Z289⟩,⟨(R u30 Z1109 30),(R Z5064 u78 78),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z1887,(R Z6278 u16 16),Z1887,Z1887⟩,⟨(R u113 Z2612 113),Z7234,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z401,(R Z4171 u78 78),Z401,Z401⟩,⟨Z1293,Z5242,Z1293,Z1293⟩,⟨Z2046,Z6614,Z2046,Z2046⟩,⟨Z2942,(R Z7386 u16 16),Z2942,Z2942⟩⟩,⟨⟨Z604,Z4558,Z604,Z604⟩,⟨(R u30 Z1468 30),Z5610,(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u107 Z2229 107),Z6857,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3395,Z7623,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3707,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z936,Z4922,Z936,Z936⟩,⟨Z1754,Z6058,Z1754,Z1754⟩,⟨Z2483,Z7078,Z2483,Z2483⟩⟩,⟨⟨Z328,Z4007,Z328,Z328⟩,⟨Z1140,(R Z5117 u78 78),Z1140,Z1140⟩,⟨Z1950,(R Z6338 u55 55),Z1950,Z1950⟩,⟨Z2681,(R Z7294 u16 16),Z2681,Z2681⟩⟩,⟨⟨Z471,Z4228,Z471,Z471⟩,⟨(R u30 Z1318 30),Z5270,(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R u56 Z2065 56),(R Z6680 u55 55),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u63 (R u43 Z3016 43) 63),(R Z7431 u55 55),(R u63 (R u43 Z3016 43) 63),(R u63 (R u43 Z3016 43) 63)⟩⟩,⟨⟨(R u109 Z660 109),Z4739,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u30 Z1521 30),Z5672,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u43 Z2247 43),Z6904,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3463,(R Z7664 u55 55),Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3489,(R Z7670 u55 55),(R u1 Z12 1)⟩,⟨(R u30 Z688 30),Z4745,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u62 (R u30 Z1528 30) 62),Z5709,(R u62 (R u30 Z1528 30) 62),(R u62 (R u30 Z1528 30) 62)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z6917 u16 16),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩⟩,⟨⟨Z176,Z3715,Z176,Z176⟩,⟨(R u84 Z972 84),Z4928,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1770,(R Z6090 u55 55),Z1770,Z1770⟩,⟨(R u49 Z2505 49),(R Z7104 u55 55),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z341,(R Z4050 u78 78),Z341,Z341⟩,⟨(R Z1147 u94 94),(R Z5122 u78 78),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1964,Z6382,Z1964,Z1964⟩,⟨(R u113 Z2713 113),(R Z7302 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z480,Z4330,Z480,Z480⟩,⟨(R u30 Z1324 30),Z5286,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2076,Z6713,Z2076,Z2076⟩,⟨(R u107 Z3041 107),(R Z7449 u92 92),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3543,(R Z7727 u55 55),(R u65 Z34 65)⟩,⟨Z767,Z4773,Z767,Z767⟩,⟨(R u23 Z1580 23),Z5761,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u109 Z2315 109),Z6940,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3765,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R u84 Z1039 84) u92 92),Z4991,(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨(R u107 Z1819 107),(R Z6158 u55 55),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2522,Z7152,Z2522,Z2522⟩⟩,⟨⟨Z366,Z4100,Z366,Z366⟩,⟨Z1201,(R Z5150 u78 78),Z1201,Z1201⟩,⟨Z1985,(R Z6454 u92 92),Z1985,Z1985⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z7328 u16 16),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R Z511 u78 78),Z4452,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1365,Z5449,Z1365,Z1365⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6766 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R u63 (R (R Z3236 u47 47) u55 55) 63) u64 64),(R Z7509 u55 55),(R (R u63 (R (R Z3236 u47 47) u55 55) 63) u64 64),(R (R u63 (R (R Z3236 u47 47) u55 55) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3602,Z7806,(R u65 Z66 65)⟩,⟨(R Z824 u78 78),Z4838,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1610,Z5974,Z1610,Z1610⟩,⟨(R u45 Z2331 45),Z6977,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z263,Z3832,Z263,Z263⟩,⟨Z1096,Z5022,Z1096,Z1096⟩,⟨Z1866,(R Z6236 u16 16),Z1866,Z1866⟩,⟨(R u113 Z2555 113),(R Z7186 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z389,(R Z4150 u78 78),Z389,Z389⟩,⟨Z1258,Z5212,Z1258,Z1258⟩,⟨(R (R Z2021 u47 47) u55 55),(R Z6522 u55 55),(R (R Z2021 u47 47) u55 55),(R (R Z2021 u47 47) u55 55)⟩,⟨(R (R u56 (R Z2861 u55 55) 56) u64 64),(R (R (R Z7359 u16 16) u55 55) u92 92),(R (R u56 (R Z2861 u55 55) 56) u64 64),(R (R u56 (R Z2861 u55 55) 56) u64 64)⟩⟩,⟨⟨Z565,Z4524,Z565,Z565⟩,⟨Z1412,Z5587,Z1412,Z1412⟩,⟨(R u43 Z2212 43),Z6812,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3352,(R (R Z7594 u55 55) u92 92),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3654,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z906 u20 20),(R Z4904 u78 78),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u128 Z1671 128),Z6034,(R u128 Z1671 128),(R u128 Z1671 128)⟩,⟨Z2435,Z7040,Z2435,Z2435⟩⟩,⟨⟨(R Z297 u78 78),Z3885,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1114,(R Z5089 u78 78),Z1114,Z1114⟩,⟨(R u45 Z1904 45),Z6298,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2628,(R Z7251 u92 92),Z2628,Z2628⟩⟩,⟨⟨Z406,Z4203,Z406,Z406⟩,⟨Z1305,Z5251,Z1305,Z1305⟩,⟨Z2053,Z6638,Z2053,Z2053⟩,⟨(R u62 Z2965 62),(R (R Z7395 u16 16) u55 55),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R Z615 u92 92),Z4596,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1506,Z5638,Z1506,Z1506⟩,⟨(R u107 Z2235 107),(R Z6871 u55 55),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3417,Z7635,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3496,Z7676,(R u65 Z21 65)⟩,⟨(R (R Z747 u16 16) u47 47),(R Z4755 u78 78),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u62 (R u30 Z1535 30) 62),Z5717,(R u62 (R u30 Z1535 30) 62),(R u62 (R u30 Z1535 30) 62)⟩,⟨(R u107 Z2275 107),(R (R Z6922 u16 16) u92 92),(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z180,Z3733,Z180,Z180⟩,⟨(R u84 Z1018 84),Z4953,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1774,(R Z6106 u16 16),Z1774,Z1774⟩,⟨(R u113 Z2509 113),Z7112,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z349 u87 87),Z4069,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u23 Z1153 23),(R Z5130 u78 78),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1969,Z6404,Z1969,Z1969⟩,⟨(R u113 Z2720 113),(R Z7307 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z488,Z4350,Z488,Z488⟩,⟨Z1342,Z5298,Z1342,Z1342⟩,⟨Z2082,Z6725,Z2082,Z2082⟩,⟨(R u128 (R u124 Z3089 124) 128),Z7464,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3559,(R Z7754 u92 92),(R u1 Z38 1)⟩,⟨Z775,Z4800,Z775,Z775⟩,⟨Z1584,Z5769,Z1584,Z1584⟩,⟨(R u109 Z2319 109),Z6955,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3773,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u23 Z1044 23),Z4996,(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1833,Z6178,Z1833,Z1833⟩,⟨(R u49 Z2527 49),(R Z7160 u55 55),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4131 u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u56 (R u23 Z1210 23) 56),(R Z5158 u78 78),(R u56 (R u23 Z1210 23) 56),(R u56 (R u23 Z1210 23) 56)⟩,⟨Z1989,Z6472,Z1989,Z1989⟩,⟨(R Z2785 u126 126),(R Z7335 u16 16),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u43 Z522 43),Z4477,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1386,Z5458,Z1386,Z1386⟩,⟨Z2155,(R Z6775 u16 16),Z2155,Z2155⟩,⟨Z3317,Z7553,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3616,Z7819,(R u65 Z70 65)⟩,⟨(R Z829 u78 78),Z4844,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R (R Z1622 u87 87) u127 127),Z5982,(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6988,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨Z272,Z3866,Z272,Z272⟩,⟨(R u30 Z1100 30),Z5037,(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z1876,(R Z6244 u16 16),Z1876,Z1876⟩,⟨Z2574,Z7198,Z2574,Z2574⟩⟩,⟨⟨Z393,(R Z4158 u78 78),Z393,Z393⟩,⟨Z1279,Z5217,Z1279,Z1279⟩,⟨Z2029,(R Z6550 u92 92),Z2029,Z2029⟩,⟨(R (R u56 Z2866 56) u64 64),(R (R Z7374 u16 16) u55 55),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R Z588 u16 16),Z4531,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1425,Z5593,Z1425,Z1425⟩,⟨(R u43 Z2222 43),Z6822,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3372,Z7612,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z139,Z3677,Z139,Z139⟩,⟨(R u84 Z921 84),(R Z4910 u78 78),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6044,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R Z7055 u16 16),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩⟩,⟨⟨(R u23 Z303 23),(R Z3978 u78 78),(R u23 Z303 23),(R u23 Z303 23)⟩,⟨Z1125,(R Z5093 u78 78),Z1125,Z1125⟩,⟨(R u109 Z1925 109),Z6306,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u124 Z2662 124),Z7278,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4208,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1309,Z5259,Z1309,Z1309⟩,⟨(R u56 Z2057 56),Z6658,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u124 Z2986 124),Z7419,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u45 Z622 45),Z4656,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1513 u94 94),Z5657,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2239 107),(R Z6878 u55 55),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3434,(R Z7647 u92 92),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3505,(R Z7682 u55 55),(R u65 Z25 65)⟩,⟨Z751,(R Z4759 u78 78),Z751,Z751⟩,⟨(R u62 (R u30 Z1539 30) 62),Z5726,(R u62 (R u30 Z1539 30) 62),(R u62 (R u30 Z1539 30) 62)⟩,⟨(R u45 Z2299 45),(R Z6927 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z185,Z3756,Z185,Z185⟩,⟨(R u84 Z1025 84),Z4960,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1780,Z6118,Z1780,Z1780⟩,⟨(R u113 Z2513 113),Z7122,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z353,Z4076,Z353,Z353⟩,⟨(R u23 Z1160 23),(R Z5138 u78 78),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1975,Z6422,Z1975,Z1975⟩,⟨Z2734,(R (R Z7317 u16 16) u55 55),Z2734,Z2734⟩⟩,⟨⟨Z500,Z4423,Z500,Z500⟩,⟨(R (R Z1355 u92 92) u94 94),Z5435,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨Z2090,Z6740,Z2090,Z2090⟩,⟨(R u109 Z3150 109),Z7474,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3581,(R Z7759 u92 92),(R u1 Z42 1)⟩,⟨Z810,Z4806,Z810,Z810⟩,⟨(R u63 Z1588 63),Z5791,(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R u109 Z2323 109),Z6964,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3800,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1078,Z5004,Z1078,Z1078⟩,⟨Z1850,(R Z6194 u92 92),Z1850,Z1850⟩,⟨(R u49 Z2531 49),(R Z7170 u55 55),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z381,(R Z4141 u78 78),Z381,Z381⟩,⟨(R u56 Z1221 56),(R Z5166 u78 78),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1993,Z6480,Z1993,Z1993⟩,⟨(R (R Z2836 u87 87) u120 120),(R (R Z7340 u16 16) u55 55),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R u107 Z547 107),Z4488,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1400,Z5466,Z1400,Z1400⟩,⟨Z2178,Z6786,Z2178,Z2178⟩,⟨Z3321,(R Z7561 u55 55),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3632,(R Z7834 u55 55),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4854,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u30 Z1626 30),Z6006,(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z7018,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨Z283,Z3875,Z283,Z283⟩,⟨Z1105,(R Z5061 u78 78),Z1105,Z1105⟩,⟨Z1884,(R Z6266 u16 16),Z1884,Z1884⟩,⟨(R u113 Z2603 113),Z7227,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z397,(R Z4168 u78 78),Z397,Z397⟩,⟨Z1286,Z5238,Z1286,Z1286⟩,⟨Z2041,Z6602,Z2041,Z2041⟩,⟨(R u113 Z2924 113),(R Z7383 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z593,Z4554,Z593,Z593⟩,⟨(R (R Z1439 u20 20) u60 60),Z5603,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u107 Z2226 107),(R Z6826 u55 55),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3380,Z7619,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z156,Z3684,Z156,Z156⟩,⟨Z926,(R Z4914 u78 78),Z926,Z926⟩,⟨Z1731,Z6052,Z1731,Z1731⟩,⟨(R u128 Z2478 128),(R Z7064 u16 16),(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨(R u23 Z317 23),Z4000,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨Z1133,(R Z5097 u78 78),Z1133,Z1133⟩,⟨Z1939,Z6330,Z1939,Z1939⟩,⟨(R u124 (R u84 Z2669 84) 124),Z7285,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z459,Z4216,Z459,Z459⟩,⟨(R u30 Z1313 30),Z5263,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2062,Z6666,Z2062,Z2062⟩,⟨(R Z2997 u126 126),Z7428,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u45 Z634 45),Z4734,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1517 u94 94),Z5665,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u43 Z2243 43),Z6895,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3455,Z7661,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3525,(R (R Z7694 u55 55) u92 92),(R u65 Z29 65)⟩,⟨Z756,(R Z4763 u78 78),Z756,Z756⟩,⟨(R u63 Z1576 63),Z5753,(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u45 Z2310 45),Z6933,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z194,Z3761,Z194,Z194⟩,⟨(R u84 Z1034 84),Z4981,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u43 Z1789 43),(R Z6130 u92 92),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2517 113),Z7146,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z359,Z4084,Z359,Z359⟩,⟨(R (R u23 Z1171 23) u55 55),(R Z5142 u78 78),(R (R u23 Z1171 23) u55 55),(R (R u23 Z1171 23) u55 55)⟩,⟨Z1981,(R Z6438 u55 55),Z1981,Z1981⟩,⟨(R u62 (R u56 Z2749 56) 62),(R Z7324 u16 16),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨(R Z507 u78 78),Z4430,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R Z1359 u92 92) u94 94),Z5444,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R Z2100 u120 120),(R Z6748 u16 16),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),Z7479,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3586,Z7797,(R u65 Z62 65)⟩,⟨Z820,Z4828,Z820,Z820⟩,⟨(R u63 (R u23 Z1592 23) 63),Z5954,(R u63 (R u23 Z1592 23) 63),(R u63 (R u23 Z1592 23) 63)⟩,⟨(R u109 Z2327 109),Z6969,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z247,Z3827,Z247,Z247⟩,⟨(R Z1091 u87 87),Z5013,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1859,Z6218,Z1859,Z1859⟩,⟨(R u113 Z2551 113),(R Z7181 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z385,(R Z4145 u78 78),Z385,Z385⟩,⟨(R u84 Z1244 84),(R Z5178 u78 78),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2000,Z6506,Z2000,Z2000⟩,⟨(R u56 Z2852 56),(R (R Z7350 u16 16) u55 55),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u107 Z556 107),Z4496,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1408 u92 92),Z5482,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2203,Z6800,Z2203,Z2203⟩,⟨Z3326,Z7574,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3639,(R Z7840 u55 55),(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4862,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z6018 u55 55),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R (R Z2381 u78 78) u126 126),(R Z7028 u55 55),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩⟩,⟨⟨Z292,Z3881,Z292,Z292⟩,⟨(R u30 Z1110 30),(R Z5065 u78 78),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z1888,(R Z6280 u16 16),Z1888,Z1888⟩,⟨(R u113 Z2613 113),(R Z7235 u55 55),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z402,(R Z4172 u78 78),Z402,Z402⟩,⟨Z1299,Z5247,Z1299,Z1299⟩,⟨Z2047,(R Z6618 u55 55),Z2047,Z2047⟩,⟨Z2946,(R Z7388 u16 16),Z2946,Z2946⟩⟩,⟨⟨Z609,Z4560,Z609,Z609⟩,⟨(R u30 Z1471 30),Z5611,(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u107 Z2230 107),Z6863,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3397,(R Z7624 u55 55),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3708,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u23 Z954 23),Z4924,(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z1755,(R Z6062 u92 92),Z1755,Z1755⟩,⟨(R u49 Z2490 49),(R Z7079 u55 55),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z330,Z4008,Z330,Z330⟩,⟨(R Z1142 u94 94),(R Z5118 u78 78),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1955,Z6350,Z1955,Z1955⟩,⟨(R u49 Z2688 49),(R Z7295 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z472,Z4232,Z472,Z472⟩,⟨(R u30 Z1319 30),Z5271,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R u56 Z2066 56),(R Z6690 u55 55),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u63 (R u43 Z3018 43) 63),(R Z7434 u92 92),(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩,⟨⟨(R u109 Z663 109),Z4740,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u62 (R u30 Z1523 30) 62),Z5681,(R u62 (R u30 Z1523 30) 62),(R u62 (R u30 Z1523 30) 62)⟩,⟨(R u43 Z2249 43),Z6905,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3464,Z7665,Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3491,Z7673,(R u1 Z18 1)⟩,⟨(R Z693 u16 16),Z4746,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u62 (R u30 Z1529 30) 62),Z5710,(R u62 (R u30 Z1529 30) 62),(R u62 (R u30 Z1529 30) 62)⟩,⟨(R u107 Z2272 107),(R Z6918 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨(R u84 Z177 84),Z3716,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z982,Z4929,Z982,Z982⟩,⟨Z1771,(R Z6092 u55 55),Z1771,Z1771⟩,⟨(R u113 Z2506 113),Z7105,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z344,(R Z4052 u78 78),Z344,Z344⟩,⟨(R u23 Z1149 23),(R Z5127 u78 78),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1965,Z6386,Z1965,Z1965⟩,⟨(R u113 Z2714 113),(R Z7303 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z483,Z4331,Z483,Z483⟩,⟨(R u30 Z1325 30),Z5287,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2077,(R Z6715 u16 16),Z2077,Z2077⟩,⟨(R u107 Z3045 107),(R (R Z7450 u55 55) u92 92),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨Z35,Z3553,(R Z7744 u92 92),Z35⟩,⟨Z772,Z4774,Z772,Z772⟩,⟨(R u63 (R u23 Z1581 23) 63),Z5762,(R u63 (R u23 Z1581 23) 63),(R u63 (R u23 Z1581 23) 63)⟩,⟨(R u109 Z2316 109),Z6941,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u1 Z207 1),Z3767,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R u84 Z1040 84) u92 92),Z4992,(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨(R u107 Z1827 107),(R Z6160 u55 55),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2523 49),(R Z7155 u55 55),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z369,Z4104,Z369,Z369⟩,⟨(R u23 Z1204 23),(R Z5151 u78 78),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z1986,Z6462,Z1986,Z1986⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z7329 u16 16) u55 55),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z512,Z4472,Z512,Z512⟩,⟨Z1371,Z5454,Z1371,Z1371⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6767 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u63 (R (R (R Z3237 u47 47) u55 55) u61 61) 63),(R Z7519 u55 55),(R u63 (R (R (R Z3237 u47 47) u55 55) u61 61) 63),(R u63 (R (R (R Z3237 u47 47) u55 55) u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3603,(R Z7809 u55 55),(R u65 Z67 65)⟩,⟨(R Z825 u78 78),Z4839,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R Z1619 u87 87),Z5976,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6978,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨Z267,Z3835,Z267,Z267⟩,⟨(R u30 Z1097 30),Z5024,(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z1870,(R Z6238 u16 16),Z1870,Z1870⟩,⟨(R u113 Z2556 113),Z7191,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z390,(R Z4152 u78 78),Z390,Z390⟩,⟨Z1275,Z5213,Z1275,Z1275⟩,⟨(R (R Z2022 u47 47) u55 55),Z6526,(R (R Z2022 u47 47) u55 55),(R (R Z2022 u47 47) u55 55)⟩,⟨(R (R u56 (R Z2862 u55 55) 56) u64 64),(R (R Z7360 u16 16) u92 92),(R (R u56 (R Z2862 u55 55) 56) u64 64),(R (R u56 (R Z2862 u55 55) 56) u64 64)⟩⟩,⟨⟨Z573,Z4528,Z573,Z573⟩,⟨Z1414,Z5588,Z1414,Z1414⟩,⟨(R u43 Z2213 43),Z6813,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3353,Z7606,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3671,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z907 u20 20),(R Z4906 u78 78),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R (R Z1672 u92 92) u94 94),(R Z6038 u16 16),(R (R Z1672 u92 92) u94 94),(R (R Z1672 u92 92) u94 94)⟩,⟨(R (R Z2456 u47 47) u64 64),Z7041,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩⟩,⟨⟨(R Z298 u78 78),Z3886,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u30 Z1115 30),(R Z5090 u78 78),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u45 Z1905 45),Z6300,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u56 Z2634 56),(R Z7253 u92 92),(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨(R u1 Z414 1),Z4204,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1306,Z5252,Z1306,Z1306⟩,⟨Z2054,(R Z6642 u55 55),Z2054,Z2054⟩,⟨(R u124 Z2975 124),Z7411,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z616 u92 92),Z4604,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1507,Z5653,Z1507,Z1507⟩,⟨(R u107 Z2236 107),Z6872,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3418,(R Z7640 u55 55),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3498,Z7678,(R u65 Z22 65)⟩,⟨(R (R Z748 u16 16) u47 47),(R Z4756 u78 78),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R u30 Z1536 30),Z5719,(R u30 Z1536 30),(R u30 Z1536 30)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z6924 u16 16),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩⟩,⟨⟨(R u84 Z181 84),Z3735,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1019 84),Z4954,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1775,(R Z6108 u16 16),Z1775,Z1775⟩,⟨(R u113 Z2510 113),Z7114,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z350 u87 87),Z4071,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u23 Z1154 23),(R Z5131 u78 78),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1970,Z6406,Z1970,Z1970⟩,⟨(R u113 Z2725 113),(R Z7308 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z489,Z4352,Z489,Z489⟩,⟨Z1343,Z5431,Z1343,Z1343⟩,⟨Z2084,(R Z6728 u55 55),Z2084,Z2084⟩,⟨(R u128 (R u124 Z3090 124) 128),(R Z7465 u55 55),(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3561,(R Z7755 u92 92),(R u1 Z39 1)⟩,⟨Z776,Z4801,Z776,Z776⟩,⟨(R u63 Z1585 63),Z5774,(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R u109 Z2320 109),(R Z6956 u55 55),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3774,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1067,Z4997,Z1067,Z1067⟩,⟨Z1837,Z6182,Z1837,Z1837⟩,⟨(R u49 Z2528 49),Z7161,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4132 u78 78),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u56 (R u23 Z1211 23) 56),(R Z5159 u78 78),(R u56 (R u23 Z1211 23) 56),(R u56 (R u23 Z1211 23) 56)⟩,⟨Z1990,Z6474,Z1990,Z1990⟩,⟨(R (R Z2786 u120 120) u126 126),(R Z7337 u16 16),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R u43 Z531 43),Z4480,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1397,Z5459,Z1397,Z1397⟩,⟨Z2175,(R (R Z6776 u16 16) u55 55),Z2175,Z2175⟩,⟨Z3318,(R Z7554 u55 55),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3617,(R Z7820 u55 55),(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4849,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1623 u87 87) u127 127),Z5986,(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u45 Z2336 45),Z7010,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z273,Z3868,Z273,Z273⟩,⟨Z1101,Z5042,Z1101,Z1101⟩,⟨Z1877,(R Z6246 u16 16),Z1877,Z1877⟩,⟨Z2575,Z7200,Z2575,Z2575⟩⟩,⟨⟨Z394,(R Z4160 u78 78),Z394,Z394⟩,⟨Z1281,Z5235,Z1281,Z1281⟩,⟨Z2032,(R Z6554 u92 92),Z2032,Z2032⟩,⟨Z2893,(R Z7377 u16 16),Z2893,Z2893⟩⟩,⟨⟨Z589,Z4532,Z589,Z589⟩,⟨(R Z1434 u20 20),Z5598,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u43 Z2223 43),Z6823,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3373,Z7613,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z141,Z3680,Z141,Z141⟩,⟨(R u84 Z922 84),(R Z4911 u78 78),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6046,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z7056 u16 16),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩⟩,⟨⟨(R u23 Z308 23),(R Z3980 u78 78),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1127,(R Z5094 u78 78),Z1127,Z1127⟩,⟨(R u109 Z1930 109),(R Z6310 u92 92),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u124 (R u84 Z2663 84) 124),Z7279,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4210,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1310,Z5260,Z1310,Z1310⟩,⟨Z2058,(R Z6661 u55 55),Z2058,Z2058⟩,⟨(R u124 Z2987 124),(R Z7420 u55 55),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u45 Z628 45),Z4674,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R Z1514 u94 94),Z5658,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2240 107),(R Z6885 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3451,(R Z7648 u92 92),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3506,Z7683,(R u65 Z26 65)⟩,⟨Z752,(R Z4760 u78 78),Z752,Z752⟩,⟨(R u30 Z1540 30),Z5727,(R u30 Z1540 30),(R u30 Z1540 30)⟩,⟨(R u45 Z2301 45),(R Z6928 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R u84 Z186 84),Z3758,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1027 84),Z4961,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1781,Z6120,Z1781,Z1781⟩,⟨(R u113 Z2514 113),(R Z7125 u55 55),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z354,Z4077,Z354,Z354⟩,⟨(R u23 Z1162 23),(R Z5139 u78 78),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1976,Z6426,Z1976,Z1976⟩,⟨(R u62 (R u56 Z2736 56) 62),(R Z7320 u16 16),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨Z501,Z4425,Z501,Z501⟩,⟨(R (R Z1356 u92 92) u94 94),Z5437,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨Z2093,Z6741,Z2093,Z2093⟩,⟨(R u109 Z3151 109),Z7475,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3582,(R (R Z7760 u55 55) u92 92),(R u1 Z43 1)⟩,⟨Z811,Z4808,Z811,Z811⟩,⟨(R u23 Z1589 23),Z5797,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u109 Z2324 109),Z6965,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3801,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1088,Z5006,Z1088,Z1088⟩,⟨Z1853,Z6206,Z1853,Z1853⟩,⟨(R u49 Z2532 49),(R Z7173 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z382,(R Z4142 u78 78),Z382,Z382⟩,⟨(R u84 Z1238 84),(R Z5167 u78 78),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1994,(R Z6482 u55 55),Z1994,Z1994⟩,⟨(R (R (R Z2837 u87 87) u120 120) u127 127),(R Z7345 u16 16),(R (R (R Z2837 u87 87) u120 120) u127 127),(R (R (R Z2837 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R u107 Z548 107),Z4489,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1403,Z5467,Z1403,Z1403⟩,⟨Z2195,Z6787,Z2195,Z2195⟩,⟨Z3322,Z7571,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3633,Z7835,(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4859,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u30 Z1627 30),Z6008,(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u109 Z2356 109),Z7022,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z285,Z3876,Z285,Z285⟩,⟨(R u30 Z1106 30),(R Z5062 u78 78),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z1885,(R Z6270 u16 16),Z1885,Z1885⟩,⟨(R u113 Z2604 113),(R Z7228 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z399,(R Z4169 u78 78),Z399,Z399⟩,⟨Z1287,Z5239,Z1287,Z1287⟩,⟨Z2043,Z6606,Z2043,Z2043⟩,⟨(R u113 Z2928 113),(R Z7384 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z596,Z4555,Z596,Z596⟩,⟨Z1466,Z5608,Z1466,Z1466⟩,⟨(R u107 Z2227 107),Z6833,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3392,(R Z7620 u55 55),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z159,Z3686,Z159,Z159⟩,⟨Z927,(R Z4915 u78 78),Z927,Z927⟩,⟨Z1742,Z6054,Z1742,Z1742⟩,⟨(R u128 Z2480 128),(R (R Z7065 u16 16) u55 55),(R u128 Z2480 128),(R u128 Z2480 128)⟩⟩,⟨⟨Z318,Z4004,Z318,Z318⟩,⟨Z1134,(R Z5115 u78 78),Z1134,Z1134⟩,⟨Z1943,Z6334,Z1943,Z1943⟩,⟨(R u84 Z2670 84),(R Z7287 u55 55),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z463,Z4220,Z463,Z463⟩,⟨(R u30 Z1314 30),Z5268,(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R u56 Z2063 56),Z6674,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨Z2999,Z7429,Z2999,Z2999⟩⟩,⟨⟨(R u109 Z657 109),Z4736,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1518,Z5666,Z1518,Z1518⟩,⟨(R u43 Z2244 43),(R Z6898 u55 55),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3460,Z7662,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3536,(R Z7695 u92 92),(R u65 Z30 65)⟩,⟨Z758,Z4769,Z758,Z758⟩,⟨(R u23 Z1577 23),Z5754,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),Z6934,(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩⟩,⟨⟨(R u1 Z195 1),Z3762,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R u84 Z1036 84) u92 92),Z4983,(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨(R u43 Z1801 43),Z6138,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2518 113),Z7148,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z360,Z4088,Z360,Z360⟩,⟨(R (R u23 Z1172 23) u55 55),(R Z5143 u78 78),(R (R u23 Z1172 23) u55 55),(R (R u23 Z1172 23) u55 55)⟩,⟨Z1982,(R Z6440 u55 55),Z1982,Z1982⟩,⟨(R u56 Z2750 56),(R Z7325 u16 16),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z508 u78 78),Z4432,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1360,Z5445,Z1360,Z1360⟩,⟨(R Z2101 u120 120),Z6757,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R (R u63 (R (R (R Z3232 u47 47) u55 55) u61 61) 63) u64 64),(R Z7480 u55 55),(R (R u63 (R (R (R Z3232 u47 47) u55 55) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3232 u47 47) u55 55) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3587,Z7803,(R u65 Z63 65)⟩,⟨Z821,Z4831,Z821,Z821⟩,⟨Z1599,Z5956,Z1599,Z1599⟩,⟨(R u109 Z2328 109),Z6974,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z249,Z3829,Z249,Z249⟩,⟨Z1093,Z5014,Z1093,Z1093⟩,⟨Z1862,(R Z6222 u55 55),Z1862,Z1862⟩,⟨(R u113 Z2552 113),(R Z7182 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z386,(R Z4146 u78 78),Z386,Z386⟩,⟨(R (R Z1251 u87 87) u120 120),Z5209,(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨(R (R Z2017 u47 47) u55 55),Z6510,(R (R Z2017 u47 47) u55 55),(R (R Z2017 u47 47) u55 55)⟩,⟨(R u56 Z2853 56),(R (R Z7354 u16 16) u92 92),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u107 Z557 107),Z4514,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1409 u92 92),Z5483,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2204,(R Z6803 u55 55),Z2204,Z2204⟩,⟨Z3328,(R Z7575 u55 55),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3641,(R Z7843 u55 55),(R u65 Z117 65)⟩,⟨Z883,Z4863,Z883,Z883⟩,⟨Z1659,(R Z6020 u55 55),Z1659,Z1659⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7031 u55 55),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R Z294 u78 78),Z3882,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1111,(R Z5066 u78 78),Z1111,Z1111⟩,⟨Z1889,(R (R Z6282 u16 16) u55 55),Z1889,Z1889⟩,⟨(R u113 Z2614 113),Z7236,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z403,Z4194,Z403,Z403⟩,⟨Z1301,Z5248,Z1301,Z1301⟩,⟨Z2048,(R Z6620 u55 55),Z2048,Z2048⟩,⟨(R u62 Z2952 62),(R (R Z7389 u16 16) u55 55),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R Z612 u92 92),Z4564,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1503,Z5612,Z1503,Z1503⟩,⟨(R u107 Z2232 107),Z6865,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3399,(R Z7627 u55 55),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z172,Z3710,Z172,Z172⟩,⟨(R Z960 u20 20),Z4925,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1756,Z6074,Z1756,Z1756⟩,⟨(R u49 Z2491 49),(R Z7092 u55 55),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z331,Z4010,Z331,Z331⟩,⟨(R Z1143 u94 94),(R Z5119 u78 78),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1956,Z6352,Z1956,Z1956⟩,⟨(R (R Z2705 u55 55) u61 61),(R (R Z7297 u16 16) u92 92),(R (R Z2705 u55 55) u61 61),(R (R Z2705 u55 55) u61 61)⟩⟩,⟨⟨Z475,Z4236,Z475,Z475⟩,⟨(R u30 Z1320 30),Z5277,(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2067,(R Z6692 u55 55),Z2067,Z2067⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7441 u55 55),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u109 Z664 109),Z4741,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u30 Z1525 30),Z5688,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u43 Z2251 43),Z6911,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3465,Z7667,Z3465,Z3465⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40104 ok40104)
