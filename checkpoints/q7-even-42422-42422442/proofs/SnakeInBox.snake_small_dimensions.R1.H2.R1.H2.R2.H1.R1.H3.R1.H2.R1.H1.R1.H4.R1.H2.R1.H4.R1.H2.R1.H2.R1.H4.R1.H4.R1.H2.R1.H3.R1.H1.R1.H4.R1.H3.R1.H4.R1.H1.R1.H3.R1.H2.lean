import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s32749 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3449251) (lf 1153055657642852412) (lf 57349)) (node (lf 1450033) (lf 1008918473160097832) (lf 1450033) (lf 1450033)) (node (lf 6510223437) (lf 122608297689108) (lf 6510223437) (lf 6510223437)) (node (lf 16040911055) (lf 140750105313300) (lf 16040911055) (lf 16040911055))) (node (node (lf 1417355) (lf 116561320181844) (lf 1417355) (lf 1417355)) (node (lf 4228358187) (lf 1008922876307046484) (lf 4228358187) (lf 4228358187)) (node (lf 14564368585) (lf 950362886877184042) (lf 14564368585) (lf 14564368585)) (node (lf 8523833459) (lf 1044936279357980728) (lf 8523833459) (lf 8523833459))) (node (node (lf 2080595987) (lf 116561319755860) (lf 2080595987) (lf 2080595987)) (node (lf 9445602264933595545776) (lf 7822338327135587500096) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8302034753247350751392) (lf 140752455188542) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3293455) (lf 1153025969217847332) (lf 3293455) (lf 3293455))) (node (node (lf 31338833174565) (lf 900806794946347038) (lf 31338833174565) (lf 31338833174565)) (node (lf 8560226109437932765320) (lf 9371954907919625748556) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1908841) (lf 1153025967338799112) (lf 1908841) (lf 1908841)) (node (lf 3342661) (lf 8781587021274110623786) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597579) (lf 3506559) (lf 1153049061109858372) (lf 1597579)) (node (lf 16443187379) (lf 123153356161064) (lf 16443187379) (lf 16443187379)) (node (lf 696403) (lf 122607895838776) (lf 696403) (lf 696403)) (node (lf 13577312604388730732592) (lf 936838893184614436) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 927828394254614662) (lf 1144021519950659638) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 12953559213) (lf 7527136373262611120182) (lf 12953559213) (lf 12953559213)) (node (lf 1810643) (lf 140751649718314) (lf 1810643) (lf 1810643)) (node (lf 141304224768189) (lf 936856485370658884) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 10551960965571011592206) (lf 138551552344184) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 117111747322053) (lf 9371900858127027437632) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892547) (lf 792708304429285384) (lf 1892547) (lf 1892547)) (node (lf 3522847) (lf 6936741474914936373286) (lf 3522847) (lf 3522847))) (node (node (lf 57728186064937) (lf 1008893185466564638) (lf 57728186064937) (lf 57728186064937)) (node (lf 59929625468997) (lf 1135023662652325972) (lf 59929625468997) (lf 59929625468997)) (node (lf 15638249672) (lf 801728704132038670) (lf 15638249672) (lf 15638249672)) (node (lf 3391829) (lf 8781505959779352690736) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1105927) (lf 1008913529518686238) (lf 1153055660864077932) (lf 1105927)) (node (lf 34638307581975) (lf 100067101835318) (lf 34638307581975) (lf 34638307581975)) (node (lf 974937) (lf 950352990869733412) (lf 974937) (lf 974937)) (node (lf 139104664576213) (lf 792727003643379754) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 945853788618670227) (lf 1144019869408149568) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 69823216672799) (lf 8265060179407863906358) (lf 69823216672799) (lf 69823216672799)) (node (lf 8389402717) (lf 1071979318672736304) (lf 8389402717) (lf 8389402717)) (node (lf 141304358985975) (lf 6272640672762163413028) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 123708011454623) (lf 900814494077878302) (lf 123708011454623) (lf 123708011454623)) (node (lf 13490512007) (lf 7822347338732888768584) (lf 13490512007) (lf 13490512007)) (node (lf 7315693605) (lf 6936714436824497684488) (lf 7315693605) (lf 7315693605)) (node (lf 3309867) (lf 1153025969352065062) (lf 3309867) (lf 3309867))) (node (node (lf 12685025453) (lf 11543642152) (lf 12685025453) (lf 12685025453)) (node (lf 8707854109071898132676) (lf 950352988990685192) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15772246187) (lf 7674728318260832927758) (lf 15772246187) (lf 15772246187)) (node (lf 3490145) (lf 8560145031993947045938) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4899282953) (lf 113262784528424) (lf 4899282953) (lf 4899282953)) (node (lf 9076653869361651925142) (lf 109962706419784) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728663) (lf 1004399485067329574) (lf 1728663) (lf 1728663)) (node (lf 8523800631) (lf 1062946279820984368) (lf 8523800631) (lf 8523800631))) (node (node (lf 12282224791) (lf 1008918479804039244) (lf 12282224791) (lf 12282224791)) (node (lf 35738222010417) (lf 1008906379606097974) (lf 35738222010417) (lf 35738222010417)) (node (lf 778319) (lf 1004410481660166204) (lf 778319) (lf 778319)) (node (lf 141304291885280) (lf 7010555471708161441828) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 10773348921001831055364) (lf 819742001653530654) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 128106595147973) (lf 1135017065582559304) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986815079) (lf 8560054936911655288840) (lf 7986815079) (lf 7986815079)) (node (lf 3195197) (lf 8707664936990316838954) (lf 3195197) (lf 3195197))) (node (node (lf 12819194023) (lf 927847081589604392) (lf 12819194023) (lf 12819194023)) (node (lf 8781650092016033906830) (lf 1004396184921784334) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1135037413930598604) (lf 1062939679260966932) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3342701) (lf 8707746011679214305340) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 155659) (lf 3219847) (lf 8781587032269226901566) (lf 155659)) (node (lf 7583834161) (lf 1144026463994478632) (lf 7583834161) (lf 7583834161)) (node (lf 7583965257) (lf 129757338238996) (lf 7583965257) (lf 7583965257)) (node (lf 62129856946257) (lf 1071964470836232212) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1679533) (lf 864791194952532022) (lf 1679533) (lf 1679533)) (node (lf 8254890027) (lf 1144030865128407124) (lf 8254890027) (lf 8254890027)) (node (lf 1777865) (lf 950367284923760682) (lf 1777865) (lf 1777865)) (node (lf 16980599027) (lf 855787294031331388) (lf 16980599027) (lf 16980599027))) (node (node (lf 1269907) (lf 123158389456992) (lf 1269907) (lf 1269907)) (node (lf 581699) (lf 9298077853035035983936) (lf 581699) (lf 581699)) (node (lf 876645) (lf 1071972723750453328) (lf 876645) (lf 876645)) (node (lf 3522833) (lf 8560226089090658467876) (lf 3522833) (lf 3522833))) (node (node (lf 26940786663433) (lf 8265060166213724373022) (lf 26940786663433) (lf 26940786663433)) (node (lf 1663051) (lf 1135019264605880396) (lf 1663051) (lf 1663051)) (node (lf 62129453998121) (lf 8781587002582412951560) (lf 62129453998121) (lf 62129453998121)) (node (lf 3457353) (lf 1153052357899960362) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1409359877) (lf 107212987236382) (lf 8707908152260916215888) (lf 1409359877)) (node (lf 16443220153) (lf 138546787516456) (lf 16443220153) (lf 16443220153)) (node (lf 1728659) (lf 122608298491966) (lf 1728659) (lf 1728659)) (node (lf 16846332147) (lf 1098968479770247204) (lf 16846332147) (lf 16846332147))) (node (node (lf 5436219401) (lf 918841539252813888) (lf 5436219401) (lf 5436219401)) (node (lf 16980091053) (lf 864791191529979958) (lf 16980091053) (lf 16980091053)) (node (lf 2056415) (lf 1004403883784994864) (lf 2056415) (lf 2056415)) (node (lf 9445872513900345131196) (lf 1062963872007028816) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 86441664369572064459407374) (lf 864777994169024542) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 117111478853765) (lf 9371954901322555981888) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925283) (lf 765699906710355976) (lf 1925283) (lf 1925283)) (node (lf 3260709) (lf 6789194543922755797030) (lf 3260709) (lf 3260709))) (node (node (lf 11611234443) (lf 86869472575518) (lf 11611234443) (lf 11611234443)) (node (lf 12249124504285802504266) (lf 1135030259722092640) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 7315742795) (lf 936836692953399310) (lf 7315742795) (lf 7315742795)) (node (lf 3408215) (lf 8707800048277673082928) (lf 3408215) (lf 3408215)))) (node (node (node (lf 2617434119) (lf 107212987891742) (lf 2617434119) (lf 2617434119)) (node (lf 101717107957927) (lf 918839888643194944) (lf 101717107957927) (lf 101717107957927)) (node (lf 778263) (lf 1004403882979688484) (lf 778263) (lf 778263)) (node (lf 16980549861) (lf 855777398426681386) (lf 16980549861) (lf 16980549861))) (node (node (lf 151738241949700) (lf 1008916274136809507) (lf 151738241949700) (lf 151738241949700)) (node (lf 12953575583) (lf 9371864823832450269238) (lf 12953575583) (lf 12953575583)) (node (lf 15101305045) (lf 1044957721042681906) (lf 15101305045) (lf 15101305045)) (node (lf 141304358953151) (lf 6936723459416915230756) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 15101075617) (lf 1008900885134966814) (lf 15101075617) (lf 15101075617)) (node (lf 57729259987013) (lf 9298086864632337252424) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906709733) (lf 8781388844198808289288) (lf 15906709733) (lf 15906709733)) (node (lf 3244337) (lf 1153035864956862502) (lf 3244337) (lf 3244337))) (node (node (lf 15906349229) (lf 864791188308672552) (lf 15906349229) (lf 15906349229)) (node (lf 100948774286038799349235726) (lf 1004407179635572744) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68727060930661) (lf 8781587005880947834894) (lf 68727060930661) (lf 68727060930661)) (node (lf 3309923) (lf 8707709980683172020280) (lf 3309923) (lf 3309923)))) (node (node (node (lf 109960357789828) (lf 123151745310760) (lf 109960357789828) (lf 109960357789828)) (node (lf 1515577) (lf 927853684967718988) (lf 1515577) (lf 1515577)) (node (lf 2023623) (lf 1004410480183771174) (lf 2023623) (lf 2023623)) (node (lf 17114783927) (lf 828760198708920370) (lf 17114783927) (lf 17114783927))) (node (node (lf 12416376969) (lf 112163273244748) (lf 12416376969) (lf 12416376969)) (node (lf 1441187619047669808) (lf 100063612108854) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1827023) (lf 1062972120223285308) (lf 1827023) (lf 1827023)) (node (lf 141304291655872) (lf 6936777502612443775012) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 1026915284114751620) (lf 7600923336363444011038) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119311039013061) (lf 9372081006510169096264) (lf 119311039013061) (lf 119311039013061)) (node (lf 7449927719) (lf 7674638242969750470664) (lf 7449927719) (lf 7449927719)) (node (lf 3375425) (lf 8560136020396645777450) (lf 3375425) (lf 3375425))) (node (node (lf 16040583339) (lf 105561169854504) (lf 16040583339) (lf 16040583339)) (node (lf 62127843434573) (lf 1004407180038225934) (lf 62127843434573) (lf 62127843434573)) (node (lf 9298226494919463764140) (lf 140748628738068) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3342703) (lf 8560226102284798001212) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1204357) (lf 3473789) (lf 1153049060707205182) (lf 1204357)) (node (lf 1466419) (lf 1135020364117164072) (lf 1466419) (lf 1466419)) (node (lf 123709085573321) (lf 122606687879206) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856716849) (lf 1071986461069115412) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2080497671) (lf 927848737836482614) (lf 2080497671) (lf 2080497671)) (node (lf 11585104751533024952346) (lf 1144037462198173792) (lf 11585104751533024952346) (lf 11585104751533024952346)) (node (lf 761883) (lf 1044951123436044330) (lf 761883) (lf 761883)) (node (lf 1144052860663513322) (lf 1062952876890751036) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 1319067) (lf 1144037463741677664) (lf 1319067) (lf 1319067)) (node (lf 1663171) (lf 927847083871420480) (lf 1663171) (lf 1663171)) (node (lf 106994141370981130044981282) (lf 140752455336016) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3277077) (lf 8707908128071660404772) (lf 3277077) (lf 3277077))) (node (node (lf 57727112241161) (lf 9371864810638310735902) (lf 57727112241161) (lf 57727112241161)) (node (lf 99740291179273090748661770) (lf 1008919573745631310) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 108807456308923179341512744) (lf 8781695088973470040072) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3391821) (lf 7010609521500759752752) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4630683653) (lf 878307491057238046) (lf 1153051260938453072) (lf 4630683653)) (node (lf 134153036562610) (lf 1144052852273938472) (lf 134153036562610) (lf 134153036562610)) (node (lf 102762974726248130400632900) (lf 127557510103144) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9224480056519836713138) (lf 801732003874881574) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1225023082331226120) (lf 1008911880586788928) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 4362592287) (lf 7600959378354602573878) (lf 4362592287) (lf 4362592287)) (node (lf 1728667) (lf 936845485086998576) (lf 1728667) (lf 1728667)) (node (lf 9445872510601273245884) (lf 1062977066146562152) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 8191210140627843104910) (lf 954849988058611742) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8412634141899923931268) (lf 1135012667536113728) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8929278100447367282850) (lf 846764700003172360) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211559) (lf 8560118003799113007142) (lf 3211559) (lf 3211559))) (node (node (lf 11879686315) (lf 1144001175227400222) (lf 11879686315) (lf 11879686315)) (node (lf 15906480331) (lf 9372081019704308629600) (lf 15906480331) (lf 15906480331)) (node (lf 16040960235) (lf 140748226936846) (lf 16040960235) (lf 16040960235)) (node (lf 3391835) (lf 8781695110963702595632) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13355786375) (lf 100066497314856) (lf 13355786375) (lf 13355786375)) (node (lf 135802505339063) (lf 105564659908672) (lf 135802505339063) (lf 135802505339063)) (node (lf 103367511432038938879508502) (lf 950373881590972452) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2023543) (lf 1071950180540858410) (lf 2023543) (lf 2023543))) (node (node (lf 3691241495) (lf 109964249923656) (lf 3691241495) (lf 3691241495)) (node (lf 17114325175) (lf 927841586850152502) (lf 17114325175) (lf 17114325175)) (node (lf 14832804045) (lf 1004407182856798264) (lf 14832804045) (lf 14832804045)) (node (lf 9445881521099733975230) (lf 8781397866791225835556) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 417827) (lf 1144008873956327454) (lf 417827) (lf 417827)) (node (lf 57730333745221) (lf 954873080219074632) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443613413) (lf 6789149491433807593480) (lf 16443613413) (lf 16443613413)) (node (lf 3359031) (lf 1153051258119880742) (lf 3359031) (lf 3359031))) (node (node (lf 11879669903) (lf 954863182198259752) (lf 11879669903) (lf 11879669903)) (node (lf 131405666967755) (lf 1004417075240370184) (lf 131405666967755) (lf 131405666967755)) (node (lf 13429788191944845590604) (lf 90170691190804) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3228009) (lf 8560226100085774745656) (lf 3228009) (lf 3228009)))) (node (node (node (lf 5033517067) (lf 13087211560) (lf 5033517067) (lf 5033517067)) (node (lf 66524816023593) (lf 112161729740876) (lf 66524816023593) (lf 66524816023593)) (node (lf 1777753) (lf 1062972118746890278) (lf 1777753) (lf 1777753)) (node (lf 13872496543863466164312) (lf 1044932980823097394) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14564139145) (lf 954876383787122766) (lf 14564139145) (lf 14564139145)) (node (lf 106115691389105) (lf 7527172407557188288576) (lf 106115691389105) (lf 106115691389105)) (node (lf 12986944728738600517712) (lf 140750105600060) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3227907) (lf 7231970443788607258660) (lf 3227907) (lf 3227907))) (node (node (lf 10847144904496058220550) (lf 864777997927317534) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 119310502109321) (lf 8265096220299510841420) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577798375) (lf 7674674271766769500168) (lf 16577798375) (lf 16577798375)) (node (lf 3506497) (lf 8560145027595900534826) (lf 3506497) (lf 3506497))) (node (node (lf 16040386703) (lf 927851479636181032) (lf 16040386703) (lf 16040386703)) (node (lf 5436465225) (lf 1062972117136277518) (lf 5436465225) (lf 5436465225)) (node (lf 13503584177088541573222) (lf 855780690384781332) (lf 13503584177088541573222) (lf 13503584177088541573222)) (node (lf 3482023) (lf 8707908141265799938108) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 8560226106682844512324) (lf 1204359)) (node (lf 16308920467) (lf 116556286296104) (lf 16308920467) (lf 16308920467)) (node (lf 114912791199944) (lf 122607358967856) (lf 114912791199944) (lf 114912791199944)) (node (lf 62129454063665) (lf 828752502127525924) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 13892706443) (lf 107214598438966) (lf 13892706443) (lf 13892706443)) (node (lf 173731159212093) (lf 138550008840312) (lf 173731159212093) (lf 173731159212093)) (node (lf 614427) (lf 1071972721200316458) (lf 614427) (lf 614427)) (node (lf 14020088513050675216444) (lf 882809991307231294) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 14832607393) (lf 138551552344176) (lf 14832607393) (lf 14832607393)) (node (lf 46734412128261) (lf 8265096213702441074752) (lf 46734412128261) (lf 46734412128261)) (node (lf 1876163) (lf 140753327874156) (lf 1876163) (lf 1876163)) (node (lf 3408159) (lf 9003074047650059616292) (lf 3408159) (lf 3408159))) (node (node (lf 31338833158153) (lf 8265096195010743402526) (lf 31338833158153) (lf 31338833158153)) (node (lf 8634004080183119200394) (lf 1008922872280514644) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 128108541542600) (lf 882783596853755918) (lf 128108541542600) (lf 128108541542600)) (node (lf 3440975) (lf 7231979457584931782704) (lf 3440975) (lf 3440975)))) (node (node (node (lf 13221568645) (lf 927848736225869854) (lf 9003083092232709718120) (lf 13221568645)) (node (lf 34638441930803) (lf 927841590339813430) (lf 34638441930803) (lf 34638441930803)) (node (lf 1098999269854716114) (lf 134155385176180) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 13724936103172250681444) (lf 1044926383753330726) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1812111379) (lf 105564055994432) (lf 1812111379) (lf 1812111379)) (node (lf 69823350956063) (lf 900819989085880374) (lf 69823350956063) (lf 69823350956063)) (node (lf 9224371956932425629850) (lf 1062946276331118640) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14093884496544902398014) (lf 1099008062188847212) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12953329823) (lf 1134993975837786142) (lf 12953329823) (lf 12953329823)) (node (lf 5302198343) (lf 7822338331533634011208) (lf 5302198343) (lf 5302198343)) (node (lf 7047258181) (lf 6125057697579801018376) (lf 7047258181) (lf 7047258181)) (node (lf 3162411) (lf 8707709970787567370278) (lf 3162411) (lf 3162411))) (node (node (lf 12684992683) (lf 112161729380392) (lf 12684992683) (lf 12684992683)) (node (lf 15906513101) (lf 1004380791356112904) (lf 15906513101) (lf 15906513101)) (node (lf 16846282987) (lf 8707709957593427836942) (lf 16846282987) (lf 16846282987)) (node (lf 3375457) (lf 1153052358302613552) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11208417415) (lf 109962102112296) (lf 11208417415) (lf 11208417415)) (node (lf 135802505322675) (lf 918844286689706056) (lf 135802505322675) (lf 135802505322675)) (node (lf 2023641) (lf 1071979317867429924) (lf 2023641) (lf 2023641)) (node (lf 8121147447) (lf 855780696961564720) (lf 8121147447) (lf 8121147447))) (node (node (lf 1499287) (lf 1144024269602144328) (lf 1499287) (lf 1499287)) (node (lf 1581121) (lf 954863184077553718) (lf 1581121) (lf 1581121)) (node (lf 1810637) (lf 1071979319209607224) (lf 1810637) (lf 1810637)) (node (lf 141304359002337) (lf 7674611236765148987428) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1466531) (lf 7600878300367170224158) (lf 1466531) (lf 1466531)) (node (lf 99135164195684672269221896) (lf 1008916275747618888) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443547813) (lf 8560036922513145774088) (lf 16443547813) (lf 16443547813)) (node (lf 3178809) (lf 8560081977201117233194) (lf 3178809) (lf 3178809))) (node (node (lf 16040468647) (lf 1135007169977434152) (lf 16040468647) (lf 16040468647)) (node (lf 8781650092566125297862) (lf 122606285078542) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104127590605) (lf 104464342564884) (lf 139104127590605) (lf 139104127590605)) (node (lf 3178861) (lf 8560145037491505184828) (lf 3178861) (lf 3178861)))) (node (node (node (lf 1663115) (lf 139651063988264) (lf 1663115) (lf 1663115)) (node (lf 1515703) (lf 113261241303118) (lf 1515703) (lf 1515703)) (node (lf 6510288969) (lf 1004399485335765034) (lf 6510288969) (lf 6510288969)) (node (lf 13872496542763149099064) (lf 846777895753318456) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 118759605059720) (lf 1135020368882270286) (lf 118759605059720) (lf 118759605059720)) (node (lf 141300197728433) (lf 900825486107148352) (lf 141300197728433) (lf 141300197728433)) (node (lf 1585320401457315920) (lf 1044957721847988286) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3326211) (lf 9002857874867945439268) (lf 3326211) (lf 3326211))) (node (node (lf 15503646887) (lf 7600959365160463040542) (lf 15503646887) (lf 15503646887)) (node (lf 128107132035209) (lf 9371900864724097204300) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040911015) (lf 8707709954294892953608) (lf 16040911015) (lf 16040911015)) (node (lf 3195205) (lf 8707746001783609655338) (lf 3195205) (lf 3195205))) (node (node (lf 1071953479747289230) (lf 1135017065582231592) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 53331750395977) (lf 116009885581332) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114718443) (lf 140749299908628) (lf 17114718443) (lf 17114718443)) (node (lf 3252619) (lf 8781713131959281877052) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 90117) (lf 3506553) (lf 8560172060188781084734) (lf 90117)) (node (lf 4362477609) (lf 112157702848552) (lf 4362477609) (lf 4362477609)) (node (lf 7583965261) (lf 122608700391444) (lf 7583965261) (lf 7583965261)) (node (lf 17114718415) (lf 936853181466918932) (lf 17114718415) (lf 17114718415))) (node (node (lf 1679499) (lf 123156846370912) (lf 1679499) (lf 1679499)) (node (lf 4228358171) (lf 116559776186452) (lf 4228358171) (lf 4228358171)) (node (lf 1777877) (lf 1004406082405629994) (lf 1777877) (lf 1777877)) (node (lf 1040507) (lf 1062950677867495480) (lf 1040507) (lf 1040507))) (node (node (lf 2080595979) (lf 1135023667417153620) (lf 2080595979) (lf 2080595979)) (node (lf 9445602264933595545760) (lf 8265060184905422045248) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9445746397716005191840) (lf 950373883738456132) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3375377) (lf 7674728330355460833316) (lf 3375377) (lf 3375377))) (node (node (lf 22542605918217) (lf 9298059819944828796958) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560262138234951729288) (lf 112158240014412) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129454227497) (lf 7674728314962298044424) (lf 62129454227497) (lf 62129454227497)) (node (lf 3211591) (lf 1153035865225297962) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597587) (lf 3539327) (lf 8781713136357328388164) (lf 1597587)) (node (lf 12685041829) (lf 1135030259721961512) (lf 12685041829) (lf 12685041829)) (node (lf 1745107) (lf 116011094507580) (lf 1745107) (lf 1745107)) (node (lf 1990771) (lf 1044925284241702948) (lf 1990771) (lf 1990771))) (node (node (lf 3288457225) (lf 900827140743299136) (lf 3288457225) (lf 3288457225)) (node (lf 139101174472877) (lf 7600923349557583544374) (lf 139101174472877) (lf 139101174472877)) (node (lf 1810635) (lf 140752455024682) (lf 1810635) (lf 1810635)) (node (lf 141304224719085) (lf 1044942876427747396) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10551960982613777399830) (lf 139651063988344) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 125907840344261) (lf 1008911877164236864) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892515) (lf 936823494652624904) (lf 1892515) (lf 1892515)) (node (lf 3178789) (lf 7010528451209908797478) (lf 3178789) (lf 3178789))) (node (node (lf 57727649128457) (lf 1008893186003435550) (lf 57727649128457) (lf 57727649128457)) (node (lf 100344827939109294114947140) (lf 1144030862041284692) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638233288) (lf 828750301896310798) (lf 15638233288) (lf 15638233288)) (node (lf 3473749) (lf 1153025970023153712) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1006706695) (lf 89620801781790) (lf 1153055660998295662) (lf 1006706695)) (node (lf 93696104730989123407855638) (lf 1135007173199233078) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 729111) (lf 1004396186398179364) (lf 729111) (lf 729111)) (node (lf 16980549875) (lf 801734202898137130) (lf 16980549875) (lf 16980549875))) (node (node (lf 151734014066692) (lf 1144021520621748288) (lf 151734014066692) (lf 151734014066692)) (node (lf 12953575607) (lf 918834387058524214) (lf 12953575607) (lf 12953575607)) (node (lf 6241820749) (lf 1099000916437008432) (lf 6241820749) (lf 6241820749)) (node (lf 141304358985967) (lf 6494001601647080685604) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 1581217) (lf 918828892587393054) (lf 1581217) (lf 1581217)) (node (lf 15503843527) (lf 8265069196502723313736) (lf 15503843527) (lf 15503843527)) (node (lf 7852564549) (lf 7010501413119470108680) (lf 7852564549) (lf 7852564549)) (node (lf 3326251) (lf 8560226090190170095654) (lf 3326251) (lf 3326251))) (node (node (lf 15906250925) (lf 11543707688) (lf 15906250925) (lf 15906250925)) (node (lf 1695823) (lf 1004396184519131144) (lf 1695823) (lf 1695823)) (node (lf 9224444023324234301610) (lf 8707745986390446866446) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3514795) (lf 8707718984583891894322) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9740205152082650513412) (lf 116559171977256) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 9076626847213796245654) (lf 109962706485320) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827015) (lf 1004403883113906214) (lf 1827015) (lf 1827015)) (node (lf 17114783987) (lf 1071953479075741744) (lf 17114783987) (lf 17114783987))) (node (node (lf 12282159239) (lf 112161125695564) (lf 12282159239) (lf 12282159239)) (node (lf 11806208975238779568176) (lf 1008906380142968886) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1040479) (lf 1004417078730031164) (lf 1040479) (lf 1040479)) (node (lf 141304291885248) (lf 7674638258362913259556) (lf 141304291885248) (lf 141304291885248))) (node (node (lf 1315106069256880132) (lf 9371765731446508404766) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 110514274869385) (lf 1144024264971518024) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047274567) (lf 1153014972222357512) (lf 7047274567) (lf 7047274567)) (node (lf 3244349) (lf 1153019372550635562) (lf 3244349) (lf 3244349))) (node (node (lf 11476983951) (lf 954868679756480552) (lf 11476983951) (lf 11476983951)) (node (lf 1712209) (lf 1004399483456716814) (lf 1712209) (lf 1712209)) (node (lf 1135037413930598572) (lf 1071946878649925652) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3162479) (lf 8781532987974186729532) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 548875) (lf 3375485) (lf 1153035866567475262) (lf 548875)) (node (lf 1369155863667154984) (lf 954876376337989672) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 7584096337) (lf 17181696020) (lf 7584096337) (lf 7584096337)) (node (lf 62129856946225) (lf 140750642249748) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 112161729888388) (lf 878307492667850806) (lf 112161729888388) (lf 112161729888388)) (node (lf 4228276267) (lf 123156845953120) (lf 4228276267) (lf 4228276267)) (node (lf 761939) (lf 1004410480452206634) (lf 761939) (lf 761939)) (node (lf 16980599019) (lf 882808891795603516) (lf 16980599019) (lf 16980599019))) (node (node (lf 1269899) (lf 123156242038880) (lf 1269899) (lf 1269899)) (node (lf 614467) (lf 9371864829330008408128) (lf 614467) (lf 614467)) (node (lf 876647) (lf 1071979320820219984) (lf 876647) (lf 876647)) (node (lf 3178773) (lf 8707800041680603316260) (lf 3178773) (lf 3178773))) (node (node (lf 57727649128487) (lf 918821192918990878) (lf 57727649128487) (lf 57727649128487)) (node (lf 5302231115) (lf 1144026463994839116) (lf 5302231115) (lf 5302231115)) (node (lf 66527500509225) (lf 9002947931467330224136) (lf 66527500509225) (lf 66527500509225)) (node (lf 3490121) (lf 6936777509209513541680) (lf 3490121) (lf 3490121)))) (node (node (node (lf 2483101701) (lf 819744752982736926) (lf 8781695128555888640080) (lf 2483101701)) (node (lf 16443187365) (lf 139646433361960) (lf 16443187365) (lf 16443187365)) (node (lf 1744981) (lf 114359947386960) (lf 1744981) (lf 1744981)) (node (lf 16443662515) (lf 140748495519780) (lf 16443662515) (lf 16443662515))) (node (node (lf 149538950201352) (lf 927848738507571264) (lf 149538950201352) (lf 149538950201352)) (node (lf 2072765) (lf 864791192066850870) (lf 2072765) (lf 2072765)) (node (lf 1826971) (lf 1004406082808283184) (lf 1826971) (lf 1826971)) (node (lf 9445872513900345000124) (lf 1071971071261786192) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 105014166282383) (lf 900806791724859422) (lf 105014166282383) (lf 105014166282383)) (node (lf 117111747289221) (lf 105561170247744) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990851) (lf 792721504474628104) (lf 1990851) (lf 1990851)) (node (lf 3309861) (lf 8560081975002093977638) (lf 3309861) (lf 3309861))) (node (node (lf 15772000427) (lf 1134993975838375966) (lf 15772000427) (lf 15772000427)) (node (lf 12249124504285802504260) (lf 1144037459111051360) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 7315742763) (lf 1044923084010487822) (lf 7315742763) (lf 7315742763)) (node (lf 3424599) (lf 8781587024572645507120) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4765048839) (lf 1134996726899245086) (lf 4765048839) (lf 4765048839)) (node (lf 135802102669491) (lf 927847087897952320) (lf 135802102669491) (lf 135802102669491)) (node (lf 974919) (lf 1004406082002976804) (lf 974919) (lf 974919)) (node (lf 16980549845) (lf 936842191719497770) (lf 16980549845) (lf 16980549845))) (node (node (lf 1237015) (lf 1008916274136809539) (lf 1237015) (lf 1237015)) (node (lf 17114341567) (lf 7822347328837284118582) (lf 17114341567) (lf 17114341567)) (node (lf 15101305037) (lf 1071979318806954034) (lf 15101305037) (lf 15101305037)) (node (lf 141304358887615) (lf 7010510435711887654948) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 303139) (lf 94568604106782) (lf 303139) (lf 303139)) (node (lf 57729796874311) (lf 9371873840927309676616) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443580645) (lf 1153011673687425032) (lf 16443580645) (lf 16443580645)) (node (lf 3326257) (lf 8707908129171172032550) (lf 3326257) (lf 3326257))) (node (node (lf 8707709976289488486564) (lf 900819985864507432) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100949364644900102929465358) (lf 936823494854443016) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727060930637) (lf 1153035863346249742) (lf 68727060930637) (lf 68727060930637)) (node (lf 3342691) (lf 1153024871048380472) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1138699) (lf 123158389325864) (lf 1138699) (lf 1138699)) (node (lf 35737953558569) (lf 954875282731991116) (lf 35737953558569) (lf 35737953558569)) (node (lf 1630359) (lf 950373881725190182) (lf 1630359) (lf 1630359)) (node (lf 16577781943) (lf 846774597218435122) (lf 16577781943) (lf 16577781943))) (node (node (lf 12416458889) (lf 1135019269370642508) (lf 12416458889) (lf 12416458889)) (node (lf 1441187618913452080) (lf 1135007169977909302) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 2089183) (lf 1071979319478042684) (lf 2089183) (lf 2089183)) (node (lf 141304157438144) (lf 7010564478907416199204) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1368103) (lf 7822284265248361283614) (lf 1368103) (lf 1368103)) (node (lf 128107132035269) (lf 7822347340931912024140) (lf 128107132035269) (lf 128107132035269)) (node (lf 7986798631) (lf 8560081958509419560968) (lf 7986798631) (lf 7986798631)) (node (lf 3408193) (lf 8707709972986590625834) (lf 3408193) (lf 3408193))) (node (node (lf 16040419471) (lf 1135012667535654952) (lf 16040419471) (lf 16040419471)) (node (lf 5436465229) (lf 1004410478573158414) (lf 5436465229) (lf 5436465229)) (node (lf 1135037413527748780) (lf 882798990016725012) (lf 1135037413527748780) (lf 1135037413527748780)) (node (lf 3375473) (lf 8707800054874742849596) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1335429) (lf 3506557) (lf 8781713133058793504830) (lf 1335429)) (node (lf 11289920813158002606098) (lf 1144027563506122792) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 123709085556937) (lf 116009886548010) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129722695761) (lf 140753326931988) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5301854223) (lf 954870335600754742) (lf 5301854223) (lf 5301854223)) (node (lf 11585104751532353863706) (lf 11543707760) (lf 11585104751532353863706) (lf 11585104751532353863706)) (node (lf 1007699) (lf 1044957720505810986) (lf 1007699) (lf 1007699)) (node (lf 2072701) (lf 1071960076145508412) (lf 2072701) (lf 2072701))) (node (node (lf 1548443) (lf 10939727984) (lf 1548443) (lf 1548443)) (node (lf 1613893) (lf 927847084408291392) (lf 1613893) (lf 1613893)) (node (lf 1892581) (lf 1062977070374420584) (lf 1892581) (lf 1892581)) (node (lf 3293461) (lf 8781695104366632828964) (lf 3293461) (lf 3293461))) (node (node (lf 31339370061861) (lf 8265069173412979130398) (lf 31339370061861) (lf 31339370061861)) (node (lf 13893214411) (lf 1008919574282502222) (lf 13893214411) (lf 13893214411)) (node (lf 108807751456828358694338600) (lf 1153049057083326472) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3457357) (lf 7674692308155511570480) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4630814725) (lf 900827138461597726) (lf 1153052360450097232) (lf 4630814725)) (node (lf 134153036513444) (lf 864791195556511798) (lf 134153036513444) (lf 134153036513444)) (node (lf 102762974726248130400632852) (lf 127558315409512) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007157) (lf 828753601639153702) (lf 2007157) (lf 2007157))) (node (node (lf 149538950479880) (lf 1008913531800387648) (lf 149538950479880) (lf 149538950479880)) (node (lf 8523358271) (lf 7822320307239519846454) (lf 8523358271) (lf 8523358271)) (node (lf 2056395) (lf 950373882396278832) (lf 2056395) (lf 2056395)) (node (lf 2089087) (lf 1071984265401319528) (lf 2089087) (lf 2089087))) (node (node (lf 8191210140627843072142) (lf 1008893184392364062) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8412670170696942895236) (lf 1144019866925072448) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876069) (lf 936836692550746120) (lf 1876069) (lf 1876069)) (node (lf 3227943) (lf 7010609516003201613862) (lf 3227943) (lf 3227943))) (node (node (lf 130304007577771) (lf 100067101294632) (lf 130304007577771) (lf 130304007577771)) (node (lf 130306155323589) (lf 138546787582064) (lf 130306155323589) (lf 130306155323589)) (node (lf 16846266603) (lf 1153014972625010702) (lf 16846266603) (lf 16846266603)) (node (lf 3490139) (lf 1153049059767681072) (lf 3490139) (lf 3490139)))) (node (node (node (lf 10134610055) (lf 107214597963816) (lf 10134610055) (lf 10134610055)) (node (lf 101717107859607) (lf 105564659974208) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777875) (lf 1004417077119418404) (lf 1777875) (lf 1777875)) (node (lf 8121147507) (lf 801737501433020464) (lf 8121147507) (lf 8121147507))) (node (node (lf 1237139) (lf 109962102505544) (lf 1237139) (lf 1237139)) (node (lf 140200551833759) (lf 9298086854736732602422) (lf 140200551833759) (lf 140200551833759)) (node (lf 16980353237) (lf 1004410481391730744) (lf 16980353237) (lf 16980353237)) (node (lf 9445881521099197104318) (lf 1153012775078117412) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1351843) (lf 7084369466302363254814) (lf 1351843) (lf 1351843)) (node (lf 57729259970569) (lf 9298113886230101524552) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676933) (lf 6936723444023752441864) (lf 15906676933) (lf 15906676933)) (node (lf 3408183) (lf 6567833617236861780010) (lf 3408183) (lf 3408183))) (node (node (lf 16040468651) (lf 1008906378532012072) (lf 16040468651) (lf 16040468651)) (node (lf 131405666967751) (lf 1044957718224109576) (lf 131405666967751) (lf 131405666967751)) (node (lf 13429788193594314358860) (lf 96767761055764) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3260777) (lf 1153035866164822072) (lf 3260777) (lf 3260777)))) (node (node (node (lf 1171595) (lf 138549404860456) (lf 1171595) (lf 1171595)) (node (lf 1405158271937331240) (lf 1135019267827138636) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 6510288981) (lf 1071979318001647654) (lf 6510288981) (lf 6510288981)) (node (lf 13872496543863466164280) (lf 1062947379332612146) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 101165808402568) (lf 1008919579315667022) (lf 101165808402568) (lf 101165808402568)) (node (lf 141300197744825) (lf 7600959383852160712768) (lf 141300197744825) (lf 141300197744825)) (node (lf 12986944728738600517712) (lf 140752455172156) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3252619) (lf 7674692301558441803812) (lf 3252619) (lf 3252619))) (node (node (lf 88859811120682653817520134) (lf 9298023791147809767454) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128106595131529) (lf 954875278705459276) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257863) (lf 8560117987306438590472) (lf 15638257863) (lf 15638257863)) (node (lf 3522881) (lf 8707718980185845383210) (lf 3522881) (lf 3522881))) (node (node (lf 16040583311) (lf 954873077803057192) (lf 16040583311) (lf 16040583311)) (node (lf 62128917192783) (lf 1071979316391034894) (lf 62128917192783) (lf 62128917192783)) (node (lf 13503521126143666995278) (lf 882802288551657492) (lf 13503521126143666995278) (lf 13503521126143666995278)) (node (lf 3178869) (lf 8781695117560772362300) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 1597575) (lf 3408255) (lf 8707800059272789360708) (lf 1597575)) (node (lf 1089971177395601554) (lf 1135023662652096552) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 123159329751244) (lf 116010423418930) (lf 123159329751244) (lf 123159329751244)) (node (lf 111225344864161882050265136) (lf 846766900637040676) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 10671480967) (lf 107214598504502) (lf 10671480967) (lf 10671480967)) (node (lf 12953559213) (lf 139649520484472) (lf 12953559213) (lf 12953559213)) (node (lf 1007643) (lf 1071979318270083114) (lf 1007643) (lf 1007643)) (node (lf 14020088513050138345532) (lf 936853186835775550) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1810621) (lf 139646433361955) (lf 1810621) (lf 1810621)) (node (lf 97926681079912863791333380) (lf 954868681635692608) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876131) (lf 140753462091886) (lf 1876131) (lf 1876131)) (node (lf 3440927) (lf 1153051257985663012) (lf 3440927) (lf 3440927))) (node (node (lf 57728185999397) (lf 954849989938020382) (lf 57728185999397) (lf 57728185999397)) (node (lf 1679437) (lf 1008922872817385556) (lf 1679437) (lf 1679437)) (node (lf 15638249700) (lf 1062927584632930318) (lf 15638249700) (lf 15638249700)) (node (lf 3457359) (lf 7674701315354766327856) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1351813) (lf 954852741804097566) (lf 1153052362060709992) (lf 1351813)) (node (lf 31339772796967) (lf 954863188104085558) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098997070630109380) (lf 17181597856) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 13724918087124272316500) (lf 1062940782262845478) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 3422724115) (lf 107215269593152) (lf 3422724115) (lf 3422724115)) (node (lf 4228309023) (lf 9298059833138968330294) (lf 4228309023) (lf 4228309023)) (node (lf 1810525) (lf 1062965522348212272) (lf 1810525) (lf 1810525)) (node (lf 14093884496544365527102) (lf 140753327358060) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 15100813471) (lf 1144001175226744862) (lf 15100813471) (lf 15100813471)) (node (lf 98531217785703672605851654) (lf 8265060189303468556360) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047258149) (lf 6272631650169745866760) (lf 7047258149) (lf 7047258149)) (node (lf 3195179) (lf 1153024869840420902) (lf 3195179) (lf 3195179))) (node (node (lf 15906218155) (lf 113261241024552) (lf 15906218155) (lf 15906218155)) (node (lf 14832738501) (lf 122604673466376) (lf 14832738501) (lf 14832738501)) (node (lf 16040943819) (lf 1153024868229808142) (lf 16040943819) (lf 16040943819)) (node (lf 3408225) (lf 8560136024794692288562) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13356032135) (lf 109964249595944) (lf 13356032135) (lf 13356032135)) (node (lf 135801968418983) (lf 927851485944463432) (lf 135801968418983) (lf 135801968418983)) (node (lf 1777815) (lf 140752454975524) (lf 1777815) (lf 1777815)) (node (lf 8523800691) (lf 882802294725836848) (lf 8523800691) (lf 8523800691))) (node (node (lf 10671546515) (lf 954875282128011340) (lf 10671546515) (lf 10671546515)) (node (lf 35738356260921) (lf 954863184614424630) (lf 35738356260921) (lf 35738356260921)) (node (lf 2072797) (lf 1099000916973879352) (lf 2072797) (lf 2072797)) (node (lf 141304359002305) (lf 8560054952304818077732) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1351717) (lf 7822239229252087496734) (lf 1351717) (lf 1351717)) (node (lf 99135754527527676485877768) (lf 9298167929425630068808) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15369543845) (lf 8781397851398063046664) (lf 15369543845) (lf 15369543845)) (node (lf 3227961) (lf 1153018273038991402) (lf 3227961) (lf 3227961))) (node (node (lf 12819243151) (lf 1144014369366392872) (lf 12819243151) (lf 12819243151)) (node (lf 8191291231262545068174) (lf 1004392886386851854) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104127590573) (lf 17181179924) (lf 139104127590573) (lf 139104127590573)) (node (lf 3195245) (lf 8707718990081450033212) (lf 3195245) (lf 3195245)))) (node (node (node (lf 10403045515) (lf 107214598930486) (lf 10403045515) (lf 10403045515)) (node (lf 12953526455) (lf 113261241368654) (lf 12953526455) (lf 12953526455)) (node (lf 8120967257) (lf 950357389318963242) (lf 8120967257) (lf 8120967257)) (node (lf 2056315) (lf 855785095008075832) (lf 2056315) (lf 2056315))) (node (node (lf 972878685320429704) (lf 1144027568137027662) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 106115288670369) (lf 900825486644019264) (lf 106115288670369) (lf 106115288670369)) (node (lf 141302345474257) (lf 1062972120357503038) (lf 141302345474257) (lf 141302345474257)) (node (lf 3350935) (lf 1153024869706203172) (lf 3350935) (lf 3350935))) (node (node (lf 15503515783) (lf 7822320294045380313118) (lf 15503515783) (lf 15503515783)) (node (lf 128107668906121) (lf 1008918474234003532) (lf 128107668906121) (lf 128107668906121)) (node (lf 16577781927) (lf 1153024867827154952) (lf 16577781927) (lf 16577781927)) (node (lf 3227973) (lf 1153029268155433002) (lf 3227973) (lf 3227973))) (node (node (lf 1071961176731369614) (lf 1144024264971190312) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 62127843418185) (lf 122606955347988) (lf 62127843418185) (lf 62127843418185)) (node (lf 16040943823) (lf 936849882931986452) (lf 16040943823) (lf 16040943823)) (node (lf 3375481) (lf 9003074060844199149628) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 90119) (lf 3539321) (lf 8560226103384309628990) (lf 90119)) (node (lf 62126769446953) (lf 112158239719464) (lf 62126769446953) (lf 62126769446953)) (node (lf 62128917192777) (lf 122609505796116) (lf 62128917192777) (lf 62128917192777)) (node (lf 1144045712696983758) (lf 936856480001851412) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1417349) (lf 123158389948512) (lf 1417349) (lf 1417349)) (node (lf 4094058539) (lf 116559776251988) (lf 4094058539) (lf 4094058539)) (node (lf 15101272265) (lf 950363986388828202) (lf 15101272265) (lf 15101272265)) (node (lf 1007723) (lf 1071957877122252856) (lf 1007723) (lf 1007723))) (node (node (lf 253979) (lf 1144030866671910996) (lf 253979) (lf 253979)) (node (lf 9445602263833815416992) (lf 918839884616663104) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 9445746397715736690848) (lf 1004417079266902084) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3408145) (lf 8707745998485074772004) (lf 3408145) (lf 3408145))) (node (node (lf 57727112241189) (lf 9371846796239801221150) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560262142083443769480) (lf 1135019264605814860) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66528037642313) (lf 8560226073697495678984) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375433) (lf 1153049059365027882) (lf 3375433) (lf 3375433)))) (node (node (node (lf 7158066364012550996100) (lf 89620801191966) (lf 1153051260133146692) (lf 7158066364012550996100)) (node (lf 16443138213) (lf 1144037459110920232) (lf 16443138213) (lf 16443138213)) (node (lf 1728707) (lf 122608164274236) (lf 1728707) (lf 1728707)) (node (lf 7852679219) (lf 1062939682751217700) (lf 7852679219) (lf 7852679219))) (node (node (lf 5435940873) (lf 918839882200645667) (lf 5435940873) (lf 5435940873)) (node (lf 16980123837) (lf 7822284278442500816950) (lf 16980123837) (lf 16980123837)) (node (lf 2056413) (lf 1004400585250062384) (lf 2056413) (lf 2056413)) (node (lf 141304224719069) (lf 140750643003460) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10551960982613777399822) (lf 94568603516958) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 112713432342661) (lf 1008911877701107776) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990891) (lf 738678308946083848) (lf 1990891) (lf 1990891)) (node (lf 3195173) (lf 8560054953404329705510) (lf 3195173) (lf 3195173))) (node (node (lf 57728185999369) (lf 9298167906335885885470) (lf 57728185999369) (lf 57728185999369)) (node (lf 12249052440094493458500) (lf 9372081013107238862932) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 7449976939) (lf 846764700405825550) (lf 7449976939) (lf 7449976939)) (node (lf 3490133) (lf 7674728336952530599984) (lf 3490133) (lf 3490133)))) (node (node (node (lf 2617319431) (lf 107212987826206) (lf 2617319431) (lf 2617319431)) (node (lf 93696104730989123407757334) (lf 1144014372453990454) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 680007) (lf 950356289404665892) (lf 680007) (lf 680007)) (node (lf 16443662549) (lf 828755800662409258) (lf 16443662549) (lf 16443662549))) (node (node (lf 1243039678052057092) (lf 918844288233209928) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 106115691372703) (lf 918834387595395126) (lf 106115691372703) (lf 106115691372703)) (node (lf 8389369941) (lf 140752455073840) (lf 8389369941) (lf 8389369941)) (node (lf 141304358985919) (lf 6567788577942053109796) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 1843361) (lf 927836091842150430) (lf 1843361) (lf 1843361)) (node (lf 13893165191) (lf 927851481917931592) (lf 13893165191) (lf 13893165191)) (node (lf 7852564517) (lf 7674584199774221926408) (lf 7852564517) (lf 7852564517)) (node (lf 3178801) (lf 8707800042780114944038) (lf 3178801) (lf 3178801))) (node (node (lf 12684992677) (lf 138550008840232) (lf 12684992677) (lf 12684992677)) (node (lf 61028331806735) (lf 1004399483054063624) (lf 61028331806735) (lf 61028331806735)) (node (lf 1941613) (lf 8560226076996030562318) (lf 1941613) (lf 1941613)) (node (lf 3539297) (lf 1153025970157371442) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13490004103) (lf 123151745089571) (lf 13490004103) (lf 13490004103)) (node (lf 9076653869361651826838) (lf 1135017068803883080) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2023647) (lf 1004406082137194534) (lf 2023647) (lf 2023647)) (node (lf 16577880247) (lf 1098975076840013872) (lf 16577880247) (lf 16577880247))) (node (node (lf 10805764233) (lf 112163273179212) (lf 10805764233) (lf 10805764233)) (node (lf 1441187619047702584) (lf 9298167919530025418806) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 778271) (lf 1044957721713770556) (lf 778271) (lf 778271)) (node (lf 1157564759124213952) (lf 8560081973902582349860) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 11611185285) (lf 7379562407478526738462) (lf 11611185285) (lf 11611185285)) (node (lf 114912455614601) (lf 1135017065582624840) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047274535) (lf 6789194527430081380360) (lf 7047274535) (lf 7047274535)) (node (lf 3277117) (lf 7231970447087142141994) (lf 3277117) (lf 3277117))) (node (node (lf 16040419495) (lf 1008911876090232872) (lf 16040419495) (lf 16040419495)) (node (lf 44535523156041) (lf 1004403881503293454) (lf 44535523156041) (lf 44535523156041)) (node (lf 1067481769849749676) (lf 140748494503956) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3244399) (lf 9002893916859104002108) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391869) (lf 8707908142365311565886) (lf 77978150488493595035746308)) (node (lf 12953460909) (lf 1008919572671741992) (lf 12953460909) (lf 12953460909)) (node (lf 114912858317001) (lf 116009483894820) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856913489) (lf 140751447654420) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1171471) (lf 918841538581725238) (lf 1171471) (lf 1171471)) (node (lf 8254906411) (lf 123156846018656) (lf 8254906411) (lf 8254906411)) (node (lf 761931) (lf 950373881993625642) (lf 761931) (lf 761931)) (node (lf 17114816755) (lf 936852087324147772) (lf 17114816755) (lf 17114816755))) (node (node (lf 10671579283) (lf 123158389522528) (lf 10671579283) (lf 10671579283)) (node (lf 1614019) (lf 7822347334334842257472) (lf 1614019) (lf 1614019)) (node (lf 942183) (lf 140751447679056) (lf 942183) (lf 942183)) (node (lf 3195157) (lf 8781587017975575740452) (lf 3195157) (lf 3195157))) (node (node (lf 31338833174537) (lf 918821193455861790) (lf 31338833174537) (lf 31338833174537)) (node (lf 7181279307) (lf 9372081008709192351820) (lf 7181279307) (lf 7181279307)) (node (lf 108807751488355205487820872) (lf 1153035862943596552) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3293515) (lf 8560090987698906873904) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4630585349) (lf 878301993499017246) (lf 1153049061915164752) (lf 4630585349)) (node (lf 16443220133) (lf 138546787581992) (lf 16443220133) (lf 16443220133)) (node (lf 64327672045589) (lf 116012436684880) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880243) (lf 765703206855852070) (lf 16577880243) (lf 16577880243))) (node (node (lf 1225023082331226120) (lf 954868685058244672) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 1564735) (lf 9298023804341949300790) (lf 1564735) (lf 1564735)) (node (lf 1728715) (lf 1004407182319927344) (lf 1728715) (lf 1728715)) (node (lf 9445872513899808129212) (lf 1098992669026058320) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8191075032088930599054) (lf 918821190502776862) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8412670172896167502018) (lf 1135012667536048192) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990819) (lf 801728703729385480) (lf 1990819) (lf 1990819)) (node (lf 3326245) (lf 1153018272770555942) (lf 3326245) (lf 3326245))) (node (node (lf 1053936882281627786) (lf 1144001175227334686) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14027432139) (lf 1135030259722158176) (lf 14027432139) (lf 14027432139)) (node (lf 7449960491) (lf 1062937482520002574) (lf 7449960491) (lf 7449960491)) (node (lf 3490135) (lf 1153035865627951152) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9597689991) (lf 1135014319085289502) (lf 9597689991) (lf 9597689991)) (node (lf 105015777091751) (lf 954868685662224448) (lf 105015777091751) (lf 105015777091751)) (node (lf 581655) (lf 1004407181514620964) (lf 581655) (lf 581655)) (node (lf 16443547861) (lf 1044928582776586282) (lf 16443547861) (lf 16443547861))) (node (node (lf 2080563219) (lf 1008916280780783688) (lf 2080563219) (lf 2080563219)) (node (lf 140200686117023) (lf 8265069186607118663734) (lf 140200686117023) (lf 140200686117023)) (node (lf 16980386013) (lf 1004406083345154104) (lf 16980386013) (lf 16980386013)) (node (lf 140204578889919) (lf 7674593222366639472676) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 319523) (lf 94568604172318) (lf 319523) (lf 319523)) (node (lf 57729796874309) (lf 8265096218100487585864) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241477) (lf 6272640657369000624136) (lf 15638241477) (lf 15638241477)) (node (lf 3162419) (lf 8781695105466144456742) (lf 3162419) (lf 3162419))) (node (node (lf 11879669927) (lf 918834384642424872) (lf 11879669927) (lf 11879669927)) (node (lf 100949364644900102929432590) (lf 950373879711924232) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13429788193594314408036) (lf 1153051256509267982) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3178857) (lf 1153025970560024632) (lf 3178857) (lf 3178857)))) (node (node (node (lf 2885804043) (lf 13087146024) (lf 2885804043) (lf 2885804043)) (node (lf 66524816023607) (lf 1008918478260535372) (lf 66524816023607) (lf 66524816023607)) (node (lf 2023575) (lf 1004417077253636134) (lf 2023575) (lf 2023575)) (node (lf 1144050111280365750) (lf 855781796473192498) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 14563942537) (lf 1144026466477916236) (lf 14563942537) (lf 14563942537)) (node (lf 106115691421881) (lf 1144014369366868022) (lf 106115691421881) (lf 106115691421881)) (node (lf 1826975) (lf 140750105501756) (lf 1826975) (lf 1826975)) (node (lf 3162371) (lf 7010591500505180471332) (lf 3162371) (lf 3162371))) (node (node (lf 10846928731713944436742) (lf 8265006123018195828766) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 114912455598217) (lf 8265069198701746569292) (lf 114912455598217) (lf 114912455598217)) (node (lf 6912794663) (lf 1153018270757289992) (lf 6912794663) (lf 6912794663)) (node (lf 3440961) (lf 1153024870108856362) (lf 3440961) (lf 3440961))) (node (node (lf 12819161231) (lf 1144019866924613672) (lf 12819161231) (lf 12819161231)) (node (lf 53331750412361) (lf 1004417075643023374) (lf 53331750412361) (lf 53331750412361)) (node (lf 1957999) (lf 936842186350477332) (lf 1957999) (lf 1957999)) (node (lf 3441009) (lf 8781587031169715273788) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1597573) (lf 3539325) (lf 1153051259730493502) (lf 1597573)) (node (lf 12282388627) (lf 1008922871206674472) (lf 12282388627) (lf 12282388627)) (node (lf 1008921229322191048) (lf 122606956314666) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 62129722695729) (lf 747687708834709540) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 9961593097067773902854) (lf 1008913531129298998) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1548349) (lf 138550008840304) (lf 1548349) (lf 1548349)) (node (lf 679963) (lf 1062965521945559082) (lf 679963) (lf 679963)) (node (lf 68727329366077) (lf 1098981673909780540) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1548449) (lf 13087211632) (lf 1548449) (lf 1548449)) (node (lf 46734412161093) (lf 9298086860234290741312) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925349) (lf 1071984269629177960) (lf 1925349) (lf 1925349)) (node (lf 3326229) (lf 1153049058962374692) (lf 3326229) (lf 3326229))) (node (node (lf 26940786647049) (lf 927828392173748254) (lf 26940786647049) (lf 26940786647049)) (node (lf 15772278987) (lf 9298167932724164952142) (lf 15772278987) (lf 15772278987)) (node (lf 108807751488355205487591464) (lf 1153051256106614792) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3490125) (lf 8707709976285125509168) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1122437) (lf 918823944785068062) (lf 8781713156148537688168) (lf 1122437)) (node (lf 134153036562596) (lf 900819992575541302) (lf 134153036562596) (lf 134153036562596)) (node (lf 9003002018649834406084) (lf 129757338665068) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727597867123) (lf 846768000148668454) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1204243) (lf 105564055928896) (lf 1204243) (lf 1204243)) (node (lf 35738356211743) (lf 8265042165009354391606) (lf 35738356211743) (lf 35738356211743)) (node (lf 1663131) (lf 1044951123838697520) (lf 1663131) (lf 1663131)) (node (lf 69826975227967) (lf 140753058922600) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 8191210140077751713934) (lf 86868935114782) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8412670172895966150788) (lf 9372081002112122585152) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315726437) (lf 1044923083607834632) (lf 7315726437) (lf 7315726437)) (node (lf 3309863) (lf 7231970444888118886438) (lf 3309863) (lf 3309863))) (node (node (lf 11611234469) (lf 105564659515432) (lf 11611234469) (lf 11611234469)) (node (lf 14027432133) (lf 139646433427568) (lf 14027432133) (lf 14027432133)) (node (lf 15906726091) (lf 7010555459613533536270) (lf 15906726091) (lf 15906726091)) (node (lf 3539291) (lf 8781713125362212110384) (lf 3539291) (lf 3539291)))) (node (node (node (lf 11208351879) (lf 105564055535656) (lf 11208351879) (lf 11208351879)) (node (lf 135802102669479) (lf 1135012670757371968) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827033) (lf 1044957720103157796) (lf 1827033) (lf 1827033)) (node (lf 8523817079) (lf 828759099197292592) (lf 8523817079) (lf 8523817079))) (node (node (lf 1302679) (lf 109964249989192) (lf 1302679) (lf 1302679)) (node (lf 17114325151) (lf 9371873831031705026614) (lf 17114325151) (lf 17114325151)) (node (lf 1810645) (lf 1004417078461595704) (lf 1810645) (lf 1810645)) (node (lf 9445881518900173848766) (lf 6567806592340562624548) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1368227) (lf 7379517371482252951582) (lf 1368227) (lf 1368227)) (node (lf 57729796874249) (lf 9371900862525073948744) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676901) (lf 7010510420318724866056) (lf 15906676901) (lf 15906676901)) (node (lf 3424567) (lf 6789194546121779052586) (lf 3424567) (lf 3424567))) (node (node (lf 12819243175) (lf 100063074762792) (lf 12819243175) (lf 12819243175)) (node (lf 131405666967695) (lf 1062972116733624328) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104127639725) (lf 101165807632404) (lf 139104127639725) (lf 139104127639725)) (node (lf 3309929) (lf 1153049060304551992) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1269899) (lf 138551552344104) (lf 1269899) (lf 1269899)) (node (lf 1405189058262908968) (lf 1144026467081896012) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 5973385289) (lf 1099000915765919782) (lf 5973385289) (lf 5973385289)) (node (lf 13872496543863466033208) (lf 1071954578587369522) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 118757994446984) (lf 113260637388878) (lf 118757994446984) (lf 118757994446984)) (node (lf 141300197744817) (lf 7822320312737077985344) (lf 141300197744817) (lf 141300197744817)) (node (lf 1585320401457348696) (lf 1004410481794383934) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3260675) (lf 8560136017098110894116) (lf 3260675) (lf 3260675))) (node (node (lf 10847144912192639614982) (lf 9371810767442782191646) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 128107668971721) (lf 954875279242330188) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638257831) (lf 7674692286165279014920) (lf 15638257831) (lf 15638257831)) (node (lf 3547567) (lf 1153025969620500522) (lf 3547567) (lf 3547567))) (node (node (lf 855780697633505422) (lf 1008916274136809512) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 6510223439) (lf 140752454795278) (lf 6510223439) (lf 6510223439)) (node (lf 13503584177088541573198) (lf 936845484885409812) (lf 13503584177088541573198) (lf 13503584177088541573198)) (node (lf 3277173) (lf 9003056046445689634876) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1204363) (lf 3441023) (lf 1153035866970128452) (lf 1204363)) (node (lf 12685090995) (lf 1144030862041055272) (lf 12685090995) (lf 12685090995)) (node (lf 123159329751240) (lf 122607493185586) (lf 123159329751240) (lf 123159329751240)) (node (lf 13577312605488510795824) (lf 855774099891798052) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 13892706439) (lf 1135007172595253302) (lf 13892706439) (lf 13892706439)) (node (lf 1581245) (lf 1144052855360962684) (lf 1581245) (lf 1581245)) (node (lf 104576584825608356753915930) (lf 1098994318964588586) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141304224768245) (lf 1044939577892864062) (lf 141304224768245) (lf 141304224768245))) (node (node (lf 120958896832666) (lf 139651063988336) (lf 120958896832666) (lf 120958896832666)) (node (lf 97926681115941660810297348) (lf 954868682172563520) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925351) (lf 720654014831771656) (lf 1925351) (lf 1925351)) (node (lf 3473695) (lf 9003083054849314373668) (lf 3473695) (lf 3473695))) (node (node (lf 57727112224777) (lf 954849990474891294) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928551710789) (lf 9298167936022699835476) (lf 59928551710789) (lf 59928551710789)) (node (lf 128108541542600) (lf 765699907113009166) (lf 128108541542600) (lf 128108541542600)) (node (lf 3539279) (lf 8560145030894435418160) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1613957) (lf 954870333990141982) (lf 1153055660595642472) (lf 1613957)) (node (lf 34638441930791) (lf 1008906383632629814) (lf 34638441930791) (lf 34638441930791)) (node (lf 1098999269653364932) (lf 17181696160) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 13724936101522781798484) (lf 1071947981517602854) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12013723795) (lf 1135012670153392192) (lf 12013723795) (lf 12013723795)) (node (lf 8523341879) (lf 9371846809433940754486) (lf 8523341879) (lf 8523341879)) (node (lf 6510321749) (lf 1062972119417978928) (lf 6510321749) (lf 6510321749)) (node (lf 14093884494345342271550) (lf 140753461575790) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 12953329823) (lf 819749700785061918) (lf 12953329823) (lf 12953329823)) (node (lf 13893181639) (lf 918844282663174216) (lf 13893181639) (lf 13893181639)) (node (lf 7852630117) (lf 6493992579054663139336) (lf 7852630117) (lf 7852630117)) (node (lf 3244331) (lf 7674701309857208188966) (lf 3244331) (lf 3244331))) (node (node (lf 11879686309) (lf 116559775957032) (lf 11879686309) (lf 11879686309)) (node (lf 15906480325) (lf 1004392885984198664) (lf 15906480325) (lf 15906480325)) (node (lf 16040943787) (lf 7674701296663068655630) (lf 16040943787) (lf 16040943787)) (node (lf 3440993) (lf 8707709977384637136946) (lf 3440993) (lf 3440993)))) (node (node (node (lf 7305658333200028598407) (lf 112161125400616) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 105015642742935) (lf 954873083708735560) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728711) (lf 950352991003951142) (lf 1728711) (lf 1728711)) (node (lf 7986896951) (lf 936845490254381104) (lf 7986896951) (lf 7986896951))) (node (node (lf 12282159251) (lf 954875284275494988) (lf 12282159251) (lf 12282159251)) (node (lf 35738356260913) (lf 9298113876334496874550) (lf 35738356260913) (lf 35738356260913)) (node (lf 1826911) (lf 140752455139384) (lf 1826911) (lf 1826911)) (node (lf 141304358772929) (lf 1153014974101405732) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1315073083908046852) (lf 8264961087021922041886) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 99135754527527676485861384) (lf 9371954905720602493000) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1892455) (lf 1153012773199069192) (lf 1892455) (lf 1892455)) (node (lf 3277113) (lf 7674647268860702900266) (lf 3277113) (lf 3277113))) (node (node (lf 16040583345) (lf 900825483422728232) (lf 16040583345) (lf 16040583345)) (node (lf 8781650092566125297806) (lf 1004393985898496014) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 130307497500845) (lf 846766893925957652) (lf 130307497500845) (lf 130307497500845)) (node (lf 3244397) (lf 1153025970828460092) (lf 3244397) (lf 3244397)))) (node (node (node (lf 11476885643) (lf 105564660326464) (lf 11476885643) (lf 11476885643)) (node (lf 1581241) (lf 1135020367338766414) (lf 1581241) (lf 1581241)) (node (lf 8120901705) (lf 950360687853895722) (lf 8120901705) (lf 8120901705)) (node (lf 8523849851) (lf 882806692772347960) (lf 8523849851) (lf 8523849851))) (node (node (lf 118759605141640) (lf 1008922877850550356) (lf 118759605141640) (lf 118759605141640)) (node (lf 141300197630113) (lf 9298059838636526469184) (lf 141300197630113) (lf 141300197630113)) (node (lf 141302345375905) (lf 1071979319612260414) (lf 141302345375905) (lf 141302345375905)) (node (lf 3383707) (lf 7674701308757696561188) (lf 3383707) (lf 3383707))) (node (node (lf 1035927981061849222) (lf 8265042151815214858270) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8560262142083443769540) (lf 1008918474770874444) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15503777959) (lf 7674701293364533772296) (lf 15503777959) (lf 15503777959)) (node (lf 3260741) (lf 8560226092389193351210) (lf 3260741) (lf 3260741))) (node (node (lf 1071961176731336846) (lf 927853678659469352) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 5436448841) (lf 122607358050324) (lf 5436448841) (lf 5436448841)) (node (lf 140203773452495) (lf 882808885621522452) (lf 140203773452495) (lf 140203773452495)) (node (lf 3408249) (lf 1153051259596275772) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 155655) (lf 3187075) (lf 8707800055974254477374) (lf 155655)) (node (lf 7583703081) (lf 1135019264605519912) (lf 7583703081) (lf 7583703081)) (node (lf 6510223433) (lf 127558314950676) (lf 6510223433) (lf 6510223433)) (node (lf 62129856946281) (lf 1062957271447273492) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1679493) (lf 13087637624) (lf 1679493) (lf 1679493)) (node (lf 4093992987) (lf 1135023665873649748) (lf 4093992987) (lf 4093992987)) (node (lf 1843417) (lf 1004407181917274154) (lf 1843417) (lf 1843417)) (node (lf 17114833147) (lf 140749837697080) (lf 17114833147) (lf 17114833147))) (node (node (lf 1302683) (lf 123156241973344) (lf 1302683) (lf 1302683)) (node (lf 565315) (lf 918839885153534016) (lf 565315) (lf 565315)) (node (lf 843877) (lf 1062972121565462608) (lf 843877) (lf 843877)) (node (lf 3457297) (lf 1153029267752779812) (lf 3457297) (lf 3457297))) (node (node (lf 31339370061863) (lf 7822338308443889827870) (lf 31339370061863) (lf 31339370061863)) (node (lf 8560262142083443753096) (lf 1144026463994773580) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 66528037642281) (lf 8707800026287440527368) (lf 66528037642281) (lf 66528037642281)) (node (lf 3424585) (lf 9003074050948594499626) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1089541) (lf 86865915215902) (lf 1153052359644790852) (lf 1089541)) (node (lf 12685090981) (lf 8053981224) (lf 12685090981) (lf 12685090981)) (node (lf 1990867) (lf 116011228725310) (lf 1990867) (lf 1990867)) (node (lf 16577896691) (lf 1071946882005975076) (lf 16577896691) (lf 16577896691))) (node (node (lf 5436219407) (lf 918839888039215168) (lf 5436219407) (lf 5436219407)) (node (lf 1548461) (lf 8265006136212335362102) (lf 1548461) (lf 1548461)) (node (lf 1810587) (lf 950360688256548912) (lf 1810587) (lf 1810587)) (node (lf 141304224653501) (lf 1044949473497514064) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10551960982613777367054) (lf 819741997224230942) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 125908377215173) (lf 9298167925027583557696) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925315) (lf 747685508200841224) (lf 1925315) (lf 1925315)) (node (lf 3227941) (lf 1153014974235623462) (lf 3227941) (lf 3227941))) (node (node (lf 1342130965958639626) (lf 9371954882630858309662) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 12249124497688531386436) (lf 123153356292192) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8255283307) (lf 855771899660582926) (lf 8255283307) (lf 8255283307)) (node (lf 3359063) (lf 8560226095687728234544) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2617368583) (lf 89620801847326) (lf 2617368583) (lf 2617368583)) (node (lf 105015777091763) (lf 900825490133680192) (lf 105015777091763) (lf 105015777091763)) (node (lf 679959) (lf 1004399484933111844) (lf 679959) (lf 679959)) (node (lf 139104664461525) (lf 846770199171924010) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1243039678052057092) (lf 954873085252239432) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 140200686117047) (lf 9298077847537477845046) (lf 140200686117047) (lf 140200686117047)) (node (lf 8389369933) (lf 1004403883919212594) (lf 8389369933) (lf 8389369933)) (node (lf 141304358953199) (lf 6789149506826970382372) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 15101075617) (lf 954857689606422558) (lf 15101075617) (lf 15101075617)) (node (lf 1646665) (lf 927851482454802504) (lf 1646665) (lf 1646665)) (node (lf 6778560549) (lf 8560027915313891016712) (lf 6778560549) (lf 6778560549)) (node (lf 3211569) (lf 8781587019075087368230) (lf 3211569) (lf 3211569))) (node (node (lf 15906218149) (lf 139649520484392) (lf 15906218149) (lf 15906218149)) (node (lf 100949364644900102929465414) (lf 1004406080123928584) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129722712141) (lf 8707800029585975410702) (lf 62129722712141) (lf 62129722712141)) (node (lf 3162467) (lf 1153035865762168882) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13490004101) (lf 123156241842216) (lf 13490004101) (lf 13490004101)) (node (lf 9076653868811560468630) (lf 1144024268058640456) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826967) (lf 1004407181648838694) (lf 1826967) (lf 1826967)) (node (lf 17114783975) (lf 140749300826160) (lf 17114783975) (lf 17114783975))) (node (node (lf 12416458903) (lf 112161125761100) (lf 12416458903) (lf 12416458903)) (node (lf 1441187619047702576) (lf 9371954895824997842998) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1843423) (lf 1062965523153518652) (lf 1843423) (lf 1843423)) (node (lf 1157564759124213952) (lf 1153018272636338212) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 15369347237) (lf 7527136360068471586846) (lf 15369347237) (lf 15369347237)) (node (lf 128106595147913) (lf 1144024264971583560) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449927751) (lf 7010555456314998652936) (lf 7449927751) (lf 7449927751)) (node (lf 3350935) (lf 7674692304856976687146) (lf 3350935) (lf 3350935))) (node (node (lf 12819193999) (lf 105560632983592) (lf 12819193999) (lf 12819193999)) (node (lf 53331750412365) (lf 1004406080526581774) (lf 53331750412365) (lf 53331750412365)) (node (lf 1135037413930401964) (lf 882796790993436692) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3285391) (lf 1153029269363392572) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 8781695118660283990078) (lf 1138821)) (node (lf 12886352044) (lf 113257751363624) (lf 12886352044) (lf 12886352044)) (node (lf 123709085573325) (lf 122606553661476) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856913457) (lf 140753058463764) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 2080497675) (lf 927841589735833654) (lf 2080497675) (lf 2080497675)) (node (lf 11585104751533025017882) (lf 1135030262943416416) (lf 11585104751533025017882) (lf 11585104751533025017882)) (node (lf 1007709) (lf 1004417077522071594) (lf 1007709) (lf 1007709)) (node (lf 17114816747) (lf 1044938478381236284) (lf 17114816747) (lf 17114816747))) (node (node (lf 10671579275) (lf 1135030264486920288) (lf 10671579275) (lf 10671579275)) (node (lf 1630403) (lf 8265069192104676802624) (lf 1630403) (lf 1630403)) (node (lf 942187) (lf 140751447777360) (lf 942187) (lf 942187)) (node (lf 3227925) (lf 1153035864822644772) (lf 3227925) (lf 3227925))) (node (node (lf 57728185999399) (lf 9298077834343338311710) (lf 57728185999399) (lf 57728185999399)) (node (lf 5167996939) (lf 954876378753957966) (lf 5167996939) (lf 5167996939)) (node (lf 108807751488355205487820840) (lf 8707908112678497615880) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3375437) (lf 8560118009296671146032) (lf 3375437) (lf 3375437)))) (node (node (node (lf 2483200005) (lf 864780749256523806) (lf 8781713142954398154832) (lf 2483200005)) (node (lf 103366442500260) (lf 139646433427496) (lf 103366442500260) (lf 103366442500260)) (node (lf 64327135043605) (lf 122609506451536) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315699) (lf 792724804620124198) (lf 16846315699) (lf 16846315699))) (node (node (lf 149538950479886) (lf 954870336271843392) (lf 149538950479886) (lf 149538950479886)) (node (lf 4362592311) (lf 9371810780636921724982) (lf 4362592311) (lf 4362592311)) (node (lf 2056403) (lf 1004410480854859824) (lf 2056403) (lf 2056403)) (node (lf 9335178535360133824700) (lf 140751448309840) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8191210140627843104918) (lf 927828389891735582) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 7822338331541218279556) (lf 1144019866925006912) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1597603) (lf 828750301493657608) (lf 1597603) (lf 1597603)) (node (lf 3162407) (lf 6789203551122010554406) (lf 3162407) (lf 3162407))) (node (node (lf 97318390292645) (lf 1134993975838441502) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758980293) (lf 1144037459111116896) (lf 13758980293) (lf 13758980293)) (node (lf 7181262891) (lf 1098966279539032078) (lf 7181262891) (lf 7181262891)) (node (lf 3359067) (lf 8707908134668730171440) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11208302727) (lf 1144021518340046878) (lf 11208302727) (lf 11208302727)) (node (lf 105015777091735) (lf 1008911881190768704) (lf 105015777091735) (lf 105015777091735)) (node (lf 974871) (lf 936838888017231908) (lf 974871) (lf 974871)) (node (lf 1135041812513980628) (lf 1062942981286101034) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 2080563207) (lf 109962102440008) (lf 2080563207) (lf 2080563207)) (node (lf 12819292319) (lf 927841586313281590) (lf 12819292319) (lf 12819292319)) (node (lf 1843421) (lf 950363987328352312) (lf 1843421) (lf 1843421)) (node (lf 9445881521099734106334) (lf 8560036937906308562980) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 352291) (lf 1135001674701570078) (lf 352291) (lf 352291)) (node (lf 44535120437257) (lf 954873079682203720) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241445) (lf 6494001586253917896712) (lf 15638241445) (lf 15638241445)) (node (lf 3227955) (lf 1153049059096592422) (lf 3227955) (lf 3227955))) (node (node (lf 12819243179) (lf 927841584031383592) (lf 12819243179) (lf 12819243179)) (node (lf 100949364644899552838074382) (lf 936823495659749384) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13429734148749317144652) (lf 1153055654555844622) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3211625) (lf 7674728341350577111096) (lf 3211625) (lf 3211625)))) (node (node (node (lf 2885902347) (lf 10939727912) (lf 2885902347) (lf 2885902347)) (node (lf 66524279136297) (lf 112161729675340) (lf 66524279136297) (lf 66524279136297)) (node (lf 9076798002143725928598) (lf 1044957720237375526) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 66528306077753) (lf 936846589766008882) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14564139169) (lf 1144026468625399884) (lf 14564139169) (lf 14564139169)) (node (lf 141300197744829) (lf 1144014369366933558) (lf 141300197744829) (lf 141300197744829)) (node (lf 1843297) (lf 140751649865788) (lf 1843297) (lf 1843297)) (node (lf 3187075) (lf 8560118002699601379364) (lf 3187075) (lf 3187075))) (node (node (lf 10847144912192706764834) (lf 864777997390446622) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 128107668906181) (lf 927853680941187148) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040927463) (lf 7674647250169005228040) (lf 16040927463) (lf 16040927463)) (node (lf 3473729) (lf 7674701312056231444522) (lf 3473729) (lf 3473729))) (node (node (lf 16040583335) (lf 918844280247222312) (lf 16040583335) (lf 16040583335)) (node (lf 62127843434569) (lf 1044957718626762766) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826572574799) (lf 1062942977795899412) (lf 69826572574799) (lf 69826572574799)) (node (lf 3457393) (lf 1153035866433257532) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1138823) (lf 3359103) (lf 1153052359242137662) (lf 1138823)) (node (lf 16308953267) (lf 116555749425192) (lf 16308953267) (lf 16308953267)) (node (lf 1008921229322191048) (lf 116010289201200) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 62129722499121) (lf 792723705108496420) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10671480971) (lf 100066497790006) (lf 10671480971) (lf 10671480971)) (node (lf 8389140541) (lf 139649520484464) (lf 8389140541) (lf 8389140541)) (node (lf 1007691) (lf 1062972119015325738) (lf 1007691) (lf 1007691)) (node (lf 14020088513050675347548) (lf 140750106132540) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1810593) (lf 138549404860528) (lf 1810593) (lf 1810593)) (node (lf 42336097181701) (lf 9371873836529263165504) (lf 42336097181701) (lf 42336097181701)) (node (lf 1990885) (lf 1071986468652433516) (lf 1990885) (lf 1990885)) (node (lf 3359007) (lf 8781713118765142343716) (lf 3359007) (lf 3359007))) (node (node (lf 57727649128485) (lf 9298086841542593069086) (lf 57727649128485) (lf 57727649128485)) (node (lf 13893197963) (lf 1135020364117508174) (lf 13893197963) (lf 13893197963)) (node (lf 108807751488355205353373736) (lf 1153055654153191432) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3359055) (lf 1153024870511509552) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11074084997) (lf 918841536971112478) (lf 1153051262549065832) (lf 11074084997)) (node (lf 1499191) (lf 918834391085056054) (lf 1499191) (lf 1499191)) (node (lf 990910679573217476) (lf 130856850292846) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 68727597867093) (lf 936839992696242214) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1543675923) (lf 107215269527616) (lf 1543675923) (lf 1543675923)) (node (lf 69823350956087) (lf 900819988549009462) (lf 69823350956087) (lf 69823350956087)) (node (lf 2056347) (lf 1044957720908464176) (lf 2056347) (lf 2056347)) (node (lf 14093884496544902529118) (lf 1071986464424575084) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1319071) (lf 86869471985694) (lf 1319071) (lf 1319071)) (node (lf 1630279) (lf 7600977402648716738632) (lf 1630279) (lf 1630279)) (node (lf 7852597349) (lf 140748226887688) (lf 7852597349) (lf 7852597349)) (node (lf 3326247) (lf 8560136018197622521894) (lf 3326247) (lf 3326247))) (node (node (lf 130303739125925) (lf 109962706092072) (lf 130303739125925) (lf 130303739125925)) (node (lf 14832771277) (lf 1144052852273938544) (lf 14832771277) (lf 14832771277)) (node (lf 15906726059) (lf 7674692289463813898254) (lf 15906726059) (lf 15906726059)) (node (lf 3318163) (lf 1153051258790969392) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355835527) (lf 107215269134376) (lf 13355835527) (lf 13355835527)) (node (lf 105015642841255) (lf 1144019870012129344) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777863) (lf 1062972118612672548) (lf 1777863) (lf 1777863)) (node (lf 8121147495) (lf 846773497706807344) (lf 8121147495) (lf 8121147495))) (node (node (lf 1237127) (lf 1135017070347386952) (lf 1237127) (lf 1237127)) (node (lf 1144019871287656606) (lf 8265096208204882935862) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 16980353229) (lf 1044957721445335096) (lf 16980353229) (lf 16980353229)) (node (lf 9408965512754617893054) (lf 6936741473815424745508) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1400995) (lf 7527091324072197799966) (lf 1400995) (lf 1400995)) (node (lf 99135754527527676485877828) (lf 1008916275210747976) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443547845) (lf 7674593206973476683784) (lf 16443547845) (lf 16443547845)) (node (lf 3506487) (lf 7674638261661448142890) (lf 3506487) (lf 3506487))) (node (node (lf 11879637135) (lf 100063611633704) (lf 11879637135) (lf 11879637135)) (node (lf 131405532717199) (lf 1071979315988381704) (lf 131405532717199) (lf 131405532717199)) (node (lf 130307900154029) (lf 103364830920724) (lf 130307900154029) (lf 130307900154029)) (node (lf 3342697) (lf 1153051259327840312) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1400971) (lf 139648916504616) (lf 1400971) (lf 1400971)) (node (lf 12953526455) (lf 954876382243618894) (lf 12953526455) (lf 12953526455)) (node (lf 8120901717) (lf 950356289807319082) (lf 8120901717) (lf 8120901717)) (node (lf 13872496543862660726840) (lf 140749435043890) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 118759605141654) (lf 113262784872526) (lf 118759605141654) (lf 118759605141654)) (node (lf 141300197744801) (lf 8265042170506912530496) (lf 141300197744801) (lf 141300197744801)) (node (lf 1585320401457348688) (lf 1004417078864248894) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3318163) (lf 8707709969688055742500) (lf 3318163) (lf 3318163))) (node (node (lf 12282290311) (lf 7527172388865490616350) (lf 12282290311) (lf 12282290311)) (node (lf 119311039013001) (lf 9298113888429124780108) (lf 119311039013001) (lf 119311039013001)) (node (lf 16577847527) (lf 8560136001704948105224) (lf 16577847527) (lf 16577847527)) (node (lf 3178821) (lf 7674728333653995716650) (lf 3178821) (lf 3178821))) (node (node (lf 1071961176731369638) (lf 109958679560232) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 7583965263) (lf 122606686879764) (lf 7583965263) (lf 7583965263)) (node (lf 140203773485263) (lf 1044931877552914452) (lf 140203773485263) (lf 140203773485263)) (node (lf 3309941) (lf 1153049060572987452) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 1335435) (lf 3473791) (lf 8707908145663846449220) (lf 1335435)) (node (lf 12416606373) (lf 123152819290152) (lf 12416606373) (lf 12416606373)) (node (lf 123159329734856) (lf 116010826072120) (lf 123159329734856) (lf 123159329734856)) (node (lf 13577312605488242360368) (lf 882795697656070180) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 13892837519) (lf 1135014320695902262) (lf 13892837519) (lf 13892837519)) (node (lf 16980123837) (lf 7379562420672666271798) (lf 16980123837) (lf 16980123837)) (node (lf 1827037) (lf 1099000916034355242) (lf 1827037) (lf 1827037)) (node (lf 141304224768237) (lf 140750240350270) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 1302559) (lf 138549404860536) (lf 1302559) (lf 1302559)) (node (lf 97926681115943859833552900) (lf 9298113881832055013440) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990887) (lf 7674485120582419595272) (lf 1990887) (lf 1990887)) (node (lf 3490079) (lf 1153055656032239652) (lf 3490079) (lf 3490079))) (node (node (lf 31339370061833) (lf 9298113863140357341214) (lf 31339370061833) (lf 31339370061833)) (node (lf 59928820162629) (lf 9371954912317672259668) (lf 59928820162629) (lf 59928820162629)) (node (lf 128108541542600) (lf 792721504877281294) (lf 128108541542600) (lf 128108541542600)) (node (lf 3375445) (lf 8707718983484380266544) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13221798021) (lf 1008895937332641822) (lf 1153052362329145452) (lf 13221798021)) (node (lf 34638307680295) (lf 100067101769782) (lf 34638307680295) (lf 34638307680295)) (node (lf 729159) (lf 1004393987374891044) (lf 729159) (lf 729159)) (node (lf 13724936103172250566740) (lf 140748629737510) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 12013756563) (lf 1135014321366990912) (lf 12013756563) (lf 12013756563)) (node (lf 8523341855) (lf 7822338321638029361206) (lf 8523341855) (lf 8523341855)) (node (lf 6510321741) (lf 1071972721602969648) (lf 6510321741) (lf 6510321741)) (node (lf 115457101795695841518534718) (lf 140753864228980) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 15100813471) (lf 864785697058848798) (lf 15100813471) (lf 15100813471)) (node (lf 15503794375) (lf 9371864833728054919240) (lf 15503794375) (lf 15503794375)) (node (lf 7315693637) (lf 6789140484234552836104) (lf 7315693637) (lf 7315693637)) (node (lf 3260715) (lf 8560145025396877279270) (lf 3260715) (lf 3260715))) (node (node (lf 130304007577765) (lf 123156845821992) (lf 130304007577765) (lf 130304007577765)) (node (lf 15906611405) (lf 1004393985495842824) (lf 15906611405) (lf 15906611405)) (node (lf 16846250155) (lf 1153025967741452302) (lf 16846250155) (lf 16846250155)) (node (lf 3473761) (lf 1153024870645727282) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1122313) (lf 112163272884264) (lf 1122313) (lf 1122313)) (node (lf 135802505322663) (lf 1008916279237279816) (lf 135802505322663) (lf 135802505322663)) (node (lf 2023635) (lf 1004396186532397094) (lf 2023635) (lf 2023635)) (node (lf 8523800679) (lf 1044931881311469616) (lf 8523800679) (lf 8523800679))) (node (node (lf 10671546503) (lf 1008918477656555596) (lf 10671546503) (lf 10671546503)) (node (lf 35738356228145) (lf 9371900852629469298742) (lf 35738356228145) (lf 35738356228145)) (node (lf 794719) (lf 1004407183125233724) (lf 794719) (lf 794719)) (node (lf 141304224555201) (lf 6789194542823244169252) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1315106069458231330) (lf 819742001116659742) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 114912455614661) (lf 109959216758856) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449944167) (lf 7674611221371986198536) (lf 7449944167) (lf 7449944167)) (node (lf 3359035) (lf 8560090984400371990570) (lf 3359035) (lf 3359035))) (node (node (lf 16040468623) (lf 918839882200645672) (lf 16040468623) (lf 16040468623)) (node (lf 8781650092566125265038) (lf 950352989393338382) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104127393965) (lf 936838887815544852) (lf 139104127393965) (lf 139104127393965)) (node (lf 3309933) (lf 7674728343549600366652) (lf 3309933) (lf 3309933)))) (node (node (node (lf 13624500363) (lf 107215270019136) (lf 13624500363) (lf 13624500363)) (node (lf 4228358195) (lf 1144027566593523790) (lf 4228358195) (lf 4228358195)) (node (lf 15101272277) (lf 1004403883382341674) (lf 15101272277) (lf 15101272277)) (node (lf 1024123) (lf 936849888300892216) (lf 1024123) (lf 1024123))) (node (node (lf 1269787) (lf 116561319690324) (lf 1269787) (lf 1269787)) (node (lf 7121298999747529801888) (lf 9371846814931498893376) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 9445746397716005191888) (lf 1099000917376532542) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3293449) (lf 8560145024297365651492) (lf 3293449) (lf 3293449))) (node (node (lf 26940786663461) (lf 900806794409476126) (lf 26940786663461) (lf 26940786663461)) (node (lf 7969930299079227113608) (lf 9298167931624653324364) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9076870068535266164902) (lf 8560145008904202862600) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293509) (lf 8707800044979138199594) (lf 3293509) (lf 3293509))) (node (node (lf 1071961176328683662) (lf 954875276826345512) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 62128917192781) (lf 122607894986772) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114718439) (lf 1062952873400696852) (lf 17114718439) (lf 17114718439)) (node (lf 3424633) (lf 1153052359107919932) (lf 3424633) (lf 3424633)))))))
set_option maxRecDepth 524288 in
private def p32749 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x52c2bc85751b123614869821d0c1e14ec6af815f1aea43343918d7d100e07b439c8d1f179f01b45e750db85e609240ac817ca1a736146b482f303ca07846c48d7d0c1e08746ba90cd885a0b7439290cd04152f3e1118d450296069c2d6828121a63622179c2f3100e1c8c216c2231a8a10b41108d8a8fc3088c6a28763805e348a216c14b0a8a057a179cd5704d208440ac82231a8a052c3978739043a08846918d751b1600bc0ae87270ff21f743b18d5f05120a041438d7d0fc210b43498d8d05e62f2e6c4850f8ad216b487242f385e61b2c371442d844635140a5802f02ba1ca43f387f50a8a2f3c5e590db034e142c28785af02de05c431c863d009219642168243093a1d4c40787b0a1b7088c6a28545029600140b8850d0aca18f46c2842f0a92360c01e87f68fc3088c6a285450296361c34a85ab0fc243ba3b1c2231a8a052c6ba802f02ba1c9c3fc87dd0a8a1d8c2de85b721b643ba3b1cd75044635140a58d69005e057439387f90ec61f742a28077035a06ec6c3869521de07a46be82dd053143be6c38d89208e43b62d285cca1d70a046ba50e9890211ba02dc05b02f9439e30a820a8fa31fe43e850e5829e1cbc39c817121c700140d347e1834e01b43f050e1850235f286fc73d0e66426286ec5ad1b11436e34a8d868ddb1bb400650cba186011c6be90cb02e143663fc8762a1ab05340b78171047e011c6be81e71a3d432e2b490d4a187053411e816f02da15a40238d8903d6347a08dc0770236044c84f81ad0b7e12e2856c7f90fb91fde215842f1b061d3618683bd06691bbe1838543085e0c7a111c03b04451ac6403874c8447430c6c586ef1ae2088c31286b084471bbc6b882230d63087c6b74223a15a430c6c590cb1aea361c34a853d044635a40a8828504fe357c6be87f70a9e156c6c28d830c2a0c1c35890d583d236223fbd0cb1aea0a146af8153036a05a237bc63d018e1bdc3fb50ad8dde35c48658d7502a615540b481b7043e42b46af474f8e9e1fe439e46b18b4a157c2e685110fb2201c3e346a98d52129435850d18aea166a867c05708dd1bf618683348de71f9c3fa46ef9a46432c6ba803b219e071c8618d8b1b0e1a540b3853d036a357c2d5814f179e2f2c379842b085e10b46c1830d066a0e6c2e887d90dde1ce40d38287051201c4036849d0f5e1bf438180aa8de7088c6b490cb1aea0b8401d90cf038e430c6c58d870d2a059c29e81b51abe16ac0a790d1030e355c86a85cd0fb21f7437786f30e721c3c0d3800321af002406250d5a19635d411190470502434e0f78d7ca1a3430c6c590cb1aea361c34a853d0b56088c6b490d10c2a411c8628d84a1a3173410590cd0fb5433e1118d6902a605a42a785551b0a361c30a81a11381432e8618d8b044635a40a982271ae200ec0e281690a9e36140d0866f1385430e86181b5219543364048746a197156485cc1532171430e11690c31ae943266c487e183e6347a37dc6fb0fc1431e403872ea18b15bc2cd47338de61cca3e5c7430a221bec3e550c18bc242ce2d985b5097118fe39888090e75088e31f90b30c7e42a4140828b1ade088c6ba50a9839a357a31fc63f1b1643048628d7d0c7e362c13f90a8a18b18fc6c5822d1aea073c861cd5f044a42b2860c22d1ae91d663a688070eb142a61128d6e8c7f355c0de90a91ae218fc11e8d7d1b1a0bd410750bf861a00fc2ad83308fe70c3401f855b066518fe6ab8d23037a42a46b890a71b060c1c2a18031085e42f46c2866f0aca063c3f9863f0d2642fc39786ef0eee1f3418f858f0736172c2f38d86a17f35c40c785650e2705340b746f78dee1c4a3f9c18f0aca05343f986ef0e5e05ba85ec1bd2177054c2a790b9807605a285bc51d0b3542d64038738a16707546be50b1890242be26a8438a15b0a146b750ab8ff21dea854c21f044e35bc6ba828504fe357c0e78d7ca14f054c01f855b02d142963ee90a38ff21c9a850c541005e058a84fc5c100fe06b284ec5cf0e72201c3ec509b899211fc28045eb8392179e2f385150bd542660a7804702e1425e381909590321c5a849c4510e3620043d54b37a1262cdc59e83eb16892cde20183f7166d3f4e7e98fef05b6402a849c40907fa0fc45b75043a08640f2848c0450aca05c2847c9c30b12298a821d0410c0e410a846c62b0a96193a845c655211319dc843c2e9210b1ffc400876c8b47168c49589810b0e25fa3c4c7f10f11168e2d189370b0a24d22d1c5890b1626a22d0c5a30a261682841c18b02fe351a840c1070259418e2749062a0ff0dbc1b0846ea0fb41e43024387a0b604d4087c10f00490e061c38457070141ee36486e8a0f316ec2dc84b8a0ef122407c50758212042c0125073891203ea838c7bb0b2f203c3d045958b2e141c2ca506f901e1eea836c38b074941ae1cb83e0a0d313ac23786c109711b36275846f0d9a12e2224c44f08921ae2833c4e9067a0e4c20683daa0cb139c2089063867a0f7a830c4e5020a1a0c092905f8d7203f638f87c3104103ce07e845b01e501f603e81aca0bb157c2d685f2a0b7036c0868134a0b317542ed8530a0af04dc8275055856a412a829c60d0c123fc2828c4df08e612f427a504f820e04ba826c4bf080213da825c0d10245412625f84010749411e6c48d870c1635a203ac07500f212e2822c14b02c1) (ReplayFast.packedGroup 6 0xb9c27b86170d3510d62118434a21f136c886c2ab0d55442e3e187c0a1df43bc27a51098ade441e2a4859ca20b17b430f5103888613d2880c5f90bfe14c287fc297138943f6260905121f71eec407880d21f319fc14b8698a1ef136c3564d6f89c635ba87ac8190f710b1627682c501c204ba6b7c4f50f72206438b88171add43ce0a284cf023943be17290e38f8243863e18770a1bb1ee486cc819102d43562718661056e1ae2865c7b920a14326271866105821ae2861c6b92137205c837c8190ed20b92823c2091cb11ce615c84e509821ce46b8880d0882203c3dd84f49b170cf41c24d459a8a1a626c4c80f1019360e27282b1020a048a6bec42108e610cc6bad07120a135c6271867d0e721ae4406880f103535be091844f0d7135a606a80f69abf15bc3674d578d3213d46a2d06f1019348e33f86989a3f1f0c38f4bcf8cea2f363e087c310052f2e17287e18e2e1dfe40c87688ec7036433482608e7319f434c472f89ce426a0b0c03302c11c9e24084d5086d13462688321086d16fe2be857b08dd016e0aa857d00b5143e358872285f315242cd42238a96166a0b7c54d20fe167a00ec5490bc9002e00e8d7d001635bc1458d5f02ae09fc0b78d74823706e408d416f83722f345e8811a82c7055c03b81b90359007600e81631abd007600e82231a8a073c0f08d6902fe355a0b1c01d044635140a581630ff21cf486c8d6902fe355c0f781ed21e5058e0b78727044635140a5876302c505be00e800b1ade088c6a285451b160a146ba82f91ad2064c0b742f9803a088c6a281d51aae06040b7c2291ae100761118d45029600746ab81e103de07b46af8d891a3e43c439e87f90e4e1f8200ec01d1abe088c6a287e10e761c8c68f880703e62f2a00ec00b1ade07a46c4856921aa16fc397400b844635140a5801d1ae20be46b481931a461c8c403872f0016355c0b78d7d0a1e357c0f390cb1a3d143e0b78d7d0016355c6918723100e00746b882231a8a0be46b481930a1e1cec864416f8016355c6918723100e1ce4397801d1ae2088c6a282f91ad2064c0a5823d218605bc0b68d5f0a16438a005c00b1afa348c39188070e72088c6a2814b03c207bc0f690f31abd002e17c8d69003a35c416f82231a8a064c69187230e4a1cac40388090f6e1ce43a3877f0416360c6af8bcf1a3e07c40054bcf9a461c8c40387391a662f3c08a8d749b070be40ac81e5208e1a9e2db8077037606b2005cd69044635140a58d89208e16b4140860f034e35d46c28d8d0006002c2ba85490d4e16642f5834707360ef46c18547063518e611e85690c71348e00e8d710446351417c8d6903261f8217cc2f9039e357c69182231a8a07540ed90ef1aad43660ee90dd044635140a581db21e942a686c87269a4700746b882231a8a06046ab819b1b0a348c8758d86885b0564316825b085a05f22dfc8070e461f8217cc2f91a660bf46c642f985f235d46be801d1ae2438416d82231a8a26d40c082812152355a17cc01d0b7e361c17c8d8ca1d7152486842f985f21a9c07981450dd516fe2df8d238446351400e8d71029606046ab81d71a3e07346af85ab00da069c39e87f90e4e428469145bf844635142a08d7d003a35c40a5815f0e46201c39787390b7e357c2d590eb047a355c0eb90f5a1da347a875c2231a8a052c0d3800500da05b468f81d71aad16fe00e85bf1ae143860e090e10362357a12cc5710c5a0964364866ca1c300746b882231a8a43848758d56a1c335d40ea90e0a1e7362468f90f18b5a43b23f0c2231a8a052c3f050eb830243ac0ed90ef9a3e1cee023814b0e7605c4283850b02be0efc876473b82961cbc398880710121c8c39d815f0a1243b2875cd7d038243aa3f0c7e102b91d963f38764a1db01b40d347f78ad217c231dc7110fce1ca231cc14b030205ba2dfc2231a8a07340e78d571afa060486143bfa16a1c8a19ac7b70efd0bce86387228433052c0b140bf87620efc25c401d844635141108d8b0a8a348c017821d1aea0bcc0ac814b02c61c8c403872f0432007410d8237048e09246be8d570502357c03b863b0b7a07446c48d1f0ad2011c0ba401d844635140a58545005e058c39487e70e22056405a80bf018e008c008801d179a2f44215842f1b060cd431c8d5e866b06c431d909f0a2a16fc19a83bb097118e62178d83044635140a58545005e058c39387f90fba1fdc2a685531b0a361c34a8639050236240ee8d7c8fef10bc6c1842b004600441118d450a8a0cd43fb839b1b0e1a54872c5ab0ba11fd62b885308c7706c40d646398c0e43b2311c6950b990866691821d1aea08846c58639044635140a58545005e058c39487e70fea434c10c862f0c4614ac28b871102b22f345e8863b0c7a10ac2178d83007a0ccc19a848907760e1403a90db8682009231dc2231a8a00bc31b80c88c73188c2928517044635140a58545005e058c39487e70fea18e431d86930d2a10bc6c38d83077a1782869c51f0a2e166a179c159044635140a58bcd17a235a4179817f032e355c6c282490aea05f400c80590436088428b862d1a46362c017854502c61cac2cf87b7068e41fc3bf8d83219b0c1c217831c885b006410d42f385e609240ac90cd21b6006402a821b1a3e087428b8d75085a1c8c4038739179e357c2cd90d2a19b35a417982231a8a)) (q (ReplayFast.packedGroup 6 0xfc41ad47ef8fe21fba4dec6490d5d26ee3b482e88873108c2698438936f13945e5476384f21d8a4dac675101b455c406476b9b121daa492c2bf0f83138c82f40fd81fa05143e04119936619d207ec0fd02861f0207ec9c3137e11ec26f87c1136a03f408c82ab138a130427a87bb101e203487c86330c6e43fa07ec9c3137e26d407e9171136e24944e282970cfe1e84319863722ea26f2492c0fd0cd213ac4da86870dae27044e1847b09be1f0409b892508160ac408284f90f72180c40c89bb0e2e024c0925175884609e42418235214e10ea4e3c389097126de4e189bf136a11ec26f89c70caa1a0c15986b9228a205c4e288190f72414427c84f5137a12ec211864b0872120420389b6a2e303f48b882d1138d45c615689c3137e11ec26f80fd0caa45144e286830d72205c40c87b920a213d44de84bb0846192c21e90a7046a091c119514589be130433e91448f8303f48af87c0a2af203c3fe47c1a2ae03f413d916f137a27048ab80fd04f603644df89c308f6137c8b889c5098213d43de88010f0e1f043e188030c6e03dc079848900be26dc2c28405225f44bc338505fa0be048a8b9c669229d45c68b89157054a03f41628925020a26fc4e1847b04f60c0c36d89c7057e1a0c6b784bd22de26f28b8d157058603f28b7c0d922db120c07b514f89d61b6c8a7516b884218dc2195169852e0b928abd15701fa457e2439150a2af26fc4e189b508f6137c8b489c5098213d43dd880f101a457c87c848322ad45a68618925138626d423d80fd22be120c24489bd136e41443dc87bd1032200438b878704f2360c079844d00be101c1ad85851381457e07e915181b209e407b50c3820e454a858c6550566430a82bc1230fc31f841744d5789c61954159868304121ae44dcc77f05cd26ce2cb87fc8f4f19546b840fda0ae0a7407e47a189be11ec2608d5681fb415c0a180fc8e3f108c85840fd8e3e26fc26784e722be249482b89b3090e140c07e80ff02391c7e8af892509ca1c7c4e289c308f6130427a87b910321c5c3d0811d09ca26cc07f91508f4326cc38f89c522be24944e1847b09ca130427a87b91032205c89689c70f8a1dd438487c10f86200c3dd880f0f421e9c06890570cb2135426c89bd1372108431b843108a219c433a8313062a0cdc2c08269136e03cc244805f06fa0f8c8b3c0b30402459616582fea2bf415c09c916522be26fa8b2c10720ae04e408e89c308f6137c38f89c5098213d43e087c310061eec40787a120ae04e44d9865909aa13644de89b9084218dc2188675062a09a44db80d5091203da8b1c421062a10c23a8c8190ea145863fe8674a2bf415c8aec4cf020e13b406a8487209e140c177811ca24f135408e471fa0ae050c38f45f98bf244ca38fd0570e3e26fc273848722791c7e82b871f138e1b6c343911f124a415c4d982bb05963a7a38fc4df20ae0a9426d915d124a04744d982c101fe412c38f8683224d457682b82a509b6456e083811ca2b343643fd515590321e9c22851338cc6199c298511f827213ac88d82cd08da1b42837c2b520de444a82bd057028a447c4df50af884642ba88fd057136a26cc09b8925056a270c13684df08f6034486a82e904122702864c49b219143fe4de90ef8846120c21c5057936626d482b8925056a13944e1826d223e271487780ff20aa41be38b829720dd43be88f90ff137e121c26789b3136a415c49289c52266270c136865922aa19d423b89bd0846047421c822921dd45563fd88190e2e444a88fd0ff137e139c24384cf0a06415c49289b3136a1b6488f50ff936626d482b8925056a034427289c304da11ec86a82e522aa43fa8abc637137945564d989b520ae249415a89c304da1394068847b21aa0ba432c84db1382455407f90550e2e20643fd87b90cee186427c5155936a26cc4e1826d20ae249415a84e501a211ec86a915505c943be4da89c1041e082472a47738eea1dca82bc4ed136a035482790ef099e121c281905705aa1b8a877d0ef137d43863e0829721c143be4e1847b09be13b406a904f055a041c4d989b504da454c4e284c1052e43ba8a9c4db05560472899c9c30c6618dc8995143903e1e6e3f8879aa0af03542769057055a26cc4e181070cb21b644e389c12286205c40c9152a2ab0a5408e514389c60ab48a15153841226cc4e1826d0ed20b8c14a90f281fb1b7436f89c701fa27128a8c2bb2095453e34386d0a29b192c26986aa81fb139416080fca29709f40795149853e09f4182514789be196434182bd228b1ae486e84f4a2871a0c35c513d8dbe44f28a0c5850b963fc289fc6d9227b1334281513b88fa44e62c28676a26f014403442c5820e0b12278c479080a13c289ac5750b3944ce88a89bca26301d4012512f88960d6a896c67d219144ae2718661057a1ae2894c3151d4103f633e80fd2095449e3e188212191449623c840709e5440e3b4877110321f0c38b87c12206048a390c7750e411d564008754a247172c8205121899e445288fc9c70d06444c07ec0fd21912f2e5e58122a1c3438417250d58ed21dc440c87c30e2e1f04091849109e9426e15b909b21a91dfe3bf8816a23b13ac166812f096e1b4288dc4eb059a413a87ad0f50e2d4466347868d0a61445e38f90e105cd44562118438a22703446c151118982137c3b487b91016) (ReplayFast.packedGroup 6 0x282912c5b10bc9488e31b84bd08e613cc3de87b301ea03cc230846708d609a44e28674a44311a41f0412f85a604ba1d7c423097210dc01e83af23f1487e04987daa43b00f419851a58f2236248d2521b80e6022a90cc46d025d46be33491aea42f041c90ac0e1059e04ba909c78706b1469626291a5023a136452485cb24230ea4907c4970d2d4836114811ca38304148e052038cfa1954901520b8f361c72904c5970f22136c218863305561abc903c5c5075548162278674a40717bc35b520189320e9210bc665042e18c28ffc3c723fb125c35b51fb89361ae28fcc0750115432684a90d9179743245e551f788fe10e28fac66905a21b428f9c6550fb5352604680931a9147c62d285350b22173c3da87cea3df195435b51cb81ba472a8f6c105024147ae34191e98caa1ae28f3c33d07b547962408438a3c70aac35751bf866e0cf48df51e18caa45128efc339079146fe8df8a4aa3bb19fc34b48198c6e161489740e381c620628edc6fd0aa6155c35751d9897a18dc8289071a0e210c28ebd0dd09e91eae3d58820a3ab036c01251d38caa474633e86b8a39f172c30e51cd8576048a8e5c215018147262ab8330a38f26cc21851c587260f628e1c4cf0a01470634182bb0f8146fe1c583c8a35712641e4517f8a7641128bdc4bd0c6e13cc8388432a2bb036c0605147887a42fc11a450f8a1e084a892c54d066143b68768670a2072f3427c50ed88960d5a86ad0950f7213e2850c6870d9d42461c583c6a10717bc1e3506187b6292a826c039086d35f607189b580a211ba40cc0dd0049203e27091aa9013137c8264807898226d2400c4df21a91ffe26f9102870f13b41c347f9820a45fa3f8c47522f51fa625e8d7c8fcf11ec8a347e3828645723edc2bf20c11f5e26f912482c3151c0b047c9829a43b23e3c18921051f0e0c890908f6f052c850412589ca04920b6c14d02d913e626f84f8842705441094171829a05c20bac14d02e9069e0a781a686370c1c18d431d860e0c7218fc307063d057e0a5815e879313841e44433884210ca218c421086113de26f84f68d73138c35c412989ca04a2090c4e50241049e27281268d77138c35d46b789c61ada35fc4e30d7d0f3e27083ce879b13841e643c789c20f1a1e5c4e1079505760a5815c8f571f0c3d547838f861e0a3c5c7c30f151bc63fc86f08e1f1fe4387475b8ff21d6a3bcc8090ef11d8640487608e1b2024386472590121c923dac8090fb51e4e3f887928e0f1fc43834451900211423d9c8010ffd1e36407878c8f23203c3c847a990321ea23afc8190ebd1d9e3b387e88f631d9c3eb47818ece1e021c8c7b707211c063db87008dff1edc37f475d8fce1d72388c7e70e21144640385108ddb201c37647af900e1f8a288c7c70a211eb63e48510893b1ed424e47ab8f6612723d4c7af09391e363d8849c88a31eac22847838f5a114237cc7a908a10e463c6839086771e0c19d400d8df2003237ac6f500191bc6378800ca37b1954492c683020a24928ddc56502e705340b944f189be13c28dcc0d10247139409144f389be13ca8dbc107026e035409746bd89c61af282ac4e520a9357e2758d5ea2bf05148af511b8272446a393c4230e4d44fe275913ea27b139c89e442d8af610b2377c0310ddd43c60a790f0a10313b4840506b89d241aa196c30d06590cce18683328c63109c318407d82ae01f2060c429018105a60a9816882fb05540be450389ce140a280c4e70a0113fe27384fe887b108c21e4437884610da21dc42308750e661888398865f0c341974331861a0cc21edc4e907b514162738504835b055c0d643dd89d20f721ecc4e907b10f7e27483de87c313a41f046d789d61b5a367c4eb0d9d1b4e27586d28437056410d413389da04ca827c4ed209d04b6276812c825f13b4097413189da04c2368c4eb0da11b5627586d4a33f12148cf42c582720b128b9c2c722e51a9e0ab86a6a13f055c84f505b89da416a8dac0252367034c07a517b87fa45ea8d8c0e1059e04d62768134a35f13ac046809314960b4419e860307c212cc36b51ad867e11ba8d5c12109320f228d4c38b074545668ac8674a34f152c327851f0b35469614a8d229abf199c6af51a389d20cf423751a186ce11ba8cfc4e70996104c28050ad840e187a3bdd0ad0ef5467640987958f861e528cdc7a5102546662a7859ca32f172c7fe44f589be13d24dac47b1369465613786590ce9464e265840f078126d64da8698a32309e48b742e3a10a0b8a3bfc77f05d1463e2218716a31b1da4173518b8d161a242985189894e461e25b86ae8f0f20043c350b189c61a0c85851858cee1fec40bc81909c6205c35c5183979a19da895c683225535be6b7844308821f028c0c66909d617b416886d6a2ff11ec34182bf1add45f613786590ced45ee2c58061062a0d728bcc483087145de27684cd090e04fc281505789ca415a38bc4e505d21da43b6881910021c5c3ff812322eb113c33b51718b6244ca8abc5870b16298287fc33906b51fb631087ff10021fb282fc0931495412e38b88190ff619da6adc05f040e02c26a4d067149510e6325843897971394160904a938b194432c846f01b228ca4e1c46b01e91e963e187a48eeb02cc384c7750e1127066c88d49030a356a3cbc8190f2d134621184d0937f162c23e80610672))) (q (q (ReplayFast.packedGroup 6 0x497e2609170a4bb12f42795237a1ea4142917c2950d3147fe2368134a39b12f43fc4bcb903a2f2a8e0c4bd22e3041415f86831add356e32a867494ff295c15286870db6136c3568551229e45c43694a578db61a1c26d82a50d5529562a885b10a611eb63d683350635294e3dc90952349294606890510f72425408291cc949b024c91783ca9497024c53f4a4985860c02519c2190bfb1e0439645f78bfa17dc298487f8aa60cc237cc6cf0da217b4156923707990d7651986f906ba356c2648487086e44542ab8a4910fe0cc2524c4c9090e445421b872f06520db4079808b02164832519c35d1ab61be449fc4c9090e1cbc1da84368df31be46ad835d090e44fc52b8a530caa454c8af8107146624fc3c1c0d123811be637c893f01aa1e0c6ad835d090e420407a80352435291e40586969367024c8ef46f994aa29343c18a490df211dc52946f99ab60d7424384cf0a02130c92e8a4b0822291c52883150df2112c52986370b0a10c44d986708df30d7452885cb22be28cc06884e5098610848ff8a53092e18dc32c86971b121be292ec38b09ca130c2108d5b06ba121c26781050a020f8c52885cb075219fc3d4878ea4af19fc3d451ff86ba457c51980d11ab6121c267850107c61394261842114a6196452891550b961e3c1d44783949a10846ad835d090e132c8cf8501148e0f8c207847514a2292c27083390f0644fc5298a570b0a19542f792570f3220748ff52578f661e1c228867706b6032c1349256a46f1e7439081248f07293452a80871ab60d748cf8a47090e132c280840f14960ce42708a5108ea10848af9237146624fc0688a530c6e161432c86710f06200a92dc451103948de06a908101ea46be02680689ab705141ae4a4fa35e04821d7c72110090d761ae91791ab60d7424184d5075e293c07980f7209a417e06b8068949f293c1d78a4708f20d7426a8483222a18cc52a84c1080e13cc3de87b3246e294a43fc4d510fb00f421b43af86ba135424191150c6610dc5278a550982356c43e887f09a20ca4524925b01e603dc02f806506da0d8c23380d520ea0ebc49f8401224e19ec14a869920be1c2440a525b86ba120c2688a4909aa10dc1948d5b149e21f443f925b00ca0db41b180e920ea1004045807900e604b41ed893f1496024c6d4525b86ba135424191151ab621f443f80f501ae41d49064d5b86ba45e46ad52598f6619d26adca55149e13041ae848301fa135488a86331ab6291c23c84070fae1ef43d98787225e294a6adc35d09aa120c88a8633026e24fc21b80fd149e130426883291492100427b87b90f7a1f143cb87b30e12356c529847b232a28cc06c827901f2017c1b6905ea4af017c07d5255867a0f62929c497075149463d9878721d9483e2e5920f0745493e409924da21613da925c38b0f51492622c846d01e9491e01e832ea48b11b407b524381260492920c339212148fe09a809b812e026c012523d89b6461e8a982ab230d48ee26c9239a0ea0472897c0610b1644ba91bc2690cf2162c07e5235879a028c30f522b88ae11ac07c52278cc24742407c08d014644141f0435d949e203c5238a51080a293423984bd09e61efc3f787c50e121ef43c380fd00c20d72911c60307c120663c387b310310d762c4820706ba0d6c058861f062a0cdc19c808d0bda2924525839307c148262ad86fca0bf022c055807900e6417a8f6cea71c6e0614710508d845e423411a51bf8f361efa8d7c44d079141861f39090a0bf024c8304d5b867a417c8df480f94a212245278a4d097a11cc43e887f0816203c27987b9212a356c8d780f500ce01948dad07522a546be06c80d5146624fc8d2c2bb22eb04148dc4d5b949e29342398a51081612f44078a5309e61eec244887d10fe295431b922300ce019483a91a4938b035c8da480f949e2944526840b097a11cc09b84f3127e1f143849227101e356c20d89c500be03f410380b2938b0cf4274880f149e29442058a5308e612f427987bf0fde1ef43d987bb22ea2924244868724120c4c1c18581235e19c433c89c504d2118483b51af8b021a1c26d8a510c660aac35785c5245a18826adca4d101e293c5288a53081611cc25e84f30f8a1c243de87b30f761e443dc879723da03f410782070b0e45f46ad8fad146646bc37451ed949229442058489246a46fc8c0c37f070a35262a689c7807a1bf2407ca4f14a2102c23984bd09e61f1438487b90f2e42546a4880f2456271a407c40d149648cc52b8687101e11348f6480fa466295c1e6880f2302034451949c7949e29442058a5308e612f427987bd0f661eec2cb87b90f2e42544e391758ff2295a4e3c9c714960cf41c9860307b1271e34384eb1a92136c244887d10fe271c2c0917506fe0c4c218863305560ef4357517588d60cdc83b880f04d245d24e3c381070a0c9419b845d068241d44e383c8a44f293c5268a510816294c23984bd09e61f1438487bd0f661eec6c487b90f2e425409b8a550dd618dc8ec8313244e29242e591dca44f24fc6a4922b127e35242449227081a292c91b83830b0219c4227844b101d48de235833720ee203c1349204a44f489c6e55235891202340498a4b067a0f6c1bf838906264122919c5ef24630f341e5844d245f1264090522d840e03f2915cd5b01f948a62f686d6a44f0dfc0418341067a) (ReplayFast.packedGroup 6 0x24bc27c482789d6139c51281050576209c497c47b145d209e27584e7144a13a47e08a128f9711cc92e465f88820fd427c46238cb613b4273893309d224bc1fa84eb12761a0c311892901120acc49684bf071613dc3dc879721b20f2422586b88c47050c311465b8c46029c0a18c3709d213b4044865b1252024c4f0465b829e13a427584e709da320c49d8827126624bc4968683056612fc1c584f70f721eec86c87910d721aec83683a90cb6197c2d690f10a7e1f2a641c4e909d6139c04981050562284c50689fd0d0612fc6b747b58f6a33ea61bc623186e071464181c709d2139c23384ed08aa050c040808922ae323c20b8c9f18fe03e4170806512522784050809317c1327e6418c97095213ac276849f045609e464f86af05ae1a5464382dd13d54b163d88736a2af13a427680a701522f845e18c39809a028261bc1b5037a31e261ac4ab093e0a9c08e47b59a2e07bc638462382ce06d40e381c5037a305461a8c251832455c61082e10c4630dc3da8615218a30ca3dacc19184a308417085ab2589188e2d5860b04161d1c3da8285183a089461c853d0c454b161058745216a069c036828117b207cc6145157984a305410f82851839453e1df81a6a1ef43dc66b8ca9032e312288fc4870a0543de87b8cb70336311a87bc193034231526b2c197033a359286ac02b2089423e1b690be9fb3141c28585ce9f83024c1fa90d502493eee46e88db00493e2e243814901ed3dd62d885e09ee30cdc2f683e09ed30dcc2a6803906653d7e23c84f89ea710fc22684f321ea048a797c47d0b0a49421e3c3f30bde3cbc35b8441089613cc8df83c69e5f207c410879b22160f1c21f84f28b6f00e42a68373066106de2db8555036e1792776c5870b0a27d2762ceb71cc6185475941b3854a1b6c0d98eec94ff086c11941b383663b1453f85270a320a9436d827d060208342f246d38da63bbc767818d1a8d1b4e369818103323562369cd7303063cc20d9c6870db63b1453f914f0a321b4c2ef8fd90365198e3f787be83673b1453f914f0046198c8b9821b03660a9436d8f631f7e0a047e24ee989a6135c37e4ec5854a453c33386db259e3b1276ac3470b313b1615281b31ebe056434386db22e63b547628851223e4b1c4124ec582a605540ac819703163b1276ac2a50366055c0ac81531ea63cbc76a8ee89ea70a940ac81b301fa3da47a9820d1f153da60ac81b30db63f127a9c15702b20a041068f529e5f3d7c0aa8159030a066c13e8f2e9ebf055c0ac8fbb1f820a047af4f238aa6155c3544d4f9a9e065c0c581a31a71353e791819d030a353a791d2cb1a793c8669a8e390306388a775c0fd22ae423c5494ed59dd60a0476a41b38db61a1c36981b3054a3c8c0e981d91e413cce23d83ff25013c867998f2083671b6c34386d303660a9496281d31ee106ce0d98f750db61a1c36982a51e46074c8a782a50cce0be47b44fd982ae16f47ec81ac9eeb1b6c1528eed8d0e43da0d9c2a50db61a1c87b86870db61b4c0d992c50b62453c7ba80fd031e061477682fb1c394b86486858511994b7e1dc841aa58b1b6c1528f229eeb155496281689daf15540b441b3854a1b6c34384db0d5a3b5c0d98f2384fa0c0276bd173229e198c33386db054a1a1c26d86ad25c20be435592df25c63b5c790cf2304fe3c8276bc6ad1ed23dd411f827f1dae0614428885320b14b8e15286db050a0a2c7ee4f33850a0a2c79952e182aa05f400d9058a5bf06fc1158300a5bb0a147ba52dba5b24b6c46883ff11894b6e20283f911c94b6648488cd07de23ca7ecc02122653dc6145827f1ed93da67b8828b04fe3da27b8cfd9050a3dc296bc7090f894b5610681caa5a709bc96452d1829244f2967d26d0b353d560f28f54a59b427c2de807d09712f365e68676a597064476152c988f6161c8c184f4a58f0aec7e252c58026005489952c38ae219b2960c47b09e94afe24684f2a19312fc2794db1897e0ffc27947c1814636c2160c0d10cb211ec16087c1219213d295ed1330a6217fc367510388f610148819138a577125c1e352b9a0b21ab295bc0a31b754ad61cb802489a3120426852b389020e12958c0c10049043e06d81330262037c08752afa2661b52956d1190bf31b442fc86d2a55716443d8872ca553041c953c4d902394a963419272a547394c72b82851c814a8638c91a4a53f116c2358382a46f48dc8dc529d8a7641141798170a5370214012515d8bfa0c6a086c10d22b9036e06d904e979f2f3c27a529989ae177c356529787aa106a94ac38b0795486625986d2a3ab037c8ea508387f60e2c19c9082a23b1b7490c850308b2116c88e5219894e12941669219059a1b42949c5cb0cfe1a6a948c09f0261046618a811908614a3e29285e4a4d749ac094528d8d1e1b5a945c48f09e94a262618432a50f15cc2b8846ea4db152c9365285829e0582854d0a9053149ce93984f2a2b319f48ac86b8a507195432c8adea50319d45e6cbcd09e549fe32a865915cd1f06248848f0f8149f62428502a4f70c5474c5279881613da393c3290e4d49a6934837ca4ef1bec2e75275a16a069a939c8170f7149c631b8674a4df362438c400d8f020032936c5490d511dde2888776a4d7482c1e650c9a1921ee2934c0390df9499e18884b8a4cb1564327526394a613d2930c0930799)) (q (ReplayFast.packedGroup 6 0x29c5ec80eb17c91d2661780eb19a9159e27484e70c16183c2b3841d06f2344a2fac2dd05be3332146c1bb0a120a342b3820b014602a45f68ce305ba079c67b45678c22182c683428d811213a4273841a80e306e40e482010c46072c5dd87230e56431c85a87af066a1d24038828d09d213b42fa80a301522fb403980a1008201543b08c6c89bb16b40d3428d80be13a423184e708aa4b7c1bf407197c200cc2a385c5051a0d1c6218070851b159c18d878f0c2213741dc828c8f1f13a427385f5051a0fc42038b908beb13a427383b9082d0a3627484ed0519159e27484e709da0e6c20b828d09d2139c20083eb07fa2d0a26ec4e909ce13b43088415051b323c5e885ad21e2069c5f6806b187101c65f08347063a0c6c21084c3073613745f485ad21e2069c002807100de1d842b3861107521e3c3d4828d0512337c5f381ed18c9159e26e8a2f07521e3c3cb87a90d0617d42f8856707912fa65e18c9306f2323c517c401145d2f865f585ad19151d265dd803d077a154c3a68331068e2f846218748977705745dd815e8e93154c01e83bd06622fa42d687230e5242d438881a700062fec3a44be1868e310c5f485ad00562f841df815c97d3324c6018be8988714ec307855f2556057a5f0c34700560574394872d0e221ec45f0853b180f183c602c55f0b212f865f08c9318070dac0548c8e97c310ac5f080a9180e0dac6024beb9916338487881a705022fac0028cf50ec207b46344bfb807a0ef43a6833108562f845f4cbc306e6324a5f0d0d7034d2eee29d85470a66009c015802f18060ef4198874997760dcc60345098e921d1485190b502ba057c001802f0a12150460481bb034e2fea413c2d90dd11ed627584e70dc107265f081b103722f846218723216a07244138c5f0f6a1cec62c8be903be33f262cc1dd03b62fca3dac7b518b1317e64381dd19351ed603681a70b56070c3da482798861c8c85a90c7104e16b487881a7000a1d8462ccc5903b607545ee4c5997d2075c6334be1839206e46568c5918f22f8439190c7216a317c66081ef03e6318439d8be298bf16b487881a717c600140f6876118c131660e48cad037206ec65e854102be1c8c86381e703c207a45f18c61198228460238760839307240d88a1098af011c0b64a11839206e40dd8cbd0a82057c39190c71422318462b84eb09da0af415d893a98af1c4c0b68569008e33040f58be2942306ec65e854102be1c8c39686fb0f5e01dc0ab81e503c633045f18a1118ae32ac27484eb04fe329410a8c59057e024c5094c5989da20a494d4c578b4a13b40be855d0aea32dc30385f1057a0afc4934a11997a169465584e9095213ac24f801902ee09fc652821b0c56330c35786950b9a28c42f78a1083930724655828118f12f860ae802f17f907260dc8be10391310e0ae815f005e15040e18c0897c3209c5f0872302be15041408c5697c316b486390b521e20a040d38be7000a075c3b08c64904f083427484e70386325c2a085a502be1cb437d88270ba217341cd86090836323a413c4eb09ce1a4c3738ca2839306e44138c430392324c29d815f0e46431c0ef8be103b2327c62f4c4b808e05c20e4cc4b011a1cec0ec81c3039216ac6384c4b9896070c0ef8bf098af070c6744c4b8b8a16ac0ec81df0391209e4138c4399360a04675482789d213ac2b786050a2a166a0e4c1c905022f9a0e4c06d0e76069c638873d0a82428c0af41b98c4606e462181c91906316462b8c47038207744138c4a98af497410081cb05360aa427584e718ad49762b784e909d616c43024c83990608349638c4d24ba303a963c5ed09d213b415681fb03ee455e03980550141315e3738c5a8ec315a40b841c98c4606e4621876118ae07248ab8c0f1896209c92ec2f718b530d60a18c348baf175c29851578c46320e27584e70dd2316a5edc07301411d8662a85c50ec20a9c625476198860a540e5882703ba1d842af8c58904f0a04626476183aa07740ed8c3f18b22f6c84c863f21e106e631184eb09da06e40dd81b11896315c623882719061d8416c82dd05c23134624906d84f20b5a3b0c1bb18aa06c462381b90ec1327e023856502e11d8662b8c4b18b6185410587470ec213ac27386e10d260a62641c4ed190630fc0f281e118b2313430582bf1269320e64f8c8317b5327e03b84e909da079c0f58c4d18b20b74305856904161d24399817100820282641c4e909ce028c0538bbd18a630de1bc841c904f188c0d881bb037213ac276893b188e315c62584e909d6284c61b8c590b4a182c4138c3f03c6024c5ed4c3788ca13ac23381e903ca30dc6264623836a188a61bc2bb05ba276c4f6827704c9209e27584ed127615a42f887e50e66209c3894a2f89d2139c50683eb1401197e0398c388c47071c0de8623197a07146558c3709d212a4276849f0cbe28bc11286af19861a5449c8093142128be655892f850a329232fc1bd0c4607146558c3709d2119c276845517c601cc050804d0cbd196e27b84f9091a196a32fc285194a087c07c465b887e0f22311c65b09ce188c497865f0fb61954510465f820a0afc09290950f7213a43ed84410cbe13e4200808913f924be08284e909d6139c2338455144a284c1fa882713b624bc3dc87c5212a1c2409280ab0562017c4f6827701f124be27584e7144a) (q (ReplayFast.packedGroup 6 0x2f8c0ee81cf03b606f40e18d1919462fd468d8c5b17fe302a5f1cbe317ca34025f1c041041a08fc233846517c6010410682a70f6a09940aa817704c208540428081004a304466e82db19e52f96020820d047d2f8e020820d04f208fc3da8d008c4706ac0d4817b0c4605f25f0c57902f92f661c5867d078d010661a804097af0de40344bc38cbe07ea497ccff0d2a33ea020c2a7008231244978bd7178632b45ec8be317c208940f08be497c72f6427684eb05ae43dc5fd854b02f2166a5e1cbe3008231245eb8bc3125e2f840f0825717cb0a9c6128c1d050a30525f1cc49125e30a25e1c4eb09da0b5c5e18c6497c324bc5eb8be100812f7627384eb17d12f5e4978c4909d613b413c82d7185124be62484eb09da24bc5eb906d19592f6661e8c5897af24bc624804109d613b45ec827901d60b5c5eb8bc90aea065462681670b352f664978c4909d613b4836804118ce06240758bc8925f0a9c497823f0f1d24be0208c49054e31845e1846708aa24bc07c84ed09d225a4273896d106220bc255849f08aa472c01a808907ea311c2db896700ca10dc20b8c031a092f0e27584ed05ae2f64656492f80820a9c6248c6109d613b44978bc305ae2f666688187033e2fca5e1c04108ca119c5ee8159042a2f6466882650326067c0bb8c4d179205945e18225188e3da44578cff180210bc67a4bdd88ce1194131817702aa0a9c25584eb09ce127c22a822f2396059462388c3116645c418684bd086e22ba5ecc04108ce115412b8bf7178608945ec80f917d63da45f2842f17c6197c5ee4be599a6061c6344be389d2024c5864bdd97ba061c5f2492f80820a9c6248c6109d213ac23384ed08aa32ac65682d7125e095c5fd8bc3044a330c07c8bfd1ed232bc2178b0d0cbe024c5f1492f89da13ac65682d708ca119c497826298c313ac2768c63195632b46548cb705ae063c630892f83c2095c4978c7898c713ac2768c6505ae318c0f0825718da06846728cc9050a324a636cccd18fe0a146634c6398da318c0c58cd698db061c0d08c6e98cb33440d08cf897c32f8460c417b8a4205ec0124c5f8aea05f262cc4e709d61b946624c57809e01340fc478f8f1e33ca624c7b5054e312413c85f498931ed4156846508ce304413c826504c205540bb8215010a311e0408024987b12a427584e7093e30de37486aa982313ac27688c3057e20c2601c96b062a25923dac4eb09da1ed460182bd18130aec4ba4c038f6a13ac2768953057e2aba0bac73d0ad2011c399817497ff43c439e90a30f6d0efe87883bf04312fee5fb8ca9188e06046304bf797ee30fc0c98c6297ef061c0bf8c4897e7319c5e48bf18aea2fbe027817c97db16ac0d34beb97fe061c5fb4be98dca30f25f3c5ad24e92f86608818718412f6666d818718e92f5e5e481a319f12f165eb8c61178a060c6234bd797ae05fc0c48bbc97af2efc0ca8c3e97ab16942e74bd1878a41725e3cbc717a230fc0cb8c6e97a3062c0bf8c54978f311c65b818518c11e0e33087829787127c22a822522292ee61798a108beb17d465582db19511ed615984eb09da0abc15889628f1f33741708cc48e9313ac27682d68c47006c298456792520afc4f6428d85620acc49d41c9808a1d820dcc23d0e250106153804080e301b40d340418c4606e40e48071051a00ac0ae8723218e1c943a38567037601dc0204509808a05ca11fc4eb09ce1ba2020c4e9095213b424f80a30a1202840f581e303ce01046398cfd02da08fc11e8ccb19b2088435787b51a35142627584e717e6142410582d90dd22fd22b3c2010296072c2b3874924ba1e3c0518bef0f862f723c7c0a909da13a403980a1008216c427584e70c0a15740b88bbb18d91d2627484e701522ee22b3c4e909da455c2b380a317e50a3603881c9040206e4311828d03961d2464d8ceb17ae197c5f9873b18e600d427484eb09ce13b43c78d150a76057c3928747050a0a046658cfd04ae0b5c16c820b0c322ee696f8d0a8f1f013c0348379014e342a32fc4e909da197a3a4c4e909da49743a48c9317a61e3c32f8bee8f1f4974672873b18de07bc1408cf88e9314ec0af87250e8e1d245e18bc70f1e2ee439d8bbf050207bc5e4478f89ce1e3c30c800b17770ee494b478f84160b740f98bc88e9313a42768567145e197c29d815f0e4a1d1c3a4878f041528be27484e725bd1e3e30c8c8f17da1cec63645678b6213a427585790c090a360dd8071039206e43c787250e8e13a4273828d04161e3c39190c70a122f5c68b86150c2e345461b8d0a8a1313a427585bd03ca18140f5855d0ade142430a8bf1189631c2284cc6f18962fba146c28d05b213ac27685090f1e0b843918bd11776431c0f382d703d22fcc11b8c568a1333ac0f48cde851b0b742fa8bd9178d01c60e481b909d213b42848071037601dc1468567041628bc05081e7009a2f2416e8bc6945f06e40e4850900e206ec1468567041628bc5f08bd505ba17d45ecc0eb18492f562b3820b05b22f545ec4be185b22f1c16e8bd585c22f422b3c60b0ace2f525eccc6503c2337a517ca2f05e61e3a5e8c4eb09da2eec0f082d704f2318a5ddcc29179203ac6684a2f8bda080427584ed02d615a4508871303fa2fc411b860b05ae0b64105478f82ba057c017854118111d263a48be7014e338a3a4c2e10e92) (ReplayFast.packedGroup 6 0x10c49638678a0e30fe418a907109e5459e23d829d028609f4079805f098e13d43e287090802459a968c4831aca449c67a9074979f19545e752cb87ba0f8419e841ea51b3dd494685e08723131c23d84f508420e4431b87bb1b121ee427284c7020a19fc3d492c7873a1a5a894d129175226ac963814304f645bc5d08ba9073645442448b61248e0fe418a841f1d414b1e25f8aeb257b11ec93152b5a17e10f2955c40121914a6e35681c322914a5668d925382a608ba894c14324a609ec8b791291342266c82887bd0f0e050c13d916f13364544244897f0fe224d2894c14304f645cc8b7839b22a21224923841f24ba2e645ab83fd2251497625f917116c62e8c1fc9128a4a7494c4d084bf08f613d43de878724b94a4e3199275890642ba92ec8451086050c8bc915304fa266c0798109021600d4012893500ca1fc44bf5253a4a62b844838909028645e48a9827d173203cc084810b006a4694012871b143e01943c387f116ad494e1cd84bf08f613d43dc909502860a9426d915304fa1fe425b810b01e6494c01a86db0d5a45240e1808a836f136c0db86af0d1601dc0da81aca4a74694576514789b6192c8a35239810a0a9c91c52458cde0ba2921c4c7052e324c903c76b05cd362e24284111b15476615c88170886422a8c7c1050562463c8c351cf840603f28e3c38b0126048490583c88fdb1fb433b519b8ed60baa8c9c2a7099e1b6434386ad221e17542ed86432579461e08282b120ad44e689c8e90a2f7123c92948178caa0ae417490570ed2126c40b515785661dfc66451399ffa13f47f5511d815e1c0c87bd09521b2049424d91e89bf73f3c2178dfa9497292c4a850e9901a1a5a7e1c15700ee00927dec6590caa2aba7b9c7a90fd53d867b08f731f860a147ed4f619f7a3dac13f8f609f7b0a2c1408fbca1af0c3c212846ea0db07640ea86d6a057313424191c9215d271622d89c4a053114c23080f49f8f145428e859e9e9b034c0604f3388a6118407b4f1388b249120bdc17b02f93b5e06b805c9da305640aa82628d43136c25b86a10239270e22b89c299b70ac466d4d91870a0dfc6b8c54d0df935be0268d69806a01a26b2cc4d09aa120c857855710fa0cc26acc20313a5353e7c18fc7050a3fba68dc10902b2086c29590749a331224626836d01e9345e37185028cf31084261878c8ce719cc22086789a2b43646644d138caa342e2f786bd1a0f450c94a4d05898611dc2c28315238e19e2680c10524ad33fe11a822f0c56086a67ec11d054e022a67dc09920d533e610280fc99ef20ac416802499eb035c03280f499d7481c91e4ce385660a5c6714ce58caa0ae46b84ce38caa130c31b8d7099c31214208850099bb133c66e4cdf898e18dc18a90f9233610c266ec47f2229336e15782b312c5310e0cb8c4299b319649694cd7898e4a4a66ac4792271046e0ab811a82f705540bd4cd38a964312668c19b1ac90e4623991d886770c2c1c8430986120cea666c56f05f104be070812e82c3052c0b04bfd88fe2ff25fbc14517ed332e24392d08283050488e4cc98d060acc8f44cc784f603647c54cc58bde4aec35d4cc38cfa0ae46b74cc1a22e049265ec3df07ba0d1495a4cb7820e04dc08e4caf89e210143df8cad8fde1882655c42321d1329684a84e50cfe360c08284470f51328e09b8d68993708d4117862b0c9d325e1868c34878f1a0c1e34c93852e4a4a647c2cb0365322e48887831129321e40d8d890d2d313626a8c4c99070c34188919298d318dc81e49c198d227040c8819d1da131fe7e88fa7030e3d0a63cc30d189931d634884b898e7136c325918698e340a47d3860b205531be32a92a498db12dc3564c699b223d340c18f1298cf12fc7994c3da5c224223e3cd4f187a1f1c76781951ab13196186830f09120e0a524c20d1491318e15f8c618d72316e227812298b313ac212830f182b19a460a4c55857e490a626c483086d312634384eb0622109426d8107097130fe3c987be987b353c6b58ee503063caa61ac4d5086d305606c846e982322a418a88ae981723bc46c8315120930067ba85e10b661b3a5ffc403239d2ff626484368b7315bc2dc853097f7121c89f4bf7899e447a5f4c47b22f52f8e86e912a8e9b00f42a9874c97bb27a44f1863713d52f4e02f80b288cb13a42738d1125be3462020c46500820d722e1c5c30a612f2601990448f8705343e14bbf86e60f025dec2f3208917d62fa8c3f18aa06445de45f58bea2efc0c28bd28beb060c0ce8c6e88cb0b6427584ed0bea0b5c13c8464925f055c0d6852700491196020846501f91e3e25f917088cb13b427582d90bea0b5c5ee804117d21e3c2328257125e42ec117492fa1ee00ec0b485550ab22f8a232cbdd0f1e13b427582d90bea0b5c020846508ce098c5fd803b02d208942aa8be28beb2f744978be90be924be5fe8bf717ba01045ff8c2901d62f24600892f189a065465682d9041d24be02084a9093e115401d90a7045605a421a8cf519fe155421786af125e2a1a601c03b1dad2ff65ee804117fa337a2fac5f518052f7608a82ab05b22f72601ccdf195a0b846684bff80822ff627584ed05660ac44a84bf7808203f25fac19701f92fce2a78beb806e05a25f4c2d90082083a5f2c51d0bc92f8e254849f0d5e13ac27386e480830104106823f0082))))) (q (q (q (ReplayFast.packedGroup 6 0x54633f8297056204141fe84c70d36202c40990950ebe32943ca812302a20a44185838d071e033406781a7074e1cf418b86f093670ff41c589b2a1b70c3c86d52118f223624908526988fe21f49884d8b88220cf424292691b1528a6104820314514cce33482d10dad471e04080e2a0cb02342f69064a12f425c057444589ca0e2c04983eb238e048422293318f1a1c62997c38b148d4cb633482d10da91bd637a871101854cae32c826d0ce94ca61049056a64f09b48375325840a161c8c7531f84da03444db530f871619e296ac2b9056a2b9a969c6af042e416294ac2031449494631b8698a2cb1924846c6432201193632690ae8da31bac36850418bb61aba7ebc2b1057e2ca2776c2b116310a960a182a51996133c243850122be0a7413e914b01ee43cc01a80d700d2346c1b68231045e31340a9855920ea14ac3274d37895a0f82645c5bf02f931fe28c85210b3531d62898d368b333f0c83a851b02a614a42f092d489571484295866d21ad0c0e2958527062231d217ac5190a421662152c14305b20e6c18184db054a09f48a591531fae3ccc01a84ab096e1b6c19b9041261e322c8fc82f5091233d494a923885eb0e6c13e8fd7229600d48bc9247083e3bb42d0908d22ca0bd42018069009e31fa8b2c403200942364fa8a1507f60c5480c50418736050c8a88489083e100c77685a11d4d3f5e1528143060a136c079811d1e6600d425584b723f2070c3564b9d8a36148c2cd430382860b641cd931f053a459413e830506062e7419b84031fae491c5ad841f25a53f5e8a5814304fa12248a8932686070e6c0a1827d053a4594182914b24a24c7c16c833725fa172c7eb9041060642e492e93249faf3f5c319866f046a42f481b43038b96131c0a1827d060a410485c908d06050e9624b83a4a2cb09f414e931f0286452c370925d22ca4c9e01a9251264a06f485c816925be08c2928c0350032034c92880f6a64b326c96f822ea647034c012532189ca041433f92c6a63f050c26a8c7909060e6c98f839b1ac94c7e3938cf5053a449c13e9191252a4b42904c03f24114c762c392cea637162c9675319828e0a9436f8304a59f195434182bf2309357e6af92cea16f145485b53178c6633aa98ac3790b4105460a7815105251a4628a85170d214c4e26a843d0e3e4be490e531188fe44848e48bfca51f0db482683308757145c94743a7874e12341d5530f857e0aec57343af875e4692986c6db25d132b62c2902c93e7161c4f94811995a2042892c36b2249099e0bb8266a2d711dc8b543038d261b841819037055a161c6438a24a61700cc2a3831d066a1cac8224d378a3a17823e0cd370f82399a637c20d18dd4bde04983c894ff4bdc0e38a7e990f19f46434eb98b963ae23fcc6590ff142e62ac81bd21714c268e5866901c600940bb8264a60f06c497749c78aae271a982d2f725d94c0e4ea93018f0628aa8cec5cb0cfe131c1d5919d0d2d4ad626a822b25694bfe33486d4948f19fc6808a46990f321c8e952fd8386179a22ac455097149be9378696a5f713ac84f807709721a3c0d652f98aa2154c21e52f78a2e14942f052f5841a0bfa680c4e51a014bce23b847d16991eae34187ab22554bc61f390c8a1d343a433a52ef80ee022a95ac71f25694bb62a8864e97971c6c5e552eb868a0f82974c6870d594b9e26a84b8a5cb027401252e1896a0f6a96fc51704350c2621092890862455405d8319009615b4061870d0611472e08491caa57b0afc8f54c6f85860bfa19bc33724c62c8c8db84bf080231bc554847b09e61ef43d98137020e454c59692df232a279a931c13701aa420413e914b1946013401a9251891201a28a3c2ab228d3d4e0398cfc98df11ec15682d318de2cba3fcc65515d91dd614e811c8723225c44c8024866f1dd45919263072218cc928877516460cdc596896f0ff2498c1c8863308f612fc57c83f909e61ef43c3839b062a0aac13c8235217e107c0db8fdf1f9e04147bb866f05023d4c1ab439188f612fc1c852638eea2c8c4b787f90912036445b88b504f203e4033806520ea472c623cc4706b9494693a8b1a8ff32aa423d84bf24c51be604683e0866f1dd4591847b097e25bc34986eb25be4af4554833707232be41fc907109e62c6c3de8c4d062649442c589e6866f12fc19b87f9165d0cde24480d9116e22d42758669020a0e442118c4d215e32ac8d18557066e0cfc588911907ce024c37c439187222c6a96fc63725be120c58d52df8c6618dc8578b1aa57b1dd459184bf12de4af45915129854e0d723bad129098e050c3ba89a108f64b8496f895f04f645bc4cd863720e225fc971c48922a14b8623d880322164aaa8a5c14322954b7e23d88451086050c1cd829d04fa03cc01a92d1133618dc8ca8934a4bb19a416380d904f6050c07980f722cf12248b3477582861a4c1cd827d01e63c4c3ba80d923224544244924722ce0b1c370841f24ba2e645ab83fd25a70c5480e5167806a44b61328907809e01a23bac29d028609f407980350d260e6c8b386e1060a08043ba8909120e2b845d592d1225a2e6440e84770c6e1ecc969477581e6017c263847b09ea1f142008774a2cf0a740a1827d01e600d4272839b22ce24244838ae1020a19fc9688b9908ee18dc96387fd25a7465450f52c79b12165c26384770c6e) (ReplayFast.packedGroup 6 0x461c1048b568ea32ad49888ae0874b0c2431b8101065a0e6c1d283fd062a18cc93a92f304f21d441558235083e42fc7e747519446041415882030b161c5a1d2c63307362d6c13c82ab046a107c5ab90bf080637ea18cc2b50ea61d5c3c88d1f240246e2184c101065a0e6c18c865904da0ad408c830908fa1dac1048d6517310c261368b4d20de45e45ad4119856a09b432c847709860464184431982020cb418c8ab508fa0e9456b878b22f22b921d2c31902022ad41fe84c3062a1e242c28ae086330404196839b01b20c641348271268228540808319065a09c426189f507fa0c543c48585143d0c6606c810107361e8c3c98319142904061d2832d04e20404917444788ee130c21843a582020cb41d289d30f3e4cd2184c0d10cb2139423b84c30cea1fec3fe90950ea2165c1848126874b0404196820305620ba43b49095234a463c2c38ae08203040419683a504d209c433480d909120ac416882650fb64ccc3cf84468fb712bc34391a31446111450644478736111c30181d908363e6a1d2c1010fb618cc93a83a5142a18cc31b80d90cd209e4768848918b2232c51143a58fb618cc93a832d04060e948c7858717310e9619687db020218dc101848901b20ac43f0918f0126161c1d282790cd20b449998ccf0d0e468c5ca48cb89b61a1c15588c9a66621a610b82350d5e155488047db82021e4c3d18cab14291e8e19682030deb1bd422191868f270cb423b87930dea1e7e1048a1e8f270cb423b82030deb0ac49a2444787d6100c1d2c60317210c6613c93408203040418c8b5d065a4d1c9888baa8633040419686f5063218cc93a92f3074a0ff43cf826d0cde111c56b43a58f062ad218cc6f50caa0a947eb8101065a0e6c18c879304d24d04065892486334bcc3c18319074a2b5a37ac101065a0e6c06c879f04d209c49a08a150f460ff43cf839b0202036413493410dea19bc979832d088f0c5432a8cc9124a207422684468f4704043cf832d04e227d237ac32d0f3e09c41528fd702024bcc18c8a15074b0ff432a84c3062a0e942184319a5e6195446488cb169a33243ed89250986206c048808f019a165c218928906321bd23cfc101065a1e4c31992750f3e4c6c19683fd020218cc93a92f324251e7e5d889f48f27421c19643a58f3e1e8c86c8793074a1ae2080c32d020249fc4348ae701a24a548c34869865a455c3c18d5882030cb40808a25040609c48c785871755040606c832d10d203642448b9f0c6642bc19691cb04f241dc033806517962ec40804bcb855608c40ac8bb110d621925d8c20322ad2e7e1968ce524fe2f2c843847715ce41bc5cf8bb099cb0cb496a8ce51762131c2e0934784e22892672d2d5065a421c1388a23052e131c67252d5854a3f5c19692d5173e11dc512820304e24d168c3844f0ed54b5606c832d210e21a61348271239641dc435886700ce0194432c025010203f2080c32d142a21944348101144546b633591ac973f45e45cf52a1884e19942374bcb979649fe138922f84da274a5e5d2d524fe19d43b587b3040635645e58a24916306d4977432d865a0a949178b290f0622c4553522f854a48bc8bc8b1908ee0aac26d832d0d0e0cdc20188b1154e4a8431986af0b8a27949a1c659040e161c13787eca5430a94196922f11622a9c15d9179163204141a389e50fe3034432c84c308ee13948ca826f0ff61ff484a87510b2e04a4184c2450486024c184432da45e0a9457b917916321fc418a84c305560ff426d839b0d0e0cdc20f85850f1218cc1ae86af266e176c19647f1854a2bdc917917916322ca47eb868323d220743c387f113c948be1528b27245e4d0c553934516324c849505345891242bc31984c70cfe469438c8d890d2e172c5915343a45e0a94458c8b3116203648e5827924b341dc623c06700ca311a655ccab189948be1528b27098e0e6c57b83fd268648bc58c83150c6e1e242c28b228df3425406881050576340409483890df148be553865915ee11f46268483215e40ac85f86330c8a00448d2922f0e3609a492c522f8cfe469410d8719045e36249175343854a2bdc1fe8b27098e0e6c06c827913ca162c9a08b19062a18dc3c4534189aa120c815904d01f14cfe102858704e2463a655c4eb01b219a413c8cab06c641da3c4c47d0f11337e9798a1513ea337c5114fe5862a3f9298dd2f3169a4c6c50a533d84e203f299dc0d904f203e2844c2b521114ce6104858523b1484e32a8cc9237a455c18a87db103a11340519212a623082498853378b424062846d10f0d5a154484650658caa436487b90650d791f8608282b10fc2049299ac0d1230d4c462c2918ea23b100c685c0931a1543b60e585c50751421e32a8cc9124a207422192588f1310c43d185970f121ff487647958b0e19ca3b5d0870ce9040623b81008b830a5c15890f90ed60b92185c5c10731040e1f485cb0716131c87c88130f2a0ea2080c637098e139432a82b90cfa0c2c6728c87103620742cb92c70f6645ac2188101020619d401880c3073e0b84385911d24870244376478b898e1e2c87c4c878572474a223c78706ad1116049838b098e139408282b10cfe04942228719088e1e323c5c151052e0ac408283fd098e202c4098815212a32943c587731b0604941ce82e7089a028c1ac43178562490a185c2b9190d)) (q (ReplayFast.packedGroup 6 0x1b949a38e868da30a440db86d104e24544244827901b219a4768919105b2170466f886b04ce2802368c27923220a440db86d10f47131446546d185b23bb431ac2d11cf50a4699382908b8319a416886d084cf12dc16884d90cd2472c08e8083010e4c240718025043a099a148c47b0f161eec6c487b90ebe4254260810505620a5c14843a58f062afa0dbc487036e18dc26290f90b82202c13490950f46360a0dbc48722be06dc2658501081e041414b9327127e22b456c41b7890e470c8af84ef020a0ac414b9327036e040455f41b7890e13245fe91150aae4a3c07a80f3019606da148c67f21f232946c18291024a0a3c34d86350b52033403683a5042522b64568aca94531dcc1734a2584120b9a4f9c4c50c6e43e24f7c10518a927b62a38218919718dc2e048bd85a24c22456c20901260ac4660489d84120ba2447d11702450f961f292409007440499947f1802644023f0c47b0f1519ce262916a85c70b8c33947db898a43e23d5c7ab167a162c50147ab8b0e16144f747a3819603da3c9c40f0a011d5e2038f5e8487196406882430eae442c68f87928f3f4cac3fd8803212a442c3c9d055092213d23c5c4c109e91e263b3872c8ed711ec9404753888648123a7c3d308dd0ebe3019332874b1d3c0d3432d8c06106218cc3fb06590c5e13892c8854b0ac48b44151820a0ac47e0411984e2080c1744101823245e408081190736040c1528d65090e05141cd8c4d099e14048908557251e03d406b80f30c660c4c18683e30e4e483483a88b5233a22f208cc103023204042678145054a457c552865905760c5c5fd8b21163644ac0a8881d13c60ebc57a87b308fa45f218bc2a50232040c080810509ca2c7c18b8b1b0b962c6c57a847d22be2a9424384cf028a14041f1934313c50c5e0a284cf163e19fc26388ad115e121c28083e30736338467a8b1b13c62c3491c85cb0b0e081c1c585e7041e32e47b9862082a3338488e8b0c8207040424384cf028a14041cd915f02a231348fb91211aca31e43938d190c9a0db43198ce119ea032c06980f31f8609a495a920d045203fc0859075011614a42f081cb0402040c15a9056820722744478103112d05460808145099e457c08c84870a020f8c0a88bfb22a603fc18b8411063209c413689d086330c643c48ad8862f4a0c18b826d25060c5c18cc0d1056a4ca41d28ba2862f1dac56c41518202457c08c83190f160c5c1368add1566172c0a84317820204648af83190f1604048af811904120c5c3a9478b8f1609b456c478b974241bc56c431982020514267915f023233843c5826d023204048af8145099e33843c5811920de0c623c5cadd088a2b2a3c4cadf26722aca3b5cadf15960ae4685475396a62b7423e85850cb242223a8cc4d205600e407943af8b0a27ca18cca1b264a2e820dbc269136d04660808487028a0c6408c826901ee03cc06b8d6882330a940db810122be0514267811906322fdc2438501073610ac37192470b421d4415f8fbd0d061ae440e87b310361e44261847707c64b3c33a863319d60c541d78af88ea3047c16b8aaf15fe2cbc15d83150b0a400a18cc2a5036e0464080915f1f7a051426784c308ee108424384e5023e345c6708cf50556454c07f810b01421d443a982bf063209a407980671a3608bc0a99075111609bc42b4319a23a0c623a9caa916220e2c3d54751823e0b5c55788c111862cbc4f68b17057648e41038093041e36d21d7c58713b90c6698e89e0836f06dc0808145090e0c6413480f7019646f218cc1b706320464080915f054a047c0a282d708560e6c92382b91bb23a642179086863304040a284cf22be046467081b70caa0ae418c827104da273c88e89d486330c6410491568633195418c80d1074b205c10193028633487c56741b78202457c08c81b704e209b44ed41b7823204048af8145099e0ac415284871a2e454c07f81b7063203449944319a64a276a0dbcaed145603441019186823304045fb86d908ee121c2678145054a04640db83190c6e2cb455683a515fa16141d7917d13d50e9645e88bf19ea1d4a18cc1b7023204045fb86d9090e133c0a2850107c60a9418c826901ee035c3a8876b0b960cb41d2826f13ba051426784c30842338499789e08ed722d445b8753a4720d723a8caad04de27aa1d2c4c308422a7c5238ce107162a8a196c4c3062a16143c44319836e046408084c308ee108424384cf028a1404152832d074a34142e58318874b11dc554865926424582196c101036e04645fb86d9054a2cb45568d05057604143f889ea863319fc52390e9071619645518411153d0466080811922be09b41348bf70db2133c243814501ee032c06b83191b064c8438c4319913a227c91c8a42823304045fb86d9036e046431b83190412463c8c3858701a2276218ccaeb01a228a48c34119836e04045fb86d90986046437a85c10613082457541b7a2be040619683090c6649d40db810104e22852080c3090c6649d408081b7169a0cb49888b98836f0cb40808309036e09a413889f5062a0ff4337863307360c641558235217e107c99b4319865a0c240db8271020218cc93a8cde836f0c2431b84c30c660404196839b074a0ac43a8865901a21d4c1fe83150632090c108876b055608cc85f81b7083e3f7c1428f768ed7461c1018a228ea7) (ReplayFast.packedGroup 6 0x1fbc8d286eb17fa1c2c3a088bd155a346433482d10e3522f66c4810508f6130433f93210b961a5c3199275154a19a41688d1919821b523a0caa1081619a416889df0daa161c10391048e174af46c48b351616130433f85cb26421a5c94990648ddb18dc85f45d984f203646559340852709b415a82e8819f1e2c27a84bf161102fe14980bf019e1a1c08882790cd2036476884eb09b2020c04388bd0b8310949334293819e400c05f814308f613bc149810505620a4479787b90ebe170414a82a48b8309e427786eb01120ac4168820f1fba3f3419dc2e11f450a4e06c866904f213ac2118483189a13446be40cf8bb217045739003017e050c27786e904f20aac26c839b08f613945d28421097a41443dc90950ebe0ac406786330d5608c433d8211020a3f0409287a90526023c2d7833b0e82069a219c209195d033e82887bd0f661eec2cb87b9212a12f423d84330dea0c1c01881051b06049422780cf019a023c33880c30a721c2c38a86ed0f02246c2c2831a974b022454445d98b822b9c80180bf0286176233ad2bd081637ec41045d989de1ba415582790cea18cc3548089046a176404381688ceb0ae432a847b1a2a13d482884f90922123c35c881d10421ecc68f8675024a09c4046840b0126101c5a7906714151706573900308f642245d287c50ee6425c14882090562170417450bf84e21e52844c2b908f619548a28d151e5f414427c840b17412e963c59051174928c61488a309cf749941174b699a2a39ea573d00322f2134423d908916d23cbc3c58ae7176d3cbe26892750c66313418990890f7a425c2028f2ea12f0a445db4b6989a22da4844c47b0caa0ae48a28d1509f2101c2058b609a2b34543dc4b6985222da2843c40708162be2837d2bd1181419695e8b20a0974af457f4d7d81f20cac6be8068990f0564929479f80ca41da1eec39307b902fe05f80d108f6321c13682b50f3e200417486332056080c529927520a2285a815c26d08f6034415a880105d2196452984f509f2124430c904b20a9321e05f814308f6321c7b9ca531ddb102c27c4c8788f63bb458d8c8720a13bb68bc8b2d0f16321e3dc9095190d02fe77690030112050c08880be9ebf1c443be46f5897a10c205fc47b1ebe28fc20584f90f8a1c24155804109b2021c8158687016602bc02f808d01261bd435785d9017e3dcc830c429084e086a37ac6330dea09a451c922b0726488a815c47b09de047c37482b105ae28fc20584f920161ee41dc90d90d5a19ec8f48a44a00702240a1835c9ddb02247764fbd84d20ac41744eed82863bb41488a429ee705a41194f5f841228fa776c08906b93a6602f80f89cf7101c27c4dfba21613e26dac0932465026604c92e4949b36d41fa8a4c9bb3024c9184db5889a0f326c2c0611ad535a61c9840d24a9356638e90950f361ee495f83c89a330fd425f84f30f7242543cb8a4e9a2f12442794a4f8716024c5274d0b85564532682c2ab0c964c4c3544cf98bda3392675cd851e12060c7a14caf8b0a32ba672c6872665337e23080d72261333e0b585ed03f133063018b0c99730a147264ca58b0e45f2643d1a5155131e6328844f089619640918aa1055a1b5c2f6860320c22a8a639c2d11d3531562a986fc97fb0cdc5824bcb80562ec62a09044973f0c544704b538ee2442c7af4b1f8ffe0b9a573c40509f12b9673382e11d2d10de21b91c922292b7e19c8f5f0f721e5c8304add8202280256bc65523092b4e3289228959702ec2a080c30c760862368c47b0ed21dc486c910b0da1291e392904493e708142c391d8936f198c30f48cb83120722456c2050b0e0b8a435ceaf0d963a6a40bc587040a187a406c64110051f4e325931318e51e8e2a6859a8ec701540be44358aa6154421a47558f3a1c84090471b8daa180c58a46f3809a0092245c47724e1091631b83188487131c90741b788ee131431b932b101a43e2081c1b7048609141218103036e122c3c189d88917122c1218103057206dc10182e9102e47643b480d10b1643dc55d906501262b4a245c243020606dc2458271036e040c121848b0572080c17488170ed21dc422180d121b2442c57286d1a51647a2245c9d90582288a121d15f020606dc1218271144646448e68a1a8487040c35982d90dca09e47434103891606dc1228103091604140db918f061227642c38aea8207040c0db84ef0202090c044863d84122e12245d15f02050d2e1da924686130ad40689056848733e454a4103836e090c0818267951e02245bf424384ce06dc121824584e209b44ec42438562041423d81b709ca0c2432c80d1234a090c3cf91870e36425431287b30eaa1ee433b824520a213e427a85370316159431e861909161bcc22887d306961642184c1b71486022456384bf0ffe0c241744267836e0b6413c82670dca3a1c2e0c27114610a9616885c10ec619ec108828e84cf06dc152827105620b648a8848904f203643348ed123220b442e08875143627e4133924724f6281a152c279054918d684b8124854b0ac431a41b785b2047c0db82a50d660ae43728e9f05ae321c40d8d891042442c3f0919104f23a1c13889f314290a963688291036e0a9413681011582022451e42a5854a1e8c9938ad6854b0ac40828297054a26dc3b692750f6618cc3a946d1852206dc16c82790da2))) (q (q (ReplayFast.packedGroup 6 0x356663a82f89a3324e449a85cb12592f3623d8bcc9a2f202435fd2d7015d126e24d86be9a2b34547d9860d1f593456308860f205933d608280d1057604a2662c5350aca0d543098590998714e43e1831b19831de43984caf87ea28c23bac1390ee932ae06a914b053a420401a92a924351dd608384d50ee9324e104908a8373061c0dc4c799a2a318e23d84f898b71e5c86c83ca84f7050c13d916e988f3134241814309aa0a746b2827d023a0cac07b8a4d896e042466f4865a36e32dc1768ca28eab3b7c777818b1d8d1afe70b8e190342388a35cc1070261126e24d819703263a0224dce5f0336395224cce291ba210bc70f44958d0e133436c86aa8927419c0468209015d114627084bf2495113e33486d687970f341e5844b23f90f3e1e786b9103a20842288d1f092a04a21e7c49b0926424c094412787ea29343dc88650ea904960938125089a113c24c849b079e450c35f4a538f72294a281c4cf028e140a61bc13b209d30461a9831a97fb0abc8b44ba59cf608c25c2c10505620492401d11910052da615886d095cf0afc1588b1694a7049c09284431a2d29363cb90951bb11d5627b84f9091a1d52518c4c109ed0cee04990950f2e0cec15686d50bda48c2514c3f50da30cec3dc86d08deb11cc37a4a1d88f64bca505c48919e9188e0aa862293fb0fdc91a480f814a203a4e7c47d225d206623a8818939b130466149cb898e324a48dd2210da9200623c840701262002464c08f248522f608290d9212a1a0c6314869a012401c30390048da3024c1fa86d109f21244246843f024a482c97b475588861d52432c49109ed1d5604987550795214e04983f50da213dc15687b90dae42543cb85ed1499214651487c490030ce46ac474187ea0cea368c3f509ee0cec3dc46bd8c020f8234dd09521b21aec35e849b18b519ee15c87690ee2200486c910b2516112233bc0610b12364a33ac67d0d3517fe13582e8888f1af42258cc48757442c3c54359a49a208219dc797212a024c0938125089a46aa152c40b21c613e2067c687266645942ff92d2817f033c19d8687054a050c155804109b602fc1ac84890756472c06c827918b2321c83b806500ce00940408075041e473c99e8ca687570d64158810509121a1c15584db08f63f041d584bf09ea1ffc3dc8a53023242546c18125019602344288853139e03f419e860307c212b41ca91a3226619248204359888e19d423d84bf09ea1ee484a82b1020a04946c1844d0f8a1dcc08c8fc10cee0d648bc8687075e282a33bc687075e27c233ac44708f612fc27a8a530f7242541588105024a360c22687c50ee6046433a8359139519d608c917913a1111e15883ab22f211ec22384bd1672101c27c87c50ee619da223c10508f63f0434387ff02320ebc4fe43ab856245e433a84bd020a11ec27a87ff14a604644e6433b854a033c15580bf08f60cec8e5917901b209e464383ab20ee01940338447097e13d43e2877322e20ac408c887910c9111e15884470da2470433bc11913fd0eae8bc847b075612fc27a87b90f8a42543b9878f0cee0ac40828d83024a113433d8359862a0d6233dc11913f519de23d84bf09ea1f143b982b1023228721d5c2b10756111e5bc8105097a1ffc08c8a0886b341443de87870f76165c203847b0dea0d641ab80a324890eae8e0847b16d22ce219dc2a5019e02fc23d82b122f20cec25f84f50f721f1452990d90ee604641d58143017e0a940679179067611ec25f84f514a60ac415584db09de1ba435685c5088d15de2bb866c875719ec1d5433b867612f48288a5322e22b2233acabf0c7b40ac5b9444788f612fc27a87c50ee61eec3c887b921b210048bd8119075747a44ed433b957e0b045bc42a58286033c15584db017e0cec8bc82a50756472c33480d904f23b44223848920ee3164623444789de2ff41ff847b097e13d43dd8597083e18f418688af05ea228c60884468c7b1a1c15584db11921a1c8b2933287f3122462c43ab828611ec05f80cf09b60aac19d82a5097e13d43dc90950f7a1ecc3cb8687008213bc5fe810518f20fe433b867104d218cc11a82310d5e071c01d83ab23f21766214821a87f3161c1fc42a5a2f21a1c45488a7160241443dc9095054a4ccc8b2827910d10fe68d289c88677050c06782ab008202fc23d84ef22f219d425f84f50f724364837863d0676036413c85d9095e0fe424491ad2316192411a85550e81111e2238fcf0cde40621fcd1790cea12fc23d84f50f72436483287bb0f2213bc82583f920e20c5431983a70b8a1d0637486a88bb345e433a84bf067609e406c91cb08f613d43dc90d90c7a41bc15584db24b2176219dc47b09ea1ee484a917106751c6e01e91da8bb3419423d85d9209519d658591c1160118f695e88c28bb312fc27790710c6630da19dd1a5155d0a968d28aa0819f13bc0a180bf08f6041406782b10dd618f42ec84bf09ea1ee484a875f1b06032c33a82790cd20b4415286d504ca3f340ec833a8ceb11ec25f84f50f7242548d2810505621ffc1488aeb04120ba413889d88c7b0a4415881050c7a12fc8b887ff176e08241748271146118f623d8b8d0cea2e122ecc2910562041431e8ac70bb2281c5bb870b84e2080c25e87ff05d118f614880d104da18f48c340cf820a11ec27780cf0f721eec3df909521b2) (ReplayFast.packedGroup 6 0x1eaa65ac14517ee121c01a8d6f00d2035c028804f09d6305c783846e993701342678069233e10447a9807b80f6041c0504c45828a378402684cf054e021465b808100d210440504c27828a37841538f35189a133c08e8109096e02048af8bf7090e44fc3658f651e3a3f0c0da80e90a32326a53fd30514fd01f60a28de117ee121c2678f1f09d601f46138c4506ca467c04592ef00f232d479991f90d8a384e36181fa988b003c7e78069011603a41138051075a311265ac0e9044e31166229068984f0514267807d1bc24c547098c27196a37dc7d792fb1eb201b42d58f79a29e1eda613c07d099e05142438e1322be16046134f35876a38461b68d65065d309e0ad84eb182e374c73092fb005e39043368e1101fa38bc032849b02fa03a42df407d828a2fdc8af8f1f09d612dc08581091e6a01f47b28e1100ca346c70b8dd31cc239046138e529ecb1b2c0fc8c5702f501f625b84b122be133c27592cd00fa3c742938e489e6b05142438153044e05a407b85191e093c7e03380851c213c762438bf7028a37842758f1d0d9211bc1b291369e3b1b5c0fe857b17dd3c1e36486c703f939265fb84eb1e0e3c143658e489e3331fc5ce8f048fe3121c0a28bf709d6313464b87f10d96392478c80f501e63c141958fcc9e33133c243864d189a051478c8de08fe3133c8778645090e051464b864d189a37843f88f19876a4a3a3f8c145090e13ac92480f50dae1fc4783c0d301ae3c147e1815503e93c162678cde9c9305540ab81f88bd70ee42f54cdf81a6337a70fd07907a20e62709c1451b3d38462d08eeb1cbd38362b8907f0b41382e70590531fd2181c7f54e0b9fda3fcc3098ff89c13036413e9151229611648b34e079f963bec0c08f3a9bfb122407980f7023a019c526c467149937e685c822e9be71c9c83a9126946728cc18d4d5f8d0e357a3acc33907e2024c935427584ea1d648444bbd81de039c237450980562ef42844bff8bde0fdc33e8bff0fd637be3cb90d92122112c35b479389961e4a6f5c3ff09ed0eae1d588129bd30b2409c82fe9bcf11ec8f049f384e227ca6f2c13f090e03da6f1c2d5236d378624391c298b7316c3dc4ddd88f6475c664467b8ed219ec3ff90d9088247ea6e8c2cf2011373e06b806520e5370e8ff86d6886f413421b445187ce432422887b88f5b0c1c3d64da7a1be1f226cdd2f9087a44541de84812439170e2128427095a12bc2e140718b5601c26ccc39f069e0c6a282c4870a091bde31280bb0ded30a622d825300b1309e3db85ab0e4642d414581a700da369a5dfcc29184e11ba5dcc7f71d1209fc1458e468fef09fc1428e4885db15d402cc05b02fa016423740c583b6077406241c186e6417a0b1cbb92089031684b8571018a0bb42cd851502c607e40e0820e802f00bc336400f802e003c03440c58ae20be4062466d8a82086439190b50b561f22062c251212e15c401a87f703f2055c03b80eb1b322efc1a3837906e6366c28b85190a66153c2a5866d20961b2405a80c51b86057c6ee87290e22030c7098deb1c15370e6e78dc31e0d03166e88dcf1bca03147834dd182be1cac39683350df6377418d901d204e3bc48124bbf9b320dcc3fb8d9906f2425c0fc807702ae00d46cd8519209602d45df8d988933182c5ea40c5893203126e7cdcf1c3d366601a82510ae2167c28b854f0a9608cc034801904352efe07590970fee09442b8834706f2366c28b85330a9e152c33686c9177e36646e18dcf806237426e1cdcf1bc2370c6f14dcf81861c543c0831d085e3c7a6ccc03304321ca438880c31bd205fc6fc4bbf8a9e366470f802f177d366e2b8859a9b3314cc2a78e1f04321ca438880c3177f37cc0bf8de68fef094484b857105e22efc075820f037a18b42d0859b0cda0d1c1bc83730a66152c35986c90466086c05a87f71b3637f46e782190e461ca485a8711018636646f5c39f1c1936666cc8deb21e238226e7cf071b870e7c7104d9b9c4a381c10c87230e5242d438880c31bde38448788d9a8fef1fdc6e78dc31e0a3c646f0842f1df300c40624dc39df2370c703c02f0066381a6e1c2190e461cac85a83350636370c87890229df337bc7bc90bf1f0d373e6fe8ef904321c8c395872d216a0cd437d831b1ef616ac0d390e500da1a546e74ef99bfa3c1c6f1c31b066a1f7c6f18ef11e1d378e78e909f1bc53bc63048bd49bfb377478380311bc9377601780331c151fde86d87f71bba00bc0198dfc9bbb37740188ef08fef1fdc10c8ef91bba427c77847f78e461cac3d7833506363f8c7b28f351fbe18242d687f6a1b737fc77b8fe11ff642fe017909f885e0312316c6270c5a08ca84bc25517e13f1e02691b701412efe01a807703624bbc26c81ad213e3f1c1bc8bbea1270dd42d050898c4a084a837c545005e4112832c18120891cde39b8743000b05c400281a6a0bf15342cf504f890a13fa825c48921b60094032837ea0830b24948502b859a06ca804c0e1013e40160838134a007052488f4fcf81ee417c0794fcda4ea3594114872725a13f06082888e9e5f49d4626855709aa120c0a280f3251e1cba796c2cf236d03160628f5f063d3b4605d80c29cf7060c0ca8f2c9c5335ec1a98fe69bf7008400a808a803f007c009808a9bb3155c90e4395872a0f826bec60f0c2a40fa689c3e91a25)) (q (ReplayFast.packedGroup 6 0x1ef43d9878704fa0a746fe8ab713aa101c4e740fb938a03ea3fdc10115d11fc693a8ad88fdb03546f247ab88de0d9c07d47a78a723042002c5690b5a00122ced0c7216a426428587c888c7118c22b846b08ba4a1c1b3859c82b7056c766819119d5056e0ad819d19d51be609b90808d9702fc08046c985aa027c36b84b3096e0f8423581348d8f131431b87a6888b161c8564357828638220d6c26d2135009e24384eb028a2fdc6f084cf227e1b7401380510226457c6f187f10d8e035c0698357052a047425b820f035a02140de84191e3233fc0748c65247223d448f88e7088a211a363cbf70dba009c24381451bc21fc48af84cf09d603d410781ad054e02146228419023a282c1b293070962322c23786c90bd71b1c0ff4357822605146f184cf01ae0d5c4238849247225321abc0cb004e014410082b11f810cb6158920685c705140288487227e040a089c11300a2009c5fb86dd090e051489f8de30206457c100832d0fe2263c6b282e30c6e261a171c98f1316255c4bb82af052e09b42c282e2865b133c0a2919f106a20dc365411380a2009c5fb86dd090e051489f84cf1bc213bc1cd81010226313464b92751e5e18cc2ab8269251e03d406a8d651f9a0cb4421884b104a0abc14b88ac8227044c0d6c02717ee1b740a2820f0c060a9c87984b5096e06b492489c30dae076c1f041ad854e43cc25a8145010a37842088c4525d601a2089cbf709de04041cd80270dba121c0a2913f099e378420c81131416083c6f1884d109648e2089c14517ee37842678487227e1b74013805109de04041ab81130cb209b41f181ad028a2fdc6f084cf0dba009c277810107361064505820f1bc620f441d923882270e6c20c8de3022504be083812e86af378c0a28bf70dba009c1cd8de1083213bc080832d899e05148af882b105a1b2a0d6c4c30b96122c31b92110ff9044e08988430d9501f61d1860706ad014601381451bc20f8c5fb86dd090e44fc26784ef22be1eac0d682a7010a02248798cb701020cb40848051125e1fb44548b091542259c365802525a2196413784190bd601f489d8603068a108426286f90ff51fb6497832d0b0e0804080883112e6254c36585cb0cb209bc2f5847d0fd924be4178101114d06b60d68bf68f57457c0a284cf004e2fdc36e8487227e1eac3f8c089041d1eae45c88bb0d9616841ae8b0715f6359458e831516562cc42e588bb11720a9c91c9247003229fc4f48589203d1b2e5059239041d17ae578810112c90cb6582810112dd044e42281031229020e0808b2a80a3044c4944027804e2fdc36e8487028a44fc6f084eb0106282c06b80f51ade0144840832d06ba0a9c04490f3083212c425a83e10d8e26d2196c203065a082449a41ad8dba0d72041c487028a2fdc36e8027010644fc26781ad239e0a9c04290f3196e0424101832d104a20a4012432d828a08240818a26835b13bc1ae82a7010a02248798f070226046c08082071655046e1038b04822727a408089de810702048e7835c80fb2c04080896a804f01f40a280f304d2121c07a80d5019646cc8af84cf17ee1b7489f84ef09d6020c15686c5004e054c1158227007649d408e8f191e0a03fc28c8c6502d2022453f81131176415c4244113996a0cb42d18d851065009e275814500fa40a42678bf701061b1403a915f090e03d436580d7138646cc89f8de1004e046c0f3811d0fe212d41f08113035a10640438089125d06b60a2848701ea035c94f8c65007a3f0a089c15718fe469c91c8233035a149410d402789d6051403e9029099e2fdc04186c500ea457c24380f501aa1b2c06b91b31bc217ac01385a118be104408945eb810e103c0bd8113814207e2013c1451bc2457c03e8487236603d406b8bf701061b7426780d509d640a4362807501e609a4065913f004e1064050929f18ca00f47244027899e13bc2089269004e179c2f58a7e804f044c65a87c702fa05ec28f802704362b2c3d585a2996b32d4196c7ab1cbd044e1968113126d0cb63e3817d02f6147c013808504363bac5654113a30e27a2041cbf70dba0cb4153835d00fa051419684eb2052046c089848701ea035c8af84cf17ee378404185a118be467c64d81f6810701f40a2832d09d640a408d8de1090e2fdc08980f501aa035c2678cfd081e020c1d680a11c2612e267ec07d028a03cc196821d044e0a9c275902902363784243913f17ee17ac08980f501aa035c8d9915f099e326c0fb81fb00e602840bd8411004e03f456585a30562359c0ce8ee0959737dc7728faf15963e3231dc63b1da132d62d18d191f5d326e27586c300ea387c25c4c279f3a3e843038f9e865b051403e8487138649248d9915f099e44fc6f0811d096e1b5c613887d007a00ec0438c9b07060cb264dd1a70ade08cc96f859a984f051403e9249099e047425b86d70216121c07a80d722be37842758d1b1e32309c319823302a6271428c8c6502d202241964c27a2be051424380f501ae133c08e8d1b01e6394c6e98e5f1cca34ac05d822b0052030c70b8711033a1ca48bf4c1589d6305203ec4cf028a01f408e810b028a01f46f08cb500ce326c8af84cf233e019467e84b11a36022c6138e571ca609fc72c4f07820e20c4417907480fb05146f08cb500ce326c8cf8487227e0a9c2f3807c936b035c4da47ab8202) (q (ReplayFast.packedGroup 6 0x26ee2c28ad6929f116c223c2c9186d049609289d507950a4e10482b7088e26ea092c1450796457c26684870a020f8c665835d17f613bc149893d00a229145208125020228e42078a368527332c1ae8bfb05de0d1c149894d12a2252c622847d04da0adc6494293899a121c2808ccb06ba2fec1778a6105261e0c54d429381a21394277847d0cb20a4c4a78a97081e29e419c8093079d0a4e32c826d041244ec842829294c30ad415c8a44949f0ce41f785ef257647ba521c1811f1d253e549810114dd085e32182168eb3041491b43cb94c2290c5278759151e41441e58be315390f2e1e58de3129d29861e5894f236e0f2c167894e8797293c3ac8a8f20a21ee484a8a69149e1d6454790510f8a1dcc53083cb06b929863ac8a8f149e12f48b8925d1539293e3ac8a8f152a253c54c8a7310121ee43cb9095080212fc5438a6114ca120c211810522e246945278a9d148629f419e8c1495332a1c53084d114c92a5652d8a8694c31d645478a610ead29a68d28a4294c349d431987bd0f0e1ecc54c8759151e101c4e780fc94b7135493a8483026e041c9068ca28d371a6c86547598722296c53984cb20061b7454e8149152a121c280840f14fa17bc17787e322be2bb44a78a43020a03443ac4a5b953213bc6324945917a46323fec3f702490bce17981c8888f43643cb85ef07ee111a1e5c0fd0562046454c42ef8ffa467c277802705de0f2c53a894502022a6a4a2c027152e467c5308a7487971ff4177835d099e33848cf83cb128a29a452d8a9294d3009c530cbf714c21b8a4a2c35d14de29a44a182090bde03548db908103b607cc73143cb92be0f8c1e58a6f024a29a21e5c95f07c613bc0808a93024a29ea177c95f07c6133c6708bf7233e32d4177894517fe311c1e589ee988f311c5344bff804e316c53a42efa36e0bbc8ad4945a33e32d466584cf19c2009c4a88943128a253c9168bfe824b0ae40924cb589de2a4c53781010fc6252a632c7e30202253a62dc02709de2a6c3f1810112a1311e2778a7b0fc604044a24a61890e133428083e319c20d745308a9b129a29ec159868301aa17bc84086bb011a341a530c35d14c227544a84a61890e133428083e319c2332440f87ef13aa25142f7844501f91be606a86f894b71ff48cf8a5909de29bc54a810113aa252a52cc69307211ff653184ef004e257c53383e30ffa0d743f1894114c2040452c840f14b60f2c0498cc719ea28d23feca6105b20e443fe89d512811ff64af83e3004e299c53184ef02020ae452c840f14b604962f783cb01260492179c2f321a91f6e31b848b0fb61ff2622c94b129a16144a04c1186f2107a529ce3903363852400c09310021d0452947a7805a1e9a5fecf31032e3ca25c6c29d190d2d4e70a81971c712cfe0ca8e1495db0af45214aeb8a92178a574c3b522492b8625c868720f92b66237825519152b3e2b28591258a4262565c7af0be52b2601a80731ade077c55b8d6901152b0e01890cc956f076c7e34aa9806a055402780e901e2322c12482551e9a435c0124a7f84f2322a51fc42f1d49282601e83310e3e1bf24bbc03910fd23b675a866f1d0d1a2e7af80c880eb179c2f284db0d1601d237bc42f00621bda2ffc2030bfd1c5e53a871704e2282238bcaa9147e264453f88ef010a23b44bb8b8d236a282c59f87d316f211dc08282b10e2e16145c34aa98406282253fca3f132202fc0a28b80947f25dc5c687fb820e1fea4eac1070b7525de4ea897716f127564ea8b810d260b641c849d591de23b41488991026e120c7e68ca292ef18dc4bb90fd170127163dd87db9b121f6a4bbc693028a040c4c8848712ee328a04bc09723a925de5c6826904f22e2c56484770c6e2ff4842932a8d370ae434d495f828a37821e5c72110461c743cd80930bde0f2a224c81b0e321a0c2248d82925f17f40b0491f85721a6c4dd491ba3aa11ba47ac48301f1239e19c83f1079922b662d87ca81631c243b982e9016209a402f9072892f11ec32a8497091a49ca44cc4bd1bb9225e5a982e890cb09b45fe483b89da485c255483588ee18dc32a9158905b04dc06a809f2101085e3448216904b136c325843d055634141de86a88ea7486448d429b85364bd221bc347062a0ff43a9405180a2257c083843715d61fee09b91528fe3035437c81db236d01463fd8ae100a22aa457487f1158620243e28773056204644ea47fb89de10dc57584db05562ba465b895f02022b0c3f8c089147d16ee0a29152873316ec1cc443795d2014455482970cfe1a4c1c88ae10f4218cc31b87f087232fdc01386e280a30144561839115c21fec3f1895e872310dc56c805115860e4455b831509de107c20081430ea7491c75043918912050c5058a3f010202141c880d304fa03da21bc0511586050c44b889909aa120c4ea886512be1fec2778401086e282c14e8df2886f2adc20f843700c234ca028c89711320144412875315c1209626884e7188d1d4e26c8051090621944af84d1156e225c44c8479080e13e43dc88bd15da13ac623405195b2498c4af805115d6332c57090510f7222f46478aec80a32b64931895f02862ba431b8477104a2b846f0919f081e2adc567833901260b6402887f915da139495e82bf103a0f3c3d980cb0ea609a47c5482595b22ba423b863709b2050c44b88990f16) (ReplayFast.packedGroup 6 0x2e14390882319920fb448482e312390fb6049810505620fdc1048634878302c403d80150046008400d83c119ee0fb444a43c1816201ec1e0884507da24221e0c11300f604b405882af04da19640978293113a1db43d983ef07da2444624890f0782122c238844c87db12141f643ef9082009c42740b1825a01ec089812f002a008c010801b08f602c41fa848907da13e43dc87c50ee610541f7884519ee10ce104826d05d11056158874087df0054011802100360ab415791b719ed02c6096807b022604bc2448c5908f60fd427c8c790f8a247410480b116d2213a1f6c4ed01aa46dc16a84aa8783196418688650eda1ecc995848b0c6623f4240843a82a3122460a412d82260f04097807b1072240448684bd08e621c410183f509e61f141fa80b102a22122058c10701aa46dc09b812d055a023405843c1825e044c013891512461b7c3fe884880f72a6403d412990820404470407b87de01ec96d8415022620ec09482f5061a0f0446888ff11ca0c5480c858b10d90f061f7807b25b61054089883b0252287417a812f07821a1c1f685ed086623343688c49106510ce1868585203210cc42b8db1062a1ef43d993330b82224a42bc0150046008400d8fbb0f964ccc3de888d0f66170632c826d19a90fb696d8415143a0bd4097830d002a008c010801b07da161480c84330b823eec3e587bf0fde205c42f45c19b6246fc1f24433973e23f21f6d2db119a231c3e587bf0fde205c42d43c1a5b61054097830d0a4e148430286e9206640742f78c0a80f7044c1f7883b02520bd409785270a4201ec46388ff0b0a0f0430286e910ae24121e0c12f02260fbc41d8129143a01ec62488fd02a220f203dc83b02260fbc094812f00f6233446883f307821b4441943c18f961ee486c8cc91892236203dc3ef022620ec0948a1d025e01ec25e83ed09e61ee486c8cc907820bd420e8c490dd232b448e43c182260fbc41d8129025e01ec50e84d7061a0c4420e83c10b8a0544219884480f720ec26b83ef05ea30f44308c4909d61a1c42085c125b204bc00d807b083a024c6e248618a4e1484484812f1222181437488578bde40ea094c12f121a245448083f30f961ee486c86bb0252248a03ec3f30f961ef43c387bb0f2212f423c833907160c5403e8ade82533124094483b87de0bd4089812f0dd62a6441d886111aa248444388570b1221c242bc29710ad2186295851907de1bac54c864f05ea218461e890f18d223f2430c52b0a320fbc09781130dd62a6441d864f05ea0c3443088d712061614810903d085e383a430c12f02260fbc3758a9910760fcc50e82f5052e130427987bb1b1243e431b8881118e161442bc2a71fed20ee46889151212246447f83ed0f96200631b89c487df009c36f8027022604bc1f78845122a247466488211a3e27ba1f7c027022604bc40088d51246212419c83ef0d7617bc40f879b24c120060138113025e2004419884f199217bc40e881f0f0e1e6c3f7883a9003044c01382f5025e20040978021003602842c28145012636aa400c8d91992207c410879b1a3e257c1f18db48da311ec0a8444d992e23f2094c90d109223541fa82b11001044e36888bb025e044c45983f50252230c22687b921b247ac15691b68253378c36841139176044c09446d190ae22ec097883101261b44459886123e6230a430c2e311751b46212830f07ea1b4422682bf05761ef4461888b0f0e30544df8489114520e62408c96889b0c343e58c4d115d0f3623f8c96825304bc45b83f71176230c34185ef23de2084885812918c622ca094c8b7025e22ec46185ef0d0647bc40e8787103e1e6c3f7883b1146208468f83f7079a113441c8105057e024c0944839825e22ec46185ef0d0647bc40e8787103e1e6c3f7883b1146005400d88311e0e04ec90b919f111620e445443cda1220f344548093233e04ec418483b87ee11f42c2833913f920e615e8d13011a035409647f788e641c23f3ce890fee39b23bac7b925e106ce08282370f0606ca1acc35922551d6600a80230042006c0288cf707ee1b4235dc2b30d0617bc35d41b39222241491b88a0825f04bc4488759107206cc3c188fa825f04bc8af88f28eb306cc09788f30dbf121c09f80d5107506ce097802711e504be0d988ab061a313447884bd11ee04bc47c84db0dbe23ec2758c490d0e20e42e080ff05621ffc08c88608dbf0c3462688f1097a2a7409787fb11f104be47b830d189a23c40d988ab0c6e0a4441c8137236e0ab40978de711f504be0d988ab052220e409788910a070a5c33f865904da201a223c2b50eb106ce0d9852b15da008c10d829f853a0c34295827d189a2e920d9c1b3191e23ea0d9caed112206cc47986df0a06116c2238783107106ce576889111ee06cc47d82c10fce20e425e877511e106ce14f8aed112240ac0d986870db620e4156914d020a48dc4784aeda2be23cc5fd88f922f245cc47888fb097a2bb25fdd15f11e62fec92e88fa97f71304576c2c5153b45c441c4a99861a313254ac6a30bc12a3e25784a908dd2a1e2d285410b9a429486a46bf8d7e13ca253c4a718d929f626684fe94f31d9c3a14a738cd21ba229bc53706a62b0a0d7c1af17d527f64fe90fe94d334a469682851a61299634191e921ba4b02530c78b088247424eac5ef1bdd22b61f985ef1159)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31dc0eb8c5d030600ac11e400782e631dc5e0802b000e075c62e81830479001e0b98c77000e31f410e8bc117be010c17e802b022a0d2c0ae872b0dfe14341a38089083d1436015806286972f040c18c5d02e631dc17e84af08be41b43748ca0847b057439190c70a1905ce5e0823d178205cc0518bde82e70d2c0b9834705fa0f5420e417397820d2c0b98c91068e00ac0ca815d0e46431c64c88cb18ba028c2ba8bdf220e1ad43058c9486972f040ca802b02ba028c5ef8723218e0bf41a58c910bb21ac494b86b599220f8c5e0802b032a057439190c705fa001c63e84af084632644658c5d00aa317c50b824d2666287c5158a27097a321435a8bcc8d634a5c64c88cb0c1631748758c9486970654015815d01462f7c39687b10e46431c29d8c07193207c43e18c5c85fb0bf41a58bc08bb30e6c1da848b19110d2e63b823d0696328217ecca106962f0401582fd02ba323439190c70a1a143e0528bde8a1b077c0eb8c99039231721a5c4fd18250bf65e0845d08a606740c18c9118ba16842ba87a306fd08e6398872522fd05ce2118172822b08e4107811482d7001c0b58c7c85f7060c0b142dd86a61bda11cc115000e31f410ec2fb182505ae0758c12822b001c63e8c77022a05ac1148c9c82d731dc2a28115000e31f40b5821d032e05fc0ca8c7b17f2324462e8bc10c4a00bc05d8bf1043208dc287416b8a8a001c63e815f0e521c445fc802f02d6087463d416b9da22fe208ac11517ea324208ac11518ba05fc07e41159902001c63e80fd032a2f045f8824d190a0b7413b835c800f001c62e811505fa31dc0c9816b06961ca43ae823885ef0bdc650423998ee141c11c8bde8a0f028c0538bc1191a0d5601a804f17ad08e60f68c8118ee0b842138429190a09cc11b8239043631ea1a5c2fd18ee064c0ae815f0696150464a416b85fa31dc0c9811519020b84648853b02be1c943a3816b21ce32520b5c16b18250d2e2118033069505ae211874d192232245fc8355068e0d3464683b902d632821aac2fd18ee064c29d815f0e560cd40038c5d02aa109c2128c430d6e326464e857914a90d2e3a68c8885fb0d2c17e8c1286970454640800718ba075464282db096212bc23081d7026a2f7c22e84ad03b20f8464c845f20da0d2c4b489750bde25ba1a5c09315cd045608a8c1282e70d1c1a9835519120d2c646416b89fa107a003c007047631ec21382370bb1001e0b58723218e001c0c08172847b02a464641738e2605b42b48047193207cc5ef416b82d6108c0b940078846001c0b9c5470a8232243a68c94800f001c398872502d741940178bf8800f321411e81810846001c358872302d646ec0b98c910a0e4194019802b1912084e7b48bc082d706042118001008a41948bf8bc10a8e32447b48c88800f321411e81810e26321411e81810a1a05ac63d8213000e05b20b5c45f04d211840b5826520c10bf617e8ca08de700d4212842900e61bca22ac45308a91c5e38b8b0a909b101c2058b3c9077108c973483988ea458a41bcaf715f602fc4b248338806102c59d47178e2e2e2a414d08b0e2d14262b485088c7f16b40e4863f034d1fd633287f48ffb0d3424547f7899e49f23ccc3531b0d1dd685482188cf70ae433d476d88da30a237bc02d1985122e019848a8a87150c37b47598a7e366209ec13d19551d568f291468dbf12fc3fb431f8a8e0c7a368c5b115d51b2613e8b8c8d6f150c56141038d26040a185c1c7180501fe03f830a8553320c03d40cf8552033a18fc033063d178e35b914311cd17062008d16854b082444782e708860a922c5c10509820a5c58f452182f20992255c4d909aa1bf2245c54722ba058223cc03d0e9a0ef4959887e88a33bbc0c88ec6889b11442268755030e063c772445188a22ff40c9819b1e5511467638ec303423b3a226c17f030a290a225cec50896182c3078eb0889739843038e5e88773af475786091d7510564b9896b0c6e25c21fcc6030d910fbe16a8603013e1d4c36486c11b850a7e14f890e87db40b4818860720650f363cc881d149d04b609688c6878302242f1430387ce12fc220844b09e646fc84842e38342066c69e411388f20f943cb8774816312fc5ec407b822601ec05842c3884211cc22840b18162212214fc63711f908c634182bd24e506ce1f9841d1d5d04be47f8637123104b631b88d68227044c03dc07b025e04b40a0c2c306ad04b609680230a56086c0a1830d189a047c13e829d053e08c46658df905fe0ab40d98759112904b60a1852b0046146492e821b053a452c14f84db0db61a1c94d8beb04fa33fa089c07b084a044c27384cf028e04b40a081070606253c89e412d80f6044c1e6812f0a4e14ac2908519108a20f4096884d0c9e18dc171883305ea161481e86dd0c0a213c2f7903885c7051c8cf8414825b01ec6658113825e02c4420884510520fcc23d830d002a1094011830f0042006c626883d0f961ef43df87b30f0e1fbc6528cf7088a26fc2f7883302a2213a058d26300f702c4096807b022604bc1e083ed01262e14390882319920b8c1fc891085c7024c5c28721104633240a2919f02020b8c38b43ed878201ec1f6848507de454220ac837108a149c2958519079a213432785e1107a18dc75c43ef828a0fb61e080b11e5a21021e0c0b1025a044c09783c10126) (ReplayFast.packedGroup 6 0x23c240cc409103123c62f7861f0fd61e5c86c8a4e8b170ac42c548e78ad217ca459c4ad1165237641c8cbc8cdf14d433748db8c1a2f423b6c4610ed923660c88cc48a8b00ac2a24759805a1d623d5c03d15d101d60408074886f10ac21b44e389121eaa1e7c4e3079d233601c8f34918f119c66f48b38946387a224c2bf089117662af85d8845343bc114916c82b7056c00548ab975e268c2fcc2091121114e22985f891430d8c03448958ee6289221ac423086a43020fac15502ae07d2270c4e12495224e0f38fda91230ae44a2488fa25624f2443c40f238921c615781488bbb2f8c82845d78bba175a1fccfdd05be3f2a087c2d507f2036c03d810e87f30b541fc809f08da04ca36acdd71d1610bc74a45e38daa178c36b4851a1421754899482981d63a5a3f6cd450f151b760ee8f968ceb180c03d91008c7b0ad4068888e8bc71a1c37544fb901619d2220d1a521ea20221d2d2cb08350b3625184b30d550b1e2f785e2826311ec0984277917a1ee4776844308822492139c273051d05264289278827f0f8403d4097812e2c0431e8987026e025c58083a5012e2c0431e90c3130d025e04b9263130d025e04b8b79027e2dc45ba847b117a1ee47768b72812f2dd40a48b77027e2dc404b89870c7a2c043f087b9212a469455f82c704ee29ac05f829a8293025c4c3863d191e2c0209cc1431d2d025e04b8b010ff60e92098ceed21c6227204bc097010a29aa04bc8dd11b60b3408381390262025c88d413f827e2fdc36e84fa827f05244c3813f0fc62c0209fc13f16ee1fb45bc44fb960204fc1d2cb77052e21c20a4cbf710520e94580895f09f6237446d814904fa3e2c06b923890530e945808293853a452c01a808b021643ca09fc88116f2332c580863d22be261c55f813f056e2dd45b9826d04120a4c2878b3908fa1614414429396e609b41498b6a91031b645fb485184122142438c87116f218f46f1898690ff04dc74b48718d0621fc5b58871157e457c5b883f518f22dd243fc6830c7a261c4388dd1157d21c60d68b748c7b2dd45b9933f13fd0e961d28b790c7a457c55f463d804e2dc431e8b74874b457c1d247ed85661fb45b88de716e91fb614b88710fda261c5ba8145020521c613490b116e921960c28d50863f24bc18f48619af63bec0ce8ff690b72f840fa485782022a3222cc45708b215fa3b1c5750ec520e6187831107b201ea408c4c310711fce270930e821f026c08747e787f60c541d347d588f613ca2cfd2870b3d1f0e3e18a531c651f0e3e18e810302388a3e1c185031e38623d1cd25030a349a3cfc40b0c411dfe1178cff023a006468d475d88161004501434b8fce2ee41a582811c851d6e06b879e8e8f1d1c0cc819f1dc91d1e7c781951ddd1c4e26089cb07fe493a37bc0d5026e03d2379c7b910111ad686c910b14c11ac64dc91d28d1f0ac415789608d1b18243088e6085cb041415887ff05c90b3e07082cf247d19be3038bd48bb3181c8f845c38b86029c0548d1c8b8734ac0528d9e8a8b14ec0ce90448a87144c5f2453d8bbe05ca287c4cd19c1093e127846e8a1b153c2cd450780f64ab430244538d1a1a3c88092ae86972ee4735428b9fba0a2c7df42fd82aa055c0fb428b85163db211ecd53047a3cda17bc1f11e7509ce3af8768847b0674764423b856e1dfc913422d8b9620444e542278316327a10ec545043107162b4871282cf16b426e860f0abe1d0c3b385f0822b153c89a4007800e31040b3823b022a07145f9411582ce087463b8bf9022a322464880071882108c1168227193a31f421781a10cde286208ac007188208ec10e8c7702a6108c3f9836d191a1bcc08a423b82ce001c620823d044e31f2109c3350fbe1f547ec859082cf320411d829704761a4c10980071882320421384230616325434a835d193a059c327423b8426320410e8c77000e31040a984af094209cc64a82f718fa0b841ae816705fa1abc112823b069632440d0861513cd0d2e66985750b850bf610e8c77000e31040a989eb0342061c0cf8c9118ba2f04379850717bd0bde5fc8273000e310410f8c7b095e08ac64e84a10d5e0f2c00382fd188109ce003830b1881084e0038c4106162fe40038c4105ee089464e82d9069631f42298213191210bc10e8c77095e108c25086af1436081c5d04213800e31041128c9d043a31dc2138423085248243a6839b076a3254646853d0c2e174c3ee875b043608dc13981a1033e084c6484453993a001c6208c810d2a0c2c64a42f7990231ec13f82f68697001c62084af0942087c1158c7b193a0c2c3578c81000e31041858c950d2a0f2c17ec4230a863224044920885ef304c17b8c84847731f463d821d18ee117c2308c5d04c6061c11d89c8843b001c62081bd000e310485c8c9d000e310410e90bb192108765fc80071882429c644842f043a2f04211845d08a616041a9838314b908f6230845304d203e210ec0071882054c3798007188206f45fc8bdf043a31f40038c41096212b4211845d08c22fac5f990a70ab232446448c9d085e19bc50c818f18ba07641f081d5171e04d4049899c843b001c620822b193a2fe410e8beb214e1554113821f191232546408c7b0d2a150a10ec007037a31020b9c03918a905ae29d81850aca164208ac0a717bd001e0b58bc1000e32342878bc102e6)) (q (ReplayFast.packedGroup 6 0x4bf400e84db05ed14de77d806f09de1d4c6bd92fd09b615547fb856d0aa23c8c8008fe71c0241bc2fe85368adb4bf426d81c319de33cc17b85e48aab070c6778cf3003a0bde85981111d2d01be037803b038e15b47cb406f9af63e5c31e8d7b1f2e3bec0ca802b09de01bc7fb853b083e0d1c822853b032a1cb43d880a3116501be77d8f970f563f9c2a384ef083e0d1c1f181950b8a4354985848b0e4612f43e590c7216a1eec05187911b760ea494b838f1ffe137446585551ed9003609c800d006a01bc17b81bd2172022c8539001001e3f9c1a38e01085e1adc018868a85ef3ff46778cf31df60bdc2ca8ff7033606147e58f3b0d5b03a402780f114fd16562778efb0ac63fbc2a085b71fce00cc1cf8045068e28ca2b1c03519de33cc6088ff7033606142b1434f84aa11ba17bcffd09de0d3c01a93071eda15046088ff7083e0d1c1b68fe7112a05847ff872d0f621ab2037c00d1ffa04e42778f9700de0bdc2ca8fef0e2a3fdc0d0874590523f2a38ac6170b6e2fcc7f381b50a7e0e7c7b685ab0b9e1f643ee90b5215601c46dd8d6f068e1bfe18d80311c01165601a8cef19e630447fb818b0342158e79d8fcb009e1586074806906ca0ddc56c42f789de0bdc1a7c75d1fdd0bde7cb80351ffa423c7f3853f11623db420f834706f20bdc7fb8dbb0c2a01c4567873d216a3cec3e887451d2e301c10580eb1ffe07bc1fc406f9f2e003477d806f0326065c0bf8fcb1fee3cec13c8bf0816f00d45eb406f9ffa3e5c77d800d027201bc05b8fef0c2e0d3c2008a6e869f3ff477d8f9700de0d1c7f781cb069e142e0538dba869f3fbc1a78fe70b6e3fdc20085d911210d3e1cf848a816f0d1c2a08ced19e20f8c1b683791fce3fdc019816126161854394872d08e61f2c38886fb0f621ee42c885950a1615842b185cd22aa2fa405b80c280df20547f7804588022132014c9071e7500366bd806f005206f485e8ff7008a06440d290b9214e3cec7e590011fce073410f8307005a075c7b68fbf1c0236ec0a7806d017614dc021800c808b06f407e402980de35ec09c8f97008a068c0cf8ff71f96153c10f822b1c023efc8008a09005202ec7f3842f018e018438a87810d6d01167cb8d7b09de011431e8f971af6107c1a392b705ef3ff47fb85351f2e185401d8073011606d47b685ab00c63cec0f88fff180e157c20d87cd07862b2a031c5650b221ec439b40459f2e35ec7fe863d1f2e35ec95b84ef1af6107c1a387ab1fce00b401d8073252e3ffc30580451e7621b417b4045808a232c39a86ff00c50bde0a980550ec605d68e5802480df35ec7fe81391df615040ba8f97032a2f2c39687b1069e0d1c0518dbb00de3fdc30a8c0702d60bda037c63d032a2f2c1a380a31b761c8c85a84ef19da33c41f187ab1fce122c98584bf073a1f2c3dc92971ffe182c54387591eda137403792568eb306545e580a31b761c8c86388cb0aab078c79d434f9af604e40ba88150c7a3e5a0bacffd1df615046bd84ef069e3fbc3a98bcb0aaa1c8c39687ab007a1ec47fb93071eda1d641a386ad1ffe4a5c6dd859d02e91d6640a8fee8ea73bec6bd8cef19e621840c181991e763f2c20d841f03ae15d4849876d067a11bc12a90d3258607640ea87528aab155404280fc8d5b181c60245559fce3fbc277841f068e4c1c7b6930b0f961f1438481610e4642d410085551e76075c0388dba8aab1674057434f9df635ec1a78fe70aaa21840c1854d21a23cea2aac03d0a8235ec5e5872d0df6100420593070d5a173a1a7cefb0a8235ec1a7839f0eb2122c19a81830fbe3cec77881d91ffd06fe2aa81bf17d522ce6038dbb252e3ffa455d14f02c10efe1df8dba912b4a5c0ec8dbb1e7606142ce872302c122460f58ffe90ff0d3418d481589de107a36ec56f23311ab62d58f6c8d57077c6dd42f785ee3ffa2b6cd7b0116028c0398dba809715b402581708c7b02a47f7413990fe04e21f7c10707dd13ee56e8a2088a72e040808bae845b2b040808ae28107020c582417583b23cea09ccbf702ea04e474b822d09f61b2c5818b8108a6224227dcb2511562e9a229cb0304122dea116c96d1342269c6ab89a282eb2fdc09c8175045a252474b8a8d0d9629b2116c68709b61ab43558551045a3a5c22986cb11be23845bd89050c062142229c6870d5a1aac2a88b25174e242c486885108a6082436e422d8d0e136c35686ab0aa2210441f8851107e2104343908c82eb04e40ba8bf7134a268c4c489a112da0824201822d0b0e24ca0bac17517ee13ec0808ba7164a20545d644fb96062dec1588209020a3f7431e889482eb2fdc74b8fd71fba05d47cb88b316f62ea447884fa916708245818b271166465a488cb7f02022eb2482c41b16da0fdc7f7489585a22b0240ac2b11396225440a48fd85a2014208dc11b13bd23ee4b385cb12e523e647c82bf05622cba47cc96f056626b20bac2d7039e07740ed81d5046e3db47ff8dbb1e7605d487848b38bce33bc6798081022e044486086910a9212e47fb860f0c323ffc4598fee89f72eac5bd89a11752131c45e84fa91e3172c0808ba690b744ac52092bd127920360c48ed28a4319ac29043cd8352216c0fd42c78b0a11f42048655058e0f3419c88f10f0e028c1ad42158c8e2032086c215021923de34383ae91e709b409848f18b0a) (ReplayFast.packedGroup 6 0x381c0c18d7b041e2b2417881fe822b00742a480011ffe00341cd81d7226a36ec1a390f10e7a42ac1de8fe70066151c18d410d8d4e007205cd0a313d900b600e81c30001007e0c78fcb043e00b4700401d9ffe3ff42d28001001a0e6c00f8ff70abe181c33787d90fba42d43d790ab003a02e46bd810d1eda43c426e85f31b7601ac1e18ab6821b06bc2ac855b20023f9c085c6ef1c0102e600e8fff001a0e6c33787dd21561e9c7f38001037a429a00ecfff001a0e6c33787d9216a431c0008efb003a3db48788dbb03ae3cec0c28004803b00341cd866f0fba428c77d801d1e7606145d8802f1c01007e00090bd003d00b67df86ef0c4a1dda00fcffd1ffe0004006801f1af63bec2a0839b005a3db405c8dbb21e21d0c37d8ef1262a3fba05cc541009a35bc05b834706e63fbc7f38ef100661dec18d402d9df615042d2839b03a207346dd8f3b0ad24c547f786091de20f1456587d8803f3bec2a08fff000200b47b6801f005615040eb83be805b150400e801f9e76060c179401d839a000600e830b0001007677d8f97003e3fdc0cb801d1fde0004006839b0171007e77d800d0002007c7cb802d1e7605fc2b7839b077a3f9c2458347220d00b62b785490b62055488481f10059007e000830b003a3fbc0008f97001a0e6c77d801f1fee065c05cc3bd00931ff47f3401f9df63e5c7ff8001003e00341cd80491e7605fc1de80b91fce3db4245834705ed02e60dd80fc809343ac000401d805200060248fef1ffa00747fb85351f2e1854006839b000202e479d818b0aca029c09c40b9822a3ff2000cffd1ffe16940248839003a3fbc7cb8ff70c2a007c000803702a600341cd80b90cde01cc02687d9004a1ebc0858f3b0316239c1f885d88217013401b8cef19e601a46b4848901a602840868c8a80930074000801f00920032037c037120d01267fe8ff707360ed402485351f2e18541cd806f1e76062c2b2810b1eda06d407e406f806e054c6778cf3009e2f840f8806901b210341b2837702a207bc03d846f1fba0e1c12a88f9149201ba024cfe71ffa3fdc7cb8ced19e23ffc1098f3b031605342af85a5060e14d430a85d90cde0d441a487d90fba1bec86387af0a221f443a581c502e217c432e86810b1e082c15b804924b647a2109c0371ffa013c03483470a6a19bc3ee90ab0dfd05b61b985a0803b007c000801d17e505ae1bc86dc827336ec0f58f6d021716ac93b873680970d1c03440019ffa3e5c0258fef0c2e003477d85410736042c79d817f00023ffc0538dbb03d63db42d585cf0fb21f7485a90a317da000c5d8400182fe150477887d90fba431c851876100022ec2085cffd1f2e012c7f786171df61504006839b021604560f881e51b763db42d5909d00e1042e00f8f970096003405c80731ade07b46b48fc68173142c7f7404b9ffa3e5c77d8541003e00341cd8ced19e20ed47f3803300963fdc30a819717620c7c394872d0e221bec3d88fd90ba6173c2c784c50b4e16a4928880b10261ea43d2867300eb02e4061404b9df600cc7fe8f970a8216041aa8f3b02fe2ec4245831f0e461cb423a90c70df612647ff804b039603f2025c3e300be33b467881eb1b76011c625804b02da15ac1ad878522aa09040f48fdc803f007c6bd8f97005218f2016d06703de141a014c3b90019007e6bd8f970c7a3ff400f8d7b1f2e00341cd83b51fce14fc0148ff70c2a068c71482130f4d00a67cb8ffd00523ffc0a9854f0ade00b2037cf9707f20c041ae402d875a0edc6778cf301463a5c6dd83d500f6044425c911920f900a61da8fe7005a14fc1cd84990fb21f7486390ab11960c6c3d38f3b068e04547fb401f803a3bec7cb8d7b032a03f200ec0890019003e2238050801b04e4006800f06163bea007ccf319de00a40e1801d006a022c0378ff700f201cc08593071eda007c7f7800f25fa01142a184db23ce2b82007c53b1fde36ec7ff860d078a41743f287d1001e066c3a2400f8abe16441a3800e80df152403a401f8052070c00e8035011601cc6dd8079260e3db42778cef19e630442b1801f25fa106c7fb8f2325963f9c0ec80331e76159411c909880530c2c00e806f1fde3e5c01a8029011601cc2854029803a01bc7f78efb1f2e06ec7b680291fee18640cb84170b620d341a383a91fce0c343a6855302d63cec0aa85790e3e14c432085e082d7065c29d856502d61f343e790c70e4a05c40009044869b065c4bb8fe7069a0ea220bcff70a763e5c0cb8fef1ffe01141a38c070f9a1f3c85a872509ba000c822402983763db42db8fe7005233347ff402999de33cc014834706ce0dec1d4819302fe3f2c79d909701d211ba1d4c401091500a601a82f702fe00a217bd2850e4642d48788d6f1b7501be77d8f97006a171427783e318223fdc0cb83a925de022c7b6806b00de3ffc912841f0bce3c8c1a382f6875313bc6088ff7032e0f8c2e281bb1eda01bc7ff9297083e36ec1a3836d00da0bde7f392852616122c39184bd0f9642d43dd81a70f2216bc1d4406f98223fdc29d819700de0d1c1b68c071fce1f3c392928480df30447fb860f032e105c4bb83c31fce41743c49284803b0c2c00e401f838601d4045401d803a14dc7f7806f038633bc6798dfb003e01141c0803d0aa611e425591f9067e16cc8c585e8803b01bc0e18cef19e6))) (q (q (ReplayFast.packedGroup 6 0xff45bd4491810a471a1a8d2c705060d42165c33716f50a8613e82cb028e022404282a1090e3f3a150c27d028e133c6708dcf00f60214150849102121662235d1270b1e1d42118c40b04610e1e2c79126868b0a8413e820d1bd10c162aa8aee8597083414d814304fa0a8437083048537050c14d4135826a11ac1a28386826b41ac1f084b502690a6e13e82cb0535169e0c78e2e8b2b114c4d34591897e12f404b422d845a2572153c2a7175d163e3938a0b20e914de20085368adb15d42b04563a5ba3f122acc47b0b0e460c77643bf877e156469281a31c4515862b185611cf620322b5c2c100a1158e2b08d4b02fe35722b0cd6d1cf63b9a2afc911134913ee27d89328ab30efc0cb81951a69155627a87b9117a0cac4b045438cae194c3d645378816262a1adc9b709e90386205820700c216240708f7106b5145e54786d68053146401445078b0e09bc7ea44f1a0160a047c1440587ea2c42070c4f1080a16244db4011a2da03cc00880190a0e2fac28b821b01c1138e2d090d32586138a008c0f7091201a400880370a0d14463038faa8a170fa44ea450980723842283c2ab19fd13161ed913885bb060c16e449988ce1db224ac2ab0c5912461ed90f284670aac1194235855608d2117c2ab045d123e1ed849488eb0aac6434437873610da070c0e11749110e155871a887b060c284409b813e01ec04d43d5840e161c33886210c6617148c442ab855603820d6c2b903590cae8eb912a854f1e0c571429da2e237744a6425192ea02fc59942298c6e0b4a108c80b0d6a204a070c25104220f6c0708229054e2a42114c0e107b60cac0708229053a11d414a85f9225108a607083db052a03541ea8137236e08a45d382ad0d8e2e621eac0d501c20f6c15381370df208a490b809f1502131433e83db052a10f440d8d8907a910f68958ae324062b321ead25115190cae1538a8a835b1da433d909521b212442478c6081c30944108829d035a472c153844307aa130407088f91bce45c44d440e181c20cac2608ddd15250cae33e83db052a22d445b8b2b066e379c3d08b05055a18cc31b84d9200a2c6c21e832b0135110e1ea829d054e130414a835d056605221eac1ad04220a9c14e835d054e0a541ea827908862a2409b916e87ab11cc169828f8c6e2a6a0d6c21107aa0a541478499054e19fc02881ad152512661ea8211051e0acc14a84c102910a3e33f8295051e01445da87f904da1f6c40392931745110e4a8829115350a3e1538a45052a0a3a108c49904220f6c1538a8c851f13044384275851e110c066827505a512661ea8211054e0f2c6f1894d0917473c2c543ab89821fb2169c4c10756348a139c2d3236d08466f18251052a0f541088273054e19fc3d0847d8c6618dc93a894684e70f54148821187b60a5423a82a70cfe0414158931f147a19a406c827905a2098407e821104e6046223ac3db054e2522114c4d50451118e0d081871c71105e301932c881b469402842b7856e01421fcc1851ab90fc66ed8a3f1d7d0f6e1ed8bf6857f336c15f43db804e0a7415586e2879b07d41e6802487ab0a7489443bf9a56397c0ce8e16857f0af46048aae857b0afc15e43b788fa26ea15ec2bd12a50ec631b8096875333244b04251854e0f2a127c251049d0d462629250869f020483a92b0869b094c1a74349820e0b5a198c5db10a10c7e20089de861f100c5c0430194f217ca037c37900dd0bde53c88da822b045472b42f38d0e4a62178c347083d0b762ce872317950906078823d81d24a1a014c52b062219d40144239881220ca109c23d042606140c88d4084273bd46bb81831e6d083e344926d0b7103b607680e508dd082e276891a838b47548404135a3aa04d20ddd0ab0d6d045608a8da4835f18bc10d4175811242ea0b8c0a1027e433a0a8c45f095e1b3a0a6d2b5241104fe02980a0827342d40024115814634c2086c17702e9042e02780350ac100b60758e9080530c3c09f401f868e0cc200ec117022212e2000c01f06160002006c56f0a19000600e8001003e3bec00681d91e7606146668ff6801b007c00e8001001a00b46bd802902723db40ec8f3b1df60ec40e181df1b76042c7fb8565021a330484c410b8b6215242b7820f0da2118c64783db0c0900b600e800100523fbc05286aa805300a400fc01d000200347fe802d1fee14d41cd81d31eda053c2d581151df606f408590b9214e40047f3830703b23cec2b2801e8217045477d839b029a35ec0ec8f3b0aca06f48538fe7217240040ec8f3b03a63db45648dbb21321cc43bc810a829b045477d81bd0736076479d814d1fde23643e787790f4e429c7f3414d87360ed416e8fe6822b076479d818503b23cec2b281d31eda16ac6d386aa805b0074000802d022a3cea09cc00103a6007208ac56f1ffa42f477d81d31eda16ac09c81831af6077c6dd87c90e7a045405cc033017104e685e8efb03a63db42b781df1b7616743918bcb02c235ec08ac1c11fcd00b600e81d90001007600e830b0059043629d839b07720ef47f78fe7006621fa024c40b141900b677d801d001a04347fb802d1e7606141cd83b9077a01247f7402d803a04546bd802d001a03f40cd8fcb009e05541dc8035107203ac91d4115801a0e6c2a2872b066a1e9c1de8fe6821b3bec0168001021a3db407e81151e76) (ReplayFast.packedGroup 6 0x7209ec1230021049616b86e7057e3a7a081c089002103f60a2879281370054011852f01361be2070c59109ed02ae16b82bf1cb1004615580110156041c07e835d027a0f2c26081bf026e038489387bb0206362487c8125051d06fe6f180aa827b136c65b80aa81fb04f4055c01105d60a744a6893d08f60b9c3de87b301560f2c23e919501f902ae14e894d05ce1f143b982eb127a02ac4a5835706ba050c0df4357855e10ca14ec2eb015600441c980bf05ce1f143b9829d079606fc1ae82b107a906fe26d930d0db6452c13e9149037e00d43bf429d80220bac1c9829106ba452c02f86c9053a040c17387b9212a1ef43dd80bf234a4c8443d8a3706ae28d440c8050853b00448bc829d07960a441ae42e7802241443f082e702050e4e0088a41020a469415d9095246e1ee408188090eae29c42688a6285d702ac008925d06ba0bac1c9846b05620f2c5148687075e29ea1c9c2eb015609e406c8669002202fc8a880f3091200d4168912c85d702ac92e835d129a4cf433483930f8a1dcc06c827924ba0d74175829707961a1c4a58209113a0ab4140844f04ca07647aa43938022414440487570726040a175d1cf05d511ae24580108727250c2688940815702ac07043579416141a070c125002241444048757020629d42688a668157049454d812512a21ee484a91a5148a09e43e287090f7a1e1c3dd801108f602fc8c8915101e6040c244805f097a299c20380ab011a292c1ab8a7507262a5c07080fc86af004425e80bf0b2e1e449908811062a4c5c1e542c9a1c21e2a118d209138e08d2092c1250206004411882c906ba49d48bc863307960a5c39c432b987e4122164c12502060a7626a8483189a09f40a186c910fa0c3407b8a4d058908c60928103046200444a6847b053a0d7416483cb0f161ee486c827b10b50b26092917902050a76092810305ce004411884c105390b1626a829385560472118c12514b6040a0a3c2ab196d04960928147020e08c40088473097a0cac90a8a40824b04941ae8899002108c609b8147802212f4092829d06b904960a1812504620b140a392e3128108c611885dd002108c60288011046209dc49e810705920a4a118c661002211cc25e823085271ae4820808d115a28e20a3c125002211cc25e840709e61ee486c9263111e498c00884bd08e6101c27987b921b225348f582ad06ad04968e08011802204941ae814707b6133c08e84b70526021c364848704fa1e4c7c5807b118d0a4e008812505260d72092c2d90022296409242ef8c02221a045c0db01361ae2008c011026e1be4039808a802300441ae8949151a138c545408b85564aa4177808a87ab046407e4011828611ac00883d507950046349827d0022050451e401185de0aac4418885046e2a340808a6d2476035c0084507810e48ea1eaca8d07aa29b4080846a87ab136c155808707aa45cc52b864904fa452c5f5877e87ab2a3454883d508d704f44a443d58caa021c1558883110a4af440e881f0f661fbc13e9153247645e43ad8a1d01fa297c545840907a90bbe0438035007a29b48a58c4d06ba040c177826904f228f454681010cb225243ed8107026e1552177c0f3026e215c4a442e7a2f20f2a172c59122e10b1e260829705c9040e1738a81028a0bbc4a382c705ce2a04092810315090bbe1738a810277133c1ed813b22b50b1e1738a8106ba0b1c3f18946858f11ac54482e715022a140a382ef024a19f4080809715060b1c53b840f881e257a235c2e7004e2a02173c46b128e1be48db808d055a141c1ae851114ee0fd429b858f239e0b9a2c7c50706ba11ac4a38137020e0a5c2aad153079514de3b487710f2e442c32d451188d620b44a3450788d6498c4a3446b950a11ac283851107961f843dc9095234a497451d451188d611ec8b98a3b1ee62a0a283c35d1506138e99f80fc88d72a2413b8a828543080415082a288a7364c0c18f4e875718343048f111e96060c6c7434581b2148217fcd151f7240ec30c903285970b2c7d38faf0c123ec2165c2cb0c2618347da42cb8a223ea2151cc710c22185c81a42a18c1e1864817429b92ce02fc583426f9caa068c69742398cfa0eaa0e3c235038e1aa2116d18b25710836111850d0469048e0a1812304fa0a8411c820d045a0d144d1420d854208e413e820d045a0b6404482ca841b0a840918239068a0a8c13e8c6f010a332c04089331996257441f884104fa0a8c103858704de0a6c1068f8f1952329c2d084e31b9e4c8a14dc6db1abe141a11cc12304fa0a841518c8f18de0d14044829b05fe26a4424896117c608e217fc2a1054609f40918c8f041a31bc1a282ff01120a6c29b82ad054e1f4c2c842a78caa11ec952429b8a6e258c4c889ad136212fc23d84f30f7a1ecc652893a8473102c42387cb133a0224235412384fa0a841518c6f054209f4116823902460a6c153423982460a6c11c805104ee2bba11cc78302460a6c8d28089212a1bcc5c54123854209f4091822d841a4c62091c11f08a6048c044822c8247114c028827708f609f4150845300a2102c27c87b9212a0a6c1518105041a0bfc1568a2902462b5406584e90472276a229c29b05b2114c19b8555058202245c344538536163c3c1808908a5163e23d8f728aab1e0c5d54239840e161c60b84e31cbd0116022823916ae)) (q (ReplayFast.packedGroup 6 0x8ca288c05d0049143e4fc829713b914366bd8d970d2a3652283c5c31cba36a40518d3289fb3974730839f1cb513e66938d2b02fe3492279c13d13d50f46039805500490e661e8839889c7072c36b44d1832635aa248c7470922067476f44a789d21d3a1c9c39303f512460d18746880f10042018088880b0f3c20243eb8816101c4bf43cf88160fdc5874393849a07e2091c123012d0ce617280f485970304012423988f608e2151c6210cc613e2150c2cb0542185415142958afe04b213dcd750de908461558e9082870aac74b414185564a9a09dc13b22be022209dc0fd02760504796899a8283497c5d0413b8d66135413d92750c660aac8c88cb7027619f426088f90422379c34c8297165504ee5d980bf135503f6359802081071ba44124021810600840a08083872604ec59788b509de257c2438143028a2cac08f83eb0caa020c58d80fd082611dc5888af901260ce447c83cf01a2457c028413b87260a5409d811f0b76457c07f88f900a2415484a87690bfe4c021c9c6e9052b2fdc14a80018556000214ac08902060cdc0818295176a2e0c25f91710ff626a214ac295170e332441088252216414404b42958ff612fc47c8295135a1004153429591f20a5405f8e9f05ae454c13c84a71d0e070c5724337960a0cdc5954011872600420e3c1c700210d3e1a7801086630cc400842f385e60042186c30d00210bd617a801089174a64008447d8a7a0042235d0ed0021033e0678010853f0a7c008444f8c460042097c12f002110ce2ea801082cb059400841b5836a00420dec1bd0021070e0e18010810b021400841b1836200420d5c1ab002106a60d4801081030204008442f8bb60042212c5df0021050e0a1896e845b08b40084143862245da044c13d011100860a18020811310944d087fb05562ea45d383d501122eac5918de313420a5c15881051fba4c7c47e4089855610bc0838137224e2e64008808916f62c8c3fd8ba919c62e9a217c9a1084b00445d3810101122dea207c5e30dd10c4616c926306220f561c886ea86231fec16c4087810e0c4216cc2d9079b04f44b742d98276378c09d82d922f2266c01389a120a21f143b984db0022210c0678051055e17fc49a42d98276009c16c86ea82770f3416c89ad0ff604ec37343cd85b21acc374813b12be0f6c1e686b305b2210c1f5899b22be0f548a9805111f21a8407f8683225626a440d881d04da11dc3d98ad71ab618cc1e583b913161fcc2d1850f13290fae1ed9275189a005449f8dd887ab0e4437343cd828a1acc41343cb899a1aba1e0c13b057d0ec62ba850c8737136c3574139a18e04e21c3c42f1ff5005600a838687270054248422d802a08b204cc015013104d600a813486bb0054401434f802a0f32198c015069d083e00a820e8623005491d410d802a0432105c0150415071600a81c4842b005410a430d802a175a17ac01506610b3e00a82ce85d700543fa40fb802a03ea173c01523a90b9600a88c6855300548b240cf802a033a14fc0152325038e00a80e2853b00542fb428f802a462a13ec0152265072e00a911882d3005483a412f802a4162096c0150a61009600a802482531e443f34123933204045cd412198a2314c25c407b813601ec1f583f516f5026e1fb840308162db203dcb9108022dba011c1cb0021003e168800e804309f4155812309b6454c8a584b7006a1dfc0b4830b1379006e14b82d2802b2a6400d8519002a149c09485e08037008c154801b02420bd200dc09b002a008c15483db0a561464327807b1b1604bc00d88d111aa235c2e5812d052e3fea00dc02305520054097830d0042248448189190b0a0c541fd801b2031008604d802307b60c3414b80210b9645047f083151201008601183db0a56146400a864f061a23fc0108fe4825f1464011807b1b16026c1ed852b002a193c475812f11d223944628585052e3fd204dc015013604f445f409b813604a409e88a88253008c00a85270a320f04154409b8736048409e809a82431464011807b18fe362a04dc8bb115e228c12288b68047005409e8023117e22ec4578637020622a429585190c9e149c2f086eb224622da011c1290046048448a829101362112097c3b111d1048608181290046048493c87bd0f661c4c47480970dda217a094c023002a04f437589191242048463f88750b0e33641388fd504f2227a090c015097a1304481402985564002011c10311c2243400a829f121e04f429585190c9e149c48485e10dd6448a010c015025e245200dcea309fa408200ac015024213bc014807b0036248c080840f11dd006e00a81210f060044044801b22be226a00dc78309de04048af888c802b048409e809b00522124418884f1992208c3b98849002a008c010801b108a0d5c8af8cf6824304f404d8029020604a4090840b07c620e42f688b7108a247434d88fe8243040c04d81290b2204f4014812105ca248c46182b1020a1ffc08c8878824304f404d80291062213c159809b0052212441e884f108212f415340298d0e01ec27484250622136c25c80ff189222046478011005202240944029851e01ec2978603005220e4999808d07c60a743dc909502422e14068888a853b318c3e58900851f01ec00a80230042006c4248831108a20f482887c50ee60d5c1d78cf6825304a448641bf8d3e) (q (ReplayFast.packedGroup 6 0x1bc1a3836d1fe23f8429c8c0717ce1f32062c1b5005901a603480a5837a00b2034c2ab00d236e47ca84a7005a06d415580a51f9203c40748f9500d217b46738ce91ed603147f8818b1e72013c1c98c8a818b0aac0528fc91bfe03c401680e904563fec0348db919ce33a42a7824121e207042cf873d1fc20d1c0dd40a5855600b401d8f9500d217b46738ce90342067c0c38ff11af23ce40da8bf1120e07ec24480d906ce097c2374069855600b40348d79055602940de8f94814b0aac01d81a303123fc479c805518be472c1e84069855600b40de8f9500e6054c24380691fe206d40524069855600dc069804d00d212246738ce90342062c7e48f3903da03ac64580db069a0cf461c40a5855600b40de803702a6121c069804d00d212246738ce906ce11bc155802d02a617b40b491cb1e9a3ff43b1825903ed00b61558ef7014a00b4062815d1af201341558ce719d202dc7f881850336124479c415d855606540c1857e818b0aac052802d02ba008c10880c51af2079c7ed81c91e7215a47ca8ef7020614247f081610e46431c0dc80eb1f91031615581c9018a3ce20e4c2ab014a05740f18022818b0aac0ae8f95005a3bdc06288ca82bf0f8c262415d85563bdc0ae8d79005a02940eb8f3903920316062873082bb0aac052804d005a057405b8ff082bb0aac77b853b014a057c39182ab03ae074479c81391ed500b615585451af20574155802c82bb0aac0528ef71f9205740c981810aff3e540eb8f3882bb0aac7e48ef71bfe00bc2bf815d055602940f18f391dee1c8c86385b88aff0aac77b8dff005e15fc391815c8b7318e4449457f855642d486380a51ed6008c0eb80051e710576155815d1ded151615585451f2a029477b81d71e7215fc0e88f6a8aff060c2bbc02b02721c8c0ae4545855602a47f544a7814635e2062c725094d02961558db9014a03146bc82ab01463e52253c2ab0a8a05847f887ab1fc112460858fc8818b0aac0528f951b7203140538fea818b0aac0528f951b723bdc0628f39008e05fc3b087310e4a05844668fe0818b0aac01a80a51f2a3bdc1aa89071fe20d1c1b6853b032e301c7f087cf0066291a052c2ab1b723bdc6738ce9014a35e401a81b11ed643c439e90a30e6603147f584911e720d54483810b1fe20db47e4853b1fc2066c5e44491855628440c293151fe1031615580a51af206c47b58db921e21d0c3b388db1fe21cf439990a3006a3bdc062890706e61242062c2ab1b7217b46738ce91e7207fc50881811f9203a407885a1018a4682052c05f055636e477b8d79014a3fac0d88f6b21e21cf485185451fe21eac248c5311fc1117e2a5852e852b117c14a445185563a3a1cdc2ab07350f9e241887d05c9063e0c783e6857f124415f43e78da60f9c4328d3e87cf0674228430387ce0c0c3b54487806a01cc2dd42f785ee43c2202c1eb03d204ca1edc3db207640dc3058fb2875b0eb41cc43db9afa3edc30386151f710f3e28d85290bc2174a1e5c6410c8e04b21e0cf951fe2183c7fc43b78bb22c9a123cc27048e1854305900e848f091c8064391873e025a14ac45d084e0a520c7c6d30336063a19cc405079e022215fcd7319a234fa123c60f202505160a286130c1a3c5a0a2cf0b0c0e3c3209fc27d0dad047612382d68237106c03d8eae81eb03d40a28027099e0f6c08e915f069103d61e083910afe03d45fb814504561a8418583ca81eb46dc07a8027090e05141c880210d262fdc26783db09de10e43508103088604fc15f820702350afe7c88ee11be23e642a3802f0ee904fe1c8814501ea009c8238020823727a408d8101125103d60e1857f004e121c0a2839100422fdc4af84cf07b6139c040813f023a457c21c83c1010a1a84081923d096204241a481b1037a110c32180f502aa05ec027833881eb09a40ff8cd30aee03d407482e5253e149c43b886f10b21a0c1db40f581ea129c2378365083104fe8af81450722121c0ed8bf703ae02043f880270042133c15f8439010a1a84081923d217218cc09f91af19c23f1a09fc48701ea0b9409f8b9d19c2149c431885d10de0c6442c457f88ea051424384cf07b6139c08e8f331e2603cc2bf85b88ba7054c0ab80228783009c8af83c08a4f149c2e9409981324bac0124015a4ea313400a8dd88bbb085c09745db823a21f40b445d9817e25ca167d1cb059d0f1604c88dc859f041c167429b85362c0a17dc02b05f50c061e2830083230644760451982b214622ebc5d71e4a060c6b045d7833a06146a645278a4e3cfc0c18d7e8a4f067429345d38ba63bfa2eac1911c29174e76581911a85173e20080b30e0e1efc404431f9e2a3b4c0c88d4a834b0c7c4f2418f831e069469c425184a22ca22dec68f12e20aec55541638056058a2d8c5bd0b62008a2e1c92b012627c22ddc04d004916e64da81688b5f04f43754203827a080a2ccc0810049080e2cc8203040e2c6a2ccc9e30412285a171c1a505c501161f1807b20c601122c7c75d0112100c50045119f92063c79c446188c21174214851080bb115c22d805c8aff00d4079455587ce46a229ec4bf1bd5020e8fb80828a6f04f43a44531806627b21e8c15507a10f2e1ed83ca8a5f0564315812c80c7062c031452d810a0cc2086c1550219085634382148a570a5c3634527830a355228cc52d0c9e) (ReplayFast.packedGroup 6 0x3bb493c8c63087e12341e4808311ee2d920a1c1b7081604641048709015d03d607a81b681fb03f428881b681fb046427780fd0366050c46991c1020600545a841438286046427780fd1301050e3fd813d01ea046407e814302320a5c5b24143827a1acc37381b3028508e614b8000836704dc08c81b30a2206dc07e8105238227345a8917916c906ce09e8119130203d407e4119827a06cc57e84db023106ce09e823915fe14440db84df0cfa046426a84d915ea2bc482887bb1b122bec1a88de6823306cc08c8107052508e66f18118836704dc08cc13d12ca14440db811915fe09dc57c41ad894a12dc1494119827a14440db811915fa25948438a310f7242548d28a9f027a2be428888370dd6105c0d94119827a259428881b70d0e2be457d847b1ee62a7c99983af0bda049c04140fd836e0acc07e827707d631e207ec0fd047204f415986b3036e1b944c181ad057202fc08c850f02850ace0db8107236e04dc1568293097629920d9c1b70366020a11cc239036f2d6409e8af7036e25f4044933f13e906de09e8af70ff62d6c1598b5d036e2d6216dc4db019d0ace5ac813d15ee0acc66488230ee604644fa42c9810a166200dc51100360b244bd897d10021f82164c01b0a22020c4be84c124ea18cc87d8cae84730acc6f342298c6e08a200dc511036e006a114cde708f6130411c82db179d006e52d91b7143a0ab416482290c6e006a164cb4d0a562d72114cde716a906de2888a5b236e09cc50e82ad036e0a5c164822915650b2613682c8836f2ad40db8b4c85a704f43758000810704f404180f51685020e16980830ff625e2167c085059d0b4e5a4813d15e6020c4bc8297168e11ec169863714b62d02041c13d15e6020c5a48291168d020e09e840f169647040418b40881f04f457982b109de2d1c5a2847b017e10747b9840b18e62ac2182c50301e50b2e36c8a7c854705a416540cb827a014420580f3040e032c138858718c611ec098855905461ef43df82ad0ca217143d987ef0f2a205c31985ed081e0a32065c05101e6081c249917915b612f4239811f060a03cc028820722f22b6c1588a2915a209a482887b9212a360c5c286030196023408190510f8a1c243dd879100a2102c56292cb07124124059831500be41dc55c44938562014420582e91452225c3b7877115a22ae4383910b0926202456240f380a204f428889d31392275c23d8eed0f8a1c24104840b0a1a276429c82690ff6249c05f8bd301e514e609e851113a6275c4e48131055a0ac48db89268a2304f407a42ef86860bba286c13d0a1a03d44e9450d827a272414b867f13ae1e84319863724ea27421e7c55b04b7040c504415189d6054436790b304f9036e00180db0c0e096a155c2ab079d142615585d284270aac10944c5855616c200ac2ab0029129e15585da89230aac974448b85561432235c2ab0915071e15581c6883f0aac951422d855608b2166c2ab0599083e155820e822b0aac08a42f385560bca1ebc2ab0da90a2e155828a86970aac1a543d3855629a21e1c2ab08d50f061558e0a87570aac6a7439385563c8a1c3c2ab24d90d961558fd286730aac74542df85563f7a146c2ab0d51097e1558db684b70aac7ff425985563a4a120c2ab1c35008e1558022844f0aac6eb4211855639aa0f9c2ab1845072e1558c2483930aac7c941c185563bca0ddc2ab1c6906e61558e5683370aac698416b855639e20afc2ab1ecd05761558e4682b70aac6d240e785563fba06dc2ab1fed03161558fca816f0aac7ee404d8cea0132052c28d0acd02560698024810f0aac74640698556021a02ac9c10756056a026c27d0bc5011e14781cb0dc900b609e86e28007040c15580691b7200b47ca80a5036a3dac036804d014635e40018ff902d63fc474880551ffa04f46738ce90836107c84783c307a60d1c7f08539016e3ce402382270e6a1c0404a80eb0a22047c2b2859d159e1f3410485930d960a6a05bc57917de29cc07640a58556000c7fc802d1f2a01a46dc804d004601dc1d68ef71d22028c6bc80551ffa04f46738ce90206107c1a3837906da044408b801d1fe23f8464d8dff032e1b9c985869d070d01a615580031ff201540268103252d01560af804d827a03d415580031ff200b47ca8feb014e36e40548d791d2207cc07582ab1f9200b47ca8feb1d223ff40538db9027a000c7fc8ce719d23f6c16f833907ae007436186e8805b0aac0268d7900063fe40e98f6b005a3ce40de8ef70306077c39d8db8809b0aac108802d1e720aac0de80031ff2074c7b581df1b7203ac1558ef71f92060439d402d8556000c0ec8ff880070aac0018feb00d2040c4af858e8007029401685ed00aa000c0da81f680070aac0268d79014a3e540518db903ce3dac02a8f3911961cc438680690c7e000c00480c31bfd0156155821100aa045c09e80690206277c65b89290d9627a202ac2ab009a35e40528f95014636e410881ed1fb600b402a815319ce33a416f8fc901ce03bc64582490a5901be01086e6809b0aac06d8f3900de01340528f95018a3dac2d6802d006e17b48d780b7068e0db47f883c11fc214e403140db855600b40a980c500de121c026803719ce33a4483848901a60d94645846f03da096c7b0406f855602940628f6b005a00dc7ca80691b7201b46678f39120e))))) (q (q (q (ReplayFast.packedGroup 6 0xc4419b91790b22136c23d80bf09ea0a4c3dc80ff212a4154028827908ea0b6a1aec4eb0cce11ba11fc23f1a2108c626d823101d60a4c25b8353a2f2110a118d17904610c3608b840109f50c2626c86050bd505160a281851e8a181c7a3413d827a3c220a6d209029a1d52171c3b318a908de8168353203907ee1da86fc832b0e0432941518822006a092c26d061104860d580448237178c26c82fe822f13ec49680bf1409043e244801a818f0edc29c40578bee0a5c439404580ae008c2d985b5098a1494294851d0a2a10cc1868085021e315c09082c9016a10a4022801d097220ec25581171d4a38ac6ed80330a621ca438880c70c9e0fc208bc529098a043c09080230b66315c16484290b6a015c219851d0a4a0c3402284b9099e16ba022c4ed09ce13ac517860d0cbe011416b8656821f14a428e852500460c342da84c50236133c08b810f074a141a087c51d0a521494011811b099e145408b830d0866015c087924907aa3004092410f8a3a14a42928023099e045c042830d0866027c087807b0836140c757411b8a4a008c21980570b6616d408d811102a2139c00e883b20c24bb41194151823614a4011843300ae16cc2628515032a07ec0888023026e05420cac0230b66046c08880850a521474292830d0866015c2628515026e06541e881f702a30b5c2d78150832b00642148bdb09d2430208dc0810a5214742928023061a10cc2da84c50526042428885af0235048601a8c5702d1046e04280990235015e08184c501020214171852900ae472c24340578a2a008c1dc84330a4a1474294835d046e16cc2da84c5032a015c00c8429003a13b42748bda80af044408b8455010a0b241e283d100ae048459b807b1b22139c21a41218222045c2e2800b02421064273850308c91066088811708aa007421a8c6b1a121d3421e85471a05065604283b90a5213148e582c9078a0f4402b84190016392c72e8eab1c4238dc0ca857688332cdc03d84850cb10ee601183b90866149428e85150a520d742d985b5098a28bc268801d021a07e4316809d0836106401687f68c5b14a4316410d810a020408644d18a52008c0428081077216d426284290132144420d42e3821a07e215fc2bf05c61d1c2688d468c173aa4755860b1cb9101617384048cc71e6480d4661855e0aec28c416582ca04321d6c2971271066e0dc819b0346114203cc0790759013686984d9216e01321c1c383003519760cd80a90371018e29a80628acb15940c2929c88b716bc26c868707350bb622d80e305d9196e13e85028cb3467c3979180848309040cb84508caf140c805465386a6006a323d1e5003518fe06b82c8867b0cf400d463d890a006a31cd04f003518be212802c8c5b472c164413d9fa206047a1406f827a01ba023c13d008d013609e804c823b04f408e43b7827a0eda2dec13d0b79069609e81a4853704f414d4251827a09421eac13d07a90cde09e8336815704f40554125827a049215ec13d0579029609e80a4869304f41a44625827a23ea20ac13d0829178e09e85e28c4704f438b4619827a29ca309c13d17b908fe09e823e8c1b04f43da4605827a41ea2fec13d13c917e609e882e8bef04f442a45f3827a22e22f8c13d155d17a609e8aac8bcf04f444445e5827a2c2a2efc13d13bd176e09e89668bb304f458345d5827a2a822e9c13d1149170e09e8b028b7704f445345b9827a2c4a2d8c13d1619168e09e8b108b3f04f458b459d827a27822ccc13d12d1164e09e8aa28b1f04f4587458b827a2c822bfc13d154915a609e8b188acf04f458e4559827a2c522a2c13d165914ee09e8b268a7304f4598452b827a2c2228cc13d1251143e09e89e28a1b04f44f44503827a1b9a26cc13d0dd112ee09e88c0894f04f459a4493827a25c2246c13d12d910fe09e8952881f04f44b543f3827a25ca1f5c13d12e90b5e09e82d6879304f45994351827a2aaa163c13d16550ae609e8b24856704f459742a5827a2ca213ac13d154d0816322812c836f3c840ce85d483670ef42844041827a010208cc4d5094d03f61c0801a81eb146c0a985188107495400d4027881232b200dc083004e006c6f1897e8107006c08c808316c214440db829116bd020e00d88cf004e0a7c00d8b5f003606dc08c8105056245e45a7870b13ed009e07e8b63003706cc08c801b055e020c01381b711e62602013c02701e9006e00d808312aa06ce6f180f4810703d404181b2828709b48c340838286046404182b511e608242c58b648287046404182b511e645e45288b508107046407a801b004e06dc04180cb157503d609e80f501fa102c08c820900362af40a18985056a23cc5b3414381fa296c37c810316aa164404684730d7d006e07e801b0286046400d80fd16ce4cfc4fd41439e5a2612041c13d020a04641588297054a03d200dc1190106050c00d82910367009c0db401b827a020c08c814300361a4c1ea84168287050c13989808287009c0418237023206dc2c582b1020a0a5c33f82c7040a444484a875f04ea360a041c027028604f413981b31306024c04186eb082d06ce1398687056606cc4c042b38d0e09cc08c81b708f60acc1f582091dda1efc3f793330b464412159c68704e606dc05f83af0b42170c041841d0b0e0fcc75341b381260ebc0414143836e102c0a1879d0f8a) (ReplayFast.packedGroup 6 0x34c666800f0c2238f2069c0451c5e38ec055c617001d01ae022806b1c5e064c70a406b830e060470b404b81a603da022c0370762006601b81550146306460b8e17003239540cc8d2b17e2013c0358023008a152401a82eb01b2012c19f82c680d7028c01b8e17003239540cc8d2b00d62fc200cc0a3037200dc2ba849902ce078c0f08e590266043412481e502fa006421680ab035e1b5a0b3c037021715d417c80228147081c007406b82aa06ac0f08077006a038c01b857502aa028c2a5845f05d63b540358260814708d4124823280d70cfc1a081ca806f00dc03580a3077e09040b38b5302aa013c0858023006a078403b8253004a10a40bd82490c1a1ab20bdc10d0045042e03580a302ce2d4c1df80370d4e042c0cb8c0f181a1ab2085c0a3077e01ac0b38b53048200dc6198c311c9a042c753817b0502094a0bdc24d03de2fbc75981ed0aba16b43088dab060243c20b3c18b02fe388a086c27f04a9028e0518167006e05ec0da834b03de093429b810d000e09620bdc16700d6066c0da83d3034605ea051c06b02ce028c0d0818b1c620a140da8e2c834339c40da8cb882f739341428e7082cf087c01b40a38376062c228406b806e397c0358e2f030a385c10f806b1cbe38bc0c28e17036a107a035c03700d6087c0dc80371ca6028c13f824d1cb101ae0dc8037077e01ac60b8c1917de147c051821b017a03c42df40a39ca606e4051827f03c23962035c249049a394c13f8252806f00dc03584631d02062c719406b9cbe169c72a4037893601ac185803680d7126c03581b91c82059c1408e5882cf07bc185844b001d01ae0da849a806f126c16c81a104de00dc0c58e33009e307c61082a10c2a14d4284804b021e0d54289851f0aba15e42df816b1d0a036406983670b4a05ec2278dd51cfa01ac722803109ba059c243873d0e860d3c3e890ab0df60ab42c6831d106a17321aac2d90342126c137818b1c66013c01b835485b3126c740819f030e34d471c804f006e0b641aac17d0096036417bc10f01ed0b6601b857902d6013c6188c330a12012c16c85bf01a60b22150ce8303423ac212cc10b061605ae150800e821b0d2c0f6841f014609340bc810d050a05ac0ad8259033e0f4c1aa80a7010d09660b581a108a1028e1a581ed06f6028c0ad81f3850a3672051c37b069614dc20f81f301460f4a0f9cbf103e632e422841f3834207cc722828502d507ce0f7837d050a07cc12c810b05ee021a1bece510c1e003a1bdc34b083e390c0f68da1183a306c0518d2d009e2fc45f08e711cea0bdc0d08e6f021639a2086cda11ca6028c0868bef1a5909560f1815504aa013c01a807706e6009212acda11ca6028c69642539d3a38740cb8e5883970954124824d04a62efc0e5834d03e609fc60d41cb839609fc60e437986da08c400d40ff81fe18e2093c127013e4b82163c34108dd00e601c832e8577013c02542b38412003a14ec9b5114211ba11cc27908e908a6069863e8283155c199413b856611ba044c48324ea0894044811901ca14b2044c4d5090621f4626806500df040c00f4021867a0f7a007c06f0042003c09b8088824f027c8d84089801e041c0a0851100de140c044882d001d0226288808908363abc200812680df003c16a806e824f0fd45b7406fa36e003a028c01b1ae20daa007c229053a1444044800f0a8a0b1c3f087b9212a1034288829d001e16bc09d8051082e168a028c2290a22022409d8a29024e0ab415d85ed00a201bc97f400f845208e414e82b1122e1444044813b0b5e2ecc05f8e9f020600540078ba084731444037823886ef0eb428c437582ae1012031c61500c506de02f81b686e704247a64371897e15520fdc03d03f50d1e1a3841c86670d1c199432f868e0cba1b7c3470b41006e1c2801a86db0df400d436b86fe006a194c32900350da61b5801a86cf0db400d43218642006a192c32500350d8e1b7801a86c30d8c00d435f86c2006a1a1c35f00350c9e193801a86470c8c00d434186ce006a19fc37b00350cde1ba801a86070dcc00d42f586f2006a179c36900350b661bb801a85830dc400d406580ca006a033c06700350ade240801a85670d0400d42a9867e006a148c3a9087d03ee23a80fa845308a416c800084530a744d58297079904ee28882a9011208a41598291135a26a409d82b71bcd0ace1148089079a0acc163813b0ad508a604482a9098208a41e69171056508a61548089052226b411489a885230224260829122e22ed2154c29d01122ecc4d58bb7058201448e0813a853b0a7401086870a2201bc2358336853f0d0c35e429d80420a7436c806e853b0a7426d910d0d0e008214ec0210c660a7417986430c920c0c04484cd053e0aa408088e285530aa417a429f92260a7a181c6871a160bcc181891309b619d417a430388f6164427a87bd0f664cac8fa8050853b0084343829d1336342c1c0806e853b040c1d2805113520f34136898b0702022425e806f07020224010868709b6210c24882f5221e10bc2f686330c860a7418143a590860b6c010438190860a7c01043038606265217ac2f5092102e605c873c846f08dc6c6431f863e114c0ce83f88623117469b426584f2099207fc413003501be0818089066e16bc188806f01fe244c5c188090f72425416d911300a103fe04485af00de)) (q (ReplayFast.packedGroup 6 0x154c7ba418782fe0da41b3803f03121f1c109818703a607740c782810a4d061e0bf836703120da401f87c7030e076c293821303a20a040c7c5d71a76064476d418782fe0da41b3803f03121f1c18f85f5031e0d0c0c3818d06222ef40d88308832b027c0c64189832a06240bf82f306ce0d0c0ea81cd03b2075c0aa8103083613a41f084a3096612d4149803d05ca03e45de842d02c20d4c2d74195831207640eb8311031b040c20d418b8aae055411489c70b7e08120c4c03f02fe0ed4179800f040e06247738193031506260bf836706d2003c10383b5031a35ac6b68d210b0600bc10c81930e521c44064842b031106360bf8369001e081c1da819d1f6606340c9c5af0d3a1a941a9418d82fe0bcc1b4800f040e06747d9818ba15e062622d808505c5061e79081b70f45042627d8117097e13dc3dd879106e20e8c50784971425026625a8109013105fe288817b82060bc2037c03d00dd054e01e8103065d0506325814081130bfc007403f820648242ad8089020648242ad803f003e0adc0a992b5045203e2044c153011105d62c4800e82e316bc1b78eb482cb040c2f0416182ba0a2a005c07b0836002a0aec15d0ac5056e0ac81570516056c0aec28104fe3d8a0adc15902ae158c145413b801e101c20588de827318f423f8332821b37246e286071b8d03ee08784830665034e6598cbb0c1232fa033c06701a5035e2cf912b0b25034e03280248157128c25991e2814f07a4011408781ae04ea036c6d9214101ae154801a80c7003c1c1840905e208da027c20b02e1012e1ed800e808b06f40d881c30402011402780631c4e012c759406384d2017c00780631c9a1144758860901661c1c3b7828105d1018e3038e25030a38ea027c0850102013c164816908520a4c24f8aa88097061471e40458f86013c022400d8266040c0068037009601c4500404b806e04cc203404588ea043c02582c88077011401d8e66808b003c1008505006e102c1fb84030206237c2e18b6d038610ec2f681bd0102021471581df03b2071471f8a0113120604301891f170100de75780a7185a30bc055806b008a39fc01b86ad23d900de0228e7f015600341b780370266070c22d4045808a1c8c85a80ab001a018c0538e211c96060471b81d91d56075c8788da8806f018c0438221006d01160538e21008a14c4750406b815600340538e21008a3a840198d3300d6060c71b857505f2088c7548ead00da0872055c0631c96021c14080ab1cba3a6c06981dd1d55034e0538e21008a3a8403181610e46392c09c81d51c6d02ae159800f01563a9c3078eab00c6392c04380d3005a0a0443540d3814e38840228ea10a8e00cc069808681570acc05380630402008c71080451d42151c0198087020602ac069c6930ee902ae2a485af18ea3b5409940a9877a008a022c1030152018c0538e210b6e34cc015804500463aa42a0821900db1c8c85a80631c96021c5f6806d050236a40ed8e9a808b070c02240a9808a070c754800f1d4e181c75580631c96021c0ee82811d3500e601e8039003e146c00a40a7837a0112035cea71a66065475040638362011672e803b801a040c01d82b30bee018a01dc00f00760114011800d010a02040818133041205ec0d281eb03d20dd46d48e9b0a32024c05286030b3901160068103007604cc2e286a7001e08242fe85df034a14f425f8e211c961eec3c883c3074e0e341c788aa8077003418580450076000c7548e8305c201ac09985fd00e3102c007406b86163aa408183fd0bbd00ee0228153001a00ec05580871cfe0b8408180638bbe10dc00a850e80770114006806302060434099803b1d023a9c17081a4807700340998063021a01140358081020600ec0a980a7185639fc17085df0bfa12fc40487b90152141c0e28da90b6e14640388ea10e7e0e743b28d01053102a60228153010200ec069810f01f5029e05480a7034a0b8469780d31b4504ce267863d0a01034e19f80d2821b01140a98451010e1974053833f02b6034e025848680c7018c006804500d7040c0da815d1c8a04347254063801a0c2c2c0816b008a018c081806b01a638cc71b810d85c214440d240d3810207c42bc850702ca2fba035c0870376029c0f8815a808b087c02240638b56018a022c30b008a06d47398003050a393a022c045036a00dc0da81530152029c1e9806b03e63682022c04508a2084404385350456089c05d83cf044e0ce41eb839f1df10116115830b0a9e05d495a8a09008a000c19c83d70722021a022c1b504560c2c0a980370152029c1e9806b1b5e01146d6406b86e6121a022c00d04560c2c91e8695056613ca01bce4b050a39ba006c04501a600dc006810d043e107a022c00d03120114006810d006e034c71681bb043e0a147184037801a011401b8189033e38ca01bc00d008a38bc0c68e54801b034c03580230266003c01b800d262a05ee305868d1cc6185c75b406b801e081c185806b026600dc2a48c19182e395498a8e5d02ce0cfc11e859a82cf10240074133801e081c69540d3808a034c0da84f9021b04340c181891c2d04360228b3f1c5d034e0da8037262a034c70b836f0606396c01985470a621cac19a831b0d4e13f2069c037036a034c98a817f1c42003c30886171c4e333471240d3808a00dc06993151c6d034e01b80451c5e) (q (ReplayFast.packedGroup 6 0xfc2918575178a158426c8e0d009a16bc3628ee907cd013e1b78007003a166c1af830306c606cc01f80a9007a012c0068007003a15d42b084d9009a16bc36284d700ad012e01f8007001a014c02784e7003a01b42ba85730ae201cc05484cb05de06a4007836f06c60c9407f862f040e034c706820b009601e2039c03f001a013c0368073005a47dc6a4407983fa07e40d480e305ad01ce2db856c80db001c00e859a80a7148c17c8508809f2e74003801d06de4344003801d007e048413e806d007a04e4181835f009e014c03c859b00ae01ca03cc3bb09921bf2039c0230152356202bc1a903ce1184172835c80a7129436284fe809f001c00e8139007e048413e81f703fa04fc28b81a90966014c17383d90141012e01e8139009d0036025800d03ee001c02b86a702d5015e0818007003a282401f8121001a0bf46a4842300de0d7c1b18645025a15c40208056801b003452d8072801b0034039c007003a00f408186fc801b01e42888007003a0c4c081806f0b6e05ac2e28073001901e626a84230096001c00e803f020601bc15b800d022201e40b5850900460d7c114801103ce0f7c76b807f0a5a1b3408e40798a220c4c2e28073822e13ec18683a7187e2022025c007003a00f402581e100e6315c01f812103c202a401e801f00860adc21181550592046450480eb045e14bc05e80410b7d01ce01f8007007a012c0f08043003a02a400f82b702420204504807300d715d403540738846055409680730c4e05dc29b805880e70554164817d01ba095c151404b800e0074037800d0206001c00e8a090dfa108c03782b702aa00fc09082050afa15ec2ba806b02d61a9c5e180ec805709f4271401d8aa615340b5401383ba029a003c511000d004611488f4800f001c353802b02fe0da4003801d076a07ac009804b138e00441cd85ae802300ac01e817f06d2001c00e81eb03ce055c0c3834305e6004409b808a802312a4257804b00e6004430c846e80e703cc3308247001d00761da801d0835015e114846e803b00ac009817f076a00f417186fd0aae0da400e845b009500760bf84e9002600ac1da8007007a1bf42ab82e30352055c1b381e50732180c230801d0d22116c1c9401d803a0e6c28187c0805706c40034013800e06c40bf836706d20bcc00381ab03520c9c1908013215e1a9c0c9804a8027055c0e981eb0732106c300812d002618a4857401389d2108c00e90af0f8219042d74007802600fc0818007030e05fc179802b064e015c0ee80230872062202bc00f0836015c2fd86010c0604b426c80b702ba18ac504402b807e040c0099297000e05fc1b48367008607640ee841b0c0601cc26c8f41005640546df8d8105ba3c02039c03f0386010e3a680228027001c081818707c60c4c0098201008602340ca8073015e1c1438387910f7e03845008933142a18d4261920080e7040c20d8043013a05fc1a18cfb001e061c003836705e60ca402b8169004a42bc11480791e99015e42e85f700ae219a021c103001e061c003817f05e6010c28d885d0bee219c0fd8057887212fc02b8148808705fc1a1810308360f8425984a306ce0bcc021807303f642bc76b83e70a5a01e611080f880e7010c0bf8343007e040c20d83e10712003c0c3836906ce0f8c18985330aa6155c19380ab00e616bc06d90430d2a122c78d8dcd1ea2058c81f40739446281c19580e0808705fc1a181030026106c1f0800f000e0da40ea80430aa6155c05585af2022405c3039014808705fc1a1810308360f8425984a306220e5427482f303f649d41f385bf08de189c0964013802607e401f80230e9a05fc17990af007e008c2a985c50242001c081818702fe0d9c1f18313152a1f0402184ed09d613a408440438e9a108c0bf82f30315004e01f80230e9a108c2a980070206061c0bf836906860bcc009804302b217dc4338041045e10e4857824f10e618cc182886e808705fc1b4803f05e6040c00380230aa61d34009803d0956010c04e841a808701cc2118169023204ac05084e922f24302009c023024242bc54a8fa32022405c6218f00800f00fc081817f05e6001c00981210046154c3a690af152a0002009c007000216bc0c3801300860654052866119ca03ca021c2ad0026136c081841b001e08040bf834303fe0f841888155096a00f409a81970525004e00382ad007e040c0c3817f06ce0bcc009810300462eec3a6818900f2106c0008115084613a40df4007855a00fc081817f05e6001c021812100462eec3a6818900f2106c0fa84d3053e0f2c88a4043800e0ab4081818702fe0bcc009c1df0836180c00980a520b6401406f82c880573b746b18f851b663c9c01580430ac9004e28d801302b61bf421c802c800f0a04081818702fe0bcc0c780070a36004c37e843900ad001e081841b001e0804156800702fe0da40e1803d026a06440cbc18702fe0d0c67d803d09d2040c1b382f307c608a423780f9032e0c9c0cc808d013a02bc151870704961efc07980e10bfa0ad4499419989d20ab40ff834d0cc203ca0cbc18702fe0d0c1b382f303f6065c5044135832a04d20cbc63309d208a423788f50ca209a427d811718ce143415889368323393472786071ca1063e01f810302fe0da417981210046154c3a6803d0956445454a8f5b1dba3e246218f848313) (ReplayFast.packedGroup 6 0x16420bbc1030b2905ce1ad800e82df1e7c007416d820613ea0b5c50b001d05960818625001d058e081843482bb3dcc00741318262003a0abc7e7001d055613b800e82931c4c00740b18162003a0a2c1032181050e35d800e80fb01f4007413f848a003a09ec445001d04ee18b800e8273040c6ac4135994a003a096d33f001d04ae18c800e824f040c989412582064c12090c3c7001d04764e5800e82373364007411982063dd208accd7001d0436881800e8217420c0074109a592003a07fd279001d03ee121800e81db203c00740e38b0e003a06fc5ef001d03760818ac681b7171c00740d38b92003a068c5cb001d02f608185e4816f040c2ef40af82062df2055c103171102a60818956812f040c04b40a78206176a052c103131902860818988813b040c2ec409b8206175204ac1030ba5022e08185c28113040c2dd408787d2003a041c3fb001d01fe1ff800e80f7100c00740798c36003a039c61d001d01be2c2800e80db040c295406b8c3e003a034c621001d01660818a04805b003c08180590816100c01681370a2226242e18ac101a208240a18b7c805b14440168103001e0f8c204809b0c060ebc2598082805b003c081840b0812100c1f18069005a026c2e1830f16fe0cf41048b7d00da2b0403781030b860ac4035406f801e040c2058403005a170c187806916fe08245be82970d6101b6136823a80d7049c4c4402d801e01a420483e3099e18f401684fe80d3144400781030806102c187813b013610241f184d9021e003c08184db16fa0cf427485c306f20e1c0348643045a15c42b78a01010627cc2568397131211bc04282e680d30b34886820f01050166007840907c600ec09984d9001e040c201840b08120f8c09985c3041204ec01d8059218626240818b7d0b860b6c082812515810166007840907c604cc2d74057856e30d202ac10f1945014e0818622809f08e42f3404d85061382025c0390919011e2cc80bf0b7101160818b89017e263a01cc1030b86040415c402b89260ae4081811f05361e3c128401f83be006200ec1d300331444006c00d0032003c003803f003a1024201840b003e146c2a9854d0aae0c8c2e18a0100aa01140758234803f001c006800f003a1024201840b007a007c081807b0dfa170c19e82b706f2070c5bf82970781007e015800d0016076c00e81d1007a007c0ad84ab05ca00e200fc00d0016076c00f4039801e10241b1830302c203e40818221141100ae007801d08120d7c00384b307b200aa00ec00d0016076c0008047003a007e5ce804c803b001c006800b03a2076c01c8047000200f4007801d01f6007c360869f02064a3200fc6d70b5e11a40818053003e006a023c00d001607440ed800f000e154c2a6801c80731364000c00d001607440ed8007000100867878f49030a40b2005c00b001a1444010803902da070c0234039800e003402580210016017c00c800f040200e40e181b1020602cc0ff82310e060ab4168909501e645d42db8377078100e6003802100160064007803f009e162401c816d027900e607581030071013e00385110042002c01f82c106060194027805702b2055c1d582330b5e040c32589c680af001c28880210016003c08c806902e608c42d783ec809f002c1818007001a008400c800f007e03ac09e81c30289012e3f8800c80933c3c7a48dcb0e763e0a023c00f000e0fb428181030461002e01e800b00422e74003823f020635c4211822924ea383411140218a22003c003840908060fdc205802102062db2005c00d0386144400c800f000e00fc02a804700160fdc024400b800e003c01e800b0a220fb408186fd22f216ba005c04b001a006401f8007001e015402385110a660c8c03d800b021a06c402780571f023d1c39d8f0c80af181c78482fb1e85013e003803f1efe3d1439d8f0a809701bc0a9855724e9011e01e800707be00841ee8457065e007c2ab90ae803300340eb8007001e006420480210a2200ae081807a803300340e681d5007a003c00381c300320aec181801c803300340e181cd03aa003c003801d0a9a15d476a8007001a003c0ea81cd0386007400c859a803b0f0443482811efe3df43038f80800313c40004019821e01aa006c03d000e011c0b5800d007e0484015804b0afa11e40208007008e0074006802b0a3e00fc090804b02f2013c2bd857d01da0062027c03f0852108c22780428097148c003801d007e2f1c3e3844d052a012c0b580530a460074288804e80a71094118404f8cb60222025c0e908b20a72015c007008e05ac006801d007e04840158bc70f8e113402580fb01d20a74211829508fa03d2025c16b003a125409681b304620592015c007008e05ac00e803f02420554096802b08d219945f78478805700fc003800d008e0104007801d02420554096842702d6012c09c8059009e00ac17f802d0c5e0a3c35182310c62092415f404f83c2097412680a908de0afc00f83608097003c0b5801d02360bfc0f085af008619047748d9a808f0034003801d007e0484025803d009e16dc37e801f0846014c0238155025a125402b846705da06a40854057884601040b7404786be0d8c01f8121178a158417c8509004604b402381a900ae11bc32d86271dd2478a02bcbc508da021c04a4053807a001c00e804f0dfa108c2db804b001a)))) (q (q (ReplayFast.packedGroup 6 0x430c0254029804a063403d8037026e0094023804d005220243dc80570d9616f43a04057804a12fc0268493087e046c28c402980520092023c025031a01ec02b8047006d015e01280230ff6156202ac5f9000e0b6c1f5404d809a015c02c810f22a200940438007026e0154128848d092620243df87ef19ca14642f6813c80b300940268057000e016409b805504a2123467c811280b300941a38083006d015e003859f04e61662026c025007201fc02b804d0055015e0128039097e047c003805504a2011c334868710a500ae0879150804f11040124007804a016c09b8027057a1acc16b8511005a015c8058007189a0164261802b054e012a02bc6b30a221362013c02501b208e4013810f00b6144401681370d6600ac02a84d90096195405f847b097e015c9528599055a13a419e92a100c619ac0bc826480c7136c0978072804f009402d8511005a04dc359817b0056015426c804b0caa02fc23d810d004e12fc1ac92a504d20e1c21f82ad068a3b5202dc6b30a22016c00a82c509b208e41a4815a80b7009403d805900d21f2c3dc90d92256013c02b815500c60204341805b0b32124c8f785ed00db454c042809880b7009403d805900d21f2c3dc90d900ae016a034c51100d2485c02540698a22018c26d8275028e1e0c2464063804a01642888063004614ea031c0250a2201ec0aa80570f961ee486c805b00460fca02dc6b3020e1be490a809f01ad0166288856902aa015c207882d0b61015e01284bf0716048202ac0250046031a00dc01b000e0e0a028c02502ca03443658538809b0d1c01b4045804a008c29c404182f600da01dc151026500a603d80dc804b00ec0448511004a00a404b4025807614440458071004a01b43e587b9212a01040538045017a1a1c0c391a5006e016404d4045807605540454041807600943fd806c807700940224035821e0142012c511004a0a5c34982d2804b144404480250053296c0c38014804b025c04580710f961efc3f787bd0f0e1ecc3dd859708e6130404a80b7014602745f4863701c604f421889cf02de19c42d2803101a6150a011c6930052008c01285af052e0312012c035004a008c01d8ae304d6288201dc023056600d448582cf1346047414b832c804b008c1388029006a040434985af126604dc01d817b0081008e01a86930b5e034402584ed020e01ec02a84d5009a0094011903080ab00d415c8569027e012c01480548083035417b4035829200d403f86930b5e131c020880922e21ee41e49095234a0d44334833b00b5010633f803500fe00a434985af098e03443ea87bb1b121a5c36580d10d263aec09c88ec806b131c03f80410faa1eec6c4869301a219fc08e86970c6e18cc2d787d50f7e1fbc026850f040600d2020c0410292124a020c07f0d2616bc26380d110121ee43dd90d91b1219fc08a811d0d2e18cc0268567008216e40c680b105860f2414182d5201501066e883ef06a244ac1e4403581c601a2014c693006a003c2d78029008210ac31b82b900fe1f2c23987b921b2015a02dc4170b71015e13c835122560f246f1815d08290106349800f0b5e00d401484c70082015c2b4807f0faa11ec3de87b304f2184c09a857e80af034485782b701060132020d2750acd00a633f84c701a200a434b880b10264364885804100fe4aac3e587d508e242bc2b3404d804a049c8184041a12a09e413a912b054a01048d2848c80830fbc16a807b031a163c8058d0d009900d61598269052e466c08e400f801e152c1b791a7218a0adc00c8c34804b05ec00380568047154409284230289003e28880230b5e0884115803513860104007810f004a018a020cddb1d6a38ac73b802f0c7645fa01ac2790b5e08ac011863304d204dc077802d00820c7c079816d022e12fc27b87bb1b1200d406891dc808300b42d7805b00c60c4c01280f302da045c25f84f70f761e446c480fb006b13cc49c8a2d056a04c2012c00f000e006a011c22107aa03c4011846d01d600ec288803502f623340328c3501ea0cc2011c04101d6008c0d883d50fe206b4110827902c2077436782d68047062407480eb006a08ac1108279014226d464581690182121c01280770046154408c81f881431284258920c80a71fec157804510121f143b987b9212a062c2ff9113126d0116022805301421fec157818b014a111c8bc8096814302ac157818a80a714440228267015e0acc13687fb266a0282022c04500a6144426d8147014202bc096816c80a7011402980a881bb063401b40a989de1fec06580a880b30ebc0c64053808a01643fd9179012e00b40298c792382029203ac2170bba1364039c22d0c920a3202cc045056600b4343805924ea0e6c07085c50f7e1fbc67c807280b3011411c8633042a0114016809702fa038421084730fd209ec3dd87bf0fde33e401882b3005a01cc0b9853f00ea0c6c037817500b101d626f877d066a1c443ef85d10d0a16a403a878c808b00b406e80d90a22099c05585af18f2014c1398279008a03dc01d817b021d003e33b800e83230fb40074103820635220c7c10306f101460818050829b040c0a640638206018a08bc103022d062e479800e804f009c007418982060aaa00ac1030029061e081829a8247040c091418586ae003a070c10301c104a6094800e82ff040c2af417d8206) (ReplayFast.packedGroup 6 0x5dc5719179020a1a0c02b812300c22e4c0018081008a242c0bd810f23960016033933a800314440008009000a00540bd80030036011c049879d0e420132004c00102ce05ec0018037001204dc008805500390026000816702f600dc01c87d70f721e5c01d804700b2477c025808d0bda04dc00b800b1899001600081670a2204dc02040018a2216bc0008005004600240c681bd003e0084193800d002600fc007825a80430634010810303b20642010c18d0042074c00640218206064401081df009100060028009003e154c08c8000800b008c0e18009031a007c01181bd1e1e407401980e71a1e34341009031007a00ac0d88f830a621c8c86390b509e20a2414387a90e061fac002805f03aa02b43368f48800b08046c680fd0b0207540358f4903060012011c009003e00d40c685af1f59007e038801f0035001e0118053000d00962e7802480d3032c0034065830a001a031c16b004901863f9802480b7050c003405980fa009202bc449000d0156365802480a304ec003404f8bfe001a026cb85000d012e1f28024808f26cc012404582020092021c10b004900fe1b28006807b0e74012403b8716009201cc4bf004900d6159800680630ac4003402f856a001a015c3a10049007e0438024803b008c5cb401b80462e5200cc2e9000d005e011899e802b008c4d240118046265a004c0090006054419e882d004a001c01182b3021e006c02f85cf02fd002600182f5066e1bdc011800302a205fc012800709d20cf400182f5066e160415985c10b9e12fc07f87bf0fde03b42568009173a00940038003056612fc07f87c50ee60cdc17a82291f7a03e2004c025004612fc4258939045203e423782690ca204244d7400389d2000c004833d021e00441b5836d00ca20b400380250a22017c03d82b3006e173c07280eb107e00ac943820c8023001c01180250012043c288833d0566000c008803d020600d40c7805f105a173c4d24011800e008c012927514b614441598003002a212c4d2800f0b9e017c00840158c8e002600a80850012054c0a092748013001c0128c4d0006005400b87fb0a2201ec159801913320c547028fa51e06070c017901b0f6e1ca438880c3001200ea00cc007004a3134288807b056612fc07f85cf0f7601843c88019062a1b7c0ab901d0c66171422d4019802a1fec0018930802f001c01287fb0a2201ec159814d037a31347d283151332173c0308930802b009403d8003002a04dc01b4015800e00940118511056626942e780611271000e00b8003037a001c012807b056607246588fa91bea00fc7d28307073a0e8401881b51eae001c0a784e5020a0a2400a878d0122023c38c8bed1b061cf406686f0802f0c2c0014015800e13940828b8505124cc2001c00303860052001c025000e01ec00e80150006006400f81d900260ac479e90071ede36f477e80171c05007600a801d000500560128007000601ec01b82b3002a0ac47cd8013003100563538007004a154c03d82b309d2010c26a84830222096c0b186a31f59000e003802500f60acc272800303923e947718307029600cc00a86a71eae37d429887230e5242d438882b1020a0a2431a808f1192069c066838d1b061c6433c80c8802b0094003807b0566000c7d28ee30066052c1838fa90a1202146fa87b70e460ac40828f9b0c6a004c46480b50789000e01c81c3004a01ec00a82df0382097c001808f01b606c40af80b9034d0056012807b002a3c0c6e0901b011e00ee01280db036238147bc8f76802b001c012807b05660ac4082863500760094003807b1e1600cc0a583070a621c8c46480cd1b061c743f78707216a0acc05981b100be011400a90f100f100ee00382b10076073c012800707420e74047810500f613940228bed05121cf4851870f0a62313c6ef849d00621c8406180cd1b050116012800700f60214158803b060e3b646f6814b006614c439188c9016a02ec7ae81590026237201dc02500f636f477e9007011e14c439190b503622fb47b74039800e009403d808d05660ac40828634804714440118024805710a416440299012009200ac5810cc603f2003c0250076012c01480070a22008c01c86cb002a0cf4087802b094e0f540138c3b182a17a2015c0250076012c28886cb0102005401c847b0052001c0ae804f005617c4301806c8057009401d804b0d9600aa00ac015004a00ec037804b0a221b2c0b84015804a012c288803900fe00ec25f87d50f761b2c0038047097600542c581ad0089011e012804b0a2200e403f803b097e1f543dd8687008a011c8bc80250096144401c807f007612fc3ea87bd0f6611ec2bf81350a1d011e34383af0051011601284db025604a431985c508b6443201dc029000e0f2401d851111ee011201dc0250076013402a863300960d4400383c90be6469438c85971022159c23f8046807701541a8804b0076009c01c403b804a18cc00383c90096047c014803b0c7a0544165853900a2131c8d2867f24dd015602a85110089015600383c9091e01360258039004e0d42025c029000e012c24983ef0791012e0128511009a008c1f98055004a1444026804b00fe12fc3ea87bd0f6611ec21f81350a31013601287fb004600a400383ef094d011e61a864d19ba191433a801880531444014804b026e009401180290a76)) (q (ReplayFast.packedGroup 3 0x71a005c4d9001500168e5851102f60204087800480173eb47a48f0f039e076c0c08048800f0004008803901fe1f1400787bf0fde1dcc3dc90d9006a1444003896122f2256c14889630026002c0bd80590019004e0008687007201c4134801901e60ab40288ad30279002e087800a802300040078239000e20aa007c7fb00010036001895880131444004800100521ee484a804d011a00c43e2877309b600d400c826908ea003406791cb00ea05e400582c9004a017c02e400d8002009c034400b806a08a474c802480131444004802f008a469484a8769009e2882004c001008a002448582db15c500260008045023e) (q (ReplayFast.packedGroup 2 0x25748bc8999134611dc4998135100a1dcc03240038002144400387fb107e00d401684db019e00144d3807500061a0c4c9806300b6037c3f5881f00d61e6c2c08043021e0aa40c740078002144426d8071007200d407f87c50ee6004400380d904f2033c03a866b0a4205e4156826300320014005822509b2) (ReplayFast.packedGroup 0 0x9000214443fd80070006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32749 : (runProg 6 (evenMask 217) (s32749,get4 s32749 0) p32749).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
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
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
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
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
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
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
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
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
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
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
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
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6325 := (m.poolC false [17, 39] [40] 0 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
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
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 53] [40] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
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
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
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
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h29 h64 h70 h76 h78 h84 h87 h90 h120 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u74 := (R u90 (R u78 (R u76 Z497 76) 78) 90)
  have u12 := (R u76 Z565 76)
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
  have good : Claims4 f s32749 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3861,(R Z7796 u64 64),(R u1 Z3 1)⟩,⟨Z1201,(R Z5392 u84 84),Z1201,Z1201⟩,⟨(R u8 Z2064 8),(R Z6204 u74 74),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R u87 Z2832 87),(R (R Z7264 u64 64) u74 74),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(R Z4348 u22 22),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u29 Z1468 29),(R Z5494 u22 22),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u107 Z2270 107),Z6414,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u45 Z3117 45),(R Z7357 u16 16),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4684 u124 124),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1673,Z5762,Z1673,Z1673⟩,⟨Z2483,(R Z6628 u64 64),Z2483,Z2483⟩,⟨Z3388,(R Z7467 u64 64),Z3388,Z3388⟩⟩,⟨⟨Z991,(R Z5282 u124 124),Z991,Z991⟩,⟨Z1886,Z5831,Z1886,Z1886⟩,⟨Z2628,(R Z6862 u64 64),Z2628,Z2628⟩,⟨Z3641,Z7620,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3885,(R Z7826 u64 64),(R u65 Z30 65)⟩,⟨(R u90 Z1337 90),(R (R Z5409 u84 84) u124 124),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6256 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2866 u64 64),(R Z7301 u16 16),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z348 u72 72),Z4512,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u78 Z1559 78),Z5664,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 Z2314 109),(R Z6446 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3188,(R Z7377 u16 16),Z3188,Z3188⟩⟩,⟨⟨(R Z746 u16 16),(R Z4724 u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1768,Z5778,Z1768,Z1768⟩,⟨(R u113 Z2513 113),(R Z6752 u74 74),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3467,Z7492,Z3467,Z3467⟩⟩,⟨⟨Z1007,(R Z5303 u120 120),Z1007,Z1007⟩,⟨Z1960,(R Z5858 u120 120),Z1960,Z1960⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R Z7057 u16 16),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩,⟨Z3708,Z7664,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z88,Z4236,(R Z7851 u64 64),Z88⟩,⟨Z1377,(R (R Z5451 u22 22) u124 124),Z1377,Z1377⟩,⟨(R u43 Z2213 43),Z6298,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2978,(R Z7320 u16 16),Z2978,Z2978⟩⟩,⟨⟨(R Z455 u74 74),Z4586,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1591,Z5682,Z1591,Z1591⟩,⟨(R u45 Z2332 45),Z6484,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3238,Z7398,Z3238,Z3238⟩⟩,⟨⟨Z813,(R Z5213 u22 22),Z813,Z813⟩,⟨(R u107 Z1819 107),Z5796,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2529 49),Z6784,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3524,(R Z7545 u64 64),Z3524,Z3524⟩⟩,⟨⟨(R u70 Z1135 70),(R (R (R Z5323 u22 22) u84 84) u120 120),(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨Z1990,Z5978,Z1990,Z1990⟩,⟨(R u113 Z2726 113),Z7152,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3762,Z7707,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),(R Z4288 u84 84),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1409,(R (R Z5477 u22 22) u120 120),Z1409,Z1409⟩,⟨(R u107 Z2234 107),Z6356,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u43 Z3018 43),(R Z7339 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u107 Z557 107),Z4632,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1636,(R Z5698 u120 120),Z1636,Z1636⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6576,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R (R Z3311 u120 120) u124 124),Z7426,(R (R Z3311 u120 120) u124 124),(R (R Z3311 u120 120) u124 124)⟩⟩,⟨⟨(R Z906 u22 22),(R Z5255 u124 124),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1866,(R Z5812 u120 120),Z1866,Z1866⟩,⟨(R u49 Z2577 49),Z6813,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3599,Z7584,Z3599,Z3599⟩⟩,⟨⟨(R u87 Z1185 87),(R Z5375 u84 84),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2048,Z6120,Z2048,Z2048⟩,⟨(R Z2781 u120 120),(R Z7198 u74 74),(R Z2781 u120 120),(R Z2781 u120 120)⟩,⟨Z3817,Z7778,Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3868,Z7805,(R u1 Z12 1)⟩,⟨(R u8 Z1221 8),(R Z5396 u84 84),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u8 Z2068 8),(R Z6220 u74 74),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2843,(R Z7275 u74 74),Z2843,Z2843⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z4474,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨(R u29 Z1475 29),(R Z5498 u22 22),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u107 (R u76 Z2277 76) 107),Z6422,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨(R u109 Z3137 109),(R Z7362 u16 16),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4696 u120 120),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5766,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2491 49),Z6662,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3399,Z7474,Z3399,Z3399⟩⟩,⟨⟨Z995,Z5287,Z995,Z995⟩,⟨Z1890,(R Z5835 u124 124),Z1890,Z1890⟩,⟨Z2647,Z6871,Z2647,Z2647⟩,⟨Z3656,(R Z7631 u64 64),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4192 u84 84),Z7833,(R u1 Z37 1)⟩,⟨(R u90 Z1346 90),(R (R Z5413 u84 84) u120 120),(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6264 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2924 113),(R Z7305 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u8 Z372 8),Z4560,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u90 Z1563 90),(R Z5668 u120 120),(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u109 Z2320 109),Z6456,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3206,(R Z7384 u16 16),Z3206,Z3206⟩⟩,⟨⟨Z750,(R Z5198 u84 84),Z750,Z750⟩,⟨Z1772,Z5782,Z1772,Z1772⟩,⟨(R u113 Z2517 113),(R Z6766 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3493,Z7502,Z3493,Z3493⟩⟩,⟨⟨(R u87 Z1071 87),(R (R Z5307 u120 120) u124 124),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R Z1967 u6 6),(R Z5864 u120 120),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u49 Z2687 49),(R Z7062 u16 16),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3718,Z7674,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4244 u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1388,(R Z5465 u22 22),Z1388,Z1388⟩,⟨(R u43 Z2221 43),Z6312,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u90 Z2990 90),(R Z7324 u16 16),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R (R (R Z485 u12 12) u14 14) u26 26),Z4601,(R (R (R Z485 u12 12) u14 14) u26 26),(R (R (R Z485 u12 12) u14 14) u26 26)⟩,⟨(R u87 Z1606 87),Z5686,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2356 109),Z6516,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3244,Z7402,Z3244,Z3244⟩⟩,⟨⟨(R u76 Z822 76),(R Z5217 u22 22),(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1840,Z5800,Z1840,Z1840⟩,⟨(R u113 Z2549 113),Z6790,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3547,(R Z7556 u64 64),Z3547,Z3547⟩⟩,⟨⟨(R u70 Z1141 70),(R Z5353 u84 84),(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨Z2018,Z6000,Z2018,Z2018⟩,⟨Z2745,Z7160,Z2745,Z2745⟩,⟨Z3773,Z7737,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R Z4295 u84 84),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1413,(R Z5481 u22 22),Z1413,Z1413⟩,⟨(R u107 Z2238 107),Z6376,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3044 107),(R Z7343 u16 16),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4640 u124 124),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5702 u120 120) u124 124),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6588,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R (R Z3315 u120 120) u124 124),Z7435,(R (R Z3315 u120 120) u124 124),(R (R Z3315 u120 120) u124 124)⟩⟩,⟨⟨(R Z932 u84 84),Z5270,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1874,Z5816,Z1874,Z1874⟩,⟨(R u49 Z2588 49),Z6823,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3614,Z7600,Z3614,Z3614⟩⟩,⟨⟨(R u87 Z1189 87),(R (R Z5379 u84 84) u124 124),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2052,Z6140,Z2052,Z2052⟩,⟨Z2785,(R (R Z7214 u64 64) u74 74),Z2785,Z2785⟩,⟨Z3825,Z7782,Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3877,(R Z7811 u64 64),(R u65 Z21 65)⟩,⟨Z1254,(R Z5401 u84 84),Z1254,Z1254⟩,⟨Z2080,(R Z6240 u16 16),Z2080,Z2080⟩,⟨Z2850,(R Z7287 u74 74),Z2850,Z2850⟩⟩,⟨⟨(R u8 Z305 8),Z4488,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u29 Z1490 29),(R Z5502 u22 22),(R u29 Z1490 29),(R u29 Z1490 29)⟩,⟨(R u45 Z2301 45),Z6430,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3153 u93 93),(R Z7366 u16 16),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨(R u78 (R u70 Z699 70) 78),Z4708,(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5770 u120 120),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2505 49),(R Z6672 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3417,Z7479,Z3417,Z3417⟩⟩,⟨⟨Z999,Z5291,Z999,Z999⟩,⟨Z1913,(R Z5843 u120 120),Z1913,Z1913⟩,⟨Z2651,Z6875,Z2651,Z2651⟩,⟨Z3672,Z7652,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4216,(R Z7839 u64 64),(R u1 Z44 1)⟩,⟨(R u90 (R Z1356 u74 74) 90),(R Z5417 u84 84),(R u90 (R Z1356 u74 74) 90),(R u90 (R Z1356 u74 74) 90)⟩,⟨Z2176,(R Z6274 u16 16),Z2176,Z2176⟩,⟨Z2942,(R Z7309 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4570,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u29 Z1575 29),Z5673,(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u109 Z2324 109),Z6469,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3210,(R Z7388 u16 16),Z3210,Z3210⟩⟩,⟨⟨Z774,(R Z5202 u84 84),Z774,Z774⟩,⟨Z1780,(R Z5786 u124 124),Z1780,Z1780⟩,⟨(R u113 Z2521 113),(R Z6770 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3500,Z7526,Z3500,Z3500⟩⟩,⟨⟨(R u70 Z1124 70),(R Z5311 u124 124),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R u70 Z1979 70),Z5868,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R u113 Z2708 113),(R (R Z7067 u16 16) u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3735,Z7679,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4266 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1393,(R (R Z5469 u22 22) u120 120),Z1393,Z1393⟩,⟨(R u43 Z2225 43),Z6326,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2999,(R Z7329 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R u43 Z531 43),(R Z4608 u120 120),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u87 Z1616 87),(R Z5690 u124 124),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 Z2360 109),Z6540,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3260,Z7408,Z3260,Z3260⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5221 u22 22),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1851,(R Z5804 u124 124),Z1851,Z1851⟩,⟨(R u113 Z2553 113),Z6796,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3572,(R Z7563 u64 64),Z3572,Z3572⟩⟩,⟨⟨(R u87 Z1177 87),(R Z5357 u84 84),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2025,Z6008,Z2025,Z2025⟩,⟨(R Z2759 u22 22),(R (R Z7173 u16 16) u74 74),(R Z2759 u22 22),(R Z2759 u22 22)⟩,⟨Z3795,Z7754,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4304 u84 84) u124 124),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1431,(R (R Z5485 u22 22) u124 124),Z1431,Z1431⟩,⟨Z2242,Z6388,Z2242,Z2242⟩,⟨(R Z3073 u64 64),(R Z7348 u16 16),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u76 Z611 76),Z4652,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1656,Z5753,Z1656,Z1656⟩,⟨(R Z2456 u64 64),(R Z6599 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3321,Z7454,Z3321,Z3321⟩⟩,⟨⟨(R Z959 u23 23),(R Z5274 u124 124),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1878,Z5823,Z1878,Z1878⟩,⟨(R u113 Z2603 113),Z6842,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3618,Z7607,Z3618,Z3618⟩⟩,⟨⟨(R u87 Z1193 87),(R Z5383 u84 84),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u8 Z2056 8),Z6156,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R Z2809 u23 23),(R Z7230 u74 74),(R Z2809 u23 23),(R Z2809 u23 23)⟩,⟨Z3830,Z7787,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3881,Z7818,(R u65 Z25 65)⟩,⟨(R u90 Z1290 90),(R (R Z5405 u84 84) u124 124),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨(R (R Z2098 u72 72) u120 120),(R Z6248 u16 16),(R (R Z2098 u72 72) u120 120),(R (R Z2098 u72 72) u120 120)⟩,⟨Z2859,(R Z7297 u16 16),Z2859,Z2859⟩⟩,⟨⟨(R u87 Z342 87),(R Z4500 u120 120),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R Z5506 u22 22) u124 124),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2310 45),Z6438,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3181 u64 64),(R Z7370 u16 16),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u78 Z713 78),(R Z4716 u120 120),(R u78 Z713 78),(R u78 Z713 78)⟩,⟨Z1749,Z5774,Z1749,Z1749⟩,⟨(R u113 Z2509 113),(R Z6700 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3462,Z7484,Z3462,Z3462⟩⟩,⟨⟨Z1003,Z5298,Z1003,Z1003⟩,⟨Z1939,(R Z5853 u120 120),Z1939,Z1939⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7046 u74 74),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩,⟨Z3683,Z7660,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4228,Z7846,(R u65 Z65 65)⟩,⟨Z1361,(R Z5447 u22 22),Z1361,Z1361⟩,⟨(R Z2204 u74 74),(R Z6288 u16 16),(R Z2204 u74 74),(R Z2204 u74 74)⟩,⟨(R Z2968 u26 26),(R Z7315 u16 16),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4578 u124 124),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1582,(R Z5677 u124 124),Z1582,Z1582⟩,⟨(R u109 Z2328 109),Z6477,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3234 u64 64),(R Z7393 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u78 Z806 78),(R Z5206 u84 84),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R u43 Z1789 43),Z5790,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2525 49),Z6779,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3517,Z7535,Z3517,Z3517⟩⟩,⟨⟨(R u70 Z1129 70),(R (R Z5319 u22 22) u84 84),(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨(R u70 Z1985 70),Z5960,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R u113 Z2718 113),Z7141,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3758,(R Z7686 u64 64),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4278 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1399,(R Z5473 u22 22),Z1399,Z1399⟩,⟨(R u107 Z2229 107),Z6340,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u43 Z3009 43),(R Z7335 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u107 (R u76 Z548 76) 107),Z4620,(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨Z1625,(R Z5694 u120 120),Z1625,Z1625⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6560,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3293,Z7417,Z3293,Z3293⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5251,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1859,(R Z5808 u124 124),Z1859,Z1859⟩,⟨(R u113 Z2557 113),Z6801,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3581,Z7573,Z3581,Z3581⟩⟩,⟨⟨(R u87 Z1181 87),(R Z5361 u84 84),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2043,(R Z6108 u16 16),Z2043,Z2043⟩,⟨Z2777,(R (R Z7180 u16 16) u74 74),Z2777,Z2777⟩,⟨Z3810,Z7771,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),(R Z4312 u84 84),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u90 (R u76 Z1442 76) 90),(R (R Z5490 u22 22) u120 120),(R u90 (R u76 Z1442 76) 90),(R u90 (R u76 Z1442 76) 90)⟩,⟨(R u43 Z2247 43),Z6404,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3078 u64 64),(R Z7353 u16 16),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u76 (R Z615 u74 74) 76),Z4668,(R u76 (R Z615 u74 74) 76),(R u76 (R Z615 u74 74) 76)⟩,⟨Z1666,(R Z5757 u120 120),Z1666,Z1666⟩,⟨(R (R Z2460 u16 16) u64 64),Z6612,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3327,Z7459,Z3327,Z3327⟩⟩,⟨⟨(R u87 Z980 87),Z5278,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1882,Z5827,Z1882,Z1882⟩,⟨(R u113 Z2614 113),Z6852,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3633,Z7614,Z3633,Z3633⟩⟩,⟨⟨(R u87 Z1197 87),(R Z5388 u84 84),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2060,(R Z6182 u74 74),Z2060,Z2060⟩,⟨(R u87 Z2828 87),(R (R Z7237 u64 64) u74 74),(R u87 Z2828 87),(R u87 Z2828 87)⟩,⟨Z3854,Z7791,Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3863,Z7798,(R u1 Z4 1)⟩,⟨(R u8 Z1218 8),(R (R Z5393 u84 84) u120 120),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u8 Z2065 8),(R Z6208 u74 74),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R u87 Z2833 87),(R Z7266 u74 74),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(R Z4350 u22 22),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R u29 Z1469 29),(R (R Z5495 u22 22) u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u107 (R u76 Z2272 76) 107),Z6416,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7358 u16 16),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u45 Z633 45),Z4688,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1674,Z5763,Z1674,Z1674⟩,⟨Z2484,Z6630,Z2484,Z2484⟩,⟨Z3392,Z7468,Z3392,Z3392⟩⟩,⟨⟨Z992,Z5283,Z992,Z992⟩,⟨Z1887,(R (R Z5832 u120 120) u124 124),Z1887,Z1887⟩,⟨Z2641,Z6863,Z2641,Z2641⟩,⟨Z3644,(R Z7622 u64 64),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3886,Z7827,(R u65 Z32 65)⟩,⟨(R u90 Z1338 90),(R Z5410 u84 84),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6258 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2893,(R Z7302 u16 16),Z2893,Z2893⟩⟩,⟨⟨(R u8 Z359 8),Z4556,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1560,Z5665,Z1560,Z1560⟩,⟨(R u109 Z2315 109),(R Z6448 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3195,(R Z7378 u16 16),Z3195,Z3195⟩⟩,⟨⟨(R Z747 u16 16),(R Z4728 u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1769,(R Z5779 u120 120),Z1769,Z1769⟩,⟨(R u113 Z2514 113),(R Z6758 u74 74),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3488,Z7493,Z3488,Z3488⟩⟩,⟨⟨Z1008,(R Z5304 u124 124),Z1008,Z1008⟩,⟨Z1964,(R Z5859 u120 120),Z1964,Z1964⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),(R Z7058 u16 16),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩,⟨Z3712,(R Z7666 u64 64),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4238 u120 120),(R Z7852 u64 64),(R u1 Z89 1)⟩,⟨Z1383,(R Z5452 u22 22),Z1383,Z1383⟩,⟨(R u43 Z2214 43),Z6300,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u90 Z2979 90),(R Z7321 u16 16),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R (R (R Z480 u12 12) u14 14) u26 26),Z4588,(R (R (R Z480 u12 12) u14 14) u26 26),(R (R (R Z480 u12 12) u14 14) u26 26)⟩,⟨(R u87 Z1603 87),(R Z5683 u120 120),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u45 Z2334 45),Z6488,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3239,Z7399,Z3239,Z3239⟩⟩,⟨⟨(R u78 (R u76 Z815 76) 78),(R Z5214 u22 22),(R u78 (R u76 Z815 76) 78),(R u78 (R u76 Z815 76) 78)⟩,⟨(R u107 Z1827 107),Z5797,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2530 49),Z6785,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3525,Z7552,Z3525,Z3525⟩⟩,⟨⟨(R u70 Z1137 70),(R (R (R Z5324 u22 22) u84 84) u124 124),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1996,Z5980,Z1996,Z1996⟩,⟨Z2731,Z7154,Z2731,Z2731⟩,⟨Z3763,Z7708,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4290 u84 84),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1410,(R (R Z5478 u22 22) u124 124),Z1410,Z1410⟩,⟨(R u107 Z2235 107),Z6364,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u107 Z3037 107),(R Z7340 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4634 u120 120),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1647 u64 64),(R Z5699 u124 124),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6580,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R (R Z3312 u120 120) u124 124),Z7428,(R (R Z3312 u120 120) u124 124),(R (R Z3312 u120 120) u124 124)⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z5257,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1867,(R Z5813 u120 120),Z1867,Z1867⟩,⟨(R u49 Z2578 49),(R Z6817 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3601,(R Z7587 u64 64),Z3601,Z3601⟩⟩,⟨⟨(R u87 Z1186 87),(R Z5376 u84 84),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2049,Z6124,Z2049,Z2049⟩,⟨(R Z2782 u120 120),(R Z7199 u74 74),(R Z2782 u120 120),(R Z2782 u120 120)⟩,⟨Z3818,Z7779,Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3873,(R Z7807 u64 64),(R u1 Z14 1)⟩,⟨(R (R Z1223 u22 22) u23 23),(R Z5397 u84 84),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨(R u8 Z2069 8),(R (R Z6232 u64 64) u74 74),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2844,(R (R Z7277 u64 64) u74 74),Z2844,Z2844⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),Z4476,(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨(R u29 Z1477 29),(R (R Z5499 u22 22) u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2298 45),Z6424,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u109 Z3139 109),(R Z7363 u16 16),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4698 u124 124),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5767,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2495 49),Z6664,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3412,Z7475,Z3412,Z3412⟩⟩,⟨⟨Z996,(R Z5288 u120 120),Z996,Z996⟩,⟨(R u45 Z1892 45),(R Z5836 u124 124),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2648,Z6872,Z2648,Z2648⟩,⟨Z3658,Z7634,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4206,Z7834,(R u1 Z38 1)⟩,⟨(R u90 Z1348 90),(R (R Z5414 u84 84) u120 120),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2155,(R Z6269 u16 16),Z2155,Z2155⟩,⟨(R u113 Z2928 113),(R (R Z7306 u16 16) u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R u8 (R Z375 u6 6) 8) u16 16),Z4564,(R (R u8 (R Z375 u6 6) 8) u16 16),(R (R u8 (R Z375 u6 6) 8) u16 16)⟩,⟨(R u90 (R u78 Z1564 78) 90),(R Z5669 u124 124),(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,⟨(R u109 Z2321 109),Z6460,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3207,(R Z7385 u16 16),Z3207,Z3207⟩⟩,⟨⟨Z758,(R Z5199 u84 84),Z758,Z758⟩,⟨Z1775,(R (R Z5783 u120 120) u124 124),Z1775,Z1775⟩,⟨(R u113 Z2518 113),(R Z6767 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3495,Z7507,Z3495,Z3495⟩⟩,⟨⟨(R u87 Z1072 87),(R Z5308 u120 120),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R Z1969 u6 6),(R Z5865 u120 120),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u49 Z2688 49),(R Z7063 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3719,Z7675,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4246,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1390,(R Z5466 u22 22),Z1390,Z1390⟩,⟨(R u43 Z2222 43),Z6316,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u90 Z2991 90),(R Z7326 u16 16),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨Z512,Z4603,Z512,Z512⟩,⟨(R u87 Z1607 87),Z5687,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2357 109),Z6524,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3246,Z7403,Z3246,Z3246⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5218 u22 22) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1843,Z5801,Z1843,Z1843⟩,⟨(R u113 Z2550 113),(R Z6792 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3551,Z7557,Z3551,Z3551⟩⟩,⟨⟨Z1143,(R Z5354 u84 84),Z1143,Z1143⟩,⟨Z2020,Z6005,Z2020,Z2020⟩,⟨Z2748,(R Z7162 u64 64),Z2748,Z2748⟩,⟨Z3774,(R Z7740 u64 64),Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z194,(R Z4296 u84 84),Z194,Z194⟩,⟨Z1418,(R Z5482 u22 22),Z1418,Z1418⟩,⟨(R u107 Z2239 107),Z6378,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3045 107),(R Z7344 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u76 Z608 76),Z4644,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z5703 u120 120),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6592,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R (R Z3316 u120 120) u124 124),Z7436,(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨Z936,Z5271,Z936,Z936⟩,⟨Z1875,Z5817,Z1875,Z1875⟩,⟨(R u49 Z2590 49),Z6824,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3615,Z7601,Z3615,Z3615⟩⟩,⟨⟨(R u87 Z1190 87),(R Z5380 u84 84),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u8 Z2053 8),Z6144,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R Z2786 u120 120),(R Z7220 u74 74),(R Z2786 u120 120),(R Z2786 u120 120)⟩,⟨Z3826,Z7783,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3878,Z7812,(R u65 Z22 65)⟩,⟨(R Z1278 u26 26),(R Z5402 u84 84),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2086,(R Z6242 u16 16),Z2086,Z2086⟩,⟨Z2852,(R (R Z7289 u64 64) u74 74),Z2852,Z2852⟩⟩,⟨⟨(R u8 Z309 8),Z4492,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u29 Z1492 29),(R (R (R Z5503 u22 22) u120 120) u124 124),(R u29 Z1492 29),(R u29 Z1492 29)⟩,⟨(R u45 Z2307 45),Z6432,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3158,(R Z7367 u16 16),Z3158,Z3158⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(R (R Z4710 u120 120) u124 124),(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨Z1731,(R Z5771 u124 124),Z1731,Z1731⟩,⟨(R u113 Z2506 113),Z6676,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3418,Z7480,Z3418,Z3418⟩⟩,⟨⟨Z1000,Z5293,Z1000,Z1000⟩,⟨(R u109 Z1918 109),(R Z5844 u124 124),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2652,(R Z6877 u64 64),Z2652,Z2652⟩,⟨Z3675,Z7654,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4220,(R Z7841 u64 64),(R u1 Z45 1)⟩,⟨(R u90 (R Z1358 u74 74) 90),(R Z5444 u22 22),(R u90 (R Z1358 u74 74) 90),(R u90 (R Z1358 u74 74) 90)⟩,⟨Z2178,(R Z6276 u16 16),Z2178,Z2178⟩,⟨Z2946,(R Z7310 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R (R u8 (R Z379 u6 6) 8) u16 16),Z4572,(R (R u8 (R Z379 u6 6) 8) u16 16),(R (R u8 (R Z379 u6 6) 8) u16 16)⟩,⟨(R u29 Z1576 29),Z5674,(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u109 Z2325 109),Z6470,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3211,(R Z7389 u16 16),Z3211,Z3211⟩⟩,⟨⟨Z775,(R Z5203 u84 84),Z775,Z775⟩,⟨Z1781,(R Z5787 u124 124),Z1781,Z1781⟩,⟨Z2522,(R Z6773 u16 16),Z2522,Z2522⟩,⟨Z3501,Z7531,Z3501,Z3501⟩⟩,⟨⟨Z1125,(R (R Z5315 u22 22) u84 84),Z1125,Z1125⟩,⟨Z1981,(R (R Z5869 u120 120) u124 124),Z1981,Z1981⟩,⟨(R u113 Z2712 113),(R Z7106 u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3739,(R Z7681 u64 64),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4268 u84 84),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1394,(R (R Z5470 u22 22) u124 124),Z1394,Z1394⟩,⟨(R u107 Z2226 107),Z6328,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u43 Z3002 43),(R Z7332 u16 16),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R Z4610 u124 124),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨Z1617,Z5691,Z1617,Z1617⟩,⟨(R u109 Z2361 109),Z6544,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3261,(R Z7410 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5248,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1853,Z5805,Z1853,Z1853⟩,⟨(R u113 Z2554 113),Z6797,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3574,Z7567,Z3574,Z3574⟩⟩,⟨⟨(R u87 Z1178 87),(R Z5358 u84 84),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2028,Z6012,Z2028,Z2028⟩,⟨(R Z2760 u22 22),(R (R Z7176 u16 16) u74 74),(R Z2760 u22 22),(R Z2760 u22 22)⟩,⟨Z3797,(R Z7758 u64 64),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),(R Z4306 u84 84),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R (R Z1434 u12 12) u26 26),(R Z5486 u22 22),(R (R Z1434 u12 12) u26 26),(R (R Z1434 u12 12) u26 26)⟩,⟨(R u43 Z2243 43),Z6392,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3074 u64 64),(R Z7349 u16 16),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),Z4656,(R u76 (R Z612 u74 74) 76),(R u76 (R Z612 u74 74) 76)⟩,⟨Z1658,Z5754,Z1658,Z1658⟩,⟨(R Z2457 u16 16),(R Z6600 u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3322,Z7455,Z3322,Z3322⟩⟩,⟨⟨Z960,Z5275,Z960,Z960⟩,⟨Z1879,(R Z5824 u120 120),Z1879,Z1879⟩,⟨(R u113 Z2604 113),Z6843,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3619,Z7608,Z3619,Z3619⟩⟩,⟨⟨(R u87 Z1194 87),(R Z5384 u84 84),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2057,Z6160,Z2057,Z2057⟩,⟨(R Z2810 u23 23),(R Z7231 u74 74),(R Z2810 u23 23),(R Z2810 u23 23)⟩,⟨Z3842,Z7788,Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3882,Z7819,(R u65 Z27 65)⟩,⟨(R Z1306 u93 93),(R Z5406 u84 84),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R (R Z2099 u72 72) u120 120),(R Z6250 u16 16),(R (R Z2099 u72 72) u120 120),(R (R Z2099 u72 72) u120 120)⟩,⟨Z2863,(R Z7298 u16 16),Z2863,Z2863⟩⟩,⟨⟨(R u87 Z343 87),(R Z4504 u124 124),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u90 Z1556 90),(R (R Z5507 u22 22) u124 124),(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u45 Z2311 45),Z6440,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3182 u64 64),(R Z7371 u16 16),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),(R Z4717 u120 120),(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨Z1754,(R Z5775 u120 120),Z1754,Z1754⟩,⟨(R u113 Z2510 113),(R Z6708 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3463,(R Z7485 u64 64),Z3463,Z3463⟩⟩,⟨⟨Z1004,(R Z5299 u120 120),Z1004,Z1004⟩,⟨Z1943,(R Z5854 u124 124),Z1943,Z1943⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R Z7049 u74 74),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩,⟨Z3684,Z7661,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4230,(R Z7847 u64 64),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1362,(R Z5448 u22 22),Z1362,Z1362⟩,⟨(R Z2205 u74 74),(R (R Z6290 u16 16) u64 64),(R Z2205 u74 74),(R Z2205 u74 74)⟩,⟨(R Z2970 u26 26),(R Z7316 u16 16),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4580 u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u29 Z1584 29),Z5678,(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨Z2329,Z6478,Z2329,Z2329⟩,⟨(R Z3235 u64 64),(R (R Z7394 u16 16) u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u78 Z807 78),(R Z5207 u84 84),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1807,Z5791,Z1807,Z1807⟩,⟨(R u49 Z2526 49),Z6780,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3519,(R Z7538 u64 64),Z3519,Z3519⟩⟩,⟨⟨(R u70 Z1131 70),(R (R Z5320 u22 22) u84 84),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R u70 Z1987 70),(R Z5964 u74 74),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨(R u113 Z2719 113),(R Z7144 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3759,Z7700,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4280 u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1401,(R Z5474 u22 22),Z1401,Z1401⟩,⟨(R u107 Z2230 107),(R Z6348 u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u43 Z3011 43),(R Z7336 u16 16),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u107 Z551 107),Z4626,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1626,(R Z5695 u124 124),Z1626,Z1626⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6564,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3294,Z7418,Z3294,Z3294⟩⟩,⟨⟨Z883,Z5252,Z883,Z883⟩,⟨Z1862,Z5809,Z1862,Z1862⟩,⟨(R u113 Z2558 113),Z6803,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3583,(R Z7577 u64 64),Z3583,Z3583⟩⟩,⟨⟨(R u87 Z1182 87),(R Z5362 u84 84),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2044,Z6112,Z2044,Z2044⟩,⟨Z2778,(R (R (R Z7187 u16 16) u64 64) u74 74),Z2778,Z2778⟩,⟨Z3811,Z7772,Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4324 u22 22),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u76 Z1445 76),(R (R Z5491 u22 22) u124 124),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u43 Z2248 43),Z6406,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3105,(R Z7354 u16 16),Z3105,Z3105⟩⟩,⟨⟨(R u76 Z616 76),Z4672,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1668,(R Z5758 u124 124),Z1668,Z1668⟩,⟨Z2475,Z6616,Z2475,Z2475⟩,⟨Z3328,(R Z7460 u64 64),Z3328,Z3328⟩⟩,⟨⟨(R u87 Z981 87),Z5279,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1883,(R Z5828 u120 120),Z1883,Z1883⟩,⟨(R u113 Z2616 113),(R Z6855 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3635,(R Z7617 u64 64),Z3635,Z3635⟩⟩,⟨⟨(R u87 Z1198 87),(R Z5389 u84 84),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2061,(R Z6184 u74 74),Z2061,Z2061⟩,⟨(R u87 Z2829 87),(R Z7251 u74 74),(R u87 Z2829 87),(R u87 Z2829 87)⟩,⟨Z3858,Z7792,Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3864,Z7803,(R u1 Z8 1)⟩,⟨Z1219,(R (R Z5394 u84 84) u124 124),Z1219,Z1219⟩,⟨Z2066,(R Z6212 u74 74),Z2066,Z2066⟩,⟨(R Z2834 u120 120),(R Z7272 u74 74),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(R Z4352 u22 22),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨(R u29 Z1471 29),(R (R Z5496 u22 22) u124 124),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u107 Z2273 107),Z6418,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7359 u16 16),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4692,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1677,(R Z5764 u120 120),Z1677,Z1677⟩,⟨Z2486,Z6632,Z2486,Z2486⟩,⟨Z3393,Z7470,Z3393,Z3393⟩⟩,⟨⟨Z993,Z5284,Z993,Z993⟩,⟨Z1888,(R Z5833 u120 120),Z1888,Z1888⟩,⟨Z2645,Z6869,Z2645,Z2645⟩,⟨Z3652,(R Z7626 u64 64),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4190 u84 84),(R Z7829 u64 64),(R u65 Z34 65)⟩,⟨(R u90 Z1342 90),(R Z5411 u84 84),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6260 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u49 Z2902 49),(R Z7303 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u8 Z360 8),Z4557,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u78 Z1561 78),Z5666,(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨(R u109 Z2316 109),Z6452,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3196,(R (R Z7382 u16 16) u64 64),Z3196,Z3196⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z5193 u22 22) u84 84),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1770,(R Z5780 u124 124),Z1770,Z1770⟩,⟨(R u113 Z2515 113),(R Z6764 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3489,Z7496,Z3489,Z3489⟩⟩,⟨⟨Z1009,Z5305,Z1009,Z1009⟩,⟨(R Z1965 u6 6),Z5862,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u49 Z2682 49),(R Z7059 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3713,Z7667,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4240 u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1385,(R Z5453 u22 22),Z1385,Z1385⟩,⟨(R u43 Z2216 43),Z6302,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u90 Z2982 90),(R Z7322 u16 16),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z4592,(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨Z1604,(R Z5684 u124 124),Z1604,Z1604⟩,⟨(R u45 Z2335 45),(R Z6492 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3241,Z7400,Z3241,Z3241⟩⟩,⟨⟨(R u78 (R u76 Z816 76) 78),(R Z5215 u22 22),(R u78 (R u76 Z816 76) 78),(R u78 (R u76 Z816 76) 78)⟩,⟨(R u107 Z1828 107),(R Z5798 u120 120),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2531 49),Z6787,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3545,Z7553,Z3545,Z3545⟩⟩,⟨⟨(R u70 Z1138 70),(R (R Z5325 u22 22) u84 84),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z2006,Z5984,Z2006,Z2006⟩,⟨Z2734,Z7158,Z2734,Z2734⟩,⟨Z3764,(R Z7711 u64 64),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z4293 u84 84),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1411,(R Z5479 u22 22),Z1411,Z1411⟩,⟨(R u107 Z2236 107),Z6368,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u107 Z3041 107),(R Z7341 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u76 Z596 76),(R Z4636 u120 120),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R Z1648 u16 16) u64 64),Z5700,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6584,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3313 u124 124),Z7429,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨(R u90 Z926 90),Z5268,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1870,(R Z5814 u124 124),Z1870,Z1870⟩,⟨(R u49 Z2579 49),Z6819,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3602,Z7598,Z3602,Z3602⟩⟩,⟨⟨(R u87 Z1187 87),(R Z5377 u84 84),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2050,Z6132,Z2050,Z2050⟩,⟨(R Z2783 u120 120),(R (R Z7201 u64 64) u74 74),(R Z2783 u120 120),(R Z2783 u120 120)⟩,⟨Z3821,Z7780,Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3874,Z7808,(R u1 Z18 1)⟩,⟨(R u87 Z1229 87),(R Z5398 u84 84),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2076,(R Z6234 u16 16),Z2076,Z2076⟩,⟨Z2846,(R (R Z7282 u64 64) u74 74),Z2846,Z2846⟩⟩,⟨⟨Z300,Z4484,Z300,Z300⟩,⟨(R u29 Z1481 29),(R (R Z5500 u22 22) u124 124),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u45 Z2299 45),Z6426,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 Z3143 109),(R Z7364 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4700 u124 124),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5768,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2496 49),(R Z6669 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3413,Z7476,Z3413,Z3413⟩⟩,⟨⟨Z997,(R Z5289 u124 124),Z997,Z997⟩,⟨(R u45 Z1898 45),Z5837,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2649,(R Z6873 u64 64),Z2649,Z2649⟩,⟨Z3668,Z7638,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4208,(R Z7836 u64 64),(R u1 Z39 1)⟩,⟨(R u90 Z1351 90),(R (R Z5415 u84 84) u124 124),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨Z2174,(R Z6270 u16 16),Z2174,Z2174⟩,⟨(R u113 Z2934 113),(R Z7307 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u8 (R Z376 u6 6) 8),Z4566,(R u8 (R Z376 u6 6) 8),(R u8 (R Z376 u6 6) 8)⟩,⟨Z1572,Z5670,Z1572,Z1572⟩,⟨(R u109 Z2322 109),Z6464,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3208,(R Z7386 u16 16),Z3208,Z3208⟩⟩,⟨⟨Z772,(R Z5200 u84 84),Z772,Z772⟩,⟨Z1778,(R Z5784 u120 120),Z1778,Z1778⟩,⟨(R u113 Z2519 113),(R Z6768 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3496,(R Z7511 u64 64),Z3496,Z3496⟩⟩,⟨⟨(R Z1093 u93 93),(R Z5309 u120 120),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u70 Z1973 70),(R Z5866 u124 124),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R u49 Z2694 49),(R Z7064 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3722,(R Z7677 u64 64),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4248,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1391,(R Z5467 u22 22),Z1391,Z1391⟩,⟨(R u43 Z2223 43),Z6320,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u90 Z2992 90),(R Z7327 u16 16),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u43 Z525 43),Z4604,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1608,Z5688,Z1608,Z1608⟩,⟨(R u109 Z2358 109),Z6536,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3250,Z7405,Z3250,Z3250⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5219 u22 22) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1849,Z5802,Z1849,Z1849⟩,⟨(R u113 Z2551 113),Z6793,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3553,Z7558,Z3553,Z3553⟩⟩,⟨⟨(R u87 Z1175 87),(R Z5355 u84 84),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2021,Z6006,Z2021,Z2021⟩,⟨(R Z2756 u22 22),(R Z7169 u64 64),(R Z2756 u22 22),(R Z2756 u22 22)⟩,⟨Z3793,(R Z7747 u64 64),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4300 u84 84) u120 120),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1420,(R Z5483 u22 22),Z1420,Z1420⟩,⟨(R u107 Z2240 107),Z6380,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3047 u124 124),(R Z7345 u16 16),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u76 Z609 76),Z4646,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1652,(R Z5704 u120 120),Z1652,Z1652⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6597 u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3317,Z7445,Z3317,Z3317⟩⟩,⟨⟨(R Z957 u23 23),Z5272,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1876,Z5818,Z1876,Z1876⟩,⟨(R u49 Z2591 49),(R Z6828 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3616,(R Z7604 u64 64),Z3616,Z3616⟩⟩,⟨⟨(R u87 Z1191 87),(R Z5381 u84 84),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2054,Z6148,Z2054,Z2054⟩,⟨Z2787,(R Z7221 u74 74),Z2787,Z2787⟩,⟨Z3828,Z7784,Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3879,(R Z7814 u64 64),(R u65 Z23 65)⟩,⟨(R u90 Z1283 90),(R Z5403 u84 84),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R Z2096 u120 120),(R Z6244 u16 16),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z2853,(R Z7293 u16 16),Z2853,Z2853⟩⟩,⟨⟨(R Z326 u23 23),Z4496,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1519,(R (R Z5504 u22 22) u120 120),Z1519,Z1519⟩,⟨(R u45 Z2308 45),Z6434,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3176,(R Z7368 u16 16),Z3176,Z3176⟩⟩,⟨⟨(R u78 (R u70 Z711 70) 78),(R (R Z4712 u120 120) u124 124),(R u78 (R u70 Z711 70) 78),(R u78 (R u70 Z711 70) 78)⟩,⟨Z1742,Z5772,Z1742,Z1742⟩,⟨(R u113 Z2507 113),Z6680,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3420,(R Z7482 u64 64),Z3420,Z3420⟩⟩,⟨⟨Z1001,(R Z5294 u120 120),Z1001,Z1001⟩,⟨(R u109 Z1930 109),Z5845,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2653,(R Z6880 u64 64),Z2653,Z2653⟩,⟨Z3677,Z7656,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4222,Z7843,(R u70 (R u65 Z62 65) 70)⟩,⟨(R u90 (R Z1359 u74 74) 90),(R Z5445 u22 22),(R u90 (R Z1359 u74 74) 90),(R u90 (R Z1359 u74 74) 90)⟩,⟨Z2202,(R Z6280 u16 16),Z2202,Z2202⟩,⟨Z2947,(R Z7311 u16 16),Z2947,Z2947⟩⟩,⟨⟨Z406,(R Z4574 u120 120),Z406,Z406⟩,⟨Z1578,Z5675,Z1578,Z1578⟩,⟨(R u109 Z2326 109),Z6474,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3229,(R (R Z7391 u16 16) u64 64),Z3229,Z3229⟩⟩,⟨⟨Z776,(R (R Z5204 u84 84) u120 120),Z776,Z776⟩,⟨Z1782,Z5788,Z1782,Z1782⟩,⟨(R u49 Z2523 49),(R Z6774 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3505,Z7532,Z3505,Z3505⟩⟩,⟨⟨(R u70 Z1127 70),(R (R Z5317 u22 22) u84 84),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R u70 Z1982 70),(R (R Z5870 u120 120) u124 124),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R u113 Z2713 113),Z7110,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3741,Z7682,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4274 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1395,(R Z5471 u22 22),Z1395,Z1395⟩,⟨(R u107 Z2227 107),Z6332,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u43 Z3005 43),(R Z7333 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R Z4612 u124 124),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨(R u87 Z1618 87),Z5692,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6548,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3262,Z7412,Z3262,Z3262⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5249,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1856,Z5806,Z1856,Z1856⟩,⟨(R u113 Z2555 113),Z6798,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3575,Z7568,Z3575,Z3575⟩⟩,⟨⟨(R u87 Z1179 87),(R (R Z5359 u84 84) u120 120),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2032,Z6016,Z2032,Z2032⟩,⟨Z2769,(R (R Z7178 u16 16) u74 74),Z2769,Z2769⟩,⟨Z3799,(R Z7762 u64 64),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),(R Z4308 u84 84),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R (R Z1437 u12 12) u26 26),(R Z5487 u22 22),(R (R Z1437 u12 12) u26 26),(R (R Z1437 u12 12) u26 26)⟩,⟨(R u43 Z2244 43),Z6396,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3075 u64 64),(R Z7350 u16 16),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u76 (R Z613 u74 74) 76),(R Z4662 u124 124),(R u76 (R Z613 u74 74) 76),(R u76 (R Z613 u74 74) 76)⟩,⟨Z1660,Z5755,Z1660,Z1660⟩,⟨(R (R Z2458 u16 16) u64 64),Z6604,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3323,Z7456,Z3323,Z3323⟩⟩,⟨⟨(R Z962 u23 23),Z5276,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1880,(R Z5825 u124 124),Z1880,Z1880⟩,⟨(R u113 Z2605 113),Z6850,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3620,(R Z7611 u64 64),Z3620,Z3620⟩⟩,⟨⟨(R u87 Z1195 87),(R Z5385 u84 84),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u8 Z2058 8),(R Z6168 u64 64),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R Z2811 u23 23),(R Z7232 u74 74),(R Z2811 u23 23),(R Z2811 u23 23)⟩,⟨Z3847,Z7789,Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3883,(R Z7822 u64 64),(R u65 Z28 65)⟩,⟨(R u90 Z1334 90),(R Z5407 u84 84),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R (R Z2100 u72 72) u120 120),(R Z6252 u16 16),(R (R Z2100 u72 72) u120 120),(R (R Z2100 u72 72) u120 120)⟩,⟨(R Z2864 u64 64),(R Z7299 u16 16),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u87 Z345 87),Z4506,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u90 (R u78 Z1557 78) 90),(R Z5508 u22 22),(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,⟨(R u45 Z2312 45),Z6442,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3185,(R Z7372 u16 16),Z3185,Z3185⟩⟩,⟨⟨(R u78 (R Z720 u74 74) 78),(R Z4720 u120 120),(R u78 (R Z720 u74 74) 78),(R u78 (R Z720 u74 74) 78)⟩,⟨Z1755,(R Z5776 u124 124),Z1755,Z1755⟩,⟨(R u113 Z2511 113),(R Z6732 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3464,Z7486,Z3464,Z3464⟩⟩,⟨⟨Z1005,(R Z5300 u124 124),Z1005,Z1005⟩,⟨Z1949,Z5855,Z1949,Z1949⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z7055 u16 16),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,⟨Z3688,Z7662,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4232,(R Z7848 u64 64),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1365,(R Z5449 u22 22),Z1365,Z1365⟩,⟨(R Z2206 u74 74),(R (R Z6292 u16 16) u64 64),(R Z2206 u74 74),(R Z2206 u74 74)⟩,⟨(R Z2971 u26 26),(R Z7317 u16 16),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u65 Z446 65),Z4582,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1585 29),Z5679,(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u45 Z2330 45),Z6480,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3236 u64 64),(R (R Z7396 u16 16) u64 64),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u76 Z809 76),(R Z5210 u22 22),(R u76 Z809 76),(R u76 Z809 76)⟩,⟨(R u107 Z1815 107),(R Z5792 u120 120),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2527 49),Z6781,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3521,Z7540,Z3521,Z3521⟩⟩,⟨⟨(R u70 Z1133 70),(R (R Z5321 u22 22) u84 84),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R u70 Z1988 70),Z5972,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R u113 Z2720 113),Z7146,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3760,Z7701,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z139,(R Z4282 u84 84),Z139,Z139⟩,⟨Z1403,(R Z5475 u22 22),Z1403,Z1403⟩,⟨(R u107 Z2232 107),Z6350,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u43 Z3015 43),(R Z7337 u16 16),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u107 Z554 107),Z4628,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1627,Z5696,Z1627,Z1627⟩,⟨Z2382,(R Z6568 u64 64),Z2382,Z2382⟩,⟨Z3300,(R Z7422 u64 64),Z3300,Z3300⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),Z5253,(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨Z1863,Z5810,Z1863,Z1863⟩,⟨Z2575,(R Z6805 u64 64),Z2575,Z2575⟩,⟨Z3585,Z7582,Z3585,Z3585⟩⟩,⟨⟨(R u87 Z1183 87),(R Z5373 u84 84),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2046,Z6116,Z2046,Z2046⟩,⟨Z2779,(R Z7193 u74 74),Z2779,Z2779⟩,⟨Z3813,(R Z7775 u64 64),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4330 u22 22),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 (R u76 Z1451 76) 90),(R Z5492 u22 22),(R u90 (R u76 Z1451 76) 90),(R u90 (R u76 Z1451 76) 90)⟩,⟨(R u43 Z2250 43),Z6410,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u45 Z3108 45),(R Z7355 u16 16),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u76 (R Z617 u74 74) 76),Z4676,(R u76 (R Z617 u74 74) 76),(R u76 (R Z617 u74 74) 76)⟩,⟨Z1671,Z5759,Z1671,Z1671⟩,⟨Z2481,Z6620,Z2481,Z2481⟩,⟨Z3341,Z7462,Z3341,Z3341⟩⟩,⟨⟨(R Z986 u84 84),Z5280,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1884,(R Z5829 u124 124),Z1884,Z1884⟩,⟨(R u113 Z2617 113),Z6857,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3637,Z7618,Z3637,Z3637⟩⟩,⟨⟨(R u87 Z1199 87),(R Z5390 u84 84),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u8 Z2062 8),(R Z6188 u74 74),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2830,(R Z7258 u74 74),Z2830,Z2830⟩,⟨Z3859,(R Z7793 u64 64),Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3866,Z7804,(R u1 Z9 1)⟩,⟨(R u8 Z1220 8),(R Z5395 u84 84),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u8 Z2067 8),(R Z6216 u74 74),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2841,(R Z7274 u74 74),Z2841,Z2841⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(R (R Z4360 u22 22) u124 124),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨(R u29 Z1474 29),(R Z5497 u22 22),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u107 (R u76 Z2275 76) 107),Z6420,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨(R u109 Z3134 109),(R (R Z7361 u16 16) u64 64),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4694 u120 120),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5765 u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2490 49),Z6660,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3395,(R Z7473 u64 64),Z3395,Z3395⟩⟩,⟨⟨Z994,Z5286,Z994,Z994⟩,⟨Z1889,(R Z5834 u120 120),Z1889,Z1889⟩,⟨Z2646,Z6870,Z2646,Z2646⟩,⟨Z3654,Z7628,Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z35,(R Z4191 u84 84),(R Z7831 u64 64),Z35⟩,⟨(R u90 Z1344 90),(R (R (R Z5412 u84 84) u120 120) u124 124),(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6262 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2921 113),(R Z7304 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u8 Z363 8),Z4558,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u90 (R u78 Z1562 78) 90),Z5667,(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,⟨(R u109 Z2317 109),Z6454,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3199,(R Z7383 u16 16),Z3199,Z3199⟩⟩,⟨⟨(R Z749 u16 16),(R Z5196 u84 84),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1771,Z5781,Z1771,Z1771⟩,⟨(R u113 Z2516 113),(R Z6765 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3491,(R Z7500 u64 64),Z3491,Z3491⟩⟩,⟨⟨(R (R Z1065 u22 22) u23 23),Z5306,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R Z1966 u6 6),(R (R Z5863 u120 120) u124 124),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R u49 Z2686 49),(R Z7060 u16 16),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3716,Z7673,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4242 u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1387,(R Z5464 u22 22),Z1387,Z1387⟩,⟨(R u43 Z2218 43),Z6304,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2989,(R Z7323 u16 16),Z2989,Z2989⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4600,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1605,Z5685,Z1605,Z1605⟩,⟨(R u45 Z2337 45),Z6496,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3242,Z7401,Z3242,Z3242⟩⟩,⟨⟨(R u78 Z819 78),(R Z5216 u22 22),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1837,(R Z5799 u124 124),Z1837,Z1837⟩,⟨(R u49 Z2532 49),Z6788,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3546,Z7554,Z3546,Z3546⟩⟩,⟨⟨(R u70 Z1140 70),(R (R Z5326 u22 22) u84 84),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2017,Z5996,Z2017,Z2017⟩,⟨Z2737,Z7159,Z2737,Z2737⟩,⟨Z3765,(R Z7722 u64 64),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4294 u84 84),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1412,(R Z5480 u22 22),Z1412,Z1412⟩,⟨(R u107 Z2237 107),Z6372,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u107 Z3042 107),(R (R Z7342 u16 16) u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u76 Z597 76),(R Z4638 u124 124),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R (R Z1649 u16 16) u64 64),Z5701,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6586,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3314 u120 120),(R Z7433 u64 64),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨(R u90 Z927 90),Z5269,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1873,(R Z5815 u124 124),Z1873,Z1873⟩,⟨(R u49 Z2587 49),Z6821,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3613,Z7599,Z3613,Z3613⟩⟩,⟨⟨(R u87 Z1188 87),(R (R Z5378 u84 84) u120 120),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2051,Z6136,Z2051,Z2051⟩,⟨(R Z2784 u120 120),(R Z7208 u74 74),(R Z2784 u120 120),(R Z2784 u120 120)⟩,⟨Z3823,(R Z7781 u64 64),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3875,Z7809,(R u65 Z20 65)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R Z5400 u84 84) u124 124),(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨Z2077,(R Z6236 u16 16),Z2077,Z2077⟩,⟨Z2847,(R (R Z7286 u64 64) u74 74),Z2847,Z2847⟩⟩,⟨⟨(R u8 Z302 8),Z4486,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u29 Z1489 29),(R Z5501 u22 22),(R u29 Z1489 29),(R u29 Z1489 29)⟩,⟨(R u45 Z2300 45),Z6428,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 Z3145 109),(R Z7365 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u109 Z659 109),Z4704,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5769,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2499 49),(R Z6671 u64 64),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3415,(R Z7478 u64 64),Z3415,Z3415⟩⟩,⟨⟨Z998,Z5290,Z998,Z998⟩,⟨(R u45 Z1899 45),(R Z5840 u124 124),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2650,Z6874,Z2650,Z2650⟩,⟨Z3671,Z7647,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4214,Z7837,(R u1 Z43 1)⟩,⟨(R u90 (R Z1354 u74 74) 90),(R (R Z5416 u84 84) u124 124),(R u90 (R Z1354 u74 74) 90),(R u90 (R Z1354 u74 74) 90)⟩,⟨Z2175,(R Z6272 u16 16),Z2175,Z2175⟩,⟨(R u113 Z2937 113),(R Z7308 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R u8 (R Z377 u6 6) 8) u16 16),Z4568,(R (R u8 (R Z377 u6 6) 8) u16 16),(R (R u8 (R Z377 u6 6) 8) u16 16)⟩,⟨(R u29 Z1573 29),Z5671,(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u109 Z2323 109),Z6468,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3209,(R (R Z7387 u16 16) u64 64),Z3209,Z3209⟩⟩,⟨⟨Z773,(R Z5201 u84 84),Z773,Z773⟩,⟨Z1779,(R Z5785 u120 120),Z1779,Z1779⟩,⟨(R u113 Z2520 113),(R Z6769 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3498,Z7512,Z3498,Z3498⟩⟩,⟨⟨Z1122,(R Z5310 u124 124),Z1122,Z1122⟩,⟨(R u70 Z1976 70),(R Z5867 u124 124),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R u49 Z2700 49),(R Z7066 u16 16),(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3733,Z7678,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4252,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1392,(R Z5468 u22 22),Z1392,Z1392⟩,⟨(R u43 Z2224 43),Z6325,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2993 u124 124),(R Z7328 u16 16),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4606 u120 120),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u87 Z1615 87),(R Z5689 u120 120),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6538,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3258,Z7406,Z3258,Z3258⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5220 u22 22),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1850,(R Z5803 u120 120),Z1850,Z1850⟩,⟨(R u113 Z2552 113),Z6794,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3557,(R Z7560 u64 64),Z3557,Z3557⟩⟩,⟨⟨(R u87 Z1176 87),(R Z5356 u84 84),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2022,Z6007,Z2022,Z2022⟩,⟨(R Z2757 u22 22),(R Z7172 u64 64),(R Z2757 u22 22),(R Z2757 u22 22)⟩,⟨Z3794,Z7748,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4302 u84 84) u124 124),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1422,(R (R Z5484 u22 22) u120 120),Z1422,Z1422⟩,⟨(R u107 Z2241 107),Z6384,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3067,(R Z7347 u16 16),Z3067,Z3067⟩⟩,⟨⟨(R u76 Z610 76),Z4648,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1655,(R Z5706 u124 124),Z1655,Z1655⟩,⟨Z2435,(R Z6598 u64 64),Z2435,Z2435⟩,⟨Z3318,Z7448,Z3318,Z3318⟩⟩,⟨⟨(R Z958 u23 23),(R Z5273 u120 120),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1877,(R Z5819 u120 120),Z1877,Z1877⟩,⟨(R u113 Z2602 113),Z6833,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3617,Z7606,Z3617,Z3617⟩⟩,⟨⟨(R u87 Z1192 87),(R Z5382 u84 84),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2055,Z6152,Z2055,Z2055⟩,⟨Z2795,(R Z7223 u74 74),Z2795,Z2795⟩,⟨Z3829,(R Z7786 u64 64),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3880,(R Z7816 u64 64),(R u65 Z24 65)⟩,⟨(R u90 Z1284 90),(R (R Z5404 u84 84) u120 120),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R Z2097 u72 72),(R Z6246 u16 16),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2856,(R Z7295 u16 16),Z2856,Z2856⟩⟩,⟨⟨(R u87 Z340 87),(R Z4498 u120 120),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u29 Z1523 29),(R (R Z5505 u22 22) u120 120),(R u29 Z1523 29),(R u29 Z1523 29)⟩,⟨(R u45 Z2309 45),Z6436,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3179 u64 64),(R (R Z7369 u16 16) u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u78 (R u70 Z712 70) 78),(R Z4714 u120 120),(R u78 (R u70 Z712 70) 78),(R u78 (R u70 Z712 70) 78)⟩,⟨Z1744,Z5773,Z1744,Z1744⟩,⟨(R u113 Z2508 113),Z6692,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3460,Z7483,Z3460,Z3460⟩⟩,⟨⟨Z1002,Z5296,Z1002,Z1002⟩,⟨(R u109 Z1931 109),(R Z5850 u124 124),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2654,(R Z6883 u64 64),Z2654,Z2654⟩,⟨Z3680,(R Z7659 u64 64),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4224,(R Z7845 u64 64),(R u65 Z64 65)⟩,⟨Z1360,(R Z5446 u22 22),Z1360,Z1360⟩,⟨(R Z2203 u74 74),(R Z6284 u16 16),(R Z2203 u74 74),(R Z2203 u74 74)⟩,⟨Z2958,(R Z7314 u16 16),Z2958,Z2958⟩⟩,⟨⟨(R u1 Z408 1),(R Z4576 u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1579,(R Z5676 u120 120),Z1579,Z1579⟩,⟨(R u109 Z2327 109),Z6476,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3232 u64 64),(R Z7392 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u78 (R u76 Z804 76) 78),(R (R Z5205 u84 84) u124 124),(R u78 (R u76 Z804 76) 78),(R u78 (R u76 Z804 76) 78)⟩,⟨Z1784,Z5789,Z1784,Z1784⟩,⟨(R u49 Z2524 49),(R (R Z6778 u16 16) u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3506,Z7534,Z3506,Z3506⟩⟩,⟨⟨Z1128,(R (R Z5318 u22 22) u84 84),Z1128,Z1128⟩,⟨(R u70 Z1984 70),(R Z5871 u120 120),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨(R u113 Z2714 113),Z7139,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3756,(R Z7684 u64 64),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4276 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1397,(R Z5472 u22 22),Z1397,Z1397⟩,⟨(R u107 Z2228 107),Z6336,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u43 Z3007 43),(R Z7334 u16 16),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z4616,(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R Z1621 u93 93),Z5693,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u109 Z2363 109),Z6552,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3263,Z7414,Z3263,Z3263⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5250,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1858,(R Z5807 u120 120),Z1858,Z1858⟩,⟨(R u113 Z2556 113),Z6800,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3578,Z7572,Z3578,Z3578⟩⟩,⟨⟨(R u87 Z1180 87),(R (R Z5360 u84 84) u124 124),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2038,Z6020,Z2038,Z2038⟩,⟨Z2770,(R (R Z7179 u16 16) u74 74),Z2770,Z2770⟩,⟨Z3800,(R Z7765 u64 64),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R Z4310 u84 84),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u90 Z1440 90),(R Z5488 u22 22),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u43 Z2245 43),Z6402,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z3077 u64 64),(R (R Z7352 u16 16) u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u76 (R Z614 u74 74) 76),(R Z4664 u124 124),(R u76 (R Z614 u74 74) 76),(R u76 (R Z614 u74 74) 76)⟩,⟨Z1661,Z5756,Z1661,Z1661⟩,⟨(R (R Z2459 u16 16) u64 64),Z6608,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3326,Z7457,Z3326,Z3326⟩⟩,⟨⟨(R u87 Z979 87),Z5277,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1881,Z5826,Z1881,Z1881⟩,⟨(R u113 Z2612 113),Z6851,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3632,Z7612,Z3632,Z3632⟩⟩,⟨⟨(R u87 Z1196 87),(R (R Z5386 u84 84) u120 120),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u8 Z2059 8),(R Z6180 u74 74),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2827,(R Z7233 u74 74),Z2827,Z2827⟩,⟨Z3848,(R Z7790 u64 64),Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3884,Z7823,(R u65 Z29 65)⟩,⟨(R u90 Z1335 90),(R (R Z5408 u84 84) u120 120),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R (R Z2101 u72 72) u120 120),(R Z6254 u16 16),(R (R Z2101 u72 72) u120 120),(R (R Z2101 u72 72) u120 120)⟩,⟨(R Z2865 u64 64),(R Z7300 u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u87 Z346 87),Z4508,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u90 Z1558 90),Z5663,(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u109 Z2313 109),Z6444,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3186,(R (R Z7376 u16 16) u64 64),Z3186,Z3186⟩⟩,⟨⟨Z724,(R Z4722 u124 124),Z724,Z724⟩,⟨Z1756,Z5777,Z1756,Z1756⟩,⟨(R u113 Z2512 113),Z6742,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3465,(R Z7488 u64 64),Z3465,Z3465⟩⟩,⟨⟨Z1006,Z5301,Z1006,Z1006⟩,⟨Z1955,Z5856,Z1955,Z1955⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z7056 u16 16),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,⟨Z3707,Z7663,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4234,(R Z7850 u64 64),(R u65 Z71 65)⟩,⟨Z1371,(R (R Z5450 u22 22) u120 120),Z1371,Z1371⟩,⟨(R u43 Z2212 43),Z6296,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2972 u26 26),(R (R Z7319 u16 16) u64 64),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u65 Z449 65),Z4584,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u29 Z1588 29),Z5681,(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u45 Z2331 45),Z6482,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3237,(R (R Z7397 u16 16) u64 64),Z3237,Z3237⟩⟩,⟨⟨(R u76 Z810 76),(R Z5212 u22 22),(R u76 Z810 76),(R u76 Z810 76)⟩,⟨(R u107 Z1818 107),Z5795,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2528 49),Z6783,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3522,Z7541,Z3522,Z3522⟩⟩,⟨⟨Z1134,(R (R Z5322 u22 22) u84 84),Z1134,Z1134⟩,⟨(R u70 Z1989 70),Z5976,(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R u113 Z2725 113),(R Z7151 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3761,(R Z7704 u64 64),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z141,(R Z4284 u84 84),Z141,Z141⟩,⟨Z1404,(R Z5476 u22 22),Z1404,Z1404⟩,⟨(R u107 Z2233 107),Z6352,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u43 Z3016 43),(R Z7338 u16 16),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u107 Z556 107),Z4630,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1630,Z5697,Z1630,Z1630⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6572,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3306,Z7424,Z3306,Z3306⟩⟩,⟨⟨(R (R Z905 u22 22) u26 26),(R Z5254 u120 120),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨Z1864,(R (R Z5811 u120 120) u124 124),Z1864,Z1864⟩,⟨(R u49 Z2576 49),Z6812,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3589,Z7583,Z3589,Z3589⟩⟩,⟨⟨(R u87 Z1184 87),(R Z5374 u84 84),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2047,Z6118,Z2047,Z2047⟩,⟨Z2780,(R Z7196 u74 74),Z2780,Z2780⟩,⟨Z3816,Z7776,Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4332 u22 22),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u29 Z1467 29),(R Z5493 u22 22),(R u29 Z1467 29),(R u29 Z1467 29)⟩,⟨(R u107 Z2269 107),Z6412,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7356 u16 16),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z618,(R Z4680 u120 120),Z618,Z618⟩,⟨Z1672,Z5760,Z1672,Z1672⟩,⟨Z2482,Z6624,Z2482,Z2482⟩,⟨Z3357,Z7463,Z3357,Z3357⟩⟩,⟨⟨Z990,(R Z5281 u120 120),Z990,Z990⟩,⟨Z1885,Z5830,Z1885,Z1885⟩,⟨Z2626,Z6858,Z2626,Z2626⟩,⟨Z3639,Z7619,Z3639,Z3639⟩⟩,⟨⟨(R u87 Z1200 87),(R Z5391 u84 84),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2063,(R Z6196 u74 74),Z2063,Z2063⟩,⟨(R u87 Z2831 87),(R Z7261 u74 74),(R u87 Z2831 87),(R u87 Z2831 87)⟩,⟨Z3860,(R Z7795 u64 64),Z3860,Z3860⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32749 ok32749)
