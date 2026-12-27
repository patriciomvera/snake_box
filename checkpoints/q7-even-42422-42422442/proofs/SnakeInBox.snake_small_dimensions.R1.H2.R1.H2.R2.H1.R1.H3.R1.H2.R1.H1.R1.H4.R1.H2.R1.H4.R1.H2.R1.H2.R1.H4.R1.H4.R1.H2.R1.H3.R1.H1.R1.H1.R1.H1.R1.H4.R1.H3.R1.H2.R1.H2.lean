import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s32083 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277117) (lf 9003074034455920082956) (lf 90117)) (node (lf 1008894837821472912) (lf 1135019269370642508) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12249124496039062568972) (lf 9297933719155262193694) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16040960235) (lf 950356287525617672) (lf 16040960235) (lf 16040960235))) (node (node (lf 22541666230281) (lf 3506545) (lf 1062946279820984368) (lf 22541666230281)) (node (lf 7315267629) (lf 9371765723749927010320) (lf 7315267629) (lf 7315267629)) (node (lf 9003002018649834406084) (lf 1144019866924613672) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1657386792662138928) (lf 1062965520469164052) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 113810124972175) (lf 1134996726496591896) (lf 107763548586026) (lf 113810124972175)) (node (lf 2007189) (lf 131951596797976) (lf 2007189) (lf 2007189)) (node (lf 1826971) (lf 9298239971626505338924) (lf 1826971) (lf 1826971)) (node (lf 13872496543863466164312) (lf 950363986925699122) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 3691175943) (lf 12214255651) (lf 3691175943) (lf 3691175943)) (node (lf 175926223028272) (lf 1638428) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876069) (lf 954873084379824182) (lf 1876069) (lf 1876069)) (node (lf 3293449) (lf 7010501413119470108680) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335435) (lf 3342661) (lf 134149948997646) (lf 1335435)) (node (lf 88255274378863047984037892) (lf 1144052856904466556) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12322920488879339946054) (lf 9150404802561591132190) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 62129722466349) (lf 1004380791624548364) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1138699) (lf 3219847) (lf 1099009161700474990) (lf 1138699)) (node (lf 792728653582860428) (lf 10200776728) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1777863) (lf 1117015860944044072) (lf 1777863) (lf 1777863)) (node (lf 8255332403) (lf 129756533358700) (lf 8255332403) (lf 8255332403))) (node (node (lf 1225005488064806920) (lf 13423370268) (lf 129754184122416) (lf 1225005488064806920)) (node (lf 16577388711) (lf 1117002668952191000) (lf 16577388711) (lf 16577388711)) (node (lf 8389369933) (lf 112163071557696) (lf 8389369933) (lf 8389369933)) (node (lf 8389615723) (lf 1062972120760156228) (lf 8389615723) (lf 8389615723))) (node (node (lf 1261056275853246472) (lf 15033172003) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 11953940561512599404548) (lf 1144014369366392860) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15906676933) (lf 1008916280579457088) (lf 15906676933) (lf 15906676933)) (node (lf 3375385) (lf 104462731952136) (lf 3375385) (lf 3375385)))) (node (node (node (lf 9463472261) (lf 3424599) (lf 8781532965983954173972) (lf 9463472261)) (node (lf 57727112241189) (lf 86871082516496) (lf 57727112241189) (lf 57727112241189)) (node (lf 16175079631) (lf 9150666011339979096094) (lf 16175079631) (lf 16175079631)) (node (lf 139104127393965) (lf 1099000914021089292) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 15944059559941) (lf 878285499884830736) (lf 8707655926492527198244) (lf 15944059559941)) (node (lf 11216124835161333661736) (lf 7822131139562495524888) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 5973385241) (lf 138550008840236) (lf 5973385241) (lf 5973385241)) (node (lf 16980549875) (lf 1062965521542905892) (lf 16980549875) (lf 16980549875))) (node (node (lf 10805715081) (lf 10603487262) (lf 10805715081) (lf 10805715081)) (node (lf 137451705614506) (lf 9372026936926361485336) (lf 137451705614506) (lf 137451705614506)) (node (lf 2089183) (lf 131955086458956) (lf 2089183) (lf 2089183)) (node (lf 14020088513050675347548) (lf 1099008065611399276) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 2080595979) (lf 864791194952532022) (lf 2080595979) (lf 2080595979)) (node (lf 13893181639) (lf 1135019264605519900) (lf 13893181639) (lf 13893181639)) (node (lf 15638257831) (lf 1135019269706186828) (lf 15638257831) (lf 15638257831)) (node (lf 3178789) (lf 765699906978791436) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4764852231) (lf 3309923) (lf 801732003874881574) (lf 4764852231)) (node (lf 1053936882281627786) (lf 9150359758868735950864) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1080987069697327248) (lf 16912449576) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 140203907735759) (lf 1062972117136277518) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 7527046280383705464964) (lf 1144021517400522768) (lf 7010555472807673069606) (lf 7527046280383705464964)) (node (lf 1378164161762451490) (lf 6715389545532692463640) (lf 1378164161762451490) (lf 1378164161762451490)) (node (lf 1007709) (lf 1144024268058640428) (lf 1007709) (lf 1007709)) (node (lf 8121147447) (lf 14966636582) (lf 8121147447) (lf 8121147447))) (node (node (lf 46731190509573) (lf 13423370280) (lf 46731190509573) (lf 46731190509573)) (node (lf 69823350956063) (lf 100059182333980) (lf 69823350956063) (lf 69823350956063)) (node (lf 942115) (lf 136354475212896) (lf 942115) (lf 942115)) (node (lf 1148555360443547838) (lf 78074452492296) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 8191075032088930599054) (lf 1008911880586788928) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1663051) (lf 109961766305822) (lf 1663051) (lf 1663051)) (node (lf 136905372803301) (lf 9372081019704308629600) (lf 136905372803301) (lf 136905372803301)) (node (lf 3309867) (lf 91268860657676) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 548883) (lf 3350935) (lf 81373390077966) (lf 548883)) (node (lf 1008911880453030032) (lf 1117009268907638868) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 13758980293) (lf 13423067166) (lf 13758980293) (lf 13758980293)) (node (lf 16846282987) (lf 1004407179635572744) (lf 16846282987) (lf 16846282987))) (node (node (lf 110510650499207) (lf 3228021) (lf 1044932980823097394) (lf 110510650499207)) (node (lf 59926403915789) (lf 9150449830861283524624) (lf 59926403915789) (lf 59926403915789)) (node (lf 9003002017000365523092) (lf 123158724870184) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192107185) (lf 14161182740) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7600770206283894702214) (lf 107212987154460) (lf 134151828045866) (lf 7600770206283894702214)) (node (lf 34638307680295) (lf 7084369463003828371480) (lf 34638307680295) (lf 34638307680295)) (node (lf 2056395) (lf 9372080991117006307372) (lf 2056395) (lf 2056395)) (node (lf 1693419988264484952) (lf 1062965522482430002) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 12282175639) (lf 12885426211) (lf 12282175639) (lf 12282175639)) (node (lf 12953460897) (lf 15033171996) (lf 12953460897) (lf 12953460897)) (node (lf 7047258149) (lf 9298077847537477845046) (lf 7047258149) (lf 7047258149)) (node (lf 3244301) (lf 8781388844198808289288) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7158066364012550996100) (lf 3391821) (lf 792721505279934484) (lf 7158066364012550996100)) (node (lf 15369347237) (lf 6715299469142098378768) (lf 15369347237) (lf 15369347237)) (node (lf 100949364644899552838074382) (lf 7822284265248361283614) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104396091627) (lf 1004392886252634124) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 80396297311661228071944203) (lf 3416479) (lf 7010510435711887654948) (lf 80396297311661228071944203)) (node (lf 1062946280693858444) (lf 918817891967795224) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 2023635) (lf 1144046255204073512) (lf 2023635) (lf 2023635)) (node (lf 68727597867123) (lf 1728672) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 97316511015053) (lf 116561319460892) (lf 127555295051826) (lf 97316511015053)) (node (lf 2039991) (lf 9150503878454858579992) (lf 2039991) (lf 2039991)) (node (lf 15101305037) (lf 131954281152576) (lf 15101305037) (lf 15101305037)) (node (lf 17114833147) (lf 14161576004) (lf 17114833147) (lf 17114833147))) (node (node (lf 10805780631) (lf 16107044899) (lf 10805780631) (lf 10805780631)) (node (lf 117111478853765) (lf 1080969471201902620) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369543845) (lf 7822338327135587500096) (lf 15369543845) (lf 15369543845)) (node (lf 3490073) (lf 134149546344456) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10000375941) (lf 3318163) (lf 134150351650836) (lf 10000375941)) (node (lf 26940786647049) (lf 9150296708473952649232) (lf 26940786647049) (lf 26940786647049)) (node (lf 16174915785) (lf 9372062969021915398174) (lf 16174915785) (lf 16174915785)) (node (lf 9298240007368015970476) (lf 122606285078542) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 42334217674757) (lf 10939924496) (lf 8707664933691781955620) (lf 42334217674757)) (node (lf 106114751766673) (lf 9297870665461944008728) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101272277) (lf 7600878308063751618604) (lf 15101272277) (lf 15101272277)) (node (lf 16980582645) (lf 14966620196) (lf 16980582645) (lf 16980582645))) (node (node (lf 3422724115) (lf 109964250300446) (lf 3422724115) (lf 3422724115)) (node (lf 1126004372394033306) (lf 86864103194652) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1585320401457348696) (lf 116562057658446) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 139105000128748) (lf 1099009165123027054) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 1269907) (lf 954870335600754742) (lf 1269907) (lf 1269907)) (node (lf 13490512069) (lf 1117009263874179100) (lf 13490512069) (lf 13490512069)) (node (lf 15503777959) (lf 1144030867007455316) (lf 15503777959) (lf 15503777959)) (node (lf 3309861) (lf 1062937482385784844) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10134560903) (lf 3342697) (lf 11141382182) (lf 10134560903)) (node (lf 26941055131661) (lf 105562780467216) (lf 26941055131661) (lf 26941055131661)) (node (lf 679955) (lf 918834384642424872) (lf 679955) (lf 679955)) (node (lf 1144046262788374758) (lf 14966439950) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1171471) (lf 774708756306296856) (lf 8560145025396877279270) (lf 1171471)) (node (lf 12282388627) (lf 8264916047727113371672) (lf 12282388627) (lf 12282388627)) (node (lf 1007699) (lf 9371864818334892130348) (lf 1007699) (lf 1007699)) (node (lf 16712130803) (lf 1071979318270083114) (lf 16712130803) (lf 16712130803))) (node (node (lf 117108257235091) (lf 138546786926627) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953575583) (lf 116553870016540) (lf 12953575583) (lf 12953575583)) (node (lf 1990885) (lf 138554572243056) (lf 1990885) (lf 1990885)) (node (lf 3162371) (lf 81372987424776) (lf 3162371) (lf 3162371))) (node (node (lf 8191210140077751713934) (lf 1135014321366990912) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 7181295691) (lf 1080950779504033822) (lf 7181295691) (lf 7181295691)) (node (lf 9150666052579048063176) (lf 950336496316022792) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3260721) (lf 7231916387398939181068) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 1204357) (lf 3473729) (lf 10738581518) (lf 1204357)) (node (lf 417827) (lf 1117015865977405536) (lf 417827) (lf 417827)) (node (lf 15906480325) (lf 123155906297886) (lf 15906480325) (lf 15906480325)) (node (lf 15772246187) (lf 1062965519663857672) (lf 15772246187) (lf 15772246187))) (node (node (lf 110511187370117) (lf 3375481) (lf 13154648132) (lf 110511187370117)) (node (lf 130304007577771) (lf 1117002668415320080) (lf 130304007577771) (lf 130304007577771)) (node (lf 680007) (lf 1117004865827602472) (lf 680007) (lf 680007)) (node (lf 16175177961) (lf 122606687879206) (lf 16175177961) (lf 16175177961))) (node (node (lf 927828394254614662) (lf 107213926793244) (lf 104465416306736) (lf 927828394254614662)) (node (lf 11437512784544503578646) (lf 9297978751853001097240) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1810525) (lf 113261912113206) (lf 1810525) (lf 1810525)) (node (lf 16712130793) (lf 14966734898) (lf 16712130793) (lf 16712130793))) (node (node (lf 12282224791) (lf 1638435) (lf 12282224791) (lf 12282224791)) (node (lf 581699) (lf 17046683676) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 8855446061760190873654) (lf 7852564549) (lf 7852564549)) (node (lf 3375377) (lf 7010510420318724866056) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2483101701) (lf 3539279) (lf 10738630676) (lf 2483101701)) (node (lf 10847144904496058220550) (lf 9297843639466133225488) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8781650092016033906830) (lf 1135017067864358942) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104396091621) (lf 1004407179904008204) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13624254603) (lf 3383707) (lf 6494019616045590200356) (lf 13624254603)) (node (lf 62125695672361) (lf 1116976278524887064) (lf 62125695672361) (lf 62125695672361)) (node (lf 1826967) (lf 105564659515436) (lf 1826967) (lf 1826967)) (node (lf 68727597867093) (lf 1004396186398179364) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 97317584773263) (lf 136352529055772) (lf 9003074085033454960744) (lf 97317584773263)) (node (lf 1581209) (lf 9150539907251877609496) (lf 1581209) (lf 1581209)) (node (lf 16980353229) (lf 14228717652) (lf 16980353229) (lf 16980353229)) (node (lf 17114816755) (lf 1071984268823871592) (lf 17114816755) (lf 17114816755))) (node (node (lf 10805780617) (lf 16644333688) (lf 10805780617) (lf 10805780617)) (node (lf 8412670172896167502018) (lf 116561655005212) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047274567) (lf 9298086860234290741312) (lf 7047274567) (lf 7047274567)) (node (lf 3440925) (lf 78074720927756) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221666949) (lf 3473761) (lf 882795697656070180) (lf 13221666949)) (node (lf 10920940892388331913224) (lf 819734300642836496) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 16174915729) (lf 12885426216) (lf 16174915729) (lf 16174915729)) (node (lf 69826572574827) (lf 1004393985898496014) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 81000834017453136196747268) (lf 878307490117713936) (lf 8560172045895129923620) (lf 81000834017453136196747268)) (node (lf 105564995944592) (lf 109961363652632) (lf 105564995944592) (lf 105564995944592)) (node (lf 15101272265) (lf 9150404810258172526636) (lf 15101272265) (lf 15101272265)) (node (lf 139104664461525) (lf 950367284655325222) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10134659219) (lf 1134996726899245086) (lf 10134659219) (lf 10134659219)) (node (lf 8388976669) (lf 918821190502694940) (lf 8388976669) (lf 8388976669)) (node (lf 15101304993) (lf 138552290541646) (lf 15101304993) (lf 15101304993)) (node (lf 139104597410012) (lf 720652915320127496) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 10478164980977407000588) (lf 1116999922186387510) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 15638012101) (lf 1135030259721961500) (lf 15638012101) (lf 15638012101)) (node (lf 66527500754985) (lf 8855446073854818779212) (lf 66527500754985) (lf 66527500754985)) (node (lf 3227943) (lf 6272631652368769122316) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11208351879) (lf 3260781) (lf 1044928582776586282) (lf 11208351879)) (node (lf 59926403964965) (lf 123154966773776) (lf 59926403964965) (lf 59926403964965)) (node (lf 1728659) (lf 1135007169977434152) (lf 1728659) (lf 1728659)) (node (lf 1144045712696983758) (lf 950350790772703252) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 43431850270727) (lf 878307490654584856) (lf 134151559610406) (lf 43431850270727)) (node (lf 1466533) (lf 9371720692151699734552) (lf 1466533) (lf 1466533)) (node (lf 1007643) (lf 8855392013067104190508) (lf 1007643) (lf 1007643)) (node (lf 17114783987) (lf 950357389721616432) (lf 17114783987) (lf 17114783987))) (node (node (lf 14295441557) (lf 139651063988264) (lf 14295441557) (lf 14295441557)) (node (lf 140200686117023) (lf 138546786926620) (lf 140200686117023) (lf 140200686117023)) (node (lf 1990887) (lf 139654889193596) (lf 1990887) (lf 1990887)) (node (lf 3285391) (lf 792721504474628104) (lf 3285391) (lf 3285391))) (node (node (lf 106113677910161) (lf 123158725681248) (lf 106113677910161) (lf 106113677910161)) (node (lf 8634004080183119200394) (lf 94568603549726) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1117024664621465800) (lf 950340894362599432) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3277107) (lf 9002803818478277361676) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1204359) (lf 3178821) (lf 8560081961807954444302) (lf 1204359)) (node (lf 1466531) (lf 1135039055815114819) (lf 1466531) (lf 1466531)) (node (lf 130306960629957) (lf 139648580960286) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129722712141) (lf 1098994316682887176) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 900799099506311300) (lf 3473785) (lf 15570567272) (lf 900799099506311300)) (node (lf 97318390243469) (lf 9372026932528314974224) (lf 97318390243469) (lf 97318390243469)) (node (lf 974871) (lf 1144027563506122792) (lf 974871) (lf 974871)) (node (lf 1085498367919587504) (lf 122608298491966) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 26939175854089) (lf 1597468) (lf 8707908134668730171440) (lf 26939175854089)) (node (lf 12819292327) (lf 7822284261949826400280) (lf 12819292327) (lf 12819292327)) (node (lf 6510321693) (lf 136351656640566) (lf 6510321693) (lf 6510321693)) (node (lf 1121531563521933528) (lf 14161526846) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1261021641035644936) (lf 13826023502) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1663171) (lf 954863182198259740) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 9298276005921082507318) (lf 16443580645) (lf 16443580645)) (node (lf 3391763) (lf 8560081958509419560968) (lf 3391763) (lf 3391763)))) (node (node (node (lf 4630618117) (lf 3490133) (lf 96766955749396) (lf 4630618117)) (node (lf 1035927981061849222) (lf 1008885487810871312) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893214353) (lf 9298113863140357341214) (lf 13893214353) (lf 13893214353)) (node (lf 132507057627309) (lf 1062965519932293132) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 13624500363) (lf 3506559) (lf 93469494558756) (lf 13624500363)) (node (lf 62126769446953) (lf 6346391613663047041048) (lf 62126769446953) (lf 62126769446953)) (node (lf 9076798002143725928598) (lf 116559775957036) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 13724936101522781798484) (lf 1004407181514620964) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 9731940489) (lf 89620801191966) (lf 134156257230956) (lf 9731940489)) (node (lf 12819259563) (lf 9298167903037351002136) (lf 12819259563) (lf 12819259563)) (node (lf 1040479) (lf 16913072252) (lf 1040479) (lf 1040479)) (node (lf 2056427) (lf 15570985064) (lf 2056427) (lf 2056427))) (node (node (lf 2080612379) (lf 16912769148) (lf 2080612379) (lf 2080612379)) (node (lf 8412670172895966150788) (lf 139651399532572) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6912794663) (lf 8855446067257749012544) (lf 6912794663) (lf 6912794663)) (node (lf 3440927) (lf 8707529812508821061644) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1006706695) (lf 3162467) (lf 1098968479770247204) (lf 1006706695)) (node (lf 10994736873683535806474) (lf 94567664025616) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 16175079569) (lf 14227767336) (lf 16175079569) (lf 16175079569)) (node (lf 69826438291535) (lf 1004407180038225934) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 112711552868493) (lf 1080971122617221136) (lf 129753378816036) (lf 112711552868493)) (node (lf 131954281685136) (lf 1116976278524985368) (lf 131954281685136) (lf 131954281685136)) (node (lf 14564270233) (lf 927851485944463404) (lf 14564270233) (lf 14564270233)) (node (lf 9298276040563618513108) (lf 1062965521677123622) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 46731190509587) (lf 1335336) (lf 46731190509587) (lf 46731190509587)) (node (lf 1423205656265326620) (lf 1116979577059786780) (lf 1423205656265326620) (lf 1423205656265326620)) (node (lf 876645) (lf 136353669906516) (lf 876645) (lf 876645)) (node (lf 14093884496544365527102) (lf 76974940848136) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10551960982613777399822) (lf 109964049014848) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 14564270217) (lf 1135043453861691420) (lf 14564270217) (lf 14564270217)) (node (lf 13282160193960349040680) (lf 9298167936022699835476) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3162411) (lf 8707601870102859120652) (lf 3162411) (lf 3162411)))) (node (node (node (lf 7305658333200028598407) (lf 3375473) (lf 801737501433020464) (lf 7305658333200028598407)) (node (lf 3288703013) (lf 139647641436176) (lf 3288703013) (lf 3288703013)) (node (lf 102762089264516544363790356) (lf 954868679756480552) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856913457) (lf 950367283447365652) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 9961376916589078724614) (lf 1080947480969109528) (lf 96768432144426) (lf 9961376916589078724614)) (node (lf 16443138213) (lf 112160387203096) (lf 16443138213) (lf 16443138213)) (node (lf 1810635) (lf 9150593961442522431532) (lf 1810635) (lf 1810635)) (node (lf 16577781943) (lf 1062972119417978928) (lf 16577781943) (lf 16577781943))) (node (node (lf 2080579607) (lf 1008900885470511148) (lf 2080579607) (lf 2080579607)) (node (lf 140200551833759) (lf 918828887084204060) (lf 140200551833759) (lf 140200551833759)) (node (lf 1925315) (lf 7822284278442500816950) (lf 1925315) (lf 1925315)) (node (lf 3350935) (lf 10738532360) (lf 3350935) (lf 3350935))) (node (node (lf 123705863905425) (lf 139651400097918) (lf 123705863905425) (lf 123705863905425)) (node (lf 59928551710733) (lf 7822194193255813709854) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315742763) (lf 1004392885984198664) (lf 7315742763) (lf 7315742763)) (node (lf 3424567) (lf 8560172032700990390284) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 155653) (lf 3211583) (lf 129751768203276) (lf 155653)) (node (lf 1008911880453079192) (lf 1144026468625399884) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12249124504285601153036) (lf 9371720695450234617886) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16846266603) (lf 1004399483054063624) (lf 16846266603) (lf 16846266603))) (node (node (lf 9740061023700435124228) (lf 3359091) (lf 1071953479075741744) (lf 9740061023700435124228)) (node (lf 59926672416781) (lf 900825488254566416) (lf 59926672416781) (lf 59926672416781)) (node (lf 8117540287063797563540) (lf 112163608428584) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1657386792527921200) (lf 1062972117538930708) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 113810124955787) (lf 1135014318682636312) (lf 127554758180906) (lf 113810124955787)) (node (lf 16443023509) (lf 136349643374616) (lf 16443023509) (lf 16443023509)) (node (lf 1728715) (lf 9372026947921477763116) (lf 1728715) (lf 1728715)) (node (lf 1693419988264583272) (lf 950367285460631602) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10268893331) (lf 12215148598) (lf 10268893331) (lf 10268893331)) (node (lf 12953575601) (lf 13690830876) (lf 12953575601) (lf 12953575601)) (node (lf 7315726437) (lf 1080973873946427446) (lf 7315726437) (lf 7315726437)) (node (lf 3358987) (lf 7231862342004387381256) (lf 3358987) (lf 3358987)))) (node (node (node (lf 1597579) (lf 3293511) (lf 738678309751390228) (lf 1597579)) (node (lf 10773348921001831055364) (lf 5829855753602429288464) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12322848423038629232654) (lf 9297978755151535980574) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 68726792233005) (lf 950340894631034892) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1006739467) (lf 3277179) (lf 15973220462) (lf 1006739467)) (node (lf 1062946280693907620) (lf 819738698689249304) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 2023641) (lf 1135030259721961512) (lf 2023641) (lf 2023641)) (node (lf 111830139851395719213236274) (lf 129757338665068) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1225005488064790536) (lf 112163272884252) (lf 130853695766576) (lf 1225005488064790536)) (node (lf 9076653868811560468630) (lf 1135017067461705752) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241755165) (lf 113262583201856) (lf 6241755165) (lf 6241755165)) (node (lf 8523833459) (lf 1071972722945146948) (lf 8523833459) (lf 8523833459))) (node (node (lf 84122774184073) (lf 15033720928) (lf 84122774184073) (lf 84122774184073)) (node (lf 11953940565910645915652) (lf 109964048203804) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906676901) (lf 1080973874617516096) (lf 15906676901) (lf 15906676901)) (node (lf 3408153) (lf 107761266884616) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10000343173) (lf 3359067) (lf 127553281785876) (lf 10000343173)) (node (lf 26940786663433) (lf 6715326490739862650896) (lf 26940786663433) (lf 26940786663433)) (node (lf 15101190289) (lf 9298239963929923944478) (lf 15101190289) (lf 15101190289)) (node (lf 9298240007368016167116) (lf 14161117196) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 24740957921293) (lf 107212047613968) (lf 9002803831672416895012) (lf 24740957921293)) (node (lf 11216124826914660876304) (lf 8264852997332330070040) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8120967257) (lf 139649520484396) (lf 8120967257) (lf 8120967257)) (node (lf 16443662549) (lf 1062972118612672548) (lf 16443662549) (lf 16443662549))) (node (node (lf 11879456905) (lf 10940039198) (lf 11879456905) (lf 11879456905)) (node (lf 137451705614490) (lf 9298275989428408090648) (lf 137451705614490) (lf 137451705614490)) (node (lf 1826975) (lf 136353133035596) (lf 1826975) (lf 1826975)) (node (lf 139105067245805) (lf 1099008066416705644) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10671579283) (lf 878307492667850806) (lf 10671579283) (lf 10671579283)) (node (lf 15503794375) (lf 1144026463994478620) (lf 15503794375) (lf 15503794375)) (node (lf 16040911047) (lf 1008922878186094676) (lf 16040911047) (lf 16040911047)) (node (lf 3195173) (lf 792721504743063564) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617434119) (lf 3342691) (lf 1044926383753330726) (lf 2617434119)) (node (lf 1417261) (lf 9297933711458680799248) (lf 1417261) (lf 1417261)) (node (lf 1080987069697294480) (lf 17046683688) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 140203773485263) (lf 1071979316391034894) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 918828891648401546) (lf 107212584484888) (lf 8560081975002093977638) (lf 918828891648401546)) (node (lf 11289920813158002606098) (lf 900814493674995736) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 761883) (lf 8265060173910305767468) (lf 761883) (lf 761883)) (node (lf 8523800691) (lf 1004399485335765034) (lf 8523800691) (lf 8523800691))) (node (node (lf 10182728842672787832836) (lf 116561319460904) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 69823216672799) (lf 105557411561500) (lf 69823216672799) (lf 69823216672799)) (node (lf 106994141370981130044981282) (lf 138553498501216) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1148555359906676926) (lf 6051198663690790535176) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 8191210140627843104918) (lf 1008913531800387648) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5302231115) (lf 918821190502776862) (lf 5302231115) (lf 5302231115)) (node (lf 132506789388489) (lf 9372063014101892137072) (lf 132506789388489) (lf 132506789388489)) (node (lf 3178801) (lf 6494019602851450667020) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375425) (lf 792721504877281294) (lf 77978150488493595035746308)) (node (lf 303139) (lf 1135023667417153620) (lf 303139) (lf 303139)) (node (lf 13758980237) (lf 112160789856286) (lf 13758980237) (lf 13758980237)) (node (lf 16040943819) (lf 950367282642059272) (lf 16040943819) (lf 16040943819))) (node (node (lf 110511187370119) (lf 3277173) (lf 11946688562) (lf 110511187370119)) (node (lf 7315234829) (lf 9298023783451228373008) (lf 7315234829) (lf 7315234829)) (node (lf 729159) (lf 131954818023464) (lf 729159) (lf 729159)) (node (lf 16175194345) (lf 14966489108) (lf 16175194345) (lf 16175194345))) (node (node (lf 927820697673220230) (lf 2684641308) (lf 8707664940288851722288) (lf 927820697673220230)) (node (lf 30239992635415) (lf 900819991233216536) (lf 30239992635415) (lf 30239992635415)) (node (lf 1663131) (lf 105565330604086) (lf 1663131) (lf 1663131)) (node (lf 1693419988130267224) (lf 1071972721737187378) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 10671546515) (lf 12886237248) (lf 10671546515) (lf 10671546515)) (node (lf 106115624206496) (lf 16107044892) (lf 106115624206496) (lf 106115624206496)) (node (lf 7852630117) (lf 9150539923744552026166) (lf 7852630117) (lf 7852630117)) (node (lf 3260685) (lf 90169080578056) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1089541) (lf 3440973) (lf 1044923084413141012) (lf 1089541)) (node (lf 1026915284114751620) (lf 900803498021683216) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16040714439) (lf 954873082769211422) (lf 16040714439) (lf 16040714439)) (node (lf 132507057873069) (lf 1004393985764278284) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9597722763) (lf 3441021) (lf 8560036937906308562980) (lf 9597722763)) (node (lf 1450033) (lf 954846689523630104) (lf 1450033) (lf 1450033)) (node (lf 1728663) (lf 1135043453861691432) (lf 1728663) (lf 1728663)) (node (lf 66528306159701) (lf 1826976) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 9731956877) (lf 123156241842204) (lf 8560172060188781084734) (lf 9731956877)) (node (lf 12953510041) (lf 9150512885654113337368) (lf 12953510041) (lf 12953510041)) (node (lf 16980386013) (lf 136352327729216) (lf 16980386013) (lf 16980386013)) (node (lf 16980599027) (lf 14966882372) (lf 16980599027) (lf 16980599027))) (node (node (lf 10268893321) (lf 16107044931) (lf 10268893321) (lf 10268893321)) (node (lf 125908377247941) (lf 1116998268757737500) (lf 125908377247941) (lf 125908377247941)) (node (lf 9003074085041038983332) (lf 8265060184905422045248) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3522841) (lf 720654015100207116) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11074117765) (lf 3375457) (lf 747687708834709540) (lf 11074117765)) (node (lf 57727649128485) (lf 9297870661063897497616) (lf 57727649128485) (lf 57727649128485)) (node (lf 13758963857) (lf 9372080983420424912926) (lf 13758963857) (lf 13758963857)) (node (lf 9298226494919463764140) (lf 950349690858405902) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 42334217805837) (lf 9664225296) (lf 97867541135396) (lf 42334217805837)) (node (lf 132504104607917) (lf 9371657641756916432920) (lf 132504104607917) (lf 132504104607917)) (node (lf 14564368585) (lf 7822239236948668891180) (lf 14564368585) (lf 14564368585)) (node (lf 136905641205973) (lf 1004399485067329574) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 3422740499) (lf 918841536971112478) (lf 3422740499) (lf 3422740499)) (node (lf 4362444829) (lf 10603446300) (lf 4362444829) (lf 4362444829)) (node (lf 1585320401457348696) (lf 123159127523406) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 139105000128732) (lf 15973736558) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 1269899) (lf 1008913531129298998) (lf 1269899) (lf 1269899)) (node (lf 15638012103) (lf 1135023662652096540) (lf 15638012103) (lf 15638012103)) (node (lf 9076870068535266164902) (lf 1135030264822464608) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326245) (lf 1098966279404814348) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208302727) (lf 3178861) (lf 792727003643379754) (lf 11208302727)) (node (lf 59926672416811) (lf 13422952464) (lf 59926672416811) (lf 59926672416811)) (node (lf 1745107) (lf 954863182198259752) (lf 1745107) (lf 1745107)) (node (lf 1080995317913796814) (lf 116009215361044) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 17043571204107) (lf 774702703288090648) (lf 8560172046994641551398) (lf 17043571204107)) (node (lf 16308953267) (lf 8855211858086892765208) (lf 16308953267) (lf 16308953267)) (node (lf 679963) (lf 9150512896649229615148) (lf 679963) (lf 679963)) (node (lf 17114800375) (lf 1099000916034355242) (lf 17114800375) (lf 17114800375))) (node (node (lf 14295408787) (lf 138549404860456) (lf 14295408787) (lf 14295408787)) (node (lf 17114341567) (lf 123151745089564) (lf 17114341567) (lf 17114341567)) (node (lf 1876163) (lf 139654083887216) (lf 1876163) (lf 1876163)) (node (lf 3227907) (lf 738678308946083848) (lf 3227907) (lf 3227907))) (node (node (lf 88521357598865) (lf 1144021520621748288) (lf 88521357598865) (lf 88521357598865)) (node (lf 13893214411) (lf 1116979577059868702) (lf 13893214411) (lf 13893214411)) (node (lf 1117024664621465828) (lf 1004379691844468744) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3162419) (lf 8560081960708442816524) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1335429) (lf 3506497) (lf 6125057700878335901710) (lf 1335429)) (node (lf 1351843) (lf 1135030264486920288) (lf 1351843) (lf 1351843)) (node (lf 13758931085) (lf 131951999451166) (lf 13758931085) (lf 13758931085)) (node (lf 9224444023324234301610) (lf 1062972116733624328) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 110511187435657) (lf 3408249) (lf 1062977066146562152) (lf 110511187435657)) (node (lf 95119232770189) (lf 1135017066924834832) (lf 95119232770189) (lf 95119232770189)) (node (lf 778263) (lf 1135019264605519912) (lf 778263) (lf 778263)) (node (lf 132507057856689) (lf 116010289201200) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1187857) (lf 286748) (lf 8560172052492199690288) (lf 1187857)) (node (lf 11437512780695877238806) (lf 9371765728147973521432) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510321749) (lf 116560447045686) (lf 6510321749) (lf 6510321749)) (node (lf 16712114409) (lf 1044951124778221630) (lf 16712114409) (lf 16712114409))) (node (node (lf 12282159239) (lf 1638467) (lf 12282159239) (lf 12282159239)) (node (lf 614467) (lf 864791188308672540) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 9298167919530025418806) (lf 7852564517) (lf 7852564517)) (node (lf 3457297) (lf 8560036922513145774088) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630585349) (lf 3375445) (lf 8707628896098669903892) (lf 4630585349)) (node (lf 100066766635142) (lf 9371630615761105649680) (lf 100066766635142) (lf 100066766635142)) (node (lf 13893214409) (lf 8265096195010743402526) (lf 13893214409) (lf 13893214409)) (node (lf 132507057823917) (lf 950367282910494732) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11476787339) (lf 3408255) (lf 6567806592340562624548) (lf 11476787339)) (node (lf 35737416605713) (lf 1134990677302804504) (lf 35737416605713) (lf 35737416605713)) (node (lf 2023623) (lf 13423181868) (lf 2023623) (lf 2023623)) (node (lf 66528306045013) (lf 1004399484933111844) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10805715087) (lf 138546787147804) (lf 129757942218856) (lf 10805715087)) (node (lf 2040001) (lf 9298113859841822457880) (lf 2040001) (lf 2040001)) (node (lf 1135030266232471756) (lf 15034024032) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 17114816747) (lf 1071984269629177960) (lf 17114816747) (lf 17114816747))) (node (node (lf 14563877001) (lf 16643981379) (lf 14563877001) (lf 14563877001)) (node (lf 7822338331541218279556) (lf 131954818023452) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047274535) (lf 8265096213702441074752) (lf 7047274535) (lf 7047274535)) (node (lf 3522845) (lf 720657313635139596) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221798021) (lf 3490145) (lf 1044925284241702948) (lf 13221798021)) (node (lf 1400875) (lf 109960826781712) (lf 1400875) (lf 1400875)) (node (lf 16175079625) (lf 1638440) (lf 16175079625) (lf 16175079625)) (node (lf 69826572574823) (lf 1004399483456716814) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 95117487743115) (lf 109964250185744) (lf 8781532974780047196196) (lf 95117487743115)) (node (lf 131954281685164) (lf 954846689523728408) (lf 131954281685164) (lf 131954281685164)) (node (lf 16711950553) (lf 9297978762848117375020) (lf 16711950553) (lf 16711950553)) (node (lf 16980549861) (lf 1004410480183771174) (lf 16980549861) (lf 16980549861))) (node (node (lf 7748434236364146507923) (lf 1135014319085289502) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 173727132516380) (lf 954849988058529820) (lf 173727132516380) (lf 173727132516380)) (node (lf 15101272225) (lf 139651802185806) (lf 15101272225) (lf 15101272225)) (node (lf 2089087) (lf 6051162634893771505672) (lf 2089087) (lf 2089087))) (node (node (lf 1302559) (lf 1135007172595253302) (lf 1302559) (lf 1302559)) (node (lf 13490495625) (lf 1144037459110920220) (lf 13490495625) (lf 13490495625)) (node (lf 66528037642341) (lf 9298167931624653324364) (lf 66528037642341) (lf 66528037642341)) (node (lf 3309863) (lf 6493992581253686394892) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13355835527) (lf 3309933) (lf 1062942981286101034) (lf 13355835527)) (node (lf 3020251149) (lf 131951059927056) (lf 3020251149) (lf 3020251149)) (node (lf 1744981) (lf 1144014369366392872) (lf 1744981) (lf 1744981)) (node (lf 1974385) (lf 1004396185324437524) (lf 1974385) (lf 1974385))) (node (node (lf 43432789811215) (lf 109964250251288) (lf 6567833617236861780010) (lf 43432789811215)) (node (lf 1466517) (lf 100065759117336) (lf 1466517) (lf 1466517)) (node (lf 104576584825608356753915930) (lf 9150539918246993887276) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16577880247) (lf 950367285326413872) (lf 16577880247) (lf 16577880247))) (node (node (lf 14295408773) (lf 11544059948) (lf 14295408773) (lf 14295408773)) (node (lf 12819292319) (lf 139646432772124) (lf 12819292319) (lf 12819292319)) (node (lf 1892547) (lf 900825490804703286) (lf 1892547) (lf 1892547)) (node (lf 3293443) (lf 1044923083607834632) (lf 3293443) (lf 3293443))) (node (node (lf 123705863954577) (lf 131954818703472) (lf 123705863954577) (lf 123705863954577)) (node (lf 1679437) (lf 6715389548831227346974) (lf 1679437) (lf 1679437)) (node (lf 1117024664621449416) (lf 1004384089891045384) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3309875) (lf 96766418878476) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1335431) (lf 3227973) (lf 96766553096206) (lf 1335431)) (node (lf 1351717) (lf 1135039060579942512) (lf 1351717) (lf 1351717)) (node (lf 130305886822541) (lf 7084369466302363254814) (lf 130305886822541) (lf 130305886822541)) (node (lf 68726792478797) (lf 1099000913752653832) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 900803497552822404) (lf 3506553) (lf 1071986464424575084) (lf 900803497552822404)) (node (lf 130304007577765) (lf 9372080975723843518480) (lf 130304007577765) (lf 130304007577765)) (node (lf 103367511432038938879508502) (lf 1080980466318344232) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1990771) (lf 116011631378500) (lf 1990771) (lf 1990771))) (node (node (lf 26939175837705) (lf 100066497314844) (lf 8781695110963702595632) (lf 26939175837705)) (node (lf 12819292311) (lf 9371810764144247308312) (lf 12819292311) (lf 12819292311)) (node (lf 6241820749) (lf 138550679928886) (lf 6241820749) (lf 6241820749)) (node (lf 2056315) (lf 14966833214) (lf 2056315) (lf 2056315))) (node (node (lf 10330573011789929414664) (lf 14227767331) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1613893) (lf 1008906378532012060) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 9372080996614564446262) (lf 15638241477) (lf 15638241477)) (node (lf 3178773) (lf 96766150443016) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483200005) (lf 3539285) (lf 8560145015501272629268) (lf 2483200005)) (node (lf 1035927981061849222) (lf 1134986279256293392) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15101190345) (lf 9371900839435329765406) (lf 15101190345) (lf 15101190345)) (node (lf 139104127590605) (lf 1071972719187050508) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7453250302387237781643) (lf 3539327) (lf 6567833613938326896676) (lf 7453250302387237781643)) (node (lf 62125695639569) (lf 86871619387416) (lf 62125695639569) (lf 62125695639569)) (node (lf 1777753) (lf 123156845821996) (lf 1777753) (lf 1777753)) (node (lf 13724936103172250566740) (lf 950367284521107492) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 97317584773261) (lf 107212987236382) (lf 134156391448686) (lf 97317584773261)) (node (lf 12819194011) (lf 9371954879332323426328) (lf 12819194011) (lf 12819194011)) (node (lf 778271) (lf 17047289982) (lf 778271) (lf 778271)) (node (lf 2072701) (lf 15571083368) (lf 2072701) (lf 2072701))) (node (node (lf 1946378259) (lf 16912449603) (lf 1946378259) (lf 1946378259)) (node (lf 6912860231) (lf 954875276826345500) (lf 6912860231) (lf 6912860231)) (node (lf 16040927463) (lf 9298167925027583557696) (lf 16040927463) (lf 16040927463)) (node (lf 3473695) (lf 81373255860236) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2617319431) (lf 3195235) (lf 11007164452) (lf 2617319431)) (node (lf 10994736873683535806474) (lf 6715389541134645952528) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1080987069697327304) (lf 15033172008) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 13503584176538450182222) (lf 950367283044712462) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 112711552835717) (lf 1134986279256350736) (lf 130852890460196) (lf 112711552835717)) (node (lf 1080969475564863632) (lf 1134990677302902808) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 16711884953) (lf 1080973873275338796) (lf 16711884953) (lf 16711884953)) (node (lf 2023543) (lf 1071979318001647654) (lf 2023543) (lf 2023543))) (node (node (lf 15944596496389) (lf 548904) (lf 15944596496389) (lf 15944596496389)) (node (lf 1564735) (lf 1134993975837704220) (lf 1564735) (lf 1564735)) (node (lf 942181) (lf 138552693194836) (lf 942181) (lf 942181)) (node (lf 14093884494345342271550) (lf 720654014831771656) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 10551960982613777367054) (lf 109964250579008) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 15638012041) (lf 1144052852273938460) (lf 15638012041) (lf 15638012041)) (node (lf 136905372803303) (lf 9371954912317672259668) (lf 136905372803303) (lf 136905372803303)) (node (lf 3195179) (lf 8781388846397831544844) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1122313) (lf 3441009) (lf 855780696961564720) (lf 1122313)) (node (lf 26941055082509) (lf 7084369458605781860368) (lf 26941055082509) (lf 26941055082509)) (node (lf 102762974726248130400632852) (lf 1008911876090232872) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129722695729) (lf 1004410478975811604) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 9961593089371192508422) (lf 1080947480969371672) (lf 8707664936990316838954) (lf 9961593089371192508422)) (node (lf 16443138197) (lf 113259898847256) (lf 16443138197) (lf 16443138197)) (node (lf 2056413) (lf 9298167914032467279916) (lf 2056413) (lf 2056413)) (node (lf 9372063017957968363702) (lf 1098994319367241776) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1677910023) (lf 1008913530458210348) (lf 1677910023) (lf 1677910023)) (node (lf 1144019871287656606) (lf 954857684640038940) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1925283) (lf 9150449851752004452406) (lf 1925283) (lf 1925283)) (node (lf 3547567) (lf 6125057697579801018376) (lf 3547567) (lf 3547567))) (node (node (lf 123708011454617) (lf 954875284275494988) (lf 123708011454617) (lf 123708011454617)) (node (lf 59928551661581) (lf 8264916051025648255006) (lf 59928551661581) (lf 59928551661581)) (node (lf 8255299691) (lf 950350789967396872) (lf 8255299691) (lf 8255299691)) (node (lf 3506487) (lf 8707745985290935238668) (lf 3506487) (lf 3506487)))))) (node (node (node (node (node (lf 90119) (lf 3244351) (lf 130851279847436) (lf 90119)) (node (lf 1008911880453079184) (lf 1008922877850550356) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 100344827939107644646129676) (lf 100066161770526) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906726091) (lf 950357387037261832) (lf 15906726091) (lf 15906726091))) (node (node (lf 9740061028098481635332) (lf 3178869) (lf 1098975076840013872) (lf 9740061028098481635332)) (node (lf 3020201997) (lf 7527136352371890192400) (lf 3020201997) (lf 3020201997)) (node (lf 9003002018649834406036) (lf 113263120072744) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192107241) (lf 1071972719723921428) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 113810124955783) (lf 1144021517937393688) (lf 129753781469226) (lf 113810124955783)) (node (lf 134152365310100) (lf 138548666662936) (lf 134152365310100) (lf 134152365310100)) (node (lf 2056403) (lf 9298276000423524368428) (lf 2056403) (lf 2056403)) (node (lf 1693419988264583256) (lf 1004410480989077554) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10671562903) (lf 12214362166) (lf 10671562903) (lf 10671562903)) (node (lf 12953575585) (lf 13825064988) (lf 12953575585) (lf 12953575585)) (node (lf 7852597349) (lf 1135017069474971702) (lf 7852597349) (lf 7852597349)) (node (lf 3178765) (lf 8560027915313891016712) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335443) (lf 3342663) (lf 747685509006147604) (lf 1335443)) (node (lf 10773348923200854310916) (lf 6346364587667236257808) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12322920488879339945998) (lf 9371765731446508404766) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 110016824881924623630630956) (lf 1004384090159480844) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 2885787659) (lf 3375485) (lf 16375873652) (lf 2885787659)) (node (lf 1062946280693907596) (lf 864774695634042904) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1777815) (lf 1117024657037197352) (lf 1777815) (lf 1777815)) (node (lf 9224480056519836713138) (lf 130856850292846) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 79724190736521) (lf 113254932439068) (lf 134152230699056) (lf 79724190736521)) (node (lf 1581239) (lf 1144024266716463128) (lf 1581239) (lf 1581239)) (node (lf 8389369885) (lf 116561118134336) (lf 8389369885) (lf 8389369885)) (node (lf 8523833451) (lf 1098994320709419076) (lf 8523833451) (lf 8523833451))) (node (node (lf 10268893333) (lf 15033172035) (lf 10268893333) (lf 10268893333)) (node (lf 117111747322053) (lf 954868679756480540) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443547845) (lf 1135017070146060352) (lf 16443547845) (lf 16443547845)) (node (lf 3424537) (lf 127552476479496) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11074084997) (lf 3391835) (lf 129752305074196) (lf 11074084997)) (node (lf 57727649128487) (lf 8264852992934283558928) (lf 57727649128487) (lf 57727649128487)) (node (lf 16174932113) (lf 9372026940224896368670) (lf 16174932113) (lf 16174932113)) (node (lf 9298240007368016167084) (lf 14966423564) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 42333143965709) (lf 107212047712272) (lf 96768029491236) (lf 42333143965709)) (node (lf 11216124835161333628944) (lf 8855148807692109463576) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 6510288921) (lf 900819992575393836) (lf 6510288921) (lf 6510288921)) (node (lf 139104933028069) (lf 1098994318561935396) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11879587985) (lf 10603749406) (lf 11879587985) (lf 11879587985)) (node (lf 137451705548954) (lf 9372062965723380514840) (lf 137451705548954) (lf 137451705548954)) (node (lf 1843297) (lf 138552156323916) (lf 1843297) (lf 1843297)) (node (lf 139104664527069) (lf 15839420524) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10671579275) (lf 109964250497078) (lf 10671579275) (lf 10671579275)) (node (lf 13490512007) (lf 1117005965339246620) (lf 13490512007) (lf 13490512007)) (node (lf 16040911015) (lf 1080980472224153684) (lf 16040911015) (lf 16040911015)) (node (lf 3227941) (lf 882793497290637324) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4765048839) (lf 3211625) (lf 1062940782262845478) (lf 4765048839)) (node (lf 26941055131685) (lf 9371720687753653223440) (lf 26941055131685) (lf 26941055131685)) (node (lf 1080987069563076752) (lf 864791188308672552) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 140203773452495) (lf 1098994317085540366) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 918828891447050372) (lf 107212584583192) (lf 96768163708966) (lf 918828891447050372)) (node (lf 1378164161560985618) (lf 7527046284777389129752) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 778315) (lf 9150503889449974857772) (lf 778315) (lf 778315)) (node (lf 8523800679) (lf 1004410480452206634) (lf 8523800679) (lf 8523800679))) (node (node (lf 10182981046450943836164) (lf 123158389325864) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1432179870104207390) (lf 13422100508) (lf 1432179870104207390) (lf 1432179870104207390)) (node (lf 1892581) (lf 139653010145376) (lf 1892581) (lf 1892581)) (node (lf 1148553160883421374) (lf 6124985639985762959368) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 8191210140627843104910) (lf 1080971125838446656) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 7181279307) (lf 954849988058611742) (lf 7181279307) (lf 7181279307)) (node (lf 136904835899593) (lf 9372081028500401651824) (lf 136904835899593) (lf 136904835899593)) (node (lf 3211569) (lf 8707628891700623392780) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1106053) (lf 3408193) (lf 1071944681774759950) (lf 1106053)) (node (lf 319523) (lf 1144030866671910996) (lf 319523) (lf 319523)) (node (lf 130305886871749) (lf 113260301500446) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943787) (lf 1044951121154342920) (lf 16040943787) (lf 16040943787))) (node (node (lf 84122371432581) (lf 3309941) (lf 12751994942) (lf 84122371432581)) (node (lf 97318390292645) (lf 9371810759746200797200) (lf 97318390292645) (lf 97318390292645)) (node (lf 974937) (lf 138551887888424) (lf 974937) (lf 974937)) (node (lf 132507192074417) (lf 116009483894820) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 927828394321764490) (lf 4496621596) (lf 97868346441776) (lf 927828394321764490)) (node (lf 11437260579116744491030) (lf 8264961083723387158552) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 2056347) (lf 13423263798) (lf 2056347) (lf 2056347)) (node (lf 136905775554793) (lf 1098994319501459506) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12282159251) (lf 12885450816) (lf 12282159251) (lf 12282159251)) (node (lf 1597507) (lf 16643981340) (lf 1597507) (lf 1597507)) (node (lf 7315693637) (lf 9298113876334496874550) (lf 7315693637) (lf 7315693637)) (node (lf 3293453) (lf 6494001586253917896712) (lf 3293453) (lf 3293453)))) (node (node (node (lf 872488965) (lf 3359055) (lf 1071944682177413140) (lf 872488965)) (node (lf 10846928731713944436742) (lf 8855121781696298680336) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 16040714383) (lf 1080973872335814686) (lf 16040714383) (lf 16040714383)) (node (lf 139104127639757) (lf 950356287794053132) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10403029131) (lf 3506557) (lf 8707610890496253411364) (lf 10403029131)) (node (lf 35737416605737) (lf 1008889885857382424) (lf 35737416605737) (lf 35737416605737)) (node (lf 1827015) (lf 1144052852273938472) (lf 1827015) (lf 1827015)) (node (lf 68727329415253) (lf 950350791846445092) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 88520417992841) (lf 123158389325852) (lf 127556100358206) (lf 88520417992841)) (node (lf 16711688375) (lf 8265096191712208519192) (lf 16711688375) (lf 16711688375)) (node (lf 14832804045) (lf 138551351017536) (lf 14832804045) (lf 14832804045)) (node (lf 16980599019) (lf 1062977069569114216) (lf 16980599019) (lf 16980599019))) (node (node (lf 88520954912905) (lf 16107724912) (lf 88520954912905) (lf 88520954912905)) (node (lf 117111747289221) (lf 112163608428572) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892455) (lf 9298077853035035983936) (lf 1892455) (lf 1892455)) (node (lf 3375389) (lf 6051171644292049518604) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221601413) (lf 3408225) (lf 765702107344224292) (lf 13221601413)) (node (lf 57727112224777) (lf 9371657637358869921808) (lf 57727112224777) (lf 57727112224777)) (node (lf 16175079629) (lf 11543085096) (lf 16175079629) (lf 16175079629)) (node (lf 9298240007367613317292) (lf 1004392886386851854) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 80999653353768227677749252) (lf 13087408144) (lf 8560145024297365651492) (lf 80999653353768227677749252)) (node (lf 132503030833297) (lf 10200875032) (lf 132503030833297) (lf 132503030833297)) (node (lf 16711885013) (lf 8264961094718503436332) (lf 16711885013) (lf 16711885013)) (node (lf 16712114405) (lf 950357389050527782) (lf 16712114405) (lf 16712114405))) (node (node (lf 3422773267) (lf 954870333990141982) (lf 3422773267) (lf 3422773267)) (node (lf 8389140525) (lf 819741997224149020) (lf 8389140525) (lf 8389140525)) (node (lf 193520556818524) (lf 131955220676686) (lf 193520556818524) (lf 193520556818524)) (node (lf 139105000063196) (lf 16376291444) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 1946378261) (lf 1080971125167358006) (lf 1946378261) (lf 1946378261)) (node (lf 13490512009) (lf 1144030862041055260) (lf 13490512009) (lf 13490512009)) (node (lf 1908841) (lf 1144046260170244208) (lf 1908841) (lf 1908841)) (node (lf 3162407) (lf 10738565132) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355786375) (lf 3195245) (lf 801734202898137130) (lf 13355786375)) (node (lf 3020251173) (lf 112159850332176) (lf 3020251173) (lf 3020251173)) (node (lf 1728707) (lf 1008906378532012072) (lf 1728707) (lf 1728707)) (node (lf 1144046262788374734) (lf 122606285127700) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 43431850270731) (lf 13087473688) (lf 127554489745446) (lf 43431850270731)) (node (lf 1466515) (lf 9150359763266782461976) (lf 1466515) (lf 1466515)) (node (lf 1007691) (lf 9371873825534146887724) (lf 1007691) (lf 1007691)) (node (lf 16712130791) (lf 14161362986) (lf 16712130791) (lf 16712130791))) (node (node (lf 10268876933) (lf 138546787147816) (lf 10268876933) (lf 10268876933)) (node (lf 106115691372703) (lf 131948911853596) (lf 106115691372703) (lf 106115691372703)) (node (lf 1876131) (lf 138555109113976) (lf 1876131) (lf 1876131)) (node (lf 3252619) (lf 747685508200841224) (lf 3252619) (lf 3252619))) (node (node (lf 106113677910169) (lf 112163609403468) (lf 106113677910169) (lf 106113677910169)) (node (lf 15772262603) (lf 1134993975837786142) (lf 15772262603) (lf 15772262603)) (node (lf 1080992019110461640) (lf 950337595827666952) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3195187) (lf 8707655913298387664908) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1597573) (lf 3522881) (lf 8781388847497343172622) (lf 1597573)) (node (lf 1368227) (lf 1144037463741677664) (lf 1368227) (lf 1368227)) (node (lf 14832738445) (lf 136350046027806) (lf 14832738445) (lf 14832738445)) (node (lf 1941613) (lf 1071972718918615048) (lf 1941613) (lf 1941613))) (node (node (lf 684626317392527492) (lf 3424633) (lf 1071984265401319528) (lf 684626317392527492)) (node (lf 130303739125925) (lf 9371864802941729341456) (lf 130303739125925) (lf 130303739125925)) (node (lf 974919) (lf 1144026463994478632) (lf 974919) (lf 974919)) (node (lf 16175177905) (lf 122607358967856) (lf 16175177905) (lf 16175177905))) (node (node (lf 9346855575561) (lf 1335324) (lf 8707746005082144538672) (lf 9346855575561)) (node (lf 11437512784544503480342) (lf 900825488791437336) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6510321741) (lf 123157516910646) (lf 6510321741) (lf 6510321741)) (node (lf 16712114393) (lf 1044957721847988286) (lf 16712114393) (lf 16712114393))) (node (node (lf 6715326495144419672198) (lf 1638595) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1614019) (lf 109963377033244) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 9371954895824997842998) (lf 6778560549) (lf 6778560549)) (node (lf 3490065) (lf 91268592222216) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1409392645) (lf 3391829) (lf 93468420816916) (lf 1409392645)) (node (lf 126456052375714) (lf 9663905808) (lf 126456052375714) (lf 126456052375714)) (node (lf 15101190349) (lf 8855392005370522796062) (lf 15101190349) (lf 15101190349)) (node (lf 139104396091597) (lf 1004410478438940684) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 13624270987) (lf 3441023) (lf 8560054952304818077732) (lf 13624270987)) (node (lf 62126769446957) (lf 1143997876691763224) (lf 62126769446957) (lf 62126769446957)) (node (lf 1630359) (lf 112161729380396) (lf 1630359) (lf 1630359)) (node (lf 68727329300565) (lf 950357388916310052) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 11879456911) (lf 138551552344092) (lf 134155988795496) (lf 11879456911)) (node (lf 2039961) (lf 8855446045267516456984) (lf 2039961) (lf 2039961)) (node (lf 794719) (lf 16107765872) (lf 794719) (lf 794719)) (node (lf 2089211) (lf 1099005866588143720) (lf 2089211) (lf 2089211))) (node (node (lf 7969714099905612644488) (lf 16644595832) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8412634141899923931268) (lf 136352864600092) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449927751) (lf 8855392024062220468288) (lf 7449927751) (lf 7449927751)) (node (lf 3359007) (lf 6051198665889813790732) (lf 3359007) (lf 3359007)))) (node (node (node (lf 7231862348606289805445) (lf 3514795) (lf 1062939682751217700) (lf 7231862348606289805445)) (node (lf 1342096881098178570) (lf 1116971880478474256) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 15101141137) (lf 13690830888) (lf 15101141137) (lf 15101141137)) (node (lf 69826572574799) (lf 950357387439915022) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 112711552835723) (lf 918841536031588368) (lf 8707908128071660404772) (lf 112711552835723)) (node (lf 131953275011216) (lf 1008889885857480728) (lf 131953275011216) (lf 131953275011216)) (node (lf 15101272217) (lf 9371765739143089799212) (lf 15101272217) (lf 15101272217)) (node (lf 16980549845) (lf 1044951123167608870) (lf 16980549845) (lf 16980549845))) (node (node (lf 1220629) (lf 1144021518340046878) (lf 1220629) (lf 1220629)) (node (lf 173731159212076) (lf 1008893184392282140) (lf 173731159212076) (lf 173731159212076)) (node (lf 1013431976714764448) (lf 123159530176596) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 14093884496544902529118) (lf 6493884492663606050824) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10551960965571011592206) (lf 1135014320695902262) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 128106595131529) (lf 1135039055815114780) (lf 128106595131529) (lf 128106595131529)) (node (lf 66528037642281) (lf 9371900865823608832078) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326247) (lf 7231862344203410636812) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11208417415) (lf 3260783) (lf 1098971778305130538) (lf 11208417415)) (node (lf 7315234859) (lf 136349106503696) (lf 7315234859) (lf 7315234859)) (node (lf 64327135043605) (lf 109964048203816) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946281) (lf 950356288330924052) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 43432789794827) (lf 918841536568459288) (lf 8560081977201117233194) (lf 43432789794827)) (node (lf 2007219) (lf 105563317338136) (lf 2007219) (lf 2007219)) (node (lf 1827037) (lf 9371900847131911159852) (lf 1827037) (lf 1827037)) (node (lf 17114783975) (lf 1044957720908464176) (lf 17114783975) (lf 17114783975))) (node (node (lf 954846693886673028) (lf 13087637548) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 17114325175) (lf 11543085084) (lf 17114325175) (lf 17114325175)) (node (lf 1892515) (lf 7527136373262611120182) (lf 1892515) (lf 1892515)) (node (lf 3318163) (lf 1062937482117349384) (lf 3318163) (lf 3318163))) (node (node (lf 123708011454623) (lf 138551888207996) (lf 123708011454623) (lf 123708011454623)) (node (lf 59928551710789) (lf 900814494077648926) (lf 59928551710789) (lf 59928551710789)) (node (lf 1925227) (lf 116009215262728) (lf 1925227) (lf 1925227)) (node (lf 3326259) (lf 8560145011103226118156) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1597575) (lf 3260741) (lf 9003083042754686468110) (lf 1597575)) (node (lf 10773096719422698307588) (lf 1144046259834699888) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 8707854107422429315212) (lf 7822239229252087496734) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727060930637) (lf 14161084424) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 900803498022609030) (lf 3539321) (lf 1099008062188847212) (lf 900803498022609030)) (node (lf 130304007577741) (lf 711652306021744664) (lf 130304007577741) (lf 130304007577741)) (node (lf 1777875) (lf 1117009263874179112) (lf 1777875) (lf 1777875)) (node (lf 7852679219) (lf 122608701145156) (lf 7852679219) (lf 7852679219))) (node (node (lf 1224988445433233416) (lf 107214597963804) (lf 127555160834096) (lf 1224988445433233416)) (node (lf 16577454263) (lf 954873082366558232) (lf 16577454263) (lf 16577454263)) (node (lf 8389369941) (lf 139650191573046) (lf 8389369941) (lf 8389369941)) (node (lf 8523849851) (lf 1044951125180874820) (lf 8523849851) (lf 8523849851))) (node (node (lf 1261056275853262868) (lf 14227767363) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 55531042086981) (lf 1116992771199516700) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638241445) (lf 918844288031883328) (lf 15638241445) (lf 15638241445)) (node (lf 3277077) (lf 8560090965708674318344) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630683653) (lf 3359063) (lf 104463537258516) (lf 4630683653)) (node (lf 26940786663461) (lf 711647908646338576) (lf 26940786663461) (lf 26940786663461)) (node (lf 16174932169) (lf 8855446048566051340318) (lf 16174932169) (lf 16174932169)) (node (lf 139104127590573) (lf 1071979316256817164) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1155085) (lf 1597475) (lf 7010555471708161441828) (lf 1155085)) (node (lf 62126769446929) (lf 6715326495137909162008) (lf 62126769446929) (lf 62126769446929)) (node (lf 6510288981) (lf 131952938975276) (lf 6510288981) (lf 6510288981)) (node (lf 139104933028083) (lf 1044951123033391140) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10805715085) (lf 774706000279396382) (lf 10805715085) (lf 10805715085)) (node (lf 16845889707) (lf 9150666008041444212760) (lf 16845889707) (lf 16845889707)) (node (lf 1843423) (lf 116561923440716) (lf 1843423) (lf 1843423)) (node (lf 8389615733) (lf 1071986467847127148) (lf 8389615733) (lf 8389615733))) (node (node (lf 1946378251) (lf 16913031292) (lf 1946378251) (lf 1946378251)) (node (lf 5302181895) (lf 1008918473160097820) (lf 5302181895) (lf 5302181895)) (node (lf 16577798375) (lf 9298239982621621616704) (lf 16577798375) (lf 16577798375)) (node (lf 3490079) (lf 738678309214519308) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4764803079) (lf 3228003) (lf 765703206855852070) (lf 4764803079)) (node (lf 11611234443) (lf 8264916043329066860560) (lf 11611234443) (lf 11611234443)) (node (lf 1008919579920498832) (lf 16107044904) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 140203907735787) (lf 1004410478573158414) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 774698310208405636) (lf 1134986279256612880) (lf 134151425392676) (lf 774698310208405636)) (node (lf 1466419) (lf 1143997876691861528) (lf 1466419) (lf 1466419)) (node (lf 761939) (lf 1117002670294368300) (lf 761939) (lf 761939)) (node (lf 8523817079) (lf 1098994318696153126) (lf 8523817079) (lf 8523817079))) (node (node (lf 46731190542357) (lf 1597480) (lf 46731190542357) (lf 46731190542357)) (node (lf 35738356211743) (lf 1144001175226662940) (lf 35738356211743) (lf 35738356211743)) (node (lf 876647) (lf 139652204838996) (lf 876647) (lf 876647)) (node (lf 115457101795695841518534718) (lf 6051171642093026263048) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 105014166282391) (lf 918841539252813888) (lf 105014166282391) (lf 105014166282391)) (node (lf 128107668906121) (lf 10603528222) (lf 128107668906121) (lf 128107668906121)) (node (lf 132506789404873) (lf 9372026969911710318676) (lf 132506789404873) (lf 132506789404873)) (node (lf 3244331) (lf 9002749775282748817420) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13745036271623) (lf 3457393) (lf 882802294725836848) (lf 13745036271623)) (node (lf 59926672416805) (lf 900819990696345616) (lf 59926672416805) (lf 59926672416805)) (node (lf 134704738771141) (lf 1080969471201902632) (lf 134704738771141) (lf 134704738771141)) (node (lf 1657386792662171752) (lf 1044951121959649300) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 87420906365067) (lf 1080971123154092056) (lf 8560172049193664806954) (lf 87420906365067)) (node (lf 1351829) (lf 116558433779736) (lf 1351829) (lf 1351829)) (node (lf 1810587) (lf 9371954890327439704108) (lf 1810587) (lf 1810587)) (node (lf 2039929) (lf 14161412144) (lf 2039929) (lf 2039929))) (node (node (lf 3691192343) (lf 1116987273641295907) (lf 3691192343) (lf 3691192343)) (node (lf 1581121) (lf 12214255644) (lf 1581121) (lf 1581121)) (node (lf 1990851) (lf 9298023804341949300790) (lf 1990851) (lf 1990851)) (node (lf 3178761) (lf 6272631650169745866760) (lf 3178761) (lf 3178761))) (node (node (lf 123708011454609) (lf 1008918479804039244) (lf 123708011454609) (lf 123708011454609)) (node (lf 12249124504285601153092) (lf 8855211861385427648542) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7449960523) (lf 1004393985495842824) (lf 7449960523) (lf 7449960523)) (node (lf 3178813) (lf 107761535320076) (lf 3178813) (lf 3178813)))))) (node (node (node (node (node (lf 155659) (lf 3277119) (lf 134149814779916) (lf 155659)) (node (lf 8265006124671624741008) (lf 1080980471888609364) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12249124504285601103884) (lf 105563719991326) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 15906726059) (lf 950363984107126792) (lf 15906726059) (lf 15906726059))) (node (node (lf 84122371432583) (lf 3195253) (lf 11812470832) (lf 84122371432583)) (node (lf 7315234853) (lf 7600923328666862616592) (lf 7315234853) (lf 7315234853)) (node (lf 9002984002601856041108) (lf 116561655005224) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16175194349) (lf 1098994317488193556) (lf 16175194349) (lf 16175194349))) (node (node (lf 711647915559436422) (lf 86863767650332) (lf 130853293113386) (lf 711647915559436422)) (node (lf 1499191) (lf 139648178307096) (lf 1499191) (lf 1499191)) (node (lf 1728667) (lf 9372062976718496792620) (lf 1728667) (lf 1728667)) (node (lf 13872496543863466164312) (lf 1044951123972915250) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10268893319) (lf 13087719478) (lf 10268893319) (lf 10268893319)) (node (lf 106115691323553) (lf 14227767324) (lf 106115691323553) (lf 106115691323553)) (node (lf 7047258181) (lf 1144024268729729078) (lf 7047258181) (lf 7047258181)) (node (lf 3195149) (lf 8707601867903835865096) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597587) (lf 3375437) (lf 765699907515662356) (lf 1597587)) (node (lf 11611185285) (lf 83572547584016) (lf 11611185285) (lf 11611185285)) (node (lf 12322920488879339913230) (lf 900825489194090526) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 110016382146554406048989228) (lf 116009215295500) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 2885804043) (lf 3391869) (lf 6494001601647080685604) (lf 2885804043)) (node (lf 1062944631225090188) (lf 109961363554328) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1728711) (lf 1135039055815114792) (lf 1728711) (lf 1728711)) (node (lf 2007157) (lf 1310803) (lf 2007157) (lf 2007157))) (node (node (lf 88520417992845) (lf 116559171977244) (lf 8707746006181656166450) (lf 88520417992845)) (node (lf 1499289) (lf 8855355973274968883224) (lf 1499289) (lf 1499289)) (node (lf 15101305045) (lf 123158187999296) (lf 15101305045) (lf 15101305045)) (node (lf 13946306041455445950570) (lf 1099000917779185732) (lf 13946306041455445950570) (lf 13946306041455445950570))) (node (node (lf 88520954929289) (lf 15033983072) (lf 88520954929289) (lf 88520954929289)) (node (lf 125908377215173) (lf 1008911876090232860) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443547813) (lf 1144024269400817728) (lf 16443547813) (lf 16443547813)) (node (lf 3473689) (lf 129751499767816) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13221568645) (lf 3440987) (lf 130851816718356) (lf 13221568645)) (node (lf 57727112241161) (lf 8855148803294062952464) (lf 57727112241161) (lf 57727112241161)) (node (lf 15101173961) (lf 9298275992726942973982) (lf 15101173961) (lf 15101173961)) (node (lf 8855504637150434525356) (lf 950340894765252622) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 42334217707533) (lf 9663963152) (lf 8560090981101837107236) (lf 42334217707533)) (node (lf 91882494649641645356941328) (lf 9150296712871999160344) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 8120901657) (lf 7527091331768779194412) (lf 8120901657) (lf 8120901657)) (node (lf 139104933028053) (lf 14161313828) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 6493974569610265067656) (lf 13087522846) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 137450900242586) (lf 9372080980121890029592) (lf 137450900242586) (lf 137450900242586)) (node (lf 1585320401457348696) (lf 139651667968076) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1139548161054703836) (lf 15839518828) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1302683) (lf 918841538581725238) (lf 1302683) (lf 1302683)) (node (lf 8486430125394151096454) (lf 1080980466318344220) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577781927) (lf 1135023667752697940) (lf 16577781927) (lf 16577781927)) (node (lf 3260709) (lf 1044923083876270092) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9597689991) (lf 3309929) (lf 1098969579281874982) (lf 9597689991)) (node (lf 3288703019) (lf 100065222246416) (lf 3288703019) (lf 3288703019)) (node (lf 696403) (lf 109963377033256) (lf 696403) (lf 696403)) (node (lf 9372026984762366017742) (lf 14161133582) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 918828891648401540) (lf 774702701744513048) (lf 8560090982201348735014) (lf 918828891648401540)) (node (lf 1499315) (lf 7822194189957278826520) (lf 1499315) (lf 1499315)) (node (lf 680011) (lf 9298077842039919706156) (lf 680011) (lf 680011)) (node (lf 8523800631) (lf 1044957720505810986) (lf 8523800631) (lf 8523800631))) (node (node (lf 10268876947) (lf 131954482479144) (lf 10268876947) (lf 10268876947)) (node (lf 12953575607) (lf 112155286634524) (lf 12953575607) (lf 12953575607)) (node (lf 1925349) (lf 136355548954736) (lf 1925349) (lf 1925349)) (node (lf 9408965512754617893054) (lf 6493920521460625080328) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8191210140627843072142) (lf 1135012670153392192) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 5167996939) (lf 1008893184392364062) (lf 5167996939) (lf 5167996939)) (node (lf 136905372803273) (lf 9372081032898448162936) (lf 136905372803273) (lf 136905372803273)) (node (lf 3244337) (lf 93467883945996) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1138821) (lf 3440961) (lf 1098966279539032078) (lf 1138821)) (node (lf 352291) (lf 1080987068958376032) (lf 352291) (lf 352291)) (node (lf 14832738501) (lf 116558836432926) (lf 14832738501) (lf 14832738501)) (node (lf 16846250155) (lf 1044957718224109576) (lf 16846250155) (lf 16846250155))) (node (node (lf 110510650499205) (lf 3252619) (lf 1098986071956291652) (lf 110510650499205)) (node (lf 97318390292621) (lf 954873081829687312) (lf 97318390292621) (lf 97318390292621)) (node (lf 729111) (lf 139651399532584) (lf 729111) (lf 729111)) (node (lf 16175194289) (lf 122606553661476) (lf 16175194289) (lf 16175194289))) (node (node (lf 927828394321764486) (lf 13086556188) (lf 8560145030894435418160) (lf 927828394321764486)) (node (lf 11437512784544503578662) (lf 9150404799263056248856) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9224371956932425629850) (lf 112162400469046) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16712130805) (lf 14161428530) (lf 16712130805) (lf 16712130805))) (node (node (lf 10671546503) (lf 13087801408) (lf 10671546503) (lf 10671546503)) (node (lf 565315) (lf 16912449564) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 9371900852629469298742) (lf 7315693605) (lf 7315693605)) (node (lf 3162383) (lf 6567788562548890320904) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1409359877) (lf 3457359) (lf 1098966279941685268) (lf 1409359877)) (node (lf 10847144912192706764834) (lf 9150269686876188377104) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 131405532717199) (lf 1117002669354844190) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104127639725) (lf 1004399483322499084) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11476770955) (lf 3359103) (lf 91270471270436) (lf 11476770955)) (node (lf 26941055115281) (lf 1080947480969052184) (lf 26941055115281) (lf 26941055115281)) (node (lf 2023647) (lf 100067101294636) (lf 2023647) (lf 2023647)) (node (lf 68727597867109) (lf 1004393987374891044) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 9731956873) (lf 131954482479132) (lf 130855037943876) (lf 9731956873)) (node (lf 16711606425) (lf 8855392002071987912728) (lf 16711606425) (lf 16711606425)) (node (lf 16980353237) (lf 139650862661696) (lf 16980353237) (lf 16980353237)) (node (lf 2072827) (lf 1062977070374420584) (lf 2072827) (lf 2072827))) (node (node (lf 10805780629) (lf 16643981347) (lf 10805780629) (lf 10805780629)) (node (lf 125908377182341) (lf 113263120072732) (lf 125908377182341) (lf 125908377182341)) (node (lf 7449944167) (lf 7822347334334842257472) (lf 7449944167) (lf 7449944167)) (node (lf 3391773) (lf 6493893502061884063756) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11074183301) (lf 3440993) (lf 792723705108496420) (lf 11074183301)) (node (lf 57727649128457) (lf 9664004112) (lf 57727649128457) (lf 57727649128457)) (node (lf 15101173905) (lf 12214255656) (lf 15101173905) (lf 15101173905)) (node (lf 1957999) (lf 950350790370050062) (lf 1957999) (lf 1957999))) (node (node (lf 81000834017446539126980612) (lf 878301992559493136) (lf 8707718976887310499876) (lf 81000834017446539126980612)) (node (lf 132504104607889) (lf 819738698689347608) (lf 132504104607889) (lf 132504104607889)) (node (lf 14564368537) (lf 8855256905078282829868) (lf 14564368537) (lf 14564368537)) (node (lf 16712114389) (lf 1004407181648838694) (lf 16712114389) (lf 16712114389))) (node (node (lf 82814444134824463330082835) (lf 1080971123556745246) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8389140509) (lf 109961766223900) (lf 8389140509) (lf 8389140509)) (node (lf 193520556818520) (lf 136353267253326) (lf 193520556818520) (lf 193520556818520)) (node (lf 1139548161054703836) (lf 16376389748) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1946329101) (lf 1116992774085738550) (lf 1946329101) (lf 1946329101)) (node (lf 14564270277) (lf 1080987063388209180) (lf 14564270277) (lf 14564270277)) (node (lf 66528037642343) (lf 1144052857240010876) (lf 66528037642343) (lf 66528037642343)) (node (lf 3211559) (lf 6125057699778824273932) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10134610055) (lf 3244397) (lf 882798996190953514) (lf 10134610055)) (node (lf 24741897609229) (lf 116557896908816) (lf 24741897609229) (lf 24741897609229)) (node (lf 1990867) (lf 1116992771199516712) (lf 1990867) (lf 1990867)) (node (lf 1144046262788341966) (lf 950349691261059092) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 17043571204103) (lf 878301993096364056) (lf 129753513033766) (lf 17043571204103)) (node (lf 1990835) (lf 9297933715856727310360) (lf 1990835) (lf 1990835)) (node (lf 614427) (lf 8265096202707324796972) (lf 614427) (lf 614427)) (node (lf 16712130743) (lf 14966669354) (lf 16712130743) (lf 16712130743))) (node (node (lf 117108257235077) (lf 138551552344104) (lf 117108257235077) (lf 117108257235077)) (node (lf 140200686117047) (lf 136347495235612) (lf 140200686117047) (lf 140200686117047)) (node (lf 1925351) (lf 139654620758136) (lf 1925351) (lf 1925351)) (node (lf 3260675) (lf 765699906710355976) (lf 3260675) (lf 3260675))) (node (node (lf 123705863954585) (lf 116561655914580) (lf 123705863954585) (lf 123705863954585)) (node (lf 13758980235) (lf 1144001175226744862) (lf 13758980235) (lf 13758980235)) (node (lf 1117020816129425608) (lf 1004380791356112904) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3227955) (lf 8781442889593360089100) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 90169483231246) (lf 1138823)) (node (lf 1400995) (lf 1135039055815114787) (lf 1400995) (lf 1400995)) (node (lf 15906480269) (lf 138549069316126) (lf 15906480269) (lf 15906480269)) (node (lf 68727060930667) (lf 1071979315988381704) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 7379382255801213173892) (lf 3449251) (lf 1099005863165591656) (lf 7379382255801213173892)) (node (lf 130303739125901) (lf 9298167898639304491024) (lf 130303739125901) (lf 130303739125901)) (node (lf 581655) (lf 1135020364117164072) (lf 581655) (lf 581655)) (node (lf 16175145137) (lf 116010423418930) (lf 16175145137) (lf 16175145137))) (node (node (lf 26939175854093) (lf 548892) (lf 107763951239216) (lf 26939175854093)) (node (lf 12282388647) (lf 7527136356769936703512) (lf 12282388647) (lf 12282388647)) (node (lf 8389402717) (lf 131953610063926) (lf 8389402717) (lf 8389402717)) (node (lf 16712016089) (lf 1071979319612260414) (lf 16712016089) (lf 16712016089))) (node (node (lf 1253401) (lf 13691805772) (lf 1253401) (lf 1253401)) (node (lf 1630403) (lf 918834384642424860) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 9298239977124063477814) (lf 15906709733) (lf 15906709733)) (node (lf 3522833) (lf 6494019600652427411464) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2483134469) (lf 3424597) (lf 8707655917696434176020) (lf 2483134469)) (node (lf 126455045701766) (lf 819734300642738192) (lf 126455045701766) (lf 126455045701766)) (node (lf 16174932173) (lf 9150539910550412492830) (lf 16174932173) (lf 16174932173)) (node (lf 139104396091565) (lf 1044957718492545036) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 11476885643) (lf 3473791) (lf 8707628904894762926116) (lf 11476885643)) (node (lf 35737416572945) (lf 711652306692849688) (lf 35737416572945) (lf 35737416572945)) (node (lf 2023575) (lf 113261241024556) (lf 2023575) (lf 2023575)) (node (lf 13724936103172250681444) (lf 950363985986175012) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 88520417976457) (lf 139651063988252) (lf 130857722298476) (lf 88520417976457)) (node (lf 136352328237208) (lf 9150593950447406153752) (lf 136352328237208) (lf 136352328237208)) (node (lf 778319) (lf 16644636792) (lf 778319) (lf 778319)) (node (lf 2056435) (lf 1099005867393450088) (lf 2056435) (lf 2056435))) (node (node (lf 1269787) (lf 16912449571) (lf 1269787) (lf 1269787)) (node (lf 8412670170696942895236) (lf 138551887888412) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927719) (lf 9298113881832055013440) (lf 7449927719) (lf 7449927719)) (node (lf 3408159) (lf 6493920523659648335884) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1105927) (lf 3539297) (lf 1071946882005975076) (lf 1105927)) (node (lf 1342130966025822242) (lf 1143993478645350416) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 16174882961) (lf 13825065000) (lf 16174882961) (lf 16174882961)) (node (lf 69826438324303) (lf 950363984509779982) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 95117487743109) (lf 1008913528579162128) (lf 127554355527716) (lf 95117487743109)) (node (lf 1080969475564863632) (lf 1080947480969150488) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 16711885001) (lf 918844286689706028) (lf 16711885001) (lf 16711885001)) (node (lf 16443547861) (lf 1044957720237375526) (lf 16443547861) (lf 16443547861))) (node (node (lf 15944596496403) (lf 327715) (lf 15944596496403) (lf 15944596496403)) (node (lf 173731159048220) (lf 1080950779503951900) (lf 173731159048220) (lf 173731159048220)) (node (lf 843877) (lf 131955623329876) (lf 843877) (lf 843877)) (node (lf 14093884496544902398014) (lf 7231754255613330292744) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10551960982613777399830) (lf 1144021519950659638) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 15638143177) (lf 1144046255204073500) (lf 15638143177) (lf 15638143177)) (node (lf 108807751488355205487820840) (lf 9150593983432754987092) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3424553) (lf 8560027917512914272268) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13356032135) (lf 3285391) (lf 11409817642) (lf 13356032135)) (node (lf 59926403964941) (lf 138548129792016) (lf 59926403964941) (lf 59926403964941)) (node (lf 102762974726248130400632900) (lf 927847081589604392) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856946225) (lf 950357387842568212) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 43432789794823) (lf 954870333587488792) (lf 8707655929791062081578) (lf 43432789794823)) (node (lf 12013838485) (lf 13423018008) (lf 12013838485) (lf 12013838485)) (node (lf 1810643) (lf 8855446056262632734764) (lf 1810643) (lf 1810643)) (node (lf 17114783927) (lf 1062965522348212272) (lf 17114783927) (lf 17114783927))) (node (node (lf 1237015) (lf 918841537910636588) (lf 1237015) (lf 1237015)) (node (lf 17114325151) (lf 109962705862684) (lf 17114325151) (lf 17114325151)) (node (lf 1990891) (lf 7600923349557583544374) (lf 1990891) (lf 1990891)) (node (lf 3326211) (lf 1098966279136378888) (lf 3326211) (lf 3326211))) (node (node (lf 106113677861009) (lf 138551888470140) (lf 106113677861009) (lf 106113677861009)) (node (lf 42336231399437) (lf 7527046288075924013086) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449976939) (lf 950349690455752712) (lf 7449976939) (lf 7449976939)) (node (lf 3359031) (lf 104463000387596) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204363) (lf 3293509) (lf 130851414065166) (lf 1204363)) (node (lf 10773348923201055662114) (lf 1135043456478969976) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 61028197523471) (lf 8264961087021922041886) (lf 61028197523471) (lf 61028197523471)) (node (lf 68727060930605) (lf 14966390792) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 900803498022609028) (lf 3187075) (lf 15839002732) (lf 900803498022609028)) (node (lf 130303739076749) (lf 83565568294936) (lf 130303739076749) (lf 130303739076749)) (node (lf 1827033) (lf 1135023662652096552) (lf 1827033) (lf 1827033)) (node (lf 7986896947) (lf 127558315409512) (lf 7986896947) (lf 7986896947))) (node (node (lf 1225005488064806924) (lf 107215269134364) (lf 9003074054247129382960) (lf 1225005488064806924)) (node (lf 12282290327) (lf 1080973871933161496) (lf 12282290327) (lf 12282290327)) (node (lf 6241820701) (lf 13423345728) (lf 6241820701) (lf 6241820701)) (node (lf 8389615731) (lf 1062965523690389572) (lf 8389615731) (lf 8389615731))) (node (node (lf 1261056275853262856) (lf 14228676692) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 46734412128261) (lf 1135007169977434140) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443613413) (lf 954873085050912832) (lf 16443613413) (lf 16443613413)) (node (lf 3293461) (lf 8560145008904202862600) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4630814725) (lf 3408215) (lf 8707745989688981749780) (lf 4630814725)) (node (lf 22542605918217) (lf 6346391609265000529936) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893181585) (lf 9298167906335885885470) (lf 13893181585) (lf 13893181585)) (node (lf 130307497500845) (lf 1098994316951322636) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 42332338626571) (lf 107214597963811) (lf 8560081973902582349860) (lf 42332338626571)) (node (lf 11215908654132547092496) (lf 7084261376612771282968) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 8120901717) (lf 136350985551916) (lf 8120901717) (lf 8120901717)) (node (lf 16712114419) (lf 1044957720103157796) (lf 16712114419) (lf 16712114419))) (node (node (lf 11879456909) (lf 774706001822973982) (lf 11879456909) (lf 11879456909)) (node (lf 104465551409306) (lf 9298239960631389061144) (lf 104465551409306) (lf 104465551409306)) (node (lf 1827023) (lf 123158993305676) (lf 1827023) (lf 1827023)) (node (lf 8389566573) (lf 1071986468652433516) (lf 8389566573) (lf 8389566573))) (node (node (lf 2080595987) (lf 17047249022) (lf 2080595987) (lf 2080595987)) (node (lf 12027736546106338197510) (lf 1117004865827602460) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15638257863) (lf 9298276011418640646208) (lf 15638257863) (lf 15638257863)) (node (lf 3522847) (lf 747685508469276684) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2617368583) (lf 3260771) (lf 792724804620124198) (lf 2617368583)) (node (lf 15772000427) (lf 8855211853688846254096) (lf 15772000427) (lf 15772000427)) (node (lf 1080977173958426768) (lf 16643981352) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 140203907735783) (lf 1044957718626762766) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 918813498284261508) (lf 1135014318145765392) (lf 6494019617145101828134) (lf 918813498284261508)) (node (lf 1378131176212152338) (lf 94568200896536) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 761931) (lf 1135017068803883052) (lf 761931) (lf 761931)) (node (lf 8121147495) (lf 14161330214) (lf 8121147495) (lf 8121147495))) (node (node (lf 46730922074117) (lf 107214597963816) (lf 46730922074117) (lf 46730922074117)) (node (lf 69823350956087) (lf 327708) (lf 69823350956087) (lf 69823350956087)) (node (lf 942187) (lf 131956428636256) (lf 942187) (lf 942187)) (node (lf 1148555360443678942) (lf 6493893499862860808200) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 105014166282383) (lf 954870336271843392) (lf 105014166282383) (lf 105014166282383)) (node (lf 8560262138234951729288) (lf 819741997224230942) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136904835915977) (lf 9298240000213807661152) (lf 136904835915977) (lf 136904835915977)) (node (lf 3260715) (lf 90169349013516) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13745036271621) (lf 3482023) (lf 1044931881311469616) (lf 13745036271621)) (node (lf 3288702989) (lf 9297978747454954586128) (lf 3288702989) (lf 3288702989)) (node (lf 134704470204565) (lf 1135012667535654952) (lf 134704470204565) (lf 134704470204565)) (node (lf 1657386792662171696) (lf 1044957719029415956) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 87420906365063) (lf 1116999920173121560) (lf 8707746001783609655338) (lf 87420906365063)) (node (lf 2007205) (lf 123155503644696) (lf 2007205) (lf 2007205)) (node (lf 2056415) (lf 9150666019036560490540) (lf 2056415) (lf 2056415)) (node (lf 66528440393833) (lf 14966718512) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 3691241495) (lf 1116987273641484332) (lf 3691241495) (lf 3691241495)) (node (lf 4362592305) (lf 12885426204) (lf 4362592305) (lf 4362592305)) (node (lf 8929278100447367282850) (lf 9371810780636921724982) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211529) (lf 6493992579054663139336) (lf 3211529) (lf 3211529))) (node (node (lf 864779649745617040) (lf 1080976073842098252) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 12249052438445024641036) (lf 9150359766565317345310) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7449960491) (lf 1004396184519131144) (lf 7449960491) (lf 7449960491)) (node (lf 3244349) (lf 127552744914956) (lf 3244349) (lf 3244349)))))))
set_option maxRecDepth 524288 in
private def p32083 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5e4905515da2ba075a94cc6f724eb150493a529789f613f41a1529588ce4a4e358847aa41f150c907529186ea478a8fbc1d723ee0e02947c42d021920d623d8835107222a442a8893116622b438087550cea1d02946d16b1125021e046808700514a2e45887f6a513224c3825287a436224241ec8b1107a126a942c6f10dea15fa941c7fd06ad4a0690f8380a4ff13c49084485899e121293ec6a70e09205640b8814a4f722dc417c87f105d49e60ae86b1241549de30e80c5080549d63948760a4e71b548ea527182ba0672926c53b06c64932937c36b071549b626185190a9549ae3ab921d0a9546168c2834482970c3c18a814b05c949a62a183772295499e0b88484a4cb19b475252618a864982926c71d249a450a931c4af096e49861b4914aa3df11ac8f7525f8a5e121292ec519016148be4058813116221543da8853245e075a8ecc46b23b1496e058817910ae075c3dfc8170f7d4966286874a8ff3225c3fc52578a321314058819d24ab213c929c8970f49494630e9138a49f1bb4374857ea40f22c4903524da2b64842925c52b24931cbc3a552479016204c45888550f6a214c0eb84e30a9547d68fa88ae91131adc3ff888f111149162a0837103c614343b05225a44a1ed2921c42d0cd51cc639987310afd490623787310d491e7e235879ea47f150439a83770ecd48f6235852d090948ee235848489030e94240523988d6120291bc85510a5039e29886010d0a039a91ac7af0f45457e8af819ca467063c04fc3c50971027604e800d013d48c6295874aa38316ec2cb91c0a45f123c2a5522d8d7e1b342bf522b85ce0cfa914c2e70685489e32e865f0afd488e29c9222a44b22c442552078a72481a911c54b109622c4903c7b5115e481a910c1c501fa0782905c4c108ce482a90fc85310aa204a90ec84b243722c44575219822a074290bc72f242b14c431a874ca42714e4373835f0ead484629c86e706c61d5a907c3730322452a8ffc53d23fd229e45488a6a41b119c25e847b22da4512905c47b033a482641a88a90f45481e0eb84990ead48163da88b11096152a901c7350dd648062a0836b0ec147fe26991faa3fb16ec3af46c58d7a1b142bf47bd90aa1ef23d7c8a90f5d47ee2958554a3f3214c42a889aa3ef1ed48fac8b1101547ce3da88b10f5947c60c2914aa3df14bc2668484844300fc11051ed8a5a0e9424151eb898e067a8f4c0af0c991f3604187cd113e1df28f3c5c90b8e12e28f2c60d0cd1478e39a91e18dee1d8211cc2150b9208e28efc89b0f5321543d451dd8fd61f028dac5970bd51f6e2cc85ea81cf165c32340e381c6003c07347c5a36a1f12053c5ff014d15762e091a28aaf017c10587db0462155c2ae821f23a6029a3edc20b0f9a1f3c44f88a10f821f6c10f8559014d476e1738c4e900301bc25c425990ee2002053c0a704b147662938484a3af02cc13051d58a5e1d2a8e9c7d90f81207e424881ea3a30e0c16c51b18cea46c28e7c3c5005147361c784750745471e05391c6a397082c2c9821ea393028c08b80cca38f082c1328254a38b19cc32151c38ce617aa8e0c6850bd908e603b82388c17014430551bf83960724014478791421e1a3b4c769001546f60e78b74a377045c15f51b983920d0a8dbc5a30c8946d644787fea36719e42eb4887910e228443242c5a3360b121dcc39508360ee220cc4cb0909103620c840d0a1d1fae44f87ea8f57067c3bdc77b0f55223635c81650eea22328d8c5f70b5e46be31291a58ac621ac44f88588ea346943f547498e9213ec3a851ad872a0ee28d5c5bb0bd946a62dd85eaa34f2074445c8771115469644f87fca34701c411b51a18ac61f3c450885a8fa3227c3e6476d8eda1f423bcc5630ef2218a8cfc6430c0b180c302850ea33b0b048cdc7cd113e1f8a8ccc8a10fb5465e30382608fe3052416f47718ee21fc28cac1cf014a09cc1a982550fb21ff23c2c7d90f09464e1ca80530b520ed28c8c39500a616a41db479f899a121a3bac7750f3d1f6644f87d8a31f1f3c3f6c8a10fd91e36424878ca31b1e2440dc88f1035462e10980530b5208aa8c4c88f0f89461e2c7803b044921763b6885d0ac54616059864d8c1a0982324c6490ace19328c1c8b10f691d1e2d08746821f126c3dc8897108104360868017021d329e8c19134994b016c2d982309937329c65286b11935460e89c8675227546062e286010ce145fe36e87090be70e0444a8897101d17c62f985650be145f615e8b00a2f714f423584c909713e16122823d1f0945e629e84d30aa945de306866a8c1f183c1305175868e45ce39c87370afd45c68ac81e922df0714014460b872a11fc2d283b88c13182c304850ea2db21348b5c8a9106920de0e8883722d3225c3d851678a3207442a487af115221328b2c3e307fd458e1bb8d3a892712642498756a2c31cd43b1466f8e5e1d3a336c66f0ade19b28afc7b511621e828aec75722b71ef442a88b886831844287433f8682143419f51598316070c0f451578c5a455631d857ea2a70af48a8c0c5023d453e29d81b9228d4536317863d0afd452e0e381e2a293131c382514786ba450a8a2c535097a144c2a5514382fe075a8a0c535098a153a89fc5150a8f14d4058c4c50a8d02b605680b10a1d3d5e89f803700623d5a89fcfd5005a3e0a89ec04901bd) (ReplayFast.packedGroup 6 0x1c2444888af916214e44578756a44714f48fd47ef911e1fba8f0d1f90e11341e911848f091a45724b9c6e10e111e96267897288f3150c1bc91e085b7119c23c40e781ce14ac96392e119620b6c3d280e70a5614f40dc92e325724a4468352b9a5c2039c3d281d30a5632c416d81b925c64ae497484d10a7a0b4c97352e98a7a15540ff814508aa3374973c5f1189a33649488d02a5734ae462652e3989a074c1b092e705724ba48fb84d102f24b8c57652e9989a0ae429e855503fe051422a85f119b23372973ccff127e2baa970c2db0f4a039c295853d03a61cbc97284c925c21d2c35392e725234a4419b52e795e24a6c67a52e181ce1e940e9852b05b64b84972c53d0aaa11640ff52e181ce1324295845305b61e94658872f189a1d2c35392e125c724fc57152e195da4a6c67952c38a3e4b060ae920a85b7039c16d92a18a564b1a8fbc53b23ed1ed629d83811016203c45888970f6a22540eb8cdb89321c2266bc2b925850b6e65f80e709aa14f4295855503f2335c16d8c4d19624b0466d844701c64afc0e78ff299b7313496085f119b633662ea911c99af039c220844d01c6039c22987a51962074c6268a59056e336466b80f3018a0b440868faea53f175466d5271905a1e428eac5232541214e44a889710f5039e3d2872f10a632c494f80e715d205e497087b511621e8493884c119de1b1c8ea52e1837214ec8a781d7199a0d849678cfca4e349c40ce8cef02aa47be26691ee81cf4a7c42980e7097a131457392058a5e4b1a073c85306521e944298cb1253e1cbc36492e1240a4b8c8c280e706b6133496e8ae6a5c72bc466a835d25b948163d28cb1253e4b840dc88530a321b2429d92e301ce135c9028cc481cf1cbc37585410ebe1c6496380e70e914b8e0dc853b15e233540bc815d22be451a970c519037214ec1b0854b25ba212c57088b10f6a451a96fc2b907014a7e19a8852a40b48148a3485390a632ea49fc3610dba14ec0bc84c7127e4a7a3b9c00b10921dca429c853197d4b7628c81b924b714ec92d49738daa25ca96dc1cb0c9b085c32652d98b2e15fa968c17903391216235852f090948560e583ef0a1d214e65887a50a7649b442588b10f6a453c42988551136074c3978c4d242a4b4410192db0a824b72968c7a50a7649b442588b10f6a453c429885511363134261872f1d564b7496c92db25a24234962836109fa340c3a585d50d4e1c2a96ec4c32522333c15c85d50fee1c241ad86db0ec14b6e19392d98a7649b442588b10f6a453c6678cd505720d843fb52158f4a32c40e9921504060c9c29d926d109622c43da914f195d48563d2853b24da212c45887b51d56485419b929125a242341b08cc2a5af02040cf52d18a7649b442588b10f6a06e41ad81d702f22b7a90ac7a5229e1cbc968921501c63f3419392d2a5ab29940628ce8a5a7296c0628cc6a5a3115c1938cc4a28714ec1b19142a59f150494852bf835e40e23d2c7a5257e2fc2966c0c51f854af63848655257a226241cc85510714b2e2f89098a593038c0628ff28f2f205c3cb52bf8a564b1c95f482d916220b2963c72f0d921d2a95fd197038e4afc19b92c58e5e48a2961c5d522fd4b0615c82b714bd4afe8cb8373066d465e295853d03de13542aa41a1842e465a0ccc1a1091e06628f7c46b23dd152628c853507c645443c88793116221fc41688510846122c2a4448188d612028f6c46b23d94af6340887d90fe21f295ac6ed0bb61c621e3c4b90e32179c1e3486382fa495a3d2c8630f4a2fc292fc5d50e111fde29a92b48f4b32ec3978377038e0d0c10c893d068a1e943979185197d1e9616e925f0a6a49b442788970f4a214c42a889b109622c43fb8c4d098632bc56f86e125661c2292fc2190a82071c1bb818503d202cc130860d22c146162a086eb0ec11066235852f0daa106249ec6f7230a48fa431ccc310c624f45f851ef8d8e497a49ed1ef127a4aee39781c724514ae615c8cbc927b24f465d51efa3de32ea95bc80b0701499e2609270a3df0dcc49e497388d614bc933493d997e0cd4657853915be05f492b815502ba1b248f78cb890c7330c658886317e21cbc0e3834305ba0b9c49e835f195d24f662686fd127a0cda49fc8b1101622443d083810e12093c0cf493d8a861b7429c91f103d632ec261926d1096214c45888550fee204c44d83810e120adc122830f14b5218e431837317e1218e1ad8c4d0dba14e44b9893d127e2fec5f984c324da212c42988b110aa1fdc457881311361d5c1c087050e121c8c39285850ba209140a5c5630296218c40487f492e71bf40e3833706b614e4626897303d64ada4b9c1850a7231342a181e112e64ade52c8cbb056e4ad6940926c92e714e436e80ff189a25cc65d8233098649b442988551026226c1c08709049e091465980931ed94ace0be8313048e067a958c5310e9d4abe2359266a30b1cd41ba81c7230a4a928aec53922b94a76263929ca2d3148c06287a522d20742956c4c70a4a119c0ae86b108f64aae9468704a5531a9c3a5529388ce057494952a782e605ac01452a58a8606440e381e8a54714bc3a752a1818a07421f5c3eb0a1d49ae29a85170e3a49aa94fc7b5115e075c2788756906b147441a529d833a477c38251e386ce14f48f148358e3a1b7423384bf0d6220d294dc51f02ba)) (q (ReplayFast.packedGroup 6 0x296c0f88bf295cf4e8c57384c519dd4e8e26084bd15d14e861928c4d0baa1c2c4b986b119a54e7e04087aaa61f0204987539d844a20843e5539ba22e11d481c46638cca198c2bf53998b420ed29cbc1b922854e560dc81d6a65703cc9955373a6e607529c9d1510cee100a9c8c85d0ffd4e3e30e9002a71b1efc44e538b91364e2691b854aa70f20a4382538589da100a9c1d2370a994bfe31892fea7030f8c40446e98dd21a929bfc4a3096e06d29aed35d0e9d4df6394937b8dd61d7a30cc61908054de63739322a6ef16a48d65375905e21429b9c49708454dc627781d4a6df0f04230536d86b6193c3b3536b8f5e07429b4c17d24cd4d9e955847aa6cb1a9c23d5363809a0ed241cc8390e814d86210927b0ea94d7e25b81e29f0b3e1423d535d8a1210729a0d34124cd4d3638e86dd26994d6e07193558c3a4d529acc37726af1cd43b05355818a400a9a9c82f0f75027e037809ea6a31c743aa534f833a1264382534d8caa1d52379c5230f5e208c0e884ef07fd0bae37982eb0d494d2e2768754a69313c43ab5347a306486c93fd27f22851ce60e382e7254a0d0c19f873923ad21962fb85830bb2189c422c84510c94a1e38e86dd0ea94846908928722914d1699c91df12e54d0e0e381e8a6831dec45d42e98ae21b620c6c18d05d14cfe059864ca67b4ce48ef9148a66b0d8c99a9210a5d31b743ab46098d4e4ba2217c609085e0fc299dd2b525ce1d2a99cc17d033d49ae36e926a8baf175c412c82510c90ece02383b2a66f0fb4287488f8326223a99ac8b90f7a076a996d32d106520de292815d106e4a4a999c17903720752998c5130d6245148b68476a65f14642a581b910964cb68c181d4a65707448f9d1f303a94ca616d916b109a152a98ed31d0ecd4c9e0c58028a64b1b74991c71d0ead4c860e381e0a63f187433f531d8c9e109a174c2e902a54c6e2d283b4a5131304358851d08f6482c8b58499251149b61f18422a4af13bc21152478a9645b423d52338316054a917c6090cd5483630a8748a32b1ca43b151878ee620fa8b8c59b0769336e9298829098e336c9335167898e05749498f85a412066a652c7690f3522c6358914891531ca43af48a387c61082450c82d0841227e91c923b02e60ed23b5c76b0f11225e0218047090501b603684b8912b1a9c0aa8486911f063401448838a6a495a43fc535248d21de29a922e841f083c8ca486d8a8645c2434c53522cd218615c8cd890bf144c90642218b2a088242dc53524d921662a1923290ab090c7c247f184221fc2424c2471949211e105918683b314ec0ec422d841a08b22a7c5350a9d0b8e10882e285c3084417042e584220b9216fc21105bd08c61068230845f08341174255841e095212dc20f04b5095e107825687430e3c1d043a3871e0e8a10fc20b043d08961058224884714dc211447b88ce11ea23bc46708ed153629a854c8eaf14e43ab41d58a7607520edc53b03b51d6629c87588eab14e43aa475d8a721d72214c5370851109e29b8426884314dc21044258a6e1092111c20b04450876105821c8f2b21543ca476b911e1daa412c8a110491f0e45087c2908b2284436479390fe1e4a24dc89709351f5e44b87d69053225c44a479991521e620a7c8a9029d208e45488288d4722c435148099162208a054c8b101511dde4048776908720244344821901220821dfc849077d1e0642487808e4f21dc393480790ee201a3cec8770f39210644f88408ed3227c3b4478f913e1e3a393c8a30e4d1a8e44186a28ac7217c2b1484190b2158a41fc8610ac5209642d856289e7211c2794823908613ca3ccc84509e5126e420849a8f0720fc24d43bf90460efa3bbc825077d053e3cc814e81531e0c054400b8eee002a3b7c76f00151dae3b5800aa63305fc0ebc53b03ad1206265852d09011d6e29c875aa2931b848a451478a76451a8fec54123f94ae626c92b8a3e3150c8f851fb8a8247ea053c20f014d475e10b91d6a34708548d151e9842e47a298bc5c522ed183e10b860ea2c315048b043b1872a0ec21dbc395076d1a9623786a482a711c40a9422b842608aa11dc2150475155629e8554846f085411b4235842a08d2119c215046512262358488890711ac241448788d6121a1f8c39907e10ece1ca83b2876b0e541da4261842e0982218c53f08611d9e2a087668ebf15043af47638a821d8a0f3c54303cd07862a181e0a297150c8a541e38a86078a0f2c54303c91d862a087608ecb15043b252a586e64a9294cc72923090dbe1b79298a4831bc4920455d842a15728acc54322b14c560c181b483d3150c0f45313878612e2988c6490c3a427a987c17d261b1314058c535033e495405847ab898a45143d58856a617135c984c5e70e314c1e9438704a60b050404e53038b321b64980c5710bd547f637a91fca5ff18a494252218a86488297ec4751df5218e29a8862915b06e49264839907222b292ec53524b94a3626386b125261c1e9468706a5f703f407f8028a527131c2929292a5f30614934454b8a6a152a97bc6e10e094bd60cf92f3a3be1c22978c1ef241d4bbe29e81ef23e14bb629d817903ad1ed62ea87b4a5d70f3404e51f5a3ea0e02974c15524754b9e396872b0afd4b8e92a8198a5c31b243a448178afe1b1437487188f67205c3d952b9830a07ac04981b4a523) (ReplayFast.packedGroup 6 0x3d3a600c3631a252ffe38e93070ead2ff636e86e11b1d2fee9c5870497eb1b743708b1297e71b743708d9495df131c41492530e1212640ce460f8686183c19f4ae9801e0982573c72f0e9a2b8c1a34ae582f23082571c29703412ae605793b894c7138c270915c94c3097c2bf4a5f897e1ac428e936694bb05f494e4a5b89a2155251fc6e1255925f67d58f5b0236402a03ec07d197124f604e8f5891cf1d843b186f125fe489c41bc6d30e9101f603e8ade8e3f0d9c173929680fb32c438f81f503fa2dd403e8837127a114c29581f511ce2fd249ec93d196125ee1b18cae927b24f41998cbe927b057449e483783ea07f452f8bfd10421a9c41b924b1a0120de41b833319fd1c7e38f8ade92f322bc425471f8e3e2dd4658897912f60c944be4a25810206624bec15d0a3e32c44be8ccd02fa4da490587a10f461a9c8c187af10464e5c5fd874903e2185431a8a5d19c603140e884ef080525f64be8cb092ff0314434497d82ba4f646779145109e494c9d8819892f701f465e497996ea1c7c573807d196228944bf832502ba147c4be897b12f2333467c8cfd02fa1b849b4872924161e84353928b0e9218c497f92750ebe0d6c913831105ba49024bec97d02fa32ba4bec51f12f925fe658871f147e0cb44bf4a3fa78e33f24bfccb116ea2b9c38f851f070a4a644bf8cd492fb25f49334a258a3e33dc681836f199e25fe9b4897da4a6213c2a5471f96ea32c438f8ade8f531ac4382471f9982057419987a927ba45149ed871f10991ea665f87a9199a25f466947a982fa1ea24bed14522da4a4a3d4c15d2512220c67d407d997232c45ba807d064a1ea2410c179037213040ae851f1f0a11ec419883b23061ecc90c81d48f5320843d48ade91cf05e40ae851f11cd1ea60fa81fd0f5225f45f9815d0a56147c0be88e791ce49224bec4c102ba14ac28f81b912fa25fc0bc81b90982057428f86e7272e0d8c3db915d22d61c6c954847a92fb296c8a187b722d64d9492447a98a5607d43d48bf318061ca49e38a3f17fd1ea60ae852b0a3e07f43d4897d0e5e0574295851f147e25fe6628179037225fc21d81d1144a332251fc4c102ba147c37092a926cd25f62608a5b14ca1b849b3872925511ea60bc815d0a3e25f43d48cdd0372111c672843b018a4cac6754a2581e647ca3d4c1790372057428f81fd278e1ea496a81d10f5a33848c1843b19da07524bec1fd14c24f1c532482183fa20844be844715c525f65128aef0ce619249ad8ae4904305740fa81fd104224f649e897d251230024beccc1106f05e40dc88372526459c08a932c927b4a24531482183ea07f449e882112fa111c5fa497d947e3004339864901c64d545fb48218982057428f81b902f225f40e888210f6125f60dc897d018a25fc9268ce7088e337a4bfd2d3088e33124beca63249a296a49ec1fd0ce624f46828a6112fa1924071935519c925f62238cdc927b19cc9018d090f52192496a80e3271e33a23d4c44719c101f603e8cb88e43012c06e407d99620c949f0807d15ce2dd439087a915bd23ae05980288f5332c465d9145109e494c0ae851f109a45ac23d86a7033a05dc39781c706d20d140f491d70c0e1d22390c2010e422ba46668cf926d21ea444d88ea8e43451442788290e422bb457088eb8dc2497a390c1130e4232c2474c5970e91239e353920a9043494c0ce472182ba4f5230bc179110501f65738b7525b64f8430b8cb880171de403e800a8c2f32c430b872115d233ec67c815d0e3e1ac444987a3269d1c86658914510962134427921b10521c849d08d048e43229c28f871f11d22ae457686b1275224f4578471fa2d64a4c5ff836d86da1ce230bc61715d233ec67c86a382ba4a2230bd145109e494c30b93d715dd185e8a2884f10522134453916b1046212c90d851f08ce208447388eb15722bb457081f10d624cc49d486e1144a11ec578870102c20dc439a85d30b9e071c1a182dd0c2e13b438f87211082206493b46178e821a8c30e8617275d20868a2885110fa213c929884d22d6208c42585350a3e119c0ae929308f60b6c5ff897d12fe334435686b503e205f4530819b00fe01f44108869018a046c39f873d074219fc3418809103217f42d78840904313bc0dd81bd0016208493bd27707414f9630e8402a7c7210440c53e1866632c29efc15d10c54f566778882a5b72b9c5ba93d5197232c428f93df15d22bbc57686b1228a212c426884f2436229c41493a915e20dac39a92f715c20b9c9d686f7067e4b6c3b351b78c0e46da9efc15d27b633ec9eed28919f14f6e0bc93d982ba220a9ebd36919a54f5665c8b7515be32c41968cb124064f5c9ea8caea7af05e40ae888319f94f560dc924d06c64b7467d53d3815e09829e8d34710954f3e1cc850ea79b48dc8a248b1916247e48a253cb90ae1e5c0905225a44a45129e4c6a72491456e8ad875aa78f0e1494c53c58b761cc29e1c4b703d14f062dd85990afd497e92f8c4ca77f184405c8260a77b1fec3fc87bd24ff22d493f53bb8dba1c129dcc56704c11dde3bb800aa76f167c9dac6010afd4ece8fc9148a7630204626530d81024c329d7c83f103e0e829d6c2e727571cd41a153a98e3a1b743a087010cea1d529d3c5d50e154dc6079937108494e96079811c99db03cc67653a381e60752677c17d02f2))) (q (q (ReplayFast.packedGroup 6 0x9ac2bc87290c6e0bd49b2430ba5321504383826b073249d425487290a1e071c7c6874b0af215ac18586f50ec60dbc339864705fe3f0400e823b0ce61a9c2bc82f5067e0a44335893b087e432c894910d0496258249dc015003a025449d863b1f1e431a49dc8c512c624ec487882111c93e36383826b0af2008c32082611f19455650389cd11fa340449747b3898e147c0ae847b10761dec3d9936903a2030c46750eb90fa21427c6c7290e960bd419f4f7f8a5e14c48d64707842e086419f45a58b4216943a446d1976617545b2463b8c76092c122824f1ef518ee7bf824d04823e32135c72904d618ec2b3876324ea1bc437a86d122aa1c1c1c584b70da61d2c3a484fd0a56453497f866b066243ac94f93eb23d2429e9f893f89eff429c7bf53f9a18a0a147f953f7a1860a147f853f184f209fc7ef529f84024fc40f4810304c109ae93a87290ec61b448aa870706164a14300860d0e920a8c87582f504d51c1e37a86f105fe1d24300914d0e0d43d687a826704f242d287ad0bf04da43d28aac72924e5439e330845c8da349d437a86f127f61b448a6883699bb29cc0628d408da31b44a02463b8a6218ec3a646d1a7ee4fec8aa87290ec649d437a85672802128c36893f90cd6313447492990da61d242d1843f19ba050c7cecf7320c608fc8294cdd989a4a7c66e4f8f9f3a09341208f8e9f3b439c11f8f9ca80b4fec16a94018e521d8c3448836a2ab4fec93a86f50de21ca43b18263106e455497f9401027e038aa00c8370ace168ca009403a80642e41428fe6a80709cc1368fdea803098c13080af05aa4ffe0a293fd9f9a0a1482d53fba4ea1ca43b192850c02183497d874c9fb33f641398285216d3f667f2826d1fb14fe61be82c903ee01f29fbd2750dea0dbc11a53f58b461d229f8c0e305aa33a29f5c38b027a33a2895c00d003205d2875c37d07160cc403e430b85ba1ca418590bda52e1d32185c7290ec60b74185860126c940ee2e6801d002a0e5404a83df12c106b60d680949feb006c00e92848e0f168c9f5822a86b3168c115430ba4ea1bd437886db0e521d8c94c836f0e760df413193f10e9a1d2c300863d0c8218dc35386d527d646b417f91b527f2085c1488297229a0cc418090eb0e0e0c24185835912be258c47292c3121d257e120824521790d66887903b219a44ac7fa823d0b2a073c1ac470792be27344e489d1138e23bc2ea851b0e0e057448e50eb86de49d437886f50e524fc43a693f7253218dc8da874b05fe18f432086d50ec618049f591ad04c61cec1be93fb21d642ac01f859527ea0d529fdc72927e21d2c3a693f905220c0493a86f50de20a5c1b793f705fe098c39d837d215e4fec3e3825906a94fee2c48225043e00ec01b824b1f6d4fe616e833ea7ef085411d801d22994fd63ff918904494fce17f8748a7e30b7494b53ef92be273485989d0a7db1e5c42b51e1818a048a885c519216543ee0fd92229f8323a42f547479f8209b47de46d18a5e1b443a39238a1e743147ef828321b143267e6909f04ee41da85dc24d049e429e12390a6a167130c2ea827da3c2152a135c27d04d6442c13290c884d709ac13890ba84fb43ec879827d216502b6056883f01b94fae0098015250916f62de86faa7d3130c2a553e7884a137c2a553e382aa45ba9f0c5150a954f761b884e6a7af038c7e653d5823240429e8c0ab01bd4f1e05780de904b20942ec53b9809e12229d8c04f00a6120a9d7c5730af219aa9d4c5670cd54e8611d86f50b8a1d9a531c17f0dc2130c1b18a63271f4f442a54ca5805e4bb40ed84eb037207040df8059093605941c88ca4a3db04f47f946099052494c3044a5d899612048f686a702aa29729c3c20d04220c4a9b5cccd10994d9619f8343039609829afc5170a954d6e3db80c50a464daa9aac4c703394d3e26485270aa91826263860922914cb627684208c1318240ce4a5d8dc2297297dc4fb09fa0d128adc36322b64e5a8b7c4cb23d920fe024804d0905139e93b92fb03cf49dc0f381e5031e45ba1dfc0ab0215017627383e307ca20f441f805d077d4cae201840707ca4f8c1d153278e7e100a900c73524014c1e2ec88430f954b6e0f892d586d20e2a969c369038e0d0a960c1c703c94aae9129318a3f345248fc925ca4ef070c0c581e2a48f144c923525f8dce0c42919c1c3246549161b481e4a2ab18048aa521d8c821d32433c5d901061e0443352198e6a498c3b051f38082037a8b6c3e30849459e353929ca2bf18dc3a64fd3a70e1ee27c2c72f06853d6e32a875a95cb05f45724dd7831e4c9a67cc15d098206e467c4d0982fa05e45a64ba18dc21b745d04d059a0a155425184a52489341627e84fb06e24d7c1b8876099f71ac467d4d038dc24a32383c4bf0e0e11ea680c51f02fa4b0267fc6370e9133f636e92ac99f74aac23b4cf982fe457c98c4cef8e661d9a676d1890f1133ae31b82a899d333a413c826d050a3f8a674cce91fa609cc8584ce984ce09fc7e8415182a20652596c4c31659339e31b82a299cb05e48af92ec99c301448d64cdf89c2152a669c75b243a152a596c4bf098e2cb22dfc5bf0b7a12e2667c51308f52cc659884c51bad3336411840291d3166447447c584da09e487c4359843e1f141ac49798dce25e42a54cc98dba1b845404cc582fa0672601cf470e7e) (ReplayFast.packedGroup 6 0x5074018821d0f861f9402b82c3280e3d2a02bc53f0a86044c08c9426800700046f582ab283a4fec00182a30542098c02b8ee91c2e08bc13181251cc6155c76d804108fe3ccc2c4821f0f821f648e3447f80d60f6c04c41258a7e150c09240578a7e150ca0f80571dce383c23f81251cbd11fea0f853f0a82155c8c08ed680af14fc2a08589043e1f0c3f280571bfe11fc6f78557230237f223fc53f0a82501429f85430586044c08640578a7e14f420b868702721182001c001283a098c00182971c7a507c71b8589043e1f043e88057281638aa02bc53f0a8616cc118805700be38840598110800700046f582ab283a4fec13182a91be61f0c3f2800288c714fc2a180670221000e131800302260b0ca038e17045f04dc752400384c614fc29e8003058219cca038e171e7e19ec799808587b6118a001c37f0a8614fc086837d04c615046f987c107aa1f441bd825f060e000ca05866d0ce219cc2d682c3045e1562001c53d0a8611fc75240019bd65074131853f0a8639146708001052e000c305810d0109182e0898139058619dc709447f864e081a1eac53d0a863a643058e08810b098ca0e8deb1c8a33840008297000614f42a1847f02720f5404282c106fa37cc3e087d11c4a24c26f9c20b0442087410f91cb007616242c78e8292633924305c1b1040d02161318deb283a39146708001052e000c042847e8ab35034728447f9bde384c33b940d05850216131941d1bd639146708001052e0f54160808505850f5629f853d0ce619dc33c846307b63cba042cdeb1c8a0004a06837f0a82150c1be80851ca23964050c31906f5021629f8543021a049c9f58e908007098c018821d0f921e0440f80af052e33840018085022604ac16180830cee016473040858a7e14f4230867305860464002c53f0a86509a001c03104c614fc2a183f301b2104c00182c3010619dc02b80590009000e018853f0a7a150c08c8003040a08041be81970582021433b8057000b042473040039d463a742c783a0800350746f58e4519c20aac9fd8263054600043e087c90fa21f6440f8781000600142ca803f01420f541d083f308fd12b62ff825a88ff14fc29e845b0ab219cc08982c287ab01ec29f84ad0a7a127c1ef84170d221184089813d0256020c02c8e488143098c002803f0b2a338423f83d5014111fe131847f0741156629f853d082e117223fc53f0a7a0fcc23f82c30226117223fc53f0a7a19cc22d40a18142029e2ff8256814337fc1ed8ee6800b029c2ff8ee480070004026841b0b420ed400283d50005000610e8001043d000e2d0804d08360ed405085ff0f821f64001400587aa02842ff8031000a474c10e43d58b1219e42d79307043d0016018821d0f921f2c3c08843000a162433c85af0bb1001600280a187a23b9a002c04d04b60284002808305f7044c06f40a78a7e150c77280a704b63974050800528424d947694003809a106c1da82571bfe0f5477340018b2616242ca855b0ab216040158001000600c401d847f04b61f743f7860b1cf63c9c17d82e51e09182e20d83b51be6182c79b89311c3537ce6f983d51cfd338610582630fce1f8c8c487d90442087410f8001006200ec2c085590b12164c2c78e83052e096c23fcee51ce63bac20d847f19c13a0e7418f2e9bd73bfc6f5828f1c89389602f94209bd73bfc7128f1b283a37ac3e087d90a7e15042a18e4105920b2c1c3810d24ca098c77780a71cd139062a0854328220dea092c125021938d6035802880130b9400487789c4b140427f835b06860b9c6278541281e0d8c6314deb8416098c110821d043e00c401d85890b26163ca158e83053a38d46f58e2528623902741ce131d063d0c790943188fe431aa17c05f046150b629f85410d1219b2a15cf2f053a38daa14c2cd284f04347345425864e080aa11c76d046150862db8230a83f14fc2a086850cd9354e29f85410a8630646a980f314f150769fd8ec8a837017c2d98230a81714fc2a0860d28154fee9fd82931c8950660dc851903a1505e10083310409504628084ff282150562f3845ca8270d6c1a2541185ce0d1aa07c54317b9503629f854317ba03cc62b540b8b8a19c2a04c37f1e35501e29f8541280b19cc33654018b8a468a9fdc50109fe4fe61788346a7e300dc10e53eb8a7e150c9e8c0b326cb01c4088430f89aa1552186c30f09320c320d1c1a302a14bfe303829123ad490e30085c50d0e490a94fc3d32325466e02f85b30586466c11851e9808204949e851b18c02190a865c4cd0a5e1b1c91c50c787aa166c02383b69f1f165c2cf87189f1b160c8d84a1180e24e82504c65502de1d5424684950a964dd4210416f916e22e441792370842122c2a5408d899e02340b781b49263011c2cd83d5076923fe30385a3052a191a472d09b210619ec84a436f8526012c072426b8e5209ac3a6874906170bd494b426b86620c2c298852f0e0e09ac00a8579004615ac394876306fa3e341b7864701ca01f43448261045633a21b7c30b0a5e1c1c135852b0a2249d436d929906de18dc47f89a727de239450388fd27be24ba472d0b312c6243c9ef88e491ff274447f8a0912624f7c5084f8d86161c1c13585310af215ac394876307161a24323893b85224bea185c3310e5249cc394874b12761a9c383826b06de0c2c8aa493b8e0e)) (q (ReplayFast.packedGroup 6 0x212477c44f586b200040988cb1045e384c27a826705023ac44248ec289eb0004098827919610d6628084ff06b2504c573449f937226f42bf435980022b8c27a860704c2003c0578359093e3ae47188285285a3c5c29f8541196e330c32a86951979127e27a8ae312f600043038261001e0d64057849f1c8913d67a38ae315ce25ec27a84ff0e9a0a1c3e58c0305fe3b22573cae31e3525ee00085410a862fc46618df312f52b8e2a0853d0a863aac1c3942506f52ae610c8217068d21260578ae28ce31a942bf4559841a2122098c55902620df400082d102763aaa2acc5591c823bfc2ac8329066a2b9c55c81311d92092470f804100d6025409b8c0c8ab32b9c55c8e4906fa02841738559066d182e30586708143140427f85410a8602841a14ab98262000428084ff00960bc41158ab9068d39260008c4d1dfe09e47644e418002313427a92c71c992b9e7248e4115ce39361a68c6095cf04c428084ff09ea1d2c17a8347015e2b9a720c0011c8139260008c4d1c833b8477f823d048609147648e1f1c063cea71ec04b06b138de2b3822a9c5f1674715c04b045538a609b82049c4b474c9f84e218b8208d270dc69d05c9384e7098e2f04f238a2709c28504fe3aca707c0370aad11fe00b826082633aac1be813108fe3bfa676c5c1063208d224fc2851d9104c6a048e45000213d424f827f189a04c476482fd05fe462c745923b1e9e33b47954131847a09241258ee11c3e3cec18c81309c0716746ffc045045537f63c087c89bf315bc3234def88ea2f2a676c1cf08ea2dea042c5930109182e3058e0f04923afa305c24b0c153036747823d04963a440988e9e8fcf3b2411e824b1dc204c479d468d806e028c2abc557044919c67598e03049a3bd22acceff1d563b240d882491c3d04c62e0800980d608ea000c009000215042a182f1026219c41bd41318a0213fc1a14009864a1562000c009000237fc09843d582f24bd2098c00100123b8409882350466170403583d51d7e182e1278df887ab092c12487e682630c646f94085806e0892004c1311dfe0214000853f09fe15042a184f5001219b4344868d059a1d341ea837b1c820c641468cec87ab37cc3f4860b1e2a3b3c12383d480133d2c004850109fe13d4606874d05220d126a9cd711ad2353632a8d50981b3d2c00480851e361f2e6f9860a8013098c2a0854306f6390419c830706320a34148828f1dc23b247a38def1e22391410685b7006e17dc2c78301044a3d3c3e087cb0d3a1fac00441318a7e15040988eff05960e2493247e98b8a08d2305c5410a8635c460b82f786c6346a098c32506663bfc29f854305920b2c1c4810d1c9214fc29e85430fd2354c32a8c0d1a9634445318d4e810b021409842c38caa2e12042c08500020c9416182f6810b140427f860b010a37f41a2446380e208ca042c1310c1600049f580b308c602146a6413182623bfa6fec1310002390412e93eb08c602146a68ecb1c0608fc7594d4d9a9a08f41218df89a9b37f41248eae8c1704c43058d4d1c82150c2a0837b0262182c729800106323944042823d1c9935367298e5906fe15042a18d2f1be6384a098c60b0262150c29f94288263182c6a682d91cd204c47554d4d8a7e150c16494268fd314fc2a18a73182603cc6a6460b8fd2182c78d4e17980e348c0798a68926317dc313460b92621fa42a085431be6182c7098c191a3a0d746974e139c12301c1af8c049c130d841b18d0a8c1714fc1648d530c160d8c68880f314cd182e29f8541059619b41648d530a8630343058c1292631fa449887e9000202146f982f71dfd37ce28084ff24511fa600085410a861fa41bd8e41063202146f98ee11dfe37fe11e8ec89be71fa472085430a820dec04282e7060e098c1488c031d920c046f7cf111e8e3a2c4238deba3ba1fc2676cee11d92090479d421f806a073c10f4ce180d608da3f4c2c300020e0c19283851d2a3a3c11e824b04923a443f3c235046617040358e0e85ef3b2411e82491dc2387c163c06b04650b0e28084ff27f2021614a8084857f01ac2e08236810b0bfc6014005800a0214757824b1dad0216122823d1d7d00167598ef504823b2a000c2c3010a0b1c1be8263000209643f482bf1dfd0006161837d04c60d4c1618085000a0df4131800105ee0c0c7a78355010a001428084ff0e7e3d1c14a8346800300040e78e8a858f14fc2a18113281a509a042cce1058614fc2a182c9070e0434527940d1c91001667082c306fa0004131853f0a8600140868113010a0afc3f3918927e20e147474085870a3a52002c0010586098c05e82a9000a0df477f826323761f9c8c493f11d9100161be8e4d1ca64fc43e187e5057e021472f82c7000a398a163c53f0a821a1c33640858a7e14f4089811b1bde1a44042400586fa19e416381130009338627f850106860b9c16183330a8214f42a18bdd18b6318c6278a6318bd19c61c28eaa85873144161822f000202f433882a106723c6c2a18bdd06ba476a498c50109fe0d12338ceab08ff051423f460b8caa3d2a161c50109fe156416183428ab314f475585432849155e67680cc88ff14f42a18204858715042a1837a845f140427f85410a7a150c178834306f60c9c1018eaa843f1e34066412580b6508202bc5c5046d000e34e82e08003098c6f580010006) (q (ReplayFast.packedGroup 6 0x297c448838f007a460c945883d228e076c9c38162a8cb4d3c1a78b86a8c309741a3490ba8c2509445c87bd06c251949d6893f25da06e44855465a8c2519c9a79464a8cf509445a88290dba1ea625f87a8a8cb0d3c55554638b2a0892a30d461269e2c1c5c881791d3a3572a30d2cf28b9517e1ae8b7ca8bb0df4a04c6fd066d20fe41f80dea7630ff4a048740912f0ea444b883f27620152a2dc4c306c21b740bc8f170a025166425945322b95156261935e8813102428743ab87563a0a3fdc6e102fe0c443fd92370f7a5152a2bd2f71122226c8c1923728ab451ca29c4e30a95514628b944f89862feaa26c35d1a353b8e370835d02fe0c5438483811dc6076aa25d0871ef2092482d5449857a299a8bed17d144d511e9678d1aa88b18745e74fd3a29e1b847e954438dc20d748f55441856e0e02a1fc6dd21651c2e1f182b90e1550e61b09438a87b125c0eb543b9fe63e6c08a901aa8731b74457848f0be54c4e37c9312a86f0af46af5435856e316aa19c6f706ea1d921d8c5a10761507e074941ea8631b4c360857ea85b1a9c30a866ea8571db43c4542990aa31327e4c6211f91504e8c994130769509e2ea87028be717cc382461186c22c1a1f8c61107e150961b09324a83f0aac0a351d9899247628e7c397239d50761598cc2a8271684151541187362b9a95dc4c9107e4aeaa07c7870efd503615e8d68a81747ac983c80f07011e6626386dd06c24c1a248c4910f3150261cd86a71d054fee31b866e82c701840df81c10ede1e740b151eb9052494c3fc8eb122924d548f58311062a1a740a493fa9b2b0d841ae8d948f9b156402d87cca80f0bcc1a354059abe0ae462d53fb85ca463c2ac47ed86c235923e7c7cf0fda0b929f5c6f50ecd4f561ae8d14a75b05e4263853b0dba0d8438e87571e2a22d445c88910f421ef438291eb033a1ac46524f15a306486c78a53a78e52457a9c2d1e704754dde2b585730bd548662b29218a6df15cc2be86fb1de917a62b585730bd119a62b983970af20e643345367897e4d9a9b2c293068d4d160338106a67b175484c5339a4361d6a99ac05326ed4cc60408f78a65b16941d85329a3fa3f0298ad3bd06c60c42983c7051122460c90d934925d90f5604083d4a5eb0f6c2f852bd846608d403a91e6a57713248ec931b15cd4a761e98897076949fe13c90d8880f084c10b82a08803100426f8406a4f30dac2328554a4cb02042ea8ecaa4831754341517187a245c2912c6070c8548662b78642a3bb3de49ea9086a3b71cfc89951d382f24a728e5c0f30845471e0338094a33712fc2638b2e8b4f169c14c8e2a8ea31d441a95181853619227a5c5771e9543ee0bc93a2a1cf0a7432450e3853a427a855c59f0b4212222bbc5690aee190a7f8c16f0eb53e4e12e83449e97167c36c4f478f7249fa7a1d0f904f242e279fd2531dad3cf6394874c9e6f0dac8b0462b8c5615fa799c59b21ce1a6223bd36f07bd1196251935687eb229c8b58521097e1ac423b83f50a350f0621883c108c933be8d88cef0c850fd61fa87409e5f4b44795d2550a8d3c9e1b088af091e45fa78bd18324363c5a790c4e1270922be36e8361070247dc40584f1115d3c6e2778ccc9e2f0d8478ad2e909e24bb2788c4c70e110f5626383d49e0b430413690f69aff1b8436e8d7e9df33bdc79686791e793bd61cb846d09713bbe06980d7005105a62678169262937e68da85971bf1054e17681529dd73fc423a8fb682a7060c0a94e8b830e01e2731c0931d16398a28dc4670a361e62493c927125200a2450c91d123600a2385c6550e161a0424588a110f11c2e36e92bc8e071c0c246870a9dd31b7432a875b24f645b2773c95112a600a2772c187011606d2274c539243620f427492e89dc709148cd4ee18a324e3a76dc6e121653b5e26392d69da7131c99e4ecf898e4e9a765c4c726893b0e0bf9334981b181c60641ad808606b275fc37724312cc65968b309d7312f49984eb386ea4eb2758c4c712e511a62639338829f11a40a74e8f8a823a3a757c71d2425068e03481a286df02bc1b7422186e64aea105c20b044120d629c88349d5712f4289932883db06140f64ae789922b9a752c4d521f534160fa8d049d471cbc9394e9f85de490274ec52524f13a6632a932d0eb1341e38e83611a0d07b60f69260885f1bd43788731244e1d8a05ac50f016a10ba748c1c70a861cbc298850e9d1f11b41cb84db0dd612e2745c5730ad617bc22b85ea9d07132429392389cff032c46a4e7b872a39ce2678171090519a633484309cd314343a64e31935a19544df48558c7638c442a90ab04923e4a731c395072e13641ef4e61a75e4dea72fc49903ad397600a802301ba11440724e5984360a1c7ec4e538676143a728c72f0e993936397850e9c9314541f1936b228939061ca83990a6218d420e4e318c763e6485f823f21c5384e26d846d072e1bbc0c484b89be748940eb4c0d8522191a601c19509712fde8d886430c061d7a41cc51d107211ea573c52709052b8e06180c517ed25ee30f867e8fcf13548fd460b8c1632da3e5ce8b039e3912305c0f314b1140627084f124b50d6628083591c9114061ac85011d92387c1248efe8a0308bc19283590fce3bfa27ace210c150ee602685a1077108be1ac8001026232c41178e1309ea3acc13682871dc6) (ReplayFast.packedGroup 6 0x123c3da4869971206965ca8c81034a2f3442d884b23060c9c6e1885b1096460c0dc84c309b2024c3fb81d903ae0aac0748177028e06d405e815510d1370e8a783611a392f3619387810f4a044c5be84c302fe0d74531887f1b862f345b983811096213c2898edb055a460c94588291dc506966408b95281a4b3c22b885b1096460c8a7885110fa06e42a084d9012606940b6937f036a05dc0eb835b0eca313c68b864f1d4d069637e8e630f02216c4259183229e21343d7851903721364049872f28ce05540b381a505e6506405e946b0fee507c0ec546b86b60d0c62789831a2e141c0e590b3239e1b6c25c5467a29e06e426c872f02a63b940da817703ae0d6c4c191bf00520d2c1a2825d01cd50365ca92cf1e4e5032a2ec17f06ba076aa06c4570986517ca2e8381102621fc91b817f281951765af82b917153c9e64087a50f012e565ca8d3282c7486c91b8162972b519c793945d172a298c5dc5467a59e2e04a2ec85b1096460c8a78d0ca81b45145cc4f27864e32026bfc2b90baa3c9a640cd7f08aa2bdc3c084c71afe115437e8c81281a2e040dc8ce502aa05749c08d30a81b0d8469d53818daa476294ad1fb094649d26d7c6a723b135fe6bf8aff1afe36bc6b2893f18b536d612181249aff36d46bf8781252a215c40a8daf0c220e0422b8acd05722c02951c34b15bd4a56261885b228a152c55585150daa12045544ea78baa0ae43404db59afe516c0bc84c30f0236bc6da8b9127b235726e1c85b228a2f326dac1790daa1064240815525a2220c9298bc3109e44fa6d7c6fd1901057e0af91469b471b549514d7f9afe34cc57b9145109e494c0bc9267170135fe37e8c7b163a370ca2d8dc919034b3c19b4c7d8c6a19ba63dcea30f012ea627d87608f0331f40178781089e2ea42258da097531e04a2e8ba9097e1474017935f109a45ac640929518cb073c7e64ba98f0200bc5d48c650896367a63bc82925ed319601787811a3e2e9e0b8916e8f0300bc690878108aa31dc6328ba7005e368c30e8da30d621bf42f88c750baa425c7a5909298ef00bc5d38d2498cb11643c04ba7a69e1e020b4c16900512d8e3af8e9f244d1e066d786fd174e00bc3c08dab0c3a31ec84f85d52432519a552c5a10b3e48e23c0c781154a2e9c6d78b630a4a00bc6328d7f216631dc63a4c65805e319476d8c5098cb35d4632861d0baa42cc84f90990db6165c5fb4daf974e36ba5d4c78128d52e9e0178b9388ae347a5b1c02f064e2bd2552c781005e2e9c55285171b6a2ea41938b631db62e4a6dac4571745012602481748f0300bc3c08d2c906320c43df81d48f0351740bc8e9d005e34949a787809b5f00bc6944da9a2de0c042404781805e1e046934ba7805e2e9a3c0cc7d005e51743c08c8102f23f340e7888299030364a324781832e1e0263ec02f1a5931de261935f1096486c63e8c81269a10fc63b4781a81a130c01786fd28ba1e04a35935f109606e428b853b02f24f646d484571b6a3a9c30e909f1e9610fc8528daf0e7a4e023c0c02f0f022bd2a35c02f15e91e06a2e940d09864d7c427925302f2067c0dc884b2306075402c92dd06b6220c0ad81570996044c261935f109e20a437e8337060e0b9c84582df0fe61e04041946b0d4e0bfc381824d20b551ae173815528d34a5c91d5467a36a4262a32c351196151760178b7ea81b00bc68f53e38ade1912944c89b246e5152400c0731001496e36182ea9e5f145c92d4f178a2e3cba651c4bf193f1ac497b41c982f205fc588416399be4ba2017c02f02c61d4c1be81d306c24a220a9c1c902a500be1938ca302c600bc5828179098e1e6449f8f170d4e1e84968815516e2499c8ec8c9e9947058c017832727c6328ca2d8adaa7c724fc5824e37a81a29da652c02f1609058e71b8163194a06e401793e3284a346a9f1c02f27c600bca21c4531a7150961ae817f23ed057e0af87b8a7c735a415c8c60a75b21044424e37805e358c6528e36a5130dec8464e3782c6216c4259183229e00bc68d4887809602bc1498e3704c1176635c88870bb1463ea2692dc994b00bc5e3d2cf1ae1058e5c7802f86fa074c0b1802f0ea60d84846834f06f60c9ca1288b9246e5154173908b04224eb4556402f869e3294017834f178d297e261935f10ae2054427882910964a2c8c18a5e978f130c9af8857102a213c414884b2516460c5be8a5f8dc20d740bf87fb28ae451c18a87090702076c35481bf00be16cc12286df85ca463c118402f864e0d3c0b18b89154200bc36f484386f64a5a36fc4c326be213c425918325162df4261817924a6067c968853b0dc20d744588a5e82bf05e4a21402f82be2f1c1a784c702f20c1c33982e7194a4d7c427882924a64b440cf802f211605243f887f30fea1dd442181650d623ae485287030e0a161c17f86df20b609342ec4ca582c62e225e3d2cf069e2ad252fd3871949057e37e837d066e297c37e8163060e0b9c967908b069e2f1c23986b1214a2ad4944815f0fe20bfc3f5930320b61f0484c834d17a716241124bc7a59e2f5c55a8bcd098e2f4c5b9935f0baa213c5dc93e315dd297e1a7945d259e2f5c52f909f0c3a2f0a52fd2cf17ae486437e91b5267a2dca485cbc705722da20b1c90b032e51941a78163064e2df20b1c6b10a3a12fc233853b0dc20d740bf92f719f6))))) (q (q (q (ReplayFast.packedGroup 6 0x3f0c11e8fbe9fb3005c00780949fa33f6414582751fa1088e2c9803b0445082e019820b010552160fc830ea9070dc413541c383860782a40c1fb061d4686416918303724682a3fc18703d603fc0f053158dce4c52a3ec23f0492439200cc019003e042a7e0c5bf1f8151ee1549479a43246d2a3bc5130a2a14645dd4dfd97da2fa430e8be2841737f4105427d898609f227ac4f5257951d6261932ea6d70f8c30e936b0a9951ce9c99471a7da047a93dc377038e4d5c8b084b7267e07a2213d27b084d51be02c802d022a020a9e1c1b10129025e033809721e7003c0855059a0b243ca9d0c0b5278528469d08a11031e07a2957c4cf255d225e2658896a8db0c94658546b839e0592232ccbb195e32fc2328bf0a8cf0c9c0ff54598986153aa2bc82d243610926d7c1551b5d1936326941f802e08daa0cc035039e03325bcc1cf16f1416613c8287050a3fb2828d059204611d482852318e5248c29f3c6e706294e4e28a854c89bf21e4440882d246e15342a784df09161082938d27122a14d2e0f781852641495e1be81a48ecf1bdc3b34425884e109424a934a9e4f213c36e817d06be47aa214d371109650649f341d983b6076424b849909de13c4214927b0eb920c692b8f271096507a0eac3e301e6148c06281b903aa20c43db87bb10461e4c9c954538e6a1d7a988c73b262111965ba8a63198606e42618465198209ac394835b28a649cc56f8869197111965318cc306d611945ba9455109a45ac1988adf252632e4427925302fe20a47588a6319860dac425928b09861b84304929705ba4acc626545383da2fc41b3836b195e298c661543d8a32152aa11c655201950862f285df0e61507e0ed81d9091e514a9b8c82d23064dc2793c7bb1e4e20bc2458426a7cf15342a784df283d3b9628b854c89c7495c42584e289cb1364772405d89ca01721e3d2b5078d40ee1cb903a815b11ac0564d078a2e341a8e5c3610caa1d6266fc17f27cd138e0798cdf0a9e138c26f848b03b24d4c8e5541f891e20c2a0cc4e30a9920c607988310849481e9a394189cbf0d849034cdf8a9a495c4254759a306486c3ac875b09e2397a249c3611016204c43f921b246e337c24954199096153290ec72f243950361cc8395083950266f385011b314eb69d686b69d331d6c24a8e988a0313140bc83630dce4e3c28084e322b94f9e373915ca79f133491e4f17898a3c5a52fc4bd14bd4ce62c69186a4af20b48c180f303b6076424b92569e2b05e40ed4ee3898a4d7a0b1c4c302c5178e280817909861b7478a94588bbb178c2ee45d981d245b226ec5d909b917762ee857e8e171c2c360857f0da61c2a667c46d279d297e3538cce8ff74ce442546df8c821d3a2ecc4c302fe0d7443f838114be0ae415a854f0dc205fc425884f23064a2c41481db062a1c241ab805f0b66508c3ff44dd8986515c1ae87fb0d3a05fc43f838114be1b8429d86df0a96451427184dd228e1ee441487f909361c2418a85850b6209142ec46df86ba0e04370817f1096213c8c1928b1052451c0ed8ee3062a1c240df805f055a16cc36f43eb8a7e0faa1d6c3ad09053cfe79f884ea71702742f88854a71345bc240916782aa459a9bfc3ed04c14dc60799370a6571874200838f26554dc69b88497084d201642e8804a6e71ac438052f38b4a4b9a954c5150a96212c8c1882d23430f8c07993729e4f1eec8c1882f10964f9a6cbcc710baa365a316c6a70cdd06960d292f30c5936ce2df85ea9b4350842db91a098f7173433e462d9e4e06946d98d2708ae146463d862d1db60694628462d8ab60c9c3164c7b834a34a23c0c5d512e5060e0c18167036918b60d28d0a8ab73684316844f0ab518b60d28d2718f61e042ad85311e4e0694397862d25524974426916b0a32131c8fc936d1af118b63c0872f1e4e4b741ad855b0a620b9c962833f03961d34320862d04c14db60ae847aa5e7115468f52ed898e175497992668ab74bb42ad531b8c123d1a976c4551b67069468f4da1834a2bd22adc1a50ab62bd23f7c1cf0801156e79381a50f021cec3978da10ce650241838ea305ce36cc845835b252e0cfc3a5874d0da623fc303905b0c8e098c14b83551f9a1ffc01b91890fde08942ad82e09b4306949768da11e4e069498d52ed834a3c9c9768da19b72115c6d052ed8f0205e40d292ec8a370fdc28d531b82f24f6469252eda636347a6d9c17903724bb496e87b91b66494c933531b9106055420c5291a47612242659192885f10bc3b052838db64db28abc5a123593c9e0d28b7e9b8b41dc13a909e9b87416c11e90689b231a9c97b4d879096460c6c1d14f15e531f62988c7c82c722440b1889a99171fac941487184b221c2640c69d029211d401e888c979b120c98d923a975f4e2440948b78dba22dc38484e1271522de36e929090d30574672470b85d6455c3a741a5834a1e046408f27089e1f9c22c845508861c2c0dc88b708aa11643f38868916f323c6428c8319161b741b086550eb622dc45c882f0f7a50f44514869864e2ebc6bf83610dba37144348d82975f06e46e68d87172b0ae4a12470b97722d945d986d1175a1c2c5d748af9ef2416c11f906890d312fc434415382ce054a434c17f1e8e4ef44578829062a09144b941a590d206946408b9503720c9c22b93d5280a50948fb8d9118da) (ReplayFast.packedGroup 6 0x54d61ca86cf1d051bbe37794f8aa671cbc6675531899a1b3c243552fa59e4d649e24ccf8a86071c667552da75e50caa6fc4c329bd39ee2938e7aa77b1a9c26793bca9f314f42698ef4a0ab53e482a41e583e207929cac6ef0a86064477a535b83724d6c9ca44ff8a0a13fc25c552ba10e09148345529a8e2152a734c4fd1cd142f639790bcaa4f03cc3c89150aa4b14bc91c4a958196030c54a462b8c6618aaa91c4d30e31548628c90b30932220a455c741297222aaa8fc61d170554761988aa0aa370bf489e82a0aa33045c7a8551785fe1c62535d49f14d543ce00690f2a93f314c0408af6a7eb05f49aa925527d13afe75f839521954ceea4f860aa39b19548514ebf899a4cea65ec2ff27ea08aa65bc20d0b6e1de2659c369066207c475f81f115be330c37392c1239a040438e8cb716ea182c92e884b24361d5432a8cbd08ae32ca8e6ccc116ea039c0f2c1c70e5e0da40f28343068a473496d53498caa4d229e6d3cd1171533ea6784a524c154560bb9342a56f0af41af8e99256d502e0be86e106be502a175c6c105d5544e3369122a75b4db416d859127594ef60b88486a63705e498d536182fe4ef49f34e99a43620b432a8e98a69b1dac066442381e60af40ea8497084507661b081d889231c7436e83e3269a19542489360aa23209c2014491892222ca0ecc655084a03cc0ec550f86c221a2412c6b30d562092a86c15d1069542e30e9136aa1306e4a5ed4bd23a93eae0628faaaa0f1514305434186820d2291ad23524cd184e32e8612a78b007401381951de9321e3758c87278a1d82a82c5410fd24af4282937aaa07412c1259062aa030b3c1c554ff849642a2a7ec3190fd121a60dc84c110d14ee6262938582fa4b5a99dd0cb0d8e14bc2d2933aa39b0bd4a4e5075846a1fa42e38764a0df08d423182330ae600340f3504d8d4e48c22b8c5990db215c42f7502783ea483a445d2551989169e25c8321270909c613a82710c2a098c826888b20de4324140906b0b4e0bf481345a7807a169a836c03d2399222e138904d103b098c8c546b98a5a4ee22d3d18b20de16342d3907508ea473440e888b0e7e1ae434e82f120d906ae03481ab0129037600b80dc9c37052470d427184e241da82ad04d04ea4152a7dc475212153e6143826d20e553de2598718a9eb09cc142904c97772eec0638a6ea9e709cc83b54f19f9a421c1349076a9df098c071488d82921a74446528983f20692417d2890f511eee0f9920e8c1305f4304475986c21d62212c7bf11761eec41780f30caa1092a76c0710215002e03f800a87f30fe408f53b980a64ee2a75c209040a06149a14cf986ba33e2a74cdd7097115861c785910742206440e888b0d6e158434e814f0ed14d269a49144a9cf12fc5ffc6b10dba2ffa395c6770cf63cc2175c72b05d54ece9d993e8a9cb146406182b3297d4876298921c85b7057416d455b8406156aa71c36125b91fee3fd925ca9c301640bd819aa9bf1ac492354dd8dd64d5aa6dc1fd22f1536616492daa79f05549e7536d8a3e4db2a6bc0c523421e449d254d582e6225a9e7c6cf279d534e00b80dea9a3147c0ae81d0a99f07d491154cd8a4603148b254cb8dd64d62a64c52f0a1d341e0dc8d06a98f460c9ca54c5838e06140f581e2a98706140f59320a9831b3c95754bfa8e21532a5ed1a10f5952ee42c8028a97320a43d45307a4a64c1aa5bc79510254d76298864126b952d6216866ca9670be419f4db38b3a36ca5d4c6eb175245e2938d2fb1ca1108e1f1927108453d5e36e875a806700cc7ab53eb846a1fa49f554a98c6e3942a12c37725314b8e2cb86428e5b4d3c0d791d88c8f4b8c2a543b58daa14bc9c08e830e921d2c0b985a108221cb41da84530c8d4f8e08a819aa62305548ec52c983725092870c219042e0d2280dc18503c132ee15e8a74996b3f0c08a8f7092bf4634068458f92be43822abc2890b1e155a5f8c56527c5182e65d94a915be4c440fd81ef03f22dd45f88a5925920434305901b089a32d407194b0a03732c452c8cbd05ae0af480d52c9888210d496454b1818a3ec2a54d4a919750f562ea83d4a9534c44a5481fd03ea29645f88b7502f232cc229843b088e32f465b81d5196952be93d94ab86ee071c39a8344a95352a4a5554ad86023a0aa55d4ab2592115465952c996ea32d465e8cb114b20b5c15e92c8a6234c44a55c44719654c4698894a988a632ca988d311198214ac52d8cb2a62332f49888cb4a94f03a49a554a5827604a40f054a3a49a358a0e2c1c503c1476e8ed9134a9430274457539d807e4e741d053298e524ca2a4fc3511711527697f8748a9370dac1354f93805246fc7c948378c6220daa4cc1eb25f1525e29886410cdd49160fa9244884f1954213934ca92b195438e931f10f2524e416921b114612543aa54918c461874678548f86b64ba2a46d14703721372a45c63725c149ae261926a80ef01dc11b5349a8ae212a249c80b092621dc90d848d26911d9e06a80db00511bde3b386f728020c8a855c5312491321e3758764963b42ac244923b0836132c9b146bb8b221aea547cb1d190e020454751a784c6191a35dc475239a469c35d5489894a0c7c8da4847850e211a8dac239047601d425c46938d2646d2a43d32106f5408ea439029204608f48125487a90e073c7de5487839e)) (q (ReplayFast.packedGroup 6 0x277c0ae89db088e037c4ee80c51f75161e22989db0ac3008c00e810b2af91236078954d13690e3607889b5071a269c2468561299627aa2b0cd0509bf11544fc448d889e11644cc85790ae61d4c333899708b207cc8ff856b0af2113c321894f135a542c4de438d936a0e340b791ff08bb26f422dc34f12310e360f9816f81e2269a07bc52903e645e2078c9b501ee03c4a6589be81e326d4078816f01ee265c4cc851507c60e3422e86e708b63fc222ec329130d0e36194835b08ba261c1af838c88bb145496091f111da03a4262854b1096515c22dc6552b1a26521c6c1f1131d03de0788997136a03c40b7845d135a116c4a381132a82480c3758999275e50cc3b2835b137a187428a83e3071a15349b5884b109a460c4118e8f07fa263c45e898700720d34a2e914701ee03d40df934c88b726b42bc85730cce26fc4cc86550a8a26641ca839709be428c8978141027a116c80284d707f631ec1ef445dab1605be07889b5133223342c3845d0ac21234327899902de1bac9ab835b1062252c4a9916d26ea3b920b7c64f133210a44a5895312aa1c740b7448d8af215f42b9856b093e12344df85d78dd6514a246c5610e3a251c2718ec306c23f444c7416f8a2a0f8c0b794930eaa212c246854a88bb175c466854513320e541cb845d09ae179c1ef807b0ac21cec372894b1dce145425e89090a960314402c8570f2e0472372c39521961cec40291450dca212c42b892326e21e5c327811d0242030c155956b12ed2016a9b94d713f51b96a6b91451096215c9b887970c9e4e9409080c7055655ac48845d78a8a11822c3c9b50666263c078854508c226d4a6589bf136a175c2a280f10dca0e5486594770a9a212c90d8587130e1b9c1af875a8b0f03c44da85d7072a432ca3b8999119a153442b8815109a208c425921b0ce6151437286590cae20144c3835f242651042768723132e0e3445e8586900b26d400a802301e2037c4668545004e007440289c711420314a0a8ffe900b03c44da8395219651dc466854d10ae20541af944101e2265c4da8015004603c406f88cd100a179c4b048059ffe031448c45d7936a2014ab945878bae161c2c183fc87d30614011801d07d12016199898f0e76233428b94cb0a9a212cabd921b100a55fc45f89d7261e25c24a6c4d707bd22fe28b854d1096486c7578986900b532c0e3854309b6061477a86db030a008c00e810b03d20d6c99189be8dcb150c9078e13041103c64da954f01e22332371c1752a7503c64da833501e11586079894687d3042c99040f191da26d4078954f003a253401195792b1e27142628545125a152c427925312421314662815d13dd03c64da894d098a151426b8449272a24b42a5884f24a603c468b817d25ae259a078c4c5133226d42a2894d0892135c9ca902d125a152c4279253109a45ac425921b0af215ccaa782092406199c1b4837d002a009cac78175073211b474881d307e60e54a968e990caa515c07480f101da4d0c0bb83e9126a55b450595512082066c9b6958700fe13c42b043e98caa13141c68015004e008c00e871d26a2561c50486e50dc6228445f89c906ca0fa49b686b5100954b6506893727be275a816c94d09ae4e5422484c50a8a00540138023003a24b4ac7854b02ea213c9298e6d205a22849dc890ea05b05744e493b912c539b64cc94cb275e38c4816494f8caa26b24a6d54f0a8a266400a802700460074084892d2b1e08040ba958909ae1124ac88909129a05744a78e6d0dd654b49e2559181e64042ac4c4c50a96212c8c1894902f24e8c0dc8920ab0f19543738754aa9f562419785452b0e553cac88202ab1b115c4d6554f802a5634013958f02ea26642bc857308a2199c48c89bf135a54ee32a902d2a9e23b24a7c955133215e42b986672a76253aac8c32d2b135624ac8958d2b2a565cac98a20ab2f151449692072b262752acad591037256344df924d130d5646ac39590ab2714c4963559188962522ac7c395099a14b436792389d1f06e496e81d7263205dc74788eeab1b15cc2bc873526f619acac5c4571329561eac38333131d561eac38918ab13112c4905587873211b4748834f2ae556160ae8cc4ab0724dc1a78a20ab030d3c1a58cc0aaff240c2a688ef120a212c90d8eaeaafb071c922557b80460074abcc10b254955de0fe934eaaeb26642bc85730cce288432a9046aae715e42be85730ad6127aab8c6b1140955be4e3936913f555b60aa815d22de282aaadc4cb0a5e0e54aad54ada95a2b9aa14c015004615ac070822b19d250a2ab5c6370d3155a64f985d512c1559e47b86b11205559635889f6aac738c4806556191b21154507555f857a0e02aaeca15088e351aaadc6d5247155661ca95578daa3a0aaaad555244540860799020a96f52dc1c0555589464ebc4545553821607a2aa8c9d5272a135c4fb554f82ba267aaa6c33313c554c61ca815502ba54c45065541a75e4df27e8c32d130d396672c8fd09dcf0e5400a8027004600744a690cb1dcd24b6aa0892d0a4a147ca9c55418a2e55027d5c0f31f55552e2298920aa9311544ed5547888e276a720ce5d1c81551650e954388a627e2aa0c5190a2654daa9fc1851d1d54f61ca8a0d21962882a9cc3952a7154ee32a902caa73284c8658a04aa6f0e5400a80270046007449390cb1269) (q (ReplayFast.packedGroup 6 0x71c19d81f303ba24449ab86e512060d3c47146e5872a1b9445e889513ae2b9c74186e122cd22f600a80270046007445f86dd06be3abc8f588b48dcb237c51088bd0dc924460fa81c706760e5447889e91386247c3708e9d13be2b9c8b38e828ddf251c011801d0dde0ddc9349343114307cc08546ef928e071c19d854301e21bf49b784bb09a2132437788a124c2452c4f489df13d60d6c5ff48a183ea276a377c37d128e071c19d86ee8ac3251c2a180f10dfa06142b081a709aa4bc49b741a7834e269a2b0c561128d069e4a381a703da2282487d2390606120a450c99501e222841b481f125824984252890f0dfa15cc2b585eb059e4b6a487c395072e04bc1ef48a192aa244435380f1098626641ca8015004e008c00e957b121e0e342658481090e48e40aa85110a96213442788231052494c4938831114227544e383e3018a4c9a493c4c3198a233a487c955002a009c011801d12c6249c461957b0a262474987890e92c755ec4aa891124ba213c929896314de4da44674963a4ba213c929884d10461464abd86a701e2259c4b889c9261e258a4b8c6b126d227524b3d57b073211b4748956f13320f8c062920d0805255648880f10986266400a839908da009c01188c112aa23dc358914512062134748882311ea037c0ba88e3299a03144b0c4751f752556353838d0902240c47188f50a2e0f8c9f080c5109a1cfc66649119222132c1b4839512aa0c04185848292ab0e544a9c4872472253e1799296922303c4476891103e2253cabd894a929f03c426188ef228a213cabd882922922472488c4c3241e24444a5c9c923f224a2488c51311de2474370944e91df057492341a7928e069c4c748bf869e22820d3c1a708ba0e362979532834f069c1c69533137a267c07885170dba130c2a594b9109d069e1c69533034e23ba1c6c6ef131e0e642368e91071a069c07888bf132e24441108986922303c426193e11e4e23b426c8994917f0e642368e9109862834501893727c2213c929822113ae4da448284d913f10e360d380f1098615142a186fd117e0e345068a0327c2213c9298533126e08849b789d7030a4da4482438d917e069c07884c30a8a150c37e853312220e3449193e104424dbc48e81851e4e238a1c6c99f10b6213c92982210a861bf49b78177030a0e3447649118986150c37e89dd123e277c9f0884f24a608849b78177030a0e3447848efab0627aa45fc39908da3a443774895941a288449b86a312091bbe2bc857d0ae615ac24f845b131d161e23a904689bf55944f7423ba9d64b020d3c735199e144407884c3072a152c425884f105a20a492984df259e08ec0d3891d10624bdc9de88e284771cd4667851101e2130c2a592cf09be213c414823b002a009c011801d126a2474651892689bf4b3c2c386ef04760ddc0e38023003a137c48146ef8b0e0ddc0e38023003a0d3c37745878b0e1cd4667851101e2130c2a5884f24a620a4425882d072a267c0d389871063452444a8cc4834f1cd4667852d06ee071c25184a5099648fc0f4864f01d2069a2c3c735199e144407884c30a96213c929884d22d608ec967858726d24a4c4ea46ef89be23c22c3c735199e144407884c30a96213c414823b0ac2240c64f88ee8ac30ddc0e38023003a137e0c294992aa50e360ae935484771cd4667851106ee071c07884c313324d643b184b70c9e07a4074854b109620b48b6839908da3a4439a8377038e4d6425b81e9199e144407884c30a96213c92992cf0a5e008c00e892313f6271c9b488f52932042a0d3c99922da27b20b7c5790ae619ac79b40f181e2251c0b781a7071a137c4f585610475137e1c6816f136a480caa1838d136a480c0b784df02ee05fc37789d689bf26d4901838d02de24dc0788999002a009c011801d09be536ca40810911c22414a9a80f32a6205d480444df943a14a450181d509be2382246c0f311990e361c681a702de55241c68999034e2344079801d01e2008c084816f091a158622989da891b1d4c4cc85790ae627943338655203d0e3619989b4834f26d419481a6867714f41cc846d0a5639320d3c1a7130d08ee4da85790ae61bac3359452834f05bc4da8573003a08ec0d389bf123215e42be85730ad6453c3df88bb1d5e4a8424f41a788ba1cbc1cc816f0a7a11b4295850f136a47fc26986eb29ba4df4aa0952f29f20cec345868f08b211348af81a7285103c6078838d134d0fa61389080871b0fa44da848d071a161c0f7856111fa114c47945618ac2134c9ca88311a2e114c4e24831aa6a05f445f8a0724ce1e8490d8eaf1062286a45fd53508a627bc0be92670f42486c757883113ed0e364da848d03de54d4269939507d20e344cc85790ae619cca658667117e195448888cf14de2304461835f0dce05f49a0875a9223195400a81ef004e05d482388ed256e24740ae89c8917f24dc1a78a21106314aca99448d87d20e344da91ff091a20c4339958322f213ec7304831891a161ea659544891b12348ff84d3272a26642c38831117b4adc4ea4831857a52544188447256e2712418d2b7138d161e8ff85870dcb286c22989f68b0f0d3c2b0d54b125d12368ff88df069e230a1f4c38d136a12342b086e507d223c42c38015004e247ca9a89df02ea057473646e591a20054013802303de23c4a9a8175123e) (ReplayFast.packedGroup 6 0x5be8fc8986823f05bc192811f11d905beab3816f064a216c427925312e2267a0b7d5711425047e94d894b1409038606380f10dfa15f42b5811f0db255dc2be80c70ad603c437e811f072a1b6457381551cf6069c48c8999067605bc48c81a70a8a06e406380f11332038422388d313f227cc4fb80f3084e109424b93a281c324640d381b9018e03c44cc845f065605e421493a32a121efc50080e1140622ec94344298a6e558446f88d511c21494248433b872a2b9c0aa844d08a627b4a8488cc865706e446094bd11e9047e1ca8e831232031c0d381d3133215e40118573003a047c229845502120cac50d88df01e60cec2b08a210cce07eca11433b88a6286c8f1844713aa28040bf81d48657266407881a7018e246408f833b003a074c011845308aa04242b586b106563cdc22391b12042236492888d486570cac0788999034e031c48c811f06761ac400e81d300461bf422984550212134429e85790afa15cc2b586fb0cce4f140fd8447201e4284070864301e6427430e88d8865703c44cc81a71232047c19d86b1003a074c011845308aa04242bc857323c60cac333842911c2208448244298d6210a4460950d11b110a60798821203a195447e433b88a611541ca8e830372281c537833b1392478c1958a0d11ee109487d433b88a611545378a0702fe075422389fa823f246407881a7018e0cc41ca8e83002a009c0ba88f309be27bc0ae8821205e07f446941118d621c0a070c9ff0caa280a063c33b134e03c40d384290222031c4c7897529361cbc8af871f03b9031e19d81110852069c0e980f11332008c00e82630f66042406381b91cba39042f480e129361bbc4fe88d701e646843c8811f055e2592377c5e90dde23845318325119d03864f189dd11a2130c95440c7818e485c49140c78f66098c00a802307e6038446180f3018e3ec23d9c91908a21ecc4fe89dd2936280c5318325138d1ece22b87b28f7b3edc13c8fb48f67098c72e89db059e1ecc29780cb13e227bc72482811fe51ece065852307c61cbc3a686150806208c42689f109864f8219dc42908b2069c0e9842908a604440788999004600740848921091e3974a83844d0bd20cec377c0f31f610cee2479507067606dc29588d11d4a4924aac88c10d4e29bc19287b28dc7123c24645e9818639fa247c52b2951044608884290a56552c397915f091b0d2ca8341118222269c07881a7137e516c0ee832711d9044601181a703a6007408892cf133212344d38113034e03c4261854f1096460c44a448d86fa074c102848c88531b8ca4d85e9091e069c0788999034a1bbc4f1891f11a2130c21480f3265e193c0bf943313851bbe371949b0bd2069c24780f10af206944cc8573119a19aca1989a709c60d744c3448d891a4042371c9ad133203c40d3848f0bd215e42b98667123226fc4d386550dfa00540138429119a2654731955b0dc517a624789990af215cc2f486670dde1ef445091cd126d22860d381d301e22664011801d11423a944f58655034a042446880f320192286aac852b24921a9c8e68905253628323dec52b13ca3a94924934f0d4e0c948aa46ef834e03c44cc86ef06fa24bc49b81a503b2230a377c5790ae6199c0d381d301e22664011801d0dde495c08488d901e6558a377c1a706fa15140e980f113320054011801d034a0424377844701be1ef44708fab2ab91ef60ec88cc8ddf0df40d289f903b2234a2f4d555091f069c4cc86ef0bd2123c96789a70f7a273448e88a1119e0d2c2119507243a271a450c45513891ef607881a70bd21bbc4d387bd06ba1b840bf833b036e451c3dc9183101614acaaf91eb11da5214466448f891e1bbc3dec9f3125e283c0d381d313320054011801d088e1154ab089ff01be042407994b0891f266407881a70dde17a42478a15126e27e422384551406108c470448f8dba0d848e58f5b112222e43de89a70e5e14ac19d81b703ae1d2c247927c8bd31bbc2f481a7133215e42b989e513c622844f586670caa276c48f80150046111c22a89dd01be234406290049143247c4f292cf138605fc450954911a122860ea954713b91bbe37785e90a8a069c0e980f1040a044c261854f1096460c4df92cf131e2256a4689868ddf17a40d380f109862664377854f1096472c4c746ef8ea62794497885b109638c43ac45e9834e03c42f486ef1232146453186dd0dfa0c949f746efa93626fa2f4c5790ae6526c333872f034e1bbc2f48a150a563a940fe89370e96556448288e10d4e208450646ef941e14ac75281fd0e96556447e892f11b21a9c4108a068bd3069c0e98999002a009c011801d0caa269c75281fd2ab204240ba901f208e03cc46088c302ba29ba0eec98714c626fa0d3c1a7128e008c00e81dd241e228495241dd928e071c011801d0bd222f40ee4561802a009c0ba8903126a286c505815d2ae9077644a899901e2251c2b086ef03ba071c19d88f113d2270c48f86e1255a4d3c4ef45e9917e266407889470ac21bbc0ee84b708aa4ebc91f8e310dfa17a4ab49094917f11644a381c7112a008c00e845313b622f60859244912b266407889470ac21bbc0bb81dd117e071c19d86fd072a00542be80270ad642449a78175112a1b6481890a508ea26f445e88f68b0f44ec2c3912e917f251c37786e5896e4d620eec4b702ee)))) (q (q (ReplayFast.packedGroup 6 0x87e02f80671dda141427b8e85043e086c11685650b8239f4127891f1be20bfc73b80451d0e084434e822b04fe0a54740874f0e7e26ec7c6422d80ce3bb410f82170a0a11bc23684f719c237c41278e7d05fe1674743857f04fe181c740874f0e7e097c660421f842e11bc236846b058239bc13d824b049239f46f8855d0b82431c7238e790146045c2ca82250f921e3406782530c0e4b6202fce8900ce3bb410b87e300be4cfc15580bd0552500447181cf1dbe2d7c07cc23d11e9017e3f1827f039e017c07c821f1c96393c12485c519c237b210fc7e30582019c77682ab017a028c08b91c90f12462410f82a90c9a3ab42ab8ed8843f085c471821f12061714756824b1da9087e182821f1d5a0c5c3f440f980be09fc3f182c100ce3bb43068217055602f4237846d01f247243c4878b231209649f88ead0b8a19342bf82a90b3e0d4c182837f06723ada07cc60d042e0aac237846d1c96393c10e85c50c9a1f1c2bf82a904b2167c1a9830506fe0ce472b405f80ce3bb43f182c104fe085c306805f04fe0aac05e8e4b23921e243b680f91d7a03ee122941a81f3141427b88e3041e0aa43a78ec111b23b1202fc64f047a08743e087c90f861f443c7878d0fca399c051811700be50bc8e480cf237608b407c80fb0b72453c1f19353084119362e2864c8fc7019c77689051d1209fc17f82170c1a1f8c0e7891916ea141427b82950e9e2d7c12288ef1e59246679a824516bd241613f890529fa019c77682ff05e23b747388ecd039e246499f82951db2386c39f8c8a9233073c13f80351dba3b347278e1b239224463c687f2920b0bc42838505068523ce122942b28351f8e237846d0b7616742bf4255839e0d4a129ce8107f639e2107c46f08da4f02042c1cf1d11019e0428067041d087e5e982250b263cd2033c06704d2094c283850504aa1f748c493f1047a0d14a7e821f1ce1095613480a504a90b0601b80351cdd083e1788ec6810b24447874067810a083c4888269014a0b047858e771d9a12b401a81cf0fba1f843b6878d1b6a50648e48e051d2e044c72a806711e50b06178808584d2094c15580bd054202148de8e6e810b0aac05e8253041e244416082a104d211ac17a80850fc608f412582491dba3b546fd81cf218e2dec23a8ed08fc709a462642c184d202947858ecd1d6a12b411e8e24841f244413480a5041e0df41bf8085006a073c1608f0b1e023a5c25687e10f1a50648e4811b1caa38140d889048583073c1348253055602f417882a116e902164888269014a39dc74284ad05e20bd43ee8e6f1d0e4624042420f922209a405289190b82083c73b8e851cfa12b433c87d90fc60b04125891f85e239ba48ec31908c5246610789111cee0b9c11a421f84d2029412a820f0fc20adc10f49118a0a141c12982dd068d24160ef812d03fd240e237846d276d23de34c8c9a91eb091475e47df9c361dc43ef825491e701149e147518ea21fc2478c46b094e12741ef8413266923be39f8b8e808f011c8ab48e38b76238a472c319058d238e237846d0b2e4ed2470c6890c0219aa46fc04102720252041c0590232020a46cc73f1981235ea63884a91ab235414582751fc523567f6827321ed234e8789135048e3ea200ec01d0046041a466c5290a5646c219ec33d1ca5230ea1b8a7091833bac7f448bf838e4eaa45bc66326f900560638015087a265229fc53f018d005606380150a7f10ec4ca4015802a265422ec43f018d009e1b3838a802b26544d688cd002a0aec4ae4015934e2334063845d136a00540748919125a22dca5f4015934e00544d680c70ae610cc4cb939310a221f4a4d80271379117600a89a7135a2334063945910ae21443cb887d123214fca4d89bd08ba009a45bc0c50866265a29fc0c70ae6117621980e922a2265a013c0c707320e5c21884330c9e4c7c4cb4015932a246401389b5116e23344d680c7002a008c219899701be25749bb82d9018a17547f54027934e263c4d680c70a7e11744cf91451096215c8c188151232009c709898712ba453c96f894706be54fc4df4027916e11744cf8919002a009c47681750412057416c902888bb263c1ca90cb08b922f630a874c916f263c4d682bd119902ae055812b085a53b2249c36109251aee01e86ba914312dca444557806e155a44ac1f127b9223601a946a8f6712fc9b94733898622da24fc51d093d1c7e25e88ee8e17131c66246ef8b223202309c7330c251b6628a930e85b7130416d4669852a46da333c1f5299d17a63759522806701ec019457d89824db22bcc59120d900be39d802e8ae719a4063456b8886031a2b4c29f1c790fc605c83f08ac3468c2b791d687271484995405d872601721e3c0c7078d14de298870a89d31cd45b144df8dba13a224fc4bf19f5117e0bf931488b7131496844298a56457a213c5272575109639f888c875b17e405288190fb2096a19dd13321b209347d3432b8a5a0eb20eed39b2249069e10b800f004602cc0f3416f91ca05bc33b8679212505be840867520fd047e2b4930081e349a425b923e81c30da408092c08183147c060816103a1031e06385790afa15cc2b5849f08b6263c19880f1034e031c48c80e10372047c19281dd1426272c9268a14823f4b3c07881a7018e246407088ed06d6047c1ca92010946269c0b786a712a5) (ReplayFast.packedGroup 6 0x300496e44eb864a2df446a84eb08ae2ee2275c6370e921a9c9d984eb29162d62275c749064a34241b186a727661b9c2628535059e11142a580c71096460c90d91431e2a13ac278883d0eba193c20f86990bb62f1246acaa1064a2bcc57e8b07157605fc0dc83631be51ede1928d6515fe1a9c3db8c33183e34045aa47b78d4e2e2446a87b722d615f46aa48d58372450c68a48bf8daa1d22439c27904da437a437c163277521ae996805490cb06e40bc923529a121161398ff29037099c13f8fe6900b2354133828104fe3f923f8c04101c9178e62d8c6318be2b342f18bdc8fcb11aca6447e3a89631323e9cdc3210d09c613890728f9b0abc7b846c58a5e12222edc5db0d890ba62b282e88bd7480c1b585eb23521bd43b247c9a406317a3e3cf6b04823db23e1d3cb22811b7ea389140861310ec336425997de2fa45f6883517c9095629886de8447130c97b421d87060c9410e8223211a019e0338c4e84470c941c1826306fa42344ac8c4f20de41a4184908b05e60bc417a903120b6429411187c704b209541aa8fcd0e7e438a10ec383211a09ac192826306fa31846278f370fd241a4184908b05e60bc417a903120b6429401d821d0e7e1f1c84f8259053a09547e6477386620272352c2ef0d491dc637091f91d62055c23480590ede1dcc3b887d31c361564189442f8e6a10ba3c7c15d22d2499a3c5c85b10a221f428c82b921663a9c94187f68f1307cc8ff41d188ea13bc0e8476d86be25e23b5c80522891d4639a83488e5709849df81cb0a1d1bbe25493a0892b1b6c24a931c8d3f135c37593088cef0ddc45f46718cea24c2326c58d00720e82085c0b30215189e00691ac805b091c016459b8c82011a016c02d0f99155e10b83390ce1127e29683ea86370c6c25c446f869e358a212c6d7247510865988b2d097a130459b43b38c3a36e2191d1e706450e5e1cb80c72b160074330843085c70dc40f895008583166c2cc923884f711540ff422d8486318207cc2b718c1033e0ef81330409019e631836317b9017e02f80f9019e0b04116827b00ce3bb428284a90ebe08743e4878d0f8e09643e087eb1d12073c8e48e6706a60df41bf8ea91e32077c1bd8339060e1fc4787427b819e3b1a129c3d3076508b6067827b1d8d033e06780f900be019c776827f189a0a541168e7d1e5a073c39582e2845b017c07c80cf04a6019c776827f189a0a5421082e3039e3a1474084250b5e160c116884523650b8e15582e2884b11ac7428e811cf216bc99a83f310c91086155867b1df1094e13f80cf01f2017c0338eed0556313414a82531d023be40e782e38d322db2129c0671dda03e4626829509ee033c02f82ab0a0a11ac39582f105fe1d3c12984211e923cd478685af0b06073c0a48b6916da24345b882e30d3e514424f8b6b07f611345b342e3842217dc42e877910de1fd411682e30dc2127a210c6fd08d623da129ce851cfa39dc74382110d3a1cfc4b68f8c841b3a047a084751e3d033e067820d0b5a03e42108253039e0f6c5b244219c06098c05e84f7041a140c2d6841d01f2017c5b381cf1d0a3a0473c858d045a00e410fc86f10360e82067c0bd09ee083428185ad083a03e40678df11c1638440e783fb16cd033e10685ad019e3ca41fd8f44819f09fc05e84f7041a140c2d6841d01f2017c5b381cf1d0a3a040678e790b1a08b2067c02d023621ac43987d10f1a36d40678e71014617048d18e46841b019c776829501f209fc62640f980be019c77684a70952087c212824301f2083423782950b96380c70e420d884a08f476340f984fe1094121823d055602f4281846b09ee083473780f91bee3b04863841d1d760fec1548b78841b09fc2128245041a017c17882ff0aae39f47988f071e6a073c2db869d0841155e05e84f70a0616b420e85050e9e3d1410685571d0a39e473b8e870b6e17dc1c7858d045a1a748d24557839e189c2ab8f248c4f083439f858b12662f041fd8f231e0616dc33b85f70d3a46ba212c21f1dbd08b633b85f707f6189a10fc22d043e09fc21285c1039e11b416383070dde0c5c18c8eb50c9a3ada377c30704960c5c18c8f071e2619361bf875088db11b412582491c1911b66fb824f1d791096116821f19c208d40e7846d06321092236c37f064a2dfa212ceb70492381a116c0671dda08b410f805f084a0bfc236455787f62e0a236c1cf08de085c28284f70e9e507c2368e1111de3862236c46d08e2011471a442588de093c17f81cf04fe00d42128f3505e215742d68f0d1cca3c941088149014601648e4838f0ed5109627b85050e9e046c0e785570aba16b40e7846b05e210947848f030e7e37ba212c1cf006a08440a4864d08ea16442128f448c9b09fc78f8e5b0e7e028c02c91c912661daa2d6c46b07a246422abc46b1e623cb417886770e7e3c1c3778bd514763c74228933488df085c237846d0c0e168c2bf422d843e017c0338eed08d616b42e0822d049e3cc417882ff1e0e3cd4108869d04fe073c210829523162dec23a8f1c88433cd428284f70e9e3cb433b85f70e7e162c3128933234908b62e0821f00be019c776850509ee08b470a8e0d04fe073c17882ff1c0a3864108869d08420a54708874f0e7e24cc7c6442188d6462c5bd84751c1508b62b280671dda085c2368471008a01ac115825d0051)) (q (ReplayFast.packedGroup 6 0x34f2409d3831025235e6c78d071b19235646c8d2511ae4b3c46a48d79a4a487446b48d9866a3494689914f2306212c42d8d5891af0d2c65c48d59aba341c6ad48bfa14e229642481c0908b0cc407a46f78d061cfc38040f5970e211407a881a8ccb0d3c6ad453785ce1cd437b4375914a357207ac0f504421cbc45f884515fa03d42a28d3d0406497442591831a4a2354a1983751d661c1c91581b70c1a303c0bc8d59002a069429b8a6f0cca4e8c6a448d58e5e14c490e874b06961a9c67a8bf90f3233ca45fc32901e9229669294e3181d21ce76b84992165211619280f48fe31a9ca4b40f59a7a1fc407a8b871037356c1a78d2481eb344c5c38afd01ea21143e5925d109e494c414884b251613144398d590dc23ac462c87812566206c6ee4873a4063572433c4130551211692e884b2436356c38e87cb1aae561c6a484331a611f2e1b4870724ba213c929882906663564758846918b24ee4127824714de07c4167906f20bd03d657e925d109e494c414884b251605f426287cb108a219c9978d5d133626749018d5926aa34c40ad8771086603d46a448678a3230d461d9203186e3b6c5f24845a4ba213c929882910964a2c0be84c5108a4cbc6ae899b133a10dc9018d491ab203d49aa815b0ee121169298be5277230ac2258a6e81c307c4070481b85ba19da3e7c35f098a1f12092c72304861f3c09247f195fa2e1c6898d3d0a624b1c6ac93c923f1176e3e585db18391f8e8598c6a8f97140460747c58eee0e042708bae8f6f153c90f955e8dcb1b9493447ab8e6a1bbe0e3854306ee4d64377916089bb0d740bf84dd11ae216a3bbd1f524251b1615482a1154a4892343c3f10679191e8c9890e8bdf195438e85210c3a0f8ca498827114a4ec22d9cd4d1ae116c626a81ef030a06d2103c207210d156626286468a231cbc92482f989fa0d1a162d12521ba09247d441db8dc209f2064c0c904f24fda064d0c304fe3f72030c33100630b3c018806119ce18dc9f9405b88c60b1c0a3403183b600c40258837045500c6018805b03b60b3c09e904e80b7076c09c82c5059e018406481db05f243d4018837d0ce6044c7be805b01920b3c03081db05f243d416280311efa093c22881bf0c2a02f419282cf08b2115c2228687027a0e2c1ad85b2858b03240ed826705f1016e12782c50ab100c606481db05f209e406482cf00c20c940ed82f921ea16240df8615017a114433981130b6217bc288803108b2115c2228687027a0e2c1ad805b0b6732246428ad11906319c1f1851502fa100c413928b062a4f9c36d88a9191d016e02d85b310cd17be03082cf026e09b483545b1859e09041268873058e14461368f9685f30b3c62682f90a22447412681391f351446125824902723e9217cc2cf21ae431412781391f15076e19282f900c20b3c67495070666313428881db0fa5144662682c7059e076ca2544eb8e5e0d1a17cc837045600341928233059e032441b822b009e462c1be82f9189a0bfc362807d2a56426217cc2cf00c2079640d884521f1076e0f8846483833d0c3e282672189032603082cf0d22032409e81391c5e1f8c0dfc1bf0382099c14090b68383430413a90b0837f09e41438f0481931a443a4845700c20b3c40280c905fe1d2447485ef189a17043e940c9859e1a4403088050e920df436a807c80c322fca4d81e50e921b5422c80610f6d021617691b880c3526c0f280850a5e018446a40858e5e1d34424872f0e9a13ac31480c904c2003c00f8ea302ea02143e5872a810b021472140c980c2115c553409b815e1fc2030c217064a144404d81f105f218d43188629293623643538b7d00c2248c4828bbf249e4c2c5d64061864a13ac288809b03e20be446c8b7d0d4e18a4a4d86310c2a34241be88f700fa16c45c88615098a0d8c3738a63019201845e440c994c618a431884c5042e0324494924f261623ba064c6e706c61854030c4670a2a14d42a58df31096213427784f1037e07048c1921b107a208c20181db0eba0e4406480610b6a107c22289250eed16c6353949b042e24245ae8b530b622d64927930b169d16c623386e7120e145426285350d664fa435587ab10962134427883d104620a49298eb10e1616c402e847507f923de46c86a70a5e492246cc2f9293618d4288832511b22e5c28a88f706662e7247bc4c517422fea46cc2f9293618d404d851103e2236447b890596a2298c5e148f78a2a4eca47ac4a129ed2366288845711b123be5da8ebf176123661998bb485f3026c28884eb059e115c09e8b7705f241622b7cae904550be63a482f9070a42f204dc51109d6026c3a482cf08ae236405782610ace15bc30685ef0d31236622b8749059e2ddc17f905881370b3c1c584eb0c52115c04d45118a2222fe31484571d4613ac167809b071604f445f409b84c221241c28017001e02cc04d8146917f1cbc1be838b00fa429c17f82f1252e1d2a288c4eb059e144445f874906fa4b741ad90bd07160be409e905900f9144645f85110e9117be38985ee8a23144416792db11e91446353871e89d7085c19282cf0c6e1d2435392db091e526c728825f0a2214bc3db88d509d623644778d0111eb115c61548ef8c6e1d24353929b1aba0d8c96e48d98e921a9c46c8d8f2536309246cc7490d4e236438f8c1c91b31d24353929b0bb7) (q (ReplayFast.packedGroup 6 0x1bac9ab890f06b621a41a78b22872f0e641cb4925924a0542493c661018d249637585d726b2198432e865f018e243c1a78951245a1a7c618490f8bae198406387350dd61b24963883709fa2ae427448d98a563cf2398c73126f5230e1a78d1a8857198c6884207869e29da0f0c50703c1054619a88d9040e0544269837d299607fc8fd85d882a30df4a6581ff065245e427e84fb09ee0574239903126f6134c37585412256054425c85c3085645dca0345338d9248c2103c2070a664b3c49245338a66081e46c8329040e532c0ae84c124ba4f6c48742079186532c1be82d9040d17b69d485ec91b3532c46c4533a84a176205ac5330169249655d8925097a361ca1e492583722c341ae891e921f213c9298cc51809236646c890f15764a840dc9299259e0d6c48fcaf325562bfa487c15d25324b3c1ad8869180a05f44418c111213115460448d98bb6176467c8613869e511a2edc34f182d17661a78b0482bf35640af8afc86eb4a1412f861282bf12442ec837502be4b3c68945d99ab22bf42ed8377108a124446c8d5501ea216c425882d0cca46549ac864f0cc212dc6a485d92685176e2ed8845092223646ae8d5510b63c9c48348d98dc61992422cd57053b356414e802709222114484890f123e29bc4928c0f269603a46ae8d1311b2557c95b88111a921e4c21a91531a7924962488027053a2114484890f09aa303c0f791fb0cc9247e221890f123e113c69e8d5d1a92303c46c94a71dd1247ea4c8c0e921f4a2453782bd2592344a484c29d108a124448492f1181d24269678d5d1afe3162422c9091aaa14644228d12921b03fc03c4909864e0a72474c37704750a7614e8d5684f709ec52d429d95fa35644748491053a176c0af86ef0dc205f46ae835f281647ac15e88b514de3d5c22189248ddf071c397852b0a7a0ddc93a86ef22c212a437a8435245d057e60781b902bd23a657e8d590bb623a4483c2211a2523a66898491259e0dd66ae8c0f127e316214ecd571ab20a744838523108a355214ecafd1ab21244013890707e6176c6aa925d10ae1e5c1ba8a6f057a03143db915306b603a411d8209040e3f34071829d051e49c21bacd55120e0dd468992a501d20404474864f28662492474d25d109620b48b68d4886eb009c6aa820306ea176c2488027034a1cbc3c58be48bb7176c6ad47e38baa3b5c24c8f108bb70d3c248c0271a490efe127897283c74f1c15140978c423302018c8b9246e4e4a013c331170e176c01389091a7a00c40e3836903ea55f40f18453031e11642208a6f018a0efc04b8a8f1ea100c62ed8027121234f42488453091e00c4a8380e301961f8a248c0270bb6242469e88e908a6243453780c5121e0b2c248490f804e176c474845324de0e2c1b3890e921b009c474891f06ce0b3c9378d5b121a303a48fc02711d25402487c90f185523a62ed80271212110422981fd14de34f45478c0f29ae35223f1ca8f127912460718a8f124d0f8e17882a2826b0034a6940279aae242469e813514de031401385db03ea0da48a584a50cce0f8c2aa838b25f60a3c7e643e394de34f406288e8826b176c013957d026a4b6a013c02715f90756062852307c64684a8840279aae303c4848d3d0bb6009c0ea87e314dd0756a4d81fd088624b2013cafd1ab6355c01389091a7a176c6078a6f123e05e46ae81d5115a344a0eaca6f065a0754698843b0922375248fd20323c61f8c61b8c1d24ca2f923f1c17903aa247a013c5db121224a40134491837214ec2918490804f07f422a8dc718561f8c48782c9004d24b633690a3124b35744928d489253176c0fe836b0e6a49e49008f3709fa1bd422191770689249e04e8f50924b19546ab491f9a9210ec69844919ab212446a448e98c92038c7e4950691ab1bac7c78bf68fc734f43249491213d176e2ed8b868f970314a3945db95fa1f8c2ed88e91aaa1f2c484925d10ae1e5c69e803114de031495280e911a923a63f185db2936242469e8d5511d2355c19989091a7a148c6ac8bfd21663162474d25d10ae1e5c90792a503e203a453780c511ab04740408c5888c30f0423045db9aaa1f8ca4d83250bb51f8e57e8d5b0666355419288d50fc61f2e3e58d128fc7242446a83251aaa34f492e8351109e494c291891f29b229bc47487e30db231623f1cc6b0fc6126498649238b6a01723f1c7e31a2d247e48f8cca91ab2bf419288d51aaa176e2ed8d5c92431424285834291ab355496792030e6a0dac92e884f24a620a43838d5b11aa3cdc9f58661018e10bc1a88d131ab2119462c8eb108d20b2c11490ba91ab24246aa92cf240634f429188d51a25247e6798cf11db631323a5c4f90a121d2a48cc1551449243e6e48dc7115a3602484c909088e34c2486c1b91aba4934689490987e6241e07a8d548f6f130c3db4905844e33aa47bc5190a9923be1a88db691d3362c9dc8c9c91ab35646ab88459db6316240dc2cb071518b60f8838a81eb03d45c3422383d6483a0b1c62d277503d607a8d3d108a23540b1881b0442303a0b1c5190a8a23a46928163181e344c6ac92f929320ddc37094eb14de03a4a72944f069e32e435394971ab5058e111921d0a621cbc3a586a702c60d2c66542239aba356c6ac88d924d5058e6ae8d5911b2058c11148e9ab26206a46cc35f1a25235642280f511aa) (ReplayFast.packedGroup 6 0x55c092416b818203bc18a816b029a0d3c194822d02fa346a116cd1b24ba213c92984c5033e212c945835f0f9e08b49f3414d871a05320b5c0c101de0c541a7953908de053636781c708d6150c397816b0a5e053218ac665120e0cd457e817d06be1b9c6aa87cf098a4974425884f2516494c18a819f04863162275c46b154a467a077c0ef0182532c197873b2a7a35740b5c72f038e2ae42a1852f038e11ac397850f23de432c02886c7099a19bc0b593990c0a2a949278859005202e417984ea89ab4dd42a6432fa99616e20ecc3a7090d0546060866481df03dc19a80ee829b432c206866e81df0fcc06094cb01de2c1c1948d6524ba213c92984c51a3a4f3c66240ef81ea376a060c14d064e0cbc48f8d1909aa241449b8151091a123c197836103721b9c2fe934702fe1e443d6882722ba03046b387230e4a13b41b08905065e147c0ec86531a9e26bc4d984351a8603148a9935b07fe3c8407780eb02b24ce226ac32f182a0d3c1978905029a13540f78950829b252c0a6832f123e24fc1108c14926f0cbc53a8905069e0cbc49b81f909aa25469118d6c926f24dc4a5c32f1606543c0a8493f865e346249bc905069e0cbc49b893f0e5e30540a994c3038e03fc55c85b0927f054c6238a1f298603fc2d8414d82a20cbc0a68b02926f24140a8832f126e2c0a2d8c1f9030a488422180c70b6124de0a68d190f7630520a6c34f029916c6043802902da16c2493c4fd24b124161978905069e35b41108327126d24160a88905123e451442b88151096460c197893f1296346449389b1136a317c1af944112a20b3453a495182a224148a2835f065e215c40a8d6725be317a4a5c151069e0cbc68c814d160524fe1a5832f197d247e1a7832f1ad924161978d60859b054c16681eb038e0614910947f1dde24140144151865e05446b74901915a2bca46ec34f187d236e1af8d1491730adc631488586be299a441c0cb14d9125e00a8028871f507453c432f866a125c1c7832f291612321c7c5d906520cbc24b815108a6220c1a78d85029b14e426084671a0205f49b486e706be24d43d087a324a620f41c785912516486c8b593e7270e05341884883869e373a24bc497065e1d761be948b120116e61a78d70892f125c19488c2892f05442dc8497160a3abc45c9237228a2bfa24bc17d069e4f646b1432f892e4a8419745378202530a24bc4971abe05446b584bd0a3e14dc609938f0652345a29bc32f0a6e0cd45804537935226ac0a88d6b0e7614dc1108d168c230df41af8e09180917f6373915a892f0cd424b85fd02a22aec0dc86110652247a2fec32f092e1cec0a8875d0bfa220c9ed83291809220e1948d148ebb35949ed8c188d6f4c4c8a640d981b24d7224bc32f04421adc24b8af328920cbc364834b1a2a299c6579145292e215c687879723c202046274497865e088435b8af3065e1adc1a5815d04421b2468a8caf228a525c42588571a1e20b440a8c4f0572220c1c08177092e0d6c9a180e9020249b468846b7865e1cec0a885b90bfa0d7c57f914510ae205496f8acc8bfb05740be8883134a268429b45b9960e05740be88831ac913ce0bb93d888530d7c3bb432f866a0cba03bc4b923ce01da197c32902a2119c1a7832f1bca2cfc50c8a171a2e14e4214414d8b721a7426085390a3e119c9d686b70e4a22143ae87eb0bfa0b940a684f28a6f14e4233842982fa130437393690f4220f41af928b27ce16e468083110d3a1e8c8b5921b0a3e10a4909432f869e2c14197834f02a235c429b82bd1a361f9e1af930726d11d5e0cd80e92a2914de29c851f08ce28c446e88db14fe13049b4817d1a020d7c373853688430d7c579432f8eae0cbc1a781511ae21084a878b048327064c44791bf28c1108621087570f76176a087c6e70a724e5c0bf810e8eaf0cd40a8834f1ae2346c6b4815108421b9c1af84430b661d6c45a925326d22c1229bc7a10f464a2c90d883d22d64f9c18887570eb616e434e85fb27591086194834f1ac612f48a2884f24a60cd42108d1a88531c949d64421ab0a2c120a8c421064e14dc49f8151091a10a43f38d1888531ca42148d668fcf14dc49f815108421f9c0f781f914ea0af49648c14880b11d4202439983de4be21bac9470e520e5c9d38637106e13e41cc922706ea514a4a3c6c11d3d14de0a885370a3e358425e854b1096460c493cd19229e305229bd4af127e14dc210818502a252641bb93430e0e03a44738947097a147c2a588570f2e21348b58a751ace454ca5f8d43039e297ca4b48e791ce249c8ca49479976359a29bc1511ac11086967842086f30de429b442182a22c0c21081511a32054467c8c148843251c0a8842108820ddc0638735038e4384473893c928f1084377893e92674d64499892c927f054449ec34f1ad91086210893c91cf1cd4473442186ee054458184210a6f064429b92a4884305740a884730842147c6b0854b109e494c6628d18927b054449bcb03182a4f6c6b049358a3e499c90482da92671bd48bb4925924a48fa498c5bb275246a2317c8a90c5e4a12497c0791ddd24b61bb916092534d64492c377096e4d0a1a4c377038e0d22487d05f20fe091c7b84151866a0542480c34b01cd0e667348ab882a3054449283990d921a9c0e985d70cba197c1cb922d25360d3c48043998d3e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a41a18d450e3610ec8a98d511a9a524c3c843419c6e0304582940b1a35048600c801b02be0d3c1a08a77182e2c140ae92a501d203e46308a2501021e9c3c98120868319cc06080190036057c25f834f03ae1b7453b89b713762c1468d835f0fce4da4680817d078e0adc3d0877b116a4a2c44e92e91eae4f9c38487250b6e20920ebc0c103ae185c1be92890681075e30b834f178e06e41a785e1289a07240eb87b924a62c14338c0c1097e19960ae92d08683081c1a0834f01f10d061a786170b724b3c1a046178b720d3c30b8c168c9b05743024617a59e0e64309c01b06fa0cda302d20b09324d9a2f0c0190cc9176e00c9197181d006675180188aff0d8c9b0453f8b0619c2274c4ab114113863fb80c086931cd41a444d587f61932249c7370d490b6e28f82da884f009c5d2442590b6030200dc6fd00350fae32f865d0cc2031c2bf43c782fa47aa1d5c4c710610e9610a906e871b0034119432f92fa32d408c9518824b149c26482a9054602bc41f401980324d3a039c2bd182500661a7807308b229dc19781250a4e4abc353834f0182006407c9438865f0d3c09281ef182d049619785d9003204942ed432f869e0cbc29f83230dae3a0c1d38d38865f0d3c68d81f3018200642ec834f0a4e132430487b1116a20ac90984f109c213b453b838d1a8a031419791d4871b297469c4019869e00646b84323838e149c264853d08d60b9c0c883730e0e03bc39b925a824b030426381b90f320d84353931119c903be07786f9064500660398527099211ac226844108a6031c3238019255e05c436b86c3179a109c0928013244e1104063844d0a7a1a1ca2986f5091a18ac1534117822e3d82092c441018e114c264844d0a4e10945e68013085d01ce039834f1ad101ce03981ef03f20d3c092838d057a0d0460b438d949629fc71b92c886834b2468d412580e60df40f781f928cd01ce0398019069e35a41a782bd06fa044c092843b1a71049633685b305b2448a039c2070a4e13242278455028a04f432380730c924164a8340738a4e132436240198a4e0df409281ff0f560ddc0e387350a4e11ac03983eb003104960f98613069e2c1429384c9018218243dc914f182d030609280c0865f0554a0883fe824b3a8c092432b8a4e1eaa039c53d0a4e11ac0e387350a1e0fb41f7837721c2333c26481931bae00a49a1807322f63fd436b83aa86230bb4919419382e60caa0a8c72f03261ada060c01b01823562092c01b127903de15e8a7881df45cc1a0857e8037006c07b80ef0a4e5302077c0f7003603bc36791d902e63a0c29384d306fa4d3c13d81ff089e04f40a2864727320aa424640f780364a840a840258dd6134c7c788cc8037006c3ae801b01de0304194802501ee049418891ef02aa1e9419794e316020d8428c94e309261e9490392df159d0cbe0dc8519065e0d74431887715ba4b7c5a0432f8c2e2c4a188d1ef02aa1e94197838d06222af45ef925d05724a02188c51910c60c4455b432f8f4a47bc0aa8611065d0e3668b886315890cbe61288631595049607b80250a32049460e8c3518762f941af831190264b7a092c5190a9a212c8c1914f1a2503de3949273066a4a641ad80250a3203dc0dc851925ba21dc59792df15a503de61a8be515824b7c90f8546804b0ca40128d55182236540dc87a501ee2c3459a8b9515a903de0dc8179280a47da012c72924e6355200dc32901de006c060832f066a0092018c0311d5d00961a780250ea604940dc83610392075c8c187bf109622ec07b84cd0d9e23dc1a781c903720d840eb87b90ff21d4c1be86051b261b9c1888dcb05ba12046e9935b02aa210c91d40f78ea60e3426a80f6824b049446e4025869e0df410283c70cca00945a383a51bc1009636784cd069e04c4375869f278a00944fa84e8878f312c61c86cf099a11ac09886eb0d3e4f1401292b5013a46d43bb84e8865f0cd400d832f069e0f1ca2692dd16090f1e54b8ddf1b260af4964432f81de176a012c4cd0d96178438c401b86520cd40a880ef065e006c2378025069e0e945824025824a006eac586eb0a82133423586cf06521c6419a85e109d2006c0128195078e19842eb4777842622bc49c4751a37e00a412e8750865f0cd419743a5a9c64b741ae8d9a824b0d3c5648c23024a312a197c0ef08de176c19481b90a320d3c1978b3f16220d7443b92df15b50cbe1a7918e81ef235c60e40ef81ee4a840774051a3de432c02886c72ab2134c19791710e321bb49799272865f432c36384110e9103be06080ef01ee1994197834f28860ca471b86cf1d0647640aa8a77074a346c1af8777070213c440687af23aa35121d2c3a51a71006600c915881ef03dc07780c10f120cd490287cf06fa08249078d128f9f48141af8a6f1aaa03d49c98857102a51040928ad28f130cd4077837d0412483c46180f708de0d3c0928b048c0b0d3c54b44d59d5e0494599438d869e376207bc0c101ee053419743158dda493c8b99336845b13548b6416b8752121a07bd4cb1ab903be06080ef0f1219940f9854308b2134c3c48527038e03dc275845508d615ac22186cf0c8e227c741856d075e139c343848d282604fc15340ef81de03040b58315029a0cd42ec4125a4ba213c929884b24364a2c26286e706be05f43e7886327ce484c3fd8311033e) (ReplayFast.packedGroup 6 0x2b3206cc0d9160e1cd4060801915fe1e2c56640f795e63b6c56640d981b203dc212884b23062c1c9678d8281ef036407b801903a62cec1ba8b3481ef030400c837d03a6080c65240d98bb20364565837515890366580872f038e2ae40eb8b0680e72bfc00cc0c100360df400c81210e7601cc29d81b901ee4a240af8467097e147c14e827b02f219c443481d110ca543c49a87a10f4e0dfc35386ab091a0e6c8c1887d246203649998d4707f60fdc404867f0d0617ec39385cf0dfe21d441e841f0cb509ee03980c101ee09ec14e8d7f06fa4a24566427b8182006400d837d00e6048429580f72512057c25f81d308aa492c353830904f64b3c592429d891a006400d80c106fa01cc09080f72512057c14e836110d2123c580429d891a04842478d6b0242123c060801900360df403980f72512057c25f92cf2462345c353830884631f7412d40f780e603dc11880c11afe0d84339801b00320a744348341064e2b321a0c0f700e6030411886730036006414e810f1afe313a118c07301ee0d8400c801b071e2114434810f1a2e0c9c580410f88ce0d8406081b90bfa117c66f92c90bf61a8408741998a3e148c69e40f781ee06649678a7881ef066406080f70ce6006c00c829d097e0484039823124621a9c53383099fa60302118c19901ee01cc54092c90572295a0ccc0f70462123496786730036006414e8199064e2c1a118c0f70462123409092310da61cbc295874d128e4874184427b84f62c2a184c12100e60af496480151306343c3178423085508c603980f7057a4b2468e419980e604844328821018a1a9ca4b8d4681ef03dc1c78a7281ef03dc967838f1ad503de03981210032030400d838f108a345c25f86e1229e4b243dc82b710521c143539231195101ce07b8199121212341318231024203dc18486730036006414e81990e7629040398c09128a25042238c0b07760c9c6024231891a03dc0cc82310ad6302455d81210a560c24339801b00320a7406080f703a21a9c33784d1097e066436e853d128a25044a18341180a0bac8a68bdd25da335c0bb835b2626141c962423181ee0664520830901ee0664339801b00320a740608abb02ba08c45ee4309871e03dc60981998242465c0cc84550722006400d815f0f76264c4c883411a1908c636e8a250baa1dec44e8f108333071c09080190036057c1c88231071e08840cc88cb118e0d04533419982421cbc06081d10d661aac353815d0a3e1d4c29582bd0fce34344c089850cde123412a8d0f018a0664aaf835b08760c241a28d1105220a5c32a8fee87230e4422a8af6872304841188af7144e088457992b708762bea118c2310242006400d815f071e08841cc4231871e048458f8455145a030400c801b02be12fc39d82211a2e0d7c246826322fa0e443f882308733345c4d489ab06810e4647d88f91a2e0eec59340f7824214ac07b9485071e0e641c88121003600644228abb209a07421ccc0f703e604841c8929508aa458a1c8c0f708aa34ea1c7c6e302410666062880d101e1ebc411925315de47540cc85cf09de06ec0de86190015074628f864d018107267288707229903de09081d1071e123c0e480f7073201cc520438faa0e0e3c15982b51482232453981d786ee239a0e4c1d10392147c09080c1091e45f40ae86050d4e48c407bc0f71ad5047e08f85bc83a30744193848d0242074496781c90a3e1cbc29580c106fa123c0eb835b044248ac56581ff149a057430286a70cde095416c8297259a351a0ebc121091e074496780c104422b2c5268c450702203c41492530fc62fba0e8c48d03ae0484397852b091e07441ad92ef0e0e306491892750ec6394437a8601286219ac21d894883a304840eb80c1039212fc0e88a79073248c452186a70461074609081d70182072425f81d1073248c43538c0504631b842f941d183923474090851f018212fc397852b0dc217cc1c086a7101a19bc12a87af104618546a380c50806074420041d7891a072428f81210a56030424781d702ba1814353866f246229e406081210e5e057428f86050d4e09549188d470c2a3474062851f26d205f43d18f1b0f1d075e58386ef1575072609080190036176c0af412183ae04841b085e110d207241a78327160907260eb812106c20d3c0dc80c10dba006400d837d078e4a240af81c908ce21a48ae8b110e4a1c8c964810f8bfa15fc2db8f4710521b7425f87050e12043c35982450722019465b87d504610f1e1a78d1b02420d3c96480f914ed0eee062835f0a3e030425f86dd0be645fc1c086ab1016203490d87af1046484c7ab84f109da3e3420291d4868303040ae851f0c0a12fc36e835f0fce4da40be83c70f421dec45a928b113a484c7ab93e70e121c9433c85af068106b689581ac82430d3c09083bb182e26e49a580ff02a616c21ddc121069e0df41dd8e37182e07bc16c9086877704841a78a77182e4bc42268d4503ae346c9a5835f01d203e4a5b915082430d3c0eb875302420eec60b8d69088607cc3368d4d21450eee09080190036057c28f80c1097e0d3c0eb86dd0ce6305c4db89bb160a110c0f9815d1aa24d9c9078d1b06be1f9c9b4817d078e1e843bd84df116a4a2c44e83bb25d24f9c7588725068309144124121869e075c090834114ee305c6b48d39038e4a941b982e7088e)) (q (ReplayFast.packedGroup 6 0x29022b5c0af05261c8229dca69003228d2060c0c1171501a6034806c8a470e2416c44ed9a4e138600c8b8889bf16748d5448d89464af2237c4c90c8d0e861fd83a088bf110c2f6442b8b764792212c25d1bad108e2a194e883d3375c0f444218cc2031c32f865d250a155c217441f895214143af4405a33a36d204cc06b008204e404c43f78226041a1e6c28d05a90f1e1e8919287670c8425c4099835602641e683d90b4d0e8601c895f07410ec6178833e872316849b1437f885a45da1a5c34b15550b0e1618b9082d305a46b2434f96de539c5b8434b95622ad4a738ab281e728d40798b8485af0b5c6dd430997561ac421341d1aa3e2e2a04bc1d11bbe025c6e942eb97a251145de42d7876636aa0e8c1d119ee187467142cd88ea3fea14ecfb31f8a11d47e5420784c60b5a0e8c61f0c4637420d2c243215d05a632a8d4a8197006406180cb1509058e0dc94a31a29054600c8d2282632a0c0408c7481f334a432a8d2281cf006469240d9803234b2060c0191a51021e00c8d2a80cb0064697401b95ea00661be80190696039cac04019853a006c00c8207018203640b18927084a213c28c8169010e01940cb8ea3258a057c1ad815d19b613842ac824f0bc5036603280f902f206e410381310032065c1be81690406021c060801b034a03641ad87ed258a1c1c394801514e213f42838d3302a2057c0e8878f0d4e525c69f415185ce0bac6d194d50996054206cc0f901820df400c8065032e05a410181a502f206e406c91f681f305a407c4207840e0a769678086840f0d3c1c880c100ca05a46b8945b182d05a6043801906fa01940cb92a5241e04cc104416380ca065c00d86a70daa1c7c0af414b9d46057a043c065032e184a039c6a70d624abc422406580e60c9c04384251096460c0a5914f0372215c40a884f105203040328c4f06960d3c68d872f02c6345c6bf878b1a39058e68d8caf130a2604261837d06ea18dc1bd8d1d06c2397c3ac873302c60e043918f8d04964a5c17890ce8297052c04380c10a3201940b486dd17ba42cc609416980e60c9c04380c10a32019460c8c1302d23b6c5ee41698e6a021c03280c10f162f7a0a5c073064e052c3a98087084a215c40a884f1052212c94580c1098601941be861106f60e0493593bb0e660d2c60b86a701ce18dc337929705ba30145ee82450619052e0328c1900ca0df41a7834b182e0dd4073410f8db61d82043c073064e052c043807307221e9400c8d150032043c6aa414b80e60c9c14e808706960d3c032807300320df46b180e70f4a0dd400c80c127aa06e400d8845097e501462d87b51abd048633a870881f30064608408780323044032c07302420c2407c806506b60d7ca628a670442081a032c0f900ca0aac0a981c701821094427882909864eec36e87090b0a1734425921b25160df49358f5725d20d2c32786790b5e1c6c3928723157205a4110801502a6039c0438a4f059a3172043c015030a093c122814b03d64884a61808708c63db20a5c8cb118e052c5334169802a061453b95811ad207ac910947f010e05a42288eef0d3200a422b83b102da089c02a40f980ca0dfc03282bd056e0304212884f1052130c9dd86dd0e12212c90d926b1eae4ba42d7872501f21e940608c5912ae256c412406581821094427882909864eec353818509c20d6c1af834f069653149a180e9064e22143e58d1b080a32ba031c06500c6137a184c34b02420c2403943bb818e0404ac5857286130c240c28019038e054c00a89a314e207ac910947f005205b495c8d3286130c241108391803211ba184c0190226030406c83910f4a030400c811301b20e4446d8d1506fa039c0608019022603641c0880b24364ba438d9325101e20a40608019134a26846aa84bf07760c249dd439191b60e04405921b264a358a0b4c08d02d104861a58120815b038c29680ac871f4e64154412180e60c9c0908073071e52641c883c714ce030428c8a731db6293a1e3c37d2932006447483c7295602cc00d87a5108a03a421288570f2e030428c84c307ee345c15e91532a5202f40e7885f1d561a9c1cd8405277e0684663853108391016a4b8d0e87ef0df407380c1084a213c41484c325ee1a9ca4b83f7057a0adc62e43f78182109442b87970a320fdc76d915318a90fde6a08cdd28e50f1e28c80c1069e4d6436d8d69073342cc6304391838e1cd41bb90e111ce5264103837d2932006447480e9084a215c3cb834f01f234e422491511a890e3e0e38073030a0df40a985b90e5e1e9455c838f14f207ac29b947f2442031c014808702da4ae4073921d1dde089c435438f80e604842dc8cc31172109442b8815109e20a406084c3030a318c68e92f728821a9c1ad94972686351c1a0c0e90f95048609092cf05390c2635382551a7d04860398019024252646b24121803234541a78121053a0df400c88e901d219dc03980c10036357c3058a7118b6358c3d28845097e1e0444c879322a634fc17a9496853b00646b2412180320d3c6b289a303ae358a06cd43514e101ce95180c101b21b7409080730a3242cc566427b8caa515a090c01906fa09ec10180c10242069455d412180e6109442b881504f6036455d8a2706c2048213dc27b1602115c57b427b80e6109442b881501b200641be8209241e10845138121a882) (ReplayFast.packedGroup 6 0x640f881930f5217820c9d261094a0da496083250e561c1c0e384e701fa064c0b98acd04f60bfc17a902301ae183a13dc16b090e464c026902284d70d44a2a884f1052213445384c30a3214d435894df0e821c040e683f50a7d067612690c480ff0efc234406f86a22b7a02ec05d04f601bc0e38eb31a2e2c0492e884f24a64ee462e406f80ba09ec0e38eb31a2e19dc39a83710e0e284403f819d14e605f4a55825d04be098c33b82ed06e21c1c13581f10e360384078926925820bc40639177094a01bc6eb93d90aca3bbc01382a90326190a0cec263145a23f40f8871b112a1ddc56b407f80ba09ec1b8861703e229ca02ec27b06e209ac1d2833300fe044c28c8545064a03dc262925d109621344278857104620a492987970dee05f49dc819f033a499c655896f12d225ac0aa8845191a3ac437091f9099645bc2e985cf0d4e18241d58c9303b213e41cd80c507fe10048b2805d0cf60fe464b869b01d2198c1e040f78ac62c4203fc32501ee0e9477288570f2e213c92983330ec209ec1b886af00fe1aa41c4821c80ff3b944279253105221348b5882312ae317c627929302fa11a437091f91d62211403f811b293e4e241c946a984f60dc41d28ee5109e494c42b879701ee0ccc19286af0cee0bcc3b094ab04ba214443e8829109a45ac62f9293108a1aa407486df039e40e2357c08105761bfa354c1c70e0e044c9a18925094a193c98f867f0d021cfc81d914903d2064c63443938d5e1aa42e7839318a91bfe26281230f86073c3ab43a584f603dc3b083a524ba213c929837104d61464199837914ea1c1ca55867704be097417686ff1db64da438591f9118a21140aa86a714a611ac0ec816b09964a14a5d46ffa4ba213c414884d22d6146452888cf14fe42cca908ecf25261b6c0aa8a7d0d4e2114265816b08d621646eb86fe874b4974427925306e209ac0f882c924ee0ccc3c8925d109e494c1b882c9064a07c419983a524ee21348b5826b0ee24a4c3c543a586e207c41998325074a49dc164826b0f121e460be92670f17211438394ab0cee038407892692582498c12e82f1018e45dc252806f1bae15940c98eef19de0aa23c4c1f106660c9416489cf18de274433b88950eef0bc417980d720451dc692e884f10520dc41358c711b2e274c4ea95211d9e336c44a81551b0a1a9c0b588448ec352bc13d475f86a2313230bc0f10c2e52aa311c6730c45101612184048e670fbc9bf464da53a094a274c01928bd11be293846e8963009c326441b896213a21c8c41b0721155e3b8870a862b12a418a43ad8c1a155a13bc277075908b628a822c8def36644398c708ac72d0c76d8ada86db2bb46268edb15c109ee1b6827b0dee0c9468b833324ba213c9298d670e164da42b18d348def2c0413dc36d01ee09ec92e884f24a6146437b873314f221cc63147338dfa0c9439946f786661bda13dc0f7066609ea3acc333160503de19980f716051d369b4815d2a4231ca399c5190dba42cc92e884f24a61d6438593690ac6314a37bc51914ea0c9468c930f18bd158e0aa8419004d09ee28c832504f634746b78edb18c509ee92e884b0a3207c41b480e1258203a413d8d4f287e315a07bc519064a03da1b6c56306da2c041928d1702fa1314199925d1ace213c62e882924a60efc0cf45638ac614646b883330e99158e1b68519064a1bdc2b18733160d158e3af83250a320ccc2b1475f944e1d7615d8acc8def0aac96d436d8dee0db4580925d109e494c26283251a2e29cc9c28c5c86db1bdc1b681f1064a345c843871b859232ca37bc36d0dee330438d8b0524ba213c929851906661d346f38a9b10e632b23a6cd6d287e318238dc1f10592421a37bc3250e361bdc19985190e66158e3a6871d24ba213c929884d1046212c90d85190eb205f4373930f0eaa317c4ab895b0ca2194ca8691f90d5e1aa4234870b0ac6009c629938900fe055c3ce8c55111a0e4a3accd19287e313a3a6ca750dba42cc52747339a3a29e49878c628def0ccc5838b0311ee130c36e8acd109e21442ea882910fa1bda395c4630466063c9a1471b86da1464192833329b232cc38d8cd486db1cac131836d06a21ccc28c8b0514ee4c3c630473386a2346a395c1f101c219b41a88d5321451c9e25e84c515551c865ad815d15911c6e626943f19a11c6681b911508ea447a1a4c47520f9086610c821706911bfe10b88eb10d91be68a290eb12f51bbe26687188ab7074c2ad46e382e605ae265816a83b3132c0ec46cb8032342a065c0cb19611b0e6f4805f1c01045e08b8f588d6f09047ca46a580323482350d03129f6429234fcbd9003236fa33acdbd00322f52338d32526f235ea308c51d0c21196e260815d03351936614801916a518be6138019169d01ce37e80728c4703e469746199ee241fc126904e8c2f4cfc960431d80322e0a18dc31d0635184e43d86828c23148469e460580322e422fec019171917ee00c8b8e8bdb0d845a545e182be109a2edca9101022c822ecc01916bd16f600c8b808b730c7c03b42378c0e0a4411b8c0d0c8a14c423f45b7852a462a2d8c179098a4cba1d9c31f0765109630382950b4615ba0e1c1c31255079e10b81e7084a521a0e1c01913c1062e0c581c288ff181c397872a846f15942b3847f046d037600680dc8b4f098c130457f86d2))) (q (q (ReplayFast.packedGroup 6 0x1d4c077801b003200a44f38707064e0cd41b841038ea6032e0778019131600a2043c52f0032021c9fd80ca80df03bc00c898b00dd015632c8054810f133c242952502aa0e6c379406f81de006c00c8341003603bc06382ed034e14ea032c4bd0a8a4d2432a80e919a60d6c11d402981de019407780191a5a023403781130a8a03bc0c9801b010e49ac1ad823b01d20bb40b081050206133c0c2854302a605c4193936f005205ac185889682c3515442b87970dba03bc00d8ba7023b146400c8d231a4231440628549023a093c13e40e7889236b2046c19301de006469680ef0a3214d438e80870dba5154425884d2436229c94380e71d72537c3588161039a1d0413583f50b1a087a037c01901de01bc00d822314d2071c0c281eb24420234a3f81530051088e0778193003600640378223151a069c6d34223871e03bc00d801906ca088c0d38a8a844703bc00d8019279a088a1c7c0ef003234b400c80ef0036088c9e68d9e844729a4a62822306e30d6c338436581de039a0a8c0ef02a10d0629b8a68862703bc03241a781264ae426c818503d648840b68167064e069a043c0ef010d0bb600c80ef1a3d069e0a681a683c700646d241e183c60aa20e9c0ef0032064c69541a78052473c4864193866a006a0c0c5f109b236ca0a6c54308c6078495e412d98ca40c2077c331003502fe7bc908702363f3203ec08105761f0a02ec46b093d015632b918703020ef424d401b80aa088400d925d109e494c01e805d1d4601f40af405d80aa006c01e814d017e0884365405580aa00f4a658379066d01562a2803d00aa082400d805d24ba213c92980190a764ee4628405da41e1b2a02ac03d03260cdc1dd81930036071c02e803d0a860dcc0c892a5241e0b9c38380fd01fe04b409392970686141439b81a702be4a9c0c68029044e0c1402a86d708fa03ba0d3d25d109a45ac00c8d2b252634b20c9c193007a00645c941938652006c92e884b007a1b2c90d80191a5e34b4694871d2b0e348c21f8d1e82f70bf4948414b8032347a054d193071d01be1dd88d080bb017400c803d1962032400d806f0152052a064c3730e7102fe00c93df1a4902a692e884f24a601f600c93691a1501be1a880d880bb006c92e884f24a601740a6803d003201bc0be92671a4901be00c803d00ba0884685401b807a006a02ec03d003234b401e801928c900f6037805d007a18dc67f836905ea42f201ec05d00de0b2c01e851906d20c943958333160a13146b693e9109e20a49298c6100fe346a037c03d00ba0c94037807d19823134a41806115e2335453284c524ba49549c2407d80de00f402e81c706d252bc6b88061106e485c3978ea301c62a541a18345004e0bd417982f10e92068400781a7235a0e2446087bd01520322037c03d003201bc66081c706d21cbc7518343068a01f417a92c1293a0e2a037c05d00de01840e38369242e1cbc0718343068a0bd417887490342069c1c490a6815309e423a8fd480df0c94199803d00ba14645828d6d27d2213c92980a914ee01bc9dc8c6080df31c41578081144a3614037815502ba36248b78026815314649f4884f24a620a426281f1059e064c93084f3004d01be89f93ed23c100f601e805d00de0b2c054875f059649744279253059e4ee41a88a588153017403782cb064a0bb2037c369064a1cac01e84c500ba14642a2806f28aa2134427882322d620a49299293004e02a405f92db02ae347403f8a57191e29742658c95075610f4062839b22ca32620abc3690e0e1cd433b94ab2402458417a82f30946108491e84870c66076479940bf909e494c4148369064a1caca5780bf18c601fe2348eb100fe091c87240bf86a23352054c06f007a5154426916b2526009c42792531052212c90d928b064a13141b48707038e0174339851900321b74943837104c64b6c054817d27663ac4234870b0d4e29ac0aa801514ba05ac2658609252e4bec16e825d25660c4c0f48a4f18aa10141a040a9a8aa212c90d928724d621348b59293004e213c1b484c524a620a40e9801914ce0d946278981130a289440188071dae056c0ab9199277634340bb817b014e1a9c24093430ede343c07481bd07ce02fc054437180de00f4a2a884d22d64a4c013884f24a620a4411805d06d20c9439584c50a32064c17693b31d6211a438586a700f629ac0aa8a5d02d60764265822b075610f431d839b18ae293ca668c5485db0d4465741938dba1d4c1b483250e561c1c0e381f10776498496084e7094a05dc07e81730e124eec0cf860f0b9a1a9c03d82f110aa48ec2438c4d25f601340d0905880df0ccc01e84c526be213c92992db00de0ccc1928d1880df317c9dc8a74807b017401e82cb00dd00f61b4870700ba0064199803d05c61cd433b94ab240224a48b082f105ea0bcc93d84a30db603a43308421021618cc15480bd026a112491e85e1105e2b6451785db0ed500f6583875909860c944768bf506d21cac383805d0e3a5154425884f10ae486c41487970eaa193c0c9803d004e2bcc5668a2725ee25cc3538af70b9a120457c835115be09ec0749343096a12dc34c85cb092618aa13dc0c509861f2c1df811c807b51544278829109a229c26185190a6a3ae435894df0e021d0401e81cd04d6160c1fa821e83271d641928bf511da515442788290666) (ReplayFast.packedGroup 6 0x23c629810f96062bcc76d8b00811f1cd40428089011e1174082c7071f25040e1928333015a0c94199870700aa14641648105010e1cd4042810327d617c4629885505fa0bfc1788227067e4a5c1498669252248eca0684a1094a12ec3a8807901d24cbc581849902fe42cc68b41038592040c1c540f989960ccc2f585650582253c07c410585920c9419985191e2e02c407785f118a60e2c0e7813d23da093c7ff40ef8002015423584cb257a0b24199838b01de040e9ab8f370dea10fc3359177027a180415240f98bd61f6c0ec40ef8a32151c4279253105206e479784c50036019c07b807f1a2e50fc68e40b1898a05e405840cb86b60dac06540ed85420aa412f864281973cbc043c901160d01964118155090e0e6c3f74055804e12f428c80cb0a9601bc02a808701de526c1988b0680ab0c9401384bd0a32032c2a5884b00de019490b805503724d1c68792a91a2210f4686405580de019428c801b0196015490b8027097a152c42788290226151419893bb04021a9c67f8ae327ad01560378333293635bc1928027097a14642a5884b066601549a38d1880ab0ccc02a406f866201bc0139145097a032c0778b050a32009c25e80cb228a0c94427882901de03e4076836b0e6a2c0c08787a881db12f40768bf50f5103e69018b07271e2bca07ac36d15d503be4279253109a1ebc4259183037205740bc933327c65342037c027064a0ccc0378519004e12f400d854b109a45ac55d929300a903b6587938f1689032e013833301ea0cc419280cb228a2134427916b24a603e4a4d8a7501de03b207cca67228a213c92984bd0a324e3c9b48a3281eb01941998061004e03d48a2884f105203e490083310db64f6c58187a9160903e619880f901ea01840139145109e494c426916b064a040c583815d25261c2c6cd4103a28a21348b584bd1dc2346c9498af281f303d401384bd064a03de6b78ee11a3103d6030833100aa009c00d832500de1ac438f8aba81df4da451340ed94524a4c53f40cb8036032c52440e786620802065c01b1446057492e884f064a494c3858a4280cb0cc403240ad803615141a8846480cb0ccc0328325004e02b48a2884f24a620a425e80cb27b6039c5a08d1729364bdc3588b3e81cf146407386e11db61ea456e949b01ed039e073949b159e2c442ea811081cf1d3458940cb819605fc9ec8b02819745144279253097a199458740ad86620c94013801b0a3203b407780ad01ce526c03785190dc2006c95680ca81df31046228ac5293622c462140ed803630946108abd29360574a6f8c2281cf3b6c5f740ad803602b2032c333010e0cc41928027097a3b8468b84bd1dc234644c0898500ca2bca043c331010d032e76d8ab6810f009c192801b010d01be00d806e815b4f7c563408d9a2e4e3c54c4087957605744318c0480df1c845648863184501968a2884f24a621348b587af1096460c0dc84bd02ba1c7c0bc933329a20b6c38595210d56066ca7080a328de00e43be87eb0ed20b840a74055982a006e02a80ef003610f40a5401b81de006400d806518e9006e037801b0f4a032c0778545293223a407481d3010e0c9c0b884cf011a019600d806f0f4a032ca4c80ef174e151447480e903a6216c425882d0e6a0ddc0438151092a0192046c85b10ae1e5c4278829098600646b992f704f61a9c91e8d9c810f03bc037801b0f4a032c2a2949911d203a4a558327003205c40c98a89151629ec54384c310b6212c427882d10522a0c5d38a8525ee0d448b686a71962193c0ec810b04be3fd491f406f80de0154014821903ad01be03780ef0a8a006c065949911d203a400c832703a6216c427885710521e5c04380f51af209ec63c40878036032c0778545293223a4074806f010e0154330923f086e00640e9885b109e20a436d8327015a216c42b8797109e20a400c87a91afa09ec6d6408781de006469280ef0a8a006c065949911d2074c42d884f1052212c41684c3064e01bc074873506ee00640438495011a02b63d48c7e811b216c42b8797109e20a400c80ef00aa1ea46be8da504f6039a043cd77193e36c2037c0ef0036032ca4c819300322a245378a8b0986216c19386b1109e31dc53d405581de00a42a2801b293223a402a842d1259015649994aa80530c4c00d80ef0a86146400c81c705da1364014808d00de044c081872f0a5e1f941f0844900aa4e4c062884b109a021c3d788230d8e0ffc1cd848302aa4754278843d24360fc4695948f06890156176808d08920152046c029038e150c03781030e5e1f941f0808d0a5e14649c980c5109a208c45e8402811b006c1768029020613640c280ef003234840e385430e5e1f943a9801922de120402e83ed07de4874181866d01f232c413090db220e09bc132900522465294056402981de006469282ed005210f48a2884f105212f404680ef003234a40c98d2b0442342c3c08c5080ab03bc352402981de0064692819300de451442688231096486c42784bd08ce0234014801b030a03bc29a80191a4634844c4898d1a56533436e839d073e0884685810501d203b49a1835b25d21d6c278872312fe056402a410581de019642b8797023900a6176843300de0fcc07a91451096486c014884f105212f408980ef0a32006469181931a561b740328d29044231f46c88d0a8053)) (q (ReplayFast.packedGroup 6 0x87408180f905e601d494b8a5b2941040e178828d067d03e602e934f004e03e4119800d269e08d41748565020646b43504103846600349a7823505d2159422383b70d4103e607c838b115e087207cc05d269e009c3b9844714b64a5c17a82530d41039e942935680eb08d411982390b8e44ac03a917a81c7021c58240e1949a292c41a8a4881970a54149841c816b05bc66e829c80ff19b40b78b8a80db2f0c5eb861d17b5001605a8855000a06ac036809480fb092412790d680df3cac22d405d86660c9403e8d6300fa01bc065805d05960e24164821d1a2a35846af926514e1017603e8d1500fa316c037805d00fe01f437380cb06d21cac0f68707002a3584956802701c207c4273822701ae05cc81140e1802a1c1c0e38a71010234cc7658ed309961734353811110aa1b8c7ec91c703d1032e0f68afe80bb01f402e8d6480ff2e2403ec07f00de006c5c7832d06d2006c0f680cb05960e24164821d258203a455080e11a2e01f451b40e18a2e4c3c51a40cb80362d7c0f6836900360cb45508b7d098a4d7c427925300364ee43168a3480ff01bc00d8b8f00de006c1b481ed00fe0b2c1c482c9043a4b040748aa1146a01f45c5407f80de006c5c6806f00360c9406584c526be213c929882906d21cac5af807f16f9032e00d81ed1541023e36e871d011d02b65ed8b5b156614045cf408f8d6222aa037c05d00de038c5c4806f86660cc402e80e7064a0cc402e806f1ae2305c0818a631a3501be1928001019601bc2358331015a2aec262925d109e20a492980e1059230540478c0481c34974427925301c1032e198805d01960cb45a58b9116fa140455040cb80ba0cc406540e3864a038a047c08f1811032e1928b4b1722032c5588501173903be5b98a9f169214045b040e7864a019c2f140e39822058c6b240e194824ee460240cb94c62df205ac2c709e901761b587352406017401192cf0196071c33b80e3020a536450882f505e60bc405a815701f20382065c36b26ae128c39a92cf00ba480c9f580b501ce0b241c581f7019603e4088814110aa32845f58cab16de2b640778c5282230bf417f82f128d1039e1b581110596039c1c5411180ba4b3c19882010f920dac1c59203016a03e439a93eb171a4264834824120b60bf414c812c820b328400d8b6e816b0174901806580ca3582011c0230169031e1228f6c816b005c007801f0209019602a8b8c80bb0dac38387350a820174013806503da071c33b94ab06f2038c17a82f10ec64d5c49484a90db602d408884210c720aa408e85cd018e2e2457f928d1ac5047620985aa822301941b593570e6a1d8c49486f506fe52aa087d05101e3186412582491ee503b65cd8bcf155a499451c40c7804e12fc02a9145109e20a44b987030d622e7a032c05d004e0dac1988325019601949ab86db018e345c6af802700aa2f544588aae818f031c57f8d630d462e22063c513216501960138c5b00aa2a7c5b088b116e101761b5873500ca19dc04282f505e60bc406380e326ae128c24381572956097439a81c71266017405840e387121b92070c8550ee6132c6d480b1090d031ea55825f06d61c1c0f882e30592038493080f1018e19ac252818f0aca48f477780ec80cb4b3c1988064811b42641c4911c80cb032c087820101f202340328d17267a2f7a032c6e1026e01940be8c3d16ae291c5f48f3f24b90196370813700ca2f9c9328a44811b08040718d17267a0232071c11d0dc2038c0888c5b07aa29c2088c6e102222d7c1ea8a34821f0dac06593570db6043c09b814b169a307c68b910b17bd052e60980651821043e1b593570db6043c68b8d1502222df2046cc6d16c20234638410f86d61cd49f5811d06d6480c16493570db6043c07c814b18b6175488e8ecb048643b20a5c11116be052c5c7410f821e2c0457f80ad0a2e3b6c54f406580ca2d245ad814b8a2e3b6a032c51910c647e442d8edb0d4e21345f08481099637f40328be2826f2b0c54e8ac522162ada093c2c9071503e6901836b01f217c208ecd691abe02b45c541118a3202341cc40e3a4062bfc07185191541043e5598b39167e14642b14103a8122d0a07bcbf323a503d641f86c4816302c41d7804d01d902c606f81e10b4203b200ec01d0ae502b6198808d864a0ccc05680b1011a0c9400d8545010e032e165836b0e6a0e5c9f593571e6e1c1c042838b096e12cc37a86f107d6080431582290552049c09b892e81630c9419980ad011a0c9416581b900361514797835b016208041c540b183723cbc1ad870705960004199958b016210bc1c58633045204f415440b18a3206e4797801b00ce151c42792531052131402a846b019602c468e40cb915a115c68640b19ade34ec047c07f09964af2046c3250a32023c19980f501623c5c0468155019629aa07ac51901c7043c566408d8a3202c403d84c50666151400d808f04020c940dc80550a323cbc2a385b101623c5c1ad884f01d205544149253011a1cd404280e3043a314c2658da901f211dc1ca83a9020a04d41978a4e81c71cd49f58333010229d4071812d053222ba071c73527d601fc533408d8a3202c4262801b00ce03dc0408cc921660232065c5450036080402a8da901c604b2047c3250372032c19983250a32040c03d80b1011e0d4407a408f8666146403d80b1010e) (q (ReplayFast.packedGroup 6 0x4a5c1a1915f038e009c03280ed00aa2bfc0ae80f71821008e19280050e5e095467f874b00fe00140118749070a017417887d2804700143979273000a1cbc01181c706860bc417983250e560cc40138cff0e92032c015803d14e20aec6af402b816a2e2a011c0050e5e008c383825506660c9419880012936080440d802b1b4600740218921067e0a5414b8305254e013403fc7e908c61182026c46b2716132ca92804d268a01fc04f404da716080402683d3065d013653a8a6714e229e45318a40808714bc17982f10832122458e938b071a02a2015c02706620804002872f04aa0ccc39d826306fa010c337929705e60bc415481e1009a00ac828806506aa1ffc8c482250d6616548474043800a0cc4100881b29360074397808500461c1c12a8333064a000431e8043067e0d14a8d82ef05e2141c07a914d026a47cc119819510aa4e2c1eb85be8087001431e83310402206c3978085004609541998325052a0a5c07a81752256010c0838a3500aa29c207ac027040203d41638e210466189c08740f5804e0804811806501db28d455080ed1a124e7a071d025048a40aa046c0e3011a51f40d240e1965228bc59581d5158d032e046859b03b902d615d8a34811f015462d4087a49224ec3a4407f823e215202ec511052a1f4a002c00500ba07d41b4807f043a0e2a03fc00500ba07d4930818f02ee1294abe8369204e1cac68281ed010e0b2c164934f0aaa009c294929725f652d417a828f0522042c21d809d066617c4179808f00fe04b45c7407f80fe176c7bc407f804e01fc3588ca725862f5a047cb03011e04b4559408f8dfa1ac42f888d2810f001402e81f525a901fe013861119fa07440474049864a019a002c333064a01740029577004e012416481fd24de01fc0438d71182e0bdc4344087810e02d467e8c14816b05e44348e9d06c63462043c087184a28fc624408782f23a746b7407f971e2e445a59577004e2e3438e86b124222df2024c32500920cc455d4049809201e61988b048093017400282c903fa49bca8e8331010d0016192833300ba01fc0fd8389070a012403c800500ce04dc01384c90a4e52b4088844d08a6049404e8391159a02d48888fa102363fda05aca5514ae28f498d8a50800b01e402e807f03f60e241c2853d000a009c23584c902224af42268453024a02743488854800b01e402e807f03f611cc22680b5000a0bf417f933508a60274070808101633ea47d184751ed1001605a805d00fe0e2403c81fb0162038404080e3046a388411985c7019600342a9800481c702347c5823d1f29038651a8a4108a605e45498e9d14e902d602e807f03f6012455d80e3154102c62298772811b3e6ca3e90c480f3012402e807f03f602c4013807900ce040c046815d10d209645f5408d95b22b74a738ada80f301fc02e81fb0162009c0248389070a02d4070808d0102057403c80f51f3606b481c40f58576304c66e886480f3111c294809d0be201e442a80751ed1023602e81fb0162009c1c480f5011a041407c82c70466118c09a943a820b0bf417f933503b903e687290c528fa09047cd911d1fb247cca3d408d83f60e241c284470a5202742f880791f36067404640f58eba2c02070c0b51542342404084c1033e2e3c3bd889d171a2e843d440cb88da380205aca27016a28d2058c389070a017429e84c90a4e52b408880cb016204940e584ea8197104443340b582ba130405a92d10f42460c53c939714cd02d60708a4680f30bc48c8892101960cfa024c05d00fe07ec1c2870707121cd49ab876327d6008c04286f50de202d403c8397089a10bc32e862b04520aa409280bd009247cc01380f5159a21945f58bed147e2f7a07ac63b10aa17742b880f501f205740408f631ece08f47b240f9960a2c0c35882c481eb28ac4328a431496340c5244079816a01fc1c293570dea1b6c251873500461d8c02e81fb0712041421a8079149e2b3407c80270a4e03d421d846e81f303e45f592ad17d903e60bc81b90f1e32449568c9280f34d5c39a87630dea041425984b7010a4fac383928f087602742f8807910aa0bc411380150ea102d603f838526ae1bc437a805d0e6a008c9f587630e0e0e2405a8397089a10bc32e862b04520aa48f980f908a62d9207cc8550bba2e0205acb5f00fe0e141c4805d03f61cd43b193570dea04149f58aa11a1228d436d84a3171a020476b877b113a02d42a8843b013a17c407c88550c8e009a082d1770cd60cfc30083e281f302742f886d11f321ecc15d8bd4816b111c21a809d0be245dc1d8885480ff0ccc02e80f907060cc408282fd05fe0bc403f934f004e0dac1ad80b5021a4644350410d86d60d6c0868151029d02d69a7834b016a040a086c43b14b6043427d84fd26ca0cba05ad331146901fe082822705e20bfc17e833100ba03e49a7802707060dac29e87731fb206ac22984470876296c26891f3266a19b427b84fb09fa36cc1a38295016a10ec03f41058662017407c8383020a052a0a8c8690afd041e083913d065d052e9a7802706d60d6c0a5944b0239053e5198a3129ce28ba0a5c35b2896040a09bc103023b2f744348acc820b0cc402e934f07060dac29e87731fb2114c2238a5b09a247cc27b82a105524bac19c857724323d2c18286fb034612e2081c34f16e503e602e83310716) (ReplayFast.packedGroup 6 0x52c2808a63167e481459e414b8182013400083510a3201541928d17168237942a3852f240a213c6f186090996373207bc2630295005600a80f6803b007407b41ab835603da000c00101ed032613180c884f7098c5f8409b84c6026a06ec26301b909e6131847e84e3098c6ff426f84c638aa0d2c1a501ed09b6131873284d70dd407b41a184c60682134c2630add09861318560831f063c07b425f84c652ba12ed21d01ed096613193be84ab098c6fc425399fe03da124c2631c5d08ee14f80f684670a6c07b4227844e03da115c29301ed08a614c80f6844b0a5c07b40db81b603da111c29501ed087e14680f6843b0a4407b421984be03da06ac0d501ed0806131822a83fb098c16841fb84c60b4a0fbc26305a907d631c80f683db098c32441e984c6192a072c26301c9079e15480f683c318fc07b41d98c6603da0ebc22901ed075615080f681a7034c07b40d781ae03da0e9c25d01ed074612a80f68373190407b4169a64e15f2026cb8b1abe05a40268ea51ad101366b4800125420ed4333924b064a057c3538d171a022d045628b3d03720d8c8cd804c839b0d7c92f41c5838a125a0e4c2fd05fe121a0d6c1ad04fe0a047fd900108ea3ee20dfc001197a000417f800f0e92068417882ff0a2106b638c828b118103be077800500024cea077c0051ac5005600a80ee835700543b340e7802a039a0d3c015102d069600a81e683470054211419f802a1cc20cec0150645066e00a8314833300549274195802a0eb20c9c015116d063e00a862a82e7005464340c3802a508205ac015111d01e600a91be80c300543314043802a4b9a01ec0152459003600a9174800b0014167800d08aa34d2006c455000a0b3c0fe803d23fe0034965403d800a0b3c000803d089e192201ec44f0046115400282cf088619b40fe800101ee0d442d9909b0c423702006cc530baa34da002c00517220ccc002803d08aa0014abb802703fa010c030838b06b600345c64043800a05cc0fe85f120fe001400080c301ed0016abb802703fa0cc400080f700f2488c22c91ff000a13442f8835b008602d4434818f0562064a0c7c079000a0d6cabb8027066207f422c91ff244613442f88043016a21a40c7835b004e21a40c9c3691859063e66c8667185d02d60c78001016a03da0c7cb1f19b22c82021c079000a0d6cabb81fd24461344013833100862b4203cc16900f205a4abb802703fa0e2c1ad886906d2305a0bbc001117e03da0b9c6d1176905ae00093d282d300041a880f682c7000485380f6812f025c175800100320b5a0b0cef325fa39d20acd00712c23ff20abd109206a11d488041519dfa09a4721414f8d42009a0a5c01517e219142bd86010e61049e0938fdf05164362093c287024d04de82d826d20ed04b6000807f01ed049e1429002824b18dc07b411f89860d84437411d8032245208dc0df0209046600c891a822f085c109840719d203da088c2a3037e03da087c015042e23aa07cc17f06ba12f407c410d8e3a10a2085c2872189041e40282a501ed03d607a90f904ea4482082c2a71cb203de5ba801919620ccc5ba80f716ea0414a83801908ca32c2082cb75003251b2081c1fd24dd03e643f92de81ef006c30540f584ce0a0488240f181e2436413a90b881e309b4143910481df085c53040ed9f4a08fc87640e19d923cec1268e1e8197176462840c385622e2a05ac2b1160102c61f4826704e102a613f809f85164482047cfc304f23ef2043c0c311050216a7a874680ff416c84f82891f9901f68b587af29a2146c16d40678b1a0e82032c6dd0dc2347202ed43b022e046408d8fb080b73d3479484751d11013697b938d2631010e434836917c100f622a8b64804711545c0401d8042004c1098217080e037c31c82a2801b539c5c74001864a0002002c1fd071500060008331001a0014397949b0daa0bd401392d300ce04745af400186660034002801d00c20b2400082ff243a008c29581fd08aa110c1c592230be2127434382a1027200aa011c005003a003417a86d505fe0c0435382c9007a487403082c929360e2c490833f217a0a5c0a0802300aa357c04687e908c608e4021843102d1010e80281cf208d00ae30c80f11ed6093c8294023971a2e845c49477289d00361988005001a4924297852b0e920e141b38369003a526c011802b05e20a54288402b804e0d9c164802b058e3884119805b22560ee4087402b85921f4a006c325000a00ac3a4924925f60a5494b852f003a526c0fe81f703e21cbc12a82f30046009c1648141011a3884119800d22ae077403e80b08057049c00e402398b6023c077401d800a00741c182cb243a021c17a86d3067e303485e401d86660c941988001000a1cbc011852b249249cc360830105ea0bfc013801d070a296c3b9944b20622d940ae8ad0803b123c333949b003a14ac92486a71ca24874397833f0686072414b85070056019c5af903d039e3fda015c38b0c2a009c0158553257900ae9c5808d08760f0c33692f50b961b6c0158199008601340708ae52585013625f870526ce22640ae887d16021d74920404394ea4d9c0ae8a2680572e3451a8aa1097e1c1468491df1dad008e01180050e5e2d7c939808e80470c9401182ff005600f61c287d3058e512a015c02305ea001436a86a706660c94198872f2936))))) (q (q (q (ReplayFast.packedGroup 6 0xd6c0b08af481e7134c227801d01e623540a291fe81e723640a2934f175211540a183830042007417f83350e260d6c22780f300322ecc00c8bad0032078c5b2861d067503ce5d18b1502c2532c3174021803a17a401080f309f64dec8fe845508bd05864348d2481e703cc010814522f103ce37594530bd20084269801d2462113c46a80f30222115426f411b85e209d2079c5e9003a008430685bb088619aa06ec60d0c020442010c0dd004217a400e8735230a4dec8fe91ab2382137c2b381e7022219ac0578339086a44f418240dd803a030e06184fb0a4645e2061d1d1230900862f48013003a17940b991d10dd600742f485e50bbe004c0618173033e06542699231088e2354088802105e209d48bc40218bd2004c2f28173070a0cd4a6581fe8027007426980dd088e14cc22a82170426004c01088d502350376199811d13b100f670b801901e50076a65920325421164269801d26f613ec19a92e4803b197c32e801d0d16113401e85e8803b197432f844d0dd6134c34286891f1e07a42f4801d0d7e063a01ec2ff007a008400982170235019e09d820680bf019c02dc05b103a0bc4283850500be08ac1a3405f85fe0bc417e80dd08d6016c99a83f304aa1cfc02f8e751dee38b477880350b6e073c77680a501a205464888e1a80bf0bfc17e825501ba1cfc02d846b266a017c2088e3880cf016c40e800108d6019c99a40dd85fe016c2d6805b103a016c23593350a0a07441e9805b00a616a4171846b266a12ac24e88f10892112c223867505fa037419a81b50d3e081479c85d504c62dc206ec2091cd637d471381cf16e228ec0408ab280cf112c22482d880b70bf417f805b00ce0bc42838505068d019e06e836e80b7037410984a7093a016c1ef816100ce09541338e231c6608342bc88e30d2223fc40c8e3b1dda1f642ff815104ad099e02f82d684ab38fc02f8efa80cf037423581611a7a1274253805b07be167434b80671e4a38fc1fd82df1e81019e0b0846b004e1274253805b07be1a5c06e825504ce0b0c03342678b3a0b7a12ace231c6608348c082330e76095437e86ba841b11ac27b80270a0a1d3c71c873f179600646db4161893a129c02d83df0b3a037413381610d2e083416a80dd093a129c02d83df0b3a099c0b0869705be0b0c0008067843e019a106c26702c238fc16f82c304ee083216fcc0d046609cc77642678556099a02dc2df00b5099e133805f1c7d0b7e28385a3008a1414178820104460d1a16bcefb1cea3bcc2bc88190fd6386c1788ef084cf058402f82d480b70374282846b09ee1d3c161800100b6006413382d70e7e36dc6d682d50a0a13dc3a7846b003236dc02f8161018a050c54542d79c72073c740405b81ba141427b874f08d6016c69e8bcb1e8a0b5c1fd873f1e490b5e39f8e3e84ef3c9471f84d500be09dc0b0821f1dd90b0e28284f70e9e0b0c16f820d05ae0a2c71f42df88d62f2c1a684268587141427b874f08d6099c16b802705850b5e106828b05ab388c23a8e32858711ac00c88ee84cf3a1c0e78e3e835f2e2c15c8b7e8357242c21340679dda019c0a282d880cf389c7508e9b1cd602940e7806681bb06ac224844b0a0613dc06e841d035e081c1698eed04e6390a0d7c5a302a23bb4303826881bb06ac12484170356112422584a7093a0f7c06e888704cd0376103833101ba237a0d5c50309ee06ac20e823305fa3bf402f8e4283571124109850508d611c427b823b03560b0c16a81af05fe1d3c19a805b1e9a3d1439f884517950b5617e84e485870004223844b04123aa214ec0271632006455540b9870e079200fc01f0712000416b80b903c905d67218278817302e430380010b4606fc0f440b9803e0e2405c41639d8e3b2428740b985ae058a00fc2df0002007c30381e90b460b5c9fe401f866202e400082df0c0e469c2d0859f11fe0b5c0d08ea3001e007c0138175053902e616f860705ae00041618631001e02e405b82e306b20ba43a1874505aa143a174c2df0c0e0b0c05b800f0c620b8c16b800105d20e0c7c292491d460bcc7bf829d004d0ba616f86070586003c31882e305ae023c00042e38402000216fc00105ae0b6ea798fcc85af212400082d729de0b3c2b481c085af0b5c000856911490b5e00081ed0706212419f92fb05ea4922166c2cd1f710b5674682851c4d0a76828828505390b4e0df8668809f168c027820085a3181c2d181e8813f027c7f942cb849a3b1a164c35f0f890b16262888b1dc50a1e84f828720b509b614f8b7e820709b4000403f807e518a002c10300090b0e2d38000834b00040d2419b895e066a160c2c300510aa60f281d4854f114c2de41e7a0b2079a13ac4fb05f1099e776826704ea3bda152c2411f210a8e08990f283c7078c5db413182622c52150cfa90e7e3e9a14fc0190bda2e4214dc6d70339096e1738336811f096c13f808e84b7023c142904e800f1f643f582df05c2001c2af825a853301e41a342839f9a427c1419086852f34bc6858c07115a34b214ac24529fd0a4e42a80ca8523006455a41a78c52069a147c35700320d52146ce4304fe3bf2144c68321d6153a131c019003636ea0fac5a3040207d20e6c019069a2e3a0a5c2fd05e248ca026c8b50ff20732014cb8b018201340148c1301820cc4060804d00020d4402a83251a2e) (ReplayFast.packedGroup 6 0x62e0c581c484cb079c91282a884c71344061425d91b2185491886a70be60e0436d8811115221f4327867e82eb162c39f81750c49096e1ad9299026d081e5548019040d003618e81fa8003000400640d98002036201ec00100790966000825a838700040e14257800209b212ac0010ab5094e00086228493000418440cf8002033a117c001045d091e0008e0881430004050423780022632113c0011311085e000898a83fb00040fe420f80020b62101c001040507fe00081fe841b00044e04209800235d2103c001162d08160008b088403000458d41fb800234820f8c0011a4d07a60008af483c7000460d41d58002301a0dfc001157d06be0008336835b00041bd41a7800234ba0d0c453018505de42a80b680473e74126802282d70004691405f88d6017c8c8408f9092023a0b4c5e709ae1b249708837256a069a0b0c335026d024e04980c2829f000414b41378bfa047a098c1c706e648a2096d1a12a4d04a6094814523d904a6843813f1f99047e0008d2a8207089c0f340ef8b46190a073c00102c102ae92180aa81bb000429d40cba5024502061c5bd0002347a026ceaf02fa0132060c001041102fe2928827106605a205bc001019502b684283492051027e00080c2810b0004714407f8002044c10480be80cf0004685405b800207ea02ac0011a59013e00084ec809300645c88049056a015401440498c0a013c0244055809e000415680ca809f0d84270926b023e1a9c12985fa8093000401486051afe032a013c00116fd007e496837701ce52aa008c0c10003009c0088001003e016c1c1809e804f012417880270a12142c0818346804f016c0248011037e0004013807f0cd206bc0f240278022000404f805b06d6012400881bf009e0d9c1b4833100020aac167881d0052019c20e84390a5a009c02a82c10df202b202dc05b009200441788921067e4a5c0df8001010a19a440e841c810b016c03fc451009d016e0248001103a0bc494b805b05fa0bfc948814e80b70e2400f804900220bc41c582ff03590046024800100b602bc2d385670021019e077804e80b7013c000805b01ba075402dc5690093013c096804906d64d5c8b086f5027e013c02d8105003e10e4470405b809e0b3c0009177028a10e400f807e80930004024805b003e019c42480b680b7013c096813f02610126027812d000201241b481f1258204a407e8085034201fa024c359009e04b4167800106660e0c1c4828720b63aa48468137009209ec142823710921a4c02d412d82ee02e4000410b917e02e2027c12d0712013c00090a7025a0e24027800101722124085412d825a05ac027800103ee023a096c001025a05ac0278695011d04b6096816b8216013c0008849050d04b6027812c8217013c00081e3038102e605c810b24fd02e60859120809f013c0b581e905e202e41698001079a027a05cc00101720cfa0f4c0010ad215ac0f480f4809f05ac000881d0402007c2b4804f03ea081435c8389004e077413f8158840b08042b4800102d6109405c94b2840300040f480f50ad6027a0d6c001103a0e1417e9297035a122401341e9871205ae0f4816b000253c4864869503ed07a60b582f1084a000440e82fd05fe07a494b8489029d07a60008383050505ae000826f0ace05ac0f48383076107a600080b18ad202c20d7c38700023f341458273213e06bc83b406180c23fca0d7c5a30c0e06ba0eac0f50001042e140810a80cf019c09b825c80cf019c1c481d483c70e2409b406780ce097420b940280cf07a4088810504ba019c0f141e984ba18d407841e3a0aa09720eac1c104b905d6438828e82c7170420d87110e2e01da05bd403034202dc12c85310e5e058c1428e4502e907467d39133048e43ba0d8cffd04e64402055c5c501560dfc08241af84d2087a0cac2490455064e02280090aca08020c7c27903c905ce19981fc801b003419f81c706f505860d78b5e827741dc82d8265210d039e30680e6826b15b42bd8643004904c60938000813f018404f40f381e6433207bd0ff08ea40ca079d0e9047a443a06fc00118a1037609d8dc48187349c00d8b7e80c309fc1409002804b084c10b811080430094010405b9ffe3f7c1208fe0804b0094874823f1f3d009612682a4804300848664023848e412a010d0a9048e3e0200ed0d7215e091c7c54013a15a43541238f868023012c1714005803a001406180050042004c00e84d30046009427b84fb0a524dec35f86cd00c20bfc375854103ce0444057813522ee532c96780df0b86004419a8c02804b008c0108013004a03dc2eb811103ce150435f86cd00c25374343840b067900960108013003a107c012820f01ba016c26f402580420bfc77e9203004a11b40654025a4060014282918506ee45e40d881fe8047009401184d3003a105c29988d4804b134c3758f8f0042004c00e843511aa1af40c94023866a134c00e8021004a03cc01180f703aa04c42239203000a027438983292a0a0a4a098c54111aa1a1c94c4025803a13ec012937a81ef0bfc01040f380420bfc20f84d30042004c481800509ee45e42e288e32406007407986c911a903ce2238301066a4c143618855026200645b2402389a61bac7c78021003a1b2407b400581e60584002802282c31b3c0104023a9960cd4011816108aa18ba0b0c01929ba)) (q (ReplayFast.packedGroup 6 0x1040c480b5012a034a022cced067d00d62ae80028057000c2e08ce12895000e0018035008a00aca814045848a08f48294037848e0752015c03500560b1c67085c90362028201ac2f1006a00dc2b485a3008a02c4130827102750116111833f0632247405d4037806a0bc401b804502de1714a7e9401067e08ac670813a808b00dc01a82f1008e011411588e5067d01160238037006a041c035804504260b1c02581d3092d012e0358045042601e417e818c808f00dc01a8003008e041c09d80b308c6483c038404784560bfc133824f2126425c0479070806f000c15782b101620a0c00880af009609cc072403580060bc401a82ff006e015c122804720c9023e2fc817480af424c023c73f0e92036201ac03505fe00dc2b485a305fa09c40718223008e09147e39071211202943ef4047a0c23efc82e869d029202940e782e50fe61fac3c687fd28320adc1a94037a0ce091484b4035806a093c0634035a0c6090c7b94003a0fe000c487905f0482413c17f9085006e02c483580570ad23f0c17e82f1014a40a483c8149006a073c70d87f30f1a1dd4068816507e611cc02380ac80af0904827803720d602c417f90850b0a42042fc873f05e241e434e8175051e17544444037884a221c7e182ff210a420439f80d90cde42ac297933520fa0fec69e82fd0159000e7498e9520fe085483c8193060e0c6418f833f20f6452c94b80f50056413c03580572866026404782251f86095c01b81cf17a640a43e083010fd6000c84240998132079a07ac42521020bfc842866f01e901c6038940127a20fdc0b781f30021064e16387e908c600ac09d9083032615a417f908102de42142fb8174842b0c5c17882c70055064e11c8193103a09bc0b98287035d02ee10a823b027601ac0048045053201e4284872f0176125c0a9809501ba06e490c40a186420c5c18c831f09fe02841d9850706850a1615e82850baa184a142c82924a61f8a13fc1b9002103f607e818a84f705fc25c41cd850e024c0da411380b60732034c069012b044c04a410982260422107c113282d0836089820e8183044c06041ff822607fa06ec20d01b9082610480dc8113022406e409381260372139c45101b907ce22280dc825704ac06e41338266037209ec13d01b905160a280dc827f04fc06e412f825e03720a0c14101b9050e0a180dc827304e406e41eb83e6037207fc0ff01b9040608080dc81fb03f406e40d381a6037206bc0d701b907160f580dc8373071406e4049809204da011c07b004502c605894f0808706e4021426b80b609aa01ec01b0079096e168822283db016c0f641b980b606e2061c4330185095621e80c284a70f44061421787a6030a106c44b0185082621f80c2840b0f240614201874e030a0fec5df018507e61ee80c283ef179406141e58796030a0e0c3db018506fe1e780c283630f6406140898112030a045c08b0185024604880c2831f132c061417f878a030a0b9c4d7018505a61048019172d056e10280191545053e13d81be82530a44100411d844e0064489411982320832076c11d042d03ae11b8019122d007600e80ed049a1ada01ec01903aa08dc113812900ce00f406c87a503d2140496e80eb04b6069a01ec01903aa04a4033817f029e04dca3a815b018610f422b803c82b704dc28c80111db602da0a7c335029d03ae2a2925d109e494c414884b251616c40bf851927ea09540ad80dd01d6155a0a7c1290032019c0ea873b029e1cd405b8545003207a492e884f24a64b741ad93b901ba09548c2813682533a8c06c8329026e515442792530252151400c832703d209540bc80dd1dae02da094c01903a901ce09b807304e50456061845501b9042e09b80a9229236bc38540f58e7e0362039c52700e502a60cb801926d21782043c17d032e006491880050d4e4b0c2f0406180a60182014c253005101862d493351efe05ea02dc05b00c2394202dc22f010e21242b4805b0381021e02d8061051a063a030c0a900c205140fe406180c20a2c043909e81530184054808780c202f407a80870216168c138410ba14e1a540a181f681eb018405e852f0a624cd42d290a728061a54606408780c20a1405e8087214e500c7c592ff202e04549ff80dc810f018413f80bd0a62021c0d891170d2a23fa043c06104fe1d1405e852b0a5e14c407a81e5224a23fc061845701ba021c5dd807f08ea4afc84340f58b46018405e85310d2a30340fe814505b5016e0fe81c500b5018603081290a62042c1b7856901e904a6298813f29dd018629580610252505c7e64129825214ac04f406182d201840b9853103ca429c0e288fe82e703747f982af016d04a6298812901ba53bc1598ff303fa04a60e28011056a04a20b4c2ab0251036606c8b8e824b10ec061411783f2037207dcfd71f5a03ec7e7409d8d921d240928635038a53bc0e28749024a05cc0e28749024a045c19a8169013a07f406e80b7018229ac3e6429383ae079a143c4d901850a069fc82a881e703cc14a858e83c72d3400c81e284f7006454e4247848e069a13cc94d018509de5c2801902d5094e160801904a509ce358884484df0f7c061426d888e030a021c043256109a622480c282f70bfc0bd42679ede3dcc7bb8f750bf219ec0ba414783ce167c132413b828e0cbc06e40b1816204ea0e2c4570185) (q (ReplayFast.packedGroup 6 0x4204ec09d0021051e3398146829719cc13240ef8ce603ba055c673015504d63398134816b19cc05a413b8ce610aa096c2a70021048633981ec812f19cc04b40b38ce602ca036c67300d9047e339837e823719cc49841178ce64b8a087c6731b65042e33992f4821319cca3c41078ce64862081c673265103f63398f4a81eb19cc87340e78ce64c0a072c673262d038e347801081c3198400840df83b20042021c6c903fa07dc02140db81ba09b406482690022036c2ea816081b7037415d805b00a209b40648417004a036c06a805307e6444c88c828704de16340bf939d092e42fc0c1814b041d034606e805100220aec06c84170199012e06e805b00a209b406484db00220aec06c8417004a036c06a80c303ca012c066d1210e7e4492025c70d1dfe3bf40d1804b041e4772042c0850005031602d8051082e009406a80dd04da03240a9801880a309a4028805b018a078406681e6818b016c0eb8051818a0374134801100a201c484340c581ba09a40088051018a01c406180cf8052544a062c0dd04da083c06280cf0e0e007a062c0dd04da24a4107407fa6f601fa045c81d000101fe014912280c3031405b405b80b6017e06c834d004d01760fd816b292a069a029c053016d0156274807280a7094c10b8001003a00040df8217040a094c07080531e720b2c70e40239f3a008c3e3405387664af2015c2550021000602a933501c6015499a80d10056014c06f800100aa4cd40c78061045e017c10782ff035206e403f405385fe015499a8001255e13f4029825300b9014e000818500aa4cd40b88053031e06d480d808b0296043c01a405d80be08bc02a8061266a063c00080d9016e071494f8327257a0bc4469873f03a208ec12d805d03be0cfa03fc07f01b1037e19a8001804e037c02a80b7266a000407180c88003037c02a80b7266a000406280e3843e00d6178827502f5000602a8061006a036410985a9266a00340dc80110c3a02dc15c818f045e017c1e3929f0652038c00082f10ced038e11992bd03a10006890825b24320bc400040df80aa4cd4068c52702f503161018002806b02dc02a933500c20bfc17e817b035e476427d80350262080a01ac0d9000608cc01a407f826e02dc0088db3016a175488e823323b5005e00b80fc80ab015410f811b00aa087c03f815301ba0314117805f242a034406f844d041e071c9fc40df80aa033610680dc80ab01fc109805302a6017c11780c501be125c0c385a9050e037405b80cd00220aec20980e3043201540cc813703023362071c411020d037e0e580d503a6103408340cd80fe054c02981f5019a034406a81d3020d034602982870426125c0c3801905fa06d2066c44d01ba0314117805f041e071c207840880ff01c410b807f01b90326060800280ff104c136807e818b16a43978411037e094c134801105fe0314063c0b701b204dc2ea91da818b143427d82130336545a05fc2b7004d002e0058e0e8177002c34640b58016039a059c00b035502c6005825680db002c03640af80161c9a056c00b049102a600591c88143002c0b2409f80160d4a04cc00b019902560058b7c8123002c5cc408f80162a82043c00b172101f60058b8680e7002c5a5405180160142038c0dd04d20832013c00b004d014615e80268037045c187401981220252005c01b04da01c4028800b003207fc01540198036014419a807d0342036405b81370036004403985d50e06226443e80b705760064341861d03f501f619a8137016e006c0d080110baa014415d807104c614f491181a9223a3bf47e0407180e201f400d8019089a07ea038c00b00320754038801b088201f6106805080e30aac028812d04ed015e06b81028017002c028c1150035002e050801903f6023c03e800b00a20364056801b0032069c2f7812504ed0146005801b003201440aa805680a301c404c800b003601441cd9557001602b2028c0190922031400d86f311261e8c0768051003600640f4810b00cd01f6005801b01420264002815f0656006a005c0a1001a147c239808f00e20064062809f098203ac113806702fa021c0d386e7001603643c786e7003613bc27892a1026e02a43d087a30ef6486c411889d0eaa0484201400b8a7213040ae80c50a3e119c30e871d10721ab435a807d09de06ec0de80bf27ca486c41e882b26a216d492986510016196a03ec71d0a72130428f846729a201f43d687a311661e0c404865b12464d42043c4730036001404381370d460362056c01909210286136801a813f026400c81e88133006c0f7808f0ce602dc1068002812b022c24b408f803602260d0801080e30ca403840798ce60832038c06b026e0c9c00c81e9003601c4248815d252620ec064920f0ef607ac51280de80e3006c14d801b1d0608040ce406b8442036202bd381092101560c3827a807b0ca409b401b816e00640f8809f003607a400c803d092212f428c854d109e20a40ea832700ce3b8402b81a700220cd4135811f1946015202bc5191db6058200dc04f003600640ea817900ae4f642484057807a013a01bc29f006d012e4008108808f093405b402b816e000e0158002808b024c04481f90aea07f42df8047035d000e00181c11ef100ae01590690486421a01ad09f0e7e4292015c003057e00ac0018035027606541788044808f) (ReplayFast.packedGroup 6 0x1cac01b4041864e001e353802d026e02dc0448703113648dc0d7830105fe0bd4183800704c600b401d80b7026e06bc17f8041045e022479c85b900390106190801c807700b435382ff00820bd418080b7026e0224381889b246e00cc04981af060e00ea019c0b7017e00ca020c2ff005a06cc18081af05ea0c1c35380b7026e0224381889b246e001c26480dd2086435c02091288077001c17a830105fe410c86b9129007601068998deb108d00ee016859f01ba52b429380de800f04dc044904321ae44a401d8149008244cc084859f01ba018c23986070142440c003879a80830364a2a80968067036405b813700860224381806510a60062016c2ff06521c4c1178715005a00cc05b92bd003900ce01682ff0e1e0cd411787150066010403481388067046c0a18079023500b617f83290e263b1c01680b71e723b1c12082c71dbd00b679c80471c3900ae0018026804b0094015824b016d00ae0158141084a416a015c025013a04241128425043a1734029820900560164062863b005a3d747c18f531ef600e447980a8805b1734019805b1f5a00b4809405b81061df43bf87d10f0e02a407d4059813a434c7c490151fb600e41278083281e02a2015c109084a087409981770156415a012c109084a08748628109044a009410e802b1eaa05047e1402b82120874012822500a63fa4126820b00b23ebc0998fc2804b04240158025014602dc2128109043a173412688551ebe08242318133241e4f42015c589001500962c481090176042410e812f0282402a001c025066a000c02d80d88007017405b8003005614ac09b8089010a51044078811105221f4072942d0031016e05b8137011200940158085000651044078811105221f407280190d4e1ac4032872d00b5017619a8025817a00ac012805c817b02f406c805d010a04341948094817b0174950802a80bb017403fc137011202da02ec08f00fe036402e81370102048405b408180ca010a02ec329005601fc042808f000a030400c887b0fae22043ca80b701020944091821b017a01e402e91210b2e045a060c0d9010a01b4032810d023d01fe01592a1010a00ac047807f026e030436e8086818304dc0428f11113a2054001838080ff14ac00292cf026e03f426380550239000e09b80b701120214001805d80f24472001c35b016e00ac29e826300ba06bc00181ff032204c49a1850500f2157407680eb01190176015800303de0c9c02a402b810a013c05b805d026e0224015405d8006030437e81608057040c1ad945910a221f442788290986042c01587090e06185432786db0dba1a9c3b2874900d9000e05b80790005003603f800c80230034008805c806b004401a40c7818e0032090c285001900a6014800c80f301e4006411f802205a208ec25d0019046e0068011028d045e0068011029503be006801101dd02ae055800c822700340088134816b02d4006410f82760032085c289001904260088121001903e607c800c812f004404b800c816702cc006406d802201b4006409b8022026a083c11f0019040e3db800c81fb00443d540f58022045c00640ed821e0032075c10b0019039e006801102110396a13800c81c70034008810681c3040c00640df8022193206ec01101fa003206dc01101ea003206ac0e70019034698f800c819f00448f440c990c20032062c0e50019030e328800c813b19e400640898baa0032042c2bd001901de15c800c80e3194c006406b8c3e0032032c61d0019018e00891c50019016e0088d3c80a30044103404b8cfa003201ed1c3001900c600881fa80571a0400640198d060036013800d025a013a006c011007a15140158137013a036400c800d0062021a01ec095007a00ae015889b246e4e4c021402b8986006402580650e0a1c242c280510d3a084402185152726212c90d811300560254075835f0eda3abc6698725051e16bc9c8404b80a20844261827f00320c1c02185152726213442b8823102a044c025869d00561b74075870905c216143f987f50fd602dc40f87fd0ba251043bc829f051e186c1f2806307fa100c01c83a280a309fc028805b00864e4c42b881502260b9c05b82b728820d6c915821f2219018e358806a80b7012c261801900ca1c242c2801900ca016c01540518096006402880430a2a00ac032827d0b0a016e13f80432726215c40a884b24364a2c28a84c3012a03ac08e835f0eda0c34a2080630eb61c943918da080a30044353827f001a4e4c427925305ce0c9c05b83051232023a025c4c300324eec043402b8032021a00fc0bf016d0066008804b01da00ac13f8929295624b400f825f03a6038415182fb0031012e01580e3125900ae03992cf0112009c02a827f009e138c0158276808700440064025800a021a00cc0df0525002611c800904dd004600880dd00a202dc03880bf0192105c20a81530032036401281c10096033473980e6804b037405b8071017e006406180cf0a8203241438153004a09bc25a84b3094e01dc42a82ff01a1009605b807101890066061826d01ba014402d80b700e202fc20b80250192035400c80db0086046c08180292245006605b80850032059c18840c9816e0374008826d00f203220aec17f04dd054e02d805281a319cc068404b8ce6012a067c673019d01fe339807e805319cc014401184d2)))) (q (q (ReplayFast.packedGroup 5 0x9c005800d05fa0042006c02700120424119800d026e032405b401180021e7c17880b3066a0ca414e809102fa0a0419f81b7038e0d6c8fb84b08017000417e80b700ee0772004c10900a6002c004800d016a4472005c0db0212087400e800d00120094008800b003d00962c9859121a1002e01290d11ff2002c87e4025804a3f5c85a80a50072029c3c28098804b00fc3e087d9014e440a008c009003e0074084861501b2001c02180030a42089c11b80b7017e00644409237007600cc74180050922069c35a86ad018601c442087fd013d002603f801f001a042419a832900a602dc0b9809d01c6036400480250086000c0f480670db200440274025804a00b401b82a8805b050c0a28022803f00f400f82ab003a0364003802f008603444409237005900be00f8109016e087400680e3028605140118235063248aa005c0a50015007e00380d901c60074006802f0212089408b85810b4200c4021802d10a221f400f80d0805b010c2908003007602dc01680bf002300140928010806304241128615004a012c43c8881105a48dc02080450062451408a804e808b01dc05b40419fd6446c85f810701764062018c03109223a0c027935f0412122c451816a805f00f41548109004e000c06980d7001a007406c813d027204ac08a8041094a05cc0c781370d6200bc99084b08083044c137815d096a125c0c5818300c100f60848052806f04e40bb400d81ea180401b80db0056180c07380b50412003201dc137015a4fa4741804e806f03d430086070af6165c071810901ce067c01b823300f2014c1048029220e401486d912f014a1654005403781c603d430380e70c0215ec2cb819f016e17d400e810901b2001c08b82fd00021e7c01b803b00ee02cc1138237034e1ad4356858702ae0564038885d014a08c201dcff321f240e488b80a50af24634a0c4037800602fc0ee8490803b02dc00e8109000e00dc07a80e70c0e18047a790071e9a44ec8848163014a43c425687e10f1a00ec86e82fd0466412489280bf283100ee11f81c11f5100de05a8109000e00dc89a912521e208cc12090dc806f001c01b8137011244d201bc0e3065208d2019c043005b4e4c027401d81b6001c05a9124800f007401680070b321a9c07380d5007a02dc019846b0b8208bc17f80b902360114046401d8d4e001c2e6802d026e1c0c44c887d01b202041558018800f00ec05b800705fe0072003c6a701b200b409b80b701121c0c448921b0076001c1ad8319264a0bfc01b806d0676038c11a4037805a001c18c822f29fa04dc05b80891e721234a294007800e0c9c83a802d026e02dc044912d0082) (ReplayFast.packedGroup 4 0x8bc002800901b2001c09b804300ca3d1489c86b1000209640d792cf00fa003419f810f041200a489b400d831e079418d4001826e44e435880b7064e0a1c0498e21054243bc11f90d90002072403e400b8012036400380b501990016002808b01b2002405b800500a601ac078812701360cea002c0270016001c00480d9016e001409b86b10112020489840058022001400680d9000e0cd41948013060a0b7404a8087009a023a009c009001a00441948335000a02dc06c834d000601d400981eb003a006200fc13f020900760f58143004500660f3811100ae05dc06781a48027001405b800300ea06b402a80f302860082008c00b001a0364004801102aa0bcc19a8329009e02dc03b851d08e602bc00e806527c22134428916b10fa11ec00c873d0026056c07c876d029e19dc0944013803a019405b8077058a156403780cb00f609340f1835b0e56004a00ec051058a047a008c0b700ee002c003800311ea07740a182788017001c004800b000e002400685ab01b20d34179807d018e133491c84fb04ea1ba400a86ed0ddd003600682fd0012036400380b700ee0774001834d0452087c04082f1227203dc16680a5002211d48224011a07e449c0a89418801b002400382fd0017031c3cf807c8013001c08480090476109411980ef0c06)) (q (ReplayFast.packedGroup 3 0x1ca405b80e1011206bc23c820321310046000929906b6000c05a80098022013a003c1970007023c0048003000200ac295801a800701cc0158093050e07140c28327030607340b080b702da02240a680150006070c08c800703b5000e0e28003092d0056049817f01fe3a2a004c013011e058402783270056002404a401380560452008c0cb004d003e0248026801b0b24013400b845a010a004c4dd004d001e28a8042800b01dc0134003801e061400b4001800a002c02f800901b2001c01380010102000c19a82ab0b9a0034008804f015e042a008c00302290036388849303fa07dc00a8035003d000602f80270006) (q (ReplayFast.packedGroup 1 0x3404a400780124a940278001005604040148006801300041948009001e01ca004c003000202c40044007a54a09dc074800a800300040038011026e) (ReplayFast.packedGroup 0 0x2602dc0038001000a013c0438003098a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32083 : (runProg 6 (evenMask 217) (s32083,get4 s32083 0) p32083).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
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
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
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
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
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
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h30 h36 h64 h78 h84 h87 h90 h92 h93 h104 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u26 := (R u90 Z1307 90)
  have u28 := (R u92 Z1413 92)
  have u29 := (R u93 Z1466 93)
  have u94 := (R u30 Z1519 30)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32083 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3602,Z7032,(R u1 Z4 1)⟩,⟨(R Z825 u78 78),Z4644,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R Z1966 u40 40),Z5220,(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨(R u113 Z2708 113),Z5982,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z158,Z3831,(R Z7339 u16 16),Z158⟩,⟨(R u30 Z1110 30),Z4848,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z2202,(R Z5381 u84 84),Z2202,Z2202⟩,⟨(R (R Z2865 u40 40) u64 64),Z6218,(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨Z335,Z4114,(R (R Z7617 u64 64) u128 128),Z335⟩,⟨(R u92 (R u90 Z1349 90) 92),(R (R Z4975 u23 23) u87 87),(R u92 (R u90 Z1349 90) 92),(R u92 (R u90 Z1349 90) 92)⟩,⟨(R u109 Z2321 109),Z5504,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3073 u64 64),Z6502,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u43 Z532 43),(R (R Z4373 u23 23) u87 87),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R (R Z5106 u23 23) u36 36) u78 78) u87 87),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨Z2522,(R Z5674 u36 36),Z2522,Z2522⟩,⟨Z3357,Z6785,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3641,(R (R Z7172 u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z906,Z4732,Z906,Z906⟩,⟨(R Z2017 u40 40),Z5255,(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2750,Z6032,Z2750,Z2750⟩⟩,⟨⟨Z194,Z3868,(R Z7395 u16 16),Z194⟩,⟨(R Z1142 u94 94),(R (R (R Z4907 u23 23) u78 78) u87 87),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u107 Z2228 107),(R Z5409 u84 84),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u49 Z2911 49),(R Z6278 u16 16),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R (R Z4156 u36 36) u78 78),(R (R Z7684 u64 64) u128 128),(R (R Z378 u16 16) u40 40)⟩,⟨(R u92 Z1395 92),(R Z5026 u36 36),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u45 Z2337 45),(R (R Z5543 u23 23) u87 87),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u45 Z3113 45),Z6640,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R Z4401 u23 23) u87 87),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R Z1754 u36 36),(R Z5137 u78 78),(R Z1754 u36 36),(R Z1754 u36 36)⟩,⟨(R u113 Z2554 113),(R Z5756 u36 36),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3432,(R (R Z6862 u64 64) u128 128),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3719,Z7275,(R u65 Z62 65)⟩,⟨Z993,(R (R Z4770 u23 23) u87 87),Z993,Z993⟩,⟨(R u104 Z2083 104),Z5307,(R u104 Z2083 104),(R u104 Z2083 104)⟩,⟨Z2780,Z6096,Z2780,Z2780⟩⟩,⟨⟨Z258,Z3976,Z7430,Z258⟩,⟨(R Z1223 u23 23),Z4931,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u43 Z2246 43),(R (R Z5429 u23 23) u87 87),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u90 Z2979 90),Z6334,(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u104 Z397 104),(R (R Z4197 u23 23) u87 87),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R (R u93 Z1514 93) u94 94),Z5053,(R (R u93 Z1514 93) u94 94),(R (R u93 Z1514 93) u94 94)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z5562 u23 23) u87 87),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3179 u64 64),Z6694,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u45 Z633 45),Z4474,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u107 Z1815 107),(R Z5170 u78 78),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2605 113),(R Z5794 u36 36),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3488,(R Z6919 u16 16),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3773,(R Z7309 u16 16),(R u1 Z101 1)⟩,⟨(R Z1091 u87 87),Z4810,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u104 Z2099 104),(R (R (R Z5338 u23 23) u84 84) u87 87),(R u104 Z2099 104),(R u104 Z2099 104)⟩,⟨Z2821,Z6156,Z2821,Z2821⟩⟩,⟨⟨Z296,Z4048,Z7504,Z296⟩,⟨(R (R Z1276 u26 26) u29 29),Z4954,(R (R Z1276 u26 26) u29 29),(R (R Z1276 u26 26) u29 29)⟩,⟨(R u45 Z2300 45),(R Z5480 u36 36),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u43 Z3009 43),(R (R Z6400 u64 64) u128 128),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z477,(R (R Z4280 u36 36) u84 84),Z477,Z477⟩,⟨Z1582,(R (R Z5076 u78 78) u84 84),Z1582,Z1582⟩,⟨(R u49 Z2503 49),(R (R Z5578 u23 23) u87 87),(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨(R Z3260 u128 128),(R (R Z6747 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z772,Z4570,Z772,Z772⟩,⟨Z1890,(R (R Z5199 u36 36) u84 84),Z1890,Z1890⟩,⟨Z2665,Z5868,Z2665,Z2665⟩,⟨Z3524,(R (R Z6958 u64 64) u128 128),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3613,(R (R Z7052 u64 64) u128 128),(R u1 Z16 1)⟩,⟨(R Z829 u78 78),Z4684,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u104 Z1970 104),(R (R (R Z5226 u23 23) u36 36) u87 87),(R u104 Z1970 104),(R u104 Z1970 104)⟩,⟨(R u113 Z2718 113),Z6000,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z174,Z3845,(R Z7348 u16 16),Z174⟩,⟨Z1114,Z4865,Z1114,Z1114⟩,⟨Z2206,(R (R Z5385 u36 36) u84 84),Z2206,Z2206⟩,⟨Z2870,(R (R Z6230 u64 64) u128 128),Z2870,Z2870⟩⟩,⟨⟨Z348,(R Z4124 u78 78),(R (R Z7632 u64 64) u128 128),Z348⟩,⟨Z1371,Z4992,Z1371,Z1371⟩,⟨(R u109 Z2325 109),Z5508,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3077 u28 28) u64 64),Z6518,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4381 u23 23) u87 87),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u92 Z1668 92),(R (R (R Z5110 u23 23) u78 78) u87 87),(R u92 Z1668 92),(R u92 Z1668 92)⟩,⟨(R u49 Z2526 49),Z5685,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3375,Z6790,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3672,(R Z7176 u16 16),(R u65 Z34 65)⟩,⟨(R u90 Z927 90),Z4739,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z2022,Z5271,Z2022,Z2022⟩,⟨Z2762,Z6044,Z2762,Z2762⟩⟩,⟨⟨Z218,Z3875,Z7403,Z218⟩,⟨(R Z1147 u94 94),(R Z4913 u78 78),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u107 Z2233 107),(R Z5414 u84 84),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2947,(R (R (R Z6290 u16 16) u64 64) u128 128),Z2947,Z2947⟩⟩,⟨⟨Z382,(R Z4168 u78 78),(R (R Z7726 u64 64) u128 128),Z382⟩,⟨(R u92 (R u90 Z1443 90) 92),Z5033,(R u92 (R u90 Z1443 90) 92),(R u92 (R u90 Z1443 90) 92)⟩,⟨(R u109 Z2357 109),(R (R Z5547 u23 23) u87 87),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 Z3134 109),(R (R Z6650 u64 64) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u92 Z597 92),(R (R Z4405 u23 23) u87 87),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨Z1772,(R Z5153 u78 78),Z1772,Z1772⟩,⟨(R u113 Z2558 113),Z5762,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3437,(R (R Z6883 u64 64) u128 128),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3756,(R (R Z7292 u64 64) u128 128),(R u65 Z66 65)⟩,⟨Z1001,Z4781,Z1001,Z1001⟩,⟨(R u104 Z2087 104),Z5311,(R u104 Z2087 104),(R u104 Z2087 104)⟩,⟨Z2784,(R Z6108 u16 16),Z2784,Z2784⟩⟩,⟨⟨Z266,(R (R Z3994 u23 23) u87 87),Z7440,Z266⟩,⟨Z1241,Z4935,Z1241,Z1241⟩,⟨(R u107 Z2269 107),Z5447,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u90 Z2985 90),(R (R Z6348 u64 64) u128 128),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4220 u36 36),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1518 93),(R (R Z5057 u78 78) u84 84),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R (R Z2457 u16 16) u40 40),(R (R Z5566 u23 23) u87 87),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨(R (R Z3206 u94 94) u128 128),Z6702,(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4492,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u104 Z1864 104),(R Z5180 u78 78),(R u104 Z1864 104),(R u104 Z1864 104)⟩,⟨(R u113 Z2617 113),(R Z5806 u36 36),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3495,(R Z6928 u16 16),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3800,(R (R (R Z7319 u16 16) u64 64) u128 128),(R u65 Z116 65)⟩,⟨Z1098,(R (R Z4816 u23 23) u87 87),Z1098,Z1098⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5355 u84 84),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z2835 u87 87),(R (R Z6168 u64 64) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z300,Z4062,Z7541,Z300⟩,⟨(R u90 Z1283 90),Z4961,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u45 Z2307 45),Z5487,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u107 Z3028 107),Z6440,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z489,(R Z4305 u84 84),Z489,Z489⟩,⟨(R u93 Z1601 93),(R (R Z5082 u78 78) u84 84),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u113 Z2508 113),(R (R Z5582 u23 23) u87 87),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3317,(R (R Z6763 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨Z776,Z4584,Z776,Z776⟩,⟨(R u45 Z1904 45),(R Z5204 u84 84),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2675,Z5954,Z2675,Z2675⟩,⟨Z3548,Z6975,Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3617,(R (R (R Z7067 u16 16) u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4700,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u104 Z1981 104),(R (R Z5230 u23 23) u87 87),(R u104 Z1981 104),(R u104 Z1981 104)⟩,⟨(R u113 Z2726 113),Z6014,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z182,Z3858,(R (R (R Z7382 u16 16) u64 64) u128 128),Z182⟩,⟨Z1125,(R Z4873 u36 36),Z1125,Z1125⟩,⟨(R u43 Z2216 43),(R Z5394 u84 84),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u104 Z2878 104),(R Z6240 u16 16),(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨(R Z352 u87 87),(R Z4132 u78 78),(R (R Z7666 u64 64) u128 128),(R Z352 u87 87)⟩,⟨(R Z1383 u28 28),Z5000,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2329,(R (R Z5525 u23 23) u87 87),Z2329,Z2329⟩,⟨(R u92 Z3087 92),(R (R Z6532 u64 64) u128 128),(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨(R u107 Z557 107),(R (R (R Z4385 u23 23) u36 36) u87 87),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R (R Z5114 u23 23) u78 78) u87 87),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2530 49),Z5698,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3392,Z6798,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3688,(R (R (R Z7187 u16 16) u64 64) u128 128),(R u1 Z38 1)⟩,⟨(R Z959 u23 23),Z4749,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z2048,(R Z5283 u36 36),Z2048,Z2048⟩,⟨Z2771,Z6072,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z227 65),Z3881,Z7411,(R u65 Z227 65)⟩,⟨Z1214,(R Z4918 u78 78),Z1214,Z1214⟩,⟨(R u107 Z2237 107),(R (R Z5421 u23 23) u87 87),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2958,Z6300,Z2958,Z2958⟩⟩,⟨⟨Z387,(R Z4180 u78 78),Z7844,Z387⟩,⟨(R u92 (R u90 Z1451 90) 92),Z5044,(R u92 (R u90 Z1451 90) 92),(R u92 (R u90 Z1451 90) 92)⟩,⟨(R u109 Z2363 109),(R (R (R Z5553 u23 23) u36 36) u87 87),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u109 Z3143 109),Z6678,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u92 Z608 92),(R (R Z4410 u23 23) u87 87),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1778,(R (R Z5159 u36 36) u78 78),Z1778,Z1778⟩,⟨(R u49 Z2578 49),Z5772,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3454,(R (R Z6900 u64 64) u128 128),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3761,(R Z7300 u16 16),(R u65 Z70 65)⟩,⟨(R Z1015 u28 28),(R Z4787 u84 84),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨(R u104 Z2091 104),(R (R (R Z5330 u23 23) u84 84) u87 87),(R u104 Z2091 104),(R u104 Z2091 104)⟩,⟨Z2789,Z6116,Z2789,Z2789⟩⟩,⟨⟨Z272,Z4012,Z7469,Z272⟩,⟨(R (R Z1248 u84 84) u87 87),(R (R Z4943 u36 36) u84 84),(R (R Z1248 u84 84) u87 87),(R (R Z1248 u84 84) u87 87)⟩,⟨(R u107 Z2273 107),Z5451,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2989,Z6374,Z2989,Z2989⟩⟩,⟨⟨(R u65 Z434 65),Z4246,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u30 Z1539 30),(R Z5065 u78 78),(R u30 Z1539 30),(R u30 Z1539 30)⟩,⟨(R u104 Z2476 104),(R (R Z5570 u23 23) u87 87),(R u104 Z2476 104),(R u104 Z2476 104)⟩,⟨(R (R Z3210 u94 94) u128 128),(R Z6715 u16 16),(R (R Z3210 u94 94) u128 128),(R (R Z3210 u94 94) u128 128)⟩⟩,⟨⟨(R Z693 u16 16),Z4504,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u104 Z1875 104),(R Z5185 u78 78),(R u104 Z1875 104),(R u104 Z1875 104)⟩,⟨Z2637,Z5828,Z2637,Z2637⟩,⟨Z3501,Z6933,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3814,(R Z7327 u16 16),(R u65 Z126 65)⟩,⟨Z1102,(R (R Z4821 u23 23) u87 87),Z1102,Z1102⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5361 u84 84),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2839 u87 87),Z6178,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z307,Z4084,(R (R Z7566 u64 64) u128 128),Z307⟩,⟨(R u92 (R u90 Z1335 90) 92),Z4965,(R u92 (R u90 Z1335 90) 92),(R u92 (R u90 Z1335 90) 92)⟩,⟨(R u45 Z2311 45),Z5495,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u107 Z3037 107),Z6450,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u90 Z501 90),(R Z4312 u84 84),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1608,(R (R Z5086 u78 78) u84 84),Z1608,Z1608⟩,⟨(R u113 Z2512 113),(R (R Z5586 u23 23) u87 87),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3324,(R Z6767 u16 16),Z3324,Z3324⟩⟩,⟨⟨Z811,(R Z4604 u36 36),Z811,Z811⟩,⟨Z1939,(R (R Z5208 u23 23) u87 87),Z1939,Z1939⟩,⟨(R Z2679 u84 84),Z5962,(R Z2679 u84 84),(R Z2679 u84 84)⟩,⟨Z3559,Z6980,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3632,Z7113,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4715,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1986,(R (R Z5234 u23 23) u87 87),Z1986,Z1986⟩,⟨Z2737,Z6022,Z2737,Z2737⟩⟩,⟨⟨(R Z190 u84 84),Z3862,(R (R (R Z7391 u16 16) u64 64) u128 128),(R Z190 u84 84)⟩,⟨Z1133,Z4900,Z1133,Z1133⟩,⟨(R u43 Z2224 43),(R Z5402 u84 84),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2888 u128 128),(R Z6264 u16 16),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z359,(R (R (R Z4136 u23 23) u78 78) u87 87),Z7678,Z359⟩,⟨(R u92 Z1391 92),Z5015,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u45 Z2333 45),(R (R Z5529 u23 23) u87 87),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3099 u128 128),(R (R Z6626 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R Z4396 u23 23) u87 87),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5132 u78 78),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2550 113),Z5705,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3403,Z6824,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3713,(R (R Z7237 u64 64) u128 128),(R u1 Z42 1)⟩,⟨(R Z986 u84 84),(R Z4763 u78 78),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u104 Z2079 104),Z5301,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨Z2776,Z6086,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z239 65),Z3885,(R (R Z7422 u64 64) u128 128),(R u65 Z239 65)⟩,⟨Z1219,Z4922,Z1219,Z1219⟩,⟨(R u107 Z2241 107),(R (R Z5425 u23 23) u87 87),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z2971 u26 26),Z6320,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4190 u84 84),(R (R Z7851 u64 64) u128 128),(R u104 Z392 104)⟩,⟨(R u93 Z1503 93),Z5049,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R (R Z5557 u23 23) u36 36) u87 87),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6686 u64 64) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4414 u23 23) u87 87),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1782,(R (R Z5164 u36 36) u78 78),Z1782,Z1782⟩,⟨(R u49 Z2591 49),Z5779,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3463,Z6913,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3765,(R Z7305 u16 16),(R u1 Z89 1)⟩,⟨(R Z1065 u23 23),(R (R Z4799 u23 23) u87 87),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u104 Z2095 104),(R (R (R Z5334 u23 23) u84 84) u87 87),(R u104 Z2095 104),(R u104 Z2095 104)⟩,⟨Z2804,Z6140,Z2804,Z2804⟩⟩,⟨⟨Z289,Z4036,(R (R Z7485 u64 64) u128 128),Z289⟩,⟨(R (R Z1252 u84 84) u87 87),(R Z4949 u84 84),(R (R Z1252 u84 84) u87 87),(R (R Z1252 u84 84) u87 87)⟩,⟨(R u107 Z2277 107),(R Z5474 u36 36),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z2993,Z6386,Z2993,Z2993⟩⟩,⟨⟨Z466,(R (R (R Z4258 u23 23) u84 84) u87 87),Z466,Z466⟩,⟨(R u30 (R Z1545 u26 26) 30),(R Z5070 u78 78),(R u30 (R Z1545 u26 26) 30),(R u30 (R Z1545 u26 26) 30)⟩,⟨(R u49 Z2491 49),(R (R Z5574 u23 23) u87 87),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3235 u64 64),(R (R Z6730 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4554 u36 36),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u104 Z1881 104),(R Z5190 u78 78),(R u104 Z1881 104),(R u104 Z1881 104)⟩,⟨(R Z2651 u36 36),Z5855,(R Z2651 u36 36),(R Z2651 u36 36)⟩,⟨Z3517,Z6942,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z139,Z3826,(R Z7332 u16 16),Z139⟩,⟨(R u30 Z1106 30),(R (R Z4825 u23 23) u87 87),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z2177,(R Z5376 u84 84),Z2177,Z2177⟩,⟨Z2847,Z6206,Z2847,Z2847⟩⟩,⟨⟨(R Z321 u23 23),Z4105,(R (R Z7577 u64 64) u128 128),(R Z321 u23 23)⟩,⟨(R u90 Z1342 90),(R (R Z4971 u23 23) u87 87),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u109 Z2315 109),Z5500,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u107 Z3045 107),Z6480,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u43 Z519 43),Z4350,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1617,(R Z5094 u78 78),Z1617,Z1617⟩,⟨(R u113 Z2516 113),Z5666,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3328,(R (R (R Z6778 u16 16) u64 64) u128 128),Z3328,Z3328⟩⟩,⟨⟨Z821,(R Z4620 u36 36),Z821,Z821⟩,⟨Z1953,Z5216,Z1953,Z1953⟩,⟨(R u49 Z2688 49),Z5972,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3575,Z7017,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3608,(R (R Z7033 u64 64) u128 128),(R u1 Z5 1)⟩,⟨(R Z826 u78 78),Z4648,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R Z1967 u40 40),Z5221,(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨(R u113 Z2712 113),Z5984,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z164 u36 36),Z3833,(R Z7340 u16 16),(R Z164 u36 36)⟩,⟨Z1111,(R Z4859 u36 36),Z1111,Z1111⟩,⟨Z2203,(R (R Z5382 u36 36) u84 84),Z2203,Z2203⟩,⟨(R (R Z2866 u40 40) u64 64),Z6220,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨Z341,Z4116,(R (R Z7626 u64 64) u128 128),Z341⟩,⟨(R u90 Z1353 90),(R (R Z4976 u23 23) u87 87),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u109 Z2322 109),Z5505,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3074 u28 28) u64 64),Z6506,(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4374 u23 23) u87 87),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u92 Z1656 92),(R (R (R Z5107 u23 23) u78 78) u87 87),(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R u49 Z2523 49),(R Z5676 u36 36),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3361,Z6786,Z3361,Z3361⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3649,(R Z7173 u16 16),(R u65 Z30 65)⟩,⟨(R Z907 u26 26),Z4734,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R Z2018 u40 40),Z5256,(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2754,Z6034,Z2754,Z2754⟩⟩,⟨⟨(R u1 Z195 1),Z3870,(R (R (R Z7396 u16 16) u64 64) u128 128),(R u1 Z195 1)⟩,⟨(R Z1143 u94 94),(R Z4909 u78 78),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u107 Z2229 107),(R Z5410 u84 84),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2916,(R Z6280 u16 16),Z2916,Z2916⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R Z4160 u78 78),(R (R Z7686 u64 64) u128 128),(R (R Z379 u16 16) u40 40)⟩,⟨Z1412,(R Z5027 u36 36),Z1412,Z1412⟩,⟨(R u45 Z2338 45),(R (R Z5544 u23 23) u87 87),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u45 Z3117 45),Z6642,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z593,(R (R Z4402 u23 23) u87 87),Z593,Z593⟩,⟨(R Z1755 u36 36),(R (R Z5148 u36 36) u78 78),(R Z1755 u36 36),(R Z1755 u36 36)⟩,⟨(R u113 Z2555 113),(R Z5757 u36 36),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3433,(R (R Z6868 u64 64) u128 128),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3733,(R (R Z7286 u64 64) u128 128),(R u65 Z63 65)⟩,⟨Z995,Z4772,Z995,Z995⟩,⟨(R u104 Z2084 104),Z5308,(R u104 Z2084 104),(R u104 Z2084 104)⟩,⟨Z2781,(R (R Z6098 u64 64) u128 128),Z2781,Z2781⟩⟩,⟨⟨Z261,(R Z3980 u78 78),Z7432,Z261⟩,⟨(R Z1224 u23 23),Z4932,(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨(R u43 Z2248 43),(R (R Z5430 u23 23) u87 87),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u90 Z2982 90),Z6336,(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u104 Z398 104),(R (R Z4198 u23 23) u87 87),(R u104 Z398 104),(R u104 Z398 104)⟩,⟨(R (R u93 Z1515 93) u94 94),Z5054,(R (R u93 Z1515 93) u94 94),(R (R u93 Z1515 93) u94 94)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z5563 u23 23) u87 87),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3189,Z6696,Z3189,Z3189⟩⟩,⟨⟨(R u109 Z657 109),Z4476,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u107 Z1818 107),(R Z5171 u78 78),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2613 113),(R Z5802 u36 36),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3489,(R Z6920 u16 16),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3774,(R Z7315 u16 16),(R u1 Z102 1)⟩,⟨Z1095,Z4811,Z1095,Z1095⟩,⟨(R u104 Z2100 104),(R (R (R Z5339 u23 23) u84 84) u87 87),(R u104 Z2100 104),(R u104 Z2100 104)⟩,⟨Z2827,Z6160,Z2827,Z2827⟩⟩,⟨⟨(R Z297 u78 78),(R Z4052 u78 78),Z7507,(R Z297 u78 78)⟩,⟨(R Z1278 u26 26),(R Z4957 u36 36),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u45 Z2301 45),Z5483,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u43 Z3011 43),Z6404,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4292 u84 84),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1591,(R (R Z5078 u78 78) u84 84),Z1591,Z1591⟩,⟨(R u49 Z2505 49),(R (R Z5579 u23 23) u87 87),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3261 u128 128),Z6749,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z773,Z4572,Z773,Z773⟩,⟨(R u45 Z1892 45),(R Z5200 u84 84),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2666,Z5870,Z2666,Z2666⟩,⟨Z3545,Z6959,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3614,(R Z7056 u16 16),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4688,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u104 Z1973 104),(R (R Z5227 u23 23) u87 87),(R u104 Z1973 104),(R u104 Z1973 104)⟩,⟨(R u113 Z2719 113),Z6002,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z176,Z3847,(R (R (R Z7352 u16 16) u64 64) u128 128),Z176⟩,⟨(R u30 Z1115 30),Z4866,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u43 Z2212 43),(R (R Z5386 u36 36) u84 84),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u104 Z2872 104),(R (R Z6232 u64 64) u128 128),(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨(R Z349 u87 87),(R (R Z4125 u78 78) u84 84),Z7639,(R Z349 u87 87)⟩,⟨Z1374,(R Z4993 u36 36),Z1374,Z1374⟩,⟨(R u109 Z2326 109),(R (R Z5522 u23 23) u87 87),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3078 u28 28) u64 64),Z6522,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4382 u23 23) u87 87),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R Z1675 u94 94) u128 128),(R (R (R Z5111 u23 23) u78 78) u87 87),(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R u49 Z2527 49),Z5695,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3376,(R (R Z6792 u64 64) u128 128),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z35,Z3674,(R Z7183 u16 16),Z35⟩,⟨(R Z932 u84 84),(R Z4742 u36 36),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u104 Z2028 104),(R Z5279 u36 36),(R u104 Z2028 104),(R u104 Z2028 104)⟩,⟨Z2764,Z6048,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z221 65),Z3876,Z7406,(R u65 Z221 65)⟩,⟨Z1201,(R Z4915 u78 78),Z1201,Z1201⟩,⟨(R u107 Z2234 107),(R Z5415 u84 84),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2949,(R (R (R Z6292 u16 16) u64 64) u128 128),Z2949,Z2949⟩⟩,⟨⟨(R u104 Z383 104),(R Z4170 u78 78),Z7798,(R u104 Z383 104)⟩,⟨(R u92 Z1445 92),Z5039,(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u109 Z2358 109),(R (R Z5548 u23 23) u87 87),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 Z3137 109),(R (R Z6652 u64 64) u128 128),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u92 Z599 92),(R (R Z4407 u23 23) u87 87),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1774,(R Z5154 u78 78),Z1774,Z1774⟩,⟨Z2574,Z5763,Z2574,Z2574⟩,⟨Z3439,(R Z6885 u16 16),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3758,(R Z7293 u16 16),(R u65 Z67 65)⟩,⟨Z1002,Z4782,Z1002,Z1002⟩,⟨(R u104 Z2088 104),Z5312,(R u104 Z2088 104),(R u104 Z2088 104)⟩,⟨Z2785,Z6110,Z2785,Z2785⟩⟩,⟨⟨Z267,(R (R Z3995 u23 23) u87 87),(R (R Z7443 u64 64) u128 128),Z267⟩,⟨Z1242,Z4936,Z1242,Z1242⟩,⟨(R u107 Z2270 107),Z5448,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2986,Z6356,Z2986,Z2986⟩⟩,⟨⟨(R u1 Z420 1),Z4224,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u30 Z1533 30),(R (R (R Z5059 u23 23) u78 78) u87 87),(R u30 Z1533 30),(R u30 Z1533 30)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z5567 u23 23) u87 87),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R (R Z3207 u94 94) u128 128),(R (R Z6708 u64 64) u128 128),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4496,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u104 Z1869 104),(R Z5181 u78 78),(R u104 Z1869 104),(R u104 Z1869 104)⟩,⟨Z2626,(R Z5809 u36 36),Z2626,Z2626⟩,⟨Z3496,(R Z6930 u16 16),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3810,(R Z7320 u16 16),(R u65 Z117 65)⟩,⟨Z1099,(R (R (R Z4817 u23 23) u36 36) u87 87),Z1099,Z1099⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5357 u84 84),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2836 u87 87),(R Z6170 u16 16),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z302,Z4063,Z7547,Z302⟩,⟨(R u90 Z1284 90),Z4962,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u45 Z2308 45),Z5491,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u107 Z3031 107),Z6444,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4306 u84 84),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u93 Z1602 93),(R (R Z5083 u78 78) u84 84),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u113 Z2509 113),(R (R Z5583 u23 23) u87 87),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3321,(R Z6764 u16 16),Z3321,Z3321⟩⟩,⟨⟨Z808,Z4588,Z808,Z808⟩,⟨(R u109 Z1918 109),(R Z5205 u84 84),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2676 u84 84),Z5956,(R Z2676 u84 84),(R Z2676 u84 84)⟩,⟨Z3553,Z6977,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3618,Z7068,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4704,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u104 Z1982 104),(R (R Z5231 u23 23) u87 87),(R u104 Z1982 104),(R u104 Z1982 104)⟩,⟨Z2731,Z6016,Z2731,Z2731⟩⟩,⟨⟨Z185,Z3859,(R Z7388 u16 16),Z185⟩,⟨Z1127,(R Z4874 u36 36),Z1127,Z1127⟩,⟨(R u43 Z2221 43),(R Z5395 u84 84),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2879,(R Z6246 u16 16),Z2879,Z2879⟩⟩,⟨⟨Z353,(R (R (R Z4133 u23 23) u78 78) u87 87),Z7668,Z353⟩,⟨(R Z1384 u28 28),Z5001,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 Z2330 45),(R (R Z5526 u23 23) u87 87),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u92 Z3093 92),Z6610,(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨(R u107 Z558 107),(R (R (R Z4387 u23 23) u36 36) u87 87),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5128 u78 78),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2531 49),Z5700,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3395,Z6801,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3707,Z7223,(R u1 Z39 1)⟩,⟨(R (R Z983 u84 84) u87 87),Z4750,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨(R u104 Z2076 104),Z5298,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2773,Z6074,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z232 65),Z3882,Z7412,(R u65 Z232 65)⟩,⟨Z1215,(R Z4919 u78 78),Z1215,Z1215⟩,⟨(R u107 Z2238 107),(R (R (R Z5422 u23 23) u36 36) u87 87),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2960,Z6304,Z2960,Z2960⟩⟩,⟨⟨(R u104 Z388 104),(R Z4183 u78 78),(R (R Z7845 u64 64) u128 128),(R u104 Z388 104)⟩,⟨(R u92 (R u90 Z1452 90) 92),Z5045,(R u92 (R u90 Z1452 90) 92),(R u92 (R u90 Z1452 90) 92)⟩,⟨(R Z2381 u78 78),(R (R (R Z5554 u23 23) u36 36) u87 87),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u109 Z3145 109),Z6680,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u92 Z611 92),(R (R Z4411 u23 23) u87 87),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1779,(R (R Z5161 u36 36) u78 78),Z1779,Z1779⟩,⟨(R u49 Z2579 49),Z5774,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3458,(R Z6901 u16 16),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3762,(R Z7302 u16 16),(R u65 Z71 65)⟩,⟨Z1042,(R (R Z4790 u36 36) u84 84),Z1042,Z1042⟩,⟨(R u104 Z2092 104),(R (R (R (R Z5331 u23 23) u36 36) u84 84) u87 87),(R u104 Z2092 104),(R u104 Z2092 104)⟩,⟨Z2792,Z6124,Z2792,Z2792⟩⟩,⟨⟨Z276,(R Z4016 u36 36),Z7471,Z276⟩,⟨(R (R Z1249 u84 84) u87 87),(R Z4946 u84 84),(R (R Z1249 u84 84) u87 87),(R (R Z1249 u84 84) u87 87)⟩,⟨(R u107 Z2274 107),Z5452,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u90 Z2990 90),Z6376,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨Z455,Z4248,Z455,Z455⟩,⟨(R u30 (R (R Z1540 u26 26) u29 29) 30),(R Z5067 u78 78),(R u30 (R (R Z1540 u26 26) u29 29) 30),(R u30 (R (R Z1540 u26 26) u29 29) 30)⟩,⟨(R u104 Z2479 104),(R (R Z5571 u23 23) u87 87),(R u104 Z2479 104),(R u104 Z2479 104)⟩,⟨Z3211,Z6716,Z3211,Z3211⟩⟩,⟨⟨Z724,Z4506,Z724,Z724⟩,⟨(R u104 Z1876 104),(R Z5186 u78 78),(R u104 Z1876 104),(R u104 Z1876 104)⟩,⟨Z2639,Z5830,Z2639,Z2639⟩,⟨Z3505,Z6934,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3816,(R Z7328 u16 16),(R u65 Z127 65)⟩,⟨(R u30 Z1103 30),(R (R Z4822 u23 23) u87 87),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z2155,(R Z5362 u84 84),Z2155,Z2155⟩,⟨Z2840,Z6184,Z2840,Z2840⟩⟩,⟨⟨Z309,(R Z4088 u36 36),Z7567,Z309⟩,⟨(R u92 (R u90 Z1336 90) 92),(R (R Z4967 u23 23) u87 87),(R u92 (R u90 Z1336 90) 92),(R u92 (R u90 Z1336 90) 92)⟩,⟨(R u45 Z2312 45),Z5496,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u107 Z3041 107),Z6466,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z4314 u23 23) u87 87),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u93 Z1610 93),(R (R Z5087 u78 78) u84 84),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u113 Z2513 113),(R Z5663 u36 36),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3325,(R Z6774 u16 16),Z3325,Z3325⟩⟩,⟨⟨Z812,(R Z4608 u36 36),Z812,Z812⟩,⟨Z1943,Z5210,Z1943,Z1943⟩,⟨(R Z2680 u84 84),Z5964,(R Z2680 u84 84),(R Z2680 u84 84)⟩,⟨Z3560,(R (R Z6981 u64 64) u128 128),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3635,(R (R Z7117 u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z883,Z4716,Z883,Z883⟩,⟨Z1988,Z5248,Z1988,Z1988⟩,⟨Z2742,Z6024,Z2742,Z2742⟩⟩,⟨⟨(R Z191 u84 84),Z3863,(R Z7392 u16 16),(R Z191 u84 84)⟩,⟨Z1134,Z4903,Z1134,Z1134⟩,⟨(R u43 Z2225 43),(R Z5404 u84 84),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2893,(R Z6266 u16 16),Z2893,Z2893⟩⟩,⟨⟨Z365,(R Z4142 u78 78),Z7679,Z365⟩,⟨(R u92 Z1392 92),Z5020,(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u45 Z2334 45),(R (R Z5530 u23 23) u87 87),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3105,(R (R Z6628 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4397 u23 23) u87 87),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1731,(R Z5133 u78 78),Z1731,Z1731⟩,⟨(R u113 Z2551 113),Z5707,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3412,(R (R Z6828 u64 64) u128 128),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3715,Z7267,(R u1 Z43 1)⟩,⟨(R Z988 u87 87),(R Z4766 u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u104 Z2080 104),Z5302,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z2777,Z6090,Z2777,Z2777⟩⟩,⟨⟨Z244,Z3886,Z7423,Z244⟩,⟨Z1220,(R (R Z4923 u23 23) u87 87),Z1220,Z1220⟩,⟨Z2242,(R (R Z5426 u23 23) u87 87),Z2242,Z2242⟩,⟨(R Z2972 u26 26),Z6322,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨Z393,(R Z4192 u84 84),(R (R Z7852 u64 64) u128 128),Z393⟩,⟨(R u93 Z1506 93),Z5050,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R (R Z5558 u23 23) u36 36) u87 87),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3158,(R (R Z6688 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u45 Z625 45),(R (R Z4415 u23 23) u87 87),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u43 Z1801 43),(R Z5166 u78 78),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2602 113),Z5781,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3464,(R (R Z6916 u64 64) u128 128),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3767,(R (R (R Z7306 u16 16) u64 64) u128 128),(R u1 Z91 1)⟩,⟨(R Z1067 u29 29),Z4801,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R u104 Z2096 104),(R (R (R Z5335 u23 23) u84 84) u87 87),(R u104 Z2096 104),(R u104 Z2096 104)⟩,⟨(R Z2813 u23 23),Z6142,(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨Z292,Z4041,(R (R Z7487 u64 64) u128 128),Z292⟩,⟨(R Z1253 u84 84),(R Z4950 u84 84),(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨(R u107 Z2278 107),(R Z5477 u36 36),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z2999,Z6392,Z2999,Z2999⟩⟩,⟨⟨Z470,(R (R (R Z4259 u23 23) u84 84) u87 87),Z470,Z470⟩,⟨Z1572,(R Z5071 u78 78),Z1572,Z1572⟩,⟨(R u49 Z2492 49),(R (R Z5575 u23 23) u87 87),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3236 u64 64),(R Z6732 u16 16),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4556 u36 36),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u104 Z1882 104),(R Z5192 u78 78),(R u104 Z1882 104),(R u104 Z1882 104)⟩,⟨Z2659,Z5856,Z2659,Z2659⟩,⟨Z3519,Z6943,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z141,Z3828,(R Z7335 u16 16),Z141⟩,⟨Z1107,Z4839,Z1107,Z1107⟩,⟨Z2178,(R Z5377 u84 84),Z2178,Z2178⟩,⟨Z2853,Z6208,Z2853,Z2853⟩⟩,⟨⟨(R Z323 u23 23),Z4107,Z7584,(R Z323 u23 23)⟩,⟨(R u90 Z1343 90),(R (R Z4972 u23 23) u87 87),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u109 Z2316 109),Z5501,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3047,Z6486,Z3047,Z3047⟩⟩,⟨⟨(R u43 Z521 43),Z4352,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R Z1623 u87 87),(R Z5096 u78 78),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2517 113),Z5669,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3339,Z6779,Z3339,Z3339⟩⟩,⟨⟨Z822,Z4628,Z822,Z822⟩,⟨Z1962,Z5217,Z1962,Z1962⟩,⟨(R u49 Z2692 49),Z5974,(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3578,Z7018,Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3609,(R (R Z7035 u64 64) u128 128),(R u1 Z8 1)⟩,⟨(R Z827 u78 78),Z4676,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1968,(R (R Z5223 u23 23) u87 87),Z1968,Z1968⟩,⟨(R u113 Z2713 113),Z5986,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z165 u36 36),Z3842,(R Z7341 u16 16),(R Z165 u36 36)⟩,⟨(R u30 Z1112 30),Z4860,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z2204,(R (R Z5383 u36 36) u84 84),Z2204,Z2204⟩,⟨Z2867,Z6222,Z2867,Z2867⟩⟩,⟨⟨Z344,Z4120,(R (R Z7629 u64 64) u128 128),Z344⟩,⟨(R (R u90 Z1358 90) u94 94),(R (R Z4977 u23 23) u87 87),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u109 Z2323 109),Z5506,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3075 u28 28) u64 64),Z6508,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4375 u23 23) u87 87),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u92 Z1657 92),(R (R (R Z5108 u23 23) u78 78) u87 87),(R u92 Z1657 92),(R u92 Z1657 92)⟩,⟨(R u49 Z2524 49),(R Z5678 u36 36),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3372,Z6788,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3651,(R Z7174 u16 16),(R u65 Z31 65)⟩,⟨(R Z908 u26 26),Z4736,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R Z2020 u40 40),Z5257,(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2756,Z6036,Z2756,Z2756⟩⟩,⟨⟨(R u1 Z200 1),Z3873,(R (R (R Z7397 u16 16) u64 64) u128 128),(R u1 Z200 1)⟩,⟨(R Z1145 u94 94),(R Z4911 u78 78),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u107 Z2230 107),(R Z5412 u84 84),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2942,(R Z6284 u16 16),Z2942,Z2942⟩⟩,⟨⟨Z380,(R Z4161 u78 78),(R (R Z7687 u64 64) u128 128),Z380⟩,⟨(R u92 (R u90 Z1440 90) 92),(R Z5028 u36 36),(R u92 (R u90 Z1440 90) 92),(R u92 (R u90 Z1440 90) 92)⟩,⟨(R u45 Z2339 45),(R (R Z5545 u23 23) u87 87),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u45 Z3119 45),Z6646,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u92 Z594 92),(R (R Z4403 u23 23) u87 87),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1768,(R Z5151 u78 78),Z1768,Z1768⟩,⟨(R u113 Z2556 113),(R Z5759 u36 36),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3434,(R (R Z6877 u64 64) u128 128),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3735,(R (R Z7289 u64 64) u128 128),(R u65 Z64 65)⟩,⟨Z996,Z4779,Z996,Z996⟩,⟨(R u104 Z2085 104),Z5309,(R u104 Z2085 104),(R u104 Z2085 104)⟩,⟨Z2782,(R (R Z6100 u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨Z262,(R Z3988 u84 84),(R (R Z7433 u64 64) u128 128),Z262⟩,⟨(R Z1226 u23 23),Z4933,(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨(R u43 Z2249 43),(R Z5445 u36 36),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2983,Z6342,Z2983,Z2983⟩⟩,⟨⟨(R u104 Z399 104),(R (R Z4199 u23 23) u87 87),(R u104 Z399 104),(R u104 Z399 104)⟩,⟨(R (R u93 Z1516 93) u94 94),Z5055,(R (R u93 Z1516 93) u94 94),(R (R u93 Z1516 93) u94 94)⟩,⟨Z2435,(R (R Z5564 u23 23) u87 87),Z2435,Z2435⟩,⟨Z3201,(R (R Z6698 u64 64) u128 128),Z3201,Z3201⟩⟩,⟨⟨(R u109 Z659 109),(R Z4480 u36 36),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u107 Z1819 107),(R Z5175 u78 78),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2614 113),(R Z5803 u36 36),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3491,(R Z6925 u16 16),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3794,(R Z7316 u16 16),(R u1 Z104 1)⟩,⟨Z1096,Z4812,Z1096,Z1096⟩,⟨(R u104 Z2101 104),(R Z5353 u84 84),(R u104 Z2101 104),(R u104 Z2101 104)⟩,⟨Z2830,Z6162,Z2830,Z2830⟩⟩,⟨⟨(R Z298 u78 78),(R Z4060 u84 84),(R (R Z7511 u64 64) u128 128),(R Z298 u78 78)⟩,⟨(R (R Z1279 u26 26) u29 29),Z4958,(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨(R u45 Z2303 45),Z5485,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u43 Z3016 43),Z6424,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4296 u84 84),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R (R Z1593 u23 23) u29 29),(R (R (R Z5079 u36 36) u78 78) u84 84),(R (R Z1593 u23 23) u29 29),(R (R Z1593 u23 23) u29 29)⟩,⟨(R u113 Z2506 113),(R (R Z5580 u23 23) u87 87),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3262 u128 128),Z6750,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z774,Z4576,Z774,Z774⟩,⟨(R u45 Z1898 45),(R Z5202 u84 84),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2668,Z5871,Z2668,Z2668⟩,⟨Z3546,Z6967,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3615,(R Z7065 u16 16),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4692,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1975,(R (R Z5228 u23 23) u87 87),Z1975,Z1975⟩,⟨(R u113 Z2720 113),Z6010,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z178,Z3848,(R (R (R Z7376 u16 16) u64 64) u128 128),Z178⟩,⟨Z1122,Z4867,Z1122,Z1122⟩,⟨(R u43 Z2213 43),(R (R Z5388 u36 36) u84 84),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2873,(R Z6234 u16 16),Z2873,Z2873⟩⟩,⟨⟨(R Z350 u87 87),(R (R Z4127 u78 78) u84 84),(R (R Z7642 u64 64) u128 128),(R Z350 u87 87)⟩,⟨(R Z1381 u28 28),Z4997,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 Z2327 109),(R (R (R Z5523 u23 23) u36 36) u87 87),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3080,Z6526,Z3080,Z3080⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4383 u23 23) u87 87),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1678,(R (R (R Z5112 u23 23) u78 78) u87 87),Z1678,Z1678⟩,⟨(R u49 Z2528 49),Z5696,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3378,Z6794,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3680,(R Z7185 u16 16),(R u1 Z36 1)⟩,⟨(R Z957 u23 23),Z4747,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u104 Z2032 104),(R Z5281 u36 36),(R u104 Z2032 104),(R u104 Z2032 104)⟩,⟨Z2768,Z6054,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z225 65),Z3878,Z7407,(R u65 Z225 65)⟩,⟨Z1212,(R Z4916 u78 78),Z1212,Z1212⟩,⟨(R u107 Z2235 107),(R Z5417 u84 84),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2952,Z6294,Z2952,Z2952⟩⟩,⟨⟨Z384,(R Z4172 u78 78),(R (R Z7811 u64 64) u128 128),Z384⟩,⟨(R u92 Z1446 92),Z5042,(R u92 Z1446 92),(R u92 Z1446 92)⟩,⟨(R u109 Z2360 109),(R (R Z5549 u23 23) u87 87),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u109 Z3139 109),Z6674,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z602,(R (R Z4408 u23 23) u87 87),Z602,Z602⟩,⟨Z1775,(R (R Z5157 u36 36) u78 78),Z1775,Z1775⟩,⟨Z2575,Z5766,Z2575,Z2575⟩,⟨Z3451,Z6886,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3759,(R Z7294 u16 16),(R u65 Z68 65)⟩,⟨Z1005,Z4783,Z1005,Z1005⟩,⟨(R u104 Z2089 104),(R (R (R Z5313 u23 23) u84 84) u87 87),(R u104 Z2089 104),(R u104 Z2089 104)⟩,⟨Z2786,Z6112,Z2786,Z2786⟩⟩,⟨⟨Z268,(R (R Z3996 u23 23) u87 87),Z7463,Z268⟩,⟨Z1243,(R (R (R Z4938 u23 23) u84 84) u87 87),Z1243,Z1243⟩,⟨(R u107 Z2271 107),Z5449,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u90 Z2987 90),Z6358,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u1 Z423 1),Z4232,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u30 Z1534 30),(R Z5061 u78 78),(R u30 Z1534 30),(R u30 Z1534 30)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R Z5568 u23 23) u87 87),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨(R (R Z3208 u94 94) u128 128),(R (R Z6710 u64 64) u128 128),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨(R u30 Z677 30),Z4500,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u104 Z1870 104),(R Z5182 u78 78),(R u104 Z1870 104),(R u104 Z1870 104)⟩,⟨Z2628,(R Z5813 u36 36),Z2628,Z2628⟩,⟨Z3498,(R (R (R Z6931 u16 16) u64 64) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3811,(R Z7321 u16 16),(R u65 Z118 65)⟩,⟨(R u30 Z1100 30),(R (R Z4818 u23 23) u87 87),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5358 u84 84),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2837 u87 87),(R Z6172 u16 16),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z304,(R (R Z4068 u23 23) u87 87),(R (R Z7560 u64 64) u128 128),Z304⟩,⟨(R u93 (R u90 Z1286 90) 93),Z4963,(R u93 (R u90 Z1286 90) 93),(R u93 (R u90 Z1286 90) 93)⟩,⟨(R u45 Z2309 45),Z5493,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u107 Z3033 107),(R (R Z6446 u64 64) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u90 Z499 90),(R Z4307 u84 84),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1604,(R (R Z5084 u78 78) u84 84),Z1604,Z1604⟩,⟨(R u113 Z2510 113),(R (R Z5584 u23 23) u87 87),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3322,(R Z6765 u16 16),Z3322,Z3322⟩⟩,⟨⟨Z809,(R Z4592 u36 36),Z809,Z809⟩,⟨(R u109 Z1924 109),(R Z5206 u84 84),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2677 u84 84),Z5958,(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3555,Z6978,Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3619,Z7079,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4708,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u104 Z1984 104),(R (R Z5232 u23 23) u87 87),(R u104 Z1984 104),(R u104 Z1984 104)⟩,⟨Z2734,Z6018,Z2734,Z2734⟩⟩,⟨⟨(R Z188 u84 84),Z3860,(R Z7389 u16 16),(R Z188 u84 84)⟩,⟨Z1128,Z4882,Z1128,Z1128⟩,⟨(R u43 Z2222 43),(R Z5396 u84 84),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u104 Z2882 104),(R Z6248 u16 16),(R u104 Z2882 104),(R u104 Z2882 104)⟩⟩,⟨⟨Z354,(R (R (R Z4134 u23 23) u78 78) u87 87),Z7669,Z354⟩,⟨(R Z1385 u28 28),(R Z5012 u36 36),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2331 45),(R (R Z5527 u23 23) u87 87),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u92 Z3094 92),Z6612,(R u92 Z3094 92),(R u92 Z3094 92)⟩⟩,⟨⟨Z559,(R (R (R Z4388 u23 23) u36 36) u87 87),Z559,Z559⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5129 u36 36) u78 78),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2532 49),Z5701,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3397,(R (R Z6805 u64 64) u128 128),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3708,(R (R Z7226 u64 64) u128 128),(R u1 Z40 1)⟩,⟨(R (R Z984 u84 84) u87 87),(R (R (R Z4754 u23 23) u78 78) u87 87),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨(R u104 Z2077 104),Z5299,(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨Z2774,Z6076,Z2774,Z2774⟩⟩,⟨⟨(R u65 Z233 65),Z3883,Z7418,(R u65 Z233 65)⟩,⟨Z1216,(R Z4920 u78 78),Z1216,Z1216⟩,⟨(R u107 Z2239 107),(R (R Z5423 u23 23) u87 87),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2963,Z6306,Z2963,Z2963⟩⟩,⟨⟨(R u104 Z389 104),(R Z4184 u78 78),(R (R Z7848 u64 64) u128 128),(R u104 Z389 104)⟩,⟨(R u92 (R u90 Z1455 90) 92),Z5047,(R u92 (R u90 Z1455 90) 92),(R u92 (R u90 Z1455 90) 92)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R (R Z5555 u23 23) u36 36) u87 87),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6682,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z613,(R (R Z4412 u23 23) u87 87),Z613,Z613⟩,⟨Z1780,(R (R Z5162 u36 36) u78 78),Z1780,Z1780⟩,⟨(R u49 Z2587 49),Z5775,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3460,Z6902,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z87,Z3763,(R Z7303 u16 16),Z87⟩,⟨(R (R Z1063 u23 23) u29 29),(R Z4796 u84 84),(R (R Z1063 u23 23) u29 29),(R (R Z1063 u23 23) u29 29)⟩,⟨(R u104 Z2093 104),(R (R (R Z5332 u23 23) u84 84) u87 87),(R u104 Z2093 104),(R u104 Z2093 104)⟩,⟨Z2795,Z6126,Z2795,Z2795⟩⟩,⟨⟨Z283,Z4020,Z7479,Z283⟩,⟨(R (R Z1250 u84 84) u87 87),(R Z4947 u84 84),(R (R Z1250 u84 84) u87 87),(R (R Z1250 u84 84) u87 87)⟩,⟨(R u107 Z2275 107),Z5453,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u90 Z2991 90),Z6382,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨Z459,Z4252,Z459,Z459⟩,⟨(R u30 (R (R Z1541 u26 26) u29 29) 30),(R Z5068 u78 78),(R u30 (R (R Z1541 u26 26) u29 29) 30),(R u30 (R (R Z1541 u26 26) u29 29) 30)⟩,⟨(R Z2484 u128 128),(R (R Z5572 u23 23) u87 87),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R Z3232 u64 64),Z6719,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z746 u16 16),Z4508,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1879,(R Z5188 u78 78),Z1879,Z1879⟩,⟨Z2646,Z5842,Z2646,Z2646⟩,⟨Z3506,Z6939,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3822,(R Z7330 u16 16),(R u65 Z128 65)⟩,⟨(R u30 Z1104 30),(R (R Z4823 u23 23) u87 87),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z2175,(R (R Z5373 u36 36) u84 84),Z2175,Z2175⟩,⟨Z2841,Z6186,Z2841,Z2841⟩⟩,⟨⟨Z315,Z4092,Z7573,Z315⟩,⟨(R u92 (R u90 Z1337 90) 92),(R (R Z4969 u23 23) u87 87),(R u92 (R u90 Z1337 90) 92),(R u92 (R u90 Z1337 90) 92)⟩,⟨(R u109 Z2313 109),Z5498,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u107 Z3042 107),Z6476,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4316 u23 23) u87 87),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u93 Z1611 93),(R (R (R Z5088 u23 23) u78 78) u87 87),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u113 Z2514 113),Z5664,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3326,(R Z6775 u16 16),Z3326,Z3326⟩⟩,⟨⟨Z813,(R Z4614 u36 36),Z813,Z813⟩,⟨Z1949,(R Z5213 u36 36),Z1949,Z1949⟩,⟨Z2681,(R Z5966 u16 16),Z2681,Z2681⟩,⟨Z3561,Z7011,Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3637,Z7170,(R u65 Z27 65)⟩,⟨(R Z904 u26 26),Z4720,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1994,Z5252,Z1994,Z1994⟩,⟨Z2748,(R (R Z6026 u64 64) u128 128),Z2748,Z2748⟩⟩,⟨⟨(R Z192 u84 84),Z3864,(R Z7393 u16 16),(R Z192 u84 84)⟩,⟨Z1137,(R Z4904 u78 78),Z1137,Z1137⟩,⟨(R u107 Z2226 107),(R Z5405 u84 84),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u49 Z2902 49),(R Z6268 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R Z4144 u78 78),(R (R Z7681 u64 64) u128 128),(R (R Z375 u16 16) u40 40)⟩,⟨(R u92 Z1393 92),(R Z5023 u36 36),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u45 Z2335 45),(R (R Z5531 u23 23) u87 87),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u45 Z3108 45),Z6634,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z4399 u23 23) u87 87),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1748,(R Z5135 u78 78),Z1748,Z1748⟩,⟨(R u113 Z2552 113),(R Z5753 u36 36),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3417,Z6834,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3716,(R (R Z7271 u64 64) u128 128),(R u1 Z44 1)⟩,⟨Z990,(R Z4768 u84 84),Z990,Z990⟩,⟨(R u104 Z2081 104),Z5303,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z2778,Z6092,Z2778,Z2778⟩⟩,⟨⟨Z247,(R (R Z3918 u23 23) u87 87),Z7426,Z247⟩,⟨Z1221,Z4925,Z1221,Z1221⟩,⟨(R u43 Z2243 43),(R (R Z5427 u23 23) u87 87),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2973,Z6330,Z2973,Z2973⟩⟩,⟨⟨(R u104 Z394 104),Z4193,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u93 Z1507 93),Z5051,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z5560 u23 23) u87 87),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u30 Z3165 30),Z6690,(R u30 Z3165 30),(R u30 Z3165 30)⟩⟩,⟨⟨(R u45 Z627 45),(R (R Z4416 u23 23) u87 87),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u43 Z1802 43),(R Z5167 u78 78),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2603 113),Z5784,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3465,(R Z6917 u16 16),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3769,(R Z7307 u16 16),(R u1 Z92 1)⟩,⟨(R u93 Z1076 93),Z4808,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u104 Z2097 104),(R (R (R Z5336 u23 23) u84 84) u87 87),(R u104 Z2097 104),(R u104 Z2097 104)⟩,⟨Z2815,Z6144,Z2815,Z2815⟩⟩,⟨⟨(R Z294 u78 78),Z4043,(R (R Z7488 u64 64) u128 128),(R Z294 u78 78)⟩,⟨Z1254,(R Z4951 u84 84),Z1254,Z1254⟩,⟨(R u45 Z2298 45),(R Z5478 u36 36),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u43 Z3005 43),Z6394,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z472,(R (R (R Z4260 u23 23) u84 84) u87 87),Z472,Z472⟩,⟨Z1578,(R Z5072 u78 78),Z1578,Z1578⟩,⟨(R u49 Z2495 49),(R (R Z5576 u23 23) u87 87),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3237,Z6733,Z3237,Z3237⟩⟩,⟨⟨Z756,Z4560,Z756,Z756⟩,⟨Z1883,(R (R (R Z5194 u23 23) u84 84) u87 87),Z1883,Z1883⟩,⟨Z2660,Z5859,Z2660,Z2660⟩,⟨Z3521,Z6944,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z146,Z3829,(R Z7336 u16 16),Z146⟩,⟨Z1108,(R Z4840 u36 36),Z1108,Z1108⟩,⟨Z2195,(R Z5378 u84 84),Z2195,Z2195⟩,⟨(R (R Z2861 u40 40) u64 64),Z6214,(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨Z328,Z4108,Z7613,Z328⟩,⟨(R u92 (R u90 Z1347 90) 92),(R (R Z4973 u23 23) u87 87),(R u92 (R u90 Z1347 90) 92),(R u92 (R u90 Z1347 90) 92)⟩,⟨(R u109 Z2317 109),Z5502,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3052,(R (R Z6490 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u43 Z522 43),Z4357,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1625,(R (R (R Z5103 u23 23) u78 78) u87 87),Z1625,Z1625⟩,⟨(R u113 Z2518 113),Z5670,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3351,Z6780,Z3351,Z3351⟩⟩,⟨⟨Z823,Z4632,Z823,Z823⟩,⟨(R Z1964 u40 40),Z5218,(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R u49 Z2693 49),Z5976,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3598,(R (R Z7021 u64 64) u128 128),Z3598,Z3598⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3610,(R (R Z7036 u64 64) u128 128),(R u1 Z12 1)⟩,⟨Z828,Z4680,Z828,Z828⟩,⟨(R Z1969 u40 40),(R (R Z5225 u23 23) u87 87),(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨(R u113 Z2714 113),Z5998,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z172,Z3843,(R (R (R Z7342 u16 16) u64 64) u128 128),Z172⟩,⟨(R u30 Z1113 30),Z4861,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z2205,(R (R Z5384 u36 36) u84 84),Z2205,Z2205⟩,⟨(R u104 Z2869 104),Z6226,(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨(R Z347 u87 87),(R Z4121 u78 78),(R (R Z7631 u64 64) u128 128),(R Z347 u87 87)⟩,⟨Z1360,(R (R Z4978 u23 23) u87 87),Z1360,Z1360⟩,⟨(R u109 Z2324 109),Z5507,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3076 u28 28),Z6514,(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4376 u23 23) u87 87),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1659,(R (R (R Z5109 u23 23) u78 78) u87 87),Z1659,Z1659⟩,⟨(R u49 Z2525 49),(R Z5679 u36 36),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3373,Z6789,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3671,(R Z7175 u16 16),(R u65 Z32 65)⟩,⟨(R u90 Z926 90),(R (R Z4737 u23 23) u87 87),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R Z2021 u40 40),(R Z5268 u36 36),(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z2757,(R Z6038 u16 16),Z2757,Z2757⟩⟩,⟨⟨(R u1 Z206 1),Z3874,Z7399,(R u1 Z206 1)⟩,⟨(R Z1146 u94 94),(R (R Z4912 u36 36) u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u107 Z2232 107),(R Z5413 u84 84),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2946,(R (R (R Z6289 u16 16) u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z381,(R Z4166 u78 78),Z7714,Z381⟩,⟨(R u92 (R u90 Z1442 90) 92),Z5032,(R u92 (R u90 Z1442 90) 92),(R u92 (R u90 Z1442 90) 92)⟩,⟨(R u109 Z2356 109),(R (R Z5546 u23 23) u87 87),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3127 u29 29),Z6648,(R Z3127 u29 29),(R Z3127 u29 29)⟩⟩,⟨⟨Z596,(R (R Z4404 u23 23) u87 87),Z596,Z596⟩,⟨Z1771,(R Z5152 u78 78),Z1771,Z1771⟩,⟨(R u113 Z2557 113),(R Z5760 u36 36),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3436,(R (R Z6880 u64 64) u128 128),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3737,(R (R Z7291 u64 64) u128 128),(R u65 Z65 65)⟩,⟨Z999,Z4780,Z999,Z999⟩,⟨(R u104 Z2086 104),Z5310,(R u104 Z2086 104),(R u104 Z2086 104)⟩,⟨Z2783,Z6102,Z2783,Z2783⟩⟩,⟨⟨Z263,(R (R Z3993 u23 23) u87 87),Z7439,Z263⟩,⟨Z1227,Z4934,Z1227,Z1227⟩,⟨(R u43 Z2252 43),Z5446,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2984,(R (R Z6346 u64 64) u128 128),Z2984,Z2984⟩⟩,⟨⟨Z400,(R (R Z4200 u23 23) u87 87),Z400,Z400⟩,⟨(R (R u93 Z1517 93) u94 94),Z5056,(R (R u93 Z1517 93) u94 94),(R (R u93 Z1517 93) u94 94)⟩,⟨(R (R Z2456 u40 40) u64 64),(R (R Z5565 u23 23) u87 87),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨(R Z3205 u128 128),(R (R Z6700 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4484,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1833,(R Z5179 u78 78),Z1833,Z1833⟩,⟨(R u113 Z2616 113),(R Z5805 u36 36),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3493,(R Z6927 u16 16),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3799,(R Z7318 u16 16),(R u65 Z115 65)⟩,⟨(R u30 Z1097 30),(R (R Z4814 u23 23) u87 87),(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5354 u36 36) u84 84),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2834,(R (R Z6166 u64 64) u128 128),Z2834,Z2834⟩⟩,⟨⟨(R Z299 u78 78),Z4061,Z7517,(R Z299 u78 78)⟩,⟨(R u93 (R u90 Z1281 90) 93),Z4960,(R u93 (R u90 Z1281 90) 93),(R u93 (R u90 Z1281 90) 93)⟩,⟨(R u45 Z2306 45),Z5486,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u43 Z3018 43),Z6432,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u90 Z488 90),(R Z4300 u84 84),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u93 Z1599 93),(R (R Z5080 u78 78) u84 84),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u113 Z2507 113),(R (R Z5581 u23 23) u87 87),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3263,Z6752,Z3263,Z3263⟩⟩,⟨⟨Z775,Z4582,Z775,Z775⟩,⟨(R u45 Z1899 45),(R Z5203 u84 84),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2671,Z5872,Z2671,Z2671⟩,⟨Z3547,(R (R Z6970 u64 64) u128 128),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3616,(R Z7066 u16 16),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4696,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u104 Z1980 104),(R (R Z5229 u23 23) u87 87),(R u104 Z1980 104),(R u104 Z1980 104)⟩,⟨(R u113 Z2725 113),Z6012,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z180,Z3854,(R Z7381 u16 16),Z180⟩,⟨Z1124,(R Z4870 u36 36),Z1124,Z1124⟩,⟨(R u43 Z2214 43),(R (R Z5389 u36 36) u84 84),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u104 Z2876 104),(R Z6236 u16 16),(R u104 Z2876 104),(R u104 Z2876 104)⟩⟩,⟨⟨(R Z351 u87 87),(R (R Z4128 u78 78) u84 84),Z7662,(R Z351 u87 87)⟩,⟨(R Z1382 u28 28),Z4999,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 Z2328 109),(R (R Z5524 u23 23) u87 87),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u92 Z3082 92),(R (R Z6530 u64 64) u128 128),(R u92 Z3082 92),(R u92 Z3082 92)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4384 u23 23) u87 87),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R Z5113 u23 23) u78 78) u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2529 49),Z5697,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3382,Z6795,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3684,(R Z7186 u16 16),(R u1 Z37 1)⟩,⟨(R Z958 u23 23),Z4748,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z2038,(R Z5282 u36 36),Z2038,Z2038⟩,⟨Z2769,Z6056,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z226 65),Z3880,(R (R Z7410 u64 64) u128 128),(R u65 Z226 65)⟩,⟨Z1213,(R Z4917 u78 78),Z1213,Z1213⟩,⟨(R u107 Z2236 107),(R (R Z5419 u23 23) u87 87),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2957,Z6296,Z2957,Z2957⟩⟩,⟨⟨(R u104 Z386 104),(R Z4176 u78 78),(R (R Z7831 u64 64) u128 128),(R u104 Z386 104)⟩,⟨(R u92 Z1449 92),Z5043,(R u92 Z1449 92),(R u92 Z1449 92)⟩,⟨(R u109 Z2361 109),(R (R Z5550 u23 23) u87 87),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6676,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u92 Z603 92),(R (R Z4409 u23 23) u87 87),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1777,(R (R Z5158 u36 36) u78 78),Z1777,Z1777⟩,⟨(R u49 Z2576 49),Z5768,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3452,Z6889,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3760,(R Z7295 u16 16),(R u65 Z69 65)⟩,⟨Z1008,(R (R (R Z4785 u23 23) u84 84) u87 87),Z1008,Z1008⟩,⟨(R u104 Z2090 104),(R (R (R Z5328 u23 23) u84 84) u87 87),(R u104 Z2090 104),(R u104 Z2090 104)⟩,⟨Z2787,Z6114,Z2787,Z2787⟩⟩,⟨⟨Z270,Z4004,Z7464,Z270⟩,⟨Z1247,(R Z4940 u84 84),Z1247,Z1247⟩,⟨(R u107 Z2272 107),Z5450,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u90 Z2988 90),Z6372,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z429,Z4240,Z429,Z429⟩,⟨(R u30 Z1535 30),(R (R Z5064 u36 36) u78 78),(R u30 Z1535 30),(R u30 Z1535 30)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R Z5569 u23 23) u87 87),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨(R Z3209 u94 94),(R (R Z6712 u64 64) u128 128),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u30 Z688 30),Z4502,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u104 Z1874 104),(R Z5183 u78 78),(R u104 Z1874 104),(R u104 Z1874 104)⟩,⟨Z2633,(R Z5816 u36 36),Z2633,Z2633⟩,⟨Z3500,Z6932,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3813,(R Z7325 u16 16),(R u65 Z125 65)⟩,⟨Z1101,(R (R Z4820 u23 23) u87 87),Z1101,Z1101⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5360 u84 84),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2838 u87 87),Z6174,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z305,Z4076,(R (R Z7563 u64 64) u128 128),Z305⟩,⟨(R u93 (R u90 Z1287 90) 93),Z4964,(R u93 (R u90 Z1287 90) 93),(R u93 (R u90 Z1287 90) 93)⟩,⟨(R u45 Z2310 45),Z5494,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u107 Z3035 107),(R (R Z6448 u64 64) u128 128),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z500,(R Z4308 u84 84),Z500,Z500⟩,⟨Z1605,(R (R Z5085 u78 78) u84 84),Z1605,Z1605⟩,⟨(R u113 Z2511 113),(R (R Z5585 u23 23) u87 87),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3323,(R Z6766 u16 16),Z3323,Z3323⟩⟩,⟨⟨Z810,(R Z4600 u36 36),Z810,Z810⟩,⟨(R u109 Z1925 109),(R Z5207 u84 84),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2678 u84 84),Z5960,(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3557,Z6979,Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3620,(R (R Z7081 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4713,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u104 Z1985 104),(R (R Z5233 u23 23) u87 87),(R u104 Z1985 104),(R u104 Z1985 104)⟩,⟨Z2736,Z6020,Z2736,Z2736⟩⟩,⟨⟨Z189,Z3861,(R Z7390 u16 16),Z189⟩,⟨Z1131,Z4896,Z1131,Z1131⟩,⟨(R u43 Z2223 43),(R Z5401 u84 84),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u104 Z2885 104),(R Z6250 u16 16),(R u104 Z2885 104),(R u104 Z2885 104)⟩⟩,⟨⟨Z356,(R (R (R Z4135 u23 23) u78 78) u87 87),(R (R Z7672 u64 64) u128 128),Z356⟩,⟨(R u92 Z1388 92),Z5013,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u45 Z2332 45),(R (R Z5528 u23 23) u87 87),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u92 Z3098 92),Z6620,(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩,⟨⟨Z565,(R (R Z4392 u23 23) u87 87),Z565,Z565⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5130 u78 78),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2549 113),Z5703,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3399,Z6806,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3710,Z7234,(R u1 Z41 1)⟩,⟨(R (R Z985 u84 84) u87 87),(R Z4756 u78 78),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R u104 Z2078 104),Z5300,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z2775,Z6084,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z237 65),Z3884,Z7419,(R u65 Z237 65)⟩,⟨Z1218,(R Z4921 u84 84),Z1218,Z1218⟩,⟨(R u107 Z2240 107),(R (R Z5424 u23 23) u87 87),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z2968 u26 26),Z6318,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨Z390,(R Z4188 u78 78),(R (R Z7850 u64 64) u128 128),Z390⟩,⟨(R u92 (R Z1464 u84 84) 92),Z5048,(R u92 (R Z1464 u84 84) 92),(R u92 (R Z1464 u84 84) 92)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R (R Z5556 u23 23) u36 36) u87 87),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6684,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z618,(R (R Z4413 u23 23) u87 87),Z618,Z618⟩,⟨Z1781,(R (R Z5163 u36 36) u78 78),Z1781,Z1781⟩,⟨(R u49 Z2588 49),Z5777,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3462,Z6905,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z88,Z3764,(R Z7304 u16 16),Z88⟩,⟨(R (R Z1064 u23 23) u29 29),(R Z4798 u84 84),(R (R Z1064 u23 23) u29 29),(R (R Z1064 u23 23) u29 29)⟩,⟨(R u104 Z2094 104),(R (R (R Z5333 u23 23) u84 84) u87 87),(R u104 Z2094 104),(R u104 Z2094 104)⟩,⟨Z2801,Z6138,Z2801,Z2801⟩⟩,⟨⟨Z285,Z4032,(R (R Z7482 u64 64) u128 128),Z285⟩,⟨(R Z1251 u87 87),(R Z4948 u84 84),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R u107 Z2276 107),(R Z5473 u36 36),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u90 Z2992 90),Z6384,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z460,(R (R (R Z4257 u23 23) u84 84) u87 87),Z460,Z460⟩,⟨(R u30 (R (R Z1544 u26 26) u29 29) 30),(R Z5069 u78 78),(R u30 (R (R Z1544 u26 26) u29 29) 30),(R u30 (R (R Z1544 u26 26) u29 29) 30)⟩,⟨(R u49 Z2490 49),(R (R Z5573 u23 23) u87 87),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3234 u64 64),Z6724,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4512,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u104 Z1880 104),(R Z5189 u78 78),(R u104 Z1880 104),(R u104 Z1880 104)⟩,⟨Z2650,Z5854,Z2650,Z2650⟩,⟨Z3510,Z6941,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3823,(R (R (R Z7331 u16 16) u64 64) u128 128),(R u65 Z130 65)⟩,⟨Z1105,(R (R Z4824 u23 23) u87 87),Z1105,Z1105⟩,⟨Z2176,(R Z5375 u84 84),Z2176,Z2176⟩,⟨Z2844,Z6190,Z2844,Z2844⟩⟩,⟨⟨Z318,Z4100,Z7574,Z318⟩,⟨(R u90 Z1341 90),(R (R (R Z4970 u23 23) u36 36) u87 87),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u109 Z2314 109),Z5499,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u107 Z3044 107),Z6478,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z512,Z4340,Z512,Z512⟩,⟨(R u93 Z1614 93),(R (R Z5093 u36 36) u78 78),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u113 Z2515 113),Z5665,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3327,(R Z6777 u16 16),Z3327,Z3327⟩⟩,⟨⟨Z820,(R Z4616 u36 36),Z820,Z820⟩,⟨Z1950,Z5214,Z1950,Z1950⟩,⟨(R u49 Z2682 49),Z5970,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3572,(R (R Z7015 u64 64) u128 128),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3639,(R (R Z7171 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R Z905 u26 26),Z4722,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z2015,Z5253,Z2015,Z2015⟩,⟨Z2749,(R (R Z6028 u64 64) u128 128),Z2749,Z2749⟩⟩,⟨⟨(R Z193 u84 84),Z3866,(R (R (R Z7394 u16 16) u64 64) u128 128),(R Z193 u84 84)⟩,⟨Z1140,(R (R Z4905 u78 78) u84 84),Z1140,Z1140⟩,⟨(R u107 Z2227 107),(R Z5406 u84 84),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u49 Z2908 49),(R Z6276 u16 16),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R Z4152 u78 78),Z7683,(R (R Z377 u16 16) u40 40)⟩,⟨(R u92 Z1394 92),(R Z5025 u36 36),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u45 Z2336 45),(R (R (R Z5542 u23 23) u36 36) u87 87),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u45 Z3111 45),Z6638,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R Z4400 u23 23) u87 87),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1749,(R Z5136 u78 78),Z1749,Z1749⟩,⟨(R u113 Z2553 113),(R Z5755 u36 36),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3418,Z6858,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3718,Z7274,(R u1 Z45 1)⟩,⟨Z992,Z4769,Z992,Z992⟩,⟨(R u104 Z2082 104),Z5305,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨Z2779,Z6094,Z2779,Z2779⟩⟩,⟨⟨Z251,Z3926,Z7429,Z251⟩,⟨(R Z1222 u23 23),Z4927,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u43 Z2245 43),(R (R Z5428 u23 23) u87 87),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u90 Z2976 90),Z6332,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u104 Z395 104),Z4195,(R u104 Z395 104),(R u104 Z395 104)⟩,⟨(R (R u93 Z1513 93) u94 94),Z5052,(R (R u93 Z1513 93) u94 94),(R (R u93 Z1513 93) u94 94)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z5561 u23 23) u87 87),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u30 Z3176 30),Z6692,(R u30 Z3176 30),(R u30 Z3176 30)⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4420 u23 23) u87 87),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R Z1807 u36 36),(R Z5169 u78 78),(R Z1807 u36 36),(R Z1807 u36 36)⟩,⟨(R u113 Z2604 113),Z5786,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3467,(R Z6918 u16 16),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3771,(R Z7308 u16 16),(R u1 Z100 1)⟩,⟨(R u93 Z1077 93),Z4809,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u104 Z2098 104),(R (R (R Z5337 u23 23) u84 84) u87 87),(R u104 Z2098 104),(R u104 Z2098 104)⟩,⟨Z2818,Z6152,Z2818,Z2818⟩⟩,⟨⟨(R Z295 u78 78),Z4044,Z7489,(R Z295 u78 78)⟩,⟨(R (R Z1275 u26 26) u29 29),(R (R Z4952 u23 23) u87 87),(R (R Z1275 u26 26) u29 29),(R (R Z1275 u26 26) u29 29)⟩,⟨(R u45 Z2299 45),(R Z5479 u36 36),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u43 Z3007 43),(R (R Z6398 u64 64) u128 128),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z474,(R Z4268 u84 84),Z474,Z474⟩,⟨Z1579,(R (R (R (R Z5074 u23 23) u78 78) u84 84) u87 87),Z1579,Z1579⟩,⟨(R u49 Z2499 49),(R (R Z5577 u23 23) u87 87),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R Z3258 u128 128),Z6736,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z758,Z4568,Z758,Z758⟩,⟨Z1887,(R Z5196 u84 84),Z1887,Z1887⟩,⟨Z2662,Z5864,Z2662,Z2662⟩,⟨Z3522,(R (R Z6945 u64 64) u128 128),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z152,Z3830,(R Z7338 u16 16),Z152⟩,⟨(R u30 Z1109 30),Z4847,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z2201,(R Z5380 u84 84),Z2201,Z2201⟩,⟨(R (R Z2864 u40 40) u64 64),Z6216,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨Z331,Z4112,Z7614,Z331⟩,⟨(R u92 (R u90 Z1348 90) 92),(R (R Z4974 u23 23) u87 87),(R u92 (R u90 Z1348 90) 92),(R u92 (R u90 Z1348 90) 92)⟩,⟨(R u109 Z2320 109),Z5503,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3054,(R (R Z6492 u64 64) u128 128),Z3054,Z3054⟩⟩,⟨⟨(R u43 Z531 43),Z4359,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u30 Z1627 30),(R (R (R Z5105 u23 23) u78 78) u87 87),(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u113 Z2521 113),Z5671,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3352,Z6781,Z3352,Z3352⟩⟩,⟨⟨(R Z824 u78 78),Z4636,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R Z1965 u40 40),Z5219,(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨(R u49 Z2694 49),Z5980,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3601,(R (R Z7030 u64 64) u128 128),Z3601,Z3601⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32083 ok32083)
