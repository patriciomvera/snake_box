import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s38028 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 62129856913489) (lf 57349) (lf 57349)) (node (lf 1946378261) (lf 3228021) (lf 1946378261) (lf 1946378261)) (node (lf 93696104730988573316399126) (lf 10603724830) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 114912724066449) (lf 1004392886789505044) (lf 114912724066449) (lf 114912724066449))) (node (node (lf 79791760605869319544422404) (lf 17114783975) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 31338833174565) (lf 13423370312) (lf 31338833174565) (lf 31338833174565)) (node (lf 1126002723126591642) (lf 9371864818334892130348) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510288921) (lf 1004407182319927344) (lf 6510288921) (lf 6510288921))) (node (node (lf 2080497675) (lf 3178765) (lf 2080497675) (lf 2080497675)) (node (lf 97318390292645) (lf 9298239956233342550032) (lf 97318390292645) (lf 97318390292645)) (node (lf 1613893) (lf 138550948364346) (lf 1613893) (lf 1613893)) (node (lf 15101305049) (lf 7674728314962298044424) (lf 15101305049) (lf 15101305049))) (node (node (lf 46731190542357) (lf 3277117) (lf 46731190542357) (lf 46731190542357)) (node (lf 131953274978448) (lf 12080021532) (lf 131953274978448) (lf 131953274978448)) (node (lf 12249052440094493458444) (lf 139654083887216) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 132506789404841) (lf 6789203541226405904404) (lf 132506789404841) (lf 132506789404841)))) (node (node (node (lf 1597579) (lf 16175194289) (lf 1597579) (lf 1597579)) (node (lf 15100797081) (lf 3506559) (lf 15100797081) (lf 15100797081)) (node (lf 7010591510958326464662) (lf 774711499179786280) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728707) (lf 950352990869733412) (lf 1728707) (lf 1728707))) (node (node (lf 110512261243017) (lf 17114816699) (lf 110512261243017) (lf 110512261243017)) (node (lf 57728186064937) (lf 17047249022) (lf 57728186064937) (lf 57728186064937)) (node (lf 8389140525) (lf 900818886352961588) (lf 8389140525) (lf 8389140525)) (node (lf 1007643) (lf 950367285863284792) (lf 1007643) (lf 1007643))) (node (node (lf 1187857) (lf 3375385) (lf 1187857) (lf 1187857)) (node (lf 3288653839) (lf 98966247473176) (lf 3288653839) (lf 3288653839)) (node (lf 8412670172895966150788) (lf 1080977167783411776) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990887) (lf 7010501415318493364236) (lf 1990887) (lf 1990887))) (node (node (lf 810731505810817156) (lf 3424585) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 6863008549520194945170) (lf 123151745286172) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 100948774286038799349235726) (lf 1004403881100640264) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1925323) (lf 7010555471708161441828) (lf 1925323) (lf 1925323)))) (node (node (node (lf 10000343173) (lf 16443662515) (lf 10000343173) (lf 10000343173)) (node (lf 1351717) (lf 13087522846) (lf 1351717) (lf 1351717)) (node (lf 35737953443865) (lf 11274813480) (lf 35737953443865) (lf 35737953443865)) (node (lf 9003002017000365523092) (lf 1098994318561935396) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 11476787339) (lf 115457101795695841518534718) (lf 11476787339) (lf 11476787339)) (node (lf 101716168319113) (lf 756683906530738192) (lf 101716168319113) (lf 101716168319113)) (node (lf 35738356211743) (lf 918834384642506806) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810525) (lf 1099000917779185732) (lf 1810525) (lf 1810525))) (node (node (lf 79724190736521) (lf 3178789) (lf 79724190736521) (lf 79724190736521)) (node (lf 11142328850567661961254) (lf 131951596797976) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 99135164195684672269221896) (lf 8855355999663247949896) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443580645) (lf 7231916387398939181068) (lf 16443580645) (lf 16443580645))) (node (node (lf 12282159251) (lf 3424599) (lf 12282159251) (lf 12282159251)) (node (lf 7852204085) (lf 13690830876) (lf 7852204085) (lf 7852204085)) (node (lf 44535523156041) (lf 950352989259120652) (lf 44535523156041) (lf 44535523156041)) (node (lf 16980517069) (lf 8560118003799113007142) (lf 16980517069) (lf 16980517069)))) (node (node (node (lf 11208302727) (lf 139104664461525) (lf 11208302727) (lf 11208302727)) (node (lf 8412526037914533249156) (lf 12214362166) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4228341811) (lf 98967589650476) (lf 4228341811) (lf 4228341811)) (node (lf 1777815) (lf 1098994318696153126) (lf 1777815) (lf 1777815))) (node (node (lf 112709673787531) (lf 16913400032) (lf 112709673787531) (lf 112709673787531)) (node (lf 129205167038635) (lf 102264245534736) (lf 129205167038635) (lf 129205167038635)) (node (lf 140200551866527) (lf 12482773050) (lf 140200551866527) (lf 140200551866527)) (node (lf 16980353229) (lf 8560027915313891016712) (lf 16980353229) (lf 16980353229))) (node (node (lf 11879456905) (lf 3162419) (lf 11879456905) (lf 11879456905)) (node (lf 35737416605713) (lf 954855485616750620) (lf 35737416605713) (lf 35737416605713)) (node (lf 1663051) (lf 8855392031758801862734) (lf 1663051) (lf 1663051)) (node (lf 15638257863) (lf 7231916388498450808846) (lf 15638257863) (lf 15638257863))) (node (node (lf 12416393365) (lf 3309923) (lf 12416393365) (lf 12416393365)) (node (lf 134702322458773) (lf 756691603112132638) (lf 134702322458773) (lf 134702322458773)) (node (lf 62128917192777) (lf 950350790370050062) (lf 62128917192777) (lf 62128917192777)) (node (lf 8523735147) (lf 7674701315354766327856) (lf 8523735147) (lf 8523735147))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1657386792662138928) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10551960965571011592206) (lf 3449251) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 135802102669491) (lf 9298059819944828796958) (lf 135802102669491) (lf 135802102669491)) (node (lf 132506252353737) (lf 1004399483859370004) (lf 132506252353737) (lf 132506252353737))) (node (node (lf 110510650499207) (lf 2056315) (lf 110510650499207) (lf 110510650499207)) (node (lf 26940786663433) (lf 13826023502) (lf 26940786663433) (lf 26940786663433)) (node (lf 4362559517) (lf 116559775957036) (lf 4362559517) (lf 4362559517)) (node (lf 14564368537) (lf 1044951123838697520) (lf 14564368537) (lf 14564368537))) (node (node (lf 113809185431691) (lf 3293453) (lf 113809185431691) (lf 113809185431691)) (node (lf 11611234469) (lf 810731499300290584) (lf 11611234469) (lf 11611234469)) (node (lf 97926681115943859833552900) (lf 954873077803057216) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 843877) (lf 8781587002582412951560) (lf 843877) (lf 843877))) (node (node (lf 46732801187861) (lf 3408193) (lf 46732801187861) (lf 46732801187861)) (node (lf 92487031319406406334308386) (lf 954863182198259740) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 13758980237) (lf 1004379691844468744) (lf 13758980237) (lf 13758980237)) (node (lf 128108474212521) (lf 8781505944386189901844) (lf 128108474212521) (lf 128108474212521)))) (node (node (node (lf 1089541) (lf 16175145137) (lf 1089541) (lf 1089541)) (node (lf 15033680024) (lf 13087408144) (lf 15033680024) (lf 15033680024)) (node (lf 9076653869361651826838) (lf 810740296198815784) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 64327135043605) (lf 950357388916310052) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 7379454317793297612932) (lf 2072701) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 101716168335525) (lf 79169132396560) (lf 101716168335525) (lf 101716168335525)) (node (lf 8388976669) (lf 1135006070465888308) (lf 8388976669) (lf 8388976669)) (node (lf 1810635) (lf 1044957721445335096) (lf 1810635) (lf 1810635))) (node (node (lf 26939175854089) (lf 3522841) (lf 26939175854089) (lf 26939175854089)) (node (lf 7449485327) (lf 102264782405656) (lf 7449485327) (lf 7449485327)) (node (lf 15503794375) (lf 1080980466318344256) (lf 15503794375) (lf 15503794375)) (node (lf 1925315) (lf 6494001588452941152268) (lf 1925315) (lf 1925315))) (node (node (lf 954862087049461892) (lf 3490125) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8929061901273685835922) (lf 139646432968732) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 131405666967755) (lf 1004410478170505224) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040943787) (lf 6789203550022498926628) (lf 16040943787) (lf 16040943787)))) (node (node (node (lf 11074117765) (lf 9224480056519836713138) (lf 11074117765) (lf 11074117765)) (node (lf 88255274414891845003001860) (lf 107213926957100) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11511025036863824265240) (lf 7600959370658021179432) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 680007) (lf 1004399485067329574) (lf 680007) (lf 680007))) (node (node (lf 7453250302387237781643) (lf 17114783983) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 128105521225897) (lf 8855193839290336739344) (lf 128105521225897) (lf 128105521225897)) (node (lf 69823350956063) (lf 1144014369366474806) (lf 69823350956063) (lf 69823350956063)) (node (lf 6510321693) (lf 1099005866588143720) (lf 6510321693) (lf 6510321693))) (node (node (lf 9731956873) (lf 3309861) (lf 9731956873) (lf 9731956873)) (node (lf 4362477613) (lf 900806791724777500) (lf 4362477613) (lf 4362477613)) (node (lf 128106595147973) (lf 9298113886230101524552) (lf 128106595147973) (lf 128106595147973)) (node (lf 1876165) (lf 9002803818478277361676) (lf 1876165) (lf 1876165))) (node (node (lf 6715326495144419672198) (lf 3440987) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 7852171301) (lf 13825064988) (lf 7852171301) (lf 7852171301)) (node (lf 53331750412361) (lf 950360685840629772) (lf 53331750412361) (lf 53331750412361)) (node (lf 16980418733) (lf 7010555475006696325162) (lf 16980418733) (lf 16980418733)))) (node (node (node (lf 13355835527) (lf 1135041812513980628) (lf 13355835527) (lf 13355835527)) (node (lf 88859811120682653817520134) (lf 12483584058) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8254873651) (lf 837764092986343468) (lf 8254873651) (lf 8254873651)) (node (lf 1827015) (lf 950360687853895722) (lf 1827015) (lf 1827015))) (node (node (lf 112711552868493) (lf 3252619) (lf 112711552868493) (lf 112711552868493)) (node (lf 8633913990596238000266) (lf 9664200720) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 139650796044446) (lf 7822320309438543102010) (lf 139650796044446) (lf 139650796044446)) (node (lf 1040479) (lf 8560036922513145774088) (lf 1040479) (lf 1040479))) (node (node (lf 1204243) (lf 3309875) (lf 1204243) (lf 1204243)) (node (lf 62126769446953) (lf 819749693805658140) (lf 62126769446953) (lf 62126769446953)) (node (lf 13758980235) (lf 131955220676686) (lf 13758980235) (lf 13758980235)) (node (lf 16040911015) (lf 7674674275065304383502) (lf 16040911015) (lf 16040911015))) (node (node (lf 7969822186296669536392) (lf 3260777) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1098977826827436180) (lf 94568603549726) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 114912858317001) (lf 950357387439915022) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507192090831) (lf 8560226095687728234544) (lf 132507192090831) (lf 132507192090831))))) (node (node (node (node (lf 1335429) (lf 16175194345) (lf 1335429) (lf 1335429)) (node (lf 10671579279) (lf 3391869) (lf 10671579279) (lf 10671579279)) (node (lf 101717107859607) (lf 116558836432926) (lf 101717107859607) (lf 101717107859607)) (node (lf 8855446076609906966728) (lf 1004407180440879124) (lf 8855446076609906966728) (lf 8855446076609906966728))) (node (node (lf 92918464454789) (lf 8523833451) (lf 92918464454789) (lf 92918464454789)) (node (lf 57727112241161) (lf 15033983072) (lf 57727112241161) (lf 57727112241161)) (node (lf 8389091381) (lf 138550008840236) (lf 8389091381) (lf 8389091381)) (node (lf 1008925627771322520) (lf 1098994319367241776) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 113810124955787) (lf 3440913) (lf 113810124955787) (lf 113810124955787)) (node (lf 11879686285) (lf 86871619387416) (lf 11879686285) (lf 11879686285)) (node (lf 125908377215173) (lf 927853678659469376) (lf 125908377215173) (lf 125908377215173)) (node (lf 942187) (lf 6789041407241773760524) (lf 942187) (lf 942187))) (node (node (lf 83418980840616371656237060) (lf 3522881) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 100617462112403) (lf 1008908577555300380) (lf 100617462112403) (lf 100617462112403)) (node (lf 14027432077) (lf 950349690455752712) (lf 14027432077) (lf 14027432077)) (node (lf 1049465172316979368) (lf 7674593222366639472676) (lf 1049465172316979368) (lf 1049465172316979368)))) (node (node (node (lf 4630585349) (lf 16175145169) (lf 4630585349) (lf 4630585349)) (node (lf 303139) (lf 131952334995484) (lf 303139) (lf 303139)) (node (lf 31339772813353) (lf 102265856147496) (lf 31339772813353) (lf 31339772813353)) (node (lf 102762974726246480931749908) (lf 1004407181514620964) (lf 102762974726246480931749908) (lf 102762974726246480931749908))) (node (node (lf 1006739467) (lf 16980599029) (lf 1006739467) (lf 1006739467)) (node (lf 97318121824393) (lf 9663905808) (lf 97318121824393) (lf 97318121824393)) (node (lf 11658900732827557789724) (lf 113261777895476) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 1826971) (lf 950367286265937982) (lf 1826971) (lf 1826971))) (node (node (lf 44531361882121) (lf 3490077) (lf 44531361882121) (lf 44531361882121)) (node (lf 4228210703) (lf 954846689523925016) (lf 4228210703) (lf 4228210703)) (node (lf 15503777927) (lf 15033172032) (lf 15503777927) (lf 15503777927)) (node (lf 8929278100447367282850) (lf 7010528436916257636364) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 3691192343) (lf 3490127) (lf 3691192343) (lf 3691192343)) (node (lf 31339638579221) (lf 1008916274136809500) (lf 31339638579221) (lf 31339638579221)) (node (lf 131405532717199) (lf 1044957718224109576) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175161549) (lf 8560226089090658467876) (lf 16175161549) (lf 16175161549)))) (node (node (node (lf 13221798021) (lf 68727329169461) (lf 13221798021) (lf 13221798021)) (node (lf 125905692598437) (lf 13087637548) (lf 125905692598437) (lf 125905692598437)) (node (lf 101717107875993) (lf 116559507521576) (lf 101717107875993) (lf 101717107875993)) (node (lf 974919) (lf 950363986120392742) (lf 974919) (lf 974919))) (node (node (lf 42334217707533) (lf 17114833137) (lf 42334217707533) (lf 42334217707533)) (node (lf 8560118009301034123428) (lf 7600833256674315042832) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8523341883) (lf 116560447045686) (lf 8523341883) (lf 8523341883)) (node (lf 8389369933) (lf 6789032397843495747592) (lf 8389369933) (lf 8389369933))) (node (node (lf 14026940559) (lf 3309863) (lf 14026940559) (lf 14026940559)) (node (lf 3288670225) (lf 1134993975837704220) (lf 3288670225) (lf 3288670225)) (node (lf 128106595131529) (lf 116561923440716) (lf 128106595131529) (lf 128106595131529)) (node (lf 15369543845) (lf 8781587004781436207116) (lf 15369543845) (lf 15369543845))) (node (node (lf 10330573011789929414664) (lf 3440993) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 101716973740181) (lf 1135023662652096540) (lf 101716973740181) (lf 101716973740181)) (node (lf 53331750412305) (lf 950367282910494732) (lf 53331750412305) (lf 53331750412305)) (node (lf 1135039063198040236) (lf 8781442906086034505770) (lf 1135039063198040236) (lf 1135039063198040236)))) (node (node (node (lf 1122313) (lf 9298262528114529304756) (lf 1122313) (lf 1122313)) (node (lf 127005875298439) (lf 131952334995520) (lf 127005875298439) (lf 127005875298439)) (node (lf 105015911211163) (lf 11543248940) (lf 105015911211163) (lf 105015911211163)) (node (lf 1630359) (lf 950373881993625642) (lf 1630359) (lf 1630359))) (node (node (lf 7527046280383705464964) (lf 3318163) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288703019) (lf 112159850332176) (lf 3288703019) (lf 3288703019)) (node (lf 4362592305) (lf 112162668904506) (lf 4362592305) (lf 4362592305)) (node (lf 2089183) (lf 6789194527430081380360) (lf 2089183) (lf 2089183))) (node (node (lf 10403094675) (lf 3522871) (lf 10403094675) (lf 10403094675)) (node (lf 97318390276241) (lf 954857684640038940) (lf 97318390276241) (lf 97318390276241)) (node (lf 8634004080183119200394) (lf 9372026969911710318676) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1908841) (lf 9002749779680795328532) (lf 1908841) (lf 1908841))) (node (node (lf 2080595987) (lf 3375473) (lf 2080595987) (lf 2080595987)) (node (lf 31339772796967) (lf 100066161770526) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709085573321) (lf 1004407180038225934) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203773485263) (lf 7674728341350577111096) (lf 140203773485263) (lf 140203773485263))))) (node (node (node (node (lf 1335431) (lf 16175194345) (lf 1335431) (lf 1335431)) (node (lf 105014032031887) (lf 3383707) (lf 105014032031887) (lf 105014032031887)) (node (lf 135802505322675) (lf 9298239963929923944478) (lf 135802505322675) (lf 135802505322675)) (node (lf 8855446076609906933904) (lf 1071972719723921428) (lf 8855446076609906933904) (lf 8855446076609906933904))) (node (node (lf 110512261111941) (lf 16980599019) (lf 110512261111941) (lf 110512261111941)) (node (lf 31338833158153) (lf 16912769148) (lf 31338833158153) (lf 31338833158153)) (node (lf 4362510381) (lf 837768491032854580) (lf 4362510381) (lf 4362510381)) (node (lf 1007699) (lf 1044951123972915250) (lf 1007699) (lf 1007699))) (node (node (lf 927820697673220230) (lf 3195157) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 4228259883) (lf 92369177608216) (lf 4228259883) (lf 4228259883)) (node (lf 8412670172896167502018) (lf 13690830912) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990885) (lf 6272559594774731063308) (lf 1990885) (lf 1990885))) (node (node (lf 99516071190661) (lf 3227973) (lf 99516071190661) (lf 99516071190661)) (node (lf 133602810945683) (lf 1144016568389681180) (lf 133602810945683) (lf 133602810945683)) (node (lf 8117504253868195217548) (lf 950352988990685192) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449960523) (lf 7674611236765148987428) (lf 7449960523) (lf 7449960523)))) (node (node (node (lf 2483200005) (lf 1990771) (lf 2483200005) (lf 2483200005)) (node (lf 1351843) (lf 1597468) (lf 1351843) (lf 1351843)) (node (lf 31339772715033) (lf 927833887450071080) (lf 31339772715033) (lf 31339772715033)) (node (lf 9003002018649834406084) (lf 1004417077119418404) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 10403029131) (lf 14093884496544902529118) (lf 10403029131) (lf 10403029131)) (node (lf 128104447402121) (lf 711647910256951312) (lf 128104447402121) (lf 128104447402121)) (node (lf 4362592315) (lf 138550545711156) (lf 4362592315) (lf 4362592315)) (node (lf 2056395) (lf 1071972722542493758) (lf 2056395) (lf 2056395))) (node (node (lf 10035389073414974177288) (lf 3440927) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 7449600039) (lf 112160387203096) (lf 7449600039) (lf 7449600039)) (node (lf 44535120437257) (lf 1144046255204073536) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852564549) (lf 8781415867995595816972) (lf 7852564549) (lf 7852564549))) (node (node (lf 10671562903) (lf 3424597) (lf 10671562903) (lf 10671562903)) (node (lf 64324987412517) (lf 927853678659469340) (lf 64324987412517) (lf 64324987412517)) (node (lf 8781650092566125297806) (lf 950340894631034892) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15772262573) (lf 7674638259462424887334) (lf 15772262573) (lf 15772262573)))) (node (node (node (lf 2617319431) (lf 13724936101521842143284) (lf 2617319431) (lf 2617319431)) (node (lf 125906229502117) (lf 12080144436) (lf 125906229502117) (lf 125906229502117)) (node (lf 101717040857240) (lf 9298239969427482083368) (lf 101717040857240) (lf 101717040857240)) (node (lf 1777875) (lf 1004417077253636134) (lf 1777875) (lf 1777875))) (node (node (lf 81000834017446539126980612) (lf 17047716080) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8560118009301034107016) (lf 810727102059282448) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 69823216672799) (lf 139650191573046) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101305037) (lf 7674512142180183867400) (lf 15101305037) (lf 15101305037))) (node (node (lf 114908697043081) (lf 3309867) (lf 114908697043081) (lf 114908697043081)) (node (lf 7583703057) (lf 837761893560287260) (lf 7583703057) (lf 7583703057)) (node (lf 8560226109437932765320) (lf 9298239989218691383372) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449927719) (lf 7674611224670521081870) (lf 7449927719) (lf 7449927719))) (node (node (lf 10268893333) (lf 3539297) (lf 10268893333) (lf 10268893333)) (node (lf 134702322573461) (lf 1135039055815114780) (lf 134702322573461) (lf 134702322573461)) (node (lf 44535388905489) (lf 1098994316951322636) (lf 44535388905489) (lf 44535388905489)) (node (lf 1957999) (lf 7674647272159237783600) (lf 1957999) (lf 1957999)))) (node (node (node (lf 40134926016521) (lf 8523800679) (lf 40134926016521) (lf 40134926016521)) (node (lf 8486322021408760414342) (lf 1597504) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 855786745484361882) (lf 8265042159511796252716) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6510288981) (lf 950357389721616432) (lf 6510288981) (lf 6510288981))) (node (node (lf 1171471) (lf 3178761) (lf 1171471) (lf 1171471)) (node (lf 3288703013) (lf 116557896908816) (lf 3288703013) (lf 3288703013)) (node (lf 565315) (lf 116560715481146) (lf 565315) (lf 565315)) (node (lf 12986944728738600517712) (lf 7674647250169005228040) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 7748434236364146507923) (lf 3309881) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 97318323159184) (lf 819754091852234780) (lf 97318323159184) (lf 97318323159184)) (node (lf 44535388872717) (lf 131956428636256) (lf 44535388872717) (lf 44535388872717)) (node (lf 13282128667113555558440) (lf 6789194534027151147028) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 12550660251) (lf 3506545) (lf 12550660251) (lf 12550660251)) (node (lf 93696104730989123407855654) (lf 900806791725056030) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709085573265) (lf 1071972719321268238) (lf 123709085573265) (lf 123709085573265)) (node (lf 1144046262788374734) (lf 8781587032269226901566) (lf 1144046262788374734) (lf 1144046262788374734)))))) (node (node (node (node (node (lf 548869) (lf 62129856913457) (lf 548869) (lf 548869)) (node (lf 1946329101) (lf 3277173) (lf 1946329101) (lf 1946329101)) (node (lf 105015777091763) (lf 1134993975837982750) (lf 105015777091763) (lf 105015777091763)) (node (lf 132506252353741) (lf 950350790772703252) (lf 132506252353741) (lf 132506252353741))) (node (node (lf 79791760605869320014209030) (lf 17114783927) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 22542605918217) (lf 927853686511222860) (lf 22542605918217) (lf 22542605918217)) (node (lf 9224227823600260169882) (lf 8265069181109560524844) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 5973286937) (lf 950367285326413872) (lf 5973286937) (lf 5973286937))) (node (node (lf 2080497671) (lf 3195149) (lf 2080497671) (lf 2080497671)) (node (lf 97318390292621) (lf 138548129792016) (lf 97318390292621) (lf 97318390292621)) (node (lf 46734412161093) (lf 139650460008506) (lf 46734412161093) (lf 46734412161093)) (node (lf 1843421) (lf 8781532959386884407304) (lf 1843421) (lf 1843421))) (node (node (lf 46730922074117) (lf 3309885) (lf 46730922074117) (lf 46730922074117)) (node (lf 1080961228892078224) (lf 837769590141796380) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 12249052438445024641036) (lf 139654889193596) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 128108608430249) (lf 7010591491709087449108) (lf 128108608430249) (lf 128108608430249)))) (node (node (node (lf 1335443) (lf 132507191877809) (lf 1335443) (lf 1335443)) (node (lf 15100797073) (lf 3539327) (lf 15100797073) (lf 15100797073)) (node (lf 9076653869361651925158) (lf 7822194198753371848744) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1990867) (lf 1004396186398179364) (lf 1990867) (lf 1990867))) (node (node (lf 6198790635083801870468) (lf 16846315707) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57727649128457) (lf 83572547584016) (lf 57727649128457) (lf 57727649128457)) (node (lf 8389140509) (lf 918833285130879028) (lf 8389140509) (lf 8389140509)) (node (lf 104576584825608356753915930) (lf 950373882933149752) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 9346855575561) (lf 3408153) (lf 9346855575561) (lf 9346855575561)) (node (lf 7449485351) (lf 100065759117336) (lf 7449485351) (lf 7449485351)) (node (lf 1630279) (lf 13825065024) (lf 1630279) (lf 1630279)) (node (lf 1892547) (lf 7674584201973245181964) (lf 1892547) (lf 1892547))) (node (node (lf 954846693886673028) (lf 3375437) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8929061901273753084066) (lf 131948912050204) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 100949364644900102929465358) (lf 950363984107126792) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1925291) (lf 7674638258362913259556) (lf 1925291) (lf 1925291)))) (node (node (node (lf 11074084997) (lf 16846348531) (lf 11074084997) (lf 11074084997)) (node (lf 88253503491431971867082756) (lf 13087604776) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 94298575369917379513745432) (lf 1134999473396121640) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 729159) (lf 1099000915631702052) (lf 729159) (lf 729159))) (node (node (lf 13624270987) (lf 17114816759) (lf 13624270987) (lf 13624270987)) (node (lf 128105521160357) (lf 7379454313390888255504) (lf 128105521160357) (lf 128105521160357)) (node (lf 69823350956087) (lf 1008906378532094006) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510321749) (lf 1044951125986181200) (lf 6510321749) (lf 6510321749))) (node (node (lf 9731956877) (lf 3195173) (lf 9731956877) (lf 9731956877)) (node (lf 11142328850567661961230) (lf 138548666662936) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 99135754527527676485877768) (lf 112163608428616) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638241477) (lf 7674638245168773726220) (lf 15638241477) (lf 15638241477))) (node (node (lf 10671546503) (lf 3539287) (lf 10671546503) (lf 10671546503)) (node (lf 31339638464533) (lf 1135019264605519900) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750412365) (lf 950356287794053132) (lf 53331750412365) (lf 53331750412365)) (node (lf 16980517037) (lf 8560226090190170095654) (lf 16980517037) (lf 16980517037)))) (node (node (node (lf 13355786375) (lf 139104664461493) (lf 13355786375) (lf 13355786375)) (node (lf 8412526040113556504708) (lf 13087719478) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228341803) (lf 819749694476828716) (lf 4228341803) (lf 4228341803)) (node (lf 1728711) (lf 950356289807319082) (lf 1728711) (lf 1728711))) (node (node (lf 112711552835723) (lf 3162371) (lf 112711552835723) (lf 112711552835723)) (node (lf 837764100167843978) (lf 900799095143661584) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 140200551833759) (lf 1135009369000771642) (lf 140200551833759) (lf 140200551833759)) (node (lf 1135030266232471756) (lf 6494001586253917896712) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 14026940553) (lf 3195187) (lf 14026940553) (lf 14026940553)) (node (lf 62126769446957) (lf 1080956277062172700) (lf 62126769446957) (lf 62126769446957)) (node (lf 5302231115) (lf 116562057658446) (lf 5302231115) (lf 5302231115)) (node (lf 15638257831) (lf 7674638246268285353998) (lf 15638257831) (lf 15638257831))) (node (node (lf 14563877013) (lf 3342691) (lf 14563877013) (lf 14563877013)) (node (lf 828761849185206420) (lf 7379454321087469649950) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 53331750363153) (lf 950352989393338382) (lf 53331750363153) (lf 53331750363153)) (node (lf 8523735143) (lf 8560145030894435418160) (lf 8523735143) (lf 8523735143))))) (node (node (node (node (lf 1106053) (lf 1657386792661942320) (lf 1106053) (lf 1106053)) (node (lf 10551960982613777399830) (lf 3187075) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 105015777091751) (lf 112160789856286) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709085524113) (lf 950357387842568212) (lf 123709085524113) (lf 123709085524113))) (node (node (lf 92919001325703) (lf 8523849851) (lf 92919001325703) (lf 92919001325703)) (node (lf 57727649128487) (lf 14228414548) (lf 57727649128487) (lf 57727649128487)) (node (lf 8389140539) (lf 123156845821996) (lf 8389140539) (lf 8389140539)) (node (lf 15101272265) (lf 1044957720908464176) (lf 15101272265) (lf 15101272265))) (node (node (lf 87420906365063) (lf 3326221) (lf 87420906365063) (lf 87420906365063)) (node (lf 11611234445) (lf 837753097467166744) (lf 11611234445) (lf 11611234445)) (node (lf 117111747322053) (lf 1008916274136809536) (lf 117111747322053) (lf 117111747322053)) (node (lf 876645) (lf 9002947931467330224136) (lf 876645) (lf 876645))) (node (node (lf 83417800140907063963435012) (lf 3440961) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 92487031301390908245950482) (lf 12214255644) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14027432133) (lf 950337595827666952) (lf 14027432133) (lf 14027432133)) (node (lf 132506789159081) (lf 6272640672762163413028) (lf 132506789159081) (lf 132506789159081)))) (node (node (node (lf 872488965) (lf 1974481) (lf 872488965) (lf 872488965)) (node (lf 15033680016) (lf 10939990040) (lf 15033680016) (lf 15033680016)) (node (lf 9076653868811560468630) (lf 98967321215016) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 102762974726248130400632900) (lf 950360687451242532) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 7379454317793767399558) (lf 8389615733) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 92919941079177) (lf 900799095143366672) (lf 92919941079177) (lf 92919941079177)) (node (lf 11658630516849915559964) (lf 109963242962996) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 2056413) (lf 1071972722139840568) (lf 2056413) (lf 2056413))) (node (node (lf 44531361898505) (lf 3375389) (lf 44531361898505) (lf 44531361898505)) (node (lf 4228210727) (lf 900803493190172696) (lf 4228210727) (lf 4228210727)) (node (lf 13490512007) (lf 14227767360) (lf 13490512007) (lf 13490512007)) (node (lf 1925283) (lf 6789149493632830849036) (lf 1925283) (lf 1925283))) (node (node (lf 954862087250813060) (lf 3539277) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1482805) (lf 918844280247222300) (lf 1482805) (lf 1482805)) (node (lf 131405666967695) (lf 950373879711924232) (lf 131405666967695) (lf 131405666967695)) (node (lf 16846250155) (lf 9002812838871671652388) (lf 16846250155) (lf 16846250155)))) (node (node (node (lf 13221601413) (lf 2007157) (lf 13221601413) (lf 13221601413)) (node (lf 88255274414894044026257412) (lf 11543085091) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11511056563710483300376) (lf 7822320299542938452008) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 974931) (lf 950357389050527782) (lf 974931) (lf 974931))) (node (node (lf 1155085) (lf 17114783935) (lf 1155085) (lf 1155085)) (node (lf 128104984289417) (lf 92368640737296) (lf 128104984289417) (lf 128104984289417)) (node (lf 4228341815) (lf 109963377180726) (lf 4228341815) (lf 4228341815)) (node (lf 6241820749) (lf 5239505895649074839560) (lf 6241820749) (lf 6241820749))) (node (node (lf 97316511015049) (lf 3326245) (lf 97316511015049) (lf 97316511015049)) (node (lf 3288702993) (lf 918821190502694940) (lf 3288702993) (lf 3288702993)) (node (lf 110514274869385) (lf 131954818023496) (lf 110514274869385) (lf 110514274869385)) (node (lf 1876133) (lf 7674674273965792755724) (lf 1876133) (lf 1876133))) (node (node (lf 1253401) (lf 3318163) (lf 1253401) (lf 1253401)) (node (lf 7852171285) (lf 1144027563506122780) (lf 7852171285) (lf 7852171285)) (node (lf 62127843434569) (lf 1004403881369075724) (lf 62127843434569) (lf 62127843434569)) (node (lf 15369609389) (lf 7231916403891613597738) (lf 15369609389) (lf 15369609389)))) (node (node (node (lf 11208417415) (lf 1135041812513980596) (lf 11208417415) (lf 11208417415)) (node (lf 100616656707719) (lf 12482797626) (lf 100616656707719) (lf 100616656707719)) (node (lf 105015911276715) (lf 7822257251347178405932) (lf 105015911276715) (lf 105015911276715)) (node (lf 2023647) (lf 950363986388828202) (lf 2023647) (lf 2023647))) (node (node (lf 112711552835717) (lf 3260675) (lf 112711552835717) (lf 112711552835717)) (node (lf 1053944578863022218) (lf 1134986279256588304) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 139650796011678) (lf 8265042167208377647162) (lf 139650796011678) (lf 139650796011678)) (node (lf 778271) (lf 6494019600652427411464) (lf 778271) (lf 778271))) (node (node (lf 3422724115) (lf 3359031) (lf 3422724115) (lf 3422724115)) (node (lf 62125695639569) (lf 837764092583575580) (lf 62125695639569) (lf 62125695639569)) (node (lf 15772278987) (lf 138552290541646) (lf 15772278987) (lf 15772278987)) (node (lf 16577781927) (lf 7674701296663068655630) (lf 16577781927) (lf 16577781927))) (node (node (lf 1269787) (lf 3309929) (lf 1269787) (lf 1269787)) (node (lf 1098979476296204436) (lf 98966650126366) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 123709085573325) (lf 950360685974847502) (lf 123709085573325) (lf 123709085573325)) (node (lf 140203907735783) (lf 8781587024572645507120) (lf 140203907735783) (lf 140203907735783))))) (node (node (node (node (lf 1597573) (lf 1974511) (lf 1597573) (lf 1597573)) (node (lf 12819095707) (lf 3416479) (lf 12819095707) (lf 12819095707)) (node (lf 135802102669479) (lf 9298113863140357341214) (lf 135802102669479) (lf 135802102669479)) (node (lf 8265082710607389065360) (lf 950367283447365652) (lf 8265082710607389065360) (lf 8265082710607389065360))) (node (node (lf 110510650499205) (lf 8523833403) (lf 110510650499205) (lf 110510650499205)) (node (lf 31339370061861) (lf 16107462768) (lf 31339370061861) (lf 31339370061861)) (node (lf 3959791645) (lf 139649520484396) (lf 3959791645) (lf 3959791645)) (node (lf 761931) (lf 950360688390766642) (lf 761931) (lf 761931))) (node (node (lf 113810124955783) (lf 3457297) (lf 113810124955783) (lf 113810124955783)) (node (lf 11611185293) (lf 6862945483724127797272) (lf 11611185293) (lf 11611185293)) (node (lf 117111478853765) (lf 954875276826345536) (lf 117111478853765) (lf 117111478853765)) (node (lf 106994141370981130044981282) (lf 7674485122781442850828) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 99516071190675) (lf 3547567) (lf 99516071190675) (lf 99516071190675)) (node (lf 133602945179827) (lf 1080966172666970140) (lf 133602945179827) (lf 133602945179827)) (node (lf 14832738501) (lf 1004392885984198664) (lf 14832738501) (lf 14832738501)) (node (lf 1080992019110232232) (lf 8560036937906308562980) (lf 1080992019110232232) (lf 1080992019110232232)))) (node (node (node (lf 1409392645) (lf 16175145137) (lf 1409392645) (lf 1409392645)) (node (lf 319523) (lf 286748) (lf 319523) (lf 319523)) (node (lf 31339772813337) (lf 9297996775047603634216) (lf 31339772813337) (lf 31339772813337)) (node (lf 134704738771093) (lf 950367284521107492) (lf 134704738771093) (lf 134704738771093))) (node (node (lf 2885787659) (lf 2072821) (lf 2885787659) (lf 2885787659)) (node (lf 128104984289447) (lf 1134986279256293392) (lf 128104984289447) (lf 128104984289447)) (node (lf 11658900736126092673052) (lf 116560312827956) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 1728715) (lf 950373883335802942) (lf 1728715) (lf 1728715))) (node (node (lf 44533509398541) (lf 3522845) (lf 44533509398541) (lf 44533509398541)) (node (lf 7449600043) (lf 10201071640) (lf 7449600043) (lf 7449600043)) (node (lf 8486430125394151096454) (lf 1135030259721961536) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876069) (lf 7231889365801174908940) (lf 1876069) (lf 1876069))) (node (node (lf 2080563219) (lf 3539279) (lf 2080563219) (lf 2080563219)) (node (lf 3557187621) (lf 13422362652) (lf 3557187621) (lf 3557187621)) (node (lf 131405532684431) (lf 1071972718918615048) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175161517) (lf 6494019617145101828134) (lf 16175161517) (lf 16175161517)))) (node (node (node (lf 7231862348606289805445) (lf 13724936101522781798452) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 99517145063557) (lf 819754099167117364) (lf 99517145063557) (lf 99517145063557)) (node (lf 101716973658265) (lf 8855446054063609479208) (lf 101716973658265) (lf 101716973658265)) (node (lf 581655) (lf 1004407181648838694) (lf 581655) (lf 581655))) (node (node (lf 42334217805837) (lf 17114833121) (lf 42334217805837) (lf 42334217805837)) (node (lf 8560081976655523119240) (lf 8264916043329066860560) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 69823216705567) (lf 123157516910646) (lf 69823216705567) (lf 69823216705567)) (node (lf 6241755165) (lf 7674476113383164837896) (lf 6241755165) (lf 6241755165))) (node (node (lf 114910844559503) (lf 3162411) (lf 114910844559503) (lf 114910844559503)) (node (lf 7583703081) (lf 1144001175226662940) (lf 7583703081) (lf 7583703081)) (node (lf 128107132035209) (lf 9298113888429124780108) (lf 128107132035209) (lf 128107132035209)) (node (lf 1892455) (lf 6493920524759159963662) (lf 1892455) (lf 1892455))) (node (node (lf 10330573028832560988180) (lf 3473761) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 134702591025331) (lf 1144030862041055260) (lf 134702591025331) (lf 134702591025331)) (node (lf 62127843434513) (lf 950373879980359692) (lf 62127843434513) (lf 62127843434513)) (node (lf 1080992568731861164) (lf 9002803834970951778346) (lf 1080992568731861164) (lf 1080992568731861164)))) (node (node (node (lf 40133852209157) (lf 1135041811574325428) (lf 40133852209157) (lf 40133852209157)) (node (lf 819747502366670982) (lf 524323) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 138001528610987) (lf 1144008871808335916) (lf 138001528610987) (lf 138001528610987)) (node (lf 2023575) (lf 1044951123436044330) (lf 2023575) (lf 2023575))) (node (node (lf 918828891648401546) (lf 3350935) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 26941055131661) (lf 9298077826646756917264) (lf 26941055131661) (lf 26941055131661)) (node (lf 35738356228145) (lf 8265069188806141919290) (lf 35738356228145) (lf 35738356228145)) (node (lf 1826975) (lf 7010555456314998652936) (lf 1826975) (lf 1826975))) (node (node (lf 12013707411) (lf 3178809) (lf 12013707411) (lf 12013707411)) (node (lf 132503030833321) (lf 1008900880973791260) (lf 132503030833321) (lf 132503030833321)) (node (lf 1679437) (lf 138552693194836) (lf 1679437) (lf 1679437)) (node (lf 62129453998121) (lf 6494001592850987663380) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 3959676955) (lf 3408241) (lf 3959676955) (lf 3959676955)) (node (lf 34638441930791) (lf 837756396404949022) (lf 34638441930791) (lf 34638441930791)) (node (lf 132505178595529) (lf 950367283044712462) (lf 132505178595529) (lf 132505178595529)) (node (lf 140203773452495) (lf 8560226100085774745656) (lf 140203773452495) (lf 140203773452495))))) (node (node (node (node (lf 1597575) (lf 132507192074449) (lf 1597575) (lf 1597575)) (node (lf 105014031999119) (lf 3408255) (lf 105014031999119) (lf 105014031999119)) (node (lf 100617327796375) (lf 138549069316126) (lf 100617327796375) (lf 100617327796375)) (node (lf 8855446076609772716176) (lf 1098994317488193556) (lf 8855446076609772716176) (lf 8855446076609772716176))) (node (node (lf 92919001391241) (lf 16980598971) (lf 92919001391241) (lf 92919001391241)) (node (lf 57728185999397) (lf 16912449603) (lf 57728185999397) (lf 57728185999397)) (node (lf 4362510365) (lf 7822257255745224917044) (lf 4362510365) (lf 4362510365)) (node (lf 679963) (lf 1071972721737187378) (lf 679963) (lf 679963))) (node (node (lf 927828394321764490) (lf 3227925) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 3288686607) (lf 9297915701458217795608) (lf 3288686607) (lf 3288686607)) (node (lf 7822338331541218279556) (lf 1135019264605519936) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876163) (lf 6493920523659648335884) (lf 1876163) (lf 1876163))) (node (node (lf 117108257235077) (lf 3260741) (lf 117108257235077) (lf 117108257235077)) (node (lf 102816619585683) (lf 109955995140124) (lf 102816619585683) (lf 102816619585683)) (node (lf 1695823) (lf 950356287525617672) (lf 1695823) (lf 1695823)) (node (lf 7449960491) (lf 8560054952304818077732) (lf 7449960491) (lf 7449960491)))) (node (node (node (lf 4630683653) (lf 7852679219) (lf 4630683653) (lf 4630683653)) (node (lf 1368227) (lf 10603487262) (lf 1368227) (lf 1368227)) (node (lf 35737953542185) (lf 954855485616947240) (lf 35737953542185) (lf 35737953542185)) (node (lf 8117540287063797563540) (lf 1044951123033391140) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 11476770955) (lf 14093884496544902398014) (lf 11476770955) (lf 11476770955)) (node (lf 101716705222821) (lf 86871082516496) (lf 101716705222821) (lf 101716705222821)) (node (lf 35738356244511) (lf 139650057355316) (lf 35738356244511) (lf 35738356244511)) (node (lf 1663131) (lf 1071979319612260414) (lf 1663131) (lf 1663131))) (node (node (lf 10035389090457605750796) (lf 3473695) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 7449403407) (lf 113259898847256) (lf 7449403407) (lf 7449403407)) (node (lf 57729259970569) (lf 16912449600) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564517) (lf 9002776796880513089548) (lf 7852564517) (lf 7852564517))) (node (node (lf 10268893319) (lf 3473749) (lf 10268893319) (lf 10268893319)) (node (lf 64324987412501) (lf 954875276826345500) (lf 64324987412501) (lf 64324987412501)) (node (lf 8781650092566125265038) (lf 950349690724188172) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980517093) (lf 8560081975002093977638) (lf 16980517093) (lf 16980517093)))) (node (node (node (lf 2617368583) (lf 139104664576213) (lf 2617368583) (lf 2617368583)) (node (lf 6641602578041397330052) (lf 13087703092) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 101717040758936) (lf 138549740404776) (lf 101717040758936) (lf 101717040758936)) (node (lf 1827033) (lf 1044951123167608870) (lf 1827033) (lf 1827033))) (node (node (lf 81000834017453136196747268) (lf 17047716064) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1400875) (lf 98965710602256) (lf 1400875) (lf 1400875)) (node (lf 8523341855) (lf 918836583665762362) (lf 8523341855) (lf 8523341855)) (node (lf 16980386013) (lf 6125057697579801018376) (lf 16980386013) (lf 16980386013))) (node (node (lf 11879456909) (lf 3359023) (lf 11879456909) (lf 11879456909)) (node (lf 35737416605737) (lf 92363272028188) (lf 35737416605737) (lf 35737416605737)) (node (lf 8560262138234951729288) (lf 138552156323916) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 6912794663) (lf 8781415869095107444750) (lf 6912794663) (lf 6912794663))) (node (node (lf 84122774184073) (lf 3162467) (lf 84122774184073) (lf 84122774184073)) (node (lf 101716973625493) (lf 1144046255204073500) (lf 101716973625493) (lf 101716973625493)) (node (lf 62128917192781) (lf 950340894765252622) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826572574799) (lf 7010591507102250238000) (lf 69826572574799) (lf 69826572574799)))) (node (node (node (lf 40134926082057) (lf 8523800631) (lf 40134926082057) (lf 40134926082057)) (node (lf 1035927981061849222) (lf 138551552344128) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1126004372998078634) (lf 109962706092076) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 5973385289) (lf 950360688256548912) (lf 5973385289) (lf 5973385289))) (node (node (lf 2080514063) (lf 3211529) (lf 2080514063) (lf 2080514063)) (node (lf 26941055082509) (lf 9298113855443775946768) (lf 26941055082509) (lf 26941055082509)) (node (lf 1614019) (lf 8855446063959214129210) (lf 1614019) (lf 1614019)) (node (lf 1585320401457348696) (lf 7674674271766769500168) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 1220629) (lf 3178813) (lf 1220629) (lf 1220629)) (node (lf 131953275011240) (lf 837768490630152220) (lf 131953275011240) (lf 131953275011240)) (node (lf 12249052440094493458500) (lf 138553498501216) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 13282160193960348811304) (lf 7010555462912068419604) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 12550627475) (lf 3539313) (lf 12550627475) (lf 12550627475)) (node (lf 93696104730989123407855638) (lf 918821190502973470) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 132505178595473) (lf 1071979316391034894) (lf 132505178595473) (lf 132505178595473)) (node (lf 1144046262788341966) (lf 8781587035567761784900) (lf 1144046262788341966) (lf 1144046262788341966)))))) (node (node (node (node (node (lf 155655) (lf 62129856716849) (lf 155655) (lf 155655)) (node (lf 10478164980977407000588) (lf 3309941) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 101717107957927) (lf 1144001175226941470) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709085556881) (lf 950352989795991572) (lf 123709085556881) (lf 123709085556881))) (node (node (lf 79791760605869320014209028) (lf 16577781943) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 57727112241189) (lf 13691805772) (lf 57727112241189) (lf 57727112241189)) (node (lf 4362559541) (lf 113261241024556) (lf 4362559541) (lf 4362559541)) (node (lf 15101272277) (lf 950373882396278832) (lf 15101272277) (lf 15101272277))) (node (node (lf 5301854223) (lf 3244301) (lf 5301854223) (lf 5301854223)) (node (lf 11879686315) (lf 139647641436176) (lf 11879686315) (lf 11879686315)) (node (lf 97926681079912863791333380) (lf 918844280247222336) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1843417) (lf 9002893888271801679880) (lf 1843417) (lf 1843417))) (node (node (lf 46732801155093) (lf 3350935) (lf 46732801155093) (lf 46732801155093)) (node (lf 1466419) (lf 100059853537308) (lf 1466419) (lf 1466419)) (node (lf 12249052440094493409292) (lf 116009886015530) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 132506789388489) (lf 9002839851673342902292) (lf 132506789388489) (lf 132506789388489)))) (node (node (node (lf 1597587) (lf 1974505) (lf 1597587) (lf 1597587)) (node (lf 15100747921) (lf 79169333723152) (lf 15100747921) (lf 15100747921)) (node (lf 9076653869361651925142) (lf 94569274638376) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728659) (lf 950356289404665892) (lf 1728659) (lf 1728659))) (node (node (lf 7379382255801213173892) (lf 16846250171) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 57728185999369) (lf 756683904920027152) (lf 57728185999369) (lf 57728185999369)) (node (lf 3557138461) (lf 954862082686713908) (lf 3557138461) (lf 3557138461)) (node (lf 1827037) (lf 1004417078461595704) (lf 1827037) (lf 1827037))) (node (node (lf 26939175854093) (lf 3424537) (lf 26939175854093) (lf 26939175854093)) (node (lf 4228259855) (lf 9297978751853001097240) (lf 4228259855) (lf 4228259855)) (node (lf 5302198343) (lf 1135020364117164096) (lf 5302198343) (lf 5302198343)) (node (lf 1892515) (lf 8560027917512914272268) (lf 1892515) (lf 1892515))) (node (node (lf 954862087250813074) (lf 3391821) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 8929043885775664726162) (lf 524316) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 100949364644900102929432590) (lf 1004407179635572744) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846282987) (lf 8560081973902582349860) (lf 16846282987) (lf 16846282987)))) (node (node (node (lf 13221568645) (lf 16577880243) (lf 13221568645) (lf 13221568645)) (node (lf 88255274414894044227608610) (lf 1134999473395925027) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 11511056563710617616424) (lf 1144006672785080360) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 974937) (lf 950352991003951142) (lf 974937) (lf 974937))) (node (node (lf 11476885643) (lf 17114816751) (lf 11476885643) (lf 11476885643)) (node (lf 128104447385737) (lf 7600815242275805528080) (lf 128104447385737) (lf 128104447385737)) (node (lf 4362592287) (lf 12214337590) (lf 4362592287) (lf 4362592287)) (node (lf 6510321741) (lf 1071979320820219984) (lf 6510321741) (lf 6510321741))) (node (node (lf 97316511015053) (lf 3227941) (lf 97316511015053) (lf 97316511015053)) (node (lf 11142328850567661928462) (lf 139648178307096) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 99135754527527676485861384) (lf 9298077857433082495048) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638241445) (lf 8560081960708442816524) (lf 15638241445) (lf 15638241445))) (node (node (lf 12282224791) (lf 3359067) (lf 12282224791) (lf 12282224791)) (node (lf 64325255864357) (lf 1144026463994478620) (lf 64325255864357) (lf 64325255864357)) (node (lf 62127843434573) (lf 1004399483322499084) (lf 62127843434573) (lf 62127843434573)) (node (lf 16174915757) (lf 8781587019075087368230) (lf 16174915757) (lf 16174915757)))) (node (node (node (lf 10134610055) (lf 139104664330421) (lf 10134610055) (lf 10134610055)) (node (lf 1368103) (lf 102265520652346) (lf 1368103) (lf 1368103)) (node (lf 3959840811) (lf 100067101294636) (lf 3959840811) (lf 3959840811)) (node (lf 2023635) (lf 1004399485335765034) (lf 2023635) (lf 2023635))) (node (node (lf 95117487743109) (lf 3187075) (lf 95117487743109) (lf 95117487743109)) (node (lf 1053944578930204834) (lf 918813493921579024) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 105015844192414) (lf 1144016568389730362) (lf 105015844192414) (lf 105015844192414)) (node (lf 794719) (lf 6789149491433807593480) (lf 794719) (lf 794719))) (node (node (lf 14027202705) (lf 3227955) (lf 14027202705) (lf 14027202705)) (node (lf 62125695672337) (lf 11274616860) (lf 62125695672337) (lf 62125695672337)) (node (lf 13893214411) (lf 9371900865823608832078) (lf 13893214411) (lf 13893214411)) (node (lf 16577847527) (lf 8781442890692871716878) (lf 16577847527) (lf 16577847527))) (node (node (lf 101715094446217) (lf 3178857) (lf 101715094446217) (lf 101715094446217)) (node (lf 1098979476296319140) (lf 92369580261406) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 62127843385361) (lf 950356287928270862) (lf 62127843385361) (lf 62127843385361)) (node (lf 8523735119) (lf 8781505959779352690736) (lf 8523735119) (lf 8523735119))))) (node (node (node (node (lf 1138821) (lf 13577312605488242360368) (lf 1138821) (lf 1138821)) (node (lf 10551960982613777399822) (lf 3219847) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 105015777091735) (lf 9298077834343338311710) (lf 105015777091735) (lf 105015777091735)) (node (lf 132505178546321) (lf 950360686377500692) (lf 132505178546321) (lf 132505178546321))) (node (node (lf 110511187370119) (lf 8389615675) (lf 110511187370119) (lf 110511187370119)) (node (lf 31338833174537) (lf 14228676692) (lf 31338833174537) (lf 31338833174537)) (node (lf 3959857197) (lf 131952938975276) (lf 3959857197) (lf 3959857197)) (node (lf 15101272217) (lf 1071972721602969648) (lf 15101272217) (lf 15101272217))) (node (node (lf 113809185431687) (lf 3375377) (lf 113809185431687) (lf 113809185431687)) (node (lf 97318390243469) (lf 83567178907672) (lf 97318390243469) (lf 97318390243469)) (node (lf 125907840344261) (lf 1080973869248479296) (lf 125907840344261) (lf 125907840344261)) (node (lf 876647) (lf 6051171644292049518604) (lf 876647) (lf 876647))) (node (node (lf 83418980840614172431630340) (lf 3473729) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 92487031319405306755432466) (lf 102258876825628) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 114912724033677) (lf 1004380791356112904) (lf 114912724033677) (lf 114912724033677)) (node (lf 1080992019110461640) (lf 6494001601647080685604) (lf 1080992019110461640) (lf 1080992019110461640)))) (node (node (node (lf 1409359877) (lf 1974449) (lf 1409359877) (lf 1409359877)) (node (lf 123155906756752) (lf 13087473688) (lf 123155906756752) (lf 123155906756752)) (node (lf 1515577) (lf 100066832859176) (lf 1515577) (lf 1515577)) (node (lf 102762089264516544363790356) (lf 1004403882979688484) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 7379454317793767399556) (lf 1711436586065756252) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 128104447402149) (lf 918813493921284112) (lf 128104447402149) (lf 128104447402149)) (node (lf 11658900736126495391788) (lf 112162266251316) (lf 11658900736126495391788) (lf 11658900736126495391788)) (node (lf 1810587) (lf 1071979319209607224) (lf 1810587) (lf 1810587))) (node (node (lf 44533509398543) (lf 3391773) (lf 44533509398543) (lf 44533509398543)) (node (lf 2886000655) (lf 918817891968090136) (lf 2886000655) (lf 2886000655)) (node (lf 15503843527) (lf 1135023662652096576) (lf 15503843527) (lf 15503843527)) (node (lf 1990851) (lf 6494019602851450667020) (lf 1990851) (lf 1990851))) (node (node (lf 1237015) (lf 3359055) (lf 1237015) (lf 1237015)) (node (lf 3825639475) (lf 927851479636181020) (lf 3825639475) (lf 3825639475)) (node (lf 131405532717255) (lf 1004417075240370184) (lf 131405532717255) (lf 131405532717255)) (node (lf 15772246187) (lf 8560118002699601379364) (lf 15772246187) (lf 15772246187)))) (node (node (node (lf 11074183301) (lf 68727329415253) (lf 11074183301) (lf 11074183301)) (node (lf 99517413531813) (lf 11544059948) (lf 99517413531813) (lf 99517413531813)) (node (lf 101717107974313) (lf 109962437656616) (lf 101717107974313) (lf 101717107974313)) (node (lf 679959) (lf 950360687585460262) (lf 679959) (lf 679959))) (node (node (lf 24740957921293) (lf 17114718399) (lf 24740957921293) (lf 24740957921293)) (node (lf 128105521160329) (lf 774698305040252944) (lf 128105521160329) (lf 128105521160329)) (node (lf 69823216705591) (lf 112162400469046) (lf 69823216705591) (lf 69823216705591)) (node (lf 8389369941) (lf 6272523563778688778248) (lf 8389369941) (lf 8389369941))) (node (node (lf 114908697059465) (lf 3162407) (lf 114908697059465) (lf 114908697059465)) (node (lf 7583703085) (lf 954849988058529820) (lf 7583703085) (lf 7583703085)) (node (lf 114912455598217) (lf 9298239987019668127816) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443547845) (lf 7674701295563557027852) (lf 16443547845) (lf 16443547845))) (node (node (lf 31337759285257) (lf 3375457) (lf 31337759285257) (lf 31337759285257)) (node (lf 64324987297813) (lf 1080980466318344220) (lf 64324987297813) (lf 64324987297813)) (node (lf 44535523123217) (lf 950363984375562252) (lf 44535523123217) (lf 44535523123217)) (node (lf 16980222125) (lf 7674638261661448142890) (lf 16980222125) (lf 16980222125)))) (node (node (node (lf 13356032135) (lf 1135041812513849524) (lf 13356032135) (lf 13356032135)) (node (lf 127005875314855) (lf 13087752250) (lf 127005875314855) (lf 127005875314855)) (node (lf 105015911276699) (lf 8264979109117012951084) (lf 105015911276699) (lf 105015911276699)) (node (lf 1826967) (lf 1004407181917274154) (lf 1826967) (lf 1826967))) (node (node (lf 774698310208405636) (lf 3285391) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1417261) (lf 1143993478645547024) (lf 1417261) (lf 1417261)) (node (lf 1144019321196298398) (lf 8855337977568157040698) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1843423) (lf 7231889363602151653384) (lf 1843423) (lf 1843423))) (node (node (lf 3422773267) (lf 3424567) (lf 3422773267) (lf 3422773267)) (node (lf 62126769446929) (lf 94562295316508) (lf 62126769446929) (lf 62126769446929)) (node (lf 13893197963) (lf 123159530176596) (lf 13893197963) (lf 13893197963)) (node (lf 15503777959) (lf 8781587005880947834894) (lf 15503777959) (lf 15503777959))) (node (node (lf 2080612379) (lf 3342697) (lf 2080612379) (lf 2080612379)) (node (lf 1499191) (lf 6863008537417445982238) (lf 1499191) (lf 1499191)) (node (lf 132505178595533) (lf 1004403881503293454) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192058063) (lf 9002839868166017318962) (lf 132507192058063) (lf 132507192058063))))) (node (node (node (node (lf 1138823) (lf 16175194321) (lf 1138823) (lf 1138823)) (node (lf 10671546511) (lf 3441021) (lf 10671546511) (lf 10671546511)) (node (lf 105015642841255) (lf 123155906297886) (lf 105015642841255) (lf 105015642841255)) (node (lf 8855378520966094717072) (lf 950373880517230612) (lf 8855378520966094717072) (lf 8855378520966094717072))) (node (node (lf 92919001325701) (lf 17114833147) (lf 92919001325701) (lf 92919001325701)) (node (lf 26940786647049) (lf 16107724912) (lf 26940786647049) (lf 26940786647049)) (node (lf 8389091373) (lf 819754092523339828) (lf 8389091373) (lf 8389091373)) (node (lf 1007709) (lf 950363986925699122) (lf 1007709) (lf 1007709))) (node (node (lf 711647915559436422) (lf 3522833) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 792728653582860428) (lf 756688304577249304) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 125908377247941) (lf 1008918473160097856) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892581) (lf 8559928838321111941132) (lf 1892581) (lf 1892581))) (node (node (lf 117108257235091) (lf 3178821) (lf 117108257235091) (lf 117108257235091)) (node (lf 102816485367955) (lf 12482723868) (lf 102816485367955) (lf 102816485367955)) (node (lf 13758931085) (lf 950350789967396872) (lf 13758931085) (lf 13758931085)) (node (lf 1080992018976014504) (lf 6494019616045590200356) (lf 1080992018976014504) (lf 1080992018976014504)))) (node (node (node (lf 2483134469) (lf 132506789224625) (lf 2483134469) (lf 2483134469)) (node (lf 352291) (lf 1335324) (lf 352291) (lf 352291)) (node (lf 35737953558569) (lf 900812289283194920) (lf 35737953558569) (lf 35737953558569)) (node (lf 134705007206549) (lf 1004410480049553444) (lf 134705007206549) (lf 134705007206549))) (node (node (lf 2885804043) (lf 2072797) (lf 2885804043) (lf 2885804043)) (node (lf 101716168335497) (lf 1143993478645252112) (lf 101716168335497) (lf 101716168335497)) (node (lf 1564735) (lf 123157382692916) (lf 1564735) (lf 1564735)) (node (lf 2056403) (lf 1044951124778221630) (lf 2056403) (lf 2056403))) (node (node (lf 44533509398537) (lf 3359007) (lf 44533509398537) (lf 44533509398537)) (node (lf 7449436175) (lf 1134990677303099416) (lf 7449436175) (lf 7449436175)) (node (lf 1646665) (lf 16107044928) (lf 1646665) (lf 1646665)) (node (lf 7852597349) (lf 7674611223571009454092) (lf 7852597349) (lf 7852597349))) (node (node (lf 3691241495) (lf 3375445) (lf 3691241495) (lf 3691241495)) (node (lf 3557187605) (lf 1135017065582231580) (lf 3557187605) (lf 3557187605)) (node (lf 8781650092566125297862) (lf 1098994316682887176) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16980467917) (lf 6789194543922755797030) (lf 16980467917) (lf 16980467917)))) (node (node (node (lf 1105927) (lf 13724904574675183108148) (lf 1105927) (lf 1105927)) (node (lf 125906229469349) (lf 12080021539) (lf 125906229469349) (lf 125906229469349)) (node (lf 833265998702641304) (lf 123156577386536) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 974871) (lf 950367284655325222) (lf 974871) (lf 974871))) (node (node (lf 80999653353768227677749252) (lf 17114734817) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8560118005452542083208) (lf 8855211853688846254096) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 4228309023) (lf 131953610063926) (lf 4228309023) (lf 4228309023)) (node (lf 8389369885) (lf 6493893499862860808200) (lf 8389369885) (lf 8389369885))) (node (node (lf 9731940489) (lf 3244331) (lf 9731940489) (lf 9731940489)) (node (lf 4362477585) (lf 810740295393411100) (lf 4362477585) (lf 4362477585)) (node (lf 8560262142083443769540) (lf 123158993305676) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449944167) (lf 8781388847497343172622) (lf 7449944167) (lf 7449944167))) (node (node (lf 10330573028832560988168) (lf 3490145) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 99517816152213) (lf 15033171996) (lf 99517816152213) (lf 99517816152213)) (node (lf 53331750395977) (lf 1044951121422778380) (lf 53331750395977) (lf 53331750395977)) (node (lf 1135039063197843628) (lf 7674674290458467172394) (lf 1135039063197843628) (lf 1135039063197843628)))) (node (node (node (lf 22541666230281) (lf 2023543) (lf 22541666230281) (lf 22541666230281)) (node (lf 1035927981128999074) (lf 1335360) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 102816351084699) (lf 7600959372857044434988) (lf 102816351084699) (lf 102816351084699)) (node (lf 9076798002143725928598) (lf 1071972721200316458) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 918828891447050372) (lf 3514795) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3020251173) (lf 8855364976076177129488) (lf 3020251173) (lf 3020251173)) (node (lf 4362543153) (lf 8855364999165921312826) (lf 4362543153) (lf 4362543153)) (node (lf 1843297) (lf 7674638242969750470664) (lf 1843297) (lf 1843297))) (node (node (lf 12013723795) (lf 3211577) (lf 12013723795) (lf 12013723795)) (node (lf 132503030833297) (lf 1080958476085461020) (lf 132503030833297) (lf 132503030833297)) (node (lf 44535388921869) (lf 139652204838996) (lf 44535388921869) (lf 44535388921869)) (node (lf 13282160193960349040680) (lf 6789149498030877360148) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 10671579283) (lf 3457393) (lf 10671579283) (lf 10671579283)) (node (lf 34638307680295) (lf 102265185058846) (lf 34638307680295) (lf 34638307680295)) (node (lf 114912858284177) (lf 950373880114577422) (lf 114912858284177) (lf 114912858284177)) (node (lf 1144046262788374758) (lf 7674728344649111994430) (lf 1144046262788374758) (lf 1144046262788374758))))) (node (node (node (node (lf 1204363) (lf 132507192074417) (lf 1204363) (lf 1204363)) (node (lf 8191210140077751713934) (lf 3441023) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 135801968418983) (lf 139648580960286) (lf 135801968418983) (lf 135801968418983)) (node (lf 696403) (lf 950350791846445092) (lf 696403) (lf 696403))) (node (node (lf 110511187435657) (lf 17114816755) (lf 110511187435657) (lf 110511187435657)) (node (lf 57727112224777) (lf 16913031292) (lf 57727112224777) (lf 57727112224777)) (node (lf 8389140533) (lf 102266661453876) (lf 8389140533) (lf 8389140533)) (node (lf 1007691) (lf 950363987328352312) (lf 1007691) (lf 1007691))) (node (node (lf 927828394321764486) (lf 3277077) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 7449485355) (lf 94568200896536) (lf 7449485355) (lf 7449485355)) (node (lf 8412634141899923931268) (lf 1144026463994478656) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876131) (lf 6272631652368769122316) (lf 1876131) (lf 1876131))) (node (node (lf 117110136316053) (lf 3293509) (lf 117110136316053) (lf 117110136316053)) (node (lf 133603213631667) (lf 112155286831132) (lf 133603213631667) (lf 133603213631667)) (node (lf 61028331806735) (lf 1004399483054063624) (lf 61028331806735) (lf 61028331806735)) (node (lf 1958123) (lf 8781415881189735350308) (lf 1958123) (lf 1958123)))) (node (node (node (lf 4630814725) (lf 16577896691) (lf 4630814725) (lf 4630814725)) (node (lf 1400995) (lf 10940039198) (lf 1400995) (lf 1400995)) (node (lf 35737953542169) (lf 1008898681950699560) (lf 35737953542169) (lf 35737953542169)) (node (lf 9003002018649834406036) (lf 1044957720103157796) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 13624254603) (lf 14093884496544365527102) (lf 13624254603) (lf 13624254603)) (node (lf 97318121808009) (lf 9297870661063897497616) (lf 97318121808009) (lf 97318121808009)) (node (lf 69823350956091) (lf 837769590544482358) (lf 69823350956091) (lf 69823350956091)) (node (lf 2056347) (lf 950373883738456132) (lf 2056347) (lf 2056347))) (node (node (lf 10035389090457605750792) (lf 3490079) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 7449600015) (lf 116558433779736) (lf 7449600015) (lf 7449600015)) (node (lf 57729796874249) (lf 17046683712) (lf 57729796874249) (lf 57729796874249)) (node (lf 6778560549) (lf 6789194529629104635916) (lf 6778560549) (lf 6778560549))) (node (node (lf 12282175639) (lf 3539285) (lf 12282175639) (lf 12282175639)) (node (lf 3825639461) (lf 1008918473160097820) (lf 3825639461) (lf 3825639461)) (node (lf 8781650092016033906830) (lf 1004392886252634124) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175112397) (lf 7010591501604692099110) (lf 16175112397) (lf 16175112397)))) (node (node (node (lf 9597689991) (lf 139104664576181) (lf 9597689991) (lf 9597689991)) (node (lf 8412526040113757855906) (lf 12214255651) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 101716906541208) (lf 139649252048936) (lf 101716906541208) (lf 101716906541208)) (node (lf 1777863) (lf 1044957720237375526) (lf 1777863) (lf 1777863))) (node (node (lf 81000834017453136398098436) (lf 139654890127584) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 90068884532266470469812234) (lf 100065222246416) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 105015911309471) (lf 954865381221597242) (lf 105015911309471) (lf 105015911309471)) (node (lf 14832804045) (lf 6493992579054663139336) (lf 14832804045) (lf 14832804045))) (node (node (lf 14026940557) (lf 3457327) (lf 14026940557) (lf 14026940557)) (node (lf 26941055115281) (lf 918826688060915740) (lf 26941055115281) (lf 26941055115281)) (node (lf 8560262142083443769480) (lf 139651667968076) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040927463) (lf 6789194530728616263694) (lf 16040927463) (lf 16040927463))) (node (node (lf 10268893321) (lf 3195235) (lf 10268893321) (lf 10268893321)) (node (lf 134702591025317) (lf 16912449564) (lf 134702591025317) (lf 134702591025317)) (node (lf 53331750395921) (lf 950349690858405902) (lf 53331750395921) (lf 53331750395921)) (node (lf 8523751535) (lf 7674674293757002055728) (lf 8523751535) (lf 8523751535)))) (node (node (node (lf 79790579942186610048679940) (lf 17114783987) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1384489) (lf 918844288233209928) (lf 1384489) (lf 1384489)) (node (lf 1126004372998078618) (lf 8855355984270085161004) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 5973385241) (lf 1004403883784994864) (lf 5973385241) (lf 5973385241))) (node (node (lf 43432789811215) (lf 3293449) (lf 43432789811215) (lf 43432789811215)) (node (lf 3288702989) (lf 123154966773776) (lf 3288702989) (lf 3288702989)) (node (lf 1630403) (lf 123157785346106) (lf 1630403) (lf 1630403)) (node (lf 1585320401457348688) (lf 8560117987306438590472) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 46731190509587) (lf 3195197) (lf 46731190509587) (lf 46731190509587)) (node (lf 1080961228892078224) (lf 98960341893148) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 100344237589254090412032012) (lf 139653010145376) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13282160193960214593576) (lf 7674638249566820237332) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 12550627467) (lf 3178869) (lf 12550627467) (lf 12550627467)) (node (lf 93696104703966975552176150) (lf 954849988058808350) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123709085556937) (lf 1098994317085540366) (lf 123709085556937) (lf 123709085556937)) (lf 1144045712696983758))))) (node (node (node (node (node (lf 155659) (lf 62129454063665) (lf 155659) (lf 155659)) (node (lf 1302559) (lf 3252619) (lf 1302559) (lf 1302559)) (node (lf 101717107957911) (lf 109961766567966) (lf 101717107957911) (lf 101717107957911)) (node (lf 132505178579089) (lf 950356288330924052) (lf 132505178579089) (lf 132505178579089))) (node (node (lf 92918464454791) (lf 1144050111280365750) (lf 92918464454791) (lf 92918464454791)) (node (lf 31339370061863) (lf 13825761358) (lf 31339370061863) (lf 31339370061863)) (node (lf 4362559533) (lf 9371873825534146887724) (lf 4362559533) (lf 4362559533)) (node (lf 14564368585) (lf 1004417077924724784) (lf 14564368585) (lf 14564368585))) (node (node (lf 87420906365067) (lf 3260685) (lf 87420906365067) (lf 87420906365067)) (node (lf 95119232770189) (lf 756688302966538264) (lf 95119232770189) (lf 95119232770189)) (node (lf 97926681115941660810297348) (lf 927851479636181056) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1843409) (lf 8560226073697495678984) (lf 1843409) (lf 1843409))) (node (node (lf 46731190509573) (lf 3375425) (lf 46731190509573) (lf 46731190509573)) (node (lf 92484965266054652776169490) (lf 918834384642424860) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 13758980293) (lf 950336496316022792) (lf 13758980293) (lf 13758980293)) (node (lf 132506789388457) (lf 7674701299961603538964) (lf 132506789388457) (lf 132506789388457)))) (node (node (node (lf 7158066364012550996100) (lf 16175145169) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10604445840) (lf 10939924496) (lf 10604445840) (lf 10604445840)) (node (lf 9076626847213796245654) (lf 6862999535715749363752) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1744981) (lf 1004399484933111844) (lf 1744981) (lf 1744981))) (node (node (lf 7379454313395251101828) (lf 9372081034555501134010) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 97318121824421) (lf 774698303697944592) (lf 97318121824421) (lf 97318121824421)) (node (lf 8389042205) (lf 12080119860) (lf 8389042205) (lf 8389042205)) (node (lf 1810643) (lf 1044951124375568440) (lf 1810643) (lf 1810643))) (node (node (lf 44531361898509) (lf 3473689) (lf 44531361898509) (lf 44531361898509)) (node (lf 7449600049) (lf 837753097870065688) (lf 7449600049) (lf 7449600049)) (node (lf 13893181639) (lf 1144027563506122816) (lf 13893181639) (lf 13893181639)) (node (lf 1990891) (lf 8781388846397831544844) (lf 1990891) (lf 1990891))) (node (node (lf 7822230218758660702340) (lf 3457357) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8929061900174174208146) (lf 138546787123228) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 100949364644899552838074382) (lf 950367282642059272) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040943819) (lf 8781442902787499622436) (lf 16040943819) (lf 16040943819)))) (node (node (node (lf 10000375941) (lf 16846315699) (lf 10000375941) (lf 10000375941)) (node (lf 88255274378863047984037892) (lf 1134999473396146216) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11511056563710617616408) (lf 7527172394363048755240) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 729111) (lf 950356289538883622) (lf 729111) (lf 729111))) (node (node (lf 13624500363) (lf 17114816703) (lf 13624500363) (lf 13624500363)) (node (lf 101716705222793) (lf 8264898028930557345808) (lf 101716705222793) (lf 101716705222793)) (node (lf 8523358271) (lf 1135007169977516086) (lf 8523358271) (lf 8523358271)) (node (lf 8389402717) (lf 1098994321514725456) (lf 8389402717) (lf 8389402717))) (node (node (lf 114908697059469) (lf 3260709) (lf 114908697059469) (lf 114908697059469)) (node (lf 1450033) (lf 774706000279355420) (lf 1450033) (lf 1450033)) (node (lf 114912455614661) (lf 116561655005256) (lf 114912455614661) (lf 114912455614661)) (node (lf 2007269) (lf 8781442889593360089100) (lf 2007269) (lf 2007269))) (node (node (lf 12282159239) (lf 3391835) (lf 12282159239) (lf 12282159239)) (node (lf 3557072917) (lf 1008919572671741980) (lf 3557072917) (lf 3557072917)) (node (lf 44535523155985) (lf 950357387305697292) (lf 44535523155985) (lf 44535523155985)) (node (lf 16980418765) (lf 6789194546121779052586) (lf 16980418765) (lf 16980418765)))) (node (node (node (lf 11208351879) (lf 134705544077493) (lf 11208351879) (lf 11208351879)) (node (lf 3691323431) (lf 12482723875) (lf 3691323431) (lf 3691323431)) (node (lf 3959840795) (lf 9371765739143089799212) (lf 3959840795) (lf 3959840795)) (node (lf 1728663) (lf 950357389318963242) (lf 1728663) (lf 1728663))) (node (node (lf 112709673787525) (lf 3219847) (lf 112709673787525) (lf 112709673787525)) (node (lf 1053936882281627786) (lf 1080943082922835984) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 139650796044470) (lf 7600959380553625829434) (lf 139650796044470) (lf 139650796044470)) (node (lf 778319) (lf 7674593206973476683784) (lf 778319) (lf 778319))) (node (node (lf 7674638247921714299016) (lf 3277107) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 35737416572945) (lf 810742494416699420) (lf 35737416572945) (lf 35737416572945)) (node (lf 15772262603) (lf 123159127523406) (lf 15772262603) (lf 15772262603)) (node (lf 16040911047) (lf 9002803819577788989454) (lf 16040911047) (lf 16040911047))) (node (node (lf 12416393353) (lf 3211625) (lf 12416393353) (lf 12416393353)) (node (lf 1098979476296319124) (lf 774706001621647390) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 62128917192721) (lf 1004399483456716814) (lf 62128917192721) (lf 62128917192721)) (node (lf 140203907735787) (lf 7674728336952530599984) (lf 140203907735787) (lf 140203907735787))))) (node (node (node (node (lf 1204357) (lf 1657386792259289136) (lf 1204357) (lf 1204357)) (node (lf 10551960982613777367054) (lf 3375485) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 135802505339063) (lf 113260301500446) (lf 135802505339063) (lf 135802505339063)) (node (lf 132506252353681) (lf 950363984912433172) (lf 132506252353681) (lf 132506252353681))) (node (node (lf 110512261111943) (lf 8523833459) (lf 110512261111943) (lf 110512261111943)) (node (lf 57728185999399) (lf 15033720928) (lf 57728185999399) (lf 57728185999399)) (node (lf 3959857181) (lf 9372026947921477763116) (lf 3959857181) (lf 3959857181)) (node (lf 14564270233) (lf 1071979318672736304) (lf 14564270233) (lf 14564270233))) (node (node (lf 113810124972175) (lf 3408145) (lf 113810124972175) (lf 113810124972175)) (node (lf 11879686309) (lf 10200776728) (lf 11879686309) (lf 11879686309)) (node (lf 112713432342661) (lf 13422362688) (lf 112713432342661) (lf 112713432342661)) (node (lf 942183) (lf 6493893502061884063756) (lf 942183) (lf 942183))) (node (node (lf 83418980840616371454885892) (lf 3506497) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 102816619602099) (lf 954865381221548060) (lf 102816619602099) (lf 102816619602099)) (node (lf 14832771277) (lf 950340894362599432) (lf 14832771277) (lf 14832771277)) (node (lf 1080992019110461608) (lf 6789149506826970382372) (lf 1080992019110461608) (lf 1080992019110461608)))) (node (node (node (lf 2483101701) (lf 16174948529) (lf 2483101701) (lf 2483101701)) (node (lf 15033630864) (lf 94568939094044) (lf 15033630864) (lf 15033630864)) (node (lf 35737953558581) (lf 837761893963087912) (lf 35737953558581) (lf 35737953558581)) (node (lf 102762974726248130400632852) (lf 950363985986175012) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 1138699) (lf 2072827) (lf 1138699) (lf 1138699)) (node (lf 101716705222823) (lf 1080943082922541072) (lf 101716705222823) (lf 101716705222823)) (node (lf 11658900736126495391772) (lf 7822347327737772490804) (lf 11658900736126495391772) (lf 11658900736126495391772)) (node (lf 2056415) (lf 1098994319904112696) (lf 2056415) (lf 2056415))) (node (node (lf 26939175837705) (lf 3440925) (lf 26939175837705) (lf 26939175837705)) (node (lf 7449436199) (lf 927825091357048856) (lf 7449436199) (lf 7449436199)) (node (lf 13893165191) (lf 1080987063388209216) (lf 13893165191) (lf 13893165191)) (node (lf 1990819) (lf 6789167508031340363788) (lf 1990819) (lf 1990819))) (node (node (lf 2080579607) (lf 3457359) (lf 2080579607) (lf 2080579607)) (node (lf 31339638579237) (lf 954873077803057180) (lf 31339638579237) (lf 31339638579237)) (node (lf 113813078204559) (lf 1044951121154342920) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980517099) (lf 9002839860469435924516) (lf 16980517099) (lf 16980517099)))) (node (node (node (lf 13221666949) (lf 68727329300565) (lf 13221666949) (lf 13221666949)) (node (lf 95119098552453) (lf 11543273516) (lf 95119098552453) (lf 95119098552453)) (node (lf 101717107974297) (lf 112161460944936) (lf 101717107974297) (lf 101717107974297)) (node (lf 778263) (lf 1004403883113906214) (lf 778263) (lf 778263))) (node (node (lf 42333143965709) (lf 9408965512754617893054) (lf 42333143965709) (lf 42333143965709)) (node (lf 6789194545579406164104) (lf 7379472327789397770256) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 4228341791) (lf 113261912113206) (lf 4228341791) (lf 4228341791)) (node (lf 6241820701) (lf 6493884492663606050824) (lf 6241820701) (lf 6241820701))) (node (node (lf 11879456911) (lf 3211559) (lf 11879456911) (lf 11879456911)) (node (lf 4362477609) (lf 10603446300) (lf 4362477609) (lf 4362477609)) (node (lf 128107668906181) (lf 138551887888456) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443547813) (lf 7674728317161321299980) (lf 16443547813) (lf 16443547813))) (node (node (lf 10330428896601853558792) (lf 3408225) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 101716973740197) (lf 14227767324) (lf 101716973740197) (lf 101716973740197)) (node (lf 62128917192783) (lf 1004407179904008204) (lf 62128917192783) (lf 62128917192783)) (node (lf 1135039063198040268) (lf 8560081977201117233194) (lf 1135039063198040268) (lf 1135039063198040268)))) (node (node (node (lf 7305658333200028598407) (lf 1103514964915290292) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 127004935774343) (lf 113260637044800) (lf 127004935774343) (lf 127004935774343)) (node (lf 138001528610995) (lf 102266124582956) (lf 138001528610995) (lf 138001528610995)) (node (lf 2023623) (lf 950367284923760682) (lf 2023623) (lf 2023623))) (node (node (lf 918813498284261508) (lf 3293443) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 26941055131685) (lf 9298059812248247402512) (lf 26941055131685) (lf 26941055131685)) (node (lf 4362592313) (lf 109963645616186) (lf 4362592313) (lf 4362592313)) (node (lf 1827023) (lf 7674611221371986198536) (lf 1827023) (lf 1827023))) (node (node (lf 10134659219) (lf 3506487) (lf 10134659219) (lf 10134659219)) (node (lf 91882494649641645356941328) (lf 918828887084204060) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 15772246155) (lf 131955623329876) (lf 15772246155) (lf 15772246155)) (node (lf 9076870068535266164902) (lf 6789140490831622602772) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3959660571) (lf 3285391) (lf 3959660571) (lf 3959660571)) (node (lf 34638441930803) (lf 819741997895434270) (lf 34638441930803) (lf 34638441930803)) (node (lf 114912858316945) (lf 950363984509779982) (lf 114912858316945) (lf 114912858316945)) (node (lf 140203907735759) (lf 7674701319752812838968) (lf 140203907735759) (lf 140203907735759))))) (node (node (node (node (lf 1204359) (lf 16175194289) (lf 1204359) (lf 1204359)) (node (lf 12819095695) (lf 3359103) (lf 12819095695) (lf 12819095695)) (node (lf 105015642841239) (lf 131951999451166) (lf 105015642841239) (lf 105015642841239)) (node (lf 8855446076609906966672) (lf 1044951121959649300) (lf 8855446076609906966672) (lf 8855446076609906966672))) (node (node (lf 110511187370117) (lf 16980599027) (lf 110511187370117) (lf 110511187370117)) (node (lf 57727649128485) (lf 16912449571) (lf 57727649128485) (lf 57727649128485)) (node (lf 8389091357) (lf 100067638165556) (lf 8389091357) (lf 8389091357)) (node (lf 761883) (lf 950373882530496562) (lf 761883) (lf 761883))) (node (node (lf 7600770206283894702214) (lf 3178773) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3288686631) (lf 7822176175558769311768) (lf 3288686631) (lf 3288686631)) (node (lf 117111747289221) (lf 1080976068271767616) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925349) (lf 8781289767206029213708) (lf 1925349) (lf 1925349))) (node (node (lf 117110136283283) (lf 3195205) (lf 117110136283283) (lf 117110136283283)) (node (lf 133603213615283) (lf 1135009369000722460) (lf 133603213615283) (lf 133603213615283)) (node (lf 14832738445) (lf 1004393985495842824) (lf 14832738445) (lf 14832738445)) (node (lf 1925227) (lf 7010528450110397169700) (lf 1925227) (lf 1925227)))) (node (node (node (lf 4630618117) (lf 16174948529) (lf 4630618117) (lf 4630618117)) (node (lf 417827) (lf 548892) (lf 417827) (lf 417827)) (node (lf 35737953558553) (lf 918826688061112360) (lf 35737953558553) (lf 35737953558553)) (node (lf 134704470204565) (lf 950373881590972452) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 9597722763) (lf 2089087) (lf 9597722763) (lf 9597722763)) (node (lf 128105521160359) (lf 6715326490739862650896) (lf 128105521160359) (lf 128105521160359)) (node (lf 35738356244535) (lf 131953475846196) (lf 35738356244535) (lf 35738356244535)) (node (lf 1728667) (lf 1044957721847988286) (lf 1728667) (lf 1728667))) (node (node (lf 10035244958226898321416) (lf 3408159) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 4228177935) (lf 109961363914776) (lf 4228177935) (lf 4228177935)) (node (lf 57729796874309) (lf 1135039055815114816) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258149) (lf 8560054939110678544396) (lf 7047258149) (lf 7047258149))) (node (node (lf 10268893331) (lf 3391829) (lf 10268893331) (lf 10268893331)) (node (lf 7852171315) (lf 1144024264971190300) (lf 7852171315) (lf 7852171315)) (node (lf 8191291231262545068174) (lf 1004380791624548364) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16980467885) (lf 7010555472807673069606) (lf 16980467885) (lf 16980467885)))) (node (node (node (lf 1006706695) (lf 112434676543674628493180980) (lf 1006706695) (lf 1006706695)) (node (lf 99517413499013) (lf 12080930868) (lf 99517413499013) (lf 99517413499013)) (node (lf 101717040857256) (lf 131952670539816) (lf 101717040857256) (lf 101717040857256)) (node (lf 103367511432038938879508502) (lf 950373881725190182) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 81000833945388945089052676) (lf 16980517089) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8560118009301034123400) (lf 94567664025616) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8523341879) (lf 138550679928886) (lf 8523341879) (lf 8523341879)) (node (lf 15101305045) (lf 7674485120582419595272) (lf 15101305045) (lf 15101305045))) (node (node (lf 97316510998665) (lf 3260715) (lf 97316510998665) (lf 97316510998665)) (node (lf 7583834161) (lf 819747494782369820) (lf 7583834161) (lf 7583834161)) (node (lf 7969930299079227113608) (lf 131955086458956) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7047274535) (lf 7674593210272011567118) (lf 7047274535) (lf 7047274535))) (node (node (lf 10330573028832560971784) (lf 3514795) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 134702322573477) (lf 16107044892) (lf 134702322573477) (lf 134702322573477)) (node (lf 62127843418185) (lf 1071972719187050508) (lf 62127843418185) (lf 62127843418185)) (node (lf 1135039062795190444) (lf 9002947950159027896362) (lf 1135039062795190444) (lf 1135039062795190444)))) (node (node (node (lf 40133852274697) (lf 8523800691) (lf 40133852274697) (lf 40133852274697)) (node (lf 1035920284480454790) (lf 548928) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 138001260109995) (lf 7822320301741961707564) (lf 138001260109995) (lf 138001260109995)) (node (lf 1777753) (lf 1098994318964588586) (lf 1777753) (lf 1777753))) (node (node (lf 918828891648401540) (lf 3547567) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3020251149) (lf 113259361976336) (lf 3020251149) (lf 3020251149)) (node (lf 1441187619047669808) (lf 113262180548666) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 12986944728738600517712) (lf 8560081958509419560968) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 12013756563) (lf 3277113) (lf 12013756563) (lf 12013756563)) (node (lf 132503030800529) (lf 11543085084) (lf 132503030800529) (lf 132503030800529)) (node (lf 42336231399437) (lf 9372081013107238862932) (lf 42336231399437) (lf 42336231399437)) (node (lf 108807456308923179341512744) (lf 6494019607249497178132) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10671579275) (lf 3482023) (lf 10671579275) (lf 10671579275)) (node (lf 93694038668630720082395158) (lf 9371783745845017919518) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 132506252353743) (lf 1044951121556996110) (lf 132506252353743) (lf 132506252353743)) (node (lf 1080995317913796814) (lf 8560172060188781084734) (lf 1080995317913796814) (lf 1080995317913796814))))) (node (node (node (node (lf 1335435) (lf 16175194321) (lf 1335435) (lf 1335435)) (node (lf 10671562897) (lf 3473791) (lf 10671562897) (lf 10671562897)) (node (lf 105015642742935) (lf 6862963506918730334248) (lf 105015642742935) (lf 105015642742935)) (node (lf 1745107) (lf 1004393987374891044) (lf 1745107) (lf 1745107))) (node (node (lf 110512261177481) (lf 17114816747) (lf 110512261177481) (lf 110512261177481)) (node (lf 31339370061833) (lf 17046986878) (lf 31339370061833) (lf 31339370061833)) (node (lf 4362444829) (lf 9297996781644673400884) (lf 4362444829) (lf 4362444829)) (node (lf 614427) (lf 1004407182856798264) (lf 614427) (lf 614427))) (node (node (lf 927828394254614662) (lf 3293461) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 4228259879) (lf 810731500105793560) (lf 4228259879) (lf 4228259879)) (node (lf 8412670170696942895236) (lf 1008919572671742016) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925351) (lf 6493992581253686394892) (lf 1925351) (lf 1925351))) (node (node (lf 117110136283269) (lf 3342661) (lf 117110136283269) (lf 117110136283269)) (node (lf 133603213598867) (lf 116553870213148) (lf 133603213598867) (lf 133603213598867)) (node (lf 100949364644900102929465414) (lf 950360685572194312) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2056427) (lf 6789194542823244169252) (lf 2056427) (lf 2056427)))) (node (node (node (lf 9463472261) (lf 16846332147) (lf 9463472261) (lf 9463472261)) (node (lf 1466531) (lf 10603749406) (lf 1466531) (lf 1466531)) (node (lf 31339638497305) (lf 1080956277062369320) (lf 31339638497305) (lf 31339638497305)) (node (lf 9002984002601856041108) (lf 1071972720797663268) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 10403045515) (lf 14093884494345342271550) (lf 10403045515) (lf 10403045515)) (node (lf 128104984289445) (lf 9371657637358869921808) (lf 128104984289445) (lf 128104984289445)) (node (lf 4362592311) (lf 102266795671606) (lf 4362592311) (lf 4362592311)) (node (lf 9224371956932425629850) (lf 1044951125180874820) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 10035389090457605734408) (lf 3522847) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 11142112670088564097038) (lf 123155503644696) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 99135754527527676485877828) (lf 7822338331533634011208) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1908965) (lf 7010555458514021908492) (lf 1908965) (lf 1908965))) (node (node (lf 10671546515) (lf 3359063) (lf 10671546515) (lf 10671546515)) (node (lf 3825639445) (lf 1080976068271767580) (lf 3825639445) (lf 3825639445)) (node (lf 1712209) (lf 950350790235832332) (lf 1712209) (lf 1712209)) (node (lf 16175112365) (lf 7674674288259443916838) (lf 16175112365) (lf 16175112365)))) (node (node (node (lf 10134560903) (lf 134706483601589) (lf 10134560903) (lf 10134560903)) (node (lf 8412490009117514285188) (lf 12215148598) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1531963) (lf 810742495222071340) (lf 1531963) (lf 1531963)) (node (lf 2023641) (lf 1071972720931880998) (lf 2023641) (lf 2023641))) (node (node (lf 95117487743115) (lf 17047617760) (lf 95117487743115) (lf 95117487743115)) (node (lf 102815948431499) (lf 9371765723749927010320) (lf 102815948431499) (lf 102815948431499)) (node (lf 140200551866551) (lf 1008908577555349562) (lf 140200551866551) (lf 140200551866551)) (node (lf 16980353237) (lf 7674584199774221926408) (lf 16980353237) (lf 16980353237))) (node (node (lf 114910844559501) (lf 3211569) (lf 114910844559501) (lf 114910844559501)) (node (lf 62125695672361) (lf 927833887449874460) (lf 62125695672361) (lf 62125695672361)) (node (lf 8560262142083443753096) (lf 9372081008709192351820) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577798375) (lf 7010555459613533536270) (lf 16577798375) (lf 16577798375))) (node (node (lf 10268876937) (lf 3228003) (lf 10268876937) (lf 10268876937)) (node (lf 134702591025301) (lf 17046683676) (lf 134702591025301) (lf 134702591025301)) (node (lf 62127843418129) (lf 1004392886386851854) (lf 62127843418129) (lf 62127843418129)) (node (lf 7584211023) (lf 8560118009296671146032) (lf 7584211023) (lf 7584211023)))) (node (node (node (lf 79791760605864921497911300) (lf 16577880247) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786663461) (lf 927851487487967304) (lf 26940786663461) (lf 26940786663461)) (node (lf 1126004372998013082) (lf 112161729380396) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6510288969) (lf 950363986791481392) (lf 6510288969) (lf 6510288969))) (node (node (lf 5301739535) (lf 3326217) (lf 5301739535) (lf 5301739535)) (node (lf 3020201997) (lf 131951059927056) (lf 3020201997) (lf 3020201997)) (node (lf 1663171) (lf 131953878499386) (lf 1663171) (lf 1663171)) (node (lf 1585320401457315920) (lf 7674701293364533772296) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 29139004497941) (lf 3244349) (lf 29139004497941) (lf 29139004497941)) (node (lf 131953275011216) (lf 954862082686615580) (lf 131953275011216) (lf 131953275011216)) (node (lf 12248998395249496195084) (lf 138554572243056) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 132506789404873) (lf 8560081965106489327636) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 837756402512576650) (lf 3195253) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 93696104730989123407757334) (lf 1080950779504230430) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 132505178579145) (lf 950349691261059092) (lf 132505178579145) (lf 132505178579145)) (lf 1974385))))))
set_option maxRecDepth 524288 in
private def p38028 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c2c3a7830f105a22cc84640d79dce0c3c4cc80d71e0e0afc414837a81af0c3c06b88a90e96423a06bc30f20fa3bec39a90891db20a3c3ab89030ef214d44be8859140a23c448f8a0311da266c50088e912fe24143ba90951df2212c06b8eed212713ec02887510a393bb63ff874b1dda1f4a06bd0891db215cc06b8f0109f200ec28440d78ae60c3c83e8efb07e63bfc8448ed9047236ac6d684fb00a21d4428f86dd0c7a1a1434485950b0e424c76988470066080c35f818f000e035c10981210459428646688de92fb189c3148f01123313ec02887510a3d240e187907d0e6a425477c90891db208e44f388e7120624644be89ff10b2214c313862910723c0427d80510ea2424c290509d88d61fea849c57307da16547698203212612bc259845f05ee0ea4777801d0f460ba2849c20300663bec21b818b105a001c06b89e982420dfa4cccee70466422476c830f133209f415f8f070e6a1d5c4f486270c523c0427d80510ea2147c29a877913ca23944a6855f00b63b5c416909093d33b9c4cc82bf1e0e1d5c187907d1df61cd413e90951df2212c8448ed9047236ac8498f0109f601443a8826313d21dd43bc87ff0a6a147c28e86dd0c7a197432f8685213a11144ba88e713fe216484fc8a911c142763ff84fb1df636b427788e111be3bfc4668f090ede161c5c885b507261f7c66749e98e6a08cc4f289e713d2239447388ed129a24644ff89770abe216422280012139424e4cc82bf1e0e1d5c187907d1df61cd413e823321123b6401d90930ffe1dd44f289e713d2239447388ed129a24644ff89770abe2164222909d800a128c0c75093a1123b6401d8999057e3c1c187827d04664274472894d0abe016c8494eed8f3a1e8c776509d89f21cd44ca89fd0a1221642b988a90fa926668448ed9061e41f477d90771e0213e439c803b0c5242747838757051e266442c88a9213e2534472899513ca14243ba85730ffe1f5284fcefb051e08cc2af805b1dae053c1bc509991e2247a4ccc28f0eae27fc47389e70eea1ffc1bd47d7a1123b6476982030e963c04314873910960c3c11c8dab115220b484c87d71dde15cc05982f71331427618790771e02422476c86290e8a425477c823904ba097c0248ed3040620a40068739109636ac84c8eef01660bdc4cc85730fa61e741978f08a137282c4a950998f461f4417488b5071e19045c450978f461f4a84ac23321123b64187907d1df605ac41d83f10716258447289fd212a41dc78087390c52215284ac30f20fa3bec1f882331076422476c816b0716258c473894f12c223944f2827d057e3c1c39a87570abe1dd402d87ff21273b5c848c14f06fd42261878239009a1d2c12f8263054e0afc1d583d507c23b9c7838ef91e161cd484488a9211f20b4846c7d121171e743d18f09065e3bba844c83b046e0c3c83e8efb04fa0a9c15f8ee71e0e0fc442989fd11ca25344b0855f000a0e2a843c277210b005417350838d1e1572840c217044d24264e58908933300dc27c83d507ae3b6478582030c52036c2848905140e266283fc841074d41f615d823920ee3c0483e800d005201240268ed31db21d2c12e83ab079e0f7477c8f0b046e05ac41d86290406063c48b88e512c20e3422f846505c63bba83ec2bb20f708e483cc74b04bd41de11c80510ea2097a83aca07128941ce3a783cb1e1541c61e08f0aa0df0cb476b506d91d2277c389506b9dae3c24834c0c120cf1ea417350658eaa1dd23eac7d50e2e1f5a831c90d023b286449a411b8236005408e50619dbe0f1c76c505f95b62c8403b8caa9e0b13e401e85090a0a3c1429b86291db13c1678585371e094176612877318f5416e16b82cf0e8a1e3282cc73f0f19415e06386bea0ab21043a08868a0a703043d182ea9e073b9c77a83171ddd3bb6776832f1e1214dc7814eed9dde14dc77647958f2a1c543c95051906e0e02827c6ed0c3e1a1433a4ee1851609fc770504d8dda17ac2b285b6a03f1bbc80f454f81760c0c07645498a9e152433a504b8f521fda6e6cdcd1b9e19d2824c46b07521c9c1755047847e11ac1d3872705c941163d582e6a0871204820c8a511461cc281fd013043a40f60fb8026a07714a4295827a8abf1d5c13445598abe19742ac503989f618dc3a68520a06f1e9c3d286bea06b1a3c0f45033939e1df650989b68ef71df4384877aa06307dc064492f8d9e18b410289b9141224ba817c6c9040a1be44968a13139d40b62b1857ca05715b42de49b1847208ec16a48c38de219d446186be91eb23d44d85029919a4082813c68b0be2149c80e90210aba15ac3ae878b0fe94096229819d03d1193e32a864f1175408e37785270aca17a42db50218dda17c480fc5270b75407629386ed0be216da80dcee31de20a3c77b47fb8f520baa3fcc7fb0e3e1fe280cc9351432248280bc8bb202b24f44eb8a2088f71eb435f447988f61af423c5013837e07d410e4c6d8e821e325c8c7b50f8e1cc25b9cc6d1722121c5b94c6d8912127c636501186da177c067813aa0171bac0f6900aa01f1edc3e48730a01b296c52b8730a017130480250098dca19e436186faa00f40248038cc50866329a804cb33164610bc5905007887a10dc64b5005836a082a801c6c50bba15f205ec0b9017a1afa800c72b0e2e01341314fff82e60e927fec231048d) (ReplayFast.packedGroup 6 0xaa4773896111ca0fbc06b8ef504720c841918ed71e1203043d482e7060e093476990bf21523b6285fc91702d6080c01990bd8316072c22c421b8436045285dc2ed01ae3bd411c82fd05e23b4c77790b18176259a4ffc9ff141a279a857c6270c523c04610c4fb140b165429049e389f21ce4314850891e7164c2c386be895f035c77a8239095e0bb43a5825f00920bf476944af8e96278c7858c211df608e4479883b1df20f3c25748f3a15e013476c89e31e160144780862900923b4c1018029001a308477d83ef140a095c1e78ef9046e05ac0c7891711ca25841c6846511e63bba502c239095f12bc12e49299416258247bc8f71251139e46684e690af215c0c79099140942be11c874b095e097a846d0af12c1308e0f0845c88ab078422a4c2193c63c2c61087391e0212bc83b4c2187de035c77a8c2121763c1c4128dab01ae3bd41f789e31e1630840268ed900a23c0431490bb1e0e42c47698203211a22a43a58c23050e42e47734c23809a0144611825716a9308e61187d50dba190285dc2a11856095c61250b98ec61e3a846d08d184312bc61050b789f61482846d0b11da6035c77a84f513c63c2c1f78051009a3c0476c82030c524232257c309095d42d60368674a11b423425950b3933627bc50150b18092308418384aea15f282c4bd4c2181ae3bd427a823904be1d1478382a1184142b6033827692bf28344af50ab81ae3bd411c8323064242467848ed701821fea4f1c4af0612278a838c7631e0d278e257874f07de035c77a823904ba097c1f083dd07ae00340248ed91df63be4769820309ea08dc47984ab12f6239484889611dce0fc448148f38472117c17144af9dde035c77a8f03063612bc0338ed6895f3bbc06b8ef504723c0c18e82770ed23c221f7c23907560fbc22f84af20e21d2c130800f13c63c2c83f830911e63be24f1c3ab095e278a838c4af07561f5a479c4651ddd12be25783ef08be0eac06b8ef5047241c40b98ed907960efc7858efb10820aa447983a2a0e30fbc22f83ab01ae3bd411c907f07423c2c1e08efb055223ca823ca0b12990fbe1d583ef01ae08e43a5825d04c20c24007804d1db20f2c1da8f0b1df2210477683a4a003426c16e4b6d847201443a8826093c7035c77a823907820edc1e58efb1df23b6402682610e323ffc20288f388062db477f46358eba1e3a319c71311e6278a1f7c3ef095f3be41d583ad1df60ed41db8ed91e1642a42578eff0756035c77a8dab1b5a0eb41da8efb1db20aa41618451081a103c0268ee706460c847848ed7035618cc31b86750ab213f403485b30ece14ca257c0d71dea0c7c77382a9075a3bea1f7c3ab01ae3bd411c84af1db201340b983ef2002098c38c8fff1dda0b9c82380c11dfe0c9476b43ef8c6a41c41f78efaa153078422c50a78ffe429646687f4a0e312bc76c83ab047242947ff884120e1429631a80d71dd9428e3e790958f3e1e8435f507d8f3a1fd2776ceef1dea3c0c18c84151dfd18d62578ed902e601341d582390c6a41fc83e83a08c6b094406b8ef508d611dc23a82df05c23bfc31a88411e160f047768efa8c6b05cc02683ab04723ffc31a907d9e160f0477d8451034118d611c8fff1dfe05cc0268dab1b5a41f484784ff0d7e18d40d4508f8e62009c1388731004e2214844c1c7085141f606b8ef51ddb0aa45b6c31f1dcd12be1d580d71dea12bc7778b6d060e3b4c1df820307963bec78582a91dce3bb4839c46b20d70c7c77f4eed9082035c77a82390746100c77f84f117192db683983ab0472098c006800f16da0e9c39382e896db08e41d582631dda012476980d71dea11ac77f820309e22db2776c0491da6035c17e8ef492fb08e43a7884104c6003c1d248e9915221aa257c4af077e3bea257c2db07df035c1548f0281af0c3c83e8efb21123b641df830f0472035c15390871dde0fbc77f84af04be002c13984151df2119418780d7210e3bbc15383ef1dfe08e4257825f001609dc3b48f090f3609cc20a8ef900923b4c05983ed212a422476c890312ca23a417b895505b90fbe06b9095054e41ac84783ee895f422476c874f1e160c3c06b82a720ee1d142ac897d0e661c548438eef212a3c0401d84f9047209d413b805500ce3b5c05a8eed08c63bfc20a8ef902d620ec0048855095e238a776c3ed21123b643a78f0b061e035c15390770e8a15644be8733212a41ac1f78eff082a3bb2843c2a70472424412f87150e2e421a84ac2a720d60c3c11c8235046e3bbc77c909104be1c5438b8275071e0b92848c00b001a09dc38f82e6a11f0a9c187823908be118c77782e505c61c5c006825ea0d70c3c3ebc2390e9609721f7c30f01ae0a9c11c83ef001a005412f871504ed0fbe18780d7054e08e41f7804920f112be50589fc87df0c3c06b82a704720fbc1f6874b04be002c13943ef9da6422476c830f01ae0a9c83b8f0107de3c2c314873920fa3bec83584ef04061f5c257908d92fe23a45008858a0d73b6478586290e723bb677c883b1206258447289fd10a90fbe06b82a721123b64187907d1df608e43a7825f04ba003402483d71da63be4101816b08c20fbc277838712c223944bd84ab05ee266677789678f460b9a48fc3371dfd240e0b58386866f0cac19b8eee91db23b44b3433786720cdc83548f1a12241ba06bcee701ae)) (q (ReplayFast.packedGroup 6 0x1cf431390c08a43035c76f803904621cec857440984061d647694407866e3b9a1d1c2851dcd0e866d58dad0c4e18a47808749217d0c0e195818d9dce0abc139417581ae3b7c0ba823f06060e8c4208f0b074205cc76c83cd10aa08c439d80390496251c4f7891d02d242ec22c820303963b4c290818c8607101477384031dfe05d411f83031e16253483f430388063bfc204840710aa05d486680d71dbe0f242af8f0706062dec25c8b7c86070b2406b8edf079230a464c8c5f08c63bbc1818ed30406308c76c4c298592035c76f83c9109636ac6d6848910661e5422e85490d1e0784780863f1db218a464d4c279852309c2448b548abf035c76f84051dce100c77f83ed10aa05d4866823f050a432c2af83a7129b007419583391dde1fec784455f8e4e035c76f82311282282c4a690d91e0e0a142af805b06563b5c8638eeea1b31c8438c82c921b542f61958eeea17721540ba823f01ae3b7c11883a3074221040b481731e163b6439d8039079a42be125894713de247485e485581ae3b7c11f8793219905d6866823f01ae3b7c0ba879385fe0bd48578ed282eb433411f885502ea1e4c1d48403080a3bfc773832b215f3bbc181908b81760b8a3c9c01d001e1d660ad831101d914863148f010e92003c857417590aa035c76f823107a63c2c39d83ab07a23b6401c824b1292272c4ce894713de24744a28a07120a433411f8dab1b5a3b4c10190bb0f263b9c3ac82851e0e20a484583a9001e00940b48175031e189c3148f010a421d0c28f85490ebe1cc2290c71721c215cc290508b81ae3b7c1e98f0b0e760f4476c80391b5636b420384090f2a14d42a490d88f2708fc20283a9002e09ca3acced321760f4476c820310aa035c76f823107a63c2c39d83ab0072092c4a28a07120a2504505894d219a08fc6d6908b21ce43a43a987570eb23c1c784882920960bac2b680c10b6e149c3c950e9847e035c76f823105d6007406083a91dae0fb402d8268a1cf3b4c77780b301aa0484777832f1e12439640b8380a1c71ffc1c050e181b602cc3d18eeea1770f4476c820310aa035c76f823107a63c2c39d83ab0072092c4a389ef123a250c50689e7219a08fc13e82c9055e11347838ee707521d5c007802502d2063c31386291e0242ec38b90e10a3d42ee3148f010c4e1d5c10180d71dbe08c439d8039049625145038905128628344f390bb01b615cc28d90e18a6a1de285dc0af016642ea42ad0cd07560f4476c83d310aa3c2a86fc52b004d280e06a81210701215641c87270e32035c76f82310e7600e4125894713de280c4a28a07120a214c42a88a90c523c0441687cf0fa215cc2ca83051da63bbc10180b301b54376390871921b720a43c750d99e02435e27c86290a0d433677a909d219a101411f90d704f61da4784831d1dde11ac1938efea1af019c76b831b1dde11ac1928efea19b427420290cd1de9435611f871f0e4e09ec00b83a8a1a73c241998efea19f08fc86750d18406430a866c23f219a433e00a801d04f61c841d450cd847e433413d801700ce0ea476b8727063642ea866c71f0ed20bac784831d1ddd427677a823f1dce0c847818323063e3b5c7848eff01824272502c74701ae3b7c014803d007200d47808ed91da613ec31b8a04a19708c439d83c90489431e06082eaa18702c409280d4a1833c0485fc8f30a4142ee1758eeea0731a1c33a4acd809e18dc0d449618ec608ec06b8edf0462092c12187330e761cf413e8f0b1e02210427d88e58e621ecc3c744af80da09e21fac04f20710fbe1d5823b01ae3b7c83083b307923be4785840510823ffa06bc3f51dde035c85f8eed1df2119486180d707ea42fc7768ef9159a3bbc1f684af05523bec11a827d07de42ec388838911ca258285dd0c307ea42fc1f684af21822b341548efb1dde08d485d827d07de0c4c76980b305ba254c472c8e512e61112861c0d71dea12bc56682a909ea3bea860cacd2186431c8608efea17f2b341fa8eef01ae3bd411c90bea18f0fd477780d706323bd2861d0c301ae3bd42578acd05523bec27a83f51dde3be423290c6a1931e743e850c7895e09541298acd07ea3bbc85d80d71dea08e418e831b1e123b5c3b4806718d2292482190c583fa07ec01350c381ae3bd42578acd05523bec27a90bb07de317a860c3f51dde035c77a8239082a42fe18e831b1e1242ae76b87692153019c13d4acd87ea035c78148e391c600221fac0d71dea0fd477d84f5061242ec06b8ef5215202ec0608ed302ce3b5c0928acca1530c2411c8966a0e7019c173871f04f51c060fd847c881f1d7440c90a487eb08e41fa845f0e021ea417584af05523b9c060840e92c7210478543f58e020fd477c84af05523b9c4b1840ea0d71d2c3e84963895e0aa477380d71dea08e406090730ff50fd625782a91dce1c041fa840e8e03035c77a84af05523b9c1918f08881f035c77a83211dad0fd625782a91dce103c1fa8eff07da1c02473ca0712fd1c06466821709d5103e20784af05523b9c11983ef04720e24481883b1db23c2c02683e10e9e0c24131440f895e0aa477380d71dea41ac257827d05523b9c1618f0712c6239c4a7823301ae3bd46d58dad21520fb4228840d081e157c855832106460154239847109ba3b5c78480c1023e16c42d986bf0cea1c0411450a9895e) (q (ReplayFast.packedGroup 6 0x40fc5f344e78f460b92203c175047e0acc20343379dfe0cdc0018efb01ae3b7c14d84e71e0d0cde77f8175047e0cdc777879308c6307a19bceff02ea08fc17182e5066e005438f82771dcd25368548ed68f27035c3c98ede91e320a439f876305661e3a273c0d71dbe05d40018efb047e09f41408ee70ec6308c76b84e706623bba273c2e3002a09da195c0031df6035c76f83c3078a3b641958f0a883b08fc20a8763056609d20bac175060a3bba195c23f12a905d600180d702ea3b9c195832d1dae36ac6d6832f1e121e744ce417580063bec06b8edf047e05d420e829b1e0e1d8c611894d1dae0cc477f441d80063bec06b8edf077a10740e582ed13be250c506897511e208fc614827500ce1da4501417585da0dc4273876902ea280e78483351dad139e20e81cb04fa0bb40018efb01ae3b7c1de89df128628344ba88f11282282c4a98373047e08c413d80671dae02d41988eff066a3c24273845f05ba1e5c85248f180063bec06b8edf077a0fb420a844309de3bfa41cc17504f5107611f88391dce280c0338a0511e20c1477782ed00063bec06b8edf1b5636b41de89df128a281c4bf8c2906e20dcc0ba827b082a106c20e8eff09de118c19984ad1e1222a43fb88e10b661c1433a417580ce30a450280031df6035c76f83bd13be250450589530e4209b43b48f090f360ccc77f8c9b003a05d264dc23f01ae3b7c11883a908be0b740578174985308fc13b82730ed210548694c238ec60acc8564a0580063bec11f80d71dbe09f414d907104ed280e41c8ee711e20c147778ed706620cd477f8f090ed225341b990a493bf035c76f823113bd20e61828eef065620e483749dfa196090c5028f0a933b2084466899d0fea1fe427487150b6211bc23686bf116a1f3c36c88dc933b103c41088cd05aa1fe408790e49333030c2d78981822a019433a496393de26024b0c75d0fe925560b983d920fd23c647883111da5253611f841504e9247e3cb80d71dbe08c416e8463123e3bfa478c797060a3bbc17680031df6035c76f8231006a02cc3ce8f09077a23c44a08a0b12a60b74199845f065e3bfc773891f882a4352478c2ed00063bec06b8edf0462092c121873705023c1c4b08ee69073053c840479f842e1392290c6d70c791426036827688eb08fc20a83a920921c8400a827a881303041734303840612c2001c003080a3b9c2018eff219a0c0c18290bc86570cac77f4303847e000c2028ee70806247a0c6c2c9070105d610b8114800705d4866823f031a000c23a846d1dde0c0c77f43ef801604521d0c23f07a621041d2430386620cac1818ed700ce3b9a0c6c52102ea433411f80d71dbe08c43cf88a1108e11dc44d846f074a3bbc77f83ab07a20f4c17a8ed91e1600e439d824b128a252450389cb120a26741998f09102e06341888ed307de0cac18183a10fea09bc773418d81ae3b7c785873b0fa21f543a4873f0ae63c047828f0680071484866823f01ae3b7c6d58dad000615cc47987591e023b4c39e803d07de1154204845501ae3b7c01e873d09f214841188839031a092c31389490a1221564e5899c88ab035c17f8ede8813035c76f823101b6241450389451072092a1f7c0af01663bbc1828966831b080c76c83d103c20692001c52102ea117c86680d71dbe08c400182ed060a0c4423f8eef1da600d4059818d08120b743cb879b1e12115478383ef128a281c482897f07420abc1b88ee7065a3b5c3d088390962080c76c821703c2089a41cc23f01ae3b7c1d583c912c60e923d0c8a90f9e157e38a90a48743035c76f8035219a0e845014455a19a0b2439f86348813035c76f803504622554503894507de3c1c22a83ab07a6102222ad0cd0592148411f90dd07490e861018ed907a211520c6c3051dde0c4476980b301ae3b7c01a82ed046220a440b8f071e120fbc3cd90011281000e866823f1b5636b400187a305ce031c35f882d116a1f52001c00300163bbc866823f031a0e844788ee688133c2c39d824a87430abc1bd418d902e3c24197818c800710240578eef02ea117c866823f01ae3b7c11882f507421f5441488171e0e3c2439b879b0eaa0b744aa8a07128a277c1f7800300721c4c76c883907a23ffa1f7c0d71dbe1cdc11883ee874343340ba8eef08be1e84769855f01ae3b7c2048eef05ea43343d08ed30042148411f8dab06fe053c06486a90ade1f4c38c87470e920e9478583d11db219041d0820316e11e86866815b01ed102677790cd08123b4c0ad80f08813035c76f82f502ea117c8668231006a02cc20487d51052205c7838f090e6e2152204c0d71dbe00d417a852102ea117c866823f1b5636b4454855f129a1f4c39387290f420e9435f83d107a61b7c76c8f0b074210245b8494d8a4205d422f90cd047e035c76f82310e321ccc1d283ab07a2092c76c89450812281c4bf84b08abf02cc06b8edf006a0bd41188829102e1eec3d78f071e12157c42ac79b05ba2554503894507df092c12383ef0745148600e88550a41246e3ac80f490ab0bb411f80d71dbe0bd44cc47598b12165c35f455f81ae3b7c6d58dad0e7a1cdc7808f0711e620a43e9452181ae3b7c0b98ed9007205d41cf839502ee05a4012800f003a117c86682311b5636b483084090a423c2c3a3886b1152226c258897f140e251448d824b031e) (ReplayFast.packedGroup 6 0x116c6128c65086a0d3c25f910f1fb5443644d84e103f211f411f906918ca11fc37881b9043a087c0609073184a2b5c1b3910ca21f23441bd5069910641a4800496b92d6324a886c379097e44324b5cc7112d62fa24eac34f098e13da4b5c89b03f2275423e896b071e126c630496b991625ac612510d84ce3eda4b5c6c918ca10d4261896a93ab275464550dd930e13da869c67d21b9275626e8c2513aa10d46324c9b8c3e1b7c86949d58d9212d4612896b8dd2319443d834f04ce13dc4c3898f1432275c4b589d519360ffa80dcfbb054a406a633c4bf18cd442e13383fea21317cc80f5107943e25764fb895c8a13113c28451058c3e434a834c8a109be07e483490fea02f1ba480b5103a2020f9c42f88670e6144060cf8197004d43fe37981c503f2087287ec4d1117543ee0678204a1f3159435f50d98dca1b1c44590d8884719bc297852d04ee109a210c4210ce6108a80bd017041543de35586ad08f943d610590f38e1a13da878d0f1071e010c1f150f1871e0f9c1f1886304bd281626f8a04a1df1874281862aa1db28644b549bf943226fc32b50eb90fa220439850e98d42277a31ec6890c7926464c98990a1cf287c4d7c9f7135d438603b81d49da3033c03b8ed0a1bb06040e9506f8dd6136483750db89aa401286cc8bb14921bea834d06908fd434e0ce863ca19b1ba426d89b68def19fc2f086f6a18f0e3c21350c18c461afa85fc0bd004d42f62fd85baa177222c4ef50b180ee0742845c6e910f6422a857c74504b941be445906f200942ae33f85e30df142a63ee88be93731b244dc50a7930e263c50c89d7126a275464d820aa13b1f7440645218c3e1482848c9b9035e2764105893f932624fa845c4d7117542161fd896d941225b2840c6c90d0226e40e9907193a224965048924a0df40544ef5061930e263c50c89d7126a275410586970df5157e2af8a169403214c4bf8a07140141263f785b4983f1b940f986f9139a28640d784cf183d30a66148934913f16ac3fb489d913e227439850198c46227442450018de2228427088ce9e17043c2db4f058c3e1b7431e4f038c3e18f2780c50b0c713bbe2f78eed8aca1662773c61f0c713b664eb89d4815b40640e940ab8156002c0564ed7886e13da6d6c6eb01f6083a64dc6470df531ce1ab84f698d30e3c23c4c63871e11f262fc7e70fd61cc2473c6e911cd30a650c89cc983f24d410548e78df6273450c8935142e239a496c67d0c3a24b24b8c99312e12f9e4ea89d7131d29264e68a119432285a502c38f0849280e374887b098622ea4f4c9cd2011277e374887b09b222ea4dcc6810df526de3ee88bc933b149c2ae4975942628424afc6eb097607cc1054955939e40224a9ca091371253630e86790c5e25168199008925b18bc0e9891f936e284c49148e78416195445d4839936e284c49b47a193ae24f23c9c4b504151db6509892c8ed701c409e470d926a157e50c89868a1306f44418424848f00f412344f38dba142c31d44af8ada407223bc76d0ed619d223ac7a90fe911be11d876d095d104e11d8457082619d43b6850888c71c9c3958177074d0bbe39f878e82eb1d043c740f7828a03b2001c0f7213a05d407b8003047e035c1778eff082a4354867846305d63b5c77783351e121da413a840f05b1118e033832b05b209ca22ac7a301760c2c17442ef81ee3bd417783191ddd10764af894285df05d407b8ef5047e0c9c192909082eb000c77d80d71dbe03dc77a8293047e05d477f84f3077a0be41778943141a25d418f8327064a3b9c7848ed70ed2019c13d83ed08890cae3b190a885df000c77d80d71dbe03dc77a8293077a277a0bac45f01ee3bd4235846f08da3bbc0ba831d1e1105d60018efb01ae3b7c1de80f71dea3bbc17784f50526277c4a28a0712fe12b44548943141a279c4a08a0b12a636ac6d6832b0f2e204c3d081750eb20c52195c0f71dea035c76f8eef05de08fc11882dd016a3c0c77690aa82eb000c77d80d71dbe03dc77a82930f2e1c2c38687d10e2a1cfc78390a70ee903de0018efb01ae3b7c1de80d71dbe0cac7698035083a03dc0ba823108c6117c23584551dde090c0598941128a282c5038953120a0b743cb879b1e12205c23a857313d2036223ac55f0fa5118e23a84631ddd11d607b8175047e0b8c172801d01821ea423a8ed71e120cec7734463905a03dc0ba837f029e3b5c19683351dce3c2420a90d5119a106e3b487f48663031435f432b847e0cc43c9823f02ea0cc48458eef01ee08fc195814508363c241978ee7082a019c41c441b828a05d420d432b883a0cc419589df1282282c4a980f702ea08fc6d68ed7016a0cb47738415123e0cd47848769102e09ec3fb801700da0ea42db87190b121f4a20ec0f700063bec06b8edf05020a6c773841d1e0d0cc66d68dab01ee11bc236875902ea056c07940f78662035c76f82f51dde0cc422a8ed302ea08fc85840f381e6003407b433789560cce473894486630cdc7778eff02ea0cc41998ed71e12053c20dc82106fd0cde19b8eff02ea000c77d823f01ae3b7c6d68477077a13bc62f838f18c60fcc77384d718e6101c78488cf067a1dac4a644078ed21ea4842827a866f3bfc0ba80031df608fc06b8dad066e101c16a84ef0f2631a452484631dde0b9417190d5002a003406084cf0836)))) (q (q (ReplayFast.packedGroup 6 0x1bbc85e49dd8dca42aa123c73d048d139e11d84e693b708f483949d7847a139a203c23d080d272e1448ee0920708dc48149c98d124092106c6eb04191bfe37286fe871708dc1c54389846e0e221c6c23707190e1e11b838685bb08d416e450589f21412283c4f90a0d09161188244849708c412545a18dce1682317c61d0c5d18ae30e862a8c63187431846fd8dca1bf245dc6e9117508263758208841f1bac10748bd8dd222f245cc6e91171230637488c08b4f1b9c2d345a58dce16922cfc6e70b3d168e37385a2849308c412442438462090a498c9d71261271650689c4932f28344cb4943941a250a4d3c9f7134d244e4fb891291d7282447549c1942627024d2ca131349270e50c89c292b728644ad4985930a27b24cfc985133d23f64e588fc92ef27bc4bb491d93de2472389ca0b0e25238e50588e28e27276c38949c793c21c4a4e2c9dd0e251a8e4e486a29387271435149c1938e1a8a32bc9c30cad23ae4e08656801323ac00451478eae09a611982688def1b9437b5145836a082e375820aa2871a0437cc6e50df1450623582e50e4e0b8c89fc01d074d3c0634386dd1e0122fe37488be8c731b7c31c49e38076278a195c23b0655102611e8408a15b08ec8565053847a414a83fc23f20fd25f61eb897ca07708ec81d513d8ed2412a822c23d208940ae377902a8ff708f43fd42638472098a130c23904c1146627d85188a3f13ec28f48498c4621220bcc62502f1097611c825c84bf08e412f425b8472096a13cc23b04f109ee11d827a85c708f41714277847609da13ac23b04e909ce11d82728c83187c320463b8c3e18ea31fc61f0c7d15c627f85708a3713ec28d451d89f614722dbc6ef0b6d14ce27e853285d708f417542e5847a0b92174c23d05d10b9e11e82e68b731bbc2dc45b58dde16d22ddc6ef0b7516f637785bc919f1bc44674edf81ae3b7a77cc0031df10e9e11f83a6875308fc1d443a5847e0e927ffc23f1ffd43fe26e90fea03321f480c4455847a1152611c23b1845421e1809086a0271bcc809421d8de6087289dc5290ce944e629385f50ab944de01f80a2a26b099c77251338e8221a4898c7210f1d18e630f88610c7144be37785270ce944b626b90d8a25713740e28424a21b18a474850fd8dca10e4886506f83da41ba4d4c9d7135126e637289b8990315642ab87410ec21e3a49aca19126a320237dc6e50df543d60f68c80a1e3108c46d50af8dea236a83cc6eb035e082a82ec239215d281e2af84f69133226444b8730934328244d049938f764172499c9931265108e6388423140d41763d78730940f12246374965940e25924dbc893136d11be7428fb908de19d24dbc4d10dd226da266c8930dd2133443d88baa07b1b2444981ef09a6239e47386470c8a405a7bfc1f520793c2e37985270bea3c2a64dc68919352936065858092d7224c37490fc927b039c013462d8c3a18b2211c93d12d631c421181ed184a3dfc4698c93149a13246468369142e06bc58e4f7f91ae108a526c441163924b60c0892c927b108c469893d1925285e37590f4927b108c46b896b18e207b437584c9044a0e0c50b86470c8a082c49e89d7144222fc3ee8c8c942f309446b8ad5099207b43758ad71efe293450c8935142e08342f880fd190929365268c25130e26d427b849b085a10d46308c65071e06f483c884b10ca322430e86cf0c5e05ec8789034942f1bac49a8a17041a082c07c80fd0caa321445f87d9203d3dfe646879518f641742f287071fd13d167bf82031e8944a64d08a091221449e2928542a24b26b4486507987ca0f9c0269078a1f71b4c87d512184720f92854c5030a7d323e1f28c8f07cd108e645896b18e230942118c8d06d2126c63090a9098a4482477c009139623ba890c6c903da1bac853912309ee2c7421a8c650a13137c28450a9991a126c63086c903da1bac64984c9224a448c2168435163a319489081bd071e273450c8935142e1e4c85444238846234464944238d9225ac63881ed0dd6132424d8c6122462c7489089cd143224d450b900b041a082c63281ad0caa0e3c22788bf0fb2108c07d8ad6a24b132437586c903da429c4ea51238d9207b4848c6eb2121108e07c8a4d020a321437784232179448637d90090cee322464dc8651935447e23c81fd20cf08f4833511d8e7e1cc288dc1af03a518f630f86df0c791e4e3758792a23307f488bc5690d7d1e4e43a86550f26109286dc38f07c9401637584d92009412630e817b0c5d323e026825e99031bac86d4c678a4e41224b5c96b18ce2fa248ac993122926b650c89ac98cf31c40fc8c2518ce10d421d8c6518c213746434c67844207e488b889b18e230941118c67190e117436d86ed069e0de456b8e7b1fb61afc38388d311ae3f742638c80990f226c6314c81991e174c2ef8c870aca3202633c45b184a0d3c1bc8fdb11a6131c6334ad586d20d9c56a5117984a31c411086db1136137422d8223042e0d3c1bc8f5d069e39ec37687071fba2b5c093812b1e7a3bc405e8967807e03b20ebc23d12cd073e0eb8647039d442e26b910aa22b43b44c35113924a262a888c6470c8a0ffa780c61f1e01443e06785c7027513ce30f84f293eb27dc4fa510d836242024b5c96b221a2fa2284c38f0a1118e62888638a21b31c444d84e103f211f411f9069221a) (ReplayFast.packedGroup 6 0x33c36991c6a5931a742cf52c78d0a1b5c96388411ffe4b22966c84125971d1c435522d9dce48b478152c990d61d3431d52c79e063b9c0b9922d809e0682802c4d9245a4012962c60d0f161572961c47704f54b0606785d902714afe80992bd043a282c35d852f0b6d4af633881c30b6e4aee2b68026a5731aec10e52b7910e1d7c2ae44f38d0e13ca95ac2031e7d4ace023804b0c754ac60488087004d49b6024926ca55f02dc08c5071a0e2434a956c6810df54aae3bb8985129548be9179144a55314bc08685b69e3f027c78f52a790f64362952c851129945a63619168a40f481c282515583ea4552951c8fd13d54a860fa86bea53f16ac30b529d8362286294dc0bb253300fc07752978b864a562b185a2a3f71a2c8fd5293913611f2948c0fb06b204ea932c1b124c945860e19160a2cf175c2b19166815b060433e81ed015935963ef8d64a51f1a2c305855ca51b182c04f868b0ab924b636781b112593e560f69078815b06d405691449e5b414c18a4f1f8f1618342ac4f1d9e3a0be417a82ff1e593c7678e8f1f05ee3e5278ec2f105fa3c72945c16f03913f4e7a482f71fa54a2602692878e9e098a942d28309b613445f6528389aa132c26b8bf6a50306bc0569078a4ff013c85b527d8d2a1bea93dc8bf14921be293cc1b503622c4293bc7610ebe19d293ac6c30c5d49ce59e86811ad949c64d28580a4df0914199c333096549b63a5831304c513b637986f109d949ae0d881d2a4d3140c3165267801a0b9a932c1af17e1498e18581d6a43702ec90d526185c21cc292fc971144518ce319894aa10b21ec8428a1ca4bb149c2f9855ca48b179c37e523da47a1552912c17f248906ae0da9224834b06ac00781a4a4b717740678a08a4b3060450c5257a3a2169292ac76304f5453e26d914ea4a727c484e5251809203b284ec3592139493e0608026a49b023c01349db8182276a925c771068e203a924c33d101124d649a89cca0d71e8c8355247872e1cc2922c43303a5490e8cf89cca48343b4490523f8bda16e289bc061226d48f602290b6a47713fc35f52398e9e21a291bc105041148d603c813c9b5b136c6d652338d861be2918c7ef0b6948be6149008a45b405445f522b86b203ec09e512d90f644b2914c88b2115489e3ae87410e61489626a8daca4471eb406382e6a44307cc90fc4cf041943a64b7896d0f4228748744c8783f2321a90ec1f309a6224c473521b8e2e0b9a04cc08f0132009a90cc7830f121cc290bc747242b1e743985213938e215428252118f1214342aa520f871e4836450847ca39703f48e585a2a41707cc2679078a413097c0058276a40f267c4a552058fe61fc439852038e921472802c1ed200948060f6820aa3ff14cc33a4a0f941e22b28e7d1cf04113d3e2818f4ea3fb03ec10651d78e4221aa1fac0a10c121e2c34691fb0ab20fd48eb51fb8f1618242ae51f99db21bea41fc83f10d547de3e087bb0a3947d605b80eca3e7228446751f18cde15728f7c5270b6947b60de9034a3d7158c4e151e98096146a8f3c74d0a3d479629290a6a3c71b0c33c85d50a06458a8f0c10d004d45a68b4862ea3bf1d2428f51dd80ce09ea8edcc290df147661ce8848a3af197433881e8a3ab21ec8af486d8a4a21b28e9c751216d41561f1905507d547464d789d2a39f194c2d051cd8c02155c0b3850f01c2009a8e5c69f041147263ce87d2a38f1db41025071a0e242028e2c5010af9470e025851ca383319c16c51bf8be6461a8a4d1490c5d46f6383822ea377011405251b99106138c46751b780ba02928dac0a5002e06828d9ca1d036223aa8d8c9af127546be44c86be81e316440785049909641228d6c6d30eda2694102869f0af946ae02380eca35321fc1c98848a34f1a7445c51a58d4222ea8d1c0992343144c2ab519f823a2844874d0e920094676398919b8ad61fa42da519983f20e3c87f847d08f22294204519783f208728cac01d0341464e01f8598a3231c84434518f935a16928c6c0c120cd27ce4d289f3101545de26c917713bd462e01f80f1002a02928c4c7e5117d16c681b85b10ae1461e29385b6a30b06c421981d4a30715a42cc51818a4a16824e2c775138a279a8bfc0450a3545f61ac813ca2f71d1c3e851798ace1afa0e0c1c7038145de51091758f42083a8b9c8b31e0145c626d9122a2df06bc0f68208a06740cc315516d8d921bec0f6916b939a047410451698efa273c37d51678a0618b42bd89a71375459607c85a2a2c718b43be89cf0df123d647a89f8a2c306fc013515f911622ea8aec0c9004d456e3a6851c9df30eb477c51598aca16d2439c7d901f214942d2486d8fbe169220ec8730e3221b21b7cffd083a0dba8abc5630b4145560df8178a2a7190484983eaa2a323bc4e3514fa0f21e84510914d8fba22fa8a5c78b0ab1452648f81d0a28705240488a0aa11309ac844510b817603d285ec0510ea2098a855c11d139a1bfa853c5630b3d42063649142a0e70e3c2105061809e147281fc5650b6d40be3ee84d7117d409644590cc9dc3149c2aa4c678082011431d4c1f8fbe202a56ac5270aad07060e0802688df3a1c2374a198dca4202509c6e520c1283637290a694171bcc81f492f8c3a24ba504c6e5205d27de43d910a93df1a0460f494d8d8625324f6c5f318cd0d6e1ad8ad493c3)) (q (ReplayFast.packedGroup 6 0x4f1c10193b2a5df19a4335866d0cb637347188e531d024f1c97753cf9c224d9c9bd86690cd61bb433686f30cb633246e68e3127964d2c17f8da5029e3a0414a93ce9c234d9c9bd86b10d5e0f3c1ed847d274e38429eac40b09d54f4e0a7811aa7a31d8c13a53cfa6fa30929e6c83b07194f2e37686f303ce052411653c989d611f26ded3c71b8a0be46de53c785fe0bf471353c585f63092724ce4901f21bc437686f3045608a40f388df105a20ac0b34e118dda1bc446f86690cd619b432d8cc91b9a38441018b7705fa20b474053678de21bb43799366a7831d8c2058274a77f1ac4357934b02c24d541ea93630902421c9bb53b78e821e429bcc1f320f14d6e37686f3277e08aa73ec745278d39269db80f91c921d2c9a5937b0dda1bcc73e8043277e097a73ed34b0de21bb40b3882b11bd39269db8dcb26964dec37686f31c9239f417e93790de21bb441288de9c934f149db8dcb26964dec37686f309ea389c17f8e4926b64de61fc93c0a6b71bc4379882526f20f9420a84ea9c934dec7278e49184a0b449ad833b1d1d372e6e584f51b894f1e16293958086097a942c2b9250938b61c784ea9b434e546d08e2ca78b4edc9e1d385276e3a7e74084f51d3d4f0661282d9277f026c11453bb929223f403e4ea9a7764d126d0cda1053a3aa29dec07f277723f44a453b98e3e1f4a9dbc6f10dda20b446f53b5905a0dea9d9cb4709822da29d8c2030c522dc257ac59d15e94e8e9d18db1052a38f29d1c2972745434601990d0a75f20941774d9da75e4ec471382991b394ec614f82931b254ebe73e8e2d052a36829d6c14926954eae7138d9d053a3a2a9d4c76304f1332637886f31991393e7278e7d1c4e0a047244e4fa752387c1498e4ea7530a1c13f8e2ca50b1d8c941c06104f13326941928517ee33229d3c44f26914e96335866d0852109c9c19350a7470a8c6c953a18ed209d29cfc90913054e761e7847ca737019c1395399a73239246ce82831c4d4e669cc827f0512364a9cccd97052a387a9cbc6b10d5e318a9cad395054a0a6471e53959b620a6c6c9538f87f24e3c9cb8e7d05020a649ca538f87f209f47138e2d050e0a7c70f938f1b254e5e13e827f05260a54727938f1b414e5613e83f91c924e3c6ce539380c209da9c8c06104e54e3e030938d8ec609da9c5d38b271a387c14b8e5ca71b0a2c13f8e3ca717389c74582851c914e2602b807e823f030408f53878246015c03e4ebb866a3aea08fc6ef0de64d0c08f82cea70b13c42778e7ca7071bc4379846b09d14e06376937f8de64df62298228a6f71bc437688df0f86236a684c67f1a114de637886ed116623729bbc6b10d5e19ac378866d0de611f421384ea9d5b09dc00d87309d1f3a3c27a8eaca6eb222c473427184e2109a9b9c19304514dc6361921ca6df0ac4030936d8ed209da5fbc6f10de6131c26284b917ed4dae02c8268a6d31bc437688dea6cf4d74275411f80ba047a955c73710061d549558244a6cb200c3aa8776a6a31bc4379935109d54d8e37886f309d14d86378936126c64d942628ce4a6cb136c9b1d3610de21bcc5fb84c717e54d8626886f1099e1bcc25c8c04a6bf1bbc37888210ff14d762278228a6b71bbc37888110ff14d469a884e8a50b1bc43799284a6b31ee4398534f8dde1bc43d4934ea6af03043fd53558cda196c0f49348a6a707a411453518d621abc9a852338cf248ca9a8c38f09014d3e3b487fca69b2d6c6218497185d4d2e37686f304554d2637686f304514d1e3b490aca68b00d412153438dde1bcc9a0c0c100ce047a1fcc3f91d5239f414b8e2c87f30fe4745829b1c4d0fe614982a11c790fde1fc865507ed4cfe0ed928aa67b0f9431b83e2a67701b403385b6a6731d5439b92ab2671227e3ce8769102a227a99cc0351ff93e0699c8f81078e3ea299cc3b507663dba99bc7e511794cd63ef85cf0b454cce42083a4a5b300fc0a092d8a6631fb429685b4a35f1b848d7532f8aa21d0c022851ea65b19fc2e486f8a65705c405f8026a6530ca419d8fb8a64f19fc37f532580ce490a991c6430ca61be4614820aa64347442cf531f943e28844d78ed90b3e190c37c531d8f461d2c18487d2a6370c1c02480f4a63305540b185988faf0c243eb5317830243f2985ca63145a2a345428a9514724c2c54852f193ea274a771c011003e03b26a0c5371a813b6e771829705160a8c76d4ee3a5e20a741428ee2a5e34bc476e43ef87de03ba98ac74f07ba21ba989c00f01dd3f3e7e782f105f23e6a7e7cfa505ea3f3a988c1b124b13c8e17b82f51e453cd679a82ff1f314c3e1f5930d82e60ea2985c5db036241c2984c14502be16da983c00b002e068a982d3010d7d4c0e40882eea603084405f8114a5ff077c05152fd8032006c87552fb9f920bd47d052eb8e964bac12f52f9922a276297bc0cf027d09763a7825ca35702f48d552f58f520b92979c08b004d4bc61488f8ca5df09fc61252ed817a4acc07652eb8022004c87551dd8ed24772974c75f110d4b9e2aa82cd0aad4b962d186930df14b8e3c5925ca5c31b1437c52df8d8a176c37c52dd8226044401352db80964b6605b80eea5af013432052d5809a014431d52d38e2e1fda921c27b11021da446743fda4861bea119c233046e0ff2968c9f5101549c693889cea38f471c49b52cf926e) (q (ReplayFast.packedGroup 6 0x377e3fa85b499930af412f49cb9db633244e58f93052a3ba26e7cf231e69134e2698db7917636c632a820a98f303ec787447188e21afa541c6f10c4213f453fc88318f129f653e85c30baa29fa53eca830b9229f26d2c6c50b86158c93892329b43269c4e94d9d89f613f404e868f0aad33962fd84ff09fa48c2664cedb1dee3e941418fba991f0afc6474c83857e373263cc1bd0ce931d60e28428989709341f24c45821215b42db4c398da61a0c0c0916695a7177c4054ad18be63b82524c6d70c7518de31b851e899b26e452484cc959f1bbc3768acf15a2320c2e68c7895a317442f18c74959f1bbc3768ad315a217245674c2183da4dd25fbc6fd185208325f0c93f144646225afc6950d4242423ddc3eb0e8e1a961f1884110d119ae32d8d971b79196e32d82f105f2388a32dce2705ea3992273c04b0e9230820aec15d26f6047c63884e71b7a196c71382f51b2e399232dc15d26f6047c63884e71b7a196c1788d971c45196e9bd811f05f231c22cece3105f23a02273c6ed0de616749be859d09ce4d6c9aa44e787aa1a949bd811f18e21ac4357866b0cda120432d9363084a33242738e6c8d4b4dec4eb866b0d5e0f541f088490b3a095411c86b10de21bcc23e87a30d4a0084398937704da13aa352d37b03ad196e9bd811f18e2057435886af09024d44335866d084a33246db8e808b3b196c9bd90770d4a16741ed863b079e047c69586ed0de608a4227937b023e31c435886af0de21eec5af8ba909264f246724b5f8d8619e43798c0107fa33123ddc6ed0de608a4227937b023e31c435886af0de22e8424993c919bd16769bd874b04be0134021935489cf0bdc6e7415d8d621abc0ae84e7096a11fc9b044e789ce05749a886ef0de64f4c6f844e782ba139c736935f1d75139e0ae935087f332143f28c9286f31d8c153874524110b8e1ea847c84f334f43f28d2282bb4da49a5937b023e05741bb82e304f2139c3d1939705ce005413942e38dde1bc4379814f06ee30e45f08c45020a136c6f84279a6f6057435886af04fa0de40b0827905c611f41e783d526a90b8e17182e5001a382213cc8291895057637886ed0de613a4275938302ba4d749bb415da7061bcc37884eb09d24dec08f823d2686421c9a787bb07ca4d2c0b087a305ce008413c837b02ba20a46d042798e8e09b41bb873110ba1f420aec6ef0de21bcc61c8be1188a04143f28dfa823f4d2c9bd811f17ee05540ae8da504f237b40a18de71bbe3a3c2ce8b5f1b3a37341fc4b5f8dde309424f8b5e97ef38046d8872917ee4dec35886af1c3e0b9c2404e1f84f236949e18bf70de21bcc7164e0184f236949e1811f01764d426d8ce0104f236949e18bf71b62047c376866d0de6196c9a581550286387c013804726a5387e33486f10cda1bcc037826b09d538065fb86b10dda19b4379839526e605e26d8c6b10d5e36a611f823d0901365e05d926284f31bb49bf8279023e4dec0ad83789b27055c1bc4c4b9896387c71e82911b25312e6258d97050a36c2625c283053a39723d7c157226d1cce03080a284f31ebc399827917ee1eec1c7845b03ce312c3b193ae98974e8c9d547bb8d621abc37886f327aa11f2399cbf7023e4dec35886af00920f3c12f921b090109e69bd8c250f5e2fdc08f83ab0cd21bc437686a50cb6237c46d8e490ffe002c01492b3007e012c0238825116620ac2ae83e9071e09e43a987bb0e6609244a589851b52312c17c8e8a9897312c3bb4da985f23a1a625c53d0a6e36a23ddce431c7a380471a8e390c5214dc62547af97ee047c334866b0de21bb472980110026012402388df11b61ebc409882511661eec3b7924707d13a9627b855f117d3a7e50984f69ca7394c724c11f0de21bb446f88db1c923a7c3e0811f26f60bc417c910b1c453a7e724937b1c4e0bd43e0910b1cc9394e9bd8c250de21bb446f88db1c9220949c54e49879e0f6c1ee8e4897ef1bc437984e917ed39269bd83e90f76097a6f6ce8709ea3a926efc6f10dda371640988de87f338441fc4bf797ee377a6d2cdc5023d2fde6f6827d023e4dec5fb934903ce36947248e31052a0a747408eb702b620cc1c14e49a6f63846024907a9c131c5c12f4ded8dda1bcc6ef937d1bd936de1788db69bdb4dec612849f090e2d626efc11f0dda1bcc9e1815b04551cce399873d0e763b040258c209b9b1d146e5c04904bd37160ad934a9b6f1154736411f9c9237146db8de71b9636dc08f8dc51b9a4e1417e8e809b9b1ac435786f10de636f49d68e0926a9372e6db8dc51b9536de08f8dc51c924d2c0a78db71bda13bc17f8df1277e377a6c6c2cf1849047e6e68dc51c9236346f393ad26aa3a7c35886af0de21bcc08f8e0987aa4d8c2409343274a13aa08fd3ad26f63674612811f26a1379e6f684f51bcd36369a58dcd1b8a39249bd86f10dda053c0b08df11bda36349df8ddf053230941bb88de9b9b371472493852696053c2778dec9b8b392437686f326ce38446e28df11bbe36dc9d382ff04524dec37886ed0de6114c87893b29b8b4dec9b38e111b8a11342278dcd272e2fda6e6c6690cd61bb433686f30cb6373471893cb045a36940a78e09278a3a02704c29d052a0a0c75b8e811846394a6e2ce1126ce1ac435793cf08fe11f49a183d126f61bcc9a59381029e4bbc2788dc51c12) (ReplayFast.packedGroup 6 0x52160f6942ea9071314639542b835e50aaa40c6ef0aca1ef499890410d7e51fe95490c4a8fb136c106547b8e861e3aa3cc88309be47cc215913d090551de3a487471dcd011e02381a2a87f137ca1f511f89be39741c7911f23e551d6337865f0f164f82a39c4f307be3c02a38c6f511c140fe2f7903ea38b18342ae4cf58ac64712676c71f0fa1339e67385e10b9233d2673cce70b9e33b2a37d0eb0ce91cae39587d0a8db145c2cc546b8c02142c2cc546990be46a2a33c82d0fa951964fa8808a8c7017401354618d1e18042ae545f835e06d4592492f819e140c497545d805e0922a2dcbd1176a140c5e14afb95f62bbc2818af2a8b3212c625513783f644daa2bd1df0b31515616c82cf037649528f4c58d23d1514e26081b5142d1c4e38989fca8a3418c09e53efa7de0832a27c3550279486e41088ce9593217c42443698e6e092a1b0cbcd06d22d821adc35b06c2486c564544d85be1202a25c37f049a0e02502c44d140951260338114a88f113413b5445a56603baa21c51318ce4acc96a8052a8830d3c5b151e58b824792a1fc38f1cba11e411e90c4a87b142c34390df0112155aa1dc50b0ab1445e0e090c5222d4d2634f9348a873431435f54378a2a37eaa1ac6970df520fe3a3883ea8671b1c37d53218d3a14942e49320a8630b243ca542f898a0d5c50b542d898a0832a15c1ed098a082a8abc5c322ad50a63f7941ca84f24544de542588a64e5a295c1bb0a55508ea0586bea8430284971513b910a44eaa0fcc6703d1507644184df23e5506e3a48518a83306f422881e8a82f149c2fa9038a82b06f405084512069441e8838342a82715ac87554118a4e17c434593f52479503e1b1880aa81b175c8544a4d949a0c524d5c4f7132226aaa05c8a120ae11fc3d68570a05b171c816540986aa04eaa03c38f1895501638a87f68a431a1429054038ca2429aa00c68b0a4e17c42ab53ff849a116a86fc4fd21bd4ff62ec813ea7f7243409e53f981f60d64486813aa7ef1a14959937ca47b17c4293868b247a492a9fac7490e7e15529f9c98b09ed4fc63b882d4a7df418c09d53ed8e0e3b4a9f5c5f925510026004891d03154dde226824d06e24dda9f4c8fd00fd314e1a7835718a538b62408e2d08fd4f9e4308f02a1e70d5487953e58bea407a9f1c5c5020a498a9f0c09f0ab94f7e3f7933ea7bb01ec0ea51d78e2a475a9edc3c71f5d4d8e38a9362a7b31c8c396888722ed4f5e38e87250f194f3e38d87230f194f2e93b878ca78f0b3c19582d8a78b16f440f85b6a78702dc9d653bf837a10a29d9c3050fa94eb602e8114a757284445f51d380a2474a9d3c04d04c14e962a98794a74701348f05397849a0faa987d30f07c94e1605b8114a70705cc1d35381910a21fc807537f84e609d40358476a6fb1a14290915b14914dee06382ea8a5714ac4465377810e31b613582ce8b0b0b6490c8c6c8aff15fc3498584a2a721948a94c6d85b20b3c3b18c6ca6eb1d2c13053738f461f3a9b3c73f0f1a4d8e38f87ce90d71c5c393886aa6bf0174051535d8e2e1c9c4344dcb8e9e0c346e5508da11a12aa955c4150751106616892ab05b1105e20c84170ce94b2642092c8a6b71d1c3a48640a6ab1f64569531f8ac6170c3f2931f117d4d4e295855ca6a3170c97051e18e96098a084c10923c14d3e16f847ea693194c2d353438e9e098299fc5fb0b714c6e3a38868a5df1bbc293888c883b10747c246498c921682397c87f0e5e4bba981c7b30e6149fe3a4927ea5ff149c62250338baa140c81986f8a5df149c8978c4503814b263a7886aa0af1bc4450905708fd454e8a98f02a577186c2da51538d0e454a955c06104f54a2611c83e2a4e314ec09f52698d42083247ac7df24c623d440552638fbe4a52926c00b001a0452925c68b0be22672879c0fb098a43cc107436186b60d846125247a3621682912c17b10960faa90dc36906c6309288ac4f7222a0fea907c1f30976285a904c3a70855468e442852d209d462634585f10a4e15542ae8045249926a64d489f8a30f0b3c92582d4a2fb113412682cea2ef13f43108674a2cf1bc430f86df112a02f28b1c0df01ca009a89bc39522153d267a486291e35442e0db8178a1e306ec0375091847e08ec21350878cca188c1d38426a0f714ac03750398aba155c3a190b6810b187436589c08107020c0008084a05f0fac1f1884107513cd62fa91869e47220c43e83a49dc31b2c9344ead84763ab276dc29725553b060d892248b631aa42d84ebb836a45da747c7410c693a2e02092fe9cdb21ec8174e658d0e468a72ec4df241d18de3a686369ca7222c50147af85621eba724c75d2605321e02f933e93db02ec98d484789ba321a123c6f113d908c61188246908b211439387210fee211c4674e438cf21b0c8b14a498d0a292271ec3e1251118e634386389c730e5c80c4e358fb64b2445e48e7911613244734e278b7616e429792ba911b187c81c464d823a1bac446895f03e619344e14e238d7e16c606185b0940b220c5024e1f80c6152c29946a58d4a0faa6d0c5dd0b0a36849194e0983f21bcc44d86e10d7d380603b917c92eb25d44564dfb8d0a1b5c7734ddf89fe1ca427e87230bf2377a6f8c4fb09fa1c8c38d868b0c1615542ab809f0f1d37b63008d9c9bcf13ec396871b0d1218ec773819d10d5))))) (q (q (q (ReplayFast.packedGroup 6 0x530a9add35b0c823c0c2ca86872385564646687f8ab1f1d8c85644138e72104a859c7430a3d216617687d2882718a486b90b310b110462088412ab1b20a417740a7802a0034053558b861239f2ac4c015001a028a1c5c83b0715561e39b8248a6d70fc49b552db8502092296cd2db25b2155aac2c7071ff1560e0e295470d7a0872935c43724d556060da820ea1c31a0c87054978d1e437c013808d0aad23d61ab88f4a39f26b408e81ed239d491e08284c5041a4c8c9235183813a1a3c36e850b09e61804a4b8557032a437c0709182aaff1324934835521b955f60b5818aaaf714a42ad5579802e007408c556f801a55ba248c491172955de0b881feaaeb4d8c17755738fb65562ab8c6c30d8a1b245dd516b83da45ac37e556f818254c2ab6c1ed245d2fde0f68bf6a9a707b426d94d2aad717740689569a3d6559e97c813aa6d7411c494936b0e1e0e2aab2c04304c31d1413055638c4a187c0d453a787c24e9aab0c0570056048c03f555f858e55760f380a2a88703041755423a2021482992c31f064e3f12921c4e103f2228437894228a87191c3298542a20b07e44509001231a11fa0e1d243264a070c10e4fed8d1244127d7c6872885063e101818e9f573ebc7d583bd1fd93ebe1d683b31f5d556e2848226aab326b450891a6a807132444588bd202a41e245cca11135a1f94a0188b8aaaf16d42dc852f022946468c893b6aaab00cc10180d4aaa702c406c4fad80c20aac0544f9f9f3e3eb41458f8eaaa311dc8ff554f90f60ffa8f5c6c50bba1bf2349c9f113f226b476c86fd0dfe1a4c321859e8dcf1b9c36291eaa24b158c2e380ff0b464494887554d82e20682aa5c4c7229938062f28e00aa93028492554d78bc6535a639c4bf18e5551e44188cea34f16942d18651234d55161cd8405004e093c1694ea58fca131c1aa8ea4a1cf083c10686530caa1a7c35085a721ce23027c2c46b0ff53dbe7c283c91edd550e3d18408aa8306049405239a4720f9aa9fc6c90df553ae0e38424897707cc25d820c8c9f1324508811d0c9d4b96107820d0c8e4b928e5c9ad023a472a91ac367246948c649d9231135e190c2d2528b80ca4a2a855d0ab26f1498e2e292628b631aec2d852758cf249d2885c1fb221551d633c94eaa6f71834a3a51d990fe4762770c67b1dc13a3e40c8e8ea1ab1eb49bd50cf882a11ac86790d505d54bb630f92ec91cf1b1c47352bd837e4af28a4c67d229154f61eb884110e149a626d926889a707cc508811d1126134aa97c4c90fb636c24e3c1b5138d49a608e92692a5d54ee0609448aa73136c866926981f649a2a9bc4c506aa03ec1a2553585660e02327c20d041e1a8432755338bc64c9a77ccef91df536c608e8a11117a22fc3508db0942713244c3898f1426284476c927d0c9d54c69ba8314aa5f284408e84db0c9e36b2a96c9cd0df954ae0d58c290df93c4e789812f1ec554a631286230749549e33185b6aa4b10d427b47138e26214a71ac8bf0ca238d2a91c105196154260829508a2eb4cdc510810522e9548644588bcaa3f47442d0551d8a5a16daa8dd0370fe952be21c89f69a0f341ca578d0c9a0f17846834b5f89b61f745af88bd1442546676c87a1255a1a5c83c49c790f6405a427c07102cd01ce039818303a12136426884f138d545e445951589b64cdaa89c01b004213f408a85b6aa2306bc107550f8d0250ca8a8c84d109e4542a86c2650851500e2e19402a9cf114ca73550b8eca221aa04c0fb28114bfe2fa92fea9fb1e14a7e5509898a083aa83c5fb1c4d541682a82d8aa07113416c5501813e0b62a7fc351027953f63bf8730a9f706bca1754f98ad20322a4ed49d10ba1cc4431949ca477188491d54f78fde48faa71d4e3144148e691c83e2a9eb179c37f54f3a7562732885c39b22154a2611f9288a9e3023481a54ef8bde53b62b285b8a9d71b0c31554e98c4a188c1d454e7814240d2a72c07103d1538e76c86fea9c31e2c2aa523f8aca48fa87cc6ef21f1537e28b863a93cf408c3c64997932e279a8e5c0fd23955376a6c94db8fb2202a8e5d1cb0ca6169290fc1f3243d53662b285e923dd535e03b813ca9ab1bbc99890c0a9a708341a1895d12754306398904121814b9634b86f8a39f158c07e91cea46324ec08e89af139a4b922f6c5650bda48c290fc0fb243d53462b28246a99f14b44f04935926a1be2a57c5e1295d3c1e7838fb105063f0aa66c49319bd341e2e78d06a997199c0dd90bea99314b433a54c7809e155a98fc6c5263d53168e886f8a987124c63854c1830218baa5fc4cf197952f60088023034152ee0bd8204a97302f407a54b78aee0212a5ac601013e3c04285885b0ab21e0c5c848eb8d3223aaa59cf030c821a1c84954b18bc2176c68254af8b923482a56d3d7136152ae3a490b6a95305cca53c04d035118de0278636a94b14c403754a3931e3b64993511f9106447aa50c5e10dfd527e37a88dea2b718ec8ad8f02a3f347e44c7549da3522e4289bc193226d28260bd8a08a93706d4260820ea93317d42ab54978d1e066ca215495837a220c26f949323e61bc444d861f0dbe1a245418675218a1d9c29985ad0d7d524e11f823b0855524622982d4a5e34bc4406548f85f23b6aa46c8650a41522e1b89066a3bb11348ee548990b64762a43c23f047a11e28a9c6df22a5) (ReplayFast.packedGroup 6 0x349ab1fc6df1dcd4c0e3df9302a8bb1d1c39843c5878a51724d4cad313521602a9ec74f2a7958de0ce84f2934f269c2be5255859e495416c55f78dc243e2889d32d0a4a495a3edc43718e5195e32b82230d331a6432b8c9116ee31c411088d711a61c1c56b87db192532164c58c728fb7277c7f284c3191a444c1b687db18f613dc6428987131a149c50889132bee58dab19c1b12c7d444e7f28b1d191a324c0d8836d098643827f2c4371639277e43d8c928d333f94632465797d23f946488c71222604841138c652c66234c3838b77098206d4375900b093624ec49f8c9318c2244c511887b234e326c4ef88bf190a322434c87d92c6e148c29386570cf631eab1bd1590b7658ec63f54fb8bbe586a889cad72c6e3f945f4911318ca31c421b94fb16ed444e64688d71921438627b911321c158fe03b8683086e43769f981d48fb70db426187db21b93f966488fe52c7d53ee0f694faac7f234c649563d8aba156428790deac7703e4808553785023f7a44bc85d112d546e80a95dc9fcb32447f2963b163a06f463884c715ae2ddc211845111ae32343ee951b04422fa40f695dd093624ec49f8c6112ba288c1c79537117e099443a8426ac773f94b1bc22516393f966488c711fca58dc2638c9117d2292c5278b77035e07b49008937127224ec24d877d124a27d463088d7191a1f74ae3914f0d2a223c448864510f258e4644948d02f60744038880b10121dc429e8c7b22e6492c63f85c5190958e6a6095e90e271ce4389563786ae58cab1ac7071fc13f967f2963391ae32327f2cc711fca43fca8dcc6f09122dda7f2c7dd0ffe071445b86db0dda58cc63884c706ae58d463d8223042e0844345837f1cfe3f9489d951aac6b17941118ad6ac671f743ff88b718e2131c1ab8223042e0dfcac295d31fc158c622e9347085158be43d931e93d357e44f4562da20a465ab15c1b521d2553ab14c4c3233e10dc86e51a78ba6469a71ac5d9019e57623edca11135a1f6c2e98e34a34f13243ed91a701fa439ab13c7ff11b158962649540abaf07b4aeb90faa1631a0c8585623898a5502943d2d5250d588610b811aaaa342d4aa8561f886e24b2a13c18100ee3b84a1392f6ac3707b407d961aac3b1894950447b88f6120aa57c1b1295d323e64783e4a36b01048da49358d9207b449a561b86b2033c9f756199f820a5c7da56178cf618bab0ac209139a191c37c561388164e82b08c58b240555060f6867d2a81583e3ec960d8be647ba8c8c7412321582e1aa96098fca44926a0c5791a811f4e3ce88170fa5086610c80bf2aae046a3fec5b70ff9581e410837aac0b1a2477350d78076435a9b5c16b26d5580e00a80eca79b05ac9e640f7816e03da664c043199158063bc92a30101519e4598af185da519a068caf1019a03445e04af195e2034c55855ff85da03ca42bc629007605ac41d83bb10ad0d9e1b39524abfb211c46d55fb833a1482427c0cb109d57e62648db0a34f24fc511893b135e03f43ed91a6a19b577480a90ccabef1f6445f5539943624dca9c55f580ce0462af9ca1f11794b5e02892d6abe308bc11581b9232d02b62608437015957be8b086748a87179491580fb121a244408e89a10a86083a2e6d269121a48aa2d2c5250b9a169297cc893117948d697c9234abdb4be437e55eb80e2513aa51d4a309ed46a673d8e7907e2391a44bc897235157a60c0862cabcf132489154f3a9e626e2a60c6cf2981073e88981ceabcb067c7d755e38d9e060410249ab9356160aaf0c6d3019e40b2aefc6df0d7d239e0f688e6812b02540f455dd81f651f2aedc17b21f5559eab386fcabb347f48319408abaf473c495554d813607a28fec4c523f94c7e263931e8f4f1e9c2b853f3924a4fcaa35c647286550f6aeb86bb0d5a1804279946b230605c4aa680e1287a4402aebc6bb0d5a180428780e70b3157562b290230a4e16640a08556aba716ac3fc55d191a6492c3fc54d381f6534a9d3c74f274d573e11f823b084157360fc88a109c211fa387c70f04d1572eae58f9105223c1aae5c241053a3c1aad2c7dd2b4a520aae4c73f0f9d571e26d90cd202a4802ae2c3530fbe0d12ae1cf1d2b830c5463855bf83da514aadec48b094231baaddc23f047a120a61fc623074d2b9e2818cee86bf2ba41ac8d3486bb0d5457f435b86b631c41ae8c3f06ca2b021aec35d06be2b9aadcc0c302312fb626284bf09722fb22d4c5a90d7d29fe3788a7eab6f232c33a4ced8e2a33b28bdd35d22f556d669d8d2b10a2329aa2ec73b28b956ce0de81b909c9532e0db94ca8b5340dc2d485708c2320dc1bf45198e92162c3ea86112406146402793db916614827b7cf6f07964f6a7d4c3c91f5156c61db8faaab5f0afc82e534f804e43149a747e98fd247baad6c5d3239516ce2d9811a932f085c9e94507805a1cd429d86290a0e265c3bc441188224dfaa82c0950332094ca8255ab8bb61bf2ad4c1a903d1569e32885a6ab4b36c44c35459871e51628bcd1790e61568e2f594ecab2b2814aca51a580da09da509c987142628345088645234956863ee8db0ab3f233473f495991de2562acec1051ec9566e3de8730ab33319c8ad55978dae319c9be52e181c603ac01346e78b864b8437389ccab2b551c44193470855564ea4388a1110611fc84490c4a42713e490954c38912)) (q (ReplayFast.packedGroup 6 0x406c71695628033053c10b822703b211cc11583810592308c9f680190cca406c86384ea8033085c0a7811500d2089c115868d132e1bbc33a8115003600649ec837ea7db0454034801b0032005c1bf924d0352413c9ecc8cb11b24e04275501b8d66198c0a782170456406c4cb4473829e085c113822b0d1a265c27284e92b6611cc33186b32037233438385b488e7220c377912f24ee416200fc22b0dde11cc3dc85eb0db2406c2da95570d7e231c296801f218213a2239c22b0dde1c0c35f90a311362254274440f8f3a103a238c47308e14f360158fc5826201fa7a4c17303453d067a48f40866b0cb419a8fc4a41b07e490653c3899256929e0c35524d203ec9fd413b86ca04ea199c33304954e1e05b81470b5657d2509c4c91425104e01d8412a20b1384882418f8066063a962c0b72add08c601e8230a55b00ac9c350718cf241c242bc73910ad4a9e33e95e8a48f1a14acb523782c2557a819c6c52065421e3129086a0d70c2483543c585320f121ddc3bb279948d60a093c2a40f19f4a6047e98ad61fa286bc73921ad3eb60218faca3b70adc9e0501b89fe406a7e0c8a31f81377e6ef80ee8b631acc2d84c83861a320a708c3131c21339667280eea3b30d541a58c70a11f573c84751318d52502a397c6230e5d42d645094789b431b146d040738cfa01ca82bc1fd20ad421e3339086a037544c0774fdf8cfe52827e1c09f25893f0643f94889f771b5c9fb4fb585a2079c169406b89da09ec03590b49f631b248ed4fa58bba55a24eed23513b93e7e76c92449f27228c8ec4f91839a0202118c73d240e08c212dc04d07b6096a77ec8cd2ba53bde6568cb70bbe2b6a778c6dd29bd3ba67748ef11f460a2c7d84ef1850a09fc7f44ee99f863ee414b8f909dcb3bc4772901b05420a7c7744ee59de23b947da82a31f813bc677b8ef105120a2c77e4ef19dee3bc41488fde9def0a1c147828d1ded3e3e7c791311f3e0a1c1478fa49f1f3e3cb0c829305363eea7c7cf8f1f1a0a847c9513184fe0a14a9b4bf78e3244c2373c6c917ed19262e185630c921b9a8f2c24d08a60b3a8e5c105285945d6229954ca2d70e3c62582e6a2d3136c8ba5055849a4152893c1af2b8d443e2b185c3248d04ee066813a87bf29241ef8dfaa14f3b9c1f0863aa0e306048b4500d8dbe591276bc7e5098e22fa769c1ed041937c634087db17ce4b7a6f6c17b21f930e6aac952c9543170c36286450ca21be48e890a6952b027481a4a898cfe47944d69648950b12fc76b4a8182f6539253ec10528f928b626d8db08e531dcc893461589de496227dc43724b1045e0c0926a81df593c27f862114da045c0778a411c122a7451c84a314f103be30a8a2d022e03bc5448a3909f62a4438dc6c90e36180a27dc4fb09fe181436c859914f203a424f8a508e3704744e692ac8c2b045c077964f14da2a241128ded15222a0433f85c914f228e436486f9139a047430a8aa12a5e239c54a87c115391856394872d0e461c6c8058a630a12126c8064117822e1854548822501dd185651c80ef022e087c52081ed151203bc5428117043e29043628a7d0ac6491c53c4603835e07b491b4117945a2a14544964f14da03bc3018a910b8628e484089cd135a188453c82290c2a298c0d8843720e22a34b178aa124861b7c08b4615a1fe03e494a87d92395180e51c8a790c062a5446b81168c0728b454287ff1be22a0461c8a8d2caa045e2518a9c81df2a24b278a6d022e443c30184ff0c42089c0778e090db2559445088d881df045c5148a791512443c3018a9506da174c51c801300422a1407780cf0c2a1a2c38384fb002613f400d8f430aae155416580a28c2b28e45148a85019e004c01080ef1512045c8878603152a174c516801b1502029430a8ed28c0728a45168a390026008400d860329c22a140778a81014a033c2e3807727d9443e1178117ac9e29b454492a7022e29045488a390d9228a42e880fd22d628a451c910f0fb206d453191cba83a1f94550510f8d9207b42e880fd2462472cb0a411794524a9c5208a8901fa006c01081170e521c8c53c8a3906aa07b48fe893b135e244c8878a850c062a543fb85d30fbe3db42d285fd15014a9e953822115214a9eb278a6d037207e4010801b254e2a84270964aa54f2a2451485d12c9e29b453c81b90de613fc31088b72b06298c9ec84c30cee1a3c34486ff254e2a0454689cf153a26947048a392ca22a12ac1d64f14da008400d811921fd3b4e03b8ed2804b1b7c27d8013004a594c31d4fd19fa20be47ce4fcd9f9a0be47cc54e189f6004c27e801b0d1653843049582acb31a3c53f5647896e591ab29d6531dcd595e2e79233139e269436185630a0615ea29fc7730a7d595627d8013004a29246fd965390ca0682b28c5032bc1180e27d801309fe0084301564f94f2122451c564d8c4213f43448a7eab07028c2ab54ff89c6560a301c6d90c0653fc2cc54e189f613f4345860929c153fe3e280ec9eb303fca7f4f579eb23d5c1978f6cac97046410e50338cf240cab24c9cd26a13eae33f85c912693ea67d58fa907823eaa8edd1db2401591e0f9922eac8b226cab256438d1218eaab2c6f303f248ea6f3c6d71bcd45de16295649b3b1bcc0e291769843136c6104a7d8b7e367453e52cf83da4b3c90056418d6a1abc33a4d278fbe) (q (ReplayFast.packedGroup 6 0x13d4454818b1cc6001c00c955501b6378c0938573067639c473a882f26c62f0a474c241050200040148941208e2c044a382ff170e399c4b1861f07b2381410188e9176e2f1627a8e630032378c02d833b04d239d43a9881717871e748524bb7885a090493788a90f7523a63118625074e117c3a388e909610f6630f862500820f640d44b8784ca10b435b86b50c3e18943328667070a0fc42138481176e2e1c7024bbb8082558a5dbc62502f6080c8178b78976b1e7c6f14ba78c3e18945c3c04115652c0601483af1cde00f44a488fd121200041408265085a366402c894f00fe366429c8e71129e032c01e82410c3e0bfc580816500322be46f185032aa52c0618a8d8c8e1f22cc98d451b8d66187c353851a875f252447e83af1b822c0430f870f170e36642a6858b22fd2e1e01a80010502187c3128059129e0f0c03e8e050396068a4a7c123129d2c060008281008a013c6cc8e0500b207341e192ad129f04bc6f180191cc51c3e1d78dc1006a0a04738870f008a013c6cc8e0500b204c41e1470f9ce237044a58985129223f4359861f0d4e1c3c73987570ef214d428dd4570a351c3e30f932f2166366429a80591f891c260e589b11c090ebe30f84e6805300a4140861f0e1d00061408265085a187c332866708520ebc000894f12861c24387c73d1cde139c6e082ff26891c26000894f12861994216866704ca10a41d78029a5b60016014802f0072366455a8e0480031994216866704ca10a41d78e6b07e60a0430f800512522504000914704d239cc38492db007a00bc737932f1b310006140861f0002016496d95871b321cf4739932f1cdd0ebe1d583af2a52399a002ce6b07e61994216866704ca10a414086b70d6a188c31283bd08fe0ea47338461070e0e24002870e95f7233446c4af3807e188431280b728c52bbe46687f915db16dc571c70711bd294e529837e956b187c3128ab383be068a529c33b104239d2507c42d0cca199c11f823b251242447338e4507e2294a4d8c61f0c4a011a4ccce07039a366a1e1c283005e0f0c0e693bb25b5007e9b588f88033085c0a7899909d60fb400c82ed105a0dfa00cc217133213a422f801f105a00624cbd093274e3b9a00cc999029e0dfc00c87cd11b1006610b899909d6053c113838108a200644cb822b0e0e3534926937d03be26c41bf81bd234613a468688d91f82403a34cc699093a126c5ee46999972329c2518b80803f085c4cc814f0032089c115801f0d3220b446c46cd84b20f9234cc4e909d61a347b8924d096a22a446b889b0d320e0422893f7018202fc3e6830f1c5a06a42078fa8803f22cc10b814f132e0064113822b0e0e3534425899909d61c0c34686ef068e12d407c801f0d9a283c5598af91a56033c60881ed09464fbc2ec8d4895672acc55a8abd8946306a55ac6d309463b4c49b877d17f2353a559c6d318023b4c49b8ae31a1d283e5ef8a0f15f22dc45cf8baf169a17641b993c100f22d82507cbdd141e0474508915f0caa083c5a74a0f8d9626d45fc8bb28d9b49348f3884b068e03e41bf838127ee02dc05f86cd156a283c55e8ab3174d283e57c8bd1169a1b444458a0e956715cc3658abd16022acc5a88bb52a722b8e3be8bf8957b1b2c4458abd17f22d245558a0fa4d2283a55ec88b12a62ae650a88ac956b15cc55a8bb717a62f6c2ef85031d7a1d1c85146cd8d9a2ae42518abd1aed2ae66028aed29f634e2366c6d30ae61b345718ab917f22be469494fb17f92ae64da89bb023a27d47698bff15721f7456946cd8d9a128c55ec57316022bbc7698abd1812033c2ef8f4e95df1b4c2b9893712761df4489901115de2bec33d862a8d9b15cc57c84a3160253ec609401f842e053c92689970032089c11587071a9a212c4cc84eb0e061a3400f882d06fe0e049fb80b70186515c57986cd1aa6128c6894af395e6128c6af4999829e085c11587070e06089c3468997119626648774af39982336c26f8d1c8d9b1b345fd8d1b1a2e2b940f6888b21991b3636784a3160230345798d450bca54e40f6867b0efa5764101862e803f053c00f827d01ef20b41c0401f932e085c0a7924d04561c0c3838019044e353407b884b003e2d9207bc0f716de1594a2b401f829e085c1158707044e1a3400c899706e6007c08a93f700d213ac5c388cd22b1007e10b814f132e0064113822b0e0e3534381924d016e02fc0619457003e2f145a58bbb155a2f0c5df953911161b344ba53f788a23dc492693ad2892506416a824d035135363478c1921ca35324ccc6ef0d6626629f6c5b504324f62877c14f119a086400fc997118e4f64466814f042e1c1c2da86b3003d418e2208c2a9c6b1c5438b87f49ab3418c9154d0d8036008408a4bf98cf643ba571cd051a1a2e6c5fc94fb15c535368f7899d0ada4eb260cc68f01422672580cbd91ab230645808d4d03da38d29ecc6ef0cc616bc35f50c78182045280dc4f70abe22f200cc83300313ea65c08ef7196e32b456d961b17d53dc600b801d0229007e00f856d02293dbead88fa8803f01940348705003d11ce3a0886e881f3dbc1df83bd07823dc200fc6ef2b6d00660a7838105920b2c1bf8997042e089c115868d003207a4333806526020454061873f081e007a00cc473029e085c1bf924d132e006406080bf01861cfc207801f0d6a) (ReplayFast.packedGroup 6 0xebc1958e730786206c29a82490b56054430c43c39b320ebc1958e7307b239d21d7cd99005e0a5415c894911fa0d1c0008e69075e378c1e18dc1025e01fc02c8e45079239cc39f8827056e42e21e1cd99052a00bc15c894911fa0ebc6f18249028e146c73982310786206c94f43c39ce600047348e7506460f0a118c00505da08c228dc295005e0ae44a488fd075e378c4a589850e6e4d9473a93871c8a01643ab807f06b21dda1e4ce63000a0bb46e0889f1cea200c99c424984920f246cc42318ae616341188e6e88e74d1c73a43c99cc61c1c1e444439036000473482b70f290f660008e690646391415b8763065242b46f143c9805e0a5415c894b130a39c41de8e73079214d441290590ec61d7407bc0f71c890f260008e69026a00bc14a82b9129223f41d7807f1bc601641e1ce45056e563a1dec295100e14f43bd42499b3200bc00280011cd220b4124827d05920abc15c8e731c8a252402c88fd0e0e39c429e93cd07730c446e0432b8c3e14d429d8e6f0b16506a124c24907010ae600282ed1ffa090c39d8737075639dc1228e7285071d7406c42498e0e056c6e080051b320bb40008e690d66198c73882250446053c6f185b702be0924739928f0a7a31240828be284931e5422e853507563aa4ab0415f9b32198c32c829d050639cc72287950ec651ec2ab41598e86155a057c61f07b1001615c873b000a000473483b9077a3664017815f059239cc19580af0492252c4c28159000239a4002815f055e39141648e73077a366415c873b005e0ee40578249129223f402c837f024201fc29e863682bf0ef46cc802f07720ae439d80050c3e309417f8dc1079220b42738249070639bc4a4812102be051447e8e711bc614e49c441598ffe05621dec3b9000a000473482c7184a0bfc6c98dc08773001413e93b487671884312823b00c2009c35b86b30f5e028c0a580c886571d5c3aa8e451cea0abcb0342b9800a20b473b861f050322cc8bd42458c46187c2394005800a398a057c0011cd2187c1d583b9079a399c702952908a2069202dc44d04f5001617c8c7109e239ac0028e75119a016c45486571b89016e40988d8800b001473982970e6e0be463884f11cd602bc122894b130a016a057c0011cd218941d583b30792399c73b84032665001617c80051c8a31c42788e6b015e03de1918e74815f206446688d911be22a432b402986422ed2002c2f9000239a415b8c25052a3664942840b1cd613c4638400184820004722823b077a03dc73182f9052600a43b18005128e25dc0578de3065239d406cc6230c421cfc90a40af8ec6398c27a832b215a0fb415c84431b32072c0e68e0513625702002c0f71cc60a4c17c83bd000a090a014c005000239141e18d9900c203dc7318293077a0be47398737048a2524484823b0c42187c3128029008a0a042a694ab09ce009c73885731b8202bc09980d880530f0c6cc80f71cc60be473984f5048239bcae080011c8a08ec579803f02aa2ad4702851b0a6a14dc73885910051146e07b8e6305260ef417c8737048a252442a80011c8a08ec3118621291e435c73a8e770ed2485a1e1ce7301ee398c14982f9085a090430f807105b230941e183d9062913be2738e6e81ef146c07b8e750d66198c30d84ef1cd6006441088cd15d9186e0008e4501ee39d49b78d990ed208ec31186210cc619643ce87310e7e1d247398e6f0ab614ec687451b8002391407b8e75088b1da4158c82105331e743fb40f785620ef40008e4501ee39cc3b18833272609dca9a837b1b32002c02a812105da00bc14c8243129223f403f816502b614d4738851b0a7239ba07bc2b101ee1d5414d816102ca11144008e7085631f640008e450d66198c13e82b1056639cc3aa84450ffe200473887090b7a186a384c6b50cca006438388cf11bd18de0b28e708c37198c32c870702ca185c309c6190b16156a222c3bd1b3200bcac3894b130a1cdc3ba41598eee20dc29e8e70815300fc33186590152028c0ac855487b314d429d853d1cde47a473843c3805e0ef41498243129223f40008e451db60ebc73a93471bc50ebe02b812900fd0a06022861f23bd062e29d8c4c80b7200c83240298d66198c3838613278a186a000c3bd00020a0430f8029129223f402d873d0e761cdc7378e771ce6139c9978dc11b3200d402c894f00fe01f429a81cd0c6e381202dc00100b600641408029129223f41d78e6f007a062c6e083d907e2399c11f805b15e6366402c8445016e0004132842d0482398c167881d042e16441f7405b8316370402d81551bc60f0c1908e628787378c0c58dc10622294a02dc029075e39bc01e8de3067639d402d8001031637044a488fd1b320f0c09581291ce2398c41188cd15c50f0e14083c30e1201f240ecd991cde198c32c8e710aae14e409a8ac2888b04840a3807f0a7239c21ecc18b1b8200a44a389771282411c14083d90886072c4d88e05141e07346cc815515e6378c02d833b228e39d473983211cc62074165838087b300a44a0904700020a045e2418b8052251c4bb8941208e0004140818b07da2f14222418b960210b4120818b0c4a188c5c38e67074a0fac020861f1565062e12080010052252448483af1cde00f45808947123a0bfc5c38e6712c6188c31283d911d238141f682030752117c25584b1086e)))) (q (q (ReplayFast.packedGroup 6 0xe9c733801f000238840148e45005e00f4154803f009a54c412d403f8002388401e82a9003e398c17e80cb1c0a080c5b38b552a620a8c00593a91ce500f603880011c42199c32c8e69007238140f48203039a2c2201cc61f0c4a529a017c0011c420eb401782a91cd100a600f80291cc500c600f8e63051201640008e210c3e451c4a888fd00fe14d429d89191cdd00be0008e21076a0edc70293a71ced007e0008e21061e00bc6cc80011c42199c32c80311c7a381400f8dcb04ba37041ee82031cd207a40e68039160d007e0178d99000238840188e3d1c0a00b413e82a705760afc7228e691ce601643ab801f1cde14ec7c888f9208e09a41f683f112fa399a00fc0590002388471e8e05005a187c48c90bd0a6a0eac1eb8f91003e399a018c02f0002388430f86630cb239dc01e803f04fa0a9c15d82bf1c8a39a473987350062474c48c80818b161572018ce730eae366402c80011c42198c32c8e6f0ab600c429d877913ca27ac82388fd04d2020421983f119560f54733403f800238840268d990cc6196483b825b04be39bc73487451ce6156c152818a807b000471086b70d6a187c702803d1cd20aec83b8e6f0c5200fc7398dcd2b5e37041e78e670902080c42b8b8f092a2dc201fce050002388401e8e69057641dc7378629005e366433186590ee214ec2ad803f1c22370201fc61f18ee1acc35380cb007e34fc2cc8165105e0e0a01fc0d3175d00f60178d991c0a00b40008e210c3e199c32c842d039a07a401e827d054e0afc7228e7300b21d5c39a85071cde246429a9600807b00bc6cc81cd0002388430f90771cde18a458b8039851a0a9472283791ce500be0008e21005e1d2c664402f80020c3c710400180020364702400590561f3a000c0a7007200f47398737005e000473481e7000a0b1c0b080ab0a6a00fc72282850eae0ae44a5898521c61dda01fc02f02c2000473481e7058e02ac01e86b70cc6199c32c83b3008a15541c08609272208b4205821c800b0004734802f03ce029c6f180050482398c18a803f02aa0c8472282b50e65029e01c803d1ce61cdc0178005000239a412086630cb201740a080a703ce052c73182970572252c4c28315007e2bcc05491b7047614d49738e4526ca08c40af8e750ffe1c1c94f414b800239a401781e7048200140a0805d007a19641639589015604645688380814f0004734802f014e39dc02e80390c3e01148f38535246e00f47398737005e00047348e63052e0ae44a5829d130a39149b282b508e505060a581410629029e01780a70292029c00282ed007200f47398737079a092c4a48855005e054c1248e6f21ae14dc0b18e70849300bc00286b70d6618843128045053a391411d806122c645720a9c0a702c200ba053c00505da00e401e8e730e6e0f34125802f000239a40538e6f0492391414e82c702a50a7601e8e73005e01144a589850c3e398c3a4851f0a6a15340af88071ce1054e0a98de306760c8473a90e51cc5054e01780450002054c7344249805e01140008e69056a0184aae415f8e6e0a143ab8776814f00141768039007a39cc39b83cd0496252442a8947123a00bc0008e69048218a44f190d70a6a029c16382b51cc639141908de302be46dc01f831482bf0004734802f056a0b1c01e82411f69029e2b9861f014e2be201ec0d9007a3812053c0ab014e072c0c880cf2532370206ccba7005d00f606c802f000239a4166803d1ce2154c0f380aa807b036439f802f0c3e4cbc73780011cd20b3400282410d66188c33185bf007a398c18a815f1bc616dc0968af90c5239dc72488691cea1f0c4028af482bf00bc01f80d9000239a4166815383ce4d7a01ec5bf000a0bb4017861f265e39bc01e873d078e092c4a4885501b21acc35383111b821664101857910522ab428285e5177d036606c8241000a00bc0b0831481b30554017c153005e0a7406c8e63000239a4164882902bd00be195829d1ce236641578de30256015c33186b30b6e036473180011cd2054c1648249005e0ae45628ac7129217249f4432b853a39c46cc82af1bc604ac02b802f065614d41d793bd05710ebe0a9829d000a03647318375000239a4164815e8657001406c8e6306ea0004734943102a50abe06c8e63029e054c06c8e63000239a4164882907010a760a980d91cc620d40008e6905920e0406c81651cc5054e6cc8e7302a614f41958e7082a739cc0a98d99005e0a7415c894b130a1cdc06c8e630492001435a8665075e39c41578e750eaa1ddc3ff831111be37044a788ce875f054c6cc80d91cc6001409883b8855f39cc0a981211b3200bc14e82b9129223f412482af1bc6015c04081cb045d0abe06c8e63104639cc0a981210492198c32c85ab0c264a7a0a9c0011cd2366401780d91cc61cdc14e82b9129223f44a58985075e39c419583af1ce201fc02b80591bc639140a982af20a10ebe29e807f00ae01646f18e45055e42b49a387531cea20043bb40d99b3200bc0008e69052a0ae44a58985075e39c406c8e75064639141938e6b23b639cc39b853d26c903666cc83af1ce200bc14a82b91296261406c83bd1ce503666cc83af1ce204d401782950572252447e861f0eba036411d80111c8a016403f85350a7242cc73743af9b320ebc29a832b1ce60f0c1e48de30642110c72243c99b32) (ReplayFast.packedGroup 6 0x201c097828b05423932097c81316c503de00f80f705e60b6c1a380cb0c461884705820304923a5c3ce8261062a096411c812e84c328bc14188131d32201c5ba424981ee007c18c8e95063637a42d5881f2b2104be3988769062e392a057ceaf0c523a8200fc01f063a092200fc0f7025e02bc00f820309e213d413282f305b60d1c065831d1d723aac20a83cf062a2da41fb831b12de37e43d0821729362d1a097c0f7015e0c64097845f051904be101803305e602cc16d83ab0d6e1ad4255826112fe25ec4c18481071e0c7418d9075213624246fc82dd2aaa4e6c385812f049636cc1558e3e851b188c312831d1d364aac75c40f785b61adc35a838508ca120413080af08ca1adc06586b505b60e14240826101ee383427a928905e60d1c146825b8ed2096a146c6230c4231c4ae18259242903de23286b70d6a0b6c1c2848104c203da134ce03063a0c6c70c81531bb5098617980b305b60d1c06583ab04062dac18a824d16b20d441a7955504bb4e7c2554237842e08da07bc31d1c3203dc12dc3171c0503de0a980f684930c5c72f42378292089a118c76904fa0a54b0993931b3d08b63118621242d062e18d8ddc82d70aac9c9415f851638ea0a9c76923ba42b20a5c3170e96380c0a0c7690e6103de18d8dda81b300d4149824281633aac1978e4c815f0c7470c4059863a3aaa018c31d000100be41393a480533a341978e46803f0c7474d400180023884018801f1cc608e40a0802f0002388401480b1003e398c1ed8e6909ea00c46cc80d91ce601640578d0e81b300047108141003e398c11c82ad050603da058c0310052007c73180011c421adc35a861f1c0a036405884f50942122c73483cf07ba120473b831309ce31ac3148e6e8163036470280310052000471086b70d6a187c0a0824d18e212542738e6f01620f3c1ee84811cee18a466e40b181b2000471080290282093463884951c0a1adc35a86670cb239a40a58e731cfa36640f481cd0162054c593414b8062007c73180011c42050411c802f0295054e24083d71ced052e3b88e691c0a000471086670cb236640f48059039a02bc595414180023884708803081b3381401880290002388435b86b50c3e0c4c70884e71cde03641e783dd05820b0c73384811cee3664739805910ae18a429d94c319d1036601880011c423844014801f1cc619943338e6909ea03641eb8e6702820aac722842707e222cc66341419c0a036400f8e631cd213d433386591b3207a40e688b31669036600f8e631cd213d4018861f09ce39bc0008e211c22381433386591cee03643148b3103d200c400f8e630002388411c802e81b339a4018861f09de39dc00f8e630002388411c8031039a36645798de302aa187c3148af9025a39c40e5802907560c4c2c8918b0a6a104a058c03100023884189861f09ce39bc31480a90076384413e80290756064484c8979089502a62548c70805f2bcc155802f1bc5029e846890280af0a845b2403d84062dda018c01f1cc6370417e802900023884018800b04ae010c1298c2518e23664151828909ea13c47398e451cd239ac20593a88063187c3128031034600f201fc14926bd00f6018801f1cc6370417e80290002388411c86b70d6618843128e05040600f473484f518e22c3412681cd16b636641438e4500c2009c0518149019100f66e08e0504061adc014801f1cc6000471086b50c3e0f3c1ee8e67090239dc01e8e6f23a6246401f932f0a9a0b047398e7120ee201c3e287cd17462f642458b92807f187c0008e211c0a1adc6e0820300520f3c73386b509020f7473b803d1cde474c2b98919107605ac11b8033003e398c17e83ab1b3204bc06e8905120225941c6838b08c20fb4735879f003e398c6e08d99025e378c02b80b111c628943008166807b18a442b8b8f09162e7a018c01f1cc6370417e80290756000471086b70d6a072c0188e050066080c01e83cf07ba113c73384811cee05acabe883b122e24744948907071a430c2308de30f3e39aa01ecdc100623814101801f1cc60bf401480011c4208e431186211cd213d4638824d04b22d6c15082871ce639143b188e4806337040ef80011c4200a400f8e6305fa0f6c73484f518e2093435a86b707aa12047338d850c3e3664097829f185e2b045ad8c3b08d2119c1128497187a310c3e6927f186e39bc2bb808512a900a60008e210c3e1894a5386250c461ad435b802909020e9423f8403082a39140188dc1003e398c73484f51c0a0efc1018b7c8063007c73180011c4208e40188af30642378a018c0011c42012400f8e631cd213d430f86251b3200c40d38e05039a0efc58f40318c3e189433386592b5100a601f86250002388430f94a71b82188c31283a71cce00a473584611c0a080c1da8b7a8053188c31283a71cce007c73180011c4200a41f6803f1b820bf401e8e69081639140188043009a3664702828904060ed45b3824f16a900c66e0801f1cc60004710937500fe0b047398d99025e00ac018403d9b82399c0008e210cca199c21683ad084e00f46cc804305564dd2014c029007e370203fc2c304c1016630f86630cb2156c2ae858d23a500fe000926d1c4100be1908e448053188c31283a71cce000471080291b32010c9ba82ab0582391473483f1075a2eec702820316f100a606586230c4a)) (q (ReplayFast.packedGroup 6 0x9f400f800100860c2412f40dd80ae007c000823d0c42189470c80dd02961d8c70b82a31b1e010c0308027018205020a5c01f0002037402b8e1904fa05ac6c782a31c2e563c0a0c3291bb5037611e86230c4237fc14b8e170ec6016e3d1911c80af007c000814101ba015c70681531bb608f435b86b30c46188433186670642380c3b4814b00b60b7c981822d227a41f41f485b71cba3e149d0821d08a61c1c114415381ba015c70681531c060c7c0a080dd003e00049ab8e0f08d60fa440988cd1166236206ec01f000208f40a08249231a4d5c146828308be0bb401a820304b60c7c0a0801f000208f48c69357050600d4176845f051a096c0af83ab01ba22a4258897f20ea4d14717846b11660fa20afc27f02bd03761348141006a007c000918d05da4d5c22f823d05060a3412d83ab04c209fc12180dd066d09861308e2e81bb090c06e857310264d8a06ec94912120d5406e4269803e000411e918d02820a0c06087a90c46188433186590e624c0c11687cb0e92412c1f485ab1f0a4fd47598eb51d62201c6a0425b8756096c70e8243128e258c25584b109e222a4134428d8ed2054c11683ea84d33944130c81315f5096e13e934704d109260a082fd04060924130827d04b637746f082950ed24e4c6c5425b828200d400f80012186241483a827d047a0a0c12d822d0ed209a670e82971cb5096e1d583e907d6096c70e84052741098612482fd028200d402b801f00021ea411e83ab0c46188413090c3120a241c83a8963268a38ac70e876900b61cc422f874709560fa427890cf1c5d09863d4823d0756188c3108deb1bba3784121876900b6251c398845f12c61d1c25583e909e2433c6f74249803e000411e8283028200d417e8249075609fc121894912120c846fb873704c222a413486b30cc6204c46687f920fa23742db85eb26c509a617e831f01a909861d586b30cc60ccc2788def10262bba124c3211bb9016e3b487fb002a016c13b414b8ed2419c2038015288d05060a0801f0002052c12482610315092617e83dd047a1ea41a386210c3e1894331865904060984124830916e20b9c1908629002a37cc8e9891920ee476416091cd154d09261908dfc829705040a5828d003e00041ee83cf1c06098410182fd0492117c134428d8552584a134c0331cc2392c6f083bb218609764848968829705041e7801f00020eac35b86b508fa4d5c13482fd029639447018e4b1bc213c4019820308c2097486142698f5208f431186210ed21cc412c92f48283015c0a08e9d003e000417e84f118e208f43d486230c4209643988769063e39320a0c01f0002015c18487a9047a188c310918d25ea37ac235832107ce39343a7814080af0bf402b42618612463202bc0570462007c184800084930c2497a418b8642376a0a5c31f064237ba06cc2870542396a06ace0f21a237ba02bc42d003e00043d4823d068e035417683eb00ae08b43b482d11f1e052c21683e3003e00041d5845f071e11ac0c580d91bfe3874717820307e62d5a0c5c94712c6092418f818b1c1d0926701818b89ea080c255414b868e10b400f8001047a1ea41f5805701aa08b43b48f8f05a20bb401a83ab26ae052c06c89491212062c19090c30406380a0c5cddb09ea080c5ad40d5885a03520a5cddd0642387206ac01f00021ea411e834707c60fac97a838f080e015c17e80ae80af188c3109226803f007c06a881f00ad03de1458c56815f0b447c78c2480af03dc11f801f0c46188402b80af0f3a052a057c0af085a007c16d834701960fac18a824080af02bc02b818a84831e743a388b30fa1015e05780d501ee08fc00f86230c42187c1eb8241049a09643ce82830e621da410180571d92396c1438b610c523afc2c591d2848302bc179823189ea31c20c5c0cb05b60d1c27a95c2815f035407b801f05e60b6c1208249015e08fc1a380cb03160f3c18a82030461062e71582030462188c310824d04b21e7440a82830e622d8c753876905163932057c0f701aa08fc00f82db068e032c31186210ffe02bc18a8259079e1e7439883190ed23a747268efd065a37aa057c2f30ffe03dc120824901aa007c30f818b1c560c6410183d71d3a2dc477e80af1bd6474c48c81250c022a9a0c5c7ff079e0c647178efd031509266ff83cf1c190906124824105b60d1c06583572b85096e1b4824b0e763b22124c24101aa007c16d834701960c5440f82f316ea0c5c10182691c1908c640f8b74806b00d40198dfe825f187c33186590461035607b823f003e032c35986230c421a9c06a879d025e16643a4825b0e6104be07b823f003e03541418e1505e60b6c065861f0cc6196409785791c2608c6a55941b008a1572097ce15047e0a0c70b8807068e187c3318659025e0c5412683cf23a638347098555054214dc623412f902631f206ac0f7047e007c17980b305b60eac14180d51d86080c09783cf1d460a845bb824d16c904be1018033068e032c18a8e3706d22524409890916ea55541b695c281ab03dc00f8203016600cc09982f301aa241c4b1890520ea032c18c812f0462201c4098b74846308fc141879d07563ad440982491c760364121827f0462396a124c3ab0e960f3c3e88ea7115213d4259412f847e0a0c3ce82db068e188c3108315049a09641e787310ed204bc18b8e5a825f) (q (ReplayFast.packedGroup 6 0x27644c889cd21da10dc0d8887b2a9e13dc19194f28eab3c7418a8c2484b71fb4a67418584b6061458647478baa4c9a06ec0dd0e6d1cf6ab886fa81eb4aa42b280f48e6f2c848318ca68e1f03bc377923a8cd719ac612470b8d120794acc47098c3e4acca5c46139f9a0bd43094701907a221a07ac00b002a03d231bc2f51dd5188678d8ecf039a3cf230dc89b0901184e7e682f11f4516ae27e84ff0b6a03ba2c6c3950e0114de2da918d244616da28dd26704bd141e3c0873089e31b2c5fc44ef9f160bc47c642f985f20bd47d944b3a40e20e47ca44ab9fa60bf41788f3a8923187caef44738e4222149044469a21232aa230c68908c1119e087933e88c31b7c85e92872c7d112e36f864088871e7440889608877003c0bb891a886711dc93b8f8e8843007400780ec88231b7c7d742e9a27e0ba2094c347026a04a4789440f8e8a1e3a203c1af0d023ec21fbc2db068509d613a842087e741cca0e838f04eb1da413a43d988ee4e4a1e6c7f91c6a48f21e4c7df22490f1e00e931287870444815427584ea09dc44194ea877b06eca7843b98efa481a1dbc68f22710ed60f481b904550ece1aa84bf22290ebe1d7849b090a2e521d7cb810717122464e438389122e2a1bcccd3201233421b7ccfd201233e21b4c1a51e920f920fec2e724460b940fe86be866f2fb419b84cb09aa2fca19bd4bf17dd0c9e19382ba86673f94632432b85ca415c1734327888210d459143199c460872188c6df27cd02562298094860737ec830852085f710dc935892519090bce270920c859b030408c42bb9632310421b8c2c85731d2c1878cc90b160c3c48c9077057e157215ac71527710abe1cc884885471b7487c421b80ca086a14ec6e10b310a564338f02852749cc33c867d167d0a3620793831edd0a06342922c82b305643ca427fa3ea002c9574273967e2cdc59d8a89167109a62f785b484c309b4214425b831205fc5984249801a46520c5c1bd2aa210aa02bc18b00ae125c124424b88ee10aa124c8a1193a015c253818a830b06145cf418b9702015c450849080af062c02b405b80b610aa121c7430e823b9a0c5c18b112a22842478d00846f133ca7d423180f2150a0c5c895197101ae23b806a829735b41108c108283225447040dd887610f458c40d580ce4b0a053c3151e3a324202dc4510821015e44a8bdc807b189461f403587820efc4a6402f889e07a200fc03d00ae007c000823d0c46188433186650f46016c0178035219e062c3b7945d07d500d6311861f0e1e0fa2017c05b075600bc01e80350282029c12189491212251c4b18057003e000435a861f0cca233c06e80d51d723ad476d8535045a03043d1823d01961adc35a86210c3e1894191905305ce394422f847d00ce052c2028273004e22a415a805311b21f14a0d40dd875600bc01e80350282029c121894712c6015c00f8001064a0c9c70c8df9040613c406e422d87d622cc3dd405b80ae199435a801f000200f411688b307d60fa40c588cf104a016c3b1802f006a050405388df04621c1c18f8e5f1cc2395c278873b100a04cc1b742319d720c8c728418b8c4618940c5422d904a1cfc35a86230c4a19940b583eb07d22364467818b88d6100c1d4416b8c46187c434414b8606383a06ec4ab08be414a053c03d00ae38fc0b58e3b100637fc017818b014e080c5b1882b0f8a38dc0978b5d0af238ca053c03d00ae38fc0b5801f00020ca46ee80dd089a052c311861f00ce414c13d8715064e38bc23580a681bb0d1c1f182d1219e03720c5c03d00ae38fc0b58141005e007c0008c25065237741a38c7109ea13c47158e2f089a114c4ed823705a505ae01e80571c7e007c0b58000814f029c1f4416b80b61d8c0a5c3231c39050617d803d003e000417680571c7e550c0a0403d85fa05ac126803d00ae007c00086630cca054c3b79543055208c40a5416b805e007c00082fd061230920afc3231d35052e75583291bd5029e4598868807b007c00081530ec60c243d182fd007a380c204818a805f015c00f80010c3e198c332827d014e05ac14482fd005e054c184876f1cfa363c10188250502052c6da402f803e00040b5815f04fe0a246c8861f265e015c71f8dff0f4609f406586b30d4e08b40178598845b080c30f932f1c662094ae488b31c824e943148e37100a2f320b5c2fd02d6029c701827d00ae007c000861f0cc61994184815320ee1dbc72a882520d622cc9d88e6082d7029c13e861f1c3a0bec14b82951cb636549978e5502d615e40178e5682d70eac70e8e0300661cf4125894910aa187c28289e30a6a39848c8879504061f0c3e08b6e82830ca46ee405b847a188c310805a81bb0c9c71740a7828203741d582fd02d61d8c101822d04fa4e441f682491c760a847158405081638a40538e2e84930fb414982971d4e10142058e991d6a029e23084f1014d08b61168297052a36ba116cd91054638ea0b5c14104fa015c00f8001272609d4116816b0816433c1f1422d845a0c9c71f422d852a0c9c6d9416b9c5e0a546d14141803e00040a08153847a188c31087a30e961cc20a0c0dd04fa007c000861f0ec6050414f82a31d4e0f7476482fd04060c2483b8b710c523afa0a0c76301ba09f400f8001028236bc1508d9f05fa080c1ee8db50612052e30f907716e218a46d341418e2a) (ReplayFast.packedGroup 6 0xbbc22d8837085a5734add8627045e021c048878d01de450c0df88e10c4e027c048878d01de412c958871505be02ec06381630a3e0a7415a478d821e465c338816315864c2c95e42ef9f1e0b4415d8c57185a0d5c25f8fda84eb0bbc02b878d16d213ec27191b905661d7422e8bf704ea2c1c4a783a696d31e345b48b6b96ba43fa5b4c78d05de573417984e1045e053c58b875d2096043c8099197074a19c40b28bf7188a522a3c6c2ef0f1a0eba512c18116411e36177805709c207e4add878d16ae050458b84590386238432f866f10fa22041178151144a052482d82cf0aae16ac80790bc8f1b07e427082ef00ae1d743c690ff045e043c825847e967b173c0c08e428f1b1d740fc84e105de015cadd8627200e11640e1822f167a412c08791970cc219c4561930b16d245dc3a291d329321e325b4c75d2096043c8cb8e49021e0b3c048816325792cf617784e103f2015c23f42ef85de2cf45ab84fb16c72c5c5aec14f045d2cf61778b5d09f6138c0e282b30f2a0e0459e810f25723c2a159c2c905662c1a5aece490eba1384117814f06e205948cb86712b9a412c622906685df0bbc1174b079106138c63a44fb891232fc59484fb19f90bbe58382ef0e8a18d43c78b57110240042448cbf165233f498b8c3085df2c1c3ca82ef021e2d1e72493e485df2c1c5a38b3d05de22045b14b579106138c0a04a25a002197c3378881029205445124b47960e2fdc3138b4729fe116c58b930f116644ca58bcb1720012d1e5838b3d8eba4b4c31a4b0796ba2d1c583810f27ca4f3ca7f905916ae220459e4b5d8c4e0a4c11d8239151e28ac9eb8181013e402416789d1089a24949358a5e968f03bc5a38b5c96c7085c0a04b478e7e2c1c5a388e1112a1edc8dc8b62968f041c0eb8b4696bb2c1ca7f873f01de2d5c5ae87a316c743ac59ed001167905060a088ce96bb03bc5ab8b0729fe573459ec8e10f9a2cf25abc73f160e2d1c3d190eb20020b925a3d5cd16012cf62448cbf165233fc67e8b099be233c2583c627160e043c59e823b0022008c11e8a2b1526068c0c0835716112cf6583810f0eba416439f85f51e16408c04f84ff2392059c07288cd257d2cc62448cfc962f1384339919696133d4c7bb832d1ee5120e27081f909052c1e3ae82989603122424f8c6e95f7322c92c8b1c802f005c0db91fe8e4f1c84393458f886a31ca0ddc8a10de2199c33881bb004e431416f856901c61afc24080c9072e1ee43e5858f02361cc43f985b495eb03fc2e98345027a2034132807127e12bce262956c95df10d4adf4aed83124a92571c4bf2c652b1e6738cfb19ce33ac67385cb19e51c9e39387f6958b043ca774ac3821e40fa553c57910151ca62e5872889f706c427d4615835e1854891497986ae176c406489f912e264a42bc7931a56227c59e8c1110ae131489188d51ad9215e695889f0f2625e442b489f913e1e4c69584a311a235ca44fc7931a562a9c59e89791ada35d4263875711ca227c66849798946235c6b94869898658ca42bcb3d1ada3044af38d748f2735bc42b8793044234ac60884c50946127c6b98c89044a2be4a7d87cd1aa11e4e69588571ada240436485db0dfa27344ec811d142224543c98cd1201630440dc8979091233e410f81f909c22be4b1d821c8f2735b43648d2b1202176c37e89d9122a2734508811d10ae06f42448cf9158630440f68869098a113c284838f1aea1e4c8a64ac3843e43fcb1d8af89583042c037495583da136c4aa4a5389c257c2484c8952372225c52948579ade2cf456088571a56242421b8c73130e284473688d31ae92b0659e8d2b121233442448cf9113e34ac4848857091233e44698d75151a2a2c4548c1103da06bc2649201126e24e43b68925093e195ca42842d087a11046598c51112e0e3c1268c4b07c62584ae3817b0c8a1a540e8820500e2032c2c28371044d161618a82e10b092ace3838f7c90af35bc59e88571a5624046f88d6c93070dc441b4857967a2a9c6958901121233446b6822f1372273408e8857108e43fc07c810f15661f64a0e8982956726e44e689ad252e126c6574aa79a562a262448cf887930d641e44a538fe6403a517c7df0ba6202a512c1590f1d283ea6c8527242248124f9d3e32362180a4f5c87f08492796347809d282d278e26d94fa932f27cc2c0498393061f943ee8d60930b1354a7d49839aca35c24bec0cf1f4925e67368d7492ef1ae435d847c92df034c2c0496987224ac24b2c325067a202a4b1cd7520de33424b0c1ed229d2556a8d914c92a3179ca95494f802e09da4a5c6c9248924064808bce929306ac61494f4928f0d5c3ee880a92830414436493d86ca559a48dc7b12b3524264728d2a920f114c126837323ca3ed40ef9054920b157c7364903897e099c21a8367130e263c8768ed922221bea480cd511a562394695849f0f9a322247ec0ff1ec923a6066956691cb128c6b948dd871e2284aca489f908e21a624d8cb290af50ac60848558d92308241cc0e1127920de16b939d05a520ce3339196905f130c3ab48298dea22dc46f482389b6568240ec69523f1206e04e83b6900b280c21b8a068f3f1f3c3cf4803862a51dc9b947cfa126429a3d7d2d523811ca6341807b0e511e7e96a8997268652ca3bbc6d921f11dd603486630d7e4f64adc47579372)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40bc0f594ba906306fc2048895072219e436786fb13b226444e6895b002606e410f84e103f2465cae69487038603e416d82df11a20d7441889070f9a25f46ab49078cf21b3c37d89d313ea276448a89910bce404409e80710f9a33344818c73189e10b41269186906306e4270919701f2087c89b8add14522bfc25f8c73068620c43ec87df23e6247c57b435d86ae0d72204c3910d9e06fc25180130c4e102466b88a1043e13840fc8b030386240c62d890711c10e4666981bf094635ec0098b31097e2a4454781b9226e087c27091972b9a2bf41c888d101f20b6c16f8d790f9a3554808890d1226256c4d6898d0686498c1b387d91ace31548f9891f8226197c04a8026837f128c00986cf037e19e458086fb13b224540dc821f09c2465c07c849f2b9a44146488ad7244619944688e09191a404463f48dd897e335a418cadd086a2b2a20cc7150f0e10623ebc21f00250e461aa821f15f90ce625c84bf197d031e79f8f4706723ca204ac1990129004e1c880c70026234c149c4a3093632e2063c01311aa004c251829309461f5c063801309be507446987d9183635fc1ab962328561314216893b20e631a44ae826505b60d023ebc0c70026234c199878d89c60b8a20ec6271152214420e40c7818e0e461c8801289f7172c4a0439191a60e4217dc0f90fb22c5a063c01311aa031a149c8d30811031e00988d3030219f42518d7f05f6335a009c4fb00260a4c02b80c7102646e2063c293018e0c7e24d8b20818f0a4c0098229018e163c1d740c78c4e0a4c0d28459200e06047bc80c70c4e069422c90070452015c27081f91f06070c18f8f7485270a4c27d4615983602b466b42938526004c2c7878d0c2a0e0a3c6c88309c6071490d86bd16ba087230ac0130526031c2c7c82116c50a4e149822889f7004c46884a3003510262448d0085270a4c27084e309f50e462518b428707122459442938526004c25188d116850a4e009829311a20b8c199c48909463402171c1c511ba43fa149c1810026189c14986cf018e22840fc95bb038609d437d9071139e2744425877d124a38e4953833303a249ac92c807114c610b419382d70f161e1c1678ccb18be0b8c29c88311f0e4c947be433383622344177c4a319ad09d625188d11af5031e13a81b1086e031a13ac383197d09ce2448bf48027004c11440c7a4b22cc200dcd7b1686185460d40138c4e09cc13a80130722512c27188830666053c2c7401384ea10241c0839104ea053c13984e31106189c063801b00260bba063c2731106138c0e288e1081209d41bd8b57018e056c3e4889702c21e34a498627240a403c3b48767085601bc1e882ef00a614042448b2919fe33f459e8cf68f1b2d5c0e284e31106524c5838769215a059413b800b00364afc1584409872208bc204814f04e9102613981c51106138c226842507262d5c583876904ea4224a498627043a08bc35d837105de004c4708627056208b45c88f0b02f6127c6458c7f23c631ea13ac27316ae071427188830c4e09d41c884090b1e4d1c21583cf160d163e5ab81c509c6220c809821d03ee238444b858f079e10ac3b4879d0e963ab22c7c89709c62c1c3b482770016006c3ce874b211d1026199822e8723031c1d74333838a524c129844d084a42241c882ef020e043c077802685df0714a49821d14161aec0778d9d1e161a4213ac22f066609cc5ab80c704ea0bbc9ab93470292050c4e5875485df0ccc1398b57038a138c4419493018e09d4809821d03ee1fec47083af112e102424f8423062a055417789cb14850bbe47082ef294a403a204c27311062d5c35d86b70666071431386f10ed209dc03686750d223c2c14c4333845e09cc0e284e31106031c13a8333020e043c07783af29261134212896905b10cce13981c509c6220ca4980c704ea189c809821d03ee0ccc16c844d075d0cce04f92b10d223672177d163062909ce27d80c7818e2dac0638b6309c2031cae687a904e610b422d82ef045d0c0636790d3123e4a9a177c3710812465c0d682ee84e708bc06395cd0f5213840fc88a1038609d413983010812465c0d682ef093e0cca177c49f15f509ce0b082d5029e0c9c0b08347232e19840d6867102ca15741398b3f16822c8c59b84bf0bc2528a139c18121a628644928d7919a631544c5858e818f07e427088a12b7609d406381c521fe08bc46e8107021e042c0a480ef216a09cc15ac45d2a8a41a2139c1f909c22284063822f21fe043ca0e8b07227a11fa063c1f909c2228413a80c708b2070c1178273162e052416b8ee5093630aa139c0c704ea08bc31395cd09c211640fc88a103860bbcadd87d70f521164177900705ae010c04382730f1a0b7c0779161228509ce021878d280a098a063c1f909c2228413a81c3018e0ad41398b17045e052416b8ee5064e2c6462a931118590ad622d82c1106d09ce11782752b9a1ea406381f909c22284add88e105e60e5413982b50e2a1c8c28d825705be009c8b0810b232d0ad6825810f232e19c4561931c84e70bcc1cb87a90fb213840fc88a1038656ec3138293106e094c12a824d00e2027c0aa81630292147c91182e7232e0a7401081ad240a09cc0c081d1124a274480481bf893e322a063c4e103f2228413a81c305de116c41b80c7045e052458b40c784ea13840fc88a10386) (ReplayFast.packedGroup 6 0x1e64507838f2012273c3be89cd023a19e41d586cf131a2a5c54d8a99153a306c00d820113d2193c93491cb089e44dc3ec80f9160635ac3eb85fb04ae389a3ccc38f2012273c3be89cd142219e437483ab0d9e187442384dd03f22a5c54d847d040222244e088bb117a1e6443a887910ee44acb1c844f16850fde263884709ba43fc6bf8c6901f20d5c3ee83f68673277c63741bf9486291c19c81bf13bf1f0c5074339898e06fc80489cf134a2734508811d0946127c1d580130d9e319419c89df0846293c5258117140639b445f8b1d0d3a22444478c8d0fc606e432b821f0f8205ec1018ad718fe539c801850318f506fe80489d91322273450884a307561b3c313898d19ae2a5c54d887b0986045c50188bf168622444478e6d123e1f8c6bf8c5b0cae114c126837302f606fa531c49f0f86322a52dc1df278d291e0098a4711bd1f5e3eb83e4948f127c64584a30f8635ea138c2e105be1cc4013888504e11b3643186cc86930d3c1a48be510ba2fa2522c1ed03de2fd23ddc7bb2065045e24481169487004c507849f1926128c3e18d8294331a3ca104a0f8026237a506c17b124527f60cc825707c526fe2ea90a89247026ca0c4201a012273450886cf0d42080445e88bb0fc21f8c43b86568ef721ec76b42338ef64a8c041416d8bb201e497b41178dd219f430e961f0362045c21b887b09860c044908923124a26fc27c873921da28443be954f046605b41fd49f9888227524c6c49f094632424b4c3292bf1253e43d9004926342744f889f9142224c445e86a121f525361c68426928344ec807492f812249523adc7cd244638220b6c75b02d924263708eee920f060424d87dd098e19f4367954b117a195443c88770d422244b1c89bb137a27d447b8933128e074409895e28a8b177c33d80790ee6140c97b91290a8923062f58565267609dc296876922b121761268c4b0faf41241f146a38bd645621c6c67508ee46920b6c83b0cfa1ba4367861d2c72214c44889fd118224a43cc838d02da1a8a3ddd2251dc11c4e08b843727e5195e80489cf0efa19e44a687130c59082e3ee81ed08be082cae3893b111222444ae84fb084e09941a28341020604044ac82dc89f7071c0e090c528990e2e26486470c8a082c80a954a835b13240f686cf030219f40d792811f2a110449b8c59148a291c3be914f035a571a1b7c6550d42452410280710196161208bc67d022d06b643c8877112258e2009c49b0026234c27d4013893606b41c587bb035a2fac26281ed14ae296c3eb865700261b3c1b78a0d245e325c0de888311a2137ca0e8cb70fe6127ca418c61085a10941ce900e8faf06b43e5c49b19691eee24d81ad0026195c65a80572012274c4fa87bb11a246e465b87d906ae087c56d85e710151eee0d68cb52012276448a8991139a256c00986570372325c25f87d715b60d5424484f7193a10b452982f32b9a03e416d83430fb223448008cb70cbe21f42f38fff29ca513a32bc49b09f706b4224c4a319710dbe24d81ed035a32d465890091852472a0d6c1ad11a613ea0d6c48909f61eec22481ad00261424313836f19e2276448a849f0cae234467f46578a1231bc67e85dd019e29b40de844f11064244808929101fe2fd44848cf68893004c0d684490a120e42224c4fb0f761224224453f86ae0d3c62b407d8a821dcc03e44498cae004c0d685090c4e33f41b78cf1139a27444ec811d134226444688679002606b42848a6b14ce07b422781bd07da0eac0e586cf19fe176c26291cb29063b4c900932319ee040c08081b30f9605ec0c38a9511c633bc4b985030a7e11223e5d1e31c8633bc280868f013a17d456a47bb89f6004c0d684890a12127c3e68c6e8caf004c0d68509043e09ca318c7ef221113ee00981ad0a120cca1c8c48915c106b60d688d3072206b400984a30666335c1108c1b201624dc49d811d0eda1df44d789f5130e247c62d824d044a2c0c1aa865708a6088460d81ed0d1a189c4c28d5b0db213ec318817b0f7518c63678205019618c227dc5eb0bfa35ac27d8d4e8c63114c54e8a990c4e28bc6b585650b321eec28081990c62515c4258e39141d195e46a8d7e881319ec49743b78f964d621c8c1ad06f3127c2518656837f106435241ad837e12240d68bed197e33f4ab68bf4835b128c1c881bf00261b3c31391370812334c52f8a6306f22fc466b8679139a27440f684c5141a20c408e89a1239608348fe9201199e03e456e81ad0ca61f3442e8ccd185a0d3c27b842d076e298c52f825904ae48149f28e27199616fc2fd85030a7e33521dbc3b702f60fac54a884b2066332a1dbd1e3199602745a383b68813128c1c881bf00261b3c20486790df627344ec811d1322402c60d8831123e2f94483822a923f12fc1a79524920f290451e885c8813004c2518391037e2a3c5488d7b1062102442e822a881310241a78c5490bb114c12683710136479492a826f201d20c642e8e388813334c60a8aef18a90e460df849f18ca2fa45798c8a867331948058be8837f0e440df8409106223443eb83390cf21b3c37d89d9122a26444e7877d0eda004c0dc835d09ee12242168cbf15c233fc4818c31049a1f3467880cf202203e407f8cf7120e247c0bd939729ce212c8198cee923f49d4770884b119633bc987868f0c4644ba483d013043a)) (q (ReplayFast.packedGroup 6 0x6c0e7868d022e048405680130c4e0dbc251835507ee113c1c7822106821b345208a3d1136235c44b8c170fba09ac5f2838104e21f3460585df0a8a301c2f894110c6a3faa138c1210236303c3fc88fc84d706f41c7844f226e093404a82711c5a31a4862808b04d60b3c21380190cde43c21fbc01b022e0dbc2518355015a0e0c60d8bf111ae305c3ee8e6d143e27d43e68ad318150e0e00d8221039d0dbe1bc801a8683088460d41cf839e045c0908207044d073e1a0838306de0d0400d848911ae33fc1a0836f07ee122405681170302073c618835514ce29ac00d88a9098e0de41fc87dd120e093422686cf0c4e286c50f877d122625744fa9207254e2bd4425850119ee4e5c1b480410f9a50045738cf0839f110403a81cf13a9108e46b8cfe87f3122465f43f786820eac05680b507050dbe199834186de0d041fb8b11108e2c8a1fbc341022e006c1bc812106de235c1fb8847044d0fde0c0811702420d74056801b0c4e335426387dd0f9a3334b0585df199e509c66594110ee224c21a0c11700360de4090836f11ae0d741d580ad00261b3c26180b506822d0412687dd1cda286c50f8a230efa244c4ae89f5132231cc2168af516760fe40bd83eb10961f3459c85df20222fe41fb92f687f3006c00987cd1672033c2ef90111dc204fc1fbc0f9166e01c4813436f822e128c00d8379075602b460d8a99153a0dbc0fc84dd071e11f44bb90f7114a0fdc3e28d5b2c1635ac2fb87bf29a90fde0fc838f09ba11f444484c71afe0fdc3ee895d2be50dbe5a180b519ad0ce6226916a822f045c19c834989362b6a19cc01b044a045c056801b0d9e189c0d282570936128c1bc8b211972088c5f581ed099258947ca84f501ba24dc1b8876d0efa1f3455995e3254e15e46564257831228920d6c49b17d5045e056801b0dda004c367848909460de408b8a2714522b84581889b11ae2bfc0d68aa30d1a44dc1ae84c70fba088455d81ed071656944a795f9085a2b744da81bd071e225c42e87d70d9a0e0412b82711c5a1adc86283390a5e4e0433a433995762bdc08d87f92b3906b608b801b06f2122457084a31606235c57f83ab015a02d456e8847098e2aec1ae95410966108c2169458822f006c11280ad022e13240f6820700360de424480130d9e06b41998b2909d25894a1584f5088224dc618876d0efa0dc43e695e3254e33c42bc9634835b02b408b84c900360de425181ad11ae2d0c19c96250882316a0d6c11706de06b45a08c570882588a0d6c01b015a0eac251811706de06b41a483f9071e14fc0098ddf099207b410383790d9e189c2118a2b0fba0e2cad295f9085a26d436687d708d2212c317862b040614043198b3b0ff21854082815b029e3c5a319c84b0c4e17e43e68b3917f22cdc3458c81247a0524747901e8c2b2cec3fc81051e8e050c7b2446984ae226c1f38309260e43147164423803602b426481ed06f21b3cb128f95088224dc49d876d0efa27d43e687dd2bc64a9c5538c4e835b06b45a143f996460c9cb11436f8756045c1a480ad099207b400d83790d9e09f41b8824d06de0e3c2269407109612cc5a0838b0fba2174afc89b486df02b42648207093e004c5918a6114ba33542758961035e12cc1ab8fa110f221dcae390cb0e7622443194349815a02d44a787dd16810ce61038b430c2a12cc2269458822f006c112801b06f2128c244811704462fd208bc01b022e235c19c4117815a006c08b82231622305c5f2844113aa261c4c58a11124a552c32a90d2868302b41f680b5064e2d0458c890513a9045e00d80131bbe0eac05686cf06e2093408b81810cfa02d419c8341044611341c78897280e131c51e8c1710ba212c3ee89b5137a284449988bd06de552a1a0c22317e10ce61118c1a84031134a03411784462c4205ac4a3022d02b6009801b016a3074244849b09460de46818cbb1b06235c6c080ad168a089458284c529f61f346ae40ad802602b466c838f098a588c259842d0882212c6258c5c816b006c00984890936128c6818cbb1b06235c4238d8119b20d5c25f871304422d1200dc01b075e006c52380b51486126c24f84a318c22fac65c89e90fba1f0c65b41bf893632ea05aca470036004c0fc849b094632ec65c84c72012226c4e6895b037e02d426e90ff043e11fc07c8adb05b60d541a187dd196e1f044be8cac816b40244e789a5139a2844009849b1976131c2518cb914b229543678c97016a21ec5018e6d043e22fc34e8891111e32dc56d87d90fc61f041aa8657195a080c8018fa50a0603e423441bf948e006c009849b2012273c3be876d197629642518a55098e080465c849f18c21b3c31381a5164206043ab92a72bc6325c26e90ff0f9a08bc65681510af23e1a05accb10ef6325a00dc48900360ccc24f833880ab1f0c46f401b837e291c5219009139e1df433c84a3093e1224367838f141e131c3cc801b117606f422791370fae01543e187d9047240244e68013084629445f483f904a6193c93480f92a0e2b5a02ac6cf2012273c3be838f0cf21f5c11c889b112e131c4e68a1112b60eac00989e9117e22f45208a3b147e2fa41a4887510f221dc44886cd04ae109c32b827104ca061c0be8e2d068a0d0486280b505ba01544ac48bb9486128c52381bf098e1e64114401b9486128c52381bf098e) (q (ReplayFast.packedGroup 6 0x9d46b68c1112021b241198cd1089e0e3c4738d7303da2a2c5469137221e358c24f8c8913fa042412d889e8467284c8cf823284eb09d415a81bf1936128c6c142b5837e09d408f850904560fe40df8c9b03420dd415a82ef0946306c62d81ed069e10d4a2942b5833a1a2422982b487f306fc64d898c84eb047c0df81a1002635b46088d7512021b242848cd1201604744c38233939a15cc39e86fd23d619dc33f85c315f2351c6b1809d25c6247c628411f837e047c45b83110342004c24f8c8909461f0c6b9411f846606fc00984a3023e35d464d8d82823f128c0fc81bf0372047c0d080131142138410f95cd2b76465c46880f9131a35cc54e8b0305c21a240ce827506aa1b744be8d5a8623326c46d42758c3e1dd414a946e846709d46be41bf845206fc0d084250f86127c58e41bf891206fc21281a1093e1f0c63741bf86221bcc119801310ae187c0fc90ff045e03e408783f9137227344d68a11084a1b7c423889b0d7e15840df84c1093632c2260c7e52b4e3b5a212c23311b50fe618884a31af6211c3e54311862208cc0d083f90f86127c649882f18c90fe653181a0862308cc18884a31b0620bc66b4233845206841fc81a1046623443c68292846708a411781a104660fe64688332846706841fc82750d922284270858f03f2070c46884251f6e08cc37d89d9094626441e884f6846704843ff86810cfe2c8c59b82671632027c3c58ef304663f8a212c4e1114207e446881c3069e128c4c6829318b60c7e27088a103f256ec67295cd05e60b7c1708395072e4ac418f43f98342234425188dc87a32d0c21b8cd6868b335c2608c1a863f56ec41b87870a0d09d613a81a08623128c6bd41a18342237a171c0130f26126c2518cb7193635fa02dc05b0849068617180130f260684470830b99360eba171c2e30616004c3c988e1063e0b8c0d08689068a06f444184df283a2a0c7e0949307a20c44902849b196a2faca918cb1098a173c37343d180261e4c0d082e3063e23841a2941d0c3e1a2453f876709be06f4441949315061b7c378819b07a21fdc81b90c500da078421443d18c3e1a2453f8883037a44bc2979494868b1f2c24d86c917d6295c64b900b12a2047456d89cd0dfa3f7c2ed8cab230632b218fc4e1114207e4add81a10372465c10f82e30de2004c3c986890c3e238436f900d0d7e1dd453f867510fa0bcc7918fff07060c44a0942e380261e4c0d08c9b11c10ad68ba824d013651520d0c1a10451082e4329406834308bc46f820b075e082c009879300ae238436f900d056a0c7c10581a105c60c2e24d8cb685c70d1417142b589c207e4add86f30c3e071487f8b570216041c087814f029240dc85a87f70ed21d7415a8b0685c7126c64b420b91be004c3c988e104160b8c0d083f916ae1f64244849f19fe2ca463787cd13720d5c67889d30bb64b42171c1a100261e4c10583330912127c67f8b2918de1f34584420b8de6187c0fc84e1114256ec47086df201a20c435f95cd0eb6488c92187c9021e481458b41a19662068466984dd11be0b8c3e541a1967e35e40098793086e237c1ab84bf11c21f2c45084e103f21bcc30f86df0d7e0bccae69223060a0c2c7ed92b507a23dea0b4cf951272249449b876d035e571c34a81ed02f606840e8820502d205cc015820a8a8b4acc63392d50b0911ee820847b0e6114fe08493e489d3033c2ee95d8897b10dcadf44b392d2193a234c5c12301118e0cd8ef08893431481b4423898620121fbca071cd90e0eabc901286df01d422081d4868b26e45f387da84e7118c81b4271a08245e208bc5c3022e4a5a135ce6d0abe31ca0e7c7e515424c7a0d6c61f28ee428a08bd1d10df902d62e288f4815b16dc077401ba12a1f42009c49b015a02d426482070026045c090801b094632e41bc88d70f9a3ea205ac1cf0026006c05a849b04422faa05ac49b002606b40fc82570c4e0694135889b00361b6c05686ed164202d42638c9706f2137487f88d71c1e32dc35f87dd0f9a16c47c4426b8936004c22441cf875e004e00d826b06661224211801b022e048413880ad04d60ccc13984c924d2261c27b842d03da47f449f8a231276257407d8013040e13a40e78e6d0fba552c1fc834510ea06f4a86427391ae0d72135c2710036045c056837903da073c346835504e6113c0de836f11ae09ac07d9269121a24ac3e683831aad09ae1388117015a278c00980ad022e073c00d868d04e20de41aa827306de226c46b8897089e0e3c36691a704d61f340de81ed040e47f493487dd29a624fc4f882db1446251c716954b0bca1adc43a912f1a8509ae0778207024203ec08d87f9150e1f7413583811ec90dbe0e78273037a113c00d811704e202b4251837906aa07b434680fb24d22434495836f1afe1f146ad8383819e43ec540813686df004cb13427384e2006c08b80ad06f2132413988d706de3354a7d87cd19990dbe138801b022e02b41bc88d706aa132410381210c4e253c8cf81b52b7e1f64486842d086a1f7462b80fb0fca09346b487cd1aae033c9679409026e05ec2ec807107d6352ca0088632042493485b4273802609c410384eb0036045c05684a306f20d5426481cf0c4e335c07d894f2b7e1f7421684351afe316c126837308323d7c52d86a484e309c41c182728683130c25e8cbe84e3) (ReplayFast.packedGroup 6 0x92414981bb1136047c36b861f014e1bb46668cd919aa1b4c06789e30fba177c5f881f90d7e15844cb4249849206ea171cc730442401a149c3ff03770ccc14981bb004a047c05384a31ab6033c1718221014e335c6c1887b098607e45a183d103620d54b0583b310d2201427b8d6b070a353c444898708fa284446c8217117e1f6488442e39ab6048436b86850c3e138482b88d50e0e2374a228d7f0bbe3d32149c1bb004a047c05384a306660d5411088dd03f2335c09086d70c3e0a4c5a183d11b0621ec4028ea5111243e46b5429383f21b5c30f88a109c243e41c18293258e0bca149c6ed0dae187c0fc88a10d7e159c2b484e12b76559434283df22c2009c8cb8069209e4bf4135c867286d06ee012811f0dae029c177826b0376128c1498c1b068a356c7f681ed2016033c08e898706ce316c22994fb2bb20b8c2ec83f51a9d06ee177811f03760de43e282e28377047c34282ef08c609ac6f3802502420db4251837906660a4c60d8a99033a44dc80595bf09e624ec49f84351a9e244c5118c5b0bca39b49158d8300e206ec4e442ef89d20092135c0a705dd009608f8025069209ac1108aa284d70d242128b05014e2b741ca8437037e09ac57f4425872a0ffe469811e86930d240124341896e0d046814395804a127c1a4c223023d071e1ca9154804b047c0e38025193608941a44025838e029c08f88d7084a009456e8aa306ba12f2012c0a7023e071c21284c511ae009493c900b127225b446984691b022d0443d894f086e0ffc19195be88d3047c05381c7084a0094469900b127e288c93c81ed285e39b421b8b44804b029c0f6811f11ae1a140128a5f19aa2c8c932942f085a401c193848906f22194a4683710f9a09346258cbf1bf6067c1cb87b724064864a80442591ae2fc460b8b11086e31cc4c38a111cda10920e3c469038e127e2518b0288d3029c08f846911aa128c66b88dd18360f446c1962b2b7e0c8c4a74469957a029c0f684a31afe0f44a2f942e87bf067c77842819072059a0b4c1952215029e0098169014e23920e3c225023d029e08f80a70446071436b81690dda0a0425184891a0207e487f88d9110622843ba904e814f05a42518281014e0ccc149955b11b1029e0b48a9d1532029c08f88d90666071c14943918eee14bc86241c791420c2c26f86d70d0a187c3768391038e11a41f983df0a2e445a234d41d09be1134839826d05310e461c784df11060e2e502838d08550c2e30286d70c3e15943bb93eb03f620e4a3690c48503029c08f87c506f1029e053811f0dae187c0b484a306660de41498a99153a356c6c184df283a1e34284838f1cba235482b8c6918362d0c4bb81eb1afe0b8426289f3035e53ec6b5942f16061fcc9f5842d2205029e14088b702d2128c6ad88d902d2128c60d81ed098e029c5818355019e03ec93495d9130e243449585d909ee04dc87d8d4f085a01c40bd91ed044d029e0b484a3183607b41498333071e2a7454c811f06f20dd41128b43035e0c2c50b842d0882316c9bb824d07c6065c880916305be029a185d42b127224941498333071e047c1bc84a309ea0d3c62d824d089a4cf41f18f1f02f6353c341911a850305a408f81c509460ccc1bc829315322a746ad822309ba07e487f838f160611f4634960b114a228c16f8d6b2346044c39888672845082e1c7912a82d3047c009816911ae1e4a0b4c11f08d205a408f86850616009430f86ed09120de42608865291a225c0cf88d31bf62a7c681838f04150926234811e82d3047c234816884170e2c9014169823e0c2c12488d7098e1a14012861f0dda082c244849b06f20e440b48865291a225c0cb819f1bf605ec140838f24060e2c11c8a3d267a10b4ad2438b913613ec4a042818fba047c5228bf514d233c459481af071656946d886d313e61104490892b19ee30c40e882050bf204241b8884e82d3047c342830b004a092446b848909360de41c88357093e082c26386db075e2fac52b8b2114aa29647e081ed071656944b0842d01ba21d41b8828102d24f6a140c685001e151414043918d0a187c3768a9319fe32dc44d8fc110ca52340cf838f1bf613ec4a0920284170c2c12484e9023e235c2638aff15762a8cad2839109360de421684411f52082c56544e98242089a124c507023e0924a4681bf0c3e048408f86db0dda131c24d83af196e3bdc26e889b09d109261248507823e126c1118391108e2b6a124c30b037e04841ae8121038a047c34280250c3e1bb4244849b06f2092431c913b0a0e211c44b8a69201d141e26386db0dda52f41d78cb71dee226426e84e983f243fc3ee8e232b09092608f817b09361224090861f049221944238dfb19fe33c46778b290a02033c2ef8077235a243c97b4249898e1b6c37691b504920ebc65b8ef720be137444d81f90fba3bfc2d495848617326c18584c1823e126c4698cba884b234c60e430b8616047c0df8c9b084a11a63e68378884b131c08f849b044a3ea2185c221023d06fe46b811f823e004c544811f066606fc08f830a87f3048411543118dde2214a6442b58e62218428a9604834317443f28c38823f047c0d0849b0526127c3e18c6084eb15a4279850b0bfe0654a4b42338ac611a208fc1bf04ea22dc188811f002635b4608890103da08cc2748af8846706fc00981a1023e)))) (q (q (ReplayFast.packedGroup 6 0x18547048a2f148a176c06985810d3e578a522c0131a3128be0098b2d0bb6034c2bf8da50a062cbc7858b2a8c2b138430a49eb802612a44f54a17802631c42498ce093d7124c6714393872627aa443c25307d51e7e3448a4481470174051472f8ffe1cba33dc27d110d13fe33d940c84eb13fc13a4775815a4afa3a4c441142d1cce36b879e816f051c05b45858d1e161207ac0f5120d19a6155873288c3326c23044fd8b2a1d22276c359145d0e4627e839088771c545c84087810e450a20ec01d087501ae276806a872b4fb42dc4275872a09d200bc625002d09ce1d5841c804b1bcc012403d807a09ca08bc6c5022d13be334877485f30be427742b98572474a527c013149d1dae07c876b278d025e347809694cb234469e469789921a5a531c01317bd29865a980131809297e0098b9494271f9488393368d2f261c509811d14221a5c34a8db694bb21546004a5b91963eda52cc6791a110f7e11f823d07be29921f9c4df07e5295e343809f1f861e2c81d841894ab178c2ee8d0494a3328c56c8b1f1da23282527cb8b086a2d9204bc44f037a066404b81e8934f26ec34f89a68f0f1e1c638443988724f72525cd87003e366a523c43900f652bc92081d491bb00b446e4a4583be5662521c07727f9290642b8bce8eb71d6c5ee4a3f9a6e004c5ec4a3d9806004c5a84a3ba376464a515cd191a1e13c46954a29a3aa3312031c0632099017e3428c67014a017c031904e944f24bc46b8d3a944b19f40c081d0911b234c5ee454b8dda2924923854b1119285e21c8cc488633314653843118811cbe3978d268b834bfc2e04a0f8e1a5442503c5fd28752816a0e90ff0fb245924f3d4830e1a54224efc01317b927762e99572829714440a549c782f60a52374c6e910f646cc72949ab825a04cc765413182623c3a4cbc857173d26365748d0f0bb234624c0cbdf0fca2f224b4cbb300f62c3a4b1c013176525660098b7692a3004c5b24947861241da4a0c1af0d0245b239fc73f0fa61d744f382b09267046ca2480c30b69028e0e281bd249a028a20dc79d083524c61098228925f34d40098bd6925734c40098bd4815b13f427f80ac81e31e8c07889d683fb004c68f40f1913607f205bc313016e03c2079cee3172203ca490c2ad0e8a42e2483c00b2c050b9e17682e6860f02ec183925081db0bb40764905837208723d2c7a50fe9240647a8980910f037421f8b328f3f1a143cf48439086221a45dd441174521a643488ba91fb23f41aa834f154923f65ad835115510b9617682e491eb1bccaf748e7a2c20872472c8432c811ff69ab87a921aa1ff2399c0430e6523760e6957c91772abc1aa8ba280cf019c1664815902a4722452c74b061e3322198c33106291d263a491c2913f314c61e83531a5d223e4478b8d09962e1241bc8370972131c5cc488f897212fc5c1486986b20d5c554484f8fba213a431cb4b1692140c5a6484f97b61f7c5e543318f46435419882ea906f2e342688ba8905f1eac4534805917a224c67047e9802634aa3f3c2ed06fd1f469c7838c8ef70bb43bd47cb8bde1594a3f90f88f6f136c5f08a7c8f3308945994787802603340698ae48ef73c74a3b90968eb7004c69d475789b2271a3a0c1df248d1cf60098d0e8e77195c69d906f19891cbe3ee87e51a411cb60098cc48e27004c6704489a0821222366ca1d12da27da127c00b049e24ba1cec87f073a44aa352c01315d1052e2f9814b25dd19de0098ca68cdb033c56c4657802634f2319c0131665098644282608c2b199c332962c8b83070497743198de60c6220cc24d06e60b4a128c25108310a062b285ef25520a022d8c38f10b916a63ec85fb0849112622487f68b0b02748e2455f8e72484a2a2d347012e282a283c0f30dba4bb227dc37323c913a6121878e89833c14849444b8a02112a25ec7b7201e4864abd44b78a020eca04cd2190bfa0264b1e44a38c12452a24fc17b1f75029e053893a893733d45244489a4c211fa241c565062246ba23dd1b5248d11a62f189dc88c7171caeb435f89b258aa1aec35d06bd0cce35d833285df1cb417744258b56389a1ffc5c7239d0f7e45084828483204c120416b8e8205aa1e8c3d725910ece36792a6872b1a2423143838be61fa21bcc7eb0fce1fbc077873086cf114ca82434989be564a1a2c8d72ba10d0633694ca86671acc89842ef8bea1cba10cc6bb04310b8e03895ca852717d4aea424b81765112124c885029506fe86f855c823f07e436b86850dda187c1c781c509ba521c08f81bb914651a20a5c66f10fe467208fc47b110a092a053c9af046500be0de802e804b07e445090ff1c465072009c0250026047c05388570f261bd446b88d51ae6258c0a5402583760b8c14981bf075e326c12482e303760094053811f09120ebc65f8cf119fe2ca4432948d0682033c2ef836d086e37ec0bd84f70a0246b44c442e38376047c46b8249052606ec44d80250242047c36b861f0dda0d7417784bf09360b8c64d8865291a37ec0bd8501066607e435f8561068a0d246ab8b410da6033c21b89aa86930d2406785df235a286c736434990f62ce421b8a072a950d166ae8d81168a033c2ef8437235a262427b43338492009414982ef09360b8c0dd8c9b09d10b8e25f8121014e047c7d48cb7197639b4511899105c50bbe012812106ba) (ReplayFast.packedGroup 6 0x295437e89cf134a11bc44d900d0dbe12442b0856b0ada151406783790afa218442d85010c7606540cd8da90e62009c96e852d08ee1e7c03746178c3e22dc2b28e09215d151600985451a3117a600983bd0a8a1cf45228d2b019e140c6d0458f8312478a2a2c46f0f8220a20d0c3bd0d9206842c044ed8d92004c63891d911d1133600983790f861e1a237c8b7215d112e2ee85f312fa4bdc07c8071221220644ce43798d1218f4b1f817b0a0246b2151c13f0e2509d61a8897c83df17fcb1e416dac6e05b203cc0791eb1068607f81a082db1a3c3e085ff0dba142c78082750b3220fc3e28506827f0a8c09f844b00a904fe09f849702da23443ad416d82da004c09f81ef0d921b946958d3d0c3a402444989cd1422270c2b08d3d1126117c26888052c1e0de2151c013054505b600982a300aa05b4225cc9b099905b60098d2b0026296436486fb139e0ef42498c7113b224543be80550896343c68c8a2b23c6212c0bd942518820d440b6444b827e004c24987c518e10ef622586a486d7176c2e78a6f2306344209ec35901fe04f209fc013027e0a8e2478ca6827f004c2258ae91a6a252c4e7876d092631c40f7813f02f6125c87d82a2827f015409f868f0b1e004c2258a7914ea06e437986f529ce0ef42378665198a34d45748c4106d60e049bf84cb04ce296a237c6f500aa004c53a8a790b1e04fc1de81b929ce004c6628d3508962ba4620836b00aa1a3c2c7894b139a256c2f381b90702132c133846f09da17a469180ff2b8913b602a868f00262ba40dc86f51a32185c4be8527225e03e4359959f0b790ef634781b909c6220c5ab844f08520ef42a2413f8026112c574849318e207bc687867f027e05ec24b925b05471d6c3e68d18827f004c687858f08962ba469a894b13a627d44e7877d092631c422f805528e2326c44a8d2b054604fc229824d284a0f8c817884b29d207d451586e121f213b4691413f8026343c5748d351296276448a85e718821e541b5877300f20e0409f80cb1e890a8e0098ae91a6a252c4e989f513b224544e7877d0bce015436486f516ae1f641ae880d05463104a12884b24ea51d410192708b1f004c2258ae91a6a252c4e68a11136e34f22a2c1b9282a15140f44577847e4482225c21f00a90a8e37b85e10ee64bc202ac6f500aa08ba0a8d00d201d015e30f82a280ab112c02a801300ae401c319817f253a331202bc0550b1e015c3798013038a138c44191b9292615dc0fc90ff020e043c07796310c6626e44e689ad02a2192446884910ac21e9ca5a8d07140a348a324c6f5102623820a8c0550b1e015c8dc87d90aee004c87f80f9021e18cc4dc89cf0efa27344d6814302a2215c83883b32b6a348c28088d1022e34d468c93350ac20a722c7c58f002618cc34089b913a224942258ec11989163ea4f80550aee43fc07c810f0cee163c2c0801304f2045c3e08d188b1f129c3ad45818026348a2bbc0130802112e02a86768803123c67041d18dc22b0c33190f88153004c2668ce0810b004c696849719b901ee0098cbd092e331a02ac6f5045e021403d8055015218cc0fc889b09c21f3420088572b9a0b8442381c3106207442254401906213840fc889b1b521bcc806840083a306c46d489b913a2249434080130302291492c91e321fa074453c8d0f057601c490c8982889701ec04288470e591006248900f066622043f9900080ab02a403d86f500a901ee37a822f0dea42bc04294710b1e02a4ae682e105e60e5c450878d03f213840e1845f00260f7c31989b913a22494340831f19ca116c6628c4103621d240ea807100f63b94a7e8d0e8663348c45c8d18810b004c0428ce081a70fa49ff83e6810b02a40f780d30c66133404289b9139e2694340801315d20cc442b886511a21f3469a8d190bce496c067817b089615fa198c9b9139e1db40c090fb0f9a2912042c0d3099a2254319868103de021405486f3002615dc30f88650dbe23443e68d351a32176c2008581049a0dc419845818026331422d8c411bda454a2bbc013198a06c44dc89d1124a1a0442b90710302496442590fd03a210b46208071272e09341b8930724a9133624b875a8803032c504935a81a742bc05480850c661f0c00980d31a79021620086331372274c4fa808501521f3400984e31106225446787d9038a524c46888971a6a29e468c900f0bb61da44058b0706a611346204401810a527c3e180a886f309e445e4085802633840f78633137227344d689cf0d0202a437a8013215e51c424b8085045e29ec44181c509c6524c3df87c51a36100442f8379237253fc44480f9021e192469244018f8a220c0e284e329260dd440994ff020e042c0a191010f66204c8dc94ff0d56510ca598314810b07bc3be876d01521b9400988572bc60ecc44184e30f8a346c2bb808511120b4640988ce81a726e44e68a11099a26dc66a40a981a61604468875b002602a2069ca1703f2160400986f30c2a18cc4dc89cd21da42bc44d80d310ae187c36f87c1105a2094078861b08fe12d469e838500261cb40d8887b08020fec132842d0e92454c62083d505a1034e4dc89cf0eda27340098c710f82291406995e30d4234f4508908b1989185626e91988b0324bca388a17113607e40098c710de61b2437a949f2b9a488c11784910f2640244e7876d134a)) (q (ReplayFast.packedGroup 6 0x593405788d1112a1b8c36f861f2a8e11244418017037a4bbc46888952a8e02bc64d86df0de21fdc01e805a802f1a2444a86e319361b7c30f8a7f0de2005c2979495031623342d686bf00b607940bb82b483cb1b7c64d819520fe4e0cb02871903ca418202dcc9b11061bc40de86890c3e016a0f2cc9b0a2a07941d78c71052e2df4a618c988317005c371818b0dbe1b340ca842511665844b02418b8dc6187c3448a7f0a5e225436f964d27b24cac3664017815e326c30f868914fe220c37881bd002e14ccaa88069053243fc2718b070316078415ad07f0c790a6605788d1056a0a64a0e42b58c3e1a2453f80af0a6600543788883002e593444a86df03fe12442058571056a187c3448a7f015e14cc00a86f1112a220c00b81ff09221b7c205857110b623ccb02440b8de2187c36f9094880b2344497440194be3382099cc270266004c20043a3802628d21bfca71002628c21a4c1e10d990ba64a88c4084db08f493040f188fe100c30d40af81e202bc29487210e461c7c39294fd0b0a187c34481bd269644ea078c61f0d1206f41d180af81e21b8c38a81e5015e0ba41bf86890dc61b7c13691f70c750c8e4ac8c7084db02bc174837f04da1184228878103be0b52174c0af110a1c8c39086e3037a1a2464d80f106e20ddc228826d04c2248c1128427270645041a488de852f12942468499171903c6057882d0e2a1b8c07881e58dbe22cc3e6851d2c0903c61bd80af910a1c8438f86e3037a1a2464d861f0e5a118407881e50852109c14b913b24ee19d40578531064611ac17443238e4a1c8c34486df0c3e3c7427e96050c7622c40ca90be852f22140de861f0d120794213842906221bb47278297184a02bc16787810eba1e0c04d8acf0c323b1474383231cb10a5e6de865b08d611520f2c88508ee09b43e8866a81e31cb42308885037a1a2430f845101e211dc3b1840b080a1abc358847d26c238c4276859d1d6e0a5c61240f188a21cb423086890dbe03c42d5870b27324e2c0f285510c751c2e396846108a219ac07845ab88c21b7c3858c251b7a13f42d5470b8dbe4e649c5870b0f821e52078c72d08a2187c34481bd227649dc45984610e2a1b7c30f863d2c0a079483089cb0b2a03c43aa413396b612145ac4125826604940968f4a82673da40998f108e5b22cc3e687c3037a1a2436f861f0c7a581422583a3a6d244ea171c2e31e0e0e8c76f471391ae08aa37bc6f700261c3e2528ca68def2e0424c8ba48dc7066c366c8b30c791a961788f190c523cca0b1c2fd05ee3ddc3148fca815b058c0a480ad256119de17b8fc88c7f1a2431f46578182488c82286be8c93187c36e80e7287109d61eb82748c7f066ca0f44398d0610e22dec1b1148d16ae45996048a7f1df43b695e3296e0eca266c1ed238e3e52207c4cd1f2903be29f80ef0bea16aa134c56504d10f7e1ef85bc82eb05d420783ea8c671a245b692d52686581230bcab100aa2bf22f6c7731a9d17a6a289510835735640d542919f7e3fcc1488efa89af0b8c001448992ee068423c408f811e4d4a1cfd041218a009c23e839f09110f7e26b83de8b7b2b7c26a8abe83131b540c488512c2d05ce1f5817307c915f62be86710a5e282a2bed02b0b7a1aec473454590960f9a26cc4d9160d13b67408e7f07191366a0e934721fd13360d78939124a2892260c26709aa3ef223ac6b511321d9c47a446f8b6e16e429684748897013c90143bd969e0ef45c543df89b62ada1dec1b509b2421485d42cda95e135c92f91d4854706d436690ba8043008400a800d003a521c9a7427587aa130431f41ef90be38e20d0cd970b3105462fa85271cca170209fc6870a160a4a09dd2f10df501e635b912e80d7408c4f24067a9d221f40354055834204ec4688055002634ec02bc4a7194d01561de8079054607e402a8c9b215e228403380570dea087c52995cd018203e489b813f00260f7c0dc8a7902a21a244e4809525e5019e1de82a300f2015464d90af05e60e5cae686f5043e294c09f801307be1b2469180670ba257b20d0c1a10cad01e600981a10276299403c80131a5634ec5768ca680f30ef415186f500aa42bc10f8a5301f206e4450813f00260f7c0fc813b226e01e43f790010cbe19bc2f686e30e1e4b7404a81518026346413a8c4080f30a8c85782f3072e573402a83bd0dea087c529813f00260f7c695900913b22454033c0131a46174403380ef0182015489b80f902760b3402e84ed05c213ec620835100f225f46878d190d1e53f40f7413b80aa04ec34483bd293e1bd4151821f14a603e40dc813f00260f7c364947102a231c40668d350bce24f20a8c8a103f21bcc36f861f09de19d4440887d02a104ee0098d350026527c37a80550546087c52980f9077a179c3c986790d921be44ec8915027631c447087cd077a527c37a80550546087c52980f900260d744be8d1886f30664443433180ae14bc7bf41a1916e01540dc86f30d92004c15181f906f21a3c0d08829077a0484237889b201a1b7c31c84910ac21f042a291eb0bba033c4e689cf099a1db44d2885b0afa140431d817b21f61a846d4833125de17cc568824925d106860098d2b00aa0de41de81a10a8a20a450c900913b22454347801308960d446204379854607e402a81b90de61b2400983bd034217a430f86890c2e) (q (ReplayFast.packedGroup 6 0x88c7e1852909e6236a238c60712fa1ae41bb877b047211c440887d50f02119c47285ed01c2041c0b344718c0e25f410f86b906ee08e437984710ce219cc2f680e1020e059c8188fad0d7a20be409876e8d7b1dec3a586bd0d721aac3d882390b3a0b92238c77b0e961ae43e0823908e22394409846688e3181c4be86bd0d721ad435583770de61c8423b895901c2041c064821d08e2231c417497d8d721aac024896780a216624acc6b90d5608e41318027128a0b5c4ac89192631256611c853104ea45524a2c3db079e4552472c6390a662392432c4a1090e2e5a36ec9eb0c931d6c4328ba488c32514a3a41e18dba1ef42fd856525524cc437784ef08c20784a3643238c920c8a176c2ed21910a6e176829a8caf0bb432b47c98f920c8a127c24f064509b61368322873f0e7c191425184a20c8a4a6cf2d06451c2e385832289f713ec191402180420c8a069c0d30645185617686149287295c191493d85da33b239fc2ed0e7d248e176896692370bb4771490785da241a079c2ed01e524061769394902b0bb440a470985da1c22283c2ed0a0d106620c8322897b12f419148fb93fa0c8a2d8c5b106450c7e18f8322876f0edc191420184020c8a00dc2ed0035075e17681d68a370bb428d40f585da03d229bc2ed0a6d23d617691aa91d30bb4928442185da108220ec2ed08390cae176832a84830bb4120427f85da09fa1adc2ed06b5239e82a83229173479419146338c660c8a458c2ed20b92276176954291330bb48e447d385da1f4a443c2ed1991221617690bc91030bb4647486585da56f242eca4d0645146617685188c230bb4308485185da4412424d2c5064520fe176922290730bb488f4829a6ee0c8a40ec2ed23c1203617693a2900b0bb44eb4803a2fa0c8a2b4c56906451f561768e7c8fa30bb497a47cd85da46323e5c2ed20cd1f1617692ea8f870bb483447bf85da276a3dcc2ed20ed135e26b83228f671ee4191431386260c8a187c30f0645098e1768262861b0c3419140eb81d60c8a184c30906450c16182832285c30b8419147a785da2dca071c0e306450936126832284bf0bb412f437b85da0dea1bec2ed06f91e1e3d9832286eb0dd4191437386e60c8a3bdc7c506451dce17687d48eab1efc191425984b20c8a18ac31506450dc61b8832281bf037c19140e581ca0c8a16fc2df06451cf642e83228e631f34191472d838a44ea395c77b10060c8a074c0e906451c8e2438b928d4b1e4c5e7462180020bc417a8e248957188425582fd05e23b32310c62105fa0bdc35246218c420bc479781cd1e311a967e381cd1eed12ae76782f71dd5058e25581630d4a3d0238ec65d0ce219bc4a64649849a11341f141e183c21922136c1e104d90e7e0f0839e8afb07842be447583c211d2198c1e106611c2e0f092e08d9b078496e415183c205422e0c1e10b81052e0f0814a81e7078407946b183c22402357c1e10f9519ae0f088f48503078414044bd83c212f2138c1e104e109260f082488133078404c448383c2120a185c1e10615047e0f0811e8877078421d43b783c20eda31ec1e1107118e60f0891a810f0784043463383c24c0a30dc1e1132504260f081088c330784a1e45ed83c245821a0c1e1068117a60f094968b8b0784a1145ad83c253f22d5c1e1293916760f090c08b0b0784a6a457183c250fa2b7c1e1231115a60f09162838307840e0454983c246ba2a3c1e1218915160f092188a7f0784902453183c2440228ac1e1220513f60f090ea89e7078444e44ef83c24102276c1e12085138e0f08b9089af0784807448d83c21cc2013c1e1004d11860f086070dba187ca4044558bda35fa14dc71d0e550a1614d82851e5511265eb87731765102e6838d0b1a3e172c697440581ba3102201ce83221a381a1e2cf9d05fe3ce2040c65f0cde02042ad40418082531a1b5c7c306450d7e441823b047e138c0e2842a86930e8c53a4335950a20742114321930e263c08e8ed9056b51ac107429983c208f4927428d85fe3e6a0fecca703cb004c5c041e19472004c53c418b8a7e24da0bcc0fb098a17a20bbd5710df90316280857e818719e436186fb13b226441b6803509ed02be0bd8544812f0474a88408386be0c8475d405b812e01aa01ed515202a439a00bc4ef017e01a408a40038006220c0de83492121000e0578c9b0dbe187c3448a7f11061bc40de88d3080a005c977803d09be138c02d80032aee18eca0a84f30a92387c2a38633071a08ac0bb82e30265000e01e84e3110606f400b92ef11a610144598f01000605dc1154003807a138c469822b0c3e1a2453f80170dbe02bc02d80c5007a233405f9167116658142a38883037a4bbc70f86f10a9218f426f85351936059c0f08003203225342138371054e373c1468c7100262d9a001c12119361b7c20a800280b700f446684e309be220c0de801725de18e429a86892c9a02bc4698405112a1b8c64d86df0c3e29fc378849121aa016c86f91670ad2030c2b788b30e62581442485491c3e151c2018415045604840b381770007000c1b8846105a9000e00181cb0c66135c0418f5711f60cd44a18f991faa0f147eb417782ee05e42e281fd178d05e668a8013177905de2e7836b0bb6004c5dc405b815e1b7c0de8689032a05e431d84031c3e07a201ec8830de2005c29581bd25de) (ReplayFast.packedGroup 6 0x2e044929503223609ec0bd933100a61ae42c6810881bb060c0258073212622741ba894d01ba1a14a0d40dd8306424c039810d11aa098400985f70dda08f41ba844b24060dac00780450eaa506c09786d7044a0c0c0f985af01ba217c319832912ee0e3c1e981c90f5e10cc5b2432989d611ac188840d2679037635d86b900261bb409a92cd0cea25dc9e4841f081a0b4c4e580dd1f022d520f9d3310c66217c34c418380e60524412924a809701cc13092350182004c2fb81830db215940d0804b028654ec18395570a9e20640f8c2d313962d920c1c07304c203040a183ee812f004c5e7407391ae277c250801311aa2f7c3bd8261071a15bc29380130bee2d3c5e08bb3077a2ac411288d504c20cfc46b875b00261dec5e086d10ade149c5d98b4f071a14b429785230bee1bb411e8b0f0d0607ccb14848b17162e5416f82e1093a2e041948097020604040098b0f09162e54b148b8b17661a0c0d78bc1077a2ac4368888b146e28cc33786710dda0ca408e95f920f21f843f181f100e6152c5e740738da2060c4de895311ee285403988ef109a22b20c1c5030d061b44770862b03064542194c38f0cc6261c4da84f7085a145438e873d148107ce009823d069e2d943888329280657e434d81f3136a1ba45ca849d17160b7c5c0844d064616c42988bce8e23222c009823d2a223aec49b893f17161df4511849d117a2e043ec844d0b72435431985b103762f3a2a5c5311f76152c0b3412d825a3b5235ec813045a064c2124615833a18fc9be43bd86aa03ec2ec8f62871b17dc1c690d5104216e21c6c8210ade19c432e866f0dda198c1b9838d06ea0d1c46b82610bee23542dc83bd0d7a12d4235871d085a185453146bd877a10a42168a63067e18563ad801309ee2ac44c3811d1422457c32a8dad169d0ef600984eb149e2f7c5ee8977070a0ef22b7c5f70857204c2dd439d80262d3a19fc4c5098e2982130c8d70442277c130826589161002130c01311aa2f7c4458223161e2ac41aa84231716071411e84dd04ca10b42568441073a2e045b2861504c218ca132c01311aa2f7c4458223161e2ac41aa8423171643fc06080f909ba071426382db047a13dc4c3895b14220cfc8af826510ea1954214842b21c211741cd8bb30f1615ba356c5c510ce047a098c73b1801048e091813088bb11741c7845a880b101439b46ab90be57ea33dc23d21aa1fec17585b90b6a4d7443580690a6229221c3d09b12520e1c1c480070e220b722a4c547090104a62a4812901ad1926009842f17150e4e1c98ba48c8720fc35f46419b0e362435f4549825226aa279c83906470e3c19143e3871e113c1f144b1998601545c244ad802610f45874405875619ec20240a580c628ec052406380ba018a255c055174911de08e89cd127626bc9a8864322ad10ae26e842a88e71bcc396413586d611ca036c06d258504b609681271d9d048e095812282633c4c09a813088e720f496543998cc6188c3b783b68657102c0098472832b0654013426784ce571214bc681215507f607c811683ef2dec0098c9882c712c400984ac824704a478981231e85042e3918ba2810f13cc1cc88cd0216021c0b195cd052e07f20b1c7cd0fa2152417940878732233427984ab0dea042c04387cd06561b84470408787322334279810b0472041c043816304a61e7423b81f70fee1d743b3876905a2404c4a2814f05ad058e27984ab02160dec3dc805502161d2c23b88b31c22097c37092d7009a058c5e740878472010c2f680870e96097a168c5ed1582009a083c10705a113ce25587310dea13ca2b3c681161d152687f9197202619c41d28ac30e4d14ce25f84cb19bd12ae1cc84ab0dc2232446688d30a661cc2195c7a90fa220cc19545338a66573442891970f52199c19545338f4e53345d044f382162382255c10b044623820fbc5650bde4aa41cc86e1112a07440fb86bc88ef1d2c176447388e62f1c2e58bb088e717842e78bac88e31cbc009884e8733042c11188de86ef1c7c2b3854882171dec3e0810a85a303840fb94f88217088c46d810b05a220144098b1685a3088c1bb410b820e042c35586ad0dc21dec0eb821708fe1b72131c01300aa34ca085c2630216003c157c74b04be1dea085c60704c608e40858107004e1dec3e088130b26159c4be8223042e236c3e288ce84c7098c32f877b0f82181c157881d12fa088c10b82d111b50abe4128143043e1f04083877b03ae098c157868b11b60ddeae684710c910abe13182390f82041c0858253004e0e644a2877b03ae1d2c1bb82af0556088c34888db0a62573423884ab10ca2c321ccc3e107a24552157c1070216009c0fa865f0cba19643d887c10de60abc2989155038e19041cc88f3091a229c3f5876e855f197c32e860728ae1ae4409876f055e18e2131c14904c511c6009839380aa34c2131c10b104a08e4238810709e61dec3d882e7021e181c1bb86f307261af435986bb0446098a1c9c23908e2041c279877b0f620b9c08783770de61a9c35686d904c7087c10a821708fe098c0138253072611dc16b847308b10e4e3e086390a6619d443e88da84c71dec3a582390de6003c131894505ae11dc13d83930c711af6379961d0b2708e4013863d12cd13ce30386f31e3e1e2c7e1963d0b26161c33192a088e31f043a5823908e2))))) (q (q (q (ReplayFast.packedGroup 6 0x9944ef404b905a0c5200ac23d01a61b44445808300a644dc025882b2bf6212c35586d70d1a22dc0cb86ed002a022c04b80131ca62e2a04bc9751435022e346819d0dae0a54afd861f032e1bb40de844f071e0f8c31f86150a8e0fd489d825f025a13b200ac19d001600548ad90df011a14ac01792b68097235c3ad808b04ca004c04b8b4f0106131c51a80530d1a22dc06f81bd089e0e3c1128ab1094223ec07d81310bee012c07286b511460c4431940e58a92120400a86bb1026555a06fc01316ca025c5a78b8b149e0a8a045c013012e2d3c04184c7146a222c02988d7116e099489b808b171612841b9822506ce2ac475d882b102603e407e84251791022e2298013169e28d434681bd044a025455880fb094204c41268373011617dc02586bd270a0c5204bc2210105014e02980d28107235c4ef808300a7004c029408380262c3c0698265012e037c111808301a6222c009811f21fe1374634871710ce030419c88fd024d037e009809701a60e7451a81af0106131c44586850dae065c8b484a1179217dc025822706ea074c1a78b65049a20a418a814301ca037c40993e50a62456a0e9c013146a122c20081d3130e13dc2208b65049a0c8c414831501be14c20e9c8b7023a36c4a8890790fb203e40f581f30b71020e069888b0026074c1ce8b8b086e020c21141d38446034c445801317162ac41aa842281a7235c3ad409791ae1d6c11e80970d96034c009888b03a625442268b0f0cfa0994250838f0e7a08044a9884b1571074e0098b0f098e025c220867d111622dc00989f9130e262c08e8a11124a457c45e86550fb207541b789691562088c5a7951101f244244c040d380262f3c46b875b0942131c0098b8b161e21ec21b81b123aa288c4b883fb070a553c50e892514361df433e861d0dd2148c445823d0846074c0ea817b00e20a240698b65109647ec2788bb2847b004c0cb8bc083e71ae471641f1844630020ebc6371db9071e0d183e8832f065c3bd41a189ea02a45d2419f89ea4d320cbc8d7032e12843ad419791ae060e5d284a91a750436009810c826b258c68740a58aca1b64052408b889e0dcc126808b18d904c65ef8981169e2f24445803c825f01bc013412780260e3c26e90ff08f203e416d804b098e284c5e4412589421dea091c0bd11d1043625484a51951011615d8327024d007609485f70dda08f430f86d70d0a007402281c50cea51dc124404591aa012c46b81290bee1b5c0228123003a466c342812f0496088430f86ed200e1164963812502264c04a218215042e043433a847d0fda210a092c5bb10420492091c123155104362da85bb042e25da022c5f7003a466c34286d7025204bc12582210c3e012c46a86ed047a04c408680c102264c04a218657042a085c29885c50b0a1ab433a8977038e292442f92c307ae0e8436692e90a26011420c8ae9026a2634171413596b630d461b8b1505763b42086c5f711aa16ec3f687fd21fe0432098c5f70d0a1b5c11e8295032e067c366842a821b17dc46a823d10260432093c749166504960928f3d1eba049c7ee410d8d0a187c37685bb0786085433a87010226171200ec6850dae04a4097824b0bee088446b804b047a19c4337852f0a4e14b400e86b9107e1eb42d7856d21aa465c87f846b04f604342988ac9052a1232086c47b200e1164086813114a22df2086c37305ae043416741318e663dbc9db813516b6129c621401d8a5a14bc34286d7025217dc30f86ed047a007409881f90d7e51dc2774135931a0a42098c2eb0ff61eac98285b8803b17dc11e800d003a03044098424825f17dc36b823d0aca06843de93310a2e04bc19887ab09de0b943bd412f8bee1594998823d209a466c29b80c10226510c10b839e8253012c5d288d7009634ec09484a90ef504b60ce81bb052a09b2094c04b174a34644128227025204b446b804b11aa1a3469e8ae91802263469580cf03da03ec26d93ef0dae1e7caee8351126e3104098876d2bb65062096c68d009617dc46a823d24962b440ee81df011a34ac29090c70a224bbc80f8249107a542a094c2270d1a209402586270252492c91e8a1915a2079c94d808d0e2a310413b8ae9180234645d291d3218e033c07d8f0d050a3c52094c04b1a32012c46a8d3d00962ba40258c0100962e9426d80fb0096033c7698937134a343c2ec85030afd045641f87cb2aad04363c582c5058609340868115024704a456c411582460452094c4a715d5045606b8129025904365ce8b9b15522df409185d91df1037638286b080e7004c5ef8ab12afe2d3a025c073018217dc13080dd00960454034919b05ce54ec9d68013060a0c2441281f081bb01cc06081d70ef5014e24e8b8080972094039810d018217dc11e80dd00961b5c34288d70c7637ec0a781490a6219ec03980c10bee235c43582e723ae23541308013047a0c243aa81f3259a04d427786bb0b5e25dc9e4904f083e07c2025c0730182075c18480dd0306012c1308073047a17dc46a822502920dd419f80f90026014c097842d05b22544169c441161d04be0098b0f09ee283c1ce405386ea0dac0a4894d067e03e4009834f12a20b64169842d27aa2c3c1ce81af2a2224e45d989250d0607540298ff70a7a3fd2029c14905b20b4c9ea842d021a0cfc07c801310c6516ca88849d1272) (ReplayFast.packedGroup 6 0x3792003c0390d6e1ad433186670cb2001c1eb83dd006200ec2ad903500ea010c6418001090239ec73c899908ca2ca203ac0750cb2198c01d85570ab60ce4096835f010a0002096c6590cc600ec2ab855b106a0afc03a816506f901d601c824d000e0f74333803b206a00c41eb83ab0d6e1ad40a380431b9600042408e7b1c0e39e46cd899908ca2c9c5898013086a01d4096414786121adc01c800707ba199c01d90350cb2198c2ab803107ae1ad40008481028e05948de41479cf6381c73c8dc3133211941018b0a807700c401c800707ba0f5c1d586b70d6a229473d8e071d0639e401d814d049a0c2418980010902370c2328203028d05360038031114a1d3c19c86630cca196448087d50556155472388151d1a1dbc0a9832f0001051e5c68b59088210d4abe8075870e245a018c147000201d4018408d863637a2018c6b50d6e00e400383d7028e12040008031003e0d1c1ee861f0cca199c6e38dc91b720d7c23284f5049a33745c68c2f030209141508b27084e3754046938c828f00c4003874f0672198c332865902a60c24ac589010aaa0aac099c8150edd00c619c86630cb2156c2ab8031010b209c98e40318d6a1adc01c800707ae120400083dd0cce40d400f86b30d4e0bc412680851b8e37246dc864108ca0a7c0e68b12800f04cc01880070086000403a8e908267001c19c86630cb2320c186855b02ae57fa018c007067214d40998e071d06435c01d899f11fe0c4caff8e11024200c413e809f028e366c9c48de4806308e431286630cb2155c2aa87d5006104ce0038043010b000403ac2f10625010e19c89ec806302242b4400780720ce429a82390cc61964021855b0aae02140a68a4b000e370c1418827263a00c46eb400782ee0eac30f801f0056381c74190d70406266c4cf8b9f026624744858b8f031e06442438007049a555403a8b6082ef376400f8e90829b1964331804306ed021601c86590cc6010c2ad8557010a0d3c2014085868e0532021c0390a6a22940428043080605360bb801f1bb1010e45283ab0c3e2e7c0218b8f090e122c1268bd106d60d847488e0708263a0a021c61f0d6e2e7c452874b00861ad4099801f09ea372416083cf04be0c24240413388be187c5cf83ab1b863a447038e8321ae00cc4ca899b125224741dd81911cf20f3c1c78e7b086e2e22042c039114a1adc35a861f002604cc0bb81f7029a09341848c3b010a12041e7838f048a370c1018e06848b007c6e482a1050e37549428dbe83ef00e4452813302ee010c3a5861f0cce215c3c994e704be0daa0bbc403003e36e43148dd0829b187c00984a91a5903c635b86b30c4a02240a680c9004d00e6311861f00721d3c4374039a4da00e407880430672187c9ba80a1013e0b040c2899702ee09ec65182570cda36e20c2c17703c904ce70d82031bb103c607886590cc6156c1bc926d067222c41af878b263a0002078c6590cc6156c3a286230c3e21bc01c80f1026609ec0bbc1771c360efc757417787820f2c70641338072196433185570cce03c481a8177002600e433390350cb2198c2ad82390c46187c1848001030a04cc15684bd210e401cada8eae830b1adc35a86230c4a11fc24084dd074905de114860b044d04ce00986230c3e18941d3813302ee0ca465281f70302119470541778026187c2478185164e10fc70640f18cb2198c2ab85bf0ab600e41bc926d067208e435b861f0cca0b0c12283090506209c00095750e0e115c46f80f102822d5c25a8385113e05dc4e6811d02660d4c0098c0106363b4a1a9c35311750d861b08b9e870b187c7038dc308063a441e5820316fd0de63318659114a0dde2ad8557069f20d415f816507010ce61a783390bfa17fc30086630cb20ddc3a583790ab62404050822e86f30de415f837c86f31d2c1af800102a61e8c3c1851a86ef164419c436f80020d7e17b82f11b850d362fe834c869f0ce42fe8731069b17fc47043398d66198c35386590b32155c2aa87d506250ca60f28b1e85eb0bd46dd42ff86723e5c17f832886730bdc19442e785ce19da198c2e71e7d031e1a680c686533cc417a8f20864f2f7c02a8d7c86470d2c63c4315862a2eac2f18aac862b17742ea8aaa85fb0f1417b82f51e4d0b9e17e82f11e610b96403880105c90b16162909500362164457875885cb3f4417a8fa6858b22d42cb87728213013c0844291a0460a4480f42bb8b6e16e429688210fe90a8e7aa82f51eb50a4671a8898825f199c3318625025d0a3632e866100dd03b6aff80ed0b2e02e405e88af00350a263a5804d04bd09de13b82f705ea3c92142c93d20b109ee0f28b7c84ef0a3479b418b83da062c7ca426d898613dc4c3898f14223b6493e8a0284c3158c2e184c5020a11dc10792e50ca6547a0a5c3830c3e1a1c977831110fe052c2d68ad084a31b14ad5424f8b92538c99b405f8dae017a125c67f137d092638b837681e3226c078423d86e2093a100c37304a104f62e9813c83e71a0c2de41d588aa316a0e9c09d28c106760d884388263172c436412d87622372041c7190105049e1af87c2823f114c1bc40b7809202da07ecf1d0629039611f88410919037e377848281331a2c04c40d3902e1cfa053c6630721025e312841c811715dc4404083802210ea01ec1050fca00f2029c0a72a21005646b83a3002a)) (q (ReplayFast.packedGroup 6 0x187c00291d30ae605dc00f8e071b8639e4019894704060004059846501b609741dd401f800e00c4002824d0c3e474c11c8623003e162c4a383b700020c746eb875d0ed237546df805901ed001e00280510052001c30f91d30cc619644428b6d00fe0b042ae877b0bfa427a018c00500a200a430f862507b606a2014c00500a200a455a80050052187c8e9823900621ee431183b700a20abc4a384e7000e22a435b86b50c4a199401d80610ed2009ca6c94f911b20524b1088ce807700140188b6d006e187c27386b70052251c000800711521ad4332866700761204213807b048a007c0cf8dc88077199430f800523a608e401887b90c460edc01485510cc61dbc02882af128e001c45486b70d6a189433388d9119a00fa014c031000a251c000861f23a608e43dc8623076e162c01b8b6d000e22a433186670cb215741418763016200ec81a9239008a0e3c0d080288077199433383d5084e00ea01fc42908fe0ea201bc037000900c600388a9000a187c8e986630cb200c415f82bd069a1572018c031000e22a400280510c3e474c3a882390c4618942c58039049a1dec3d988710a8a0b5c05081a7030a56d47488ec91d8e201c69a4039800a001c45486630cca0234047906b105e054a018c61f000a474c3318659055a0aac2ae85fd0bfe427c003c031000e023c0b580050c3e1cc48e94007806222cc33186590072157401880050ea208e43118665000e1ee444382ab011a1e8c24682410edd001e002861f09ce00c400287510c46187c43883e10d6e474c01c80372a7a1ad43bd8309147e00042408007003e01646ea40079c0e370c73c8203000d00e6018861f000a474c2fe86010a9a00e4333804307c200fa021c0050072189456680050c3e474c2fe86010a9a199c01fd035045d00e630f8623262900c630f800523a600e401882c30f72010a018c0050072187c8e986630cb200c444287b908a60b04045855d0bfa08ba018c0050c3e474c3bd80050072187c8e987310062079c30f800523a60b04028803f204608e435b86250cca199c273830929f2009c03080890732089cac8821c80b3007c4038dd28063001430f91d30cc61964018855c807301d401c861f000a198c32c82b900b22214046838f1009023e331861f0cb2001415c87b9011a1e0c0a940758072187c00291d30cc6199c32c952907aa01d49979035011e1cc412680f105720362078c61f000a0934333932f206a007c27380451b91036673d899916362c9421a8b34816f065c497408f800a01d43dc8783057e054c046c61f0002139c1af4075807201d402c408b8cc6196430093e0810b089c946822880eb001430f91d300a254a41ea87b90cce539c312862307521adc33186590572139c2c5835f0aba023c000809f08d60a6410e8226807300e402cc61f000a474c021c7310eb500e6002888507ce1ee401c834700a2187c8e986250cc61964273858b06be00040a987830aba02840d14039800a187c33186590572001401c87b904fa22141d585350c3e3a4473c883b09ce0d7c00081530ea61e0c74487350ef227fc42940398c3e474c35b86b50e6200dc7488e7b1cf20f0418480010902119464f8ce302c609344bd8c33086a0e1a01bc61f0cc6196415c40318ef617f4470400788ca2e5a002c005006200e400383d507c20f6c1d588a90612000401b8ea11d5e3a4c39c883b08ca28040b14037806200e400383e10612000411a82390c46135c3a988a906f209341ea83db075600dc7488e831cf220ec27c873908ca058c4bf897b20da0e1c3cd83ed23524e8474640378d6a1adc01c800707aa00c4184848100020c4c12683db067200dc02c82a1053e0a1c6ca8dbf1c96395472d855309ea010a02cc6650cce109c5278c40806f001c0188309062608e431184d7009a198c32c876301190016018800506120002002c6650cce00e400383db07aa01d421383ed06f200c412c824d07c201341d583390a6a08e416d800501160c4c042828300b100167488e831cf220ec39c846506260e1c1c48dc3132a23b405980370a0a255c2bc82dd1d0a1e5c002408b8072001c1ea83db00ea00c412683ab011502362ad855501e2077c334408b87da013427a808b011a3a641508c40811b199433384270ec642b4046408b89ea187c3128465070e25cc0d181cb088d01d6018808b00020c4c03a408b80620c22042c6630cb2156c2aa80f100c23a2a03ac239067200e400383db07aa00c4126837900ea198c32c93d10ab61554941882b26c501d603a808b149e021406c8c4081171ad435b82db090239ec7538e931c9a11941458c3080eb0a0c01d855300ea016473d4075810a0c5c03a8dbe810b1ad435b82db090201ee73c91a908ca01ec5c140758d6a1adc16d848109ea0c5c7258e550087395c232857919b500ee058803b0d6a1adc16d848108ca010c00984f523522e0a021cc2f197a46a41f8829f1b2900ee73c815f1c9500c601c800707aa0f841ed86630cb200c401d8745011500c600382890cca196401c80430cc615542ad803106be000419c8255055604cc0a9404380620d7c00083390cc619643ea80850aad00c600386630cb20a2401882bf007722942ad4031800e198c32c8031174e156a018c00705120ce411c86630cb21f54141878b055a155c98e80b700020bc47468e470676) (q (ReplayFast.packedGroup 6 0x1ed439287210a8a02e416480590ec209a43e08731001602ec0468118817b1cc402c8115116602e416481730c7a023408c800107d61f1c3e0815d037a078c9e540bb821a05aa046c73100b2045445981730c7a00041f588af0f8e1f040ae86e121b6446401385310332013c0e4890927961a44469816a8017045445980b905920fac02c88af0f821cc4005858b0322326c05e400b8016045445980b905920fac165805911e21b840a7828d21e23b9c1b4406f801605140cd806f1dce023205cc8af116601643e0811502ba1cc407e8621024e02e407387590692025c31e80f5008e1e5482c80ad04de1d743b0875f059e0be4168845303fe02ec0d180bd82c608a205dc0fd07d211b48f9892f028602ec3978fd1065a0a8a05dc363067e4bea023c8b301ce0d2445780970c7a03d42ca87b51e0202ec86f80470112155c11683e90d16237c05e845d1c92116c5ab81fe817b022486f8545056e113441882d109ca211204bc15d02e2025a05dc15d0bd2064c04bc09707d1026e04d949080b31f04398815f002e1f0445788b30f8e045439886e10fce237c0ae862101761d649ad822d045657340768213045e047c227835b00a24bea00bc7070f821cc40af88d30e621f0437088af002e24bc02c88b3022a05742c4859502de03740cf8759017a382449187e70c26075c108811b00261e4c0788ae88237084c41b92fa81bb23d411089b0802f234c45788b30f8204540ae87310dc2005c06e87e701fa188409380bb017210843ac83e90fce184c07e811b03fe24bc491838f08da016497d81d707be0cfc095872f0545037600b88d30f821fe200bc8d3115e1ed43e0811502ba1cc42f580170fce1fd407e862101721c943b2852d0342493406e4017915e1b8400b41a18aca54720cac1651b9d05be6fd88de824f164407e400180020bdc17a40f1825603c208cc4e5066e0bfa08ac6f70e61043615988d3045103de5d2801305a503ce41090a081b738d43fa876508e9031e195892e811b05bc0d1834103b652b202ec43709860fda028c88f0026015429984b080930bac27e9000806f0174ac481188067207c94f401f80262eaa00bc6a3002e568a003c01f000e065409380c7034a004c45084a9021a2bac6018509019a07b4663803701f60d2c26a832301fa0dbc06d93ef2c421d2c2df88d505da08643bb8032806f004c60181ed15d6033407d834b09aa0c8c79f93ef2c4203042df8114803f007c0ca4007832a57fc0cb87e70de222840d280c7032a365c34685072bfe1b640cb8793000e246c483862100a216543ac80b90a8e248c01b8367021900de49e93af0ab200dc7e740079236241c003830711d201242a480bd01ee0f4404680f2832b08ac093c0c7034a08840ca40c791a6031c11595ff0dc222840fc8a53034243e413f40c791a2234c00981a715d2138452995cd024e24bc06687bf0f9a1f9c06341a791a608aa0d2c22f11421bc411381f92b9a1c0c0d086428063004c4cb875b2b6a401c12b84590062069413941a189c2199c3328851232d02ee32d862111e902e605d80b90cb618843ac419f8fce18820cdc14502ae0a320cac4a904c5064602790b2831f13b423c81f909d5061632f91f082ef00647b641619c12089a00dc1610036182c2fc85188037058436b868528ee187c37681631b9e006c14d877305da186417e828504ee2004497416b82d624ba0b1c6d70d0a51dc37688d3116624bc2908dfb009e058c07e814f02d60a4428e85870f6a0aea0b5c7f908e20bf20b1c5950e11058634286ed0a0e057e3f380fc82a71c3c5d2414d8802124c2438ba4828f058417141338d663cd2096c85b10c21232091c6f30b2e165430f935b1dce23d432e8ac281ef0f54a5440f380020bc420140f19ece3d843148f5281b70b9c19840d986e62382064cfb516ca272c0f38f8e800f001c09140b383360652058cb07184653fa036c06d0ce9023e3248ba481171fa45e7407f86e21cc412688e705b101ee68c8013178100fe2e3803e80eb33842688d3c80c3033c36984091dc2140c4d34023847e004401181c680b30d941b18ae880a316443b9404d95d2348c2e9892e807b136c01e4043849a0b5201fc6d3019e118c1ff817b1346126a01dc75b0942060a01cc0a1292100de25481d48067004c51f8a3d198e346c4c28aea806309ec19481e5194a24b464a4029935e169a00fc8d50fcd001e41680070c3e1a92003c007105a0c3c0ad87e6800f007c187861f000a246435986a700521664a338007000220b498e402980520c3a003c2f71ba2001c6dc401f803e1994187880d07aa0a2415382bf009a1adc35a86230cc6056c2a7848100621dbc07986dc806300e4187401f861e0a24153804d114a08e40188033003e053c01b8039902e1f9a01bc665061e0a2415382bf0cc61dbc11c88a5009a00c4019801f029e188c01b8af10c721f9a01bc6650c4608e41878289054e0afc331876f114a01340188033003e053c30d87e6803f1adc359801e80670a9c15f830f0cc619940a987d10edd00c6332830f101a0f5414482a7057e01343a580050d6e1ad4359861f0cc61a9c24081530ede1f4ca2b802982ca184200fc0c9025d001e3148dd8800b00dc0028029000e1ee41548038800f001c00280510c3e474c12682af000a187c2738007049a00a41ee83cf0062) (ReplayFast.packedGroup 6 0x40b2003c0bd000e2e9202fc8cd118e0e52003c05f017a34ec24b800680bf234c05e8392808b24141174001958a1cc404387d10001001e05e80070726234c3ad40078802036406980dd017a0884270948705e657340fc88a1026a2ba405b900111aa1f643d48ba51a6a001c2f2835905be017c02292d1124d017e3c68056808b2e945748b33026a01dc34181c3198a06c4760804500be42c205bc4e10ce657348cb80c101f2220c332865f15d20884a4382f30de204d406a8ba516663314003868300ee06c417080450156244449290b1230a017e512817b194e017c4cb40ab80ee2e949608e01016e3462022c2e908b60114055913481bb02f469840d981a602f41118d3081a712ac05ec0bd026a034c0098bd50d8e22a424584a1093a100413d88a103f213843c68b8b0386036410f8b0f2a1e10dc4e889d9124a26440ce8a8518e60ba41a3831f125d0366009878d171612fc5ea861714a6178ca99890306aa528c4ec82e9085a245412680d90ed5034e05e8013026a088c55888d510d2122c2008221161e127413d878d15c62e2a05ec013017a2f744698bd4817b1bd40098135017a10041a48bdd2b9a23444978fdf13b2264406980831782037435486b3107e00945c58c73011e293c13d824d018d037600986f5069204d446880d3010624bc7ef89d313ea037458b9001021e19bc95d40dd86ae1784a6d408389c207e445081d12bee294c33286250c46050436680830a7d034e37a84e111a224bc7ef89cd135a17840fc88a10de22f2429280d30dc2037435f85610b3e0bec2d040dd8cce199410e88730281034e5e488d1125e22843788bc10666595c2488bce817b004c5ee80bd090a079205ec135017a12e422f88d1125e17841ab94a3149e121c1268013171604d40638bc10002201439840c78d8a19fc2ea86f913b226444e7877d002624bc3ed8c73161e10b464d87bb179d02f637a88d116ae24bc3ec85e11fbe0d5c96889d28017198c3598eb300163a1205cc6eb1f2a02e40c540bb830219f437586d521ea135449b818b0efa22ac31740b9926e22ac1dc405f8d0a09d436b8521052a0f4c072804909fa1d7402f82d4816350a4470409b90464fe2046c9cd011a24bc0098bd528661bec3ad86c50f822f02046c01317aa4b7c5e086ff20121bec2e7808b0d8204fc5e4405180262ac4046892f06da025c64d827b085e014204bc0130ace0cd4587408d80262ac40468567161e10dc1aa826c811b21ec26180131562326c13d842f011a3a945e4408d80262ac450c87c1026a0c541aa94a2811312641b54081836a1a0421b8e9e80c30604030406f86ae307a02cc22105e6117426c405589921a5c27b405186da131c3ee84f72036263c34a8f9e808f068483e94ec807306dc0c981e8803f52c42ed85e1003d008e0f6916f126e1db43be95e3003715e4101862c8023051c774400b803216da000c7c70f8204543988059116622bc00580010b22165407380e1007200447808559013a0224011802680231cc408a87c10f8e22cc457800100220164370801a8073057431280970589006e46f80e101ce16440ae815b0286188430982c5012e006c10f95cd042600e45638487081500e62c8812300461dd200dc1ff018e1abca7690a1290d004602c80010b2a164400588af11661f1c3e0811502ba1cc411288d31bf624bc011815b0286055431086131f9e0b94162809705021fe2000c0590f6a1f0439880fd00021814469816b0aca053c15d40018e621f0402c803901fa006c02388df0452573402a8011000222bc3e3811502ca373c19595f7158a14fc109889700a20bfa02acd7900aa042a00dc7c10e6203f401c80590f8e006c28f890902d6234c0b280c71b9d006e0378013008e1f0439880fd007222cc02c801b121237ec0b782292b9a0654195810a803701bc00980470f821cc401c8001115e016408a815d0b0e162c479801b1b9e237c11481072b9a07d4085832b25520d24013406f808e1cc445787c1010201bc00d8085872608a2037c0390e6203f445980590f8224246fd806e81031f0439880fd007201643e3851f121205ac469806f88160652023c7c10e6203f41bd80390016000445788b300b21f1c3da811502ba089464d811f0136114c46f851f047605cc1f2890909fa11140a08415008e087c08c404784761f1c3da86e110624464246826f004d00e639880590c02373c0058277000203f445787b50f8204540ae837b013e156404088f3008e0bf4a6c880102d60dfc46981411262074c01c85290b5640ea023c0590c02002c3e0873101fa0dec04f85590b0e000408a834501e60bfc023844500720b5422682291c120142023cc190a4e3c2c042400b916601643e081150e6202e4005875d1c92416416482b101a605cc1a483eb0aca149c98481091211002e05c88af116601643da87c1022a1cc400590592b1a5364164834907ca138c2d58047072e0bf40b5811911a601bc3ef892e80df2f2400980551a3d002e39887c10172002c1bd40478c0223c43e3815d01ce03840ab8145008e04bc162400b8ec21c9439080b911e222bc45980590f6a1f0408a86e105921514165817307d6002c2ca806f0c79002e459811501720b241f281730f6a1c94390854500b21d8413487c10e6205ac058800b017a0232058c75f0e4202c480083a8811b)))) (q (q (ReplayFast.packedGroup 6 0x8945998041014a331487a84d5127e01d45118e6d1a7a234c3ad84970802228418581ef014e44bc05f88cd0a7e163414a8243190e06fa05fc2250dae187c34586ef204247bc94586bb052a428a053c8a1119623242c680ee814b170443a888312c234f2020c0411f5d01d61128b33194e05fc7ca84a7127224fc69d89251446234c69e89611cda21d43228cc5223605442024069803a2ba4026c223072500fe5d2803f1256235c3ad8069094e01346534069807e24ac46a8d3d09b6235c3ad888b032e01ec375801d15d22e94045818b0f31013646a8d3d11ae1d6c4458ba503da007457492ff06921b5caf28757198a07040a5403f974a0074574803f0c6203e44a08b33104a206a01fcd3d174a215469d84db03da0e0c293801d15d20d248b8903d166610043478a19013a206c2ab82e90efe16b4280803f1f26331491790e9036a27dc0458c9b086100fe1a4884b025a1184045401d803a0e4c1fc401d82420074497835d007e013406c80ff0fbe01a469e89dd00c901a65d2801d125e013406c83c900f61f7c07f803f02420d741a480691802001c2fe88d300ea3db47f596212af202a40c1838111425734179802105c2211404c4075974a0074497804d01b20f2403d80691802001c46985fd0d16088459980750eba1d9c2ae855500e21404285813d0116243c04dc77d076501d682595cd015100de0e2875d0ece1da4239855d085237d474282c7006d01a600e892f009a03643ef803f02420d74ad6806593e2202a026c03f024200741ae892f174a0134600806500f6033c4f18237130a4a4469e8401198a2454a0e89fb26a90196090804d044e1a3460080fb007e00741ae892f174a0d242f5809b1a7a234c3ad80652b4641347b188c50ce202a42538381014e02546534065809a300407d803f003a24bc5d28121044e1a342f5809b1a7a234c3ad84a906920d7403a81350aca07b47b880a50196038c385929127de125caab806500d2243c26a84011192413c3be8cc50a12022c0c48ca6814b49342f586d90aca017c46994570f6651dc30f84fd014a47cc05440a5a49a1bb42d988c50d6202fc3bb409b916e026c46c80cd0e6101d62f58c010242408ca6c924d1ee200bc69e882313e25372026c03f003a24bc090834904422ccc0268d3d0fba01d42f5801720465364030c21100c1005e2b285eb024204d405280771b563c2406b88d902c2005c9ab846e80eb0074497804d1a7a1f745d28221166604841ae807b019e01d409a8a43122a27ec5694075974a01ec067801d125e013469e87dd007e04841a4868b0be2149c38188d901564b6410b8211042a374c7a68f510632226c03a40ab8a4e17c4345901d203e12bc359856b0fea1d943ae866b079a0104208404d807e048400e835d125e2e941a480070be2013403d86d3019e02ac80e901f0ac21f644d440ab86920d74003804d0a4e17c434592d9042e08546e98f4d1e8644bc3f38883198a132c20083052b99013629385f10d161b642b2902329b2084410a81110fe2230c31286231d0a012e04c8380807f00744978121069216fc2ef85e5009a01ec09a86d90aca034c34590230a4e012c108821500c200fc4614061a046044434585650db21bb446c80610a1e0a74a00892301d5018608885650d9a189435f824901b5012e00e892f0bbe01ec2f281350242034c3ec804d20461a2c2df835d174a0d246008227249a3dc40178d3d11b225544a794d310ea331416d81bd002e0014897402f8a4e408c34586ed0fe61fc446488c5005e02fc3bb803fa7ea188c29f402f8d6217a4311850d091900760908ba50692065c03d86d3019e0074600822703da03ec34687130eb6125c200803f0b8e263406c83831432235409482e91a7a0d44aee893712761db44898205026e05ec2538071194e497401787850efe16b41cb818e807f00740908ba5180200fc389875b044e1a3407d81ed032e01ec06786d311aa34f4aee84db126e24ec9f7876d12260d1c1a58351040a04e4174817b094e01c4653802f08a6093427593c71ed5007646a801d01b208840558b32803b03941108b3301ba33140d8819700f604845d288d51a7a031409a81f300c2235c174808b00761d6c00e84a72452329c50e824d124a012c24f90b0818b037466288d51a7a03941108b33174a065c03d80cf0d16235c3ad9229059a286c17489a50f16031456840e581ba33141108b33174a065c03d80cf0da604841a485bf0b8e263406c868b11ae23541c1875b1a7a1c0c91482cd14360ba44d284a90f16125c56884010a0207e43aa85830ac2161206ec8d504422ccc5d2819700f604841a480ab01b2037409a898d0e0a1c0c46b875b094e00ec6538061011600743e7804b25660f1c36690ff015103761108b3311aa02ac06c8ba511ae1d6c2538ca701ba1ae4409960c81bb0374070c497080103760fc84dd18c502ae0cb807b0b8e03fc2cd8ba5019e34f413c96092ab20d4448689a305d202ac09c95e1026a01c428084a281b316045e440d580260d244a5825120123f7c574807b0116460c09a408780262f7c9b88b4e807f065c68c86d30bee18246918135007e021c69540d3925e16fc574804d0bca15948f781348183004c1a481ed228a04744e68fdf04a2448c91781351a322ccc8c1808a816f004c24e888c810f033c1ff85031346) (q (ReplayFast.packedGroup 6 0x1d6c2538ca709aa041404286ed003a2ba41a481970db224bc0988267026a0ba404f802b0c3e186450384971e0209ac3c1840110be09c2015c01d15d2003406c8105174a2ccc301893b135e1d6c6628085032e24bc098813509aa257413382e9013e24dc3be84a7194e022caa09207085a00ec425823d00fe09341b44023801a03645d2892b07261c6c6004011998a003406c801d15d22e941a48225043e24ac600810509aa43d423b807b2ada022c8c18fab0269003600e8ae9001a1e6400e8ae9001a17e40088ba500d230040f686ef035e008c87a8f9522de482c66284b509b603e42008d3d11a6220c3ad84a7194e39741c786b70d7616dc32e86710715008e0c0893712721db43be89252bc60ecc51280cb0a0201c4a0081351dc201ec36c8eec801b003449580112466273c3be89cd023a01a46008ba50cf224d4662801d15d229cc53b80750bf600fc015813500f6478c2c785030302061c0be8ca71666113c01187bb0202040c84988e31fe225cc223407591c224ac006806918022e940088679125e01d409a80932466029420084cf1f6206cc4e6811d2442040c08081ed0d9e4c8c4e889a1003a29cc53b80b9030e238c47c80a700f6140c03e84fe81732e94008892b014a100403a813523c601ec053c4930e6102965d2806918020034008892b125e01d409a8093166648cc4e688231a7a19e449a8cc50162142465381530b1e026e398807a812748cc4e88925139e1df433c86cf035e101c4a083b3144a0c9419e853b027501d6495800d00d230045d280110cf224d46629233139a24bc4118d3d11060074574834900ea12d4267814108021fcc3f882290a4e17d4377868f013a206cb2c85570d4e1acc35b87430b3901d629384070dce2ccc07c81332cb100460068069180200745748ba50692022c00881350bea00fc4978075125601e436486fd198a273401888231a7901e600e8ae9174a13540604075803a2ba400881350bea01d404540318bea149c00d88830b81006e343809323410046045800d00d2300400e8ae9174a00445998225125619fc49a8cc50036000c3ad80b101c1006e00e8ae900222ccc112892b0cfe00345d286c90df2273408e8069180224d466281ed069234f426d885528fa34ec07c86e309a610040b488231b6216a44974011801a01a46008ba5002234f426d84071f2a24ac49f8a23003610044db8497144d006e00e8ae900d230040068ba5002234f426d840712563e5449f8a23126e269429a83490036235c44d892f0616449c03d86950d3a25bc3e488b30605006e00e8ae9125617e40348c011a7a136c5d281ed0dd60d243ad88d90daa129c4458a2922be329c32581bb138212a42b093310c650046341800d00d230045d280110d821b5c36f892b13de24d420080b119890046341800d00d230045d2801112561b24203908113de24d44e689d30802331408e89f5285245bc4b2892e80232e9429a800d0dde007457483490d0a2354469875b092e1004450830b0952004435d81ac80230c2c2fc86850c3e1bbc9f586bf03f6151c2b492d50e56053c1b885b905d21e549b68010801b01a4600801d15d22e941a4801b026a00c403c88d5125e175c03d856527d6003404588d30eb6125c20088a10615003600e8ae9044a2ccc0d786d90b7e2e94313809b096a133c26a8401198a2284469875b094e329c2b8838f0b1a003424485930a02013c116842d0601026e7ca840f126e14e404d40798062006c09a8069180200745748ba5069234f426d807900f6065c112892f1666208c89389b51112224c200830b0116103c29c83b280f334f4018801b026a2e9400e8ae90bae24bc46b875b094e329c3cc801b026a175c497803100d230042df84db11ae1d6c4458ba50da607b43758349035e3e5405c906f0952405c49b808b198a192c24b86850dae270420085610aea1e1c0dd9331099a271c2464031803604d42df892b0baa19fc2f0807b125e00ae5d28069180207b400e8ae92a7e273408e90f5198a00ac07c922128fa1004a148d3c80571594a7693df0fb228b469e4023974a43d4662892b03da2504910947d166610042848d3c803716fc0348c01003a2ba45d283490a4e00fc497801b12561b242ed807b2046536407c894116660354347809d1036460c4e689cf0aae1d74045811d0efa14043a1867921ea18b43c78a0d1989006e2df8069180200fc497801d15d22e9403a808b0d9e00ac00d80310d521b6479a807b13ca03e4599867d004500c643a808b0d1601a4600801d15d22e941a482251666258469e88d3110600c4053875b066e0292015c5bf00ea022c3458069180200fc4978527174a007457480932272155c3b88501044a2ccc0d783b3136a26ec08e89f522de48041929248803716fc03a808b0d16007457492ff00d230045d2834900361a9c36d86d9225e1d6c03d89e503822ccc05d8cc480372e942df807501161b3c0348c01007e24bc29a801d15d229cc1128b33030219f403c8d3d1046258426d9127136a21e443b840f099a224490383b3003600ac2af4079803a2ba41128b3300d21a2c97f8ba518020d24469875b094e329c05284cf09aa100466281c100f23972052c069180200745748ba51f2a02e449b807b0efa12dc14940758d1601a4600803f125e149c00e8ae925fe2e941a4861f0dae) (ReplayFast.packedGroup 6 0x12cc2008b8b156203e402a85fb221253b42168035026a01ec0f291e320660e3c057404d925640244e789a5139a0474361800d0026007406c88d100a603e407d94f70c622ac403d813527be175428185610af500ae0068013098a24ac00e80d900562f7c3f7804d0c62536407c807b11a21d6c0298321023a2734804943323d6022c2b3803d156101360068013125600ac5ef820700ae01341144057801a004c495802b17be022c80489cd023a015c468805280af022c09a801d01b21fbc006801301f203eca7b8ab100f617ec2ea850328363fea026c92b026a19fc006801311a21d6ca1989cd023a014c07c80fb009a2ac2029c01d01b2003400984bb293610040588b8a809b007406c85fb001a04d433f88d10eb650cc4e686c70d12187c3f786ef00260d249ef94f70b76096c35485610d7215b4338866f0a5e193446780b30802137cb218f032b3200ec24e806d21261d341ba81e509f61e44064402b801a004c262801d01b20d244f486972bf2022c4e6802314421e84a8c8b0f005603ec558803d026a19fc3a39433007f01ec5ee873103c2121c200403d803a03642fd8689001a004c1a48527103602741c192e3003616b417482ef123e2e2a015c20f041a191ca1a4023917e22f4322927c803b0034009859b003a00ac495803f125e00f4011403f898a04142e787df2462083c8e592e50ca61a7ca8f403d8de20034009802b1256007408288d10eb61b1c01e87d909161004a0e8b8b293604744e6932d007e04d201ec00d003a0414262802b12560134363803d026a00fc4e6811d041e4d248e5403f801a004c015892b003a098403d8349201200fca19404d936626b449f89cd056900f62e4911280571c1c0068013003a166c015802393022f7c01e86a1004500ae015800d0026007408282070b360d2446a88d3118a2334497875b06ae02d403d804d0ba62ac411280b7161e07940d7848b13ce1284200843701ee16340108b8b05d202b4029404d801a00742628105040e166c7b593d31fc100ae006801d098a041446a892f0fbe0d5c469875b00560034009801d0ba62ac41128b0f035e122c4f38401086e50745c5402b9ff205dc7f5401d8b360034009801d13021f7c49788d50b360034009801d13021f7c497802b11a22f72015c59b001a004c5a7801d13021f6401580f9162e0992015c00d00262d3c00e87d90b362604015892b0fbe24bc026807b0b86015c006941d04c9015e49586c50dfa276448a8991000e00340098b8b123e0ba401b900104c900de3c5800d26f60614af58616805700743ef882b125d00760068013169e007401b8057005624ba02bc00d0b7e015c495402b805624ac30685ff0c2e01d403d4037803a00dc034892e80eb03fc08b406980d224aa037c771210501a62e7800d00af1a4c0374037801a004c5a7801d006e2344495804d00f600343ad82650b8600340098057097e2e2c0fe90fe80af13844098ff8809b003446881250eb500de0068013169e0074015892b064e131c0e7807b00ae00dca90804c80af003400986c7009b1f045ee403794423b64508800d1256004c19381cf00f61bcc02685d1156200dc2b386fa806f24ac379800d069200dc0458679011901360068013069248cc37c803f8116159c01bd18302d900ae495800d026a02f42e4867f064e131c12793210dfd00760068013169e1c1c00e8029801a004c00ac01511aa2f7a00ec223125e00340098ab1003a26b44f885d300dd0076497800d00262ac42e980ff06ae166c2d285a3252a04d42b0807b0d161b64110801d11a61d6c01484b5097212fc2008b8b2b9a220ca0e8037209500a6379800d091610040fc84e111423acc35f401d801a004c49783570ff22f7c7f584c702ee3fe2008c1f909ba11fa006c01d15d200340268c00801b003406c8105002216fc00e8ae9174a00a43ef892f0c1e1834303892b026a01ec364867f298a08ca014c00d01b204145d280110b7e007457480291256183c302892f00f627cc3cc402983da1b2491882090c8e194c92b86f88023003406c8ba5002234f413c802b072600a4600402b803a2ba40f8800d002209e469e80d9174a00a60f68023820a00f453e87b70d3a24ec328802880230044469801112560e4c6008023198a234403c892e8047003406c8393180204144958011174a234449785cf0fbe008c4a0808b00062cca011c679201245b44e68653231d0046011875b003a2ba40088d3d044a2e94495839314b900463ad8ba501c20044011875b174a142402b402380221d6c00680d9003a2ba45d28b33004600ac01f88d5125e088c60081050c0627cc49d807b135e129c0988ca7026a027c029849510721002029c37101d209344018167268203f201fc0230eb6003406c801d15d234f4445803d03e100ae5998011005601ec0cb892f05d21d6c00680d9003a2ba45d282231802180c0d78939127e26844928a23094e1ca48128ca7026a34f401f808b21a602a421683f2807f51cc24b83f3080100ae599875b001a036400e8ae9174a088c600860313e624fc4978a2311aa545c69e4011803a2ba4008808503e21d6c66280851666003406c801d15d22e9408284d50c06129c49c8ca712da00ac03d89f30176014c254892f011604d446a89431a7a52bc174402b974a2ccc00680d90c0624ec4ae89af198a))) (q (ReplayFast.packedGroup 6 0x12d426384bf008a2f7c5c580f901062d5ca27807b00661f64117807100de25e2013c023026a27644c889cd142200340098003169e0024000892f06ae007406c834909ee009c5c5808f149e1f6c73681e5161e2f7c0dc91370d1e294c04a86cc804f00340098003169e185c00481f9000224bc495801d01b20d2487f84dd108e4a4c117827b0736030c36686e30115008e006801300062d3c0008535017a237a001c0010006238200dc6c7001a004c1a482511fbe4024a19924500f604d4045856723062ac2001c009000224bc495800d0026006c0458027193609ec24c8003011e520c011898e8007000c46f4027801a004c2628357003a03641a48567161e2d7c0d7808117be3a7c5c584ad283a3f040f287f31072135a00dc00d002613144978357201227344ec811d104626445ef9483006a079400d8b0f20f2020400fc1eb1cba2e2a00dc92f001a004c80489d91322520c21689cd10462f7c08e86791136131400e80d90a122e2c5278949245e526c55881eb0d3e03e400d807b0aca57dc2f79526803740244e989f5139e26943618627125e007406c800d0bb6006ca0787d90af64f942818134803700340098b8b003a0364126823d018e01ac09a4009800224bc495801d01b200340098a371466100425c802700362d3c24383af090a00ac04586792012591c4e689d1171604744d0921f24424de44af8ab101f204040818b0f0ca606cc398805b00f604d400f850323c6150401680088057003400984870972326c5878731052e176c03d40278002238200dc401000224bc495814d00360c9c4db8a2100473b64128809a803700344958001125e10041d7814d002612e41ab801d01b20d2400385270036273c4ec89d30efa26444fa84f7085a1cc403d86c500462d5c1e18b8b149e37c41268b0f03721a3c0508c9b0072539c04a808b0d9a009c33c87d70afa41ec033930c804724ac000892f00f6176c006835729b5006e128900900f645cc0454001801a004c000840109162f740a6836a80030004045892b004640245f3801a8047007406c800d0026131c25f8bdf28522e2a00dc00d002600ac5a7801d01b2006c087861706aa0444000808b12560d2427b842d006a079401180070fde2344ae69429070600ec0248201149d008e216800d002600ac5a7892b0002022c33c8327004601ec3e0875b21b244b443a820b1715008e006801300562d3c193842d125600040459009139e1df400e80d90036043c30b835501f255ac01181352bfa007406c800d00262e2c5278a19012d008e36184690f760934174401b9256000404586c3001a004c0158b4f003a03640188327098e40244e689cf1422269400d840121fe2e2c5018e5310f61a745ee88bf0f821f6403d9109026a140c2ea857a803740244ec899113a226844e68a11001a004c26386790ffe007406c8a3714664be44b587d90fc21f8c3288877221248fc09a807b0a0640cc12585d50a821cd44e282a513a90006006801300562d3c49580010c2e0d5400d8327098e008c4c8803709ee00f409a9533139a284402090ff007d010600680131716293c729805117b900fe0068013000210041d7848b17ba326c117403d801a131c30f801d01b20d2429385f3237e407c34390230d5215b43ec807b008247ac33589cd10ea4eaa011c00d098e007406c8a2313b2008ca9991eb0fb200fa01bc01d01b20034009802b169e044c08880f900360c9c26380010c2e0d544958991122a13dc216803d026a149c01b403d801a004c1aa892b0692178ca6b944f161e01c434480b3076900de00e80d9022203e40068349006e01c4a2785dd00f6204ca6c40378d0e17cc2ab92e30a26293c2f6814a80370d24006801300562d3c00086170c3e24ac00e80d90dde001c3f780310a4e534412385f30d0e0f0c07c807b0d521ae42ee91eb008246e44ec86b11716264448a803700ad0006006801300562d3c00e80d9021e00c419384c70bf624ac372801b026a19fc01e865d0a4600044e689cf13a228444d2804d08024be424387d90ef60dd4233807b0d52158486a86c50baa21743e783ae809b007406c810f001a004c10f90ff161e2e2c501887b036223aa000c67f003a03640068013069250cc3a38bdd00f60784000403d8cfe003400984c7003a03640878ac30b7601ec3ec86c50e8e17544e6927b142221ec97c8b8b21fe100200dc00d0026007406c810f00620c9c26385fb0c3e24ac1a48527043e4f9497f86870036159c3ec866b10ea4eac04640318c62001a015c92b003a0364377800d002600ac3ec804d0116187c01e88d10eb61b1c02a8ab10bf600c409a867f0df6273408e805301f253dc4f0848b00f61974338852f007610042ea837528524b0c994403191a21d6c0068013098a007406c83490a4e18c4018868701f22e2c7e1832100af247c17440559256007406c80fb00a604744e6953323d600fe09a94d900f500f6026808b00561f64103892b001a004c5ef822b001a1a5c009803f00aa19fc2b3803d026900fe00e80d9001a004c1a486c70d8a00fa02ac01d01b217ec0068013069248741fe86fb08022e2c4e6864f096603e402a825b13c216e4216852f0ada15ac02b827b093a02245ee4057871e1452026c02b0fb2081c495801d01b2003400986790d8640244e6804d17be021c1fe92690c9e) (q (ReplayFast.packedGroup 6 0x43fc20089b725a2287a007c00d00260d5c0018b0f00ba2e2c3ee84c71c0224344ad8a11068626dc45e82db080222240084007801a004c0028ab1125e002403d85df06ae000c587800f026a001c03b8179169d003e000801d01b217c4004807b125e234c3ad800d0026001455885df06ae000c113800f0916100427095cd27663f82007c0010e06000c0028227001201ec49788d3001a004c55885df06ae12e425f840117160094ae693b31d0900260068013000a24bc1ab80030002007406c83490db2159400480170a4e1a2c81194d9001e089c0888211042a1fc425c84bf118610045c586250c46026402c4017800e089a007c5650db217ac02f85270d16408ca6c82270222084410a87f111861894311804b1cfd0026000801d01b217ac0068013000a2ac44978003161e0d245ef87dd0012408ca6c8061044d002609a85e5002d00160068013125e0d5c0018b0f0002007406c8223169e131400280092046536407c81490fb25444925893b0ee25192004c005001a004c0018b0f003a03640008223169e06bc262892f06ae002417484412786483ca41942f17be10044c381eb11a6228408e875b2a2203e424e90212052079423e8e5d08ba4e842608b8a801300140068013003a036400085f9125e1bbc04f924b0f1200243ec87dd23de2f7c35486b30d76234c8514009800a000400e80d9013e492c3b8800d0026088c5a784c5125e0d5c0018b0f0012234c3ad848b1012100424e89f113f6079408e899120f22a1400f4009800a000400e80d9013e492c3b8800d0026088c5a784c5125e0d5c5ef8db113e22022002c00d002600041118b4f098a24bc1ab8135000a0ba40048bdf0fba36c44f8800f00f6175c405400f91b200340098003161e007406c800104462d3c4978bdf278610f40f2835700ba2e2c21685f90692159439893eb029a226c1c780471166227486d82530a9100260068013125e0d5c00e80d90002088c5a7800505d204d40018b0f098a17e41a488d30eb6122c250840111420dc400485d700f61b642b280b701d20c2c0f294570b32003c048804f050213cc07c8b8b2a221c345424009801a004c00e80d90002088c5a784c500062c3c0d7892f11a61d6c2508357000a0ba41b8848b0802228409a86830bf2002c7f084df17162a1421b8989285e43744d281eb0d3e1ddc3ad8135001a24bc1ab807b0da24d9c7f4853b0af50016006801300062c3c09a8683035e1314220896921b9000e0008225000600143838000800b0014497800d00262ac4000868d003a036400487e70036008caa48027017a2d3c26280fb11a61d6c2458401114200a400c8f6b004212749d694490086079200cc00d002602f45a784c5156203ec00c800111a61d6c245840106aa007406c800b0dde233446584df1716023c0d581e500e2093416a806d0ce224cc2dd40199fde00647b44029801a004c216845121e606d45c54027803600340098ab106aa2f7c49787dd000208845a7882300c9008e00d8009125e00340098ab106aa00043b8818d2a6a08845a780fb0046003400984c50002234c3ad848b101e10044f8811d2b022e2c26f8883277d006e00487e7000a24bc00680131562000400e80d9069217942ef813500f6408ca6c80a12802143c1108f71005e1cc446c4009925e00340098ab10002007406c834900121dc400d86d90aca08845a780270bca04d481194d9249a3dc40178442804f003400984c515620d5400e80d91fc2017c011cbdf1046494a00dc009125e00340098ab106aa0004346801d01b21bbc03d85df1d0a08845a780fb1ec6493401181350036140c04586d704864df40ec93ca804700340098ab106aa24bc00280090ee201ec2ef800104422d3c262802300e203ec7b18fe10d1a007406c86ef0a4e4b647a180d1004e22e413d849d17ba00a4469807280533a1432483ad082e3f62013c9212a7603f2011c5431dea028409a4009800a24bc006801315620d54000801d01b2552409a85e51fd208845a780fb1ec64934004807b0036140c29d808b0e823bd200dc1350bca480c7f34009801a004c5588355169e13147f0892f0002007406c86d90aca017c5ef80730fba4f042168feb00e2106c16b4005925e00340098ab100021a3400e80d906920ba41c0801b0bd623041108b4f098a002481194d9249a3dc40178e3511b201cc31a8a4f133a03240de8063000a4c0406f401b87020ba4497800d00262ac41aa80010d1a007406c86ef00f6177c1108b4f098a00242f88e85003626747f481e703ba0f647ee828f1f71006e000800d0026007406c8ab106aa0e04497807b0bbe08845a780fb05d2131400485f11ec649347f08e850a4e1a34377801b00e240e40ac86d709d218d493b91ef0ada086a00dc01d01b200040068013156224bc1748355070201ec2ef8221169e131400485f10d1a149c07d8f6325b23d0c0688e8503563bd45c593ad03ce077c051831102ea2122004c135089208c2001c029000324ac00e80d9001a004c000892f0012000c5a7802304a2402400d807b01162f742b2861f1c11008e006801300062d3c0048001125e0d5c4ec8991004e008c4704027803a03640068013021e087c87f8b0f150a2e2a011c01d01b2008c09a852713a627d44ec8915001200340098003169e07e4000892f12560d2430b85e7004e) (ReplayFast.packedGroup 2 0x1a004c0008015001a004c497835700062c3c000801d01b20d240028ab1001201ec2ef800717be236426387dd00ba1b6c5c5800f0be21a2c005822708e607140558211042e3fe43d28318801f0034009835700062c3c02e8b8b0fba01ec2ef813500ee17345a7800f01f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38028 : (runProg 6 (evenMask 217) (s38028,get4 s38028 0) p38028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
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
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  intro h16 h23 h30 h60 h64 h78 h80 h87 h94 h96 h118 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s38028 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2846,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u30 Z677 30),Z3845,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨Z1386,(R (R (R Z5274 u60 60) u96 96) u124 124),Z1386,Z1386⟩,⟨Z2088,Z6176,Z2088,Z2088⟩⟩,⟨⟨Z165,(R u107 Z3042 107),Z165,Z165⟩,⟨Z991,(R (R Z4612 u60 60) u124 124),Z991,Z991⟩,⟨(R Z1517 u94 94),Z5487,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u43 Z2249 43),Z6464,(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨(R u23 Z314 23),Z3372,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨Z1122,Z4899,Z1122,Z1122⟩,⟨Z1731,(R (R Z5750 u60 60) u124 124),Z1731,Z1731⟩,⟨(R u80 Z2474 80),Z6863,(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨Z472,Z3602,Z472,Z472⟩,⟨(R (R Z1252 u87 87) u96 96),(R (R (R Z5124 u60 60) u78 78) u124 124),(R (R Z1252 u87 87) u96 96),(R (R Z1252 u87 87) u96 96)⟩,⟨(R Z1967 u54 54),(R (R Z5870 u60 60) u124 124),(R Z1967 u54 54),(R Z1967 u54 54)⟩,⟨Z2661,Z7238,Z2661,Z2661⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u128 Z2875 128),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u80 Z810 80),Z3885,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1407,(R Z5317 u96 96),Z1407,Z1407⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6298,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩⟩,⟨⟨Z187,(R u109 Z3147 109),Z187,Z187⟩,⟨Z1007,(R (R Z4728 u60 60) u124 124),Z1007,Z1007⟩,⟨(R u30 Z1534 30),(R Z5608 u96 96),(R u30 Z1534 30),(R u30 Z1534 30)⟩,⟨(R u45 Z2311 45),Z6542,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z353,Z3432,Z353,Z353⟩,⟨(R u23 Z1154 23),(R (R Z4988 u60 60) u124 124),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1782,(R Z5770 u96 96),Z1782,Z1782⟩,⟨(R u113 Z2512 113),Z6938,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z506 u78 78),Z3654,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1301,(R (R Z5152 u78 78) u96 96),Z1301,Z1301⟩,⟨Z2018,Z5992,Z2018,Z2018⟩,⟨(R u118 (R u113 Z2713 113) 118),Z7426,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u113 Z2928 113),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z883,(R (R Z4244 u60 60) u124 124),Z883,Z883⟩,⟨Z1430,(R (R (R Z5379 u60 60) u96 96) u124 124),Z1430,Z1430⟩,⟨Z2206,Z6342,Z2206,Z2206⟩⟩,⟨⟨(R u65 Z232 65),Z3237,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1029,(R Z4789 u96 96),Z1029,Z1029⟩,⟨Z1578,(R Z5664 u96 96),Z1578,Z1578⟩,⟨Z2329,Z6648,Z2329,Z2329⟩⟩,⟨⟨Z380,Z3488,Z380,Z380⟩,⟨(R u23 Z1170 23),(R (R Z5051 u60 60) u124 124),(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨Z1859,Z5792,Z1859,Z1859⟩,⟨(R u113 Z2550 113),Z6975,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u107 Z554 107),Z3719,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u30 Z1320 30),(R (R (R Z5169 u60 60) u78 78) u124 124),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2050,Z6050,Z2050,Z2050⟩,⟨(R u118 Z2774 118),Z7526,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2989,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z933,(R (R Z4503 u60 60) u124 124),Z933,Z933⟩,⟨(R u30 Z1467 30),(R (R Z5440 u60 60) u124 124),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u107 Z2230 107),Z6394,(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z277,(R u128 (R (R Z3316 u96 96) u124 124) 128),Z277,Z277⟩,⟨Z1077,(R (R Z4856 u60 60) u124 124),Z1077,Z1077⟩,⟨Z1614,(R (R (R Z5714 u60 60) u96 96) u124 124),Z1614,Z1614⟩,⟨(R u109 Z2363 109),Z6788,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u80 Z396 80),Z3553,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1215,(R Z5082 u78 78),Z1215,Z1215⟩,⟨Z1890,Z5839,Z1890,Z1890⟩,⟨(R u113 Z2604 113),Z7111,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u80 Z603 80),Z3773,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1353,(R Z5198 u96 96),Z1353,Z1353⟩,⟨Z2066,Z6114,Z2066,Z2066⟩,⟨(R u23 Z2802 23),Z7661,(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z2862 u54 54) u64 64),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z746 u16 16),Z3861,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1390,Z5283,Z1390,Z1390⟩,⟨Z2092,Z6188,Z2092,Z2092⟩⟩,⟨⟨Z174,Z3105,Z174,Z174⟩,⟨Z995,(R (R Z4664 u60 60) u124 124),Z995,Z995⟩,⟨(R u30 Z1522 30),(R (R Z5496 u60 60) u124 124),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u107 Z2272 107),Z6474,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z330,Z3378,Z330,Z330⟩,⟨(R u118 Z1128 118),(R Z4908 u78 78),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1756,(R Z5755 u96 96),Z1756,Z1756⟩,⟨(R u49 Z2490 49),Z6871,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z478,Z3615,Z478,Z478⟩,⟨Z1276,(R Z5132 u78 78),Z1276,Z1276⟩,⟨(R u118 Z1979 118),Z5956,(R u118 Z1979 118),(R u118 Z1979 118)⟩,⟨Z2670,Z7269,Z2670,Z2670⟩⟩⟩,⟨⟨⟨Z35,(R u118 Z2879 118),Z35,Z35⟩,⟨(R (R u80 (R Z826 u78 78) 80) u96 96),(R (R Z4040 u60 60) u124 124),(R (R u80 (R Z826 u78 78) 80) u96 96),(R (R u80 (R Z826 u78 78) 80) u96 96)⟩,⟨Z1411,(R Z5342 u96 96),Z1411,Z1411⟩,⟨Z2175,Z6306,Z2175,Z2175⟩⟩,⟨⟨Z191,Z3158,Z191,Z191⟩,⟨Z1017,(R (R Z4758 u78 78) u96 96),Z1017,Z1017⟩,⟨(R u30 Z1539 30),(R Z5615 u96 96),(R u30 Z1539 30),(R u30 Z1539 30)⟩,⟨(R u109 Z2315 109),Z6552,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z359,Z3439,Z359,Z359⟩,⟨(R u23 Z1158 23),(R (R Z5009 u60 60) u124 124),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u107 Z1818 107),(R Z5775 u96 96),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2516 113),Z6947,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z510 u78 78),Z3677,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1306,(R (R Z5156 u78 78) u96 96),Z1306,Z1306⟩,⟨Z2025,Z6004,Z2025,Z2025⟩,⟨(R u113 Z2720 113),Z7434,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2942,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z907,(R Z4332 u96 96),Z907,Z907⟩,⟨(R Z1437 u60 60),Z5383,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u43 Z2216 43),Z6356,(R u43 Z2216 43),(R u43 Z2216 43)⟩⟩,⟨⟨Z244,(R u128 Z3242 128),Z244,Z244⟩,⟨Z1033,Z4795,Z1033,Z1033⟩,⟨Z1582,(R Z5671 u96 96),Z1582,Z1582⟩,⟨(R u45 Z2333 45),Z6682,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u80 Z384 80),Z3495,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u23 Z1203 23),(R Z5064 u78 78),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z1866,Z5805,Z1866,Z1866⟩,⟨(R u118 (R u113 Z2554 113) 118),Z6980,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨Z559,Z3737,Z559,Z559⟩,⟨(R u30 Z1325 30),(R (R (R Z5175 u60 60) u78 78) u124 124),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2054,Z6062,Z2054,Z2054⟩,⟨(R u118 Z2778 118),Z7570,(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z2993 u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z960,(R (R Z4542 u60 60) u124 124),Z960,Z960⟩,⟨(R u30 Z1473 30),(R Z5454 u96 96),(R u30 Z1473 30),(R u30 Z1473 30)⟩,⟨(R u107 Z2235 107),Z6410,(R u107 Z2235 107),(R u107 Z2235 107)⟩⟩,⟨⟨Z289,Z3322,Z289,Z289⟩,⟨Z1093,(R (R (R Z4865 u60 60) u96 96) u124 124),Z1093,Z1093⟩,⟨(R (R Z1622 u87 87) u96 96),Z5719,(R (R Z1622 u87 87) u96 96),(R (R Z1622 u87 87) u96 96)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6801,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z406,Z3560,Z406,Z406⟩,⟨Z1219,(R Z5090 u78 78),Z1219,Z1219⟩,⟨(R u109 Z1925 109),(R (R Z5847 u60 60) u124 124),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2614 113),Z7131,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z615,Z3797,Z615,Z615⟩,⟨(R Z1358 u94 94),(R (R Z5219 u60 60) u124 124),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2076,Z6126,Z2076,Z2076⟩,⟨Z2816,Z7673,Z2816,Z2816⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u118 Z2867 118),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u80 Z752 80),Z3874,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1394,(R (R Z5300 u60 60) u124 124),Z1394,Z1394⟩,⟨Z2096,Z6204,Z2096,Z2096⟩⟩,⟨⟨Z179,(R u45 Z3119 45),Z179,Z179⟩,⟨Z999,(R (R Z4700 u60 60) u124 124),Z999,Z999⟩,⟨(R u30 Z1526 30),(R (R Z5506 u60 60) u124 124),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R Z2294 u124 124),Z6486,(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z341,Z3394,Z341,Z341⟩,⟨(R u118 Z1137 118),(R (R Z4934 u60 60) u124 124),(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1771,(R Z5761 u96 96),Z1771,Z1771⟩,⟨(R u49 Z2499 49),Z6891,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z485,Z3619,Z485,Z485⟩,⟨Z1283,(R Z5143 u78 78),Z1283,Z1283⟩,⟨(R u118 Z1985 118),Z5970,(R u118 Z1985 118),(R u118 Z1985 118)⟩,⟨(R Z2678 u124 124),Z7405,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u128 Z2883 128),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4174 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1415,(R (R Z5370 u60 60) u124 124),Z1415,Z1415⟩,⟨Z2180,Z6320,Z2180,Z2180⟩⟩,⟨⟨(R u1 Z195 1),(R u118 Z3189 118),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1021,(R (R (R Z4765 u60 60) u78 78) u124 124),Z1021,Z1021⟩,⟨(R u30 Z1544 30),(R (R Z5635 u60 60) u124 124),(R u30 Z1544 30),(R u30 Z1544 30)⟩,⟨(R u109 Z2321 109),Z6602,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z366,Z3456,Z366,Z366⟩,⟨(R u23 Z1162 23),(R Z5015 u96 96),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u107 Z1830 107),(R (R (R Z5780 u60 60) u96 96) u124 124),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2521 113),Z6963,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u43 Z522 43),Z3686,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1310,(R Z5160 u78 78),Z1310,Z1310⟩,⟨Z2038,Z6012,Z2038,Z2038⟩,⟨(R u118 Z2763 118),Z7474,(R u118 Z2763 118),(R u118 Z2763 118)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2965,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z922,(R (R Z4360 u60 60) u124 124),Z922,Z922⟩,⟨Z1447,(R (R Z5405 u60 60) u124 124),Z1447,Z1447⟩,⟨(R u43 Z2222 43),Z6370,(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨Z263,(R u128 Z3292 128),Z263,Z263⟩,⟨Z1037,Z4806,Z1037,Z1037⟩,⟨(R u23 Z1587 23),(R (R Z5695 u60 60) u124 124),(R u23 Z1587 23),(R u23 Z1587 23)⟩,⟨(R u45 Z2337 45),Z6721,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u80 Z388 80),Z3505,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u23 Z1207 23),(R Z5071 u78 78),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z1879,(R (R Z5825 u60 60) u124 124),Z1879,Z1879⟩,⟨(R u113 Z2558 113),Z7024,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z587 u16 16),Z3760,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1336,(R Z5181 u78 78),Z1336,Z1336⟩,⟨Z2058,Z6074,Z2058,Z2058⟩,⟨(R u118 Z2782 118),Z7575,(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩⟩,⟨⟨⟨Z141,Z2997,Z141,Z141⟩,⟨Z982,(R Z4574 u96 96),Z982,Z982⟩,⟨Z1506,(R (R (R Z5470 u60 60) u96 96) u124 124),Z1506,Z1506⟩,⟨(R u107 Z2239 107),Z6426,(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z296,Z3326,Z296,Z296⟩,⟨(R u30 Z1097 30),(R (R Z4880 u60 60) u124 124),(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨(R u30 Z1627 30),(R (R Z5729 u60 60) u124 124),(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6819,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u65 Z437 65),Z3579,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1239,(R Z5096 u78 78),Z1239,Z1239⟩,⟨Z1939,Z5859,Z1939,Z1939⟩,⟨Z2628,Z7200,Z2628,Z2628⟩⟩,⟨⟨(R u45 Z631 45),Z3826,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1362,(R (R Z5255 u60 60) u124 124),Z1362,Z1362⟩,⟨Z2080,Z6140,Z2080,Z2080⟩,⟨Z2827,Z7748,Z2827,Z2827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u128 Z2871 128),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z764,Z3881,Z764,Z764⟩,⟨Z1399,Z5308,Z1399,Z1399⟩,⟨Z2100,Z6222,Z2100,Z2100⟩⟩,⟨⟨Z183,(R u109 Z3139 109),Z183,Z183⟩,⟨Z1003,(R (R Z4722 u60 60) u124 124),Z1003,Z1003⟩,⟨(R u30 Z1530 30),(R Z5598 u96 96),(R u30 Z1530 30),(R u30 Z1530 30)⟩,⟨(R u45 Z2307 45),Z6514,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R Z349 u87 87),Z3413,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u23 Z1150 23),(R (R Z4949 u60 60) u124 124),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1778,(R (R (R Z5765 u60 60) u96 96) u124 124),Z1778,Z1778⟩,⟨(R u113 Z2508 113),Z6904,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z499,Z3635,Z499,Z499⟩,⟨Z1290,(R Z5147 u78 78),Z1290,Z1290⟩,⟨Z1991,Z5978,Z1991,Z1991⟩,⟨(R u49 Z2693 49),Z7417,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z2893,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4180 u60 60) u78 78) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1421,(R Z5375 u96 96),Z1421,Z1421⟩,⟨Z2202,Z6328,Z2202,Z2202⟩⟩,⟨⟨(R u65 Z225 65),(R Z3232 u64 64),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1025,(R Z4774 u96 96),Z1025,Z1025⟩,⟨(R u23 Z1574 23),(R (R Z5650 u60 60) u124 124),(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u109 Z2325 109),Z6618,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R Z375 u16 16),Z3463,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u23 Z1166 23),(R (R Z5033 u60 60) u124 124),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z1850,(R Z5785 u96 96),Z1850,Z1850⟩,⟨(R u49 Z2530 49),Z6968,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u107 Z545 107),Z3710,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1316,(R Z5165 u78 78),Z1316,Z1316⟩,⟨Z2046,Z6034,Z2046,Z2046⟩,⟨(R u118 Z2770 118),Z7506,(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z2972 u60 60),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z927,(R (R Z4459 u60 60) u124 124),Z927,Z927⟩,⟨(R (R Z1462 u96 96) u124 124),Z5413,(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨(R u107 Z2226 107),Z6380,(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨Z270,(R u128 (R (R Z3312 u96 96) u124 124) 128),Z270,Z270⟩,⟨Z1041,(R Z4828 u96 96),Z1041,Z1041⟩,⟨Z1591,(R (R Z5706 u60 60) u124 124),Z1591,Z1591⟩,⟨(R u109 Z2357 109),Z6758,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z392,Z3524,Z392,Z392⟩,⟨(R u23 Z1211 23),(R Z5077 u78 78),(R u23 Z1211 23),(R u23 Z1211 23)⟩,⟨Z1886,Z5833,Z1886,Z1886⟩,⟨(R u49 Z2588 49),Z7101,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u80 Z592 80),Z3764,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1343,(R Z5188 u78 78),Z1343,Z1343⟩,⟨Z2062,Z6094,Z2062,Z2062⟩,⟨Z2787,Z7637,Z2787,Z2787⟩⟩⟩,⟨⟨⟨Z160,(R u43 Z3016 43),Z160,Z160⟩,⟨Z986,(R (R (R Z4580 u60 60) u96 96) u124 124),Z986,Z986⟩,⟨(R Z1513 u94 94),Z5476,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u43 Z2243 43),Z6450,(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨Z300,Z3351,Z300,Z300⟩,⟨(R u30 Z1106 30),(R (R Z4891 u60 60) u124 124),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5740 u60 60) u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2457 u16 16),Z6833,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z455,Z3586,Z455,Z455⟩,⟨(R (R Z1248 u87 87) u96 96),(R Z5115 u78 78),(R (R Z1248 u87 87) u96 96),(R (R Z1248 u87 87) u96 96)⟩,⟨Z1956,(R (R Z5863 u60 60) u124 124),Z1956,Z1956⟩,⟨(R Z2652 u60 60),Z7228,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u109 Z660 109),Z3831,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1382,(R Z5268 u96 96),Z1382,Z1382⟩,⟨Z2084,Z6158,Z2084,Z2084⟩,⟨(R Z2837 u87 87),Z7805,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2847,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u30 Z688 30),Z3847,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1387,(R Z5275 u96 96),Z1387,Z1387⟩,⟨Z2089,Z6178,Z2089,Z2089⟩⟩,⟨⟨Z166,(R u107 Z3044 107),Z166,Z166⟩,⟨Z992,Z4624,Z992,Z992⟩,⟨Z1518,Z5489,Z1518,Z1518⟩,⟨(R u43 Z2251 43),Z6466,(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨(R u23 Z317 23),Z3373,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨Z1124,(R (R Z4901 u60 60) u124 124),Z1124,Z1124⟩,⟨Z1742,(R (R Z5751 u60 60) u124 124),Z1742,Z1742⟩,⟨(R u128 (R u80 Z2477 80) 128),Z6866,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩⟩,⟨⟨Z474,Z3603,Z474,Z474⟩,⟨(R Z1253 u96 96),(R Z5127 u78 78),(R Z1253 u96 96),(R Z1253 u96 96)⟩,⟨(R Z1968 u54 54),(R (R Z5872 u60 60) u124 124),(R Z1968 u54 54),(R Z1968 u54 54)⟩,⟨Z2664,Z7249,Z2664,Z2664⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2876,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u80 Z812 80),Z3886,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨Z1408,Z5321,Z1408,Z1408⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6300,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩⟩,⟨⟨Z188,(R u109 Z3150 109),Z188,Z188⟩,⟨Z1008,(R (R Z4748 u60 60) u124 124),Z1008,Z1008⟩,⟨(R u30 Z1535 30),(R Z5609 u96 96),(R u30 Z1535 30),(R u30 Z1535 30)⟩,⟨(R u45 Z2312 45),Z6546,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z354,Z3433,Z354,Z354⟩,⟨(R u23 Z1155 23),(R (R Z4999 u60 60) u124 124),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1784,(R (R (R Z5771 u60 60) u96 96) u124 124),Z1784,Z1784⟩,⟨(R u113 Z2513 113),Z6940,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z507 u78 78),Z3671,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1302,(R (R Z5153 u78 78) u96 96),Z1302,Z1302⟩,⟨Z2020,Z5998,Z2020,Z2020⟩,⟨(R u118 (R u113 Z2714 113) 118),Z7428,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u113 Z2930 113),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z904,(R (R Z4304 u60 60) u124 124),Z904,Z904⟩,⟨Z1434,(R Z5380 u96 96),Z1434,Z1434⟩,⟨(R u43 Z2212 43),Z6344,(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩,⟨⟨(R u65 Z233 65),(R u128 Z3238 128),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1030,Z4790,Z1030,Z1030⟩,⟨Z1579,(R Z5667 u96 96),Z1579,Z1579⟩,⟨(R u45 Z2330 45),Z6654,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u80 Z381 80),Z3489,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u23 Z1172 23),(R (R Z5054 u60 60) u124 124),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨Z1862,(R (R Z5793 u60 60) u124 124),Z1862,Z1862⟩,⟨(R u113 Z2551 113),Z6976,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u107 Z556 107),Z3724,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1321,(R Z5170 u78 78),Z1321,Z1321⟩,⟨Z2051,Z6054,Z2051,Z2051⟩,⟨(R u118 Z2775 118),Z7552,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2990,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z934,(R (R Z4504 u60 60) u124 124),Z934,Z934⟩,⟨(R u30 Z1468 30),(R Z5444 u96 96),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u107 Z2232 107),Z6402,(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z283,Z3317,Z283,Z283⟩,⟨(R Z1089 u87 87),(R Z4859 u96 96),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1617,(R Z5715 u96 96),Z1617,Z1617⟩,⟨(R Z2381 u78 78),Z6794,(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨(R u80 Z397 80),Z3555,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1216,(R Z5084 u78 78),Z1216,Z1216⟩,⟨(R u45 Z1892 45),(R (R Z5840 u60 60) u124 124),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2605 113),Z7112,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u80 Z604 80),Z3774,(R u80 Z604 80),(R u80 Z604 80)⟩,⟨(R Z1354 u94 94),Z5199,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2067,Z6118,Z2067,Z2067⟩,⟨(R u23 Z2805 23),Z7662,(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z2864 u54 54) u64 64),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z747 u16 16),Z3866,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1391,(R (R Z5289 u60 60) u124 124),Z1391,Z1391⟩,⟨Z2093,Z6190,Z2093,Z2093⟩⟩,⟨⟨Z175,(R u45 Z3108 45),Z175,Z175⟩,⟨Z996,(R (R Z4682 u60 60) u124 124),Z996,Z996⟩,⟨(R u30 Z1523 30),(R (R Z5500 u60 60) u124 124),(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨(R u107 Z2273 107),Z6476,(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z331,Z3380,Z331,Z331⟩,⟨(R u118 Z1131 118),(R Z4910 u78 78),(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z1768,(R Z5756 u96 96),Z1768,Z1768⟩,⟨(R u49 Z2491 49),Z6872,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z480,Z3616,Z480,Z480⟩,⟨Z1278,(R (R (R Z5135 u60 60) u78 78) u124 124),Z1278,Z1278⟩,⟨(R u118 Z1981 118),Z5958,(R u118 Z1981 118),(R u118 Z1981 118)⟩,⟨Z2673,Z7398,Z2673,Z2673⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u128 (R u118 Z2880 118) 128),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u80 (R Z827 u78 78) 80) u96 96),(R (R Z4110 u60 60) u124 124),(R (R u80 (R Z827 u78 78) 80) u96 96),(R (R u80 (R Z827 u78 78) 80) u96 96)⟩,⟨Z1412,(R (R Z5349 u60 60) u124 124),Z1412,Z1412⟩,⟨Z2176,Z6310,Z2176,Z2176⟩⟩,⟨⟨Z192,(R u30 Z3165 30),Z192,Z192⟩,⟨Z1018,(R Z4759 u78 78),Z1018,Z1018⟩,⟨(R u30 Z1540 30),(R (R Z5622 u60 60) u124 124),(R u30 Z1540 30),(R u30 Z1540 30)⟩,⟨(R u109 Z2316 109),Z6558,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z360,Z3451,Z360,Z360⟩,⟨(R u23 Z1159 23),(R Z5012 u96 96),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u107 Z1819 107),(R (R (R Z5776 u60 60) u96 96) u124 124),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2517 113),Z6949,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z511 u78 78),Z3679,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1307,(R Z5157 u78 78),Z1307,Z1307⟩,⟨Z2032,Z6006,Z2032,Z2032⟩,⟨(R u113 Z2725 113),Z7442,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2946,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z908,(R (R Z4357 u60 60) u124 124),Z908,Z908⟩,⟨(R Z1439 u60 60),Z5384,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u43 Z2217 43),Z6358,(R u43 Z2217 43),(R u43 Z2217 43)⟩⟩,⟨⟨Z247,(R u128 Z3244 128),Z247,Z247⟩,⟨Z1034,(R (R Z4796 u60 60) u124 124),Z1034,Z1034⟩,⟨(R u23 Z1583 23),(R (R Z5677 u60 60) u124 124),(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u45 Z2334 45),Z6713,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z385,Z3496,Z385,Z385⟩,⟨(R u23 Z1204 23),(R Z5065 u78 78),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z1867,(R (R Z5811 u60 60) u124 124),Z1867,Z1867⟩,⟨(R u118 (R u113 Z2555 113) 118),Z6995,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨Z565,Z3756,Z565,Z565⟩,⟨(R u30 Z1326 30),(R Z5177 u78 78),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2055,Z6064,Z2055,Z2055⟩,⟨(R u118 Z2779 118),Z7571,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z2994 u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z970,(R (R Z4543 u60 60) u124 124),Z970,Z970⟩,⟨Z1503,Z5458,Z1503,Z1503⟩,⟨(R u107 Z2236 107),Z6418,(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨Z292,Z3323,Z292,Z292⟩,⟨(R Z1094 u87 87),(R Z4866 u96 96),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R (R Z1623 u87 87) u96 96),Z5720,(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6806,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u1 Z414 1),Z3572,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1220,(R Z5091 u78 78),Z1220,Z1220⟩,⟨(R u109 Z1930 109),(R (R Z5850 u60 60) u124 124),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2616 113),Z7146,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z618,Z3799,Z618,Z618⟩,⟨(R Z1359 u94 94),(R (R Z5244 u60 60) u124 124),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2077,Z6130,Z2077,Z2077⟩,⟨Z2818,Z7675,Z2818,Z2818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u128 (R u118 Z2868 118) 128),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u80 Z753 80),Z3875,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1395,Z5301,Z1395,Z1395⟩,⟨Z2097,Z6206,Z2097,Z2097⟩⟩,⟨⟨Z180,(R u45 Z3121 45),Z180,Z180⟩,⟨Z1000,(R (R Z4710 u60 60) u124 124),Z1000,Z1000⟩,⟨(R u30 Z1527 30),(R (R Z5507 u60 60) u124 124),(R u30 Z1527 30),(R u30 Z1527 30)⟩,⟨(R u45 Z2299 45),Z6494,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z344,Z3395,Z344,Z344⟩,⟨(R u118 Z1140 118),Z4941,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1772,(R Z5762 u96 96),Z1772,Z1772⟩,⟨(R u49 Z2505 49),Z6895,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z488,Z3620,Z488,Z488⟩,⟨Z1284,(R Z5144 u78 78),Z1284,Z1284⟩,⟨(R u118 Z1986 118),Z5972,(R u118 Z1986 118),(R u118 Z1986 118)⟩,⟨(R Z2679 u124 124),Z7406,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u128 Z2884 128),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4177 u60 60) u78 78) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1416,Z5371,Z1416,Z1416⟩,⟨Z2197,Z6322,Z2197,Z2197⟩⟩,⟨⟨(R u1 Z200 1),(R u128 (R u118 Z3195 118) 128),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1022,(R Z4766 u78 78),Z1022,Z1022⟩,⟨(R u30 Z1545 30),(R (R Z5640 u60 60) u124 124),(R u30 Z1545 30),(R u30 Z1545 30)⟩,⟨(R u109 Z2322 109),Z6606,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z369,Z3458,Z369,Z369⟩,⟨(R u23 Z1163 23),(R (R (R Z5018 u60 60) u96 96) u124 124),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z1833,(R Z5781 u96 96),Z1833,Z1833⟩,⟨Z2522,Z6964,Z2522,Z2522⟩⟩,⟨⟨(R u43 Z525 43),Z3688,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u30 Z1312 30),(R (R (R Z5162 u60 60) u78 78) u124 124),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2041,Z6018,Z2041,Z2041⟩,⟨(R u118 Z2764 118),Z7489,(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩⟩,⟨⟨⟨Z87,(R Z2968 u60 60),Z87,Z87⟩,⟨Z923,Z4422,Z923,Z923⟩,⟨Z1453,Z5408,Z1453,Z1453⟩,⟨(R u43 Z2223 43),Z6372,(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨Z267,(R u128 Z3293 128),Z267,Z267⟩,⟨Z1038,Z4808,Z1038,Z1038⟩,⟨Z1588,(R (R Z5699 u60 60) u124 124),Z1588,Z1588⟩,⟨(R u45 Z2338 45),Z6725,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z389,Z3517,Z389,Z389⟩,⟨(R u23 Z1208 23),(R Z5072 u78 78),(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨Z1882,Z5826,Z1882,Z1882⟩,⟨Z2575,Z7041,Z2575,Z2575⟩⟩,⟨⟨(R Z588 u16 16),Z3761,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1337,(R Z5182 u78 78),Z1337,Z1337⟩,⟨Z2059,Z6078,Z2059,Z2059⟩,⟨(R u118 Z2783 118),Z7576,(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩⟩,⟨⟨⟨Z156,(R Z2998 u124 124),Z156,Z156⟩,⟨(R Z983 u87 87),(R (R (R Z4577 u60 60) u96 96) u124 124),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1507,(R Z5472 u96 96),Z1507,Z1507⟩,⟨(R u107 Z2240 107),Z6430,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨(R Z297 u78 78),Z3328,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1098,Z4881,Z1098,Z1098⟩,⟨Z1630,Z5733,Z1630,Z1630⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6821,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u65 Z440 65),Z3581,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1240,(R Z5097 u78 78),Z1240,Z1240⟩,⟨Z1943,(R (R Z5860 u60 60) u124 124),Z1943,Z1943⟩,⟨Z2647,Z7203,Z2647,Z2647⟩⟩,⟨⟨(R u45 Z634 45),Z3827,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1365,(R Z5258 u96 96),Z1365,Z1365⟩,⟨Z2081,Z6142,Z2081,Z2081⟩,⟨Z2830,Z7754,Z2830,Z2830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2872,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z767,Z3882,Z767,Z767⟩,⟨Z1400,(R (R Z5310 u60 60) u124 124),Z1400,Z1400⟩,⟨Z2101,Z6226,Z2101,Z2101⟩⟩,⟨⟨Z184,(R u109 Z3141 109),Z184,Z184⟩,⟨Z1004,(R (R Z4723 u60 60) u124 124),Z1004,Z1004⟩,⟨(R u30 Z1531 30),Z5602,(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u45 Z2308 45),Z6522,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨(R Z350 u87 87),Z3415,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u23 Z1151 23),Z4950,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1779,(R Z5766 u96 96),Z1779,Z1779⟩,⟨(R u113 Z2509 113),Z6905,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z500,Z3637,Z500,Z500⟩,⟨Z1292,(R (R Z5148 u78 78) u96 96),Z1292,Z1292⟩,⟨Z1996,Z5982,Z1996,Z1996⟩,⟨(R u49 Z2694 49),Z7418,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u49 Z2902 49),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4241 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1424,(R Z5376 u96 96),Z1424,Z1424⟩,⟨Z2203,Z6330,Z2203,Z2203⟩⟩,⟨⟨(R u65 Z226 65),(R Z3234 u64 64),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1026,(R (R Z4781 u60 60) u124 124),Z1026,Z1026⟩,⟨Z1575,(R (R Z5651 u60 60) u124 124),Z1575,Z1575⟩,⟨(R u109 Z2326 109),Z6620,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z377 u16 16),Z3464,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u23 Z1167 23),(R (R Z5039 u60 60) u124 124),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1853,(R (R (R Z5786 u60 60) u96 96) u124 124),Z1853,Z1853⟩,⟨(R u49 Z2531 49),Z6969,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u107 Z547 107),Z3712,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1317,(R Z5166 u78 78),Z1317,Z1317⟩,⟨Z2047,Z6042,Z2047,Z2047⟩,⟨(R u118 Z2771 118),Z7507,(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z2978,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z930,(R (R Z4460 u60 60) u124 124),Z930,Z930⟩,⟨(R (R Z1464 u96 96) u124 124),(R (R Z5415 u60 60) u124 124),(R (R Z1464 u96 96) u124 124),(R (R Z1464 u96 96) u124 124)⟩,⟨(R u107 Z2227 107),Z6382,(R u107 Z2227 107),(R u107 Z2227 107)⟩⟩,⟨⟨Z272,(R u128 (R (R Z3313 u96 96) u124 124) 128),Z272,Z272⟩,⟨Z1042,(R (R Z4835 u60 60) u124 124),Z1042,Z1042⟩,⟨(R u23 Z1592 23),(R Z5709 u96 96),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u109 Z2358 109),Z6779,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u80 Z393 80),Z3536,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1212,(R (R Z5078 u78 78) u96 96),Z1212,Z1212⟩,⟨Z1887,(R (R Z5835 u60 60) u124 124),Z1887,Z1887⟩,⟨(R u49 Z2591 49),Z7104,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z593,Z3765,Z593,Z593⟩,⟨Z1347,(R Z5189 u78 78),Z1347,Z1347⟩,⟨Z2063,Z6102,Z2063,Z2063⟩,⟨Z2795,Z7644,Z2795,Z2795⟩⟩⟩,⟨⟨⟨Z161,(R u43 Z3018 43),Z161,Z161⟩,⟨(R Z988 u87 87),(R Z4584 u96 96),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R Z1514 u94 94),(R (R Z5478 u60 60) u124 124),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u43 Z2244 43),Z6454,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨(R u23 Z308 23),Z3352,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1107,Z4892,Z1107,Z1107⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5743,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6842,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z459,Z3598,Z459,Z459⟩,⟨(R (R Z1249 u87 87) u96 96),(R Z5116 u78 78),(R (R Z1249 u87 87) u96 96),(R (R Z1249 u87 87) u96 96)⟩,⟨(R Z1964 u54 54),(R (R Z5866 u60 60) u124 124),(R Z1964 u54 54),(R Z1964 u54 54)⟩,⟨(R Z2653 u60 60),Z7230,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u109 Z663 109),Z3832,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1383,(R Z5269 u96 96),Z1383,Z1383⟩,⟨Z2085,Z6160,Z2085,Z2085⟩,⟨(R Z2838 u87 87),Z7820,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2850,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z693 u16 16),Z3848,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1388,(R Z5276 u96 96),Z1388,Z1388⟩,⟨Z2090,Z6182,Z2090,Z2090⟩⟩,⟨⟨Z167,(R u107 Z3045 107),Z167,Z167⟩,⟨Z993,(R (R Z4640 u60 60) u124 124),Z993,Z993⟩,⟨(R u30 Z1520 30),(R (R Z5491 u60 60) u124 124),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u107 Z2269 107),Z6470,(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨(R u23 Z320 23),Z3375,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u118 Z1125 118),(R (R Z4902 u60 60) u124 124),(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1754,(R Z5753 u96 96),Z1754,Z1754⟩,⟨(R u128 (R u80 Z2480 80) 128),Z6867,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩⟩,⟨⟨Z475,Z3613,Z475,Z475⟩,⟨Z1254,(R (R Z5128 u78 78) u96 96),Z1254,Z1254⟩,⟨(R Z1969 u54 54),Z5903,(R Z1969 u54 54),(R Z1969 u54 54)⟩,⟨Z2666,Z7255,Z2666,Z2666⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u128 (R u118 Z2877 118) 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u80 Z821 80),(R Z3979 u78 78),(R u80 Z821 80),(R u80 Z821 80)⟩,⟨Z1409,(R (R Z5324 u60 60) u124 124),Z1409,Z1409⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6302,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩⟩,⟨⟨Z189,(R u109 Z3151 109),Z189,Z189⟩,⟨Z1009,(R Z4752 u78 78),Z1009,Z1009⟩,⟨(R u30 Z1536 30),(R Z5611 u96 96),(R u30 Z1536 30),(R u30 Z1536 30)⟩,⟨(R u109 Z2313 109),Z6548,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z356,Z3434,Z356,Z356⟩,⟨(R u23 Z1156 23),Z5000,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨(R u43 Z1789 43),(R Z5772 u96 96),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2514 113),Z6941,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z508 u78 78),Z3672,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1304,(R (R (R (R Z5154 u60 60) u78 78) u96 96) u124 124),Z1304,Z1304⟩,⟨Z2021,Z6000,Z2021,Z2021⟩,⟨(R u113 Z2718 113),Z7429,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u113 Z2934 113),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z905,Z4305,Z905,Z905⟩,⟨(R Z1435 u60 60),(R Z5381 u96 96),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u43 Z2213 43),Z6350,(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨(R u65 Z237 65),(R u128 Z3239 128),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1031,Z4792,Z1031,Z1031⟩,⟨(R u23 Z1580 23),(R (R (R Z5669 u60 60) u96 96) u124 124),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u45 Z2331 45),Z6664,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z382,Z3491,Z382,Z382⟩,⟨(R u23 Z1173 23),(R (R Z5055 u60 60) u124 124),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z1863,Z5794,Z1863,Z1863⟩,⟨(R u113 Z2552 113),Z6977,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u107 Z557 107),Z3733,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1322,(R Z5171 u78 78),Z1322,Z1322⟩,⟨Z2052,Z6056,Z2052,Z2052⟩,⟨(R u118 Z2776 118),Z7554,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2991,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z936,(R Z4514 u96 96),Z936,Z936⟩,⟨(R u30 Z1471 30),(R (R Z5451 u60 60) u124 124),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u107 Z2233 107),Z6404,(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z285,Z3318,Z285,Z285⟩,⟨(R Z1090 u87 87),(R Z4860 u96 96),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R (R Z1619 u87 87) u96 96),(R Z5716 u96 96),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6796,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u80 Z399 80),Z3557,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1217,(R (R (R Z5085 u60 60) u78 78) u124 124),Z1217,Z1217⟩,⟨(R u109 Z1918 109),Z5842,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2612 113),Z7115,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z605,Z3793,Z605,Z605⟩,⟨(R Z1355 u94 94),(R (R Z5205 u60 60) u124 124),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2068,Z6122,Z2068,Z2068⟩,⟨(R u23 Z2807 23),Z7664,(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z2865 u64 64),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z748 u16 16),Z3868,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1392,Z5290,Z1392,Z1392⟩,⟨Z2094,Z6194,Z2094,Z2094⟩⟩,⟨⟨Z176,(R u45 Z3115 45),Z176,Z176⟩,⟨Z997,(R (R Z4684 u60 60) u124 124),Z997,Z997⟩,⟨(R u30 Z1524 30),(R (R Z5503 u60 60) u124 124),(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R u107 Z2275 107),Z6482,(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z333,Z3392,Z333,Z333⟩,⟨Z1133,(R (R Z4911 u78 78) u96 96),Z1133,Z1133⟩,⟨Z1769,(R Z5757 u96 96),Z1769,Z1769⟩,⟨(R u49 Z2495 49),Z6886,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z483,Z3617,Z483,Z483⟩,⟨Z1279,(R (R Z5138 u78 78) u96 96),Z1279,Z1279⟩,⟨Z1982,Z5960,Z1982,Z1982⟩,⟨(R Z2675 u124 124),Z7399,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u128 (R u118 Z2881 118) 128),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u80 Z828 80) u96 96),(R (R Z4112 u60 60) u124 124),(R (R u80 Z828 80) u96 96),(R (R u80 Z828 80) u96 96)⟩,⟨Z1413,(R (R Z5360 u60 60) u124 124),Z1413,Z1413⟩,⟨Z2177,Z6312,Z2177,Z2177⟩⟩,⟨⟨Z193,(R (R Z3179 u54 54) u64 64),Z193,Z193⟩,⟨Z1019,(R Z4760 u78 78),Z1019,Z1019⟩,⟨(R u30 Z1541 30),(R (R Z5629 u60 60) u124 124),(R u30 Z1541 30),(R u30 Z1541 30)⟩,⟨(R u109 Z2317 109),Z6560,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z363,Z3452,Z363,Z363⟩,⟨(R u23 Z1160 23),(R Z5013 u96 96),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u107 Z1827 107),(R Z5777 u96 96),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2518 113),Z6959,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z512,Z3680,Z512,Z512⟩,⟨(R u30 Z1308 30),(R Z5158 u78 78),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2034,Z6008,Z2034,Z2034⟩,⟨(R u113 Z2726 113),Z7448,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2952,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z920,(R (R Z4358 u60 60) u124 124),Z920,Z920⟩,⟨Z1441,(R (R Z5387 u60 60) u124 124),Z1441,Z1441⟩,⟨(R u43 Z2218 43),Z6362,(R u43 Z2218 43),(R u43 Z2218 43)⟩⟩,⟨⟨Z261,(R u128 Z3246 128),Z261,Z261⟩,⟨Z1035,(R Z4803 u96 96),Z1035,Z1035⟩,⟨Z1585,(R (R Z5684 u60 60) u124 124),Z1585,Z1585⟩,⟨(R u45 Z2335 45),Z6718,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z386,Z3498,Z386,Z386⟩,⟨(R u23 Z1205 23),(R Z5067 u78 78),(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨Z1876,Z5812,Z1876,Z1876⟩,⟨(R u113 Z2556 113),Z7010,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z579,Z3758,Z579,Z579⟩,⟨Z1327,(R Z5179 u78 78),Z1327,Z1327⟩,⟨Z2056,Z6070,Z2056,Z2056⟩,⟨(R u118 Z2780 118),Z7572,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z2995 u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z971,(R (R Z4544 u60 60) u124 124),Z971,Z971⟩,⟨Z1504,Z5459,Z1504,Z1504⟩,⟨(R u107 Z2237 107),Z6420,(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨(R Z294 u78 78),Z3324,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1095,(R Z4867 u96 96),Z1095,Z1095⟩,⟨(R Z1624 u87 87),Z5721,(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6811,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u1 Z423 1),Z3575,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1221,(R (R Z5092 u78 78) u96 96),Z1221,Z1221⟩,⟨(R u109 Z1931 109),(R (R Z5854 u60 60) u124 124),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2617 113),Z7160,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u45 Z622 45),Z3800,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1360,Z5247,Z1360,Z1360⟩,⟨Z2078,Z6132,Z2078,Z2078⟩,⟨Z2819,Z7695,Z2819,Z2819⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u118 Z2869 118),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u80 Z755 80),Z3876,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1397,(R (R Z5304 u60 60) u124 124),Z1397,Z1397⟩,⟨Z2098,Z6210,Z2098,Z2098⟩⟩,⟨⟨Z181,(R u109 Z3134 109),Z181,Z181⟩,⟨Z1001,(R (R Z4712 u60 60) u124 124),Z1001,Z1001⟩,⟨(R u30 Z1528 30),(R Z5588 u96 96),(R u30 Z1528 30),(R u30 Z1528 30)⟩,⟨(R u45 Z2300 45),Z6502,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R Z347 u87 87),Z3399,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R Z1142 u94 94),(R Z4942 u96 96),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1774,(R Z5763 u96 96),Z1774,Z1774⟩,⟨(R u113 Z2506 113),Z6896,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z489,Z3632,Z489,Z489⟩,⟨Z1286,(R (R (R Z5145 u60 60) u78 78) u124 124),Z1286,Z1286⟩,⟨(R u118 Z1988 118),Z5974,(R u118 Z1988 118),(R u118 Z1988 118)⟩,⟨(R Z2680 u124 124),Z7411,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z2885,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4178 u60 60) u78 78) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1418,(R Z5373 u96 96),Z1418,Z1418⟩,⟨Z2200,Z6324,Z2200,Z2200⟩⟩,⟨⟨(R u1 Z206 1),(R u128 (R u118 Z3198 118) 128),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1023,(R Z4767 u78 78),Z1023,Z1023⟩,⟨Z1572,(R (R Z5644 u60 60) u124 124),Z1572,Z1572⟩,⟨(R u109 Z2323 109),Z6610,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z372,Z3460,Z372,Z372⟩,⟨(R u23 Z1164 23),(R Z5019 u96 96),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1837,(R (R (R Z5783 u60 60) u96 96) u124 124),Z1837,Z1837⟩,⟨(R u49 Z2524 49),Z6965,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u43 Z531 43),Z3707,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u30 Z1313 30),(R Z5163 u78 78),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2043,Z6022,Z2043,Z2043⟩,⟨(R u118 Z2768 118),Z7502,(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩⟩,⟨⟨⟨Z88,(R Z2970 u60 60),Z88,Z88⟩,⟨Z924,(R (R Z4457 u60 60) u124 124),Z924,Z924⟩,⟨(R Z1460 u96 96),(R (R Z5409 u60 60) u124 124),(R Z1460 u96 96),(R Z1460 u96 96)⟩,⟨(R u43 Z2224 43),Z6374,(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨Z268,(R u128 Z3298 128),Z268,Z268⟩,⟨Z1039,Z4809,Z1039,Z1039⟩,⟨(R u23 Z1589 23),(R (R Z5702 u60 60) u124 124),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u45 Z2339 45),Z6736,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u80 Z390 80),Z3521,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u23 Z1209 23),(R Z5075 u78 78),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z1884,(R (R Z5829 u60 60) u124 124),Z1884,Z1884⟩,⟨(R u49 Z2576 49),Z7079,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z590 u16 16),Z3762,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1341,(R (R (R Z5184 u60 60) u78 78) u124 124),Z1341,Z1341⟩,⟨Z2060,Z6082,Z2060,Z2060⟩,⟨(R u118 Z2784 118),Z7591,(R u118 Z2784 118),(R u118 Z2784 118)⟩⟩⟩,⟨⟨⟨Z158,Z2999,Z158,Z158⟩,⟨(R Z984 u87 87),(R (R (R Z4578 u60 60) u96 96) u124 124),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1509,Z5474,Z1509,Z1509⟩,⟨(R u107 Z2241 107),Z6438,(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨(R Z298 u78 78),Z3337,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u30 Z1100 30),Z4885,(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨(R u30 Z1636 30),Z5734,(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨Z2435,Z6823,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z446 65),Z3582,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1243,(R Z5098 u78 78),Z1243,Z1243⟩,⟨Z1947,(R (R Z5861 u60 60) u124 124),Z1947,Z1947⟩,⟨(R Z2650 u60 60),Z7205,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u109 Z657 109),Z3829,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1371,(R (R Z5265 u60 60) u124 124),Z1371,Z1371⟩,⟨Z2082,Z6146,Z2082,Z2082⟩,⟨(R Z2835 u87 87),Z7797,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z2873,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z776,Z3883,Z776,Z776⟩,⟨Z1401,(R (R Z5311 u60 60) u124 124),Z1401,Z1401⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6294,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩⟩,⟨⟨Z185,(R u109 Z3143 109),Z185,Z185⟩,⟨Z1005,(R (R Z4724 u60 60) u124 124),Z1005,Z1005⟩,⟨(R u30 Z1532 30),(R (R Z5605 u60 60) u124 124),(R u30 Z1532 30),(R u30 Z1532 30)⟩,⟨(R u45 Z2309 45),Z6538,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R Z351 u87 87),Z3417,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u23 Z1152 23),(R (R Z4963 u60 60) u124 124),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1780,(R Z5767 u96 96),Z1780,Z1780⟩,⟨(R u113 Z2510 113),Z6933,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z501,Z3639,Z501,Z501⟩,⟨Z1293,(R (R Z5149 u78 78) u96 96),Z1293,Z1293⟩,⟨Z2006,Z5984,Z2006,Z2006⟩,⟨(R u118 (R u113 Z2708 113) 118),Z7420,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u113 Z2921 113),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4242 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1425,(R Z5377 u96 96),Z1425,Z1425⟩,⟨Z2204,Z6332,Z2204,Z2204⟩⟩,⟨⟨(R u65 Z227 65),(R Z3235 u64 64),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1027,Z4782,Z1027,Z1027⟩,⟨Z1576,(R Z5653 u96 96),Z1576,Z1576⟩,⟨(R u109 Z2327 109),Z6630,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R Z378 u16 16),Z3465,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u23 Z1168 23),(R (R Z5044 u60 60) u124 124),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z1856,(R (R (R Z5787 u60 60) u96 96) u124 124),Z1856,Z1856⟩,⟨(R u49 Z2532 49),Z6972,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u107 Z548 107),Z3715,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u30 Z1318 30),(R Z5167 u78 78),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2048,Z6044,Z2048,Z2048⟩,⟨(R u118 Z2772 118),Z7523,(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2979,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z931,(R (R Z4501 u60 60) u124 124),Z931,Z931⟩,⟨(R (R Z1465 u96 96) u124 124),(R (R Z5416 u60 60) u124 124),(R (R Z1465 u96 96) u124 124),(R (R Z1465 u96 96) u124 124)⟩,⟨(R u107 Z2228 107),Z6384,(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨Z273,(R u128 (R Z3314 u96 96) 128),Z273,Z273⟩,⟨Z1067,(R (R Z4846 u60 60) u124 124),Z1067,Z1067⟩,⟨Z1610,(R Z5711 u96 96),Z1610,Z1610⟩,⟨(R u109 Z2360 109),Z6781,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u80 Z394 80),Z3540,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1213,(R Z5080 u78 78),Z1213,Z1213⟩,⟨Z1888,(R (R Z5836 u60 60) u124 124),Z1888,Z1888⟩,⟨(R u113 Z2602 113),Z7108,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u80 Z596 80),Z3767,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1348,(R (R (R Z5190 u60 60) u78 78) u124 124),Z1348,Z1348⟩,⟨Z2064,Z6110,Z2064,Z2064⟩,⟨(R u23 Z2796 23),Z7646,(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩⟩,⟨⟨⟨Z162,(R u107 Z3037 107),Z162,Z162⟩,⟨Z989,Z4592,Z989,Z989⟩,⟨(R Z1515 u94 94),Z5484,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u43 Z2246 43),Z6456,(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z309,Z3357,Z309,Z309⟩,⟨(R u30 Z1109 30),(R (R Z4895 u60 60) u124 124),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5744 u60 60) u124 124),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6843,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z466,Z3599,Z466,Z466⟩,⟨(R Z1250 u87 87),(R (R Z5117 u78 78) u96 96),(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨Z1965,(R (R Z5867 u60 60) u124 124),Z1965,Z1965⟩,⟨(R Z2654 u60 60),Z7232,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u109 Z664 109),Z3842,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1384,(R Z5271 u96 96),Z1384,Z1384⟩,⟨Z2086,Z6162,Z2086,Z2086⟩,(R Z2839 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z2859,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z724,Z3854,Z724,Z724⟩,⟨Z1389,(R (R Z5282 u60 60) u124 124),Z1389,Z1389⟩,⟨Z2091,Z6186,Z2091,Z2091⟩⟩,⟨⟨Z173,(R Z3047 u124 124),Z173,Z173⟩,⟨Z994,(R (R Z4662 u60 60) u124 124),Z994,Z994⟩,⟨(R u30 Z1521 30),Z5493,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u107 Z2270 107),Z6472,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z328,Z3376,Z328,Z328⟩,⟨Z1127,(R Z4905 u78 78),Z1127,Z1127⟩,⟨Z1755,(R Z5754 u96 96),Z1755,Z1755⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6869,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩⟩,⟨⟨Z477,Z3614,Z477,Z477⟩,⟨Z1275,(R Z5130 u78 78),Z1275,Z1275⟩,⟨(R u118 Z1975 118),Z5954,(R u118 Z1975 118),(R u118 Z1975 118)⟩,⟨Z2667,Z7266,Z2667,Z2667⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u118 Z2878 118),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u80 (R Z824 u78 78) 80) u96 96),(R (R Z4038 u60 60) u124 124),(R (R u80 (R Z824 u78 78) 80) u96 96),(R (R u80 (R Z824 u78 78) 80) u96 96)⟩,⟨Z1410,Z5341,Z1410,Z1410⟩,⟨Z2155,Z6304,Z2155,Z2155⟩⟩,⟨⟨Z190,Z3153,Z190,Z190⟩,⟨Z1016,(R Z4753 u78 78),Z1016,Z1016⟩,⟨(R u30 Z1538 30),(R (R (R Z5614 u60 60) u96 96) u124 124),(R u30 Z1538 30),(R u30 Z1538 30)⟩,⟨(R u109 Z2314 109),Z6550,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z357,Z3436,Z357,Z357⟩,⟨(R u23 Z1157 23),(R Z5002 u96 96),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨(R u107 Z1815 107),(R Z5773 u96 96),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2515 113),Z6943,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z509,Z3675,Z509,Z509⟩,⟨Z1305,(R (R Z5155 u78 78) u96 96),Z1305,Z1305⟩,⟨Z2022,Z6002,Z2022,Z2022⟩,⟨(R u113 Z2719 113),Z7431,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u113 Z2937 113),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z906,Z4307,Z906,Z906⟩,⟨(R Z1436 u60 60),Z5382,(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u43 Z2214 43),Z6354,(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨(R u65 Z239 65),(R u128 Z3241 128),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1032,Z4794,Z1032,Z1032⟩,⟨(R u23 Z1581 23),(R Z5670 u96 96),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u45 Z2332 45),Z6666,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z383,Z3493,Z383,Z383⟩,⟨Z1201,(R Z5058 u78 78),Z1201,Z1201⟩,⟨Z1864,(R (R Z5804 u60 60) u124 124),Z1864,Z1864⟩,⟨(R u118 (R u113 Z2553 113) 118),Z6979,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨(R u107 Z558 107),Z3735,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u30 Z1324 30),(R Z5173 u78 78),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2053,Z6058,Z2053,Z2053⟩,⟨(R u118 Z2777 118),Z7568,(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2992,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u23 Z941 23),(R (R Z4541 u60 60) u124 124),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u30 Z1472 30),Z5453,(R u30 Z1472 30),(R u30 Z1472 30)⟩,⟨(R u107 Z2234 107),Z6406,(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z286,Z3320,Z286,Z286⟩,⟨(R Z1091 u87 87),(R Z4864 u96 96),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R (R Z1620 u87 87) u96 96),Z5718,(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6800,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z402,Z3559,Z402,Z402⟩,⟨Z1218,(R Z5089 u78 78),Z1218,Z1218⟩,⟨(R u109 Z1924 109),(R (R Z5844 u60 60) u124 124),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2613 113),Z7116,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u80 Z608 80),Z3794,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R Z1356 u94 94),(R Z5212 u96 96),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2069,Z6124,Z2069,Z2069⟩,⟨Z2815,Z7667,Z2815,Z2815⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z2866 u54 54) u64 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z749 u16 16),Z3873,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1393,(R (R Z5295 u60 60) u124 124),Z1393,Z1393⟩,⟨Z2095,Z6202,Z2095,Z2095⟩⟩,⟨⟨Z177,(R u45 Z3117 45),Z177,Z177⟩,⟨Z998,(R (R Z4698 u60 60) u124 124),Z998,Z998⟩,⟨(R u30 Z1525 30),Z5505,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u107 Z2277 107),Z6484,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z335,Z3393,Z335,Z335⟩,⟨(R u118 Z1134 118),(R (R (R Z4918 u60 60) u78 78) u124 124),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1770,(R (R (R Z5758 u60 60) u96 96) u124 124),Z1770,Z1770⟩,⟨(R u49 Z2496 49),Z6889,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z484,Z3618,Z484,Z484⟩,⟨Z1281,(R Z5142 u78 78),Z1281,Z1281⟩,⟨(R u118 Z1983 118),Z5962,(R u118 Z1983 118),(R u118 Z1983 118)⟩,⟨(R Z2676 u124 124),Z7401,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u118 Z2882 118),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u80 (R Z829 u78 78) 80) u96 96),(R Z4130 u78 78),(R (R u80 (R Z829 u78 78) 80) u96 96),(R (R u80 (R Z829 u78 78) 80) u96 96)⟩,⟨Z1414,(R Z5363 u96 96),Z1414,Z1414⟩,⟨Z2178,Z6318,Z2178,Z2178⟩⟩,⟨⟨Z194,(R u128 (R u118 Z3186 118) 128),Z194,Z194⟩,⟨Z1020,(R Z4764 u78 78),Z1020,Z1020⟩,⟨(R u30 Z1542 30),Z5632,(R u30 Z1542 30),(R u30 Z1542 30)⟩,⟨(R u109 Z2320 109),Z6562,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z365,Z3454,Z365,Z365⟩,⟨(R u23 Z1161 23),(R Z5014 u96 96),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u107 Z1828 107),(R Z5779 u96 96),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2519 113),Z6961,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u43 Z519 43),Z3684,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1309,(R Z5159 u78 78),Z1309,Z1309⟩,⟨Z2035,Z6010,Z2035,Z2035⟩,⟨(R u118 Z2762 118),Z7451,(R u118 Z2762 118),(R u118 Z2762 118)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2963,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z921,(R (R Z4359 u60 60) u124 124),Z921,Z921⟩,⟨Z1442,(R (R Z5394 u60 60) u124 124),Z1442,Z1442⟩,⟨(R u43 Z2221 43),Z6364,(R u43 Z2221 43),(R u43 Z2221 43)⟩⟩,⟨⟨Z262,Z3263,Z262,Z262⟩,⟨Z1036,Z4804,Z1036,Z1036⟩,⟨(R u23 Z1586 23),(R (R Z5690 u60 60) u124 124),(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u45 Z2336 45),Z6719,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u80 Z387 80),Z3500,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨(R u23 Z1206 23),(R (R (R Z5070 u60 60) u78 78) u124 124),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z1877,(R (R Z5814 u60 60) u124 124),Z1877,Z1877⟩,⟨(R u113 Z2557 113),Z7016,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z586 u16 16),Z3759,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1335,(R (R (R Z5180 u60 60) u78 78) u124 124),Z1335,Z1335⟩,⟨Z2057,Z6072,Z2057,Z2057⟩,⟨(R u118 Z2781 118),Z7573,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩⟩,⟨⟨⟨Z139,(R Z2996 u124 124),Z139,Z139⟩,⟨Z972,(R Z4562 u96 96),Z972,Z972⟩,⟨Z1505,(R (R Z5461 u60 60) u124 124),Z1505,Z1505⟩,⟨(R u107 Z2238 107),Z6422,(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨(R Z295 u78 78),Z3325,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1096,Z4874,Z1096,Z1096⟩,⟨(R u30 Z1626 30),(R (R Z5722 u60 60) u124 124),(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6812,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u65 Z434 65),Z3578,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1227,(R Z5094 u78 78),Z1227,Z1227⟩,⟨(R u109 Z1936 109),(R (R Z5857 u60 60) u124 124),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2626,Z7192,Z2626,Z2626⟩⟩,⟨⟨(R u45 Z628 45),Z3823,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1361,(R Z5248 u96 96),Z1361,Z1361⟩,⟨Z2079,Z6138,Z2079,Z2079⟩,⟨Z2821,Z7742,Z2821,Z2821⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u118 Z2870 118),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u80 Z758 80),Z3880,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1398,(R (R Z5307 u60 60) u124 124),Z1398,Z1398⟩,⟨Z2099,Z6214,Z2099,Z2099⟩⟩,⟨⟨Z182,(R u109 Z3137 109),Z182,Z182⟩,⟨Z1002,(R (R Z4721 u60 60) u124 124),Z1002,Z1002⟩,⟨(R u30 Z1529 30),(R (R Z5595 u60 60) u124 124),(R u30 Z1529 30),(R u30 Z1529 30)⟩,⟨(R u45 Z2301 45),Z6510,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z348,Z3412,Z348,Z348⟩,⟨(R u23 Z1149 23),Z4946,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1775,(R Z5764 u96 96),Z1775,Z1775⟩,⟨(R u113 Z2507 113),Z6898,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z495,Z3633,Z495,Z495⟩,⟨Z1287,(R Z5146 u78 78),Z1287,Z1287⟩,⟨(R u118 Z1989 118),Z5976,(R u118 Z1989 118),(R u118 Z1989 118)⟩,⟨Z2681,Z7415,Z2681,Z2681⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u128 Z2886 128),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4179 u60 60) u78 78) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1419,(R Z5374 u96 96),Z1419,Z1419⟩,⟨Z2201,Z6326,Z2201,Z2201⟩⟩,⟨⟨(R u65 Z221 65),Z3211,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1024,Z4772,Z1024,Z1024⟩,⟨Z1573,(R (R Z5647 u60 60) u124 124),Z1573,Z1573⟩,⟨(R u109 Z2324 109),Z6612,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z374 u16 16),Z3462,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u23 Z1165 23),(R (R Z5026 u60 60) u124 124),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z1849,(R Z5784 u96 96),Z1849,Z1849⟩,⟨(R u49 Z2526 49),Z6966,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u107 Z542 107),Z3708,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u30 Z1314 30),(R Z5164 u78 78),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2044,Z6032,Z2044,Z2044⟩,⟨(R u118 Z2769 118),Z7504,(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z2971,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z926,(R (R Z4458 u60 60) u124 124),Z926,Z926⟩,⟨(R (R Z1461 u96 96) u124 124),(R (R Z5412 u60 60) u124 124),(R (R Z1461 u96 96) u124 124),(R (R Z1461 u96 96) u124 124)⟩,⟨(R u43 Z2225 43),Z6378,(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z269,(R u128 Z3304 128),Z269,Z269⟩,⟨Z1040,(R (R Z4810 u60 60) u124 124),Z1040,Z1040⟩,⟨(R u23 Z1590 23),(R (R Z5705 u60 60) u124 124),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u109 Z2356 109),Z6742,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z391,Z3522,Z391,Z391⟩,⟨(R u23 Z1210 23),(R Z5076 u78 78),(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨Z1885,(R (R Z5832 u60 60) u124 124),Z1885,Z1885⟩,⟨(R u49 Z2579 49),Z7089,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z591 u16 16),Z3763,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1342,(R (R (R Z5187 u60 60) u78 78) u124 124),Z1342,Z1342⟩,⟨Z2061,Z6090,Z2061,Z2061⟩,⟨(R u118 Z2786 118),Z7621,(R u118 Z2786 118),(R u118 Z2786 118)⟩⟩⟩,⟨⟨⟨Z159,(R u43 Z3011 43),Z159,Z159⟩,⟨(R Z985 u87 87),(R (R (R Z4579 u60 60) u96 96) u124 124),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1510,Z5475,Z1510,Z1510⟩,⟨Z2242,Z6442,Z2242,Z2242⟩⟩,⟨⟨(R Z299 u78 78),Z3339,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u30 Z1103 30),(R (R Z4886 u60 60) u124 124),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5735 u60 60) u124 124),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R Z2456 u64 64),Z6824,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u65 Z449 65),Z3585,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1246,(R (R (R Z5099 u60 60) u78 78) u124 124),Z1246,Z1246⟩,⟨Z1950,Z5862,Z1950,Z1950⟩,⟨Z2651,Z7215,Z2651,Z2651⟩⟩,⟨⟨(R u109 Z659 109),Z3830,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1381,Z5267,Z1381,Z1381⟩,⟨Z2083,Z6150,Z2083,Z2083⟩,⟨(R Z2836 u87 87),Z7798,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u128 Z2874 128),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u80 Z808 80),Z3884,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1403,Z5316,Z1403,Z1403⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6296,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩⟩,⟨⟨Z186,(R u109 Z3145 109),Z186,Z186⟩,⟨Z1006,(R (R Z4726 u60 60) u124 124),Z1006,Z1006⟩,⟨(R u30 Z1533 30),Z5606,(R u30 Z1533 30),(R u30 Z1533 30)⟩,⟨(R u45 Z2310 45),Z6540,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R Z352 u87 87),Z3418,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u23 Z1153 23),(R Z4981 u96 96),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1781,(R Z5769 u96 96),Z1781,Z1781⟩,⟨(R u113 Z2511 113),Z6934,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z505,Z3641,Z505,Z505⟩,⟨Z1299,(R (R Z5151 u78 78) u96 96),Z1299,Z1299⟩,⟨Z2017,Z5990,Z2017,Z2017⟩,⟨(R u118 (R u113 Z2712 113) 118),Z7424,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u113 Z2924 113),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4243 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1427,(R Z5378 u96 96),Z1427,Z1427⟩,⟨Z2205,Z6338,Z2205,Z2205⟩⟩,⟨⟨(R u65 Z231 65),(R Z3236 u64 64),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1028,Z4783,Z1028,Z1028⟩,⟨(R u23 Z1577 23),(R (R Z5660 u60 60) u124 124),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u109 Z2328 109),Z6634,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R Z379 u16 16),Z3467,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u23 Z1169 23),(R (R Z5048 u60 60) u124 124),(R u23 Z1169 23),(R u23 Z1169 23)⟩,⟨Z1858,Z5790,Z1858,Z1858⟩,⟨(R u118 (R u113 Z2549 113) 118),Z6974,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨(R u107 Z551 107),Z3716,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u30 Z1319 30),(R Z5168 u78 78),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2049,Z6046,Z2049,Z2049⟩,⟨(R u118 Z2773 118),Z7525,(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z2982,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z932,(R (R Z4502 u60 60) u124 124),Z932,Z932⟩,⟨Z1466,(R Z5433 u96 96),Z1466,Z1466⟩,⟨(R u107 Z2229 107),Z6390,(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨Z276,(R u128 (R (R Z3315 u96 96) u124 124) 128),Z276,Z276⟩,⟨Z1076,Z4848,Z1076,Z1076⟩,⟨Z1611,(R Z5712 u96 96),Z1611,Z1611⟩,⟨(R u109 Z2361 109),Z6787,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z395,Z3546,Z395,Z395⟩,⟨Z1214,(R Z5081 u78 78),Z1214,Z1214⟩,⟨Z1889,Z5837,Z1889,Z1889⟩,⟨(R u113 Z2603 113),Z7110,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u80 Z602 80),Z3769,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1349,(R (R (R Z5191 u60 60) u78 78) u124 124),Z1349,Z1349⟩,⟨Z2065,Z6112,Z2065,Z2065⟩,⟨(R u23 Z2797 23),Z7647,(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩⟩,⟨⟨⟨Z164,(R u107 Z3041 107),Z164,Z164⟩,⟨Z990,Z4596,Z990,Z990⟩,⟨(R Z1516 u94 94),(R (R Z5485 u60 60) u124 124),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u43 Z2247 43),Z6462,(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨(R u23 Z310 23),Z3359,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u30 Z1112 30),(R (R Z4898 u60 60) u124 124),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5747 u60 60) u124 124),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6857,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z471,Z3601,Z471,Z471⟩,⟨(R (R Z1251 u87 87) u96 96),(R Z5121 u78 78),(R (R Z1251 u87 87) u96 96),(R (R Z1251 u87 87) u96 96)⟩,⟨(R Z1966 u54 54),(R (R Z5869 u60 60) u124 124),(R Z1966 u54 54),(R Z1966 u54 54)⟩,⟨Z2660,Z7233,Z2660,Z2660⟩⟩,⟨⟨(R Z665 u78 78),Z3843,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1385,(R Z5273 u96 96),Z1385,Z1385⟩,⟨Z2087,Z6174,Z2087,Z2087⟩,Z2840⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38028 ok38028)
