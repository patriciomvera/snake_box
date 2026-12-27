import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s37237 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342661) (lf 134150351650836) (lf 57349)) (node (lf 57728185999399) (lf 6198817656675055681552) (lf 57728185999399) (lf 57728185999399)) (node (lf 100949364644900102929432590) (lf 105565196386356) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13429788193594314408036) (lf 1826864) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 900799099506311300) (lf 3506553) (lf 8560036937906308562980) (lf 900799099506311300)) (node (lf 62126769446929) (lf 9150593946049359642640) (lf 62126769446929) (lf 62126769446929)) (node (lf 974919) (lf 136353267253326) (lf 974919) (lf 974919)) (node (lf 68727597867093) (lf 7010501413119470108680) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 114908697059469) (lf 89620801339422) (lf 828755793683021866) (lf 114908697059469)) (node (lf 136351858458792) (lf 1144019866924613660) (lf 136351858458792) (lf 136351858458792)) (node (lf 8389369941) (lf 8855446067257749012544) (lf 8389369941) (lf 8389369941)) (node (lf 2056315) (lf 9002749775282748817420) (lf 2056315) (lf 2056315))) (node (node (lf 10478164980977407000588) (lf 116559171977274) (lf 15570108464) (lf 10478164980977407000588)) (node (lf 13893181639) (lf 9298023791147809767454) (lf 13893181639) (lf 13893181639)) (node (lf 16443547845) (lf 116011094343692) (lf 16443547845) (lf 16443547845)) (node (lf 3293455) (lf 12617629710) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597587) (lf 3490133) (lf 828755800662409258) (lf 1597587)) (node (lf 128105521160359) (lf 8855193839290336739344) (lf 128105521160359) (lf 128105521160359)) (node (lf 53331750363153) (lf 8855337974269622157364) (lf 53331750363153) (lf 53331750363153)) (node (lf 16175194347) (lf 14161477688) (lf 16175194347) (lf 16175194347))) (node (node (lf 7453250302387237781643) (lf 3506559) (lf 1062939679261065252) (lf 7453250302387237781643)) (node (lf 64324987412517) (lf 954849988058529820) (lf 64324987412517) (lf 64324987412517)) (node (lf 9076798002143725928598) (lf 139654620758136) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 139104933028069) (lf 9127198728) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12013707411) (lf 864783498371137576) (lf 936852087995236394) (lf 12013707411)) (node (lf 35738356244511) (lf 1117009263874179100) (lf 35738356244511) (lf 35738356244511)) (node (lf 1826975) (lf 8855392028460266979400) (lf 1826975) (lf 1826975)) (node (lf 14020088513050675347548) (lf 801717702841729036) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 8191075032088930599054) (lf 1135012670153392192) (lf 9003074055346641010738) (lf 8191075032088930599054)) (node (lf 99135754527523827993837576) (lf 9150593953745941037086) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 9076870068535266164902) (lf 1062965520469164052) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473693) (lf 738671705970737172) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11074117765) (lf 3539297) (lf 828760198708920370) (lf 11074117765)) (node (lf 2885984269) (lf 109960827043856) (lf 2885984269) (lf 2885984269)) (node (lf 16174948553) (lf 9150666023434607001652) (lf 16174948553) (lf 16174948553)) (node (lf 62129856913457) (lf 1071986467847127148) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 87420906365067) (lf 1008913528579162128) (lf 101166076067876) (lf 87420906365067)) (node (lf 103916265447573) (lf 98959939239964) (lf 103916265447573) (lf 103916265447573)) (node (lf 16711950553) (lf 1144024264971190330) (lf 16711950553) (lf 16711950553)) (node (lf 2023543) (lf 129751499767816) (lf 2023543) (lf 2023543))) (node (node (lf 954862087049461892) (lf 1144021519816441908) (lf 1044932977064558640) (lf 954862087049461892)) (node (lf 175926223028272) (lf 7822176178857304195102) (lf 175926223028272) (lf 175926223028272)) (node (lf 1925349) (lf 9298276019115222040654) (lf 1925349) (lf 1925349)) (node (lf 14093884496544902398014) (lf 7010591487311040937996) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 352291) (lf 1080980471888609364) (lf 12752224318) (lf 352291)) (node (lf 5302214667) (lf 11274764328) (lf 5302214667) (lf 5302214667)) (node (lf 136905372803301) (lf 950363985986175012) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326247) (lf 828743699055116308) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13356032135) (lf 3375473) (lf 12751994942) (lf 13356032135)) (node (lf 16040583335) (lf 7379562399781945344016) (lf 16040583335) (lf 16040583335)) (node (lf 64327135043605) (lf 116561118134336) (lf 64327135043605) (lf 64327135043605)) (node (lf 1085498367919587536) (lf 639585917098639368) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 26939175854093) (lf 109964249595932) (lf 765703199339659302) (lf 26939175854093)) (node (lf 35737953542185) (lf 105557411708956) (lf 35737953542185) (lf 35737953542185)) (node (lf 1810635) (lf 1144046255204073530) (lf 1810635) (lf 1810635)) (node (lf 13872496543863466164280) (lf 81373255860236) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10330573028832359645192) (lf 15033172035) (lf 134153036005424) (lf 10330573028832359645192)) (node (lf 1614019) (lf 136350046027806) (lf 1614019) (lf 1614019)) (node (lf 7315726437) (lf 9372063014101892137072) (lf 7315726437) (lf 7315726437)) (node (lf 3326211) (lf 114358605185036) (lf 3326211) (lf 3326211))) (node (node (lf 8412526037914533249156) (lf 1135043456478969976) (lf 129755526299716) (lf 8412526037914533249156)) (node (lf 14832672909) (lf 8855301938875533361192) (lf 14832672909) (lf 14832672909)) (node (lf 1925227) (lf 1004407181917274154) (lf 1925227) (lf 1925227)) (node (lf 3244351) (lf 8707691946493453205524) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 1138821) (lf 3539273) (lf 828752502127525924) (lf 1138821)) (node (lf 57727649128485) (lf 7084261372214724771856) (lf 57727649128485) (lf 57727649128485)) (node (lf 8191291231262545068174) (lf 123157382692916) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104396091621) (lf 1062965522482430002) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 900812294115631236) (lf 3375485) (lf 6789167521225479897124) (lf 900812294115631236)) (node (lf 11289668610479358230546) (lf 9298239956233342550032) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 1777875) (lf 131955623329876) (lf 1777875) (lf 1777875)) (node (lf 68727329300565) (lf 747672308155727880) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 114908697043081) (lf 1008913529518686238) (lf 1044928579018031146) (lf 114908697043081)) (node (lf 34638576050203) (lf 1080973869248479260) (lf 34638576050203) (lf 34638576050203)) (node (lf 1843421) (lf 9150666030031676768320) (lf 1843421) (lf 1843421)) (node (lf 8523833403) (lf 8560036924712169029644) (lf 8523833403) (lf 8523833403))) (node (node (lf 10551960965571011592206) (lf 131954482479162) (lf 15972810800) (lf 10551960965571011592206)) (node (lf 8486430125394151096454) (lf 8855337962174994251806) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449944167) (lf 14161117196) (lf 7449944167) (lf 7449944167)) (node (lf 3440913) (lf 765699907515662356) (lf 3440913) (lf 3440913)))) (node (node (node (lf 2483101701) (lf 3424599) (lf 1062942981286101034) (lf 2483101701)) (node (lf 128104447385737) (lf 98965710602256) (lf 128104447385737) (lf 128104447385737)) (node (lf 12396716473473078722576) (lf 7822347327737772490804) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 17114734831) (lf 127557510332520) (lf 17114734831) (lf 17114734831))) (node (node (lf 1946296333) (lf 734173610343907344) (lf 846774597486788644) (lf 1946296333)) (node (lf 64325255864341) (lf 1134993975837704220) (lf 64325255864341) (lf 64325255864341)) (node (lf 8120901717) (lf 954868679756480570) (lf 8120901717) (lf 8120901717)) (node (lf 136905641205941) (lf 8560117987306438590472) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1220629) (lf 12080021539) (lf 8707718980185845383210) (lf 1220629)) (node (lf 1432179870104240158) (lf 1135030259721961500) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 1585320401457348696) (lf 9150666034429723279432) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 139105067180221) (lf 882782497342357516) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 8191210140077751713934) (lf 1008916278633300040) (lf 882808893406216248) (lf 8191210140077751713934)) (node (lf 128107132035269) (lf 9372062969021915398174) (lf 128107132035269) (lf 128107132035269)) (node (lf 66528037642281) (lf 122606956314666) (lf 66528037642281) (lf 66528037642281)) (node (lf 3408159) (lf 7010501419716539875348) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221798021) (lf 3309923) (lf 11946688562) (lf 13221798021)) (node (lf 7315267621) (lf 131951059927056) (lf 7315267621) (lf 7315267621)) (node (lf 16174948497) (lf 9372080995515052818484) (lf 16174948497) (lf 16174948497)) (node (lf 62129722499121) (lf 16376291444) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 113809185431687) (lf 1116999919636250640) (lf 1044938478649671716) (lf 113809185431687)) (node (lf 134702591025301) (lf 1116991671687872540) (lf 134702591025301) (lf 134702591025301)) (node (lf 761931) (lf 1135020364117164090) (lf 761931) (lf 761931)) (node (lf 13798732086666477846630) (lf 846754804666581004) (lf 13798732086666477846630) (lf 13798732086666477846630))) (node (node (lf 188435) (lf 1597498) (lf 103366441500720) (lf 188435)) (node (lf 106115691421857) (lf 98966650126366) (lf 106115691421857) (lf 106115691421857)) (node (lf 1925351) (lf 9150593983432754987092) (lf 1925351) (lf 1925351)) (node (lf 140204578889967) (lf 855787292689154060) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 1400995) (lf 1080987068958376032) (lf 13154877508) (lf 1400995)) (node (lf 13893197963) (lf 123156577386536) (lf 13893197963) (lf 13893197963)) (node (lf 136904835899561) (lf 1044951123033391140) (lf 136904835899561) (lf 136904835899561)) (node (lf 3309873) (lf 1044916484390125588) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4899020807) (lf 3482023) (lf 1071984265401319528) (lf 4899020807)) (node (lf 130854635782310) (lf 9298023783451228373008) (lf 130854635782310) (lf 130854635782310)) (node (lf 102762974708232082422267924) (lf 138551351017536) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7852679219) (lf 666607514862911496) (lf 7852679219) (lf 7852679219))) (node (node (lf 44533509398543) (lf 123158389325852) (lf 936839987327270950) (lf 44533509398543)) (node (lf 8120639541) (lf 123151745237020) (lf 8120639541) (lf 8120639541)) (node (lf 2056415) (lf 7600959383852160712768) (lf 2056415) (lf 2056415)) (node (lf 13872496542763149099064) (lf 103364831576076) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 2080612379) (lf 16107044931) (lf 1098982770468175920) (lf 2080612379)) (node (lf 11953940559313576148996) (lf 900806791725006878) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7852630117) (lf 1004392885984198664) (lf 7852630117) (lf 7852630117)) (node (lf 3547567) (lf 134149814779916) (lf 3547567) (lf 3547567))) (node (node (lf 11342766215) (lf 756683904920027152) (lf 8781713142954398154832) (lf 11342766215)) (node (lf 990906280788394124) (lf 9298059825442386935848) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 7181262891) (lf 116010825220144) (lf 7181262891) (lf 7181262891)) (node (lf 3375425) (lf 1062952876085444628) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1138823) (lf 3490127) (lf 1062939682751217700) (lf 1138823)) (node (lf 31339370061833) (lf 9150296708473952649232) (lf 31339370061833) (lf 31339370061833)) (node (lf 1712209) (lf 139650057355316) (lf 1712209) (lf 1712209)) (node (lf 1135039063399416036) (lf 14161428530) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 9597722763) (lf 3473789) (lf 9002776810074652622884) (lf 9597722763)) (node (lf 1089970077883973778) (lf 9372080975723843518480) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1777815) (lf 131956428636256) (lf 1777815) (lf 1777815)) (node (lf 112434528969722038816768052) (lf 765686706665242632) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 936828446616682632) (lf 1116979577060089886) (lf 6789203553321033809962) (lf 936828446616682632)) (node (lf 11585104749883086422042) (lf 954876376337989660) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 2072797) (lf 9372062987713613070400) (lf 2072797) (lf 2072797)) (node (lf 17114816755) (lf 6789167508031340363788) (lf 17114816755) (lf 17114816755))) (node (node (lf 88521357615255) (lf 138551552344122) (lf 9002839868166017318962) (lf 88521357615255)) (node (lf 57729259986953) (lf 8855364983772758523934) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040927463) (lf 116011094360078) (lf 16040927463) (lf 16040927463)) (node (lf 3408153) (lf 103364831641620) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630618117) (lf 3539291) (lf 101165807632432) (lf 4630618117)) (node (lf 1044936279962468488) (lf 7600869285471334072336) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 14027448465) (lf 8265096207105371308084) (lf 14027448465) (lf 14027448465)) (node (lf 17114718439) (lf 1827004) (lf 17114718439) (lf 17114718439))) (node (node (lf 9731940485) (lf 13087408144) (lf 97867541135396) (lf 9731940485)) (node (lf 101716973740197) (lf 92362869375004) (lf 101716973740197) (lf 101716973740197)) (node (lf 794713) (lf 1135012667535654970) (lf 794713) (lf 794713)) (node (lf 139104664330421) (lf 936852085713534984) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 5704491029) (lf 878307492533633076) (lf 114360618450986) (lf 5704491029)) (node (lf 17114341567) (lf 1144046255204073500) (lf 17114341567) (lf 17114341567)) (node (lf 8302034753247350751392) (lf 9372081006510169096264) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 1139548161054703836) (lf 1098955282677366796) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 123708011454609) (lf 1117002671837872200) (lf 12617973816) (lf 123708011454609)) (node (lf 8560262142083443769540) (lf 7379508369780556333096) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108807456308923179341512744) (lf 129757338665068) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3522847) (lf 765693303735009300) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1543626759) (lf 3228009) (lf 1098979474886524984) (lf 1543626759)) (node (lf 1351139265060618276) (lf 864770297587777552) (lf 1351139265060618276) (lf 1351139265060618276)) (node (lf 132506252353681) (lf 14227767354) (lf 132506252353681) (lf 132506252353681)) (node (lf 13577312605488242360368) (lf 6124949611188743929864) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10671480971) (lf 89620801110044) (lf 8560145024297365651492) (lf 10671480971)) (node (lf 134702322458773) (lf 13422362652) (lf 134702322458773) (lf 134702322458773)) (node (lf 1007699) (lf 1117009263874179130) (lf 1007699) (lf 1007699)) (node (lf 17114783987) (lf 6272559594774731063308) (lf 17114783987) (lf 17114783987))) (node (node (lf 10671546503) (lf 13423370312) (lf 1062950674377408560) (lf 10671546503)) (node (lf 106115624304824) (lf 9297969747952281223198) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990891) (lf 9372026969911710318676) (lf 1990891) (lf 1990891)) (node (lf 1148555359906676926) (lf 1062952875548573708) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 2751766533) (lf 1135030262339436640) (lf 15570796648) (lf 2751766533)) (node (lf 15906463941) (lf 139649252048936) (lf 15906463941) (lf 15906463941)) (node (lf 132506789159081) (lf 1099000915631702052) (lf 132506789159081) (lf 132506789159081)) (node (lf 3326259) (lf 6789203541226405904404) (lf 3326259) (lf 3326259)))) (node (node (node (lf 40134926016521) (lf 3342709) (lf 15839002732) (lf 40134926016521)) (node (lf 4362477609) (lf 9150485859658302554128) (lf 4362477609) (lf 4362477609)) (node (lf 8117540287063797563540) (lf 123158724870216) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577880243) (lf 765699906710355976) (lf 16577880243) (lf 16577880243))) (node (node (lf 44533509398537) (lf 136352529055772) (lf 7674674288259443916838) (lf 44533509398537)) (node (lf 8120639529) (lf 139646432919580) (lf 8120639529) (lf 8120639529)) (node (lf 1728667) (lf 9371846814931498893376) (lf 1728667) (lf 1728667)) (node (lf 136905641107641) (lf 6272631652368769122316) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 3959676955) (lf 16912449571) (lf 13153894448) (lf 3959676955)) (node (lf 15369576645) (lf 1080950779504181278) (lf 15369576645) (lf 15369576645)) (node (lf 6778560549) (lf 116011094310920) (lf 6778560549) (lf 6778560549)) (node (lf 3293449) (lf 7010501416418004992014) (lf 3293449) (lf 3293449))) (node (node (lf 26940786663461) (lf 864770297587531792) (lf 130857453863016) (lf 26940786663461)) (node (lf 1062970472298741900) (lf 8855446054063609479208) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 15906726059) (lf 122608297689136) (lf 15906726059) (lf 15906726059)) (node (lf 3506497) (lf 9002866873271107174420) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204363) (lf 3342673) (lf 828753601639153702) (lf 1204363)) (node (lf 101716168335525) (lf 92368640737296) (lf 101716168335525) (lf 101716168335525)) (node (lf 62128917192783) (lf 8265006135112823734324) (lf 62128917192783) (lf 62128917192783)) (node (lf 69826438291535) (lf 1062965522885083192) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10403045515) (lf 3383707) (lf 103365099257892) (lf 10403045515)) (node (lf 31339638579237) (lf 86865311154204) (lf 31339638579237) (lf 31339638579237)) (node (lf 2023647) (lf 136355548954736) (lf 2023647) (lf 2023647)) (node (lf 136905641320629) (lf 801715503818473480) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1543675923) (lf 1144021518340046878) (lf 97867943788586) (lf 1543675923)) (node (lf 138551351550132) (lf 1135020364117164060) (lf 138551351550132) (lf 138551351550132)) (node (lf 778271) (lf 9150512912042392404040) (lf 778271) (lf 778271)) (node (lf 14020088513050675347548) (lf 8560054939110678544396) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 105014166282391) (lf 1008913531800387648) (lf 12617924658) (lf 105014166282391)) (node (lf 57729259970569) (lf 8855392005370522796062) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577847527) (lf 1004392886789505044) (lf 16577847527) (lf 16577847527)) (node (lf 3522841) (lf 1071944682177413140) (lf 3522841) (lf 3522841)))) (node (node (node (lf 10000343173) (lf 3440993) (lf 129753110380592) (lf 10000343173)) (node (lf 128654337392778) (lf 9297969740255699828752) (lf 128654337392778) (lf 128654337392778)) (node (lf 132506252353743) (lf 8855446060660679245876) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856946281) (lf 14161576004) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 43432789794827) (lf 900809545336029200) (lf 8560118002699601379364) (lf 43432789794827)) (node (lf 99517816152213) (lf 1116985074618007580) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101272277) (lf 1008916274136809530) (lf 15101272277) (lf 15101272277)) (node (lf 9298276040563618382004) (lf 8707718961494147710984) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 117110136283269) (lf 1008913530995081268) (lf 134151828045866) (lf 117110136283269)) (node (lf 1581121) (lf 6641584558137745408030) (lf 1581121) (lf 1581121)) (node (lf 843877) (lf 9298167932724164952142) (lf 843877) (lf 843877)) (node (lf 9335178535360133824700) (lf 8707664920497642422284) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1008911880453079184) (lf 1080977171206242382) (lf 9003074058645175894072) (lf 1008911880453079184)) (node (lf 8560262142083443769480) (lf 8855247895680004816936) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132506789404841) (lf 1004400584444756004) (lf 132506789404841) (lf 132506789404841)) (node (lf 3211559) (lf 8707628896098669903892) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208302727) (lf 3244397) (lf 129754989854828) (lf 11208302727)) (node (lf 12819193999) (lf 1080943082922786832) (lf 12819193999) (lf 12819193999)) (node (lf 1728707) (lf 16912449594) (lf 1728707) (lf 1728707)) (node (lf 132507192074449) (lf 846753704886501384) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 13892837519) (lf 10939219996) (lf 127554355527716) (lf 13892837519)) (node (lf 9002839869819446395028) (lf 16107044892) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1007643) (lf 1135030259721961530) (lf 1007643) (lf 1007643)) (node (lf 66528440393785) (lf 846758103201513484) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 3825377289) (lf 14227767363) (lf 114361826410544) (lf 3825377289)) (node (lf 106115490054304) (lf 109961766567966) (lf 106115490054304) (lf 106115490054304)) (node (lf 1990819) (lf 9298240000213807661152) (lf 1990819) (lf 1990819)) (node (lf 3187075) (lf 9002866868873060663308) (lf 3187075) (lf 3187075))) (node (node (lf 125906229469349) (lf 1117024662070427760) (lf 16376103028) (lf 125906229469349)) (node (lf 14027366541) (lf 1116985074618155048) (lf 14027366541) (lf 14027366541)) (node (lf 8855486620552901755048) (lf 116011094556710) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3391803) (lf 9002812830075578630164) (lf 3391803) (lf 3391803)))) (node (node (node (lf 110512261111943) (lf 3408249) (lf 6789149506826970382372) (lf 110512261111943)) (node (lf 7583834161) (lf 9298086833846011674640) (lf 7583834161) (lf 7583834161)) (node (lf 778329) (lf 139651399532616) (lf 778329) (lf 778329)) (node (lf 68727597867123) (lf 10738532360) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10035389090457605750792) (lf 810737553727979550) (lf 1044938478783889446) (lf 10035389090457605750792)) (node (lf 136901614280873) (lf 1008911876090232860) (lf 136901614280873) (lf 136901614280873)) (node (lf 9224371956932425629850) (lf 9371873836529263165504) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1121531563521802424) (lf 846766899294666764) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1279038238836817932) (lf 17046986878) (lf 13959299120) (lf 1279038238836817932)) (node (lf 15369674949) (lf 7379562407478526738462) (lf 15369674949) (lf 15369674949)) (node (lf 15638241445) (lf 116009215295500) (lf 15638241445) (lf 15638241445)) (node (lf 3244301) (lf 1044913185855242254) (lf 3244301) (lf 3244301))) (node (node (lf 31339370061863) (lf 1080943082922541072) (lf 134156391448686) (lf 31339370061863)) (node (lf 61028197556239) (lf 9372026945722454507560) (lf 61028197556239) (lf 61028197556239)) (node (lf 16846250155) (lf 127558314950704) (lf 16846250155) (lf 16846250155)) (node (lf 3195205) (lf 127553281785876) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 155655) (lf 3408201) (lf 765702107344224292) (lf 155655)) (node (lf 57727112241161) (lf 6641539514444890226704) (lf 57727112241161) (lf 57727112241161)) (node (lf 100949364644899552838074382) (lf 109963242962996) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104396091627) (lf 950360688390766642) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7379454313395251101828) (lf 3539321) (lf 91270471270436) (lf 7379454313395251101828)) (node (lf 11216124835161333628944) (lf 9298167898639304491024) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 581655) (lf 138552290541646) (lf 581655) (lf 581655)) (node (lf 68727597867061) (lf 8560027915313891016712) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 88520417992841) (lf 878307491057238046) (lf 103365501911082) (lf 88520417992841)) (node (lf 136352328261800) (lf 927851479636181020) (lf 136352328261800) (lf 136352328261800)) (node (lf 6241820701) (lf 9150593972437638709312) (lf 6241820701) (lf 6241820701)) (node (lf 8523849851) (lf 90169349013516) (lf 8523849851) (lf 8523849851))) (node (node (lf 1279072873654419468) (lf 123156241842234) (lf 1071986461069115440) (lf 1279072873654419468)) (node (lf 15503794375) (lf 9371810767442782191646) (lf 15503794375) (lf 15503794375)) (node (lf 16443547813) (lf 950363984375562252) (lf 16443547813) (lf 16443547813)) (node (lf 3326223) (lf 8707718964792682594318) (lf 3326223) (lf 3326223)))) (node (node (node (lf 7158066364012550996100) (lf 3539285) (lf 103365502828586) (lf 7158066364012550996100)) (node (lf 128104447402121) (lf 9150341744470226436112) (lf 128104447402121) (lf 128104447402121)) (node (lf 62127843385361) (lf 9150485879449511854132) (lf 62127843385361) (lf 62127843385361)) (node (lf 140203907735783) (lf 14966784056) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1155085) (lf 3539327) (lf 1098968476816900132) (lf 1155085)) (node (lf 64324987412501) (lf 1008893184392282140) (lf 64324987412501) (lf 64324987412501)) (node (lf 1777753) (lf 139654889193596) (lf 1777753) (lf 1777753)) (node (lf 139104933028053) (lf 846774595607740424) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12013723795) (lf 878307491728326696) (lf 1044938479052324906) (lf 12013723795)) (node (lf 69823350956091) (lf 1144030862041055260) (lf 69823350956091) (lf 69823350956091)) (node (lf 1843297) (lf 9298113886230101524552) (lf 1843297) (lf 1843297)) (node (lf 1711436585663037532) (lf 828739301008605196) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 8191210140627843104918) (lf 1135014321366990912) (lf 129754318340146) (lf 8191210140627843104918)) (node (lf 99135754527527676485877768) (lf 9150666011339979096094) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1908841) (lf 14161182740) (lf 1908841) (lf 1908841)) (node (lf 3490077) (lf 6567779561946705330196) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221601413) (lf 3162467) (lf 103366039699506) (lf 13221601413)) (node (lf 7315218469) (lf 113259361976336) (lf 7315218469) (lf 7315218469)) (node (lf 14027399313) (lf 9372026952319524274228) (lf 14027399313) (lf 14027399313)) (node (lf 62129856716849) (lf 1099008065611399276) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 9731956875) (lf 1080953530431176720) (lf 855787294299766820) (lf 9731956875)) (node (lf 134702859493557) (lf 864790088797028380) (lf 134702859493557) (lf 134702859493557)) (node (lf 16711885001) (lf 1008919572671742010) (lf 16711885001) (lf 16711885001)) (node (lf 8523817079) (lf 130851011411976) (lf 8523817079) (lf 8523817079))) (node (node (lf 954862087049461892) (lf 475171) (lf 1062947375842476080) (lf 954862087049461892)) (node (lf 1441187619047669808) (lf 8855193846986918133790) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990885) (lf 9372062995410194464846) (lf 1990885) (lf 1990885)) (node (lf 14093884496544365527102) (lf 8707691942095406694412) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 417827) (lf 1117009268907638868) (lf 936856487249707076) (lf 417827)) (node (lf 1695947) (lf 105564391079976) (lf 1695947) (lf 1695947)) (node (lf 132506789388489) (lf 1004407181514620964) (lf 132506789388489) (lf 132506789388489)) (node (lf 3457325) (lf 103364025516052) (lf 3457325) (lf 3457325)))) (node (node (node (lf 7305658333200028598407) (lf 3408241) (lf 1044942876427747396) (lf 7305658333200028598407)) (node (lf 16040386703) (lf 7600923328666862616592) (lf 16040386703) (lf 16040386703)) (node (lf 102762974726248130400632900) (lf 123158187999296) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507124990160) (lf 846754804398145544) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 44531361898509) (lf 116559171977244) (lf 846770199574429734) (lf 44531361898509)) (node (lf 4362543157) (lf 109955995090972) (lf 4362543157) (lf 4362543157)) (node (lf 2056413) (lf 1135043453861691450) (lf 2056413) (lf 2056413)) (node (lf 13872496543863466033208) (lf 738678309214519308) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1261056277933637640) (lf 15033983072) (lf 1540144) (lf 1261056277933637640)) (node (lf 1630403) (lf 138549069316126) (lf 1630403) (lf 1630403)) (node (lf 7852597349) (lf 9372081032898448162936) (lf 7852597349) (lf 7852597349)) (node (lf 3350935) (lf 127552744914956) (lf 3350935) (lf 3350935))) (node (node (lf 1026919682161262724) (lf 1135043458626453624) (lf 8707908152260916215888) (lf 1026919682161262724)) (node (lf 15906414733) (lf 7822320299542938452008) (lf 15906414733) (lf 15906414733)) (node (lf 7449976939) (lf 14161362986) (lf 7449976939) (lf 7449976939)) (node (lf 3277119) (lf 9002839851673342902292) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 1204357) (lf 3359055) (lf 103365100175396) (lf 1204357)) (node (lf 31338833158153) (lf 7379409277394614468624) (lf 31338833158153) (lf 31338833158153)) (node (lf 8781650092566125297806) (lf 131953475846196) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175177957) (lf 1062972119552196658) (lf 16175177957) (lf 16175177957))) (node (node (lf 1138699) (lf 3391869) (lf 846770199440212004) (lf 1138699)) (node (lf 11289920812058490978322) (lf 9372026932528314974224) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1827033) (lf 136353669906516) (lf 1827033) (lf 1827033)) (node (lf 68727329300533) (lf 846767998537875464) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 114909770817677) (lf 1080953531370700830) (lf 1062942977795948586) (lf 114909770817677)) (node (lf 67623924949035) (lf 1117002666804314140) (lf 67623924949035) (lf 67623924949035)) (node (lf 16980386013) (lf 9298239982621621616704) (lf 16980386013) (lf 16980386013)) (node (lf 17114833147) (lf 91268860657676) (lf 17114833147) (lf 17114833147))) (node (node (lf 10551960982613777399830) (lf 136350381572154) (lf 16375513136) (lf 10551960982613777399830)) (node (lf 1646665) (lf 9150485867354883948574) (lf 1646665) (lf 1646665)) (node (lf 7047274535) (lf 14966423564) (lf 7047274535) (lf 7047274535)) (node (lf 3457297) (lf 87970862727188) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630585349) (lf 3490135) (lf 1098971778305130538) (lf 4630585349)) (node (lf 828755251310133384) (lf 810727101656629264) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14027448521) (lf 8265069185507607035956) (lf 14027448521) (lf 14027448521)) (node (lf 16175194319) (lf 129756533588076) (lf 16175194319) (lf 16175194319))) (node (node (lf 1946263557) (lf 878288798419763216) (lf 7010564478907416199204) (lf 1946263557)) (node (lf 64324987297813) (lf 1144001175226662940) (lf 64324987297813) (lf 64324987297813)) (node (lf 729173) (lf 1008911876090232890) (lf 729173) (lf 729173)) (node (lf 136905641074869) (lf 101164197019656) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1946329107) (lf 12080930868) (lf 104465013653546) (lf 1946329107)) (node (lf 1432213955031851038) (lf 1144037459110920220) (lf 1432213955031851038) (lf 1432213955031851038)) (node (lf 1585320401457315920) (lf 9298239987019668127816) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 139104664527037) (lf 936825693676109836) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 106113677910161) (lf 1008916280780783688) (lf 1044938479991849016) (lf 106113677910161)) (node (lf 114912455598217) (lf 9372080983420424912926) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129453998121) (lf 14161281072) (lf 62129453998121) (lf 62129453998121)) (node (lf 3440927) (lf 8707601874500905631764) (lf 3440927) (lf 3440927)))) (node (node (node (lf 7231862348606289805445) (lf 3342691) (lf 103366442352696) (lf 7231862348606289805445)) (node (lf 7315267597) (lf 136349106503696) (lf 7315267597) (lf 7315267597)) (node (lf 132506252353737) (lf 12885426234) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129454063665) (lf 16376389748) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10671497359) (lf 1134996725959720976) (lf 1062952877159186468) (lf 10671497359)) (node (lf 103915996881045) (lf 1135006070465789980) (lf 103915996881045) (lf 103915996881045)) (node (lf 1007709) (lf 1144027563506122810) (lf 1007709) (lf 1007709)) (node (lf 16712130803) (lf 7674485122781442850828) (lf 16712130803) (lf 16712130803))) (node (node (lf 253975) (lf 12886237248) (lf 855785088431358000) (lf 253975)) (node (lf 106115691389089) (lf 7822230222052832739358) (lf 106115691389089) (lf 106115691389089)) (node (lf 1990887) (lf 9298167936022699835476) (lf 1990887) (lf 1990887)) (node (lf 140204578824383) (lf 882808890453426188) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1466531) (lf 1117015863829921888) (lf 1044949475376562256) (lf 1466531)) (node (lf 14027415749) (lf 131952670539816) (lf 14027415749) (lf 14027415749)) (node (lf 128108474212521) (lf 1062965521542905892) (lf 128108474212521) (lf 128108474212521)) (node (lf 3162419) (lf 1062930883168043028) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1140924421) (lf 3506545) (lf 15570567272) (lf 1140924421)) (node (lf 130853293572238) (lf 9371810759746200797200) (lf 130853293572238) (lf 130853293572238)) (node (lf 134704738771141) (lf 139650862661696) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577896691) (lf 846758102933078024) (lf 16577896691) (lf 16577896691))) (node (node (lf 26939175837705) (lf 131952334995484) (lf 1044926379994775590) (lf 26939175837705)) (node (lf 4362543145) (lf 131948912001052) (lf 4362543145) (lf 4362543145)) (node (lf 1826971) (lf 8855337980866691924032) (lf 1826971) (lf 1826971)) (node (lf 136905775456441) (lf 855771899526365196) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1946378259) (lf 16107724912) (lf 12751192112) (lf 1946378259)) (node (lf 97926681115941660810297348) (lf 927828389891883038) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693637) (lf 122604673695752) (lf 7315693637) (lf 7315693637)) (node (lf 3178761) (lf 6272559595874242691086) (lf 3178761) (lf 3178761))) (node (node (lf 15503532199) (lf 810727101253779472) (lf 130855843250256) (lf 15503532199)) (node (lf 1062963874826322060) (lf 9371846801737359360040) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 16040960235) (lf 122607894986800) (lf 16040960235) (lf 16040960235)) (node (lf 3408193) (lf 1098981673104474132) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204359) (lf 3539279) (lf 1098968479770247204) (lf 1204359)) (node (lf 57728186064937) (lf 9297870661063897497616) (lf 57728186064937) (lf 57728186064937)) (node (lf 53331750412361) (lf 864790088797077556) (lf 53331750412361) (lf 53331750412361)) (node (lf 1957999) (lf 14966734898) (lf 1957999) (lf 1957999))) (node (node (lf 10403029131) (lf 3506557) (lf 93469494558756) (lf 10403029131)) (node (lf 1089970077883973778) (lf 756691601501437980) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1728711) (lf 136354475212896) (lf 1728711) (lf 1728711)) (node (lf 112434676543674628493180980) (lf 6789167505832317108232) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 936836693155233932) (lf 1116999920575774750) (lf 846774597889441834) (lf 936836693155233932)) (node (lf 94905178124557991190806554) (lf 1008919572671741980) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 794719) (lf 9372081002112122585152) (lf 794719) (lf 794719)) (node (lf 17114816747) (lf 846770197829599244) (lf 17114816747) (lf 17114816747))) (node (node (lf 88521357615247) (lf 139646432919587) (lf 101167015591986) (lf 88521357615247)) (node (lf 57729796874309) (lf 9150512888952648220702) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577798375) (lf 1062965520066510862) (lf 16577798375) (lf 16577798375)) (node (lf 3424537) (lf 936836693356052500) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630683653) (lf 3318163) (lf 12617777200) (lf 4630683653)) (node (lf 1044936279962452104) (lf 8264952072126085890064) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 123709085573321) (lf 8855392017465150701620) (lf 123709085573321) (lf 123709085573321)) (node (lf 17114718415) (lf 14161526846) (lf 17114718415) (lf 17114718415))) (node (node (lf 79174300680324) (lf 89619861815312) (lf 846777896021721124) (lf 79174300680324)) (node (lf 134702591025331) (lf 864783491727163420) (lf 134702591025331) (lf 134702591025331)) (node (lf 8120901705) (lf 1144019866924613690) (lf 8120901705) (lf 8120901705)) (node (lf 134705544077493) (lf 1044938476770623496) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 5704687637) (lf 900827139937992756) (lf 8707908131370195288106) (lf 5704687637)) (node (lf 140200686117023) (lf 1135043453861691420) (lf 140200686117023) (lf 140200686117023)) (node (lf 1013431976714764448) (lf 8855392031758801862734) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 1139548161054703804) (lf 9395634188) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 105563922088080) (lf 1135017068199903304) (lf 8707718987882426777656) (lf 105563922088080)) (node (lf 7969930299079227113608) (lf 7600869298665473605672) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 108807751488355205487591464) (lf 950350791846445092) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3178789) (lf 6567806583544469602324) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2617368583) (lf 3309929) (lf 12349341752) (lf 2617368583)) (node (lf 12819194023) (lf 900799095143612432) (lf 12819194023) (lf 12819194023)) (node (lf 8855446076609906933904) (lf 15033172026) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 13577312604388730732592) (lf 6272523563778688778248) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 113810124955787) (lf 107212987154460) (lf 8707718976887310499876) (lf 113810124955787)) (node (lf 6936804533563976614036) (lf 13825064988) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 679963) (lf 1135023662652096570) (lf 679963) (lf 679963)) (node (lf 17114783975) (lf 666609713886167052) (lf 17114783975) (lf 17114783975))) (node (node (lf 86871553228934) (lf 13826023502) (lf 1098979471933243440) (lf 86871553228934)) (node (lf 869299194305118368) (lf 9371756724247253647390) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1925315) (lf 9298276022413756923988) (lf 1925315) (lf 1925315)) (node (lf 1148553160883421374) (lf 1098981672567603212) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 6778429477) (lf 1135030259721961539) (lf 1099008064067895404) (lf 6778429477)) (node (lf 13624713357) (lf 927833887450021928) (lf 13624713357) (lf 13624713357)) (node (lf 136904835670185) (lf 14161313828) (lf 136904835670185) (lf 136904835670185)) (node (lf 3424565) (lf 846774596413046804) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4899282953) (lf 3252619) (lf 15973220462) (lf 4899282953)) (node (lf 3288670225) (lf 9298059812248247402512) (lf 3288670225) (lf 3288670225)) (node (lf 9003002018649834406036) (lf 131954818023496) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16846315699) (lf 87970057420808) (lf 16846315699) (lf 16846315699))) (node (node (lf 10035244958226898321416) (lf 138549404860444) (lf 8560118003799113007142) (lf 10035244958226898321416)) (node (lf 11511308769138242388008) (lf 900825483422728220) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 2056395) (lf 8855365002464456196160) (lf 2056395) (lf 2056395)) (node (lf 136904835801273) (lf 738667307924226060) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10671579283) (lf 16912769148) (lf 1044949469739221040) (lf 10671579283)) (node (lf 13490495621) (lf 1116979577060016158) (lf 13490495621) (lf 13490495621)) (node (lf 15906709733) (lf 1044951121154342920) (lf 15906709733) (lf 15906709733)) (node (lf 3326217) (lf 846770197963816974) (lf 3326217) (lf 3326217))) (node (node (lf 31338833174565) (lf 900799095143366672) (lf 134155988795496) (lf 31338833174565)) (node (lf 1695823) (lf 9371954888128416448552) (lf 1695823) (lf 1695823)) (node (lf 16846282987) (lf 116011630624816) (lf 16846282987) (lf 16846282987)) (node (lf 3522881) (lf 104463537258516) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335435) (lf 3375445) (lf 11141382182) (lf 1335435)) (node (lf 92919941079177) (lf 756683906128085008) (lf 92919941079177) (lf 92919941079177)) (node (lf 53331750412305) (lf 9150449850652492824628) (lf 53331750412305) (lf 53331750412305)) (node (lf 13503584177088541573222) (lf 1062972119954849848) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 11476787339) (lf 3408255) (lf 855774093315014692) (lf 11476787339)) (node (lf 31339638579221) (lf 864777994168942620) (lf 31339638579221) (lf 31339638579221)) (node (lf 2023623) (lf 138554572243056) (lf 2023623) (lf 2023623)) (node (lf 139104664576213) (lf 103363220209672) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 3422724115) (lf 11275624488) (lf 8707691958588081111082) (lf 3422724115)) (node (lf 16913006781) (lf 1144027563506122780) (lf 16913006781) (lf 16913006781)) (node (lf 1843423) (lf 9298086864632337252424) (lf 1843423) (lf 1843423)) (node (lf 1711436586065756268) (lf 8707628891700623392780) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 105014166282383) (lf 1080969474624847936) (lf 8707718984583891894322) (lf 105014166282383)) (node (lf 57729796874249) (lf 9150539910550412492830) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911047) (lf 116008409235476) (lf 16040911047) (lf 16040911047)) (node (lf 3375389) (lf 1098966279941685268) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074084997) (lf 3473761) (lf 130852622024752) (lf 11074084997)) (node (lf 3288686629) (lf 9371756716550672252944) (lf 3288686629) (lf 3288686629)) (node (lf 123709085573265) (lf 9150593965840568942644) (lf 123709085573265) (lf 123709085573265)) (node (lf 62129856946257) (lf 1062977069569114216) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 43432789794823) (lf 900827137522073616) (lf 8707691955289546227748) (lf 43432789794823)) (node (lf 134702322573477) (lf 1134999473395925020) (lf 134702322573477) (lf 134702322573477)) (node (lf 14564368585) (lf 1080973869248479290) (lf 14564368585) (lf 14564368585)) (node (lf 9150688575524852891828) (lf 107761266884616) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 98966046916740) (lf 1080971125033140276) (lf 828760191729549360) (lf 98966046916740)) (node (lf 35738356228145) (lf 92369580261406) (lf 35738356228145) (lf 35738356228145)) (node (lf 876645) (lf 9150666037728258162766) (lf 876645) (lf 876645)) (node (lf 1139544861982818492) (lf 9002812825677532119052) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 123158188531856) (lf 1117005968225271886) (lf 129754720993336) (lf 123158188531856)) (node (lf 8560262142083443753096) (lf 9150395800859894513704) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136904835915977) (lf 950360687451242532) (lf 136904835915977) (lf 136904835915977)) (node (lf 3227943) (lf 9002776801278559600660) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13355786375) (lf 3162479) (lf 134153036365940) (lf 13355786375)) (node (lf 16040583339) (lf 1116971880478621712) (lf 16040583339) (lf 16040583339)) (node (lf 1990867) (lf 17046683706) (lf 1990867) (lf 1990867)) (node (lf 132507057856721) (lf 8559919828922833928200) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7600770206283894702214) (lf 105564055535644) (lf 9003074047650059616292) (lf 7600770206283894702214)) (node (lf 9002857884217955877012) (lf 16643981340) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 104576584825608356753915930) (lf 1144037459110920250) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 66528440295481) (lf 7010429357724455305228) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1261038683465875464) (lf 14228676692) (lf 127555966140464) (lf 1261038683465875464)) (node (lf 1597507) (lf 116558836432926) (lf 1597507) (lf 1597507)) (node (lf 1597603) (lf 9298276029010826690656) (lf 1597603) (lf 1597603)) (node (lf 3227907) (lf 104463000387596) (lf 3227907) (lf 3227907))) (node (node (lf 810740302977712260) (lf 1135039058432458864) (lf 9003074061943710777406) (lf 810740302977712260)) (node (lf 15906611409) (lf 1134999473396072488) (lf 15906611409) (lf 15906611409)) (node (lf 9150634525732254580904) (lf 1062965521677123622) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3473723) (lf 97866467393556) (lf 3473723) (lf 3473723)))) (node (node (node (lf 92918464454789) (lf 3424633) (lf 846768000416923684) (lf 92918464454789)) (node (lf 7583703057) (lf 9371873810140984098832) (lf 7583703057) (lf 7583703057)) (node (lf 729159) (lf 116562057658446) (lf 729159) (lf 729159)) (node (lf 68727329415253) (lf 6125057697579801018376) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10035389090457605734408) (lf 878300893987373086) (lf 12617826342) (lf 10035389090457605734408)) (node (lf 136902151184553) (lf 1080969471201902620) (lf 136902151184553) (lf 136902151184553)) (node (lf 6510321749) (lf 9150539929242110165056) (lf 6510321749) (lf 6510321749)) (node (lf 9187586568371679461560) (lf 7010501415318493364236) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10478164980977407000588) (lf 17046683715) (lf 1062977062656868400) (lf 10478164980977407000588)) (node (lf 14295801989) (lf 7600923336363444011038) (lf 14295801989) (lf 14295801989)) (node (lf 16443613413) (lf 122606285062156) (lf 16443613413) (lf 16443613413)) (node (lf 3162383) (lf 846777894545326094) (lf 3162383) (lf 3162383))) (node (node (lf 26940786663433) (lf 1116971880478375952) (lf 26940786663433) (lf 26940786663433)) (node (lf 100949364644900102929465414) (lf 9298275998224501112872) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15772246187) (lf 134154579509296) (lf 15772246187) (lf 15772246187)) (node (lf 3227973) (lf 9003074038853966594068) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424585) (lf 90170691289124) (lf 77978150488493595035746308)) (node (lf 31339370061861) (lf 86871082516496) (lf 31339370061861) (lf 31339370061861)) (node (lf 131405666967695) (lf 113261777895476) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175177963) (lf 1004403883919212594) (lf 16175177963) (lf 16175177963))) (node (node (lf 900812293645844612) (lf 3187075) (lf 765702099828031524) (lf 900812293645844612)) (node (lf 1466419) (lf 9371954874934276915216) (lf 1466419) (lf 1466419)) (node (lf 974871) (lf 139651802185806) (lf 974871) (lf 974871)) (node (lf 66528306045013) (lf 8707601867903835865096) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 114909770817679) (lf 900827138461597726) (lf 855777391849898026) (lf 114909770817679)) (node (lf 1116998273120764072) (lf 954873077803057180) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 8389369885) (lf 9298167925027583557696) (lf 8389369885) (lf 8389369885)) (node (lf 8389615723) (lf 6272640659568023879692) (lf 8389615723) (lf 8389615723))) (node (node (lf 1302559) (lf 123158389325882) (lf 1099008059235991600) (lf 1302559)) (node (lf 13490512007) (lf 7600959365160463040542) (lf 13490512007) (lf 13490512007)) (node (lf 15369543845) (lf 1004407179904008204) (lf 15369543845) (lf 15369543845)) (node (lf 3375377) (lf 738678309751390228) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1089541) (lf 3359063) (lf 882798996190953514) (lf 1089541)) (node (lf 101716168319113) (lf 9297915697060171284496) (lf 101716168319113) (lf 101716168319113)) (node (lf 62128917192721) (lf 9298059832039456702516) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194343) (lf 116011631607876) (lf 16175194343) (lf 16175194343))) (node (node (lf 15944059559947) (lf 89619861569552) (lf 11006246948) (lf 15944059559947)) (node (lf 31339638464533) (lf 1080950779503951900) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510288981) (lf 900825483422728250) (lf 6510288981) (lf 6510288981)) (node (lf 139104933028021) (lf 846777894142672904) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12013756563) (lf 1008898686447255592) (lf 1062952877561839658) (lf 12013756563)) (node (lf 69823350956063) (lf 1080987063388209180) (lf 69823350956063) (lf 69823350956063)) (node (lf 12986944728738600517712) (lf 9371900862525073948744) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 139105067245805) (lf 103363488645132) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 8191210140627843104910) (lf 1144021520621748288) (lf 134152364916786) (lf 8191210140627843104910)) (node (lf 99135754527527676485861384) (lf 9298239963929923944478) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129454227529) (lf 116009483894820) (lf 62129454227529) (lf 62129454227529)) (node (lf 3522845) (lf 6789140490831622602772) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074183301) (lf 3195235) (lf 1044932980823097394) (lf 11074183301)) (node (lf 7315218445) (lf 116557896908816) (lf 7315218445) (lf 7315218445)) (node (lf 16175079633) (lf 9298276004821570879540) (lf 16175079633) (lf 16175079633)) (node (lf 62129722695761) (lf 15839518828) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 87420906365063) (lf 1080971122617221136) (lf 882808892064038948) (lf 87420906365063)) (node (lf 101716973625493) (lf 900818886352863260) (lf 101716973625493) (lf 101716973625493)) (node (lf 778333) (lf 1080977167783411770) (lf 778333) (lf 778333)) (node (lf 8523800691) (lf 134149546344456) (lf 8523800691) (lf 8523800691))) (node (node (lf 116560313360516) (lf 1335354) (lf 1098976173398310960) (lf 116560313360516)) (node (lf 175926222979120) (lf 9150341752166807830558) (lf 175926222979120) (lf 175926222979120)) (node (lf 1876163) (lf 9372081009808703979598) (lf 1876163) (lf 1876163)) (node (lf 14093884494345342271550) (lf 9002839847275296391180) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1351843) (lf 1135023667417153620) (lf 1044942878306795588) (lf 1351843)) (node (lf 1925323) (lf 109962437656616) (lf 1925323) (lf 1925323)) (node (lf 132506789388457) (lf 950367284521107492) (lf 132506789388457) (lf 132506789388457)) (node (lf 3178801) (lf 855765297221992468) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1122313) (lf 3441009) (lf 13959954512) (lf 1122313)) (node (lf 16040583311) (lf 8855301925681393827856) (lf 16040583311) (lf 16040583311)) (node (lf 102762089264516544363790356) (lf 131954281152576) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507124957392) (lf 720657313366704136) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 26939175854089) (lf 116561319460892) (lf 8707628905994274553894) (lf 26939175854089)) (node (lf 66524816023605) (lf 113254932627484) (lf 66524816023605) (lf 66524816023605)) (node (lf 1810587) (lf 1144050653250650170) (lf 1810587) (lf 1810587)) (node (lf 113643491687329514818043960) (lf 765699906978791436) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1261056277933621256) (lf 16107044899) (lf 882809985133166640) (lf 1261056277933621256)) (node (lf 1663171) (lf 139648580960286) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 950340894362599432) (lf 7047258181) (lf 7047258181)) (node (lf 3482023) (lf 9003074034455920082956) (lf 3482023) (lf 3482023))) (node (node (lf 1324080283297005574) (lf 1144052856904466556) (lf 8781695128555888640080) (lf 1324080283297005574)) (node (lf 15906611341) (lf 8265042157312772997160) (lf 15906611341) (lf 15906611341)) (node (lf 7315742795) (lf 14966669354) (lf 7315742795) (lf 7315742795)) (node (lf 3326271) (lf 101165002326036) (lf 3326271) (lf 3326271))))) (node (node (node (node (lf 1335429) (lf 3440975) (lf 855774099891798052) (lf 1335429)) (node (lf 57728185999397) (lf 7600770206279531741200) (lf 57728185999397) (lf 57728185999397)) (node (lf 8781650092566125265038) (lf 136351522422836) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980517101) (lf 1098994319501459506) (lf 16980517101) (lf 16980517101))) (node (node (lf 1006739467) (lf 3416479) (lf 7010528450110397169700) (lf 1006739467)) (node (lf 98968060313746) (lf 9298275985030361579536) (lf 98968060313746) (lf 98968060313746)) (node (lf 1777863) (lf 138552693194836) (lf 1777863) (lf 1777863)) (node (lf 68727329169461) (lf 8560036922513145774088) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 114909770817673) (lf 1080971123556745246) (lf 1098971775351783466) (lf 114909770817673)) (node (lf 11585104751532957909018) (lf 1135017065582231580) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1810645) (lf 9372026958916594040896) (lf 1810645) (lf 1810645)) (node (lf 16980599027) (lf 765688905688498188) (lf 16980599027) (lf 16980599027))) (node (node (lf 10551960982613777399822) (lf 136352529055802) (lf 846777896961245234) (lf 10551960982613777399822)) (node (lf 57729259987013) (lf 9298059819944828796958) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986864231) (lf 950349690858405902) (lf 7986864231) (lf 7986864231)) (node (lf 3522833) (lf 801728704534691860) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1409392645) (lf 3539287) (lf 11409817642) (lf 1409392645)) (node (lf 1044936279962468516) (lf 7084360451406527102992) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 15101206735) (lf 9298086853637220974644) (lf 15101206735) (lf 15101206735)) (node (lf 17114718443) (lf 134154580099188) (lf 17114718443) (lf 17114718443))) (node (node (lf 9887580933094851559428) (lf 878300893047848976) (lf 8707664933691781955620) (lf 9887580933094851559428)) (node (lf 11363716797751741415444) (lf 810740295393411100) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 6510288969) (lf 1080969471201902650) (lf 6510288969) (lf 6510288969)) (node (lf 139104664461525) (lf 855787292420718600) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1946329093) (lf 12080144436) (lf 8707746001783609655338) (lf 1946329093)) (node (lf 1432213954964701214) (lf 1117024657037197340) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 123709622460577) (lf 9372026963314640552008) (lf 123709622460577) (lf 123709622460577)) (node (lf 139104664395965) (lf 1044912086343614476) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 123705863954577) (lf 1080973874818842696) (lf 1062952878501363768) (lf 123705863954577)) (node (lf 128107668906181) (lf 98967321215016) (lf 128107668906181) (lf 128107668906181)) (node (lf 66527500509225) (lf 14966587440) (lf 66527500509225) (lf 66527500509225)) (node (lf 3473695) (lf 9002749779680795328532) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1006706695) (lf 3178857) (lf 1044936279357980728) (lf 1006706695)) (node (lf 7315169293) (lf 138548129792016) (lf 7315169293) (lf 7315169293)) (node (lf 123709085524113) (lf 13422362682) (lf 123709085524113) (lf 123709085524113)) (node (lf 13577312605488510992464) (lf 5239505895649074839560) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 113810124972175) (lf 1135014318145765392) (lf 1098981674178215972) (lf 113810124972175)) (node (lf 134702859460773) (lf 475164) (lf 134702859460773) (lf 134702859460773)) (node (lf 761883) (lf 1008922871206674490) (lf 761883) (lf 761883)) (node (lf 17114800375) (lf 720657313635139596) (lf 17114800375) (lf 17114800375))) (node (node (lf 188423) (lf 13087801408) (lf 936849882931986480) (lf 188423)) (node (lf 106115557171361) (lf 8855247890182446678046) (lf 106115557171361) (lf 106115557171361)) (node (lf 1892547) (lf 9371954912317672259668) (lf 1892547) (lf 1892547)) (node (lf 1148555360443678942) (lf 936852085981970444) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1351717) (lf 1117015865977405536) (lf 13960183888) (lf 1351717)) (node (lf 15906513099) (lf 136350717116456) (lf 15906513099) (lf 15906513099)) (node (lf 136905372803273) (lf 1071972720797663268) (lf 136905372803273) (lf 136905372803273)) (node (lf 3195187) (lf 1098959680723877908) (lf 3195187) (lf 3195187)))) (node (node (node (lf 2751602697) (lf 3178869) (lf 1071986464424575084) (lf 2751602697)) (node (lf 130854635782286) (lf 7822320286348798918672) (lf 130854635782286) (lf 130854635782286)) (node (lf 134704470204565) (lf 113263120072776) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846332147) (lf 8781316786604770230280) (lf 16846332147) (lf 16846332147))) (node (node (lf 44531361882121) (lf 131954482479132) (lf 11140464678) (lf 44531361882121)) (node (lf 66524816023593) (lf 136347495383068) (lf 66524816023593) (lf 66524816023593)) (node (lf 1728715) (lf 9150485886046581620800) (lf 1728715) (lf 1728715)) (node (lf 136905641238745) (lf 1062937482385784844) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1946378251) (lf 16644333688) (lf 1044942872669356080) (lf 1946378251)) (node (lf 11953940565910645915652) (lf 954849988058759198) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7852564549) (lf 950360685572194312) (lf 7852564549) (lf 7852564549)) (node (lf 3211529) (lf 81373390077966) (lf 3211529) (lf 3211529))) (node (node (lf 1035920284480454790) (lf 9663905808) (lf 8781713156148537688168) (lf 1035920284480454790)) (node (lf 1062970472298791052) (lf 8855364989270316662824) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 16846266603) (lf 14161510448) (lf 16846266603) (lf 16846266603)) (node (lf 3440961) (lf 12617678868) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335431) (lf 3211601) (lf 11007164452) (lf 1335431)) (node (lf 57727649128457) (lf 9371657637358869921808) (lf 57727649128457) (lf 57727649128457)) (node (lf 62127843434569) (lf 1080962874132086836) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826572574799) (lf 116011094704184) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 11476770955) (lf 3539325) (lf 801730896981262372) (lf 11476770955)) (node (lf 133052920774802) (lf 810734797835190300) (lf 133052920774802) (lf 133052920774802)) (node (lf 2023635) (lf 138553498501216) (lf 2023635) (lf 2023635)) (node (lf 139104933028083) (lf 846770197561163784) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 936836693155233928) (lf 1134996726899245086) (lf 8707664936990316838954) (lf 936836693155233928)) (node (lf 139101174472885) (lf 1080977167783411740) (lf 139101174472885) (lf 139101174472885)) (node (lf 778319) (lf 7822347338732888768584) (lf 778319) (lf 778319)) (node (lf 1144052860663513322) (lf 7010528436916257636364) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 105014166282395) (lf 900827140743299136) (lf 1062952878098710578) (lf 105014166282395)) (node (lf 44535120437257) (lf 9298086841542593069086) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257863) (lf 14161133582) (lf 15638257863) (lf 15638257863)) (node (lf 3473689) (lf 1044923084413141012) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4630814725) (lf 3375457) (lf 104464342564912) (lf 4630814725)) (node (lf 1400875) (lf 8855247882485865283600) (lf 1400875) (lf 1400875)) (node (lf 132505178595529) (lf 9150539922645040398388) (lf 132505178595529) (lf 132505178595529)) (node (lf 9372026984762366017742) (lf 14966833214) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1171471) (lf 864780748316999696) (lf 7010591500505180471332) (lf 1171471)) (node (lf 103915996995749) (lf 900812289282998300) (lf 103915996995749) (lf 103915996995749)) (node (lf 729161) (lf 927851479636181050) (lf 729161) (lf 729161)) (node (lf 9298276040563618513108) (lf 1062952875280138248) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 46732801187861) (lf 954870335466537012) (lf 9003074050948594499626) (lf 46732801187861)) (node (lf 17114325151) (lf 1144050653250650140) (lf 17114325151) (lf 17114325151)) (node (lf 1013431976714698912) (lf 9298113889528636407886) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 1139548161054572732) (lf 6789203536828359393292) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 123156108132496) (lf 1135017070347386952) (lf 104465953177656) (lf 123156108132496)) (node (lf 8560226109437932765320) (lf 7822230227550390878248) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 108807751488355205353373736) (lf 122606552743972) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3227941) (lf 6789167512429386874900) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9597689991) (lf 3342697) (lf 114361827065936) (lf 9597689991)) (node (lf 11476983951) (lf 927820693310488592) (lf 11476983951) (lf 11476983951)) (node (lf 696403) (lf 16107044922) (lf 696403) (lf 696403)) (node (lf 132507192107241) (lf 630578717843881992) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10671480967) (lf 1335324) (lf 104464611000356) (lf 10671480967)) (node (lf 9002857885867424759972) (lf 14227767324) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1007691) (lf 1080987063388209210) (lf 1007691) (lf 1007691)) (node (lf 1144050661371822310) (lf 6567707499954620760076) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 3825393685) (lf 14227767331) (lf 12348489776) (lf 3825393685)) (node (lf 106115624304800) (lf 10603675678) (lf 106115624304800) (lf 106115624304800)) (node (lf 1925283) (lf 9372081013107238862932) (lf 1925283) (lf 1925283)) (node (lf 9408965512754617893054) (lf 12617613324) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 88255274414891845003001860) (lf 1135030264486920288) (lf 15839232108) (lf 88255274414891845003001860)) (node (lf 15906463885) (lf 1008898681950650408) (lf 15906463885) (lf 15906463885)) (node (lf 9150666052579048063176) (lf 14966620196) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3277113) (lf 7010564470111323176980) (lf 3277113) (lf 3277113)))) (node (node (node (lf 79791760605864921497911300) (lf 3277175) (lf 16375873652) (lf 79791760605864921497911300)) (node (lf 7583703081) (lf 9371846788543219826704) (lf 7583703081) (lf 7583703081)) (node (lf 9002984002601856041108) (lf 136352864600136) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9224480056519836713138) (lf 103364831543304) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10035389073414974177288) (lf 138551552344092) (lf 101166210285606) (lf 10035389073414974177288)) (node (lf 106115288703145) (lf 927847081589604380) (lf 106115288703145) (lf 106115288703145)) (node (lf 1663131) (lf 9150512907644345892928) (lf 1663131) (lf 1663131)) (node (lf 1121531563521933528) (lf 6567779557548658819084) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10671579275) (lf 16913031292) (lf 1062963868517138480) (lf 10671579275)) (node (lf 125908377215173) (lf 1134993975837933598) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443580645) (lf 1062965519663857672) (lf 16443580645) (lf 16443580645)) (node (lf 3178765) (lf 103363622862862) (lf 3178765) (lf 3178765))) (node (node (lf 22542605918217) (lf 927820693310242832) (lf 130857722298476) (lf 22542605918217)) (node (lf 44535523139655) (lf 9150666016837537234984) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943819) (lf 116012436029488) (lf 16040943819) (lf 16040943819)) (node (lf 3547567) (lf 8560226080294565445652) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597579) (lf 3391829) (lf 93469226172458) (lf 1597579)) (node (lf 128104447402149) (lf 7084306408210998558736) (lf 128104447402149) (lf 128104447402149)) (node (lf 62127843434513) (lf 9298023803242437673012) (lf 62127843434513) (lf 62127843434513)) (node (lf 13503521126143666995278) (lf 1098994319904112696) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 11476885643) (lf 3441023) (lf 936838887815643172) (lf 11476885643)) (node (lf 64325255864371) (lf 900806791724777500) (lf 64325255864371) (lf 64325255864371)) (node (lf 1630359) (lf 139654083887216) (lf 1630359) (lf 1630359)) (node (lf 139104664576181) (lf 882780298319101960) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10134659219) (lf 13087604776) (lf 9002839863767970807850) (lf 10134659219)) (node (lf 16912982196) (lf 1008922871206674460) (lf 16912982196) (lf 16912982196)) (node (lf 1827023) (lf 9371873840927309676616) (lf 1827023) (lf 1827023)) (node (lf 1711436586065756252) (lf 9002776796880513089548) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 87421577519247) (lf 1080969471201927232) (lf 104465550524466) (lf 87421577519247)) (node (lf 99135754527527676485877828) (lf 9298113863140357341214) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040911015) (lf 950360686377500692) (lf 16040911015) (lf 16040911015)) (node (lf 3391773) (lf 10738630676) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221568645) (lf 3490145) (lf 134151156957232) (lf 13221568645)) (node (lf 3288686605) (lf 9664151568) (lf 3288686605) (lf 3288686605)) (node (lf 132505178595473) (lf 9298167918430513791028) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129856946225) (lf 15570985064) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 9961376916589078724614) (lf 927831143100301328) (lf 8781478931584518651940) (lf 9961376916589078724614)) (node (lf 134702322573461) (lf 1144006672784883740) (lf 134702322573461) (lf 134702322573461)) (node (lf 16711885013) (lf 1117002666804314170) (lf 16711885013) (lf 16711885013)) (node (lf 9298262528114529304756) (lf 114358336749576) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 116558232961156) (lf 1116999922052169780) (lf 855781789896425520) (lf 116558232961156)) (node (lf 1441187619047669808) (lf 756691602709479454) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 106994141370981130044981282) (lf 9298239990318203011150) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2089087) (lf 97865930522636) (lf 2089087) (lf 2089087))) (node (node (lf 303139) (lf 1135020366734786638) (lf 134152767569976) (lf 303139)) (node (lf 1663051) (lf 9297969753449839362088) (lf 1663051) (lf 1663051)) (node (lf 136904835915945) (lf 1004403882979688484) (lf 136904835915945) (lf 136904835915945)) (node (lf 3260711) (lf 93468420816916) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11208351879) (lf 3285391) (lf 1540256) (lf 11208351879)) (node (lf 16040419471) (lf 1134986279256539152) (lf 16040419471) (lf 16040419471)) (node (lf 1728659) (lf 109964048269376) (lf 1728659) (lf 1728659)) (node (lf 1085498367919587536) (lf 8707493781512778776584) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1187857) (lf 107215269134364) (lf 129753378816036) (lf 1187857)) (node (lf 9002857885867424645268) (lf 16912449564) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1827037) (lf 1117024657037197370) (lf 1827037) (lf 1827037)) (node (lf 66528306077753) (lf 8707529812508821061644) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1261056275651919880) (lf 15033172003) (lf 129754989428784) (lf 1261056275651919880)) (node (lf 565315) (lf 123155906297886) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 9372081019704308629600) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3252619) (lf 107761535320076) (lf 3252619) (lf 3252619))) (node (node (lf 1026919682362613922) (lf 1135039060579942512) (lf 129755123646526) (lf 1026919682362613922)) (node (lf 15906513037) (lf 7600923341861002149928) (lf 15906513037) (lf 15906513037)) (node (lf 9150666052579047833768) (lf 14161330214) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3506491) (lf 846777894947979284) (lf 3506491) (lf 3506491)))) (node (node (node (lf 110512261177481) (lf 3449251) (lf 7010510435711887654948) (lf 110512261177481)) (node (lf 35737416572945) (lf 9150539902853831098384) (lf 35737416572945) (lf 35737416572945)) (node (lf 974937) (lf 123159127523406) (lf 974937) (lf 974937)) (node (lf 68727329415221) (lf 738665108900970504) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 79724190736521) (lf 10940039198) (lf 129753513033766) (lf 79724190736521)) (node (lf 105565532881064) (lf 1116998268757737500) (lf 105565532881064) (lf 105565532881064)) (node (lf 8389402717) (lf 9298113881832055013440) (lf 8389402717) (lf 8389402717)) (node (lf 1121531562716496056) (lf 7674584201973245181964) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1279072873654468628) (lf 17047249022) (lf 1071984262045827120) (lf 1279072873654468628)) (node (lf 8412670170696942895236) (lf 8855301933377975222302) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676933) (lf 950360685840629772) (lf 15906676933) (lf 15906676933)) (node (lf 3244303) (lf 936852086116188174) (lf 3244303) (lf 3244303))) (node (node (lf 57727649128487) (lf 1134986279256293392) (lf 57727649128487) (lf 57727649128487)) (node (lf 100948774286038799349235726) (lf 9372062974519473537064) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1941613) (lf 679984) (lf 1941613) (lf 1941613)) (node (lf 3260741) (lf 129752305074196) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 1106053) (lf 3457353) (lf 801730904363253796) (lf 1106053)) (node (lf 26940786647049) (lf 711647909854298128) (lf 26940786647049) (lf 26940786647049)) (node (lf 8781650092566125297862) (lf 116560312827956) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16980484331) (lf 116011094655026) (lf 16980484331) (lf 16980484331))) (node (node (lf 900812294115631238) (lf 3219847) (lf 6567806592340562624548) (lf 900812294115631238)) (node (lf 32439150206995) (lf 9150666003643397701648) (lf 32439150206995) (lf 32439150206995)) (node (lf 103367511432038938879508502) (lf 123159530176596) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 66528305913909) (lf 90169080578056) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 88520417976457) (lf 954870333990141982) (lf 882798990016774186) (lf 88520417976457)) (node (lf 34638576115755) (lf 1008916274136809500) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101305045) (lf 9371954901322555981888) (lf 15101305045) (lf 15101305045)) (node (lf 8389615675) (lf 747674507178983436) (lf 8389615675) (lf 8389615675))) (node (node (lf 34636696870927) (lf 131952334995514) (lf 15838576688) (lf 34636696870927)) (node (lf 13893165191) (lf 8265042151815214858270) (lf 13893165191) (lf 13893165191)) (node (lf 9003074085041038983332) (lf 1098994316951322636) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3408145) (lf 747685509006147604) (lf 3408145) (lf 3408145)))) (node (node (node (lf 872488965) (lf 3408215) (lf 1044928582776586282) (lf 872488965)) (node (lf 128105521160357) (lf 9371702673355143708688) (lf 128105521160357) (lf 128105521160357)) (node (lf 12396716465226540187664) (lf 9371846808334429126708) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 140203907735759) (lf 116012436914256) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 15944059559941) (lf 107212047613968) (lf 6789203550022498926628) (lf 15944059559941)) (node (lf 64325255864357) (lf 1116979577059786780) (lf 64325255864357) (lf 64325255864357)) (node (lf 5973385289) (lf 927847081589604410) (lf 5973385289) (lf 5973385289)) (node (lf 136905641205973) (lf 7674674271766769500168) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 7748434236364146507923) (lf 1134999476013858856) (lf 12617859114) (lf 7748434236364146507923)) (node (lf 69823216705567) (lf 1117015860944044060) (lf 69823216705567) (lf 69823216705567)) (node (lf 12986944728738600517712) (lf 9298167929425630068808) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 139105067245757) (lf 855760899175481356) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 8191210140627843072142) (lf 954873085252239432) (lf 855787295641944120) (lf 8191210140627843072142)) (node (lf 128106595147973) (lf 9298275992726942973982) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528037642313) (lf 122606553661476) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359007) (lf 846766899831537684) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221666949) (lf 3260771) (lf 1062947379332612146) (lf 13221666949)) (node (lf 3288637453) (lf 123154966773776) (lf 3288637453) (lf 3288637453)) (node (lf 15101206673) (lf 9372062981116543303732) (lf 15101206673) (lf 15101206673)) (node (lf 62129722695729) (lf 15973736558) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 9731956871) (lf 1116982327450206224) (lf 936852087592583204) (lf 9731956871)) (node (lf 134702591025317) (lf 1080962874132037660) (lf 134702591025317) (lf 134702591025317)) (node (lf 761939) (lf 1117005965339246650) (lf 761939) (lf 761939)) (node (lf 8523800679) (lf 639588116121894924) (lf 8523800679) (lf 8523800679))) (node (node (lf 1237015) (lf 548922) (lf 11945787440) (lf 1237015)) (node (lf 106115691421881) (lf 9371702681051725103134) (lf 106115691421881) (lf 106115691421881)) (node (lf 1876131) (lf 8855446078252865290324) (lf 1876131) (lf 1876131)) (node (lf 115457101795695841518534718) (lf 101164465455116) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1368227) (lf 1144030866671910996) (lf 1062957276816310340) (lf 1368227)) (node (lf 1663115) (lf 116559507521576) (lf 1663115) (lf 1663115)) (node (lf 136904835899593) (lf 950373881590972452) (lf 136904835899593) (lf 136904835899593)) (node (lf 3244337) (lf 882786895388868628) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1140924423) (lf 3457393) (lf 1062977066146562152) (lf 1140924423)) (node (lf 104465014505614) (lf 9150449830861283524624) (lf 104465014505614) (lf 104465014505614)) (node (lf 102762974726248130400632852) (lf 136352327729216) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132506990739664) (lf 6272559592575707807752) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 44531361898505) (lf 123156241842204) (lf 828753594659766310) (lf 44531361898505)) (node (lf 3825639465) (lf 116553870163996) (lf 3825639465) (lf 3825639465)) (node (lf 1827019) (lf 1144052852273938490) (lf 1827019) (lf 1827019)) (node (lf 13872496543862660726840) (lf 87970325856268) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1269787) (lf 16107462768) (lf 1062953972912341040) (lf 1269787)) (node (lf 1613893) (lf 864777994169171998) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 950349690455752712) (lf 7047258149) (lf 7047258149)) (node (lf 3514795) (lf 129751768203276) (lf 3514795) (lf 3514795))) (node (node (lf 10847144904496058220550) (lf 711647907975233552) (lf 127557308317776) (lf 10847144904496058220550)) (node (lf 1062970472298791108) (lf 9150485872852442087464) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 7449960491) (lf 122607492284464) (lf 7449960491) (lf 7449960491)) (node (lf 3350935) (lf 936852086518841364) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3457359) (lf 882795697656070180) (lf 1597573)) (node (lf 57727112224777) (lf 8855148803294062952464) (lf 57727112224777) (lf 57727112224777)) (node (lf 8781650092016033906830) (lf 138550545711156) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980484325) (lf 1099000916571226162) (lf 16980484325) (lf 16980484325))) (node (node (lf 5033271307) (lf 3441021) (lf 8707628904894762926116) (lf 5033271307)) (node (lf 133052988022946) (lf 9372062961325334003728) (lf 133052988022946) (lf 133052988022946)) (node (lf 2023641) (lf 139652204838996) (lf 2023641) (lf 2023641)) (node (lf 112434676557187077582389300) (lf 91268592222216) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 720655664502898824) (lf 1116979577059827742) (lf 11408900138) (lf 720655664502898824)) (node (lf 11585104751532957843482) (lf 1144024264971190300) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16980353237) (lf 9298276011418640646208) (lf 16980353237) (lf 16980353237)) (node (lf 16980599019) (lf 6567806579146423091212) (lf 16980599019) (lf 16980599019))) (node (node (lf 10551960982613777367054) (lf 138549404860474) (lf 8707691962986127622194) (lf 10551960982613777367054)) (node (lf 40136939708425) (lf 9371846796239801221150) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927719) (lf 950360685974847502) (lf 7449927719) (lf 7449927719)) (node (lf 3375385) (lf 828750302298963988) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2483134469) (lf 3359067) (lf 97867272699952) (lf 2483134469)) (node (lf 1044928033423917192) (lf 7379508356586416799760) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16174948559) (lf 9371873829932193398836) (lf 16174948559) (lf 16174948559)) (node (lf 16040943823) (lf 1728700) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731940491) (lf 10939924496) (lf 9002812838871671652388) (lf 9731940491)) (node (lf 103916265447603) (lf 11274616860) (lf 103916265447603) (lf 103916265447603)) (node (lf 8120967257) (lf 1116998268757737530) (lf 8120967257) (lf 8120967257)) (node (lf 139104664461493) (lf 882808890184990728) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3557007381) (lf 13087703092) (lf 107763548586026) (lf 3557007381)) (node (lf 12953575583) (lf 1135039055815114780) (lf 12953575583) (lf 12953575583)) (node (lf 1013431976714764496) (lf 9298276015816687157320) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 139104127525053) (lf 1062926485121531916) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 123708011454623) (lf 1117002669690388552) (lf 1098981675520393272) (lf 123708011454623)) (node (lf 128106595131529) (lf 7084360464600666636328) (lf 128106595131529) (lf 128106595131529)) (node (lf 108807751488355205487820840) (lf 14161510560) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3490079) (lf 90169885884436) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617319431) (lf 3211625) (lf 1062950677867495480) (lf 2617319431)) (node (lf 1351106279309082636) (lf 139647641436176) (lf 1351106279309082636) (lf 1351106279309082636)) (node (lf 132505178546321) (lf 13825065018) (lf 132505178546321) (lf 132505178546321)) (node (lf 13577312605488510795824) (lf 6051162634893771505672) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 13892722831) (lf 1144021517400522768) (lf 12617809956) (lf 13892722831)) (node (lf 134702859460757) (lf 12885426204) (lf 134702859460757) (lf 134702859460757)) (node (lf 680011) (lf 1080980466318344250) (lf 680011) (lf 680011)) (node (lf 16712130791) (lf 6051198665889813790732) (lf 16712130791) (lf 16712130791))) (node (node (lf 10671546515) (lf 13423108168) (lf 1044936275599491120) (lf 10671546515)) (node (lf 869299194305118368) (lf 9150395795362336374814) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1892515) (lf 9298239993616737894484) (lf 1892515) (lf 1892515)) (node (lf 1148555360443547838) (lf 1044938477039058956) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 3557105701) (lf 1135030259721961507) (lf 1062977068025610344) (lf 3557105701)) (node (lf 14027415693) (lf 138549740404776) (lf 14027415693) (lf 14027415693)) (node (lf 136905372803241) (lf 1098994318561935396) (lf 136905372803241) (lf 136905372803241)) (node (lf 3309875) (lf 9932505108) (lf 3309875) (lf 3309875)))) (node (node (node (lf 4899086345) (lf 3277173) (lf 1099008062188847212) (lf 4899086345)) (node (lf 130854635749518) (lf 8265042144118633463824) (lf 130854635749518) (lf 130854635749518)) (node (lf 9003002018649834406084) (lf 116561655005256) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16443662515) (lf 81372987424776) (lf 16443662515) (lf 16443662515))) (node (node (lf 44533509398541) (lf 136350381572124) (lf 846777896155938854) (lf 44533509398541)) (node (lf 8120705081) (lf 138546787074076) (lf 8120705081) (lf 8120705081)) (node (lf 2056403) (lf 9298059838636526469184) (lf 2056403) (lf 2056403)) (node (lf 136905641238713) (lf 10738565132) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 3959660571) (lf 16644595832) (lf 1062957271447273520) (lf 3959660571)) (node (lf 14295834821) (lf 1008893184392511518) (lf 14295834821) (lf 14295834821)) (node (lf 7852564517) (lf 1004403881100640264) (lf 7852564517) (lf 7852564517)) (node (lf 3227913) (lf 765699907113009166) (lf 3227913) (lf 3227913))) (node (node (lf 1384489) (lf 79168729743376) (lf 129757942218856) (lf 1384489)) (node (lf 1062970471896088716) (lf 8855392010868080934952) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 15906726091) (lf 116011227922480) (lf 15906726091) (lf 15906726091)) (node (lf 3473729) (lf 8707718968091217477652) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1597575) (lf 3293521) (lf 765703206855852070) (lf 1597575)) (node (lf 57728185999369) (lf 6641584550441164013584) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535523123217) (lf 7822284277342989189172) (lf 44535523123217) (lf 44535523123217)) (node (lf 69826438324303) (lf 1044951124375568440) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 13624254603) (lf 3359103) (lf 828752495148138532) (lf 13624254603)) (node (lf 1482805) (lf 10603446300) (lf 1482805) (lf 1482805)) (node (lf 1728663) (lf 139653010145376) (lf 1728663) (lf 1728663)) (node (lf 136905641320661) (lf 8707628889501600137224) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 936836693155217544) (lf 1135014319085289502) (lf 9002812842170206535722) (lf 936836693155217544)) (node (lf 12886450356) (lf 1117005965339246620) (lf 12886450356) (lf 12886450356)) (node (lf 1040479) (lf 8265069196502723313736) (lf 1040479) (lf 1040479)) (node (lf 2072701) (lf 7231889365801174908940) (lf 2072701) (lf 2072701))) (node (node (lf 88521357582479) (lf 954870336271843392) (lf 1098981675117740082) (lf 88521357582479)) (node (lf 48933166948361) (lf 9371873817837565493278) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638257831) (lf 950349691261059092) (lf 15638257831) (lf 15638257831)) (node (lf 3490073) (lf 1062937482922655764) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9463472261) (lf 3408225) (lf 127554087092272) (lf 9463472261)) (node (lf 15771984011) (lf 9150395787665754980368) (lf 15771984011) (lf 15771984011)) (node (lf 114912858284177) (lf 9371900851529957670964) (lf 114912858284177) (lf 114912858284177)) (node (lf 1974385) (lf 1062965523690389572) (lf 1974385) (lf 1974385))) (node (node (lf 43432789811215) (lf 878307490117713936) (lf 7674674287159932289060) (lf 43432789811215)) (node (lf 134702859460787) (lf 1080956277062172700) (lf 134702859460787) (lf 134702859460787)) (node (lf 991321) (lf 954873077803057210) (lf 991321) (lf 991321)) (node (lf 9298276040563618513076) (lf 12617580552) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 117110136283283) (lf 1008905283517022260) (lf 129753781469226) (lf 117110136283283)) (node (lf 139650863194270) (lf 1144052852273938460) (lf 139650863194270) (lf 139650863194270)) (node (lf 1013431976446263456) (lf 9371900865823608832078) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 1139548160517701820) (lf 846774595876175884) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 123158188531870) (lf 1144024269602144328) (lf 127555697705016) (lf 123158188531870)) (node (lf 8560262138234951729288) (lf 8264952085320225423400) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136905372803303) (lf 950357388916310052) (lf 136905372803303) (lf 136905372803303)) (node (lf 3162407) (lf 846770198366470164) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10134560903) (lf 3195245) (lf 127555966599272) (lf 10134560903)) (node (lf 16040419495) (lf 1008885487811117072) (lf 16040419495) (lf 16040419495)) (node (lf 1745107) (lf 16643981370) (lf 1745107) (lf 1745107)) (node (lf 132507192107217) (lf 6789032397843495747592) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 113810124955783) (lf 1597468) (lf 107763145932836) (lf 113810124955783)) (node (lf 9002857885867424759956) (lf 15033171996) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 614427) (lf 1117015860944044090) (lf 614427) (lf 614427)) (node (lf 2039929) (lf 6789068428839538032652) (lf 2039929) (lf 2039929))) (node (node (lf 3825393673) (lf 14228414548) (lf 107764756545584) (lf 3825393673)) (node (lf 106115624272032) (lf 105563719991326) (lf 106115624272032) (lf 106115624272032)) (node (lf 1990851) (lf 9150666047623862812768) (lf 1990851) (lf 1990851)) (node (lf 3162371) (lf 8707718963693170966540) (lf 3162371) (lf 3162371))) (node (node (lf 99517145063557) (lf 1144037463741677664) (lf 15973449838) (lf 99517145063557)) (node (lf 15906513093) (lf 1080956277062320168) (lf 15906513093) (lf 15906513093)) (node (lf 9150666052579048063144) (lf 950360687585460262) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3359035) (lf 8707664924895688933396) (lf 3359035) (lf 3359035)))) (node (node (node (lf 92918464454791) (lf 3375481) (lf 747687701318516772) (lf 92918464454791)) (node (lf 4362477585) (lf 9150512881256066826256) (lf 4362477585) (lf 4362477585)) (node (lf 9003002017000365523092) (lf 138551887888456) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007157) (lf 1062937482117349384) (lf 2007157) (lf 2007157))) (node (node (lf 10035389090457605750796) (lf 139651063988252) (lf 855787294433984550) (lf 10035389090457605750796)) (node (lf 136902151184565) (lf 954868679756480540) (lf 136902151184565) (lf 136902151184565)) (node (lf 2056347) (lf 9298086860234290741312) (lf 2056347) (lf 2056347)) (node (lf 1121531563521933496) (lf 6789140486433576091660) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 86871821664394) (lf 17046683683) (lf 1071971067906097200) (lf 86871821664394)) (node (lf 117111478853765) (lf 1144001175226892318) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241477) (lf 950340894631034892) (lf 15638241477) (lf 15638241477)) (node (lf 3195149) (lf 936826793187737614) (lf 3195149) (lf 3195149))) (node (node (lf 57727112241189) (lf 1008885487810871312) (lf 134156257230956) (lf 57727112241189)) (node (lf 61028331806735) (lf 9298239969427482083368) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040943787) (lf 127557509644336) (lf 16040943787) (lf 16040943787)) (node (lf 3178821) (lf 114359142055956) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335443) (lf 3424597) (lf 801734202898137130) (lf 1335443)) (node (lf 101716168335497) (lf 7822176171160722800656) (lf 101716168335497) (lf 101716168335497)) (node (lf 62128917192777) (lf 8265042163909842763828) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203907735787) (lf 1099000916973879352) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 13624500363) (lf 3473791) (lf 1044925280483147812) (lf 13624500363)) (node (lf 29140480991253) (lf 927828389891653660) (lf 29140480991253) (lf 29140480991253)) (node (lf 2023575) (lf 138555109113976) (lf 2023575) (lf 2023575)) (node (lf 134706483601589) (lf 1044909887320358920) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10403094675) (lf 92369915953192) (lf 101166478721066) (lf 10403094675)) (node (lf 1564735) (lf 1080980466318344220) (lf 1564735) (lf 1564735)) (node (lf 2089183) (lf 8265096218100487585864) (lf 2089183) (lf 2089183)) (node (lf 1711436586065690716) (lf 93467883945996) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 105014031999119) (lf 1080971125838446656) (lf 127555295051826) (lf 105014031999119)) (node (lf 99135164195684672269221896) (lf 9371900839435329765406) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15503777959) (lf 116011094409236) (lf 15503777959) (lf 15503777959)) (node (lf 3440925) (lf 6272631656766815633428) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10000375941) (lf 3514795) (lf 1310768) (lf 10000375941)) (node (lf 7315267627) (lf 105562780467216) (lf 7315267627) (lf 7315267627)) (node (lf 15101206729) (lf 9371954894725486215220) (lf 15101206729) (lf 15101206729)) (node (lf 62129856913489) (lf 15571083368) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9961593089371192508422) (lf 1008895936393117712) (lf 9002839860469435924516) (lf 9961593089371192508422)) (node (lf 103916265447589) (lf 12080021532) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101272265) (lf 1135017065582231610) (lf 15101272265) (lf 15101272265)) (node (lf 9298276040562678857908) (lf 127552476479496) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 116560313360530) (lf 1135014320561684532) (lf 882803388063301680) (lf 116560313360530)) (node (lf 175926223028280) (lf 7379454321087469649950) (lf 175926223028280) (lf 175926223028280)) (node (lf 1892581) (lf 9372026966613175435342) (lf 1892581) (lf 1892581)) (node (lf 14093884496544902529118) (lf 846777894411108364) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 319523) (lf 1008922877850550356) (lf 1062953978281427006) (lf 319523)) (node (lf 7181295691) (lf 9371756729744811786280) (lf 7181295691) (lf 7181295691)) (node (lf 128108608430249) (lf 116011094540324) (lf 128108608430249) (lf 128108608430249)) (node (lf 3309863) (lf 801722100888240148) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208417415) (lf 3342703) (lf 1062953976402378814) (lf 11208417415)) (node (lf 12819161231) (lf 1143993478645497872) (lf 12819161231) (lf 12819161231)) (node (lf 1744981) (lf 113262583201856) (lf 1744981) (lf 1744981)) (node (lf 132507124990184) (lf 76974940848136) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 9346855575561) (lf 109962102112284) (lf 134151425392676) (lf 9346855575561)) (node (lf 1515577) (lf 17046683676) (lf 1515577) (lf 1515577)) (node (lf 1810643) (lf 1135039055815114810) (lf 1810643) (lf 1810643)) (node (lf 13872496543863466164312) (lf 9002677717688710758412) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1261056277933637652) (lf 15033720928) (lf 130854501072944) (lf 1261056277933637652)) (node (lf 614467) (lf 131951999451166) (lf 614467) (lf 614467)) (node (lf 1876069) (lf 9298276037806919712880) (lf 1876069) (lf 1876069)) (node (lf 3293443) (lf 8707800028486463782924) (lf 3293443) (lf 3293443))) (node (node (lf 1026913085091496068) (lf 1144046259834699888) (lf 134153170223166) (lf 1026913085091496068)) (node (lf 15906611397) (lf 8265006128515753967656) (lf 15906611397) (lf 15906611397)) (node (lf 9150666052578913616040) (lf 1004403883382341674) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3162431) (lf 7674674278363839266836) (lf 3162431) (lf 3162431)))) (node (node (node (lf 756683911430455428) (lf 3473785) (lf 7674593222366639472676) (lf 756683911430455428)) (node (lf 62126769446953) (lf 8855446040869469945872) (lf 62126769446953) (lf 62126769446953)) (node (lf 729111) (lf 131955220676686) (lf 729111) (lf 729111)) (node (lf 68727597867109) (lf 846766899026231304) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 88520417992845) (lf 13087522846) (lf 801734195516145706) (lf 88520417992845)) (node (lf 136352328261812) (lf 1135012667535654940) (lf 136352328261812) (lf 136352328261812)) (node (lf 6510321693) (lf 9371900858127027437632) (lf 6510321693) (lf 6510321693)) (node (lf 1121530463204868280) (lf 8707601870102859120652) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1279072873654468620) (lf 113260637044794) (lf 1099005860212703280) (lf 1279072873654468620)) (node (lf 5302198343) (lf 9150449838557864919070) (lf 5302198343) (lf 5302198343)) (node (lf 15906676901) (lf 1004403881369075724) (lf 15906676901) (lf 15906676901)) (node (lf 3260687) (lf 1062952875682791438) (lf 3260687) (lf 3260687))) (node (node (lf 31338833174537) (lf 1143993478645252112) (lf 31338833174537) (lf 31338833174537)) (node (lf 100949364644900102929465358) (lf 12080070708) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389533805) (lf 1728560) (lf 8389533805) (lf 8389533805)) (node (lf 3293509) (lf 130851816718356) (lf 3293509) (lf 3293509)))))))
set_option maxRecDepth 524288 in
private def p37237 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x57a9b0c4af09fe14a29afc74125ce14a29aec4510a694d6e25993598b4e1b9a292c4ad083e1492206c43d08194d5e24083a2a6ab1424222852ea6a717049a5855ca6a304bc0be534f890605729a6c06f02b94d2e301870f0e614afe2bc81dca53705a4381832702fa4a6c95f5349a536225a9a3c4ad0842149a239c50f08e54d1627f92dea687032c0dd53038fd21fc444c883f0f4e20f4981818aa4ff115c93f5341a5be052c420818b0f631fd43d8533f8a12111c298533d89fe12c496f815f267720e499cc87d0f254cde36786cb0ab94cd6446888b0e3d4a9e953818aa5474a8c44b53178a2e13fc98b53338a3e0ccc0d184f70e9d4bc697887a6a6631c4c388855ca65f116c38886748f9b115c3e6532d819a1022995c4570a1a11ca994c45708e54c9e1b7846ea64b10c41e183e8a64715cc3085321814605fa98fc17f0146043a98ec45708dd4c6e41f883ca6330484146531789624bac294531582de05f2989c17d26234abc3c8529f82d2052c94f818aa42f485c0af530f82964b52986c51f066a02263148752810f021c0038088a617147c19a874ea613142c39a53078f4e2264982c7e906811d8e2c885730ec54c0e23f8528a6031a5c35392ff8c5a4bf6318855ca5f71a64354855ca5f318a43a652f782624aee22a92baa5eb1c1c38e52f38c3e188c2ae52ef8a2e4bba978c89910694afe28b92bea5df14a441a8899257f1e9c44b92bea58f145c96352c18a0a4b0296ec51b25b94b16255845525894bb690292eb867e4ba641e883f0fe14b9e41a92e59132225a971c0df02f54b86288860d0e6d4b0619292c0a5bf12c429452dd897a141c29952db8e82225c44c92d98fd20cfa963c4fd25424b1c445847d111a20dc29452bd8a364af296bc88d11154b5628c832102e2062a969c88f103e119a968c83724094b3e410883f11261c72966c81d111a200a965c71d244e481240fc87d103d4b26281923188aa1294233923124094b1e28b870325421d04445888d11354b16233815f258720744468790a583145c38192a1111622343d4889b257f062c2428740a57b130495652bb88ce207c43e879f02f94ae62c8874ca56f1c742949227a44e222a2f9c4570d4e17cc2ae52b58cee1c72959c6950d4215723d7c83f0f5d4ac6914817ca55f22343ce52ad8a1614ca955c6e3255320f441f8880a54f0cfc952c7a7254722643f452a18e061c7294fc17d253b1e9c94dc8990f35493e28d924ea5331b3494bc6ab252b12f437c529386fe0e7a948c50d06de11c23dbc2ef096e058a2cfc0750f6e22143b54061838e167c030528f91024a3641f87968f671f2c3d9528b8b0211b435f52898ae6175a942c1c925094a1e2f89285812a08e2941c09d09f10af60e582bca503160435b4767891a123c3b342bd82420af4149527f8a0e11ca93ec4c30ba61bea1b6c35d06d90ace0e582b305251ffe41987fea4f70f541f284f8a4f3048493bc03f02750dae1ae846106d547ee0e591faa4eb15d42ec4871808e11b40a147638caa1762030c06103d91bfe3b188708def1bdc24786fe90a321cc42852738bd618423bbc8870eed49c628887348eaf1d5c002526f8afe1842936c6410b5d49ae2fc84f890b321cc42c52698e5e1ca48fe5267a4c20a0a932c35d0ada11841b6486f838a011416581e287bf12ec23943d187be0f4427c47cb910a1f2a3b4c7690f311cee27983ec8e671ccc271873a8ffb16442ec469386ba0db434987fd10ba21ba931c11b0cd21d660e187f70eb21f2c1455251838a01040ed484b838a49423ddc8850f6d07860e280490b0a07823aec75d0f7517be29e8763109517b62f685ef09f149863db88850f89497e33786b6a4a70714929525d86c201242c2837c8f9b12f423a43f18f720eee44387cc8007070c10083bb00060a2a1f5c3f109c20faa92dc3c707d949663bc925790e61fea92ac1c5009216140ef47b590e61ed22fdc5fb013e08e2149c66f0525494e2c1866f0526002c0f15251851a0a3c005854303c5493e28384b90a6149363c2924b91321e9a924c5770ba9491e2be873094fb28dc53e868d151947e68fc91f2a48b28dc0378c22a487013c1dd51f9a3ee18e48fc5241846208ac2bc85d48ecf146c296874d09e6101a2efc5df167e2e2c2d48b888ecb21fc44087650ece201c3cb83a30906058291fc869100d48f628d84bf089a14c22efc5df168a169c5a145df8b5616b45d145dd8bbe14fc2ee4e8383fa07c4741523b8a36130429952398a3610b41e18408a46f147491043ad812a02ca1d3c3ad074e128291ac5f30c6948ce90681a90beb05d401143bb8b16079a1dac3bb091a0ed22f9c5f50be613e2918c8370b6b223440e45b38b6a14e42d9522f82ea0282916c81f10fa1e7a915c4ff02f6149c914c79d244f223441b52258d9e1b2c387855c90231d9c40852238a3a0e041e1842b081148861c0840ca43f0e0428d84330811487628d843f0a1214ba90dc3c307cd48660b192178f4e22643c752158a3205c4384818d24271d04908c7af107e2282907c09d047110a61ca8369085220563fc8887102948360a781730351482e2ba85d4a4130b9419f52078c0e1316307855c88f3115423c84c508cd481628984a509f614a2901cc6705c63032900c513084a12c429551ff896214928fec093012e13e28fdc1210521) (ReplayFast.packedGroup 6 0x1d1295cc51f25714cfe28d933ea44310d491054678e164f42a32c1b110394c660e59318a55b147c956526580664992149c1cb0525494e15d925283c707140f1437d86c20df233ac45b0ce9483e0e4920e824f117409341dd838a07720efc1c503bd076e0e281da83db071c0f645358a3614d2299c51b0a6514c628d85308a5f146c297447788ae11da238c45708e111d622b84748813147420445378a3614da1c4c363071108e60e482388817147420544078a3a101a207c51d081d1d5628f87548e9b147c3a647518a3e1d4214ac1cb05290a460e58290851b072c146428f83960a3a0d3c521034d068629081a0834714840d141a58a4206923a7c51f0e9d1d4e28f8752a68b12fc9a253c98e164f0a997c6d1265d4a1e0e492868bf707242fd521d897e4872906c52124194d4e37c86f727921b2c9a941a98a4206a2044c51f063e0222a31c18909ae0ff299dc381086e0ee28ffc4b10a26058c99d91fea8c30f0c1f6545f8986173437a544d89fa1c0c361944ca5731b4c95c43a18b5a0e82a2ec51d07021282a2dc2a9055642caa2cc7d90f514e5e2308dfaa6ab0d9c2fe83ea8f2f1a343cb47a78f4e22649cb53458a36142421f853090b3141441e47fb90b21fea96fc50526294b4e34694588f2f11542828796a56f2084449528f8a364d5241ec16902f9201e28992b68f2f1c7409a92d28f27144c96f883d107220fc43e88810f2650c2237c51326890e8622b8073096e0bc494784850902058c3ca879710d220fc403888107421ba41b3867708dd030606080c500454e2625b8505271150c625b82f100e616b4a1854598a0a4fc2294c5130a515136257944ca8af1c1c9bd53bda626056a446c14b27791e76446879d03054a3e22b84b705e216b494786e7090621fc4408869107e201c3cb83a102b60d9c0948470a51f12dc17880730b5a058c94786e6a8ab0f0ca29c509085a0f9aa28c6c30e061414341944ca89f12a4340944d8dc621e4445c88d11161c72a25c8790dbd512622381b2a88f0b0417e54458a32052c0c554438a0604c498a48678a3e1fb43f7887d10d221ec43386e70ca21b04309874ca883104c9fe52bf838a4afaa1fc6a50df150f60949328a8771c3c386855ca87310c41f3522d89ca13dc39c480590fa2012232c45502624c5491684648feb4cec0ad46038c12180a3ccc799073e1fd4404543790824c543d2c7f50f4950d6281813102b64c4498a54338a164d72a18d40502c5180e301855ca44318ac910542f8a164dc29f2c70b27c950b638592f8a8571c2ca0a542985820c5aa13c69d0d5e4bca9c1c5170e124e0a44bc8990a2e225c3a054258a364ab2a0ac51f0c52505297cc51f25f1508e95486e6a8431c2ca0fc51f0d9a4be2a0ec4ff0e12506e0b7832725df4bbca0cc47f08fa484a9aec51b035a4d72a0bc4af0e120c9c977532d8a420e0421b932ca82b0cd43a852218a424882a09c0b10045488606c9220a8231154232540f8a420c7c06581a6a81b4f5c1a2540b825e502628186872589501e28d85330a5e11440d953818a324e02a02c4850dcd500e95787eaa80317ac9b953ff8a064eea9fec37f07454fee0948473897a11ca95dc50325754fe60e282d4a7ef1bf42ca84a0a7eb1b3437c53f3826a05f29f1c2d527c60b5a9f8c13525751d7e00288330ebd4fbe27f8169268314649a053ed8ae615729f5c14b02bd4fa60368162a7cf20dc446879d02fd4f9618f93d0a7c701140ef53e1a55e1e1a9efd23f0f29208641f88208f1b1fd43c6480b9132202a9eed1fd02cb00dc059415b82ca11fc0ad53db82524f629e8c51f27a14f6626c84cb02f94f5e0af93d5a6721fb2239c45708e54f4e22a84a9026a1a1c2818466a64f115c993529188ae4a42038c5ad096601c41bf841707454ba63f98344a413144c9b092e924114f463148750a79f21a443353cd8922127c37c53cb8a22183439853c98d9e16dc37a53c78a221cc29e2c7ed06894f0e28f86cd0e9d0f7e22b850f0d620f7a239c6a308e54d8e2559362a783144439b53bf907a20fc3f88344a77b1c1c36193aaa77704c40be52a78a324a9a9dcc0df02fd4ede95093b58dc64e4e9c9888aa54b0c840a5833f254a4b529d9d2d70fd54ec6282812f26a24ebe988815ea75b1c249d5c3272427145c9095399896e4e629bed37d0dc54b6e28b92daa71311540989388a75304e409b8022a74f1a0c9bd53a58b4e0e8a9d1c16f26a14e862878738a73f19dc399539d878613e29cdc69b0ab94aae25792050d0e4aaa9afc51309fa1c0c9af47198a021c629ccc15f251e1b8a9cbc79b02fd4e5609a85030d0e4aea9c9c88d10f14e463d1883f11251c6638186c308aa12a43408718a71f140c098814b25894e3638386830e394d5e9ab86dea427484c0c5536b8a3e4daa9c5c45527131a0423353878b4e19429c2c505096e1a0497b53838d860c8c96d538183164a941a152a3a5460d029bfc12902f9207628d935c8e33119c40e8821111a20fc43c889b11261b7c39f86390e314df62da8878a6f7144c25784fd256d1f6644687d8a6f321e437153778c5a4dca9bad2e510ed209644c8825090d4dce36886d30ab94dc628d844b097e14ba3f9c7f50fe54dbe44f880f90d2203a9b6c60d08920fb29b5c70b0e9d4da60378162a6cf1ac42878734a6cb0a041a253638262)) (q (ReplayFast.packedGroup 6 0x4abc41e5587a56211baa6cd4d907fd5616270852eab070ba49555581885e198a9f4c2f127d155fe217840aaafb0d9427c557b8d024deaabcc2f5046155de3148752aaeb0e34372557390660012ab8c4fb0a4d55be3138406aadb1a3497a556b866218cc3a955698b224cc2ab3c74f0ea64fd437e87130e2216442ba855caacb18c499852ef82e20c9c38492eeaac715fcab0c04103c5172e2df85cb0ab9557e2bd86baaabb17ac2ae555b86621d3aaacd28d02c5544605b951103a9555e05b8188aaab4b5c280871caa0705c4a815553840e4552aa8d17108c23f3aaa7c5cf0ded543630a870325ca54343a180b5063e069aaa6c1690315552e1c484a0aa9304d47f64761a5ae1d82aa3c68d026a3faaaa2c8271101550e414889caa27544c0c455418d064762a9fc5d108960ee2a9ec3c707dd54ee9148528aa734c6c2945537812202caa9ac381080d54ce903943b0e6154c641b9481a55e4b5ca4054638a1a4cac238867706ce518aa97c845100a518aa96c60d0892199aa95c4f507d954a6021858106f9549e05b818ca91b5234233552586fa15f41f6552381a203540115521816a524e21783c32925486e217921a8bcb1794415440d8c561032a8fc1e900c54bc69788526aa3b1c2ca8dc6cd0e995466290849b09261d540ca84f8aa2f17242ae549f900a2114a4f5515901e20eaa89c48307f9544626b8188aa1f0c7c3a7550da5ca202c38186150e7e12041ff550b8c6218b4959550980b208b2a83c3670cee4c72a64c4bb0a1e1834220929106de5322a82c49b081d4a7e1b7929ea6fb4df42335503864e5112a80c3c30c56101aa7fc3fb26de1cfaa7ec14b016e0574a7dd339246153e624291fea9ef127c0d154f586fe02dca799230a5874b0c23354f3900a0e8aa78c805073d4d3e1d283a308c24d3aa77c50102661a3423354b1896a19dc23b8367074a52c41cf54ed8906058aa75c4f307dd53a601e8080a9cf12ec35383752639539605183eea6171c2c98554e380aa0202a70c703299f1b0ca6754df81025376009813aa9b71aac17c86f8a9b3203c3d654d7a87613e2a6ac2e902be534e24286e2a9a3174c37b54cf8c2a1cfaa66c4f307da532e1f3804306f953261f383eb078e531e01f80b2a98b0f142ae54c3a40e0f141f354c189aa1cfaa5fc4d90e811a5e25c8696a8a312dca2854bd8e06141434092cf271151461749450a9771c0ca5cc6c30e7d52de01c8080a96b006409d54b3806e0fa2918c7ab101a48c2a58c4830dba058aa57c4bd08e61a8c094931d02ba0d9ca56c483073d52ae0088080a9531b0c3a054a78cee50f2a52c3810811528ea1d8734a9431b0c9af549f8d024d5e2d39356a93b15ec37d549b8af61842a4cc4c10a5d525e067840aa92b052c0b48188a92718ac205549189fe14a40b488352496062299dc07d2675523e39f848502b94cee26185d3267552362da88370a51522ea0885b5291320dc293481187f61934408886aa74b0dfc9d25487829e008aa42c6c329071c0c3a05481a7b21c72a3fc33527914c0e26185d326060edaa3ec88f0e3951ee35884768d7f0f0c20346b98d7e150c35c537989561a042808467258a16d42429378a59b135c1fe4127829e049a417d2cd073d1d7e3af882ea8f3140c09893bca80b4ce442284b7280a4d8aa3bc50525e94b0e961815ca8e3040c03d887aa8c751c436f5417908a505ca3183670cee11daa3ac5f7047151ce024858503c54aa6954852aa8e312041ce54638b4e1ba2a0bc805108a169c1ce84810dcd4fc6385874ca6c34abc42e534789fe51aa99ec5d307724c0e24d86faa5ef0f0c20452cb8bfa0fb2364c3cd09f114f6364853ca53f0e041d8529b82524caa931c039007a11c2921c05b094148ce1bc931c8d2f141c29745f38d2e17ca918c51528c510a61ae8428a457140c9f8521589fa4b2a741c50525352266289933c911b146494f48878a064bda442c51326051a4e2b6869290fb0a749314765896a1d9243dc521246521d6289922a90e705c4446486982e2505a42fc4fb24612176282935090b70c9c90a440d8a3a103242bc513268d21562899360909315ac1b6483f83f63a0a3a3c2032485063628c818c83cb06fc0f2452b8a2614aa145c1c305150a260e1828886d30d741b4446988aa11a21fec51507f9119e22a846688c7115423147418a2e1d020c4c5190311063e28c818e8e87145c3a1473f8a2e1cfa201c5170e8d100628a840287ff145420043fb8a2a0fea0eac51507fd06f60de81d4904f20fc41347a3907e1e8a3adc8730eb51dbe439876e905b221c41647f9910e1fe2423c88710ad1f0e43487c28f1721a43c5482990fa20a2422c87d10f51f4e43e87d29057226441547d791321f5a3f3c7e710bd20ce3f3885490331f9c40c48018fce200240bc833102d1e0641987808ee320cc3b846c990ba1b223f1c85d0fc51f5642e87d4906322144184757910a1d5a421c88510b51f7e44287de8ef722143bd46c990ea1b2229ec8470a7920c6421853c905f212429e482d908a14f226dc83109b520ae41784da890f20b424348299052121a413c82b090d1d864138486800b1d84002475b8eb60012a37c6c327571c240b893aaa8db162c0f3c1bf03cd14962898524831714640c5546b8962149e2898526a8d3006414853278976143499347458a2e) (q (ReplayFast.packedGroup 6 0x203c3d585192ce559de25c8a292c5259dc9478c0aacef1a5c2089677243a300ab3bc4b70b4e01bc0b183a5a7be0e92b3ac4692ce21a5c0d881af05ea0b7c55f8b49145258a40af81690f1e492c0c480b7085a3012b39c0b706fe20a426783fc82bf12dc0af567188d259be25c85070a6559b626a83faacd715ec35b56698972141c806d31d201a4ca2b33c34d0a65599617a8c088ce30a3c33986710e9d417e2868476a01b011c09d4eeb9dd64034ab1905eac9f06acb275663889e17441dc45a183d616829bac6e326ea1cfab30c6290ea61d4424786d309c611c499485812661593eb2780c0acbf1c2c27c565dacb6114a0a8d20d02a206a443d84f5070e10220a8c49d02a210241e48022acb712ec94856598a921752b27c32f0196586c0d2964f09221394b2bc03f008611c2b2ac5a723e10306b1c80c0aca715cc117526b847217ec935565183d2099a060c0c10beb58e40d381a502a217d2b27d6392c36032c0a881a5021e05d403d8022ac9b4dcc3a940c78186031c011561f80f601dc0114469ac3e0bd423482fb1819592e99896498e9e4dde9bb875088d35924234961f05ea303ab24d6492c3e0bd416f937902622afab24c2f52c3e301ab23c4b10a5159160d5961aabf313cc1f3446988d2587c17a8c092c3e0bec17a95f91819590e1f384f3279558de41c9346abf30bd4b0f8c070962587cafc82f505be13ecb1b8677157e04c4b218b4908de20dc41c85b526725014a08815b0b460e641b3806518060ed47ce834d03563f3c3998a2901d60f747705643829656d2064c38701921022b20c249211958de42f81312c3e588e17a8abeac3f58dcb1184b72c3e1a1c27d813308ce16d443c88230ed25352af9c07d2be558fe8218f91053e402ab1ec34d2331587eb0f8ad4ac7751641865637ac3e58dab1cc173029e068ab1bc2fb15b5523627d948c824f05cc0935623ac3e11a456b5217990e485c0a5812f2c4558d60a595c0898b17ac262559d814e5672b19c50327a6208c3d293a316a958c6123824d1f9558be2d880752c571dc4429561fac3e57e41a6960eac4f20dc23753af825e13fc9d7562582e613e29d7d3af2745587eafc95daac0f12dca6a55db825e3fb2234d5f905f60bd416f9607069a0d2c0d796252c4e11a4b0f962f2c562d6c5b284b7025e1a1c28195daac5f1ae40978b5b0d0e3faab0fd6252c3e58acb174d358c6634d2b17c169096e052c09793b128123232b0fd625096e052c097815f0f1e1e4492585b527a6323ca818c50aa8312a49ca4469ac4e0b7c17a82fb2c0e58940d79541152e146456a8adf09521a1c099961f0d8611a4b16d21d15a15506b1382df05ea0becb03834d06965894b1586b92a822b72afbc1332bed589e17a9627157d54fe25f953e88c713cc3a8438d871a118ab13c2f52c0e06bcb149627180d58ae285955eac53052c5a456278262140c16f82f505f6581cb1284b7035e057c3c7879124964abc5a482f52bf2581c0d88169031205ec51480e11f9d589660681af15b6574c645850326c61e4495793a318ad588e28192c4aabf4dac38586d10e6a557c39b548782a2521ab10c0cb034958062849600ac2310ec29a5607ac222b54afc960702663e72b0fc14b152d58763618adeac370cbc06581a6ac2f585c2999619891e12449995545aa8a1b9ab08d6112c0d585e27284e3066653dcb0ac3330e9d584e28b851514f55846afc960f825e3e72adcc5fd2b715836314865eab9b1424ae6560785ea2afcb0395f92c1704c47ce56098b4e41aab03c2f5180d58160b49444ac0721143735601888e14d2affc7070e3d57f625f844b0a6d57ee1988752abf30bd409f55f78a024b12a7ec37f29f94b3e9678466abeb08e412e87130ea957b6af68f3104824432af9c5d1089e0ed2af8c4910a654ed634193b4abdf1a0c3408c30a117422caf895ef220557c611d82471e2557be1208f24a1174264845823d1df157b611d82471e3957ae08e8152abd30114af3c58303c555d600480190281485e6438687181111a622a84691036208c2da88250ed221e40b083910dc911e60a59217288911a622a847908d2579c0b0878f0ed220944419574abcf0e3c1cc882510ee1b92a7ec06f29f916562ca8593094157962588d48ab3315d4acc55e3a3b2466415090ceabc315fc0f155dfa56e4a82aeec6871471576e361937cabb34c6c29355d78d86325aaeac4b7108a4ce4373848502bd574e0a58b60aba310e429a55cf816e3e02ae6c4450a69572e25f8532ab9330343408c0ea76b4ed49c655c782de14140bf55c5884a51aaae1c4af2a7520f627f883cab1313fcac48854ab8304bc44c55bf8d5e1ccaadec16f02fd5336a17850b088a1834a6692e0ab77183490d55b98c26197a9d6c6c3029605a49d655b78f461f720a2c5110c1a0f9a09fc145001604faadac131113156ce06c9222ab6301b49de55af8d021b8aad6c4c30b9a0ec21b8c3710c160f9aad5c2f70ded56a6340871cab4f112408855a5a8ee568e96b87a8a5c7002404052c3829605a425581310a064b0c233881b1046492c3d292e303115686415879aab3f04bc1748898ab3b0294002c36910020012acdc041016556662b98732ab2f036420755958e061e5aac9c5f124dd561e09885032b0d564696f958fa45211baac6c1312b17140c2379589906e) (ReplayFast.packedGroup 6 0x438c11c96b38012006409e56b1800e004c09e54018ce243de38593c0a1c743dc87151238da607b431696a883071c2c3388f4926d61d44a0081830e661abcaaf862d242e25144a4937283073d24338936b0da61c2c3a893c903065ab4b5741838ce23d24b56912326d61c2c3a894010bd6060c33896b10da61b44b59891b09895ace0fb81fd21315ac62a2891d1292557c0fb81fd060e4212891c67122b619c4385936b0ea217ac0c190c90ce208ec1239123250e3d3ab57c65525115ab617a8350aabf07242fb955f04715aae4e685a713555aa600a801726e5060e2bf818303bd5a8e01d96878afe077a87bc30721ed557e00e9372a80319c48e05217860e449a7a4c67126d61254247870b0ea24f2428f85112abe1cdc35685eb242e5a1ca008f4929130d5484581ab23fa05dc93d4f49a6d61c2c3a886712d461444a448f49224e500638587510ce21cdc2f581c904720074a0056a38a2225244a29400ad2310b429751bf8b060772861d0c71e9a091c8ac4f49860e3d241228241237e485c861568d88d20c02a00c67126d6123c38587512792557c39b86ad28015226338936b092a123c38593c90a3e14447e8955ea81313fc3d352b195da02a452d52ab8bee4a1290bc5eb0afe060c0f14f41a16a46ccab18f409e6b08ec11f823d214e463cab18f348f3b47f4a634671862a19c43ce834d2562485c923d14722aa0a7414d829923163f3caf490a48d5b143c35692472639485e958879d062a1c2c3a8936b27924aaca04827b2912324c4af896315ae291c31681ab2d1a2d741749216a91306bc0d88a05116222bc4f68a4b05d212dc09793eb0c5a1e44b4685b527a62912a04c70b0ea25a443ce92ab25624f24a338c99192206bc0d88b5f14920ba425b812f27d64d460548791255e05e2915c16f24554aae9a884af25561c2c3a894092d2213fc054862918aa05bc319817f18fe4abc20d9488a8131c2c3a894092d2318a456c5409895e4ac49b586d10e161d44a048a49116228f445792f302de59d4b19d39514895026958879d062a4dac368870b0ea206aca0496912d5258cc9d7c4af275d50263858c552d462d54b3a82e9025e052ca048c50ad5312bc9d788fead2312bc47e93af85d2052c9d7563396be187cb19968d16b54d46955870b0ea24f24b4852aba5621c2c3a893c925562b6c62b84ff0c66320425893a308324abca4452aba5620c549b586c10e161d449a888d711aa18b4b4682e925562b529a8c4af0f3a13fc2948837255e4d440b4816f16aa09ec0d58a3ca6a34d4495856a7838a072484952b18f3a0c54385875126d64f24606892f12562afc5ff816f28ce302c31696a704f628a40d8968d096e302460384ff02624ac429456a7862a4dac38587510ce2125428f8bff228e45ac183910f0a225a82b52c1311f9d5a8e4a2894925e5436e84890db047e428ab4ecf0121b6092c851479d8f3a0c549e4830106ad5a668528f0304964372b45c30720591e763ce9694ac37447c14c90928f3b586cb45936b091e509418a84950e161d4428f835708d2143cb4c96a12d3a314c25b879cad4317ec2fb969fa41e13e2b4ed12b060e443cb4dd0930542092489c872b226d5a66287848f038a59f40f185410a8a5a323cec94512922b34097968d1f3a1504437879ca25744acb4bd16b047608fc11e90d523ba558c7ad5695a3fe0d5ab46c50f0e164dcc356968d0e611e7627f903f0a52405441b829f048e1e72b49c20320ed508e25785a9284614a2b47d58f2745586e9e4870b0ea24dac24f968b2d1e315c0d3825d0c52586c64c8a4b04f640d4183901cad1f4f2418a936b091e5094b478c92ad2318a464c568f86ae0b7c6068adb18ae574c8575191a28e42c412491a2a15f12c49d75087a10e42bc8a1823b215942be11f82432129421e88a90ff0492421a7e8d1fd2cae02ca7d1cfd1232242bc1548fa2a3230a9c1528fd89fa346447e882ab214d5a36247900d263a15f4b43568b862a19c48245689a4f602ccb0d8176ad0f007c0109372ad0b15fc0ee4183801a003c9b9417982f213340c15683895e14a2b3ac50f0c121ab439856658252596ab11c48f261953e63a887530da64cc294fc31f2cc147fe8ff9622a5230ccc06051ff85ea4a4451496752cca11a417d82f505be30348ff8411084a108420d8c0b18064a7c60251ff88de20e499c8805108a13fc258850d23fe53e4094815f02b6121403786e318065a0633b9326a3ff12c41b3836f180601bca5691fea9f312c42388477097619dc60186e300de53e2b3fc04508ed59f6022804908e1593e2a3800d0ab204ec35b9328a52359f4948846905ea24bc4958b490666593ab3ed6752cca12c4948846905f60bd416f8c0d16922afc608846f0d8620e442286e30cee5914248814725362262b3dc4410c1a199a948c1852cea599423482f505be58a4b3d9291180559ee17a8abf08d20bd4b3a9665030a58a4b3d84af05be13fc0b4889908de04a441a88371072492c95793390312058c05a806500de28a4b3e9321022159f628684af08221124a0b8c0aa6b345e40858f32a52312ec948812911322afa954c4af083e4aa49ac567b85f60bd460656798b721894332567789fa149a94fc5d109764a7ab3ac2fb05ea30342348507097259d4094847106ce59c40d881af05ea0b7cb3b56738f5a)))) (q (q (ReplayFast.packedGroup 6 0x5d7e13b8344aebb0c9495384d925b54b6617792d8a7031b0c192834327021fa426c8896aeb70c94bacd4a909b25112babc4b705de1b9abaac5b90b8a4cc260ecc1d0d061a0460b4c1d983a1a1c67e5753847215040f150f986c611642504e89a1f216b474450dba1b65d46ba88249047644d2ba8d18504864432896cf3108c23b4a883d107049608f48965107a2de0914883574f8a8215242ed551f870a547aba6d68503ba160c398574b9dba3b3c1248ed29f87455c8b084611f8545962309164ae6f0c84b9b48e391c62394011574991ae235401146e18dc211f437457478c5654d2169c2dd05a619bc14a48fd91fa23fc0115745a84a5d0e247930aabe306940d384e52be1529621b94a4ae831b0c384861529fd5cfe385874f2c92123c356573d834e069424884e50a615cee1918adeae7310ec298848d0922102427a81a0ae6f0c8c5b255f78d1a57daafac09b2be94fa625b93e8ae4b1a3490a56a985525aa2af2c4b72bc9536e25e94daa58305a496056af862a5c92b48c5912d5d5456284969087930f24a8a573589824fd2a77c4ab29dd212601888488e33145c38c548b894a13eca4556fb89725beab0bc1af2c2d57a616895e8ae67142ca4c57318e120c8ca5457198c2a59b43a1558b826a562a3d7c30d0fba1f643d7889b2e315cbe983818cae5b149420f883b279e194ab95c6d30da24cc49798750ae53104c9dbc37f07f54b4e36193b68f2f4b4c26c8796ae4f0cc40c157258d4a1cca8d6c4b1095626fa49fd1ad053a474a49ad725126a1a0449f57258d0e1a0c4e2572388920fa2967c68d259d5766aec8892a8a70d841b29452ae4312e4283931cae3f0d941b1843b019e1022b8ec36106c615342a284bf089a0ec41d9807d0bad5c6e34091f2ad5713042848532a3cb0cc41ab51e3a56e1c6a7d6c71509f13a7e8f191730c7a4792746cfa31fc60a647d64e7bad56272241fce7b1d3e20fc84082071d195c660b89717864e1d04242818aae2b003c00e80b32e2711240a25711ae1e446c1249100ae1f08ec1219150aa4f0c9ca93570d882205161b0836502895c2e21e9704ae130d841b285110c1a0fbab83cf231e8608fc788570586ca0d8cab74e9f9cf63a7c84f81f521d556b61b083632b594f9e27d93e72ae15c0e0b78886ae0312f423856ffa68e48a49d156fd85de057aac1c6c32b055bee2838470abd757ac08e80070275545e2de9516910f12ac44356f989825bde36695668e4709ecb7a471b8e36132c39156f58bfe193ab79c4cb09b24d02b78c37d07cd5bbe31286210ab95bb613082308e8f06fc3a356eb821202cab74c1c90472154c01156d580825a1a6d4cda71b5a08ec6d456d38af201040ef4db19b4e36c41248dac9bcb0ce4b698de48f671ecc0de4de586725b5471a4d8b9c02362c11e8de4adbb05c4a224db58af208a46b7c03b03bd088e11196dc9ad716740f64d699ade35a46da820b1ad535a610882051ad135be6f58dbd040e35bab73c59703d95b9602c805504d55b8e0b79384adab5b5428f85212dc32d5cb6fcc6b064e312ab6ec5972db701640f656d9900a4ff2a1fc2f7287d5b5629096d52daf0c941918b54adab147c2908c5b06422d92b69c51f0a420cdaa0dc5050e0e506ab68c04f2d815b3e32096cd8b1216c2b65c0532d815b2602981e4ad8f014c0f356c58f760792b61c5910a3a147c2f586550c695b062c781e6ad7f024406d546d80a651b2b5ec16909fe05eab5dc41b084a2fb2ab8c4a52ae15ae69f3946aad6f20cc3e056b580aa036ab54c2a521994966018836924b202b2b49c07510021dca0cfc32f033d58861bf841307f9067e0d59620832f067c0cb8356ad130a9414d9094acef12f428786a32639557e28683c3085e182ca97c37907cd5456069922ea9af1444a6b5489875e15dc01e837ca80315cc2bd86f4a6eb12b42098526a1ef12b4b3b50998966169ca97447b8832185423d873f08fa1204293951507f511ee44f88a1101e4c6c1fd847b0a4d41b627f92eb0a5141a67929099049a457281dd06d2076191c8344f4991da169c4704f37820e04341f446718d864dd20c1c67121ee14440c1498988d20d420c1c70b1e9226249b585450ea2557c38586711e92262439a800f0a8a060c0f182c706a1060e385851f1e9226241b2936b092a13e40078021003a127c0c19689016606ac0bb41838ce23d244c4936b0042060c36882951e6d4dde9e7883a9e933d240e48671038a007c9b584950e16147c28894890e6d448e38592e0a227003400d80b29e9307240e2800d0036072c0c1867101663cda4c4c6710e163d244c450f9961216a455a4e89956e169c55a4e7d9772169c5d84e7b9cfa08240fe82151cf539f673e820f03ee3a22871d0e322c539f6b498e7ca1c7433c1238f549e9f43247a7824722b53d26288860f0e6d3cde854911304823cda4c6c2dd02420a524c4d36b0e164dda262c57f0e65060e9b5870b0ea250047a481830c1e448a0c1d3c90e161d449b586d328023d24b5790e3030619c436890f92d5226244c5898d09895aa67a490e31781262631486d30da216a44c4898709893d2633896ad1e91438e3858751280217ac0c18f490ce24dac36996b52d52557c87196ad03d95ad63858751280217ac0c186711e924d9c14b828526d61b4c357857f05b60b548ff96b103da) (ReplayFast.packedGroup 6 0x2cacada92132c022b5a909d213159a12ccb6e924b106a14ac20f8ad8b0cb107c2954b2b85de2caac21c58506f92cae990881d2b6a12cc28c984330ca2cacbe195d702965d6c26888770f1e134c26c97572a871edca5483912a856196c21980115bd498693081e4b0c71f9c3e05843a642414c38586d730860bfac30c2471ddd617e0949314ac07580c19f5539aa721fc2b01d2a72c061fb2be8c04503b5484e1908acc89a30bbc0a584b30a321b0cbad8325242621dc3c7944509a21b9c3db97d10f55617663c93831899616e1928adeb0b361344205857a6fe4ca2c2ac27922c5614e3f592af27b161469028ad4b09b1fcc1bb5737864a5cda40ec50b103956d6177814b2b6a4c84285923d309a2b440b492a6b09f1ac493f584da642142c91e831f064a31e4c25d2ad091e4daac24c67724fd611e0fd96d0ab6b56d4be058458a064d8c0989312ab6b610417792a52b6a0bbc0a598452b822b32c22cac11a964fbaadac2ef254a4c84ada8855240a2b9c3589326ab6b0bbc257883926724fac094932107be0bbc0a58acd2b6a31429d0c6b12741610e9e582c325c1610617792a5189960fe38593ca881b033c206583d89c61d3aaaac7072aa960ee09492dea7bf4f7c9955839906e4abc41e405d80ba07b2c1bc57d0af64c729efc129107905860b093df27f960b601f813ca6436054634982d02d24e14c0a8c612cde4c82c1ac57d0c214be627192f8a6434c84c0a8c62b0634e4438f5321b05a05a40a5846f106a492c0c480b51072201441b92af09fe12dcc0a9321306260cc63252f788624bdac19c113021e1044218844300ca317c9d28c5cb06360b40b484ff08de20dc9579321029620d49258189016a60be2248112b05b6054567582bab1e571a699c5490c213486690841f08263312690ccb5083232ea68acd15083e104c6994d159a42106468a46df908a1b7ac14c0c7021d609e2aa8610b04b17f4b8382450496440290cc14b24320622c11c68128ad5f2628097c8b04301ec087534189fa4d02a2cd459061d607e02a8022ab5f12a4ad7581d8682500c0bf41bd805206f2c0dd2a32e616056bdb9814aa4b54941f45819899205fac0bc447249d20c6418886c85130a2464a581585123162c09c2850619604692680f8b01f140434092f4b01b11241f54289afce1ecc17792a505114b56359885986f211da08cc11902364b523d9c2ef254a2b32144d05d052e0ce436b82ef096e414c42c830305860abc15f812d025607bc83a9049202a0a2433f87b2b01704a4aea58098fe60d02c03c28106816016138827704f22882a93c1712a4d600e957963b815205fa983c7eb06ef09e41a2404b86ee498cb2b967d00951d9e983818a88731d9c313843909c2138c203849b0e994b56b1d92d490b34fac9888858b00312bc19286c302965d6cb7984cd906a133490957ff895e5fba9c5c50127155ff620a8650aa8b12cc2d3837f08aa5512bfdc50125e95fe61778478ae5f0a0405b972eafef10b429857f5844a4942b27c01f2c9d5fce1bc9720a9e353c441c44cd899a14a2bf8c70126f55fbe27e8528a9a711fca6957e1afc24f1614093c4afdb2254a3b57eb85de4faab01c4852c055f9e19c97e6afd30c8462c528188e24a0499457e786324172bf2d39102fd5f8e9e78890afc3169c25988450dd212049ad57df84fe0d12af7d3cf0f41352e1908bfe987b352caf78c3cafbb17f4331433d84e20cf26a5c2972bde1a1c6a557db8d5e1a742ae57d9a5721752bebc75d0ef1216e361885aa4ff12e493f57d5897e0e0421983b2afa7287c3408a24afa30e4441457cf85d23002be6c78501f1574617f9052aa0f1ddc3b646e9908a2014374950707390c4e17784b70d860c9418947678c4e10e4ae887670a5d5f2e2d38ce8af9304cc96757c78476433abe2c5730ba95f0e1928c96af835edc629459f8e8e013c2cf57bf8642314abdec27106895d6692592e52eb15eeea378d06af73151c2ac86b6af6f0bbc95257b5a166463414f8fdcaf6715142ab86b6af6316741184fad8aae154c1b28facaf5f151c2a785d4af5b15142a685d4af5716542ea57a98a8e153c0e381c50baa08b29bec4a926f95e9e2d48275230152fe1748c0e86271b8c43b924b25ca52fca2241c18382070c18957a5808a57824c6c98d05a95e8e2a085430e295e862fd84f8af3f17c411c579d98a60c9c64b579b846608ac2cb920aaf330a1418857978c6e16a473e538b89524e2abcac66d0e290e161c28079076d413e5278327147939de73b904eaf2715042a886b49cef3e5c0ac8e76af23052caab578f84f6291a245c48b09f1535628f85fb012a13e438982389a3f12a42598d1e8fa71a0ca6a42ad8fa60ab2bc6c2df06a15e2e3858736af131b0cbb15787a37a0d3483a5785813609babc1c48f2aed5426a848232af0334c4a818cbea53f4a7cb6e577f98ee01bc526577d989a01bc51e577ba44e4bd2bbcc6b91fc55dde11d9014aeeb5cacabb57738fae0c3aa84d50901015d1e1989576869f0bd41a74435886a5d1abb8c33106a15dbe3618c9ca9ab12bc2948839108a4ce4a6a576d819a0692bb5c189016a103abb4c5830d6d52169729484aecf160c39c576585d2302a9c9d3930dc15d8e0a593aaae6f0c8462d56d7adae5cdc5bb57618e021d5296cc32525b25d6e92592e52eb5)) (q (ReplayFast.packedGroup 6 0x12d49b459118666060ab45c1730341100621d8400a0934184b459048b21f0d1c17f590d88c21a4e3348692b217642c152829f2325642e7f282991fb564260fa820721d9641e7ce829f2091641675b8399239147d6320864723e9640e08f8176b2035c744b158ff89b21c7ac7ed2af106e51aac1cc4af307148f60d6923ca56b4ad493f58fba4524b7ac7cc45d08ae050abcbc32f06ad39f6bcb8e7d0b5a3082c7bd1810dba462ac7ad8f5230218fc8bc58f58c8619048f358f38cde0a3a9cdc50f2cea4e6c39858f1809a009c06f8074b1df15842c5839b0c8a16c2c69c56531a61d1a9e9d3a924fd432e9e9813510461e940bc5069a0d2432ac76c47f09060e8abc2d785047163ae25a848302ae0e8a025c4bb009563a62fc8238b1cf465c8668299235d225e381832502d21d9c1a08485112d639619287030e864844a2258e38a0a4abc96b92df30924bd2c70c79b11124b7ca3b984982526122c6fc6bd2e021ada0c3c2b531a20a4400c975280a34b9441588250e82061c02880bcb1bb016410d80849dc740147719010a173425c85c81fd20f14b3e7d282a3217d41a69679069048e3d42967c24d04923c92865d0cb259e41a2771c24b1dc5636e8098f8508c2403ac6cc70b2611635e19c82ef24056356b77865eaadf04bc44655139016492ca8954c18a1e1c2c3985001a00246f415290dea95f047c09d536f884255ba0eac3ff03aa1204a60440388de21043f98837255e20d43eb84ff0e120c8c0b7830f068208f40bf4401819a52bc0d684e109ca102424e81a0831f18acc46418d831e0634241848509ae1364200936f0805634e3dc87f906d1634600580090472154414858cf87320da2c66c281277e5712acfc14b2b3d632e27f8528b19304a4c37c15929615dae098888c8b8f051c24e976a8b77171c2dd9330a83305c438494190a555446405924b30dd4b3605b924b10164b3418f87530c265442c63c83725ae5a3627e9880a4671a9c25e9232aa3f5a3417f407980f2547ab9cc2e325495b5eb9b96d6a95f06b4b9c53d186624f4268fc4af1a3d518e2599462a93f143ca57534f896a4d3aa0bc4b3282d3f4622b8fd0894f129ca4f5247852e491ab39c4172ce510a60158428b06b60d41f458c58d9a5d1ac61c33127a218a4abb87130cc6182c9b95505aa0a1d4ac60c66507ae197ac5fc48108055dee27e977b2fdd62f63519326b17713f4c42571782e24b9492587092e2d62e61928c8eb013602442058b78b760e0c1d858b58c16199ac59c1532a9562c69e48c8a9117222c3f54897912e1fa2c57c613311962b62c186bca59f092c77c4be389fa12949674a1f943e01bc5f158ab808a078ac54c5f10c212166af3885903c5629e36086f8b14b0d941b083ee9eef1c0c38f4ecb9d9603ac7bb58a38492433a5f3ca2300de2f9ac50c45d08b60a42c4fc63331195c66418868e8e8b1d142409718af77185430b89650ebd56d6bdd95b519d55eee20f97bab13b13f427d8d52b13712f499558998b020f9a966c80b249602dc0c7818d09064b32c4bc14b031d625617b8350aeb31fb41bb44cdade6052c25786c32eb21332c49c2ef068902861e380a0aafb1164abe557f8c4e55fac48d89114c2109467558918842107c532588f8c1a11041f3588d819e622e21898898786102ac43c70709fa5fbcc42d2270e3d620e22e845b05296206383987f8bfe1c7ac3ec5ff23a961ee212841b18fd61e61e1842f07d955fe1e1957ea73b14749ce587786f611c2c3ad1ff06a1602e25785a730ca107c41c980b282d61ce1ee83d5080d5a4eb498368b0e31fe4427586f816e5442c29c2f128454d5e0379356aa23544424183fea597028c96546538bfe09ec329556f80de03e2a89c0b72a2553c61e1842f2add4db6288936ca6eb104ca789374b07313fcc1c8526ab6b107cada58338b4e5cb2b5ec4ff2a765af2bddc41919d15b7e30a8af4a84f1c2cc1f94270e992076b00881caa8704c42335321814605e240ed32102962074bdd93212a862074b6f93eea817052ca055321903a318c40e95432642614ab95c13110794c8640e8c63103a4c84aa184b7029605a427f846f27de20d441b8839063e492c9578805129a252c0c4972b016a05fc63280a33065502e174940ab0db003400f813aa0df404c124906eae571c2cb3a972ab0d74ca4247874eb0a711bc41b92af107a04c463057bbaf7632aaa61c511088601f4993836f0d360ed42df94c30b955caeb95874eaeb70dec23b560387860322adac41319e5550e40e8ace975f0ba41788baea5534b6c595d853067d207617793212eb64aa459581692b6a12ccb9b881d0b4e580a40ed737103a61ac0b484b32a8611e40978c42b0d75cdc40e81690966550c23c81290262613c6a8586984f240fabadc2ef25522cacada973727de550c64b52a9ab6a0e2c99086d70e165d6c31b85a72552142c83597bfa5725f149058730a5530bbcada975b0b4e2cac0b484b32c0656d4595975b25525efa98fc4c907f54aa62d38169096613fc42a841f255220d441b8839090a120492592af100a06241d180b500ca4c7abadc2ef26425d6c40e9868aeb75f04bad82ef30d34a9462a575b96564c84177885510821fcc9f2833eaa87052c25985190d860c94bad84d110ee1e3c26984d92a861b9ac33d5d50fd9484e13c83409657) (q (ReplayFast.packedGroup 6 0x1304053815b0f2203cccc38c9c814f12ac56c813105be5cd464e80f30f22029c0ae40f395b212ac0988503255e16d496b817928223ddc0519354814f05340a484850e0602d456c89690f0e226ca41873f067603cc05380a501b231fc30c97ba877303e420880d719122b64098850318aa4c54a1a92af05de20dc64c973308de324207cca4932e6035c644887519220ee41e08c6515b204c405a8ad904ee02a407c93e102f10f0633b81af0782326c2859985257a124464c868718160c5439a84f7065e068a1e0c6812d5632621dcc8751922035c6448677149201bc0368c73179612fc1dc8c6508d2661464d868129a232621dcca4900ce01bc43a8c9101ae32242558ad90262140c33b896912ca0f041dc8791255e16d4ab994110ada4f4a1e0ca4900de31cc033806b00ca21d464880d7191212ac56c81310a0665cc05a896912ca120c0a4815732ce204c411941106ce15b4bea8c7f07fa0f04002596794921fcc3d299672ae705e456c43b980da2f2c0378c7300ca2b6409896fd26c6326416f85d324fa126c21f83b890eb035c64484ab15b204c4cb980b5149225a44b29571291621042b6878d015221d29e9d59d02d605f243ac0f510ea01ac037806702d605b400240d7b2e602d406b80d927a54efe21093bea7a73244258867715b229244b4896518fe61ec9a3883510722104405880526721e349e98129264e1434639806f2c420dfc9fe936f01ea056c0ae94b107820ffc10985630b1216bc0538149029a55ca9e9cad930f64d1c41c9339100a12c4949c677264e1434c4d8c73193201bca5840d78cee49fc094972106ce141c25c99731492259c4b5932718e601bccc1879f25264ce463f815b01a6035c21693d30a62302c0d782e318c9660e33b9983149166160d79424b2fb04dca9159738cee65cccb7997c8f331e640ad596f94925c841b384b933064a4ccb7598395b249fc0949978a5271e7c402932718e612d40378417252565f6cb9850932e63224cbe8c650cee2924cc28c99098212ac56c852f0822660c16f82eb0dee2f2c2d185d318e601bc2168c7f27fa200c9579989a8863152cc1d98315b1568628b850308aa05bca2187092b41661e56c86cd0dea3154a1a806f00da31cc2e98bcab30b65cc644997d18ca2b6452482ef33073154a1a998180de65fe90e8c72b2fb19dc0d7997d2476326434086871936302ca12831509221cd427b81a0b2fb06bc33b84e50a16068464d868d0d02302c64c82f7279965ce5248c9132e665f46448c5515b250de09884ff096250dc293597d99222924cb98ad909fe12c429388392672201441b92af0cee3154286932718e601bca588c993136527c09492df193552c6a58812902b6057436e98eab2f74ea49945979815205e2cbbc79b255e4b9441b874108fa14a2cbac0a901ed65cecb9842118e5607613b981cb2e34e440c05969b2e265a2c1cc129307165ce911987ab2e32b640b78c54a77f4c9c63942ed90aa0bb49df540fa81e41b2cb7d51518fd4b2e965871eb2db1424297433da55e1fac19e550baa165472cb5c4ff2c7565a6b1d8a48b2cf03ac1a2538182960bbc9c059658a0634ccbb5596389ea1394221837301620fa2bc6c169288a4fac18f978c8773130c1dc583d8d9a60f491d58cf8aca633acb0c1e72d6e16ba90cc169016e4862cafc50d06de0f9a207c33501b21d5427984f7081e12740d447f58fea14a2caec68705d24df2b4fc5fb0be25a7acadc3150d621a5cb9083d70e656566352995785f2553a975d2eb08dd65563419606b2a74c9c2295951825249faca7c32118ad601614c91a0abbb6014aee8be104f62872aeec27304ea299249ac935329d42168428ba70d1a2e6a842c6830d0e2e72699c32118a92fee3468bfa99f709148424c1d8a7e34ca60dd793293529f653e95dd148915be60e8d0f19f61a3460d41bd8ade06f2ca7c9c3127a1a344f155dd8d025772ca6c31b2361164e19281690e064b6c24292a6890f1e9424343a78b2616541d3837d097a177295bc68128ee4adc9c5594b80160a52adfd1d90dba474283dc20b03fe41eaa2dd45b1fb942a6adf829d054e42a2adfd0b305424632a2dd45b235d182630495bea7e7140c9f95949883a5442ca3c4b3082e201499c93fd0db64da2bfbc5092fed64be282987ead5f130417b850b062a5abc352992f3279651696b9880b28704bcac85539835e4af2a50c5052add4b0625794a09d0754e41a0483185c620c434841198e0e0c840b892c11d0614143d7971702320a8c145866911121f447bb86ff0ad21a42ca0c0d9327f10b4c4442e185c25f7ac9ec7350dee1be42c9943ab2771b0c17792dab273475486799378486449aa0cd41931335c5c41a54cd888a183428587370e6653342799898b26b0bbc9c15933a5ae3ddac98c60b0ab94dd6256837f26e964be354992d8ae61bda9a1c1a3268606a2c95c6cd0ea529b61f18476943f287c039806d14d964a62bb837cb24f18ecc92c3f7084d648e248805eb2430a7c151901280c3405481682411ddd017e03081ed00be1282c8fc2432059647612390149dc740fc77782471dc5465e8cb8fa7219a0a8c8545197a32e3f4c1508feaa32f0aac14f919680ff0044004807eb23700dc1d6428b8cd20a2ac8cc00903bd645e27b81a8b22b0c94446444d889a644e25f852ea6d3) (ReplayFast.packedGroup 6 0x498c087405180a20014062c4470d2d0146286805080e3141409787d280a332442588ad9193614144b4896500e20ef41e18c7f00a2302c09780c5106a20dc41c880b255e4b5c402885d02f24f640b5816d274e326425e871d0e3e19dc345867d264e4c74639836708260dfcb949375073a178c03480270b121d7a062c46f15b102eeac7883c80a301c46488ad9193612c4bf7883725ae4abc41a880b078631fc1e384f5077a1414002896712d601445af879918ca02ec64c82ef25d60c7c062965b18e6588405a81a9092261dca4340c582724ea4a4380c5035102ee1e18c7f078e00144b3896b097a1aac1c3931d264e4ea41b383d3079631cc062937500ca0442028cad9193612c4bf78837255e0f0c63f84f3077a14140b48051193202e69bf838680a32b649f7831f029612c4a4880b901765fbc41c9339108a20dc95788351016144c282800501ba25a44b28813149204a4095812d2cb61d5c3ad8c730f8a1df41bf97290c261d4464e976f30021c0c02882831bf929269498ad890272b64a1882f118e6599444c4071993601c456c8c9109625fbc41b92af0a0a259c4b5881316be20f49f78129063e0e1c64c8a49265211dc247837918aa21a464e87532aca1d3a524cad909625fbc41b92d71491204e56c8c9109625fbc41b92d71026292633b947718a9204e62a8ad9192212c4bf78837255e4b5c3cc8c6525be100c0948c9d070e4ca464c848f09220bbc975831f0e9e1fd627b93428f332b6428280050356315438395c70e3e120e125903e878312f435582f727e903ce094838680e3326c56c8c0b19221414038841101e50dbea8b82fc80e32b64605812f192212c428297ef106e4abc96b817927b24b2a002c0710822001456c836f10f2220496b931b08de32442418c9b0a0a1c7426c88870781120e56c836f11024c6c2378c9110f216d40388411000a5ccc64c84b707460f0634b8c888747140caa1436f80e210440028ad906de302c1d18c910f3231941e08c890a0604c42559543110e208c40f84d90ed2223c1dc871d19325ccc64d43c186de302c1d18c9100e2104434b43b985de534cb7e43a380e2001456c8a4909fe12c4210846f18e620dc95785b52a8632249df965b27b60f021c0c81f09b251f21b7c07108222b64524812f074631941dc817901da0dbc99c883908de120c648436f95b204bc0388411000a2924b03815b19320b9c5e58799192212c4210987b291a31cc1c08c890986174c1b783b08f3301c420884838a121fd21dccad9025e01c4208800514921e7c9579339106e581c2378c9919220ee434b8b5f258632221d1c12f05c60e8c0bc879f255e4ce43f5815b01e20d121d1c0ef01da0d140bdd3d502b501c62418c6502f6001456c8a49243a31cc25a806f1026322425c951518fe0dfc3cc8c9905de4864605807126d2056c09496fb06ce0e7c91f887f29a501c6639837f149201bc25a817b0f2a48fc1cf83a300e20d9c2d18bcb2df65c84164813905a2542290cc2ef00de04bc9a8815a8f3305ec90e8c731026322425c951518fe0dfc524806f096a142456c92190f32302c097815b0f221e54957923f073e0d9cb3b8c9b25274b7c62a4799896a1aac1c3931d02520d9c3cc5219902632240bd848318ca0b8c60586ab32dd21d609c997c902705ec90e8c73096a001456c85032a86208c3d29988890705ec56c8a4918aa05bc2848483102631fc90e87f518e601bc43a81af0a5a2d7c0a595572ce653d490c86c10b461b6c16f86fd193121d656c816f000a59bc4438c889027142421687f5800a292456c86970a6a32240d792c316bd14de319846388c65412241c4b532fd029605287570fee0db21e0c0050d561ac464c937b19350e1e355989a82f72b6464884ff268e20dc957996881f305bcb1d40f3adfe315206bc1692c7501ae0948178800b2b64524800516be052c0b4806b01ae03cc64884ff268e20d441b924b255e4ee40c440f39492660406bca49000a2d7c03580d71912052c33b8ad9264e31cc25a80f302ba04a493f929319222014b1b40f3949200145af806b01ae322433b932715b205a40a5878f2672492c41c955703124d1c63f80b5192248e4216927f070e52dc75e40d795b205a40a58503026212ac0ae878f0f224ce492592af0b6a20e4aab806728224d1c63f80a306ce32441e180a78a1210b41f4406b95b200145af8169029619dc524806b014e322409884ab02ba1e3c3c8924b255e06240718066814f292433b8411277e1a5c648406b95b205a40a5806f01da039c63981890f524abc03393271911019e281813102f5001633b8a4901ae322407c8411014e0194035806f00da019c0768c731796001464d868d0d02302c64c82f909864cf2002cc7308220014648850b322500162558ad9026225a44b296270a064abc2da817b282205ac0b6856d0009029e07c841101ae3224cb98a49014e31940798c9b0782324428581af0a690f0606c987a81e710442558ad9026219dc34686811816326417b83b9192210840798c73193a130c9fa43b9898206bc29b40f38e061044210987b2fde31cc1e18835107254d497293390c26523a053c0f90822035c64484ab15b204c428199730cee29241dc8c9b0d121a0433d8c99014e324421097ef18e61fd441b82df05d603cc5e58c9d0d9a49f2053cad90262))))) (q (q (q (ReplayFast.packedGroup 6 0x31fa38cc1310e3120be28184b5105e023aa6cc37f0c2a02dca6c9556a9bf59cc41484d32aad4d3625a934ca9a302dc20b837f029653ec9b454abacfa579aa47c4b500de53d2a3ec169110d453634b97210aee0ea422285d8831705a441e929d031543c622e9624a1d31444add50b78c265f7284ec2cd237d41fe83f914d21e207c485b507fa1d242740fc907ea1d307cc10290e8a0074c440ae44998a1e115cb3b86a308e61bdc94a83610aee011cc3684990d9e1b2ca57855d2876400a938c70d24e150c60d58356a82300e4a6f540f864e55ba9edc50f097a1a8c9a953d5a8864f4e9889362a77f1ac4a6045c38b8662d29dcc0170042054c87c50f38d9a130c2dd86fca1cf43cc10490e69d1741ec74553b788860fb29bfc6cd325655a43a75379ac8a051c857535586664f4498684f729ed4d460d381a5093e13dcb0a533d803a00840bb957ca5970d2c0c15293ad0a46fc399526583625842815c0b72a225f32813c4450d2d4096281976aa04705a40a593b0a0431cdc1618730a03f05a423c444b88961a5a80bc415276d400e2f687309edf15cc32a86109dcb13e438592349ce30104165887c86d70dac11f903e993352ac059487da96a02ca2d7c3990056634a1b5d02306d6408480f90250ad616bcc8f90030bfa0afc965887d044a089c738901d204e3dbc932487da0560afc0ed81dd000e002c022803b0a7e150c2bc8f891ce2409c2308ee510fa080c0f6901690fb4c9c5da436ba03e40942b585af0716647c801836b204621f40ed804500763e240ac8e7086d7408cc8f9003203e40942b585af071621f40f785fd1936407464c8041193a40acab08579204e191c36e85b3109e1fe40198f89264e04fa019c03306d521f643e82cb00663e2280fc5af0716647c8018585009249540f181ef052e4cf481092931ce236d410d9027203a405c2b086470b1616c4811884d193a0ad43dd87cb2056407c3348002a5274cf49499020a67b647c80180490b0a078c15f9022a5274a4cc8f90030b0a21bc811529382b23e227b7c84f0ff2498a43ec2cb059a3e24815887d06d53b961518291203d25a6286896890fb0b3481582b5057e407c43e90208b5f16bc738991f200617f464d8c990082408c77281db05960afc9494ee5b23e400c2fe8c9b1932010480e9023193a40ac2b485af1ce207bc7b7886f0af2161481390250732191c93187ff10a6499477285b2a4c700acc674f6fb23e400c2fe8c9b1932010481185af1ce23e247b7902530860f8442c82bf24c53dbec8f90030bfa326c64c8041203a408c64e902b0ad23dbc3ff885324ca498a982c5792ac149960f78219044e405c813858b0732191c2d84f6fb23e400c2fe8c9b193201048118c9d24ca40aa2d7d91f200617f401d8db5204e158464d901d1932191c8118c9d20564c140f7821b044a405c810858b0dba16bc42687bb2d8e3dbc07e9536a60b00ec64e902b24aa076c81282b505960afc80f8f89204221f493247fb8ff61802965c5832ac24b0e64d8c98a5273e24931c159204148662c599609ddb1bd436582909dcf154435e4ee58dba40826fed07520d61b748294dab9dde40fc11e902c9a6736ac11d8da4993b0b34af34c9b9936092c122901c993740a411e903899333b9c776823f1dc903de05b8169015209dc07b87850f0e544c9579818868701bc17784230b4e0d0c648c7ed100a4ce4644d8ed26d131fe098937898e70b8cae04c65a4aa11d262ac4bd2651302ec2f9328979713fc0b78ad981525ae20eac7b111461eb440780b70c2a0752219c4bf08665614a9a4969809259fa4b3c50302620c84446496580de105c07a4799a90e12823b3c3252e2e4c1233ec1690ece0d0424287e90fd64b9495793d90e81023e098941080d33154028c967030a2b6433e812902623224028812f1816613c6488473193205ac6328855106e4abc41a880b05de13fc28786b12652123c25b847706ce0f7c639812d0256001406e896912ca05bc201906d193a05fc18f870b0eaa184c3198c7f06fe104c9ba972907fe01a4047879896bf259c33e812900a22b640988c8908e632640978c0b309e32440b58c6505de143c3589329092212dca07800492cf19f4094805115b204c46448473193204bc605984f02d600145af8869836e20720b5cad90cfa04bc6058051062a04a40988c89309e324427f850f0d624ca42488473193200149b38c550e163274434816a8cfb001433e8c9112ce3194524c1b12c01259e33e8c91000a259c5af896b835a58024b3cd3315b205a433e8c9100a2142c0028967193a113463984b508f25fe416f82e31932302c352973492cf2b6433e8c9100a200144b38b5f029605a4192818b0f564ce4b7e8c99088e5cca4b3c0510cfa324400281ad257a3264177938318a9204e18f93428fa70c949f7475fab1e4c5233ecad92b1e2b6462a816d89fe4c520b5d64516bd014600280dd15b225a44b28c9b0a0a01446448131095619f464897ef106a20dc41c880b255e16d496b933927b220f40be817928221c7c26b816b02da028c01883670bfa0fac218844318fe31ccb10875f0f331d6c3be80bc8ebf01340a6815c8cfb14240288c89000a2b6433e8c990d1631943af81ad32ca2d7a3afc67d24763262345c1b1247519f656c8051191204c464d92b718a90f2e06580c12cae) (ReplayFast.packedGroup 6 0x106440f88fd118a53bcad6816a91fb0d8425e850d08e123164e0835b134d22b646088a7118a644446688fd328622b247ec16f09620bdc94c8a4502624aec96f8677255e4fd441b84c3268e104c45d48c59182229c455800f004206d446288ad05ee4a64522813d2c152316b7f8419318a2312451ce8d1f460a7415092ce82331ec408c89a502320ffc4cc895311ba22ac4518995098611bc41b92af25ae23f44d193c9063e4fbc19a996091fb0d8496f9477025204c433b8475132d228e1b0841311fa4d1cb7f9677097a20dc49889a3255e1aac45147b182321ec44a648fda86e265a3d8c9050f62003c010801d002e22c4820800f0042007400b88fd001e008400e801728620b7c17b974926f224ba451d83b08e91ec61ff8963064e05c42589341288a492c3d888351146254c0c892050a5656b4bea508d8d9a57ea78acf152136423411e8efaa15342a4c735041865e23f2772d2f12a9939b61529040915722ac47485050a060efa482c3ff12c522ae27e970c8f5b13dc39843ff82320ffc4a698190f5a241c0d796aa8f5b254c1ff8119129a606499f800f004204f428d836508b200742a680170a12242490e923b010206bc0bb88d311564cf4486890502621eb4385806f1dca246430a8e6ca67f13040d8933ea1f360644cb4fad8cee4bd21ffc18507fe1eb628484c10a361164010801d02ee3eb436693b887ff0614260851b0232254c28a83612cee142cb9983ff088e487445b88bb148a052c25a837f08aa4cf4453870b0a06233ca8183270f5655bc41488ad0d8250fa1ffc9530e2e05c40a2921d0296555c3d5933907fe43e4bea934d026223b21ffd7330822142c28d81710296555c3d59339016e1c5c0c2933d0e021c2c1ff88f72a6a54144db43ff8f62228c3d6880f0c2a0c9cc5f83feb2275cd433b9476b19f5c54b8458b5835a4cfab86c4ff09f6659aad6c95308261044b8695ad13695f561b089c12cee277287cc909243a26b208cd0f90232254a484c4c1251d0d6e22795ac83231c2430a8742823306440c28321261e1ec4451944712ce4fbc08c9535077e1c2428d84c12faa4ee208cc9670dae647c08c9819138d0646a23819102de0d6ca9a870912120efc23784ff106e4abc3e6817eaa6b0d844e3967713c91f3642087f3106a1f5c0b78323061e08f41a043bf86c265a21adc6d706b625f4384851528861e6c281845502de20ac1df92af0fd61e7c40f92e50fae12ac191874303821d0419f86190d8a1d7e171953483230644484800f0042007400b974906c214143af895b12c625f409483230f9a4b1a484d81912b506460078021003a005cba4800f0042117c09e87070a02155c2a987170e2a510c098879b255e1e949728837112a11bc38f85fd12121d7c38397d50a421c5c1b0836508b225f428483e706461d0c7d684450c260642beac6c112fa0c8c3a04191afaa06445af897d0c2a3e62484c9091bca142499e50f986721b3487c991311a605bccb08917319e20dc23789092faa60640a398b5120d633e1b092af25ae510c96f9477319e241acb0c8d30a3e0d8400780210e1659dc99e8907027a142c09881b71f39644e1b0832132c26594c89996727de65a64ea9677137d659e1b0800f0042007400b88e32cee23d2c89d30f249620d44b39912b2cb1b3428f84c12771658698787a925ae4a9416f991f30325cd433b97fb28ee2392c8fc17106424d0498787a925ae4abc1b088e928864b7ca3b89bf319f04a43e6c6770f9943e687c98cf288e04c4281875eb227481447458d38d9a4c32c67c6cd2faa051c87c800f0042007400b974902de62d644393d5308719dc16f9734a1f343e44ad57df85d65f7a3afc00f0042007400b89630ebe5d22a23c00f0042007400b9748a1f31b3425e851f21f20d84b3b8339001e0084a23813b0632610c2385447897a1b34355929929b64c7423a94473087138c82e81990e9d60661b0800f00425becb9086ab0275600633b83b8afbb05a498993eaaf9312acbe455af897a1aac23a4145888a051285fd5af0d02555443c4e8d9f463a3414d829f217d5f5628d84c121f15f3627784e90941510625694408f4f05a427f8357063e1e9ca224f159e2a091c12091049e2b3c9c11d8f14af7f1a04a3e4f119dee3c441218f42af7713fcb7f576f896e0ba4811576b8a1e4c72a47c14b291d5d76285852eae3317b499156fd808a0b2c0ed56b989821bd2a11c4ff2846121444c553188de04bca985683856a5d4ab3fc25906a159f60708f80ace710945e55637862a58dab36c501310152a67918ef704763c42973c70929524b9cb4153f9afde11f4a4144c5858e13140ef53e3a7f24f8ab1bc2f706b1589619796218a42032c0cf96452c2213c40ba8491093e017c2a4859d047209b2b08c0cb033e099c137817528e956ee0e481c701960cbc1335585840a43b2ab9c1ad2e8955a6177887eaacb1fcc9b250618a165594a034337866e5b5c8305565891e50b2a49c70b2f7d32261bf84150c2a59b4a5c488181b2524a43fc06f0b4e108c9ad887f110248fc9468c88a5530bbc36192a8a29f07cc8a755358746023c2b69718aa0b04c49a654fb8e124a8aa7bc14b2eb953d627a83e6831b10740c64745a5ca202c30a841d0e890636192818c83ab0c8cc0d418d8c2a075405b818ca5474a8c3a14c7f85de)) (q (ReplayFast.packedGroup 6 0x239641b84ff255e05bc1b08365089205fc051980d07d217f428692d7255e05bc0be81312bfe2712455d911138505162878361001e00840a284708f63258c02895cd036222aa225c48f2e8d014646780510f62244c225944702de215427f8837255e05f409488e506c211c423a850f0cee515c4ba444b801e008400e801708965d22456c6811159112e48c895b0896258a48cc16f270a25d4a178962922712fc25d896311cb003c010801d002e5d2442a8837255e510c4ad47b1919e01440078021003a005c3d8974910aa20dc957944309fe05bc42a8837255e05f4094965b12b51ec608c80513202014441d87b112c5238e177944328064d923d8c361001e0d9400e8509087e1ec245dd6812cca0fe241dc953001e008400e80172e920ffc4584759ab1e510a1fcc50525be0c2e3d2889525e905b630a92a2828b246498e40518232254c1b081450eb222ec028850f07f205b44e689b1083212b4c328837255e23c427f96ff262a0c2c49e416d92a604644a681450eb222ec02883f90a1e5eb41b0816d1cf6275c28f870b267a20ecba1847090770bbc09495d52eb105b64a9811907f212bc20c852b12a604641fc8419106e4abc41d81290a1e0bbcc05816d11c120ee41c850f06c211dc33b86b105de505c41c9339108a143c1dc88e1025e23921fcc50f06c226b44ec89c90966104c2958837255e23b427f96ff262a24ec185c12928f501460a288cf02325eb44a985530a9a01444d389c10b4e0c2c31a8935138d0c2e4a6875911760514467851100a226fc68a89c1061614844d385a706c2003c1b28021003a005c385957d11c6059c42a84ff106e4abc0bf904529c90c2e4df8907064250644e3851f138501464a884550eb225340a288bb119e347c08c97ad12a601444f184fb0826149c41a883b279e379482088ed0a424b94b9889530a2214541b083650aa6155c010801d0b4e41141f783e7020223dc11c870b04f255f448991091ef20a540b383f922820c2c41550458bfa09e4b9650418a220d840078365003a114c3d84de5929a1d6445d88cf12a6278c2098d1f0a4e20d497297310a220d9422c8021003a23dc0bb8de52cbd278e3ac88e880a322ec4a681450eb201424ebc5530a9a27244a989d70c6a24d630a91f080a3258c281816f0a22233c4a9841327ce028cc5285fd00a209e4c1948cf823225ba45dc759023205144a68953117624d446789cd136262744f18419126643da467c5570a8a1d6408c894d028a22ec35a97ad119e39ec4ea971b137d233e3ac8953023225340a288bb126a5eb482088cf136941064a98119129a05143ac88bb126a106468f84fd0a4e20dc96b92f50d02256a49ac9ad13b227244ee89c1082655c43409555106d22ee028811912a622ec4e689b113c61064c6390f69267651441b48bb82325eb41b088bb0a1a24cc38390411cf64744177893511ca46dc16182c108ed4106282885528ae20dc33b8fa3a55e617c23b4935af5a0a5c34197b323e64dec73d493385de2754c0589b491cb0bbc49c980b126522ee17788e911c21434c054759823205144a6895306c2003c01088bb12de1d64b7d972102760b24167886785de46c23acc86700d225bcbd6800f004204f447287590b4e26d463f89a68eb30bbc3ac89c5288650143cf4759af6e0bbc2ab85450d6a0d8463f89a7120e47cc33f86790d0624d43ac81ad148a55a40379365090a651c3f64759a0ae41347ca9063055e04b409590450eb20db2472cf4911ea2394177868127265fea433c06912de12dc38582ef12a210542d3827910ce0dda75fc361001e0084b7d972112331ac409d48bb823205144a688bb13b264d44ef48bb823225bc4a688bb326a5edc48c48bb929a051445d48cf8b4e0c6c8e848bb8aa6153431a81192f5a254c45d81192f5a003c00b89b70b4e41ac0d688cf134b02040378ebe9177185445d81ad20e522ee30a9655064622ec140981a922710549c34145929a04644d294471156051448949c38e164cf2489c4510d2e244c4e1850905de4d749528906922705bc4b38fa3270a25ac4894fa392d6245a455c361001e0d9400e88aa934b25444a9811912c6269420984ad288e05bc27f852b106e4abc98a817f0252028cb8480a906c223244669457304619dc82f8a449d1b449c8b1823f23a92696209971308920c6c8e64997866a032c1364995835a605a498c451035a493a482c2cf2e4123f6b7d95e92e4122b638e92d7289522ae28484450f6302cc1f443ff88362f2a08cc90512a6046420d800f0042007400b8bcb2e910d6e0b8979082330ffc4a987b11156046446789d711ee05bc1ad93472dfe20dc4a092af02fa0d8409481312b5e271a1adc413083226dc1ad89de8233003c010801d002e5d2408c88ad0783003c01088fd078204ea456c8ad0262256a462c3330356032c9a848ad92b60ffc08c88ab12a622b4462800f004204f44b191ad0aae0a540b78931118a254c1ff8119115a1b341b083650aa600742a29727318a0cc43a784e3125e0bdc1ab82390c22099c08283e692631b3428f854d002e07b4c62833105f60d5c0d592bb02fa4ee433b92af09861bdc41b821d268e0b642098419184123161ff8963118a511a47ec6cd0a3e0d8425e847109c658549dc48c5801e008414b813b12a60ffc08c88ad11564e8cb7f879f0826) (q (ReplayFast.packedGroup 6 0x5aa47d382a71fd506e64d281b8a09b009c0768074a08f44b47945045b17614aa820d4a92082425c11e9088a083091c1209100a07709eccba5037893e648a818c1ab2521406e73d98c2a0330a8cc86500fb19e509a499c4a512653fd62828f76934f12d44d34fc786664d42047c4ab011d3de67a496829edf1b34b5c4f6d8bd63dba1d1c4ab074500ce2b680329ebf00ecc6e4f49856a634277ec71730293b9eb8f80509dcb14349194e7bae0a0142736d70b00a13796a2980508dd312cc3744d1f89664d5a68ac4b5293d058625a816098cb0d74ace4bf5896e5fe242cc50d10b12fbe288988e97af1404ab64baf895a61925afc07d2cc527961778bae93c70b2c022813a93bf0f0c91185110c1a43a41f683732a6d277627f8ee493b30c5460849c9806e54da4dbc037012a5baa3aed09d18c90b1602282c503b50ade15b81250525065e286987681ab55448c5404b809607bc0cb83470bc20354c7482390a8215242f885f713ba276401b883f0eba0bdc4e485d68ebb012c0cb81ef13ba0d1c06a89d9006e20fc2f081c9047215042a48551001e271418e875d2a661bbc4db49dd857e11aa4ecc197068e178411c85f10096406c80a81f12072275e1268f32939b42ec100c24b1ded07fe31d8068832f07fc272832f034a065c0d141f7939a07dc85c81f90402427a4e6c9cd21ce081410690ea939b41e483b8213210107de0f881f7229d07fe0ff832f01ab0724b1c85e12dd2005c06a85f483ff273402581ef0bf6002411c85f107de495401e81fe939b012c04a832f2c2202cc01b804103ff07fc80c8eab03ea43020ffc1ff03e6082c74741ffa10607fc74349c58a220c724dbc6bb2a660c723aec50d30ee12f418046d58a823b9a2f0c1c90012007404d85f488d707740ed85410567002411c404b8bf60cbcb1c89c504ba026c06c80d5019663a411c96e90a9215442f085f10566012c2358297063911ae19796950565067697a8af080971d74b1c83150522060c38b80250a420d5c8ff846905f61b5422f84570a1e13e4398804b033a0e24250846b136e18dc32f8227139a1fec8078249227e0a7c7e347fb8ad61fec1b649cd9f2e411c14f9010936f59741f3475dace20d5a159c9c5013608e42f8832f019609743ae85490a8258e41ab82b305ee26dc2eb89cd00090ace2a081dd05664af418e42b3acde15442a485410d760acc4dbd5fd2e9e197a159c5d7139a2fd45f78bb90d0e41bc159475d938a026c11c85f10a92150419798e904ba26dc4eb80cb01b20c741ab89c90eba273437793c693af0bdc1ab49cda076273431e864120cd273681c8639206d26de4e2809b047217c42a48541065e0364c7480cb04ba0d5c4e485d7139a0c74161875d136e47e481f827b14465974be9475d94422fc4b5d875c939b0c5418049c986ae198c32f89c90882176a4e4c2f70dde4f2c18e49c79e563bf41248f5e938b0cbc29081a509ca13c427b96a104dd1d7655b8bf117962f5a0f2c75d03c9270e14f8e6c93830d1cb1c42b39f16401414f82ab054a40bc81e82b3206126de83990650c7641c23e6c16f09fe11bc41a883724964abc987817f0f9a2d6a207c633081d26d619a863301b2118a3e6c7cd191e26dc034833508de21043f989b5137f631c23749b788de13fc41b87cd191e21043f992d72856634c6468c8b0e0e1c7c177824b06891f3638487cc936b0ddc64682ef316126c69f78b5a935b06b4223973c85db09c417649a7882e53f24d2c50b036614d24a9c48f27e125462d482750ca12276406889d1911250698e82d108e124f6bd9813b08ed24ee2308ee0926b0d84007802102765ecc23a49338262523248cc4912685245e25585030f521eac2da93392a86610c9b14913866a60f2486c509035a48ea483c06526e9233e098817880a301444a4483b863e55323d8c83725ae64ba0b5d361106d014602888ce823306c4b374051a88e254c0288119095e05bc27f816b0832149c41a883725ca4abc2a6883b274613fc1b088e102fa256c094850f0f6211dc358894091c313fc9dd483b823213fc4a984af02d61064293883725ae4abc41d988111c123962d491d091c313fc0b793bb138920ee4a98119107605aa455c2f1284520ee27f84af0832149c41b92af02de20ec0be850d09fe12bc20c85271072201448989b50b4e51040ac980a907713fc25789330a4d1ec628f88aa8a9b1c24a67416b8f6205ac028411992c61ec408c88ed00a215344ee88e113be4eb448681af16bd153647683612dc624644e041198f6204644a9883b12a6014447287b10aa6153448b8635126a271c36186152ec641cc0d78906926b24d475f8974922f24d44a9805111ca0d840078021003a005cb0b88e1122e2714b7d97212cde04ec16781b1119a036cae7493591ca0d844ad8919adf65c84094867707f1239608c88e50f62254cb71883a91cb003c22f8021027a1ec4028811912a620ec472813112325c74bd689b50b4e10542238ff49233254c00e8017119a2464b0b891701b602dc7b6491992a6154c2a6863513ca18547ff48e5801e117c010813d0f62014408c89530aa615344708635243a5eb40988ff91ffe169c30a89b691c3142c28d9617138520ee0078017243a5eb44708f49082a479c22389a5114d1ec63d8944710765c4c472846e922704a4098965b1389) (ReplayFast.packedGroup 6 0x14140b7997128ed0bf6341868d19150bce179870b06720c6417f98d723610bce179831f0de20bf438088490ac625d41b797c915a90dbe28293a30f4a22545eb85050d9a0ce43808b5b12b6255c0d682e306de55dc52286770f9601a24bacbdb0a0a4e8c3d2889517ae25d22b1c13f0e160ce418c8711051e58fcc56856297b72b5cb928ad492eb1f346434849863e1bc417e884909c612f43ea932906720bcc27b900d023a4d0c54b994316b92126385833906321c4414786f11092072446a986d025e3f4c1838fb690931a9c271884911170084007836102765c02424c31f0e224bfcc9547d5a6524c747b783610aee61b49bf47cb91164d92378c2f30e160ce418c870105c61f2c37884bd0972315c9d38c528de32b34097813f18a23f7434682ff0de23faa3e5c2f3063e0bf45aa87010f965f2462847cb8e160ce418c87cb128a252438887130faa1a9c97e992a8fab0b8c19c87cf85fe46c23e5c70b06720c6417982e3128a25243e5836f18ae0bfc34191ae86df1c4438996f906de3dba3e5c4e306724034994811d0fe90bf617182fd05e51ef6282870109c64abc96b817d294e1c723abd2ff0ea50bf61908acd030a0ce427190232ede12c425a994f18a6313491d844d03650bce17e833907e206dc0d982f30982138c2d6c4470a5d159e66f8bdb197e3324097814b00e616ac0b042f385fa1c2c1798b630e165fa2179c70b193e0bcc17e85a102d2159a2d0c70b16c5159e0978bf48ac7410c7c882a320b511662bf9652875715fc2bd905685fb0cd438882f30e160ce418c871309ee11644b989750ac60bfc17e95170ace0eac64a45678e1625d44b9816f1ede64ac33b8887260232322b1c2e323610eae19c852307564d0a22cc70b18b10fc638597e68757051c17190ae85e71c2c56e42c384f201a215ac42d0786532ca3042b18c7a3fd2019c13f2a91000e00182471ba500b61258e2a800738bc01682f3047a378c2498495059a0afc12580030066363c2d082ae806700cc71d42af8afe046e0ef802f80125e7a001c489005a0b3424a82bf0df600bc0018bcc807b368472184611c6d000e12582bf059a116c11e8de3030e00b41798297007a38ec6d08e411c12390c70c86690ac643dc42687bb0f96000c6ed821b02b235d201ec02d092a08f46f182f3092616846c740339c861b7470c402d805a38bc15f8db5049636846ba81591c3100b611e8de3014613b426f8d8f005a16e432d925507d100b611e8de32b261c5c2f885790392116c22c84571c5e061c166979f0012077c2e5925d1b4600b471c8e4920323842017c03303f2092c0178dcb1c560afc70c402f84e600cc0fd81f103f207bc11e8de308ae00f40178d970f7a36ec6b39103055e0b0c6db8dcf291215cc2f880a309da115c26f8dc52032118438b8a452e46184201ed6a31ad900ce6ee823d1bc60ac401985971b96072422d845907e100ce3ab82b10faa0bcc11e8de3052e21241238dcb04e609d412a8dcd1b9236341098dbb056a0b0c6db8dcf0ace046c334828b0f9e1f443ff88170dfe00cc6e2857d007900ce01984610b5a1a4201ec457007a0df41c583ab324a371a3abc2b10eae165c6df82091c5121264248209040e35ca424cd67042a37223abc2b103de07b402c8dbf040e35c2158c1ef1aca5b6c11e8de31aca363c158824b1ae90ac66ca823d1bc635946c787d50422085415882bf04963862158c02d014638ac7168e151c520ac412a8d931c0e364471281c302360234026835d08c21d5c3fb88489b2b0b341638d71042238526c9c4ed08ae137c92e83a907d9363e0e4845b08b217c42bf855c9acb165c6b28211042a385c15f8e289acb165c6b28d73042635b26b2c53f03de35ba3eac23d1bc61f540f78d8f1aca08446ce82bf1b3d363e0e4845908ba00ec02c8023323215fc1258da087e317c49f642f387e20bcc3eac2471b2d0bce11e8de304ba0bca3dec1f121d50eee0fe946c85e70fc411e8de305e6095c1238db285e70fc4179823d1bc638840e483bb048e372484f8dca87770a5c88182af05860eec1238d8c8777091c6db83bb1b9d0fc61f882bf058e0ac411e8de3039217dc3de829704ba095c7038e2d1b3e38a46c883bb1bb10fc611e8de3039217dc3de82f3052e116c6ce8e171c2a061c166825d04ae380c70e8d8f1bae0eee08d81fd28da0fc414542f3847a378c12d912d05e60b3471742f3847a378c896825d04960a5c89f81f907760bca3dec45b08b216442bc855c8777116c3de8e2b1b26368472181872d9238243dc811b07760a2a3dec7bd0dba39223dec1c9213e38f2179c29703f23654719833b2d920bcc3ea87bca27f095c6ee512d85be08f46f185f70392440cc4182d91b96116c22c872b0af65bbca4d5103848e36fa15ac2b5055e36ea017c02f005a365a2b3c5670ac6373a87bc58904261b7493650eb83fa37226b6cd6d057e35c2873d8710b61427e2c8909ea1732b1c0988c32a13f116c22c85732ab9423e02680e500e9420601f98f8a0f300dc22c845d0122607a245c489091520561b48815084d41de2c796cb20e7618c30e506f847e3c4c4378ed0a0cf457479282452205418ec129707047a446a78dd82522a13bfe77f8247049608f48474eff9de23bfc11d8f1a9de308fc1248ef09b97091c1258dcaa0bf0a9cc025057a8b6)))) (q (q (ReplayFast.packedGroup 6 0x54c45f18677074e2db23a4c2e518962ffc0cc83c10e921da628287010ed21a0c38e8893111e4a34422812f2c0d1da62798cd7025e585c5b98169029621743cd879f24964ce440f818929de02d4668811914b602dc9a68cc7243e32f23a4c74918ad0feec42852687830b941fd8ace874f1b3427784e30a3e0f0425e929526524c7437a900d05f6011c2dd8371023a0e9c2ec45f380a23fb47ce8ff7069a25d21fdc3fb0d9a55ac198992b0be6066455f87012f9117ce56a88d506eb12f431880510d9a1c4427b84e30a3e4bfc2f9837526510fee55f898f13420fecb0b8ad687f7263c56b870b07f61ae44d081990ed20ba43418791af0e47623b4c19907f61c04be48b2087f72b6c1fd8a96887346d41a691c087f70ba425b81990d06268434b841109c61c2c38885630252046427993eb0f1e1e543b4924b247e220c1fd98972dba02d44f78439016e347c572921f15c510e64f78aeb016e10e457243fb863e138c38587110ac604a417489a1096e4fac3c7814b03321a0c34b841102324e64360875307f627bc966863315c90fee4d0831f0296138c38587110ac604a40cc868305d24e6436087530c26120425b93eb0f224b5c3c7880b0d2e10449c684c907f655ac56949a185ca2b3a4c8c13315ed263e55f819915b61d2634197f08b430cccb1c9619201915d622483e68acf0ba409986871fc50fc6c1b83710cbd0666385819915b90dc62bb8575263906660cc856706e20fc42d084ff025e1c2c18f888d16c51686385992b1a721c2c27f812f08de226441b814b255e4e8c5ba41998e161d2464a898f06e2159c1f8812f0b4264ac1a5834903323fb22d0c1b1025e1c2c64f84b705d20cc42d0816902964fac3c7924b031202d42318c832aae29324c7c3710ace0fc438584e3247659bc299813f0d72547c24784a30ea60c7c69c812f203e42147f1456785ca159cb0b83f11aca1c2c27f9627255e4e8c62c4935ac7a464a445c4f709c612f494a86fd0b2217ca3ead229163d1d2e15290aa8e930b942b3c70b18d10dc63a4861307e20b94385812f06e21f546588cd92c2e2dd40a5956b2e8e332466f856719c6502c6a38cd30f1e0464ca48a5c8acf1c2cb0b8b75131e26443a584e309825be417d852f05be104490e85668fab0dc46b287490e221c2c271851f134612e43ea8563111614fcc1b951506f212e427984ef09c648741f796570276004c08e954a86eb14fc27784e3201a4c74009811d06ea552a445c4e30e16593c49a87490e221adc998900d0b360474be647d593461a5c385842d19060fcc4d1966f134206c4b0b84e30e9612e43ea86a711161c4497f8015038e006c0e489db81b6099a4d0c4e30e9612e43ea888b05ca1c2c4d093009347333c1f8812f0e1604fc4d189db03620c642238fe693b7138c4d1813f07e204bc3a582e50e1648ec1a98bf4934704fc1f8812f05ca1c2c27189a3247614cc5fa961913b5268e271870b07e21d2c6678d67027e05bc09782e51a4626844d18cfd14d22fd4b7c8503110e0b7c33b93bd1ede01bc2dd8cee9a4714b40b787490e16585c4ed8c8d2c2e1c2c28f93f3110e1e7c33b880526723dbc9dc89730b4616ec63b977f269d276e3858d2313b612ac5224d238e1634d490e816f1a4655046974d3582de12d469a8b9d272a2e9a69ac16f025e052c4d3934d0f224abc9f98d349acf04fc09785350a5e3f9c2608319069a3f7c69cc2e9193d333e1f88371025e0b9438584e3082218a46678d391aca1a5c29784c1027e128c25f8bf50362276c20e84171a552fd635c8bf49acb1c2c64a4d3988220dc438584e30a6a3252667c62906e21c2c66786331a71351e174815e999f10441f8812f05ca1c2c27185350d2e14bc260813f0d72123425184bf17ea10440b7812f0e1613ccb0b81b113b6333c20480b51a8e2e942118b8c9a8f052c0c487a90f564abc99c817901da0572667cd3d0846346a5fac3190ade3faa4edc16f2c662a321b8c3f106e218a44ed4bdb89fe5a3a4edc6330e961c2c5ed8c5900a21c2cbdd90af17ea0b7c1748d3d13b6357c20990f31a552f6e38584f7028e052c0d48ba516ea2fd4bdd43718e160dc45ed8bf50c5201a25fac4b109fe1c2c20c8ccf19910dc61b884b109fe1c2c5fa8ccfaa764e8a5fac0b5096229740668b75029652421b8c6330e221c2c27984e300a22fd420884210836109469e8d1b137a0dc49794bf58e162f6ebdd8c5897af126c3a94353823206c4345951f063a0d4a58fc4ff10ad0fc63858c0e85cb1c2c17283f1181d25d6879845292b705bc27e98028f9f4a3c03443f187e20b9419c84f717fe302455f846f02de20d441b924b255e4c3c4708b49180e0cd49a184910f790fc6385833906320fc417786d70f9d0fc61f884e324760b9438583390632256c4ba81ad14520a048b1497589c61304297923b067251224adc4c109c6256cc69806892b70ce4a03806887e30b9460642f3836e4172172c70b06720c6417991c106720fc417285ad866a06ca172c33907e20b9419a84e3036e13042d647cb83321f2a424c6cd09825cd42ba86fc8f9746648d8829b1fd9066636687110e2613bc271851f027e61b425e888b252a1a9c2ae86fd0b2a4dfc0cc95ea85cb1c2c19c83190f9e0ce4901870b06720c6417287ce8de32c7c6a39943199d158e25c928086df) (q (ReplayFast.packedGroup 6 0x5792038c051061601c4388828f0e160dd4b35836f06a60b9419884e30eae1d4c2bf857d091e022498e813e80e30c2c27b82e5033e01441ba82fd06de0d4c1988071078206640b587110e16138c14787570ea6123c37892810d72547c18e85a1127d1bc60b78505025204fc0be87a5112a4bd433b99530975168609f95470bfe1bc2185c2e50616268412e816b06621c4414785a0897713cc271952e88c7547c1ab430b89ee0b94198870b241a06a418e84910e220dd417283c1033205ac0b785050e16138c2319281201a04a433b830a88c70cc4a8f835088673ab474a83071d450dd6172833106a61b34ab5992b06ea0bf41b783c1033205ac097816f0a0a05f43cf881f29de650c64342fd86de0d4c17283310782585c17e86cd32562fd4ab58375131d0bf6172961706de0cc41e0819902d605bc28284e3097649943198463086602d417e812902fa1e6c3cf87a524964ce444a938d2ba60624508934d171512ee172835306620f040cc816b02de14140288757097604a409f817d0f4a22547d697f289770b94b0b836f078206640b582fd8e221c2c271856305f90dbe1a982e506620f040cc816b02de1414271836f0d9a64acab583750976585c345890105be0bec60387bd14062ce409895b08f7b05bc5148c052c52245caab44bb86a60b941b786cd2ad60144198992b0c624cc41ba807102d60f040cc816f097630e4ac38c32897704fc380816f0a0a1ef40be84bb0f4a19dcbf647bd826230a46188419096217fc82244bb9fda3e740be834d255e1bdc7f28fcf106e15e42e4846f1f5e08145db436f83320f040b582e506de12ec0988c068eaf1c443898756897712ecac88be289771c2cb0b888b186a2d3cae4947c86df12ec1b784b918110dbe0cc83c102d61c4438584f309c64a0409487bd0cee1adc2bd846d29ca0dba3dec71109c61c2c4c0835305ca0cc4389931d06f21d5e9b98756897701c41e0819902d601a4282846f106e4b5c0b792af25be04a497a8839267220141d384bb09c630345e98c0286a724ac1e0819902d6650c0cc816b05ca61b41e0833118aa07242a381cb0e221c2c271812f06a61adc2b187bd0d06272a1a9c2e50662138c366956b0392006c0e380150e16257cb0b835313b531560e2854703961c4438584e30d7a228c8cb951f069a48ec4af4bf589c648ec1a4834d12012f8e61d96e318612f4e20f986f30152db620f98c93015268e183961a927f24fc8ca497582de1414bf294769203130428f86cd27725be22d0d1c1242e4662038c97505ca01c4199870b0b42547c18e83508be7071c0e482688b430b94038930d091e26d402889750e1617ca044d1971146547c1a685a080e30b94c62816b07820664038813f120101c681389a105ca0f040b5816f0332022409780712ede2174649879b0f3e12c492593392f1902265a4816f18120e9c9a0848f01112686385831c80e32d840388b5c930300840078361127917ce271964f0be525d6c6282e492030bf4606888b82de4e1460342fd8e16222c0b7976f19160bf4443488b8d72547c842812f1fc60ba45b047cb9e763d641838f1c8f7b3fc47dd83071fb11a9e00394dc8b8f4e4ca3b4383a1820a6c85842e585ca3004172838318c606641e0994302d50e0e2e383c1033205ac0b7885d0f4a2254c8982e50b8e06641e0816b02de138c91d885d0f3e207ca7790f90d4e04bc26086cd0a0a13bc28f82df277a1ef4250894b2662166c1c1992b18ba0c7c03794a1147e06b45ab47bd85be0b940cc83c102d605bc0a393b1096a1e5690e8c5c8d4f0f042e3812f09c61304366870b06321a9c09f8fec8ed30024a5a45c78b8e0f040cc816b05ca319c282938d11261e8c9d145c785ca3002185c30b02f905ae3ca85c702d601a22e3d8c50b8d1d2625e86a68b8f171c0cc83c10ed22ffa2f9c71309c60cc431483f12c99171e5ff81990e024e9cc628c5682d72ffc3ca83c10be60664a50819907821d2436685f309c605ac34584c10a5e10442e3818532ca0c7cb7c992b05f60c7cb7c82df09c60f040b481990a0a1c44097814b10ba408c9de95f70f3612d43de8a53148a539c97f47bd8982138c29784110d9a01b4966842d17a5171e0b488b310ba1e6c966956b12fd05ae3a483c10be605a40cc816b1306562c4c084bd074f1ef4b13416b8e921b340b5956b00a105ae480816b078217cc0cc874902d21b3431b85050e221c4c27984ef09c6147c3e584bd0d4e1ef41d3855d0f5220dc879888b27ee171c690946a8f9704fcb0743a78e9205ac82e8347325618dc4ba416b878217cc0cc958b0e9205a431b85050f9664ac0b5834d22c6263c25e83a70f7a1bbc41b91d10c9651aa4c7c13f2bb505ae36685050a3e43cc4458cb702d614923e5c71106960d2414787ca92030f043a481990be605a431b8505025e223442e831f0f3e64ac40f94ef131d17ce2f9890118a5263e6668975a6020e9a480c7952c2e2d52353c3710d4e1bd22f9c2e50be6312a3cac2e5189517ce1e087490d9a1e5419985f3266658640a389451292559c16f95c08be71d241e0819909c6240433b868d0be661b462a89808be706641e08749035624043468677066664ac291863709ee0e9c09f8a45025e10947f685f31fee0d3420293cd0351240628295308f2b24040cc83c10e9218dc2828701025e) (ReplayFast.packedGroup 6 0xaf618a98f323210ade1248d9e85671c2415b812905661cac15e87911ae6377414c9087046a05bc18887dd0f4605e4123824d228535ce15b82b3057a1cac393872d069a0d246b996991ba6375485891fd1346371cbd04d739b2a37046ce42b38566429428882b3056e2d0418a8d930e621c3438791fb1ae60a74856908704964a1477a4d73a1b64a14b4e42b3856e2d0418a82a71c9635cc15982470a2236dc8408d86856735cc1a68315120237ec8fd81210aa236dc397850f21b60acc0a14db79b6e1cc26b9c34d062a1c346b991fb049224026dbc7292d3e2604af64d9396820c546db8dd51b2536de6e798a11b670a746db4d938e520adcb4f898118673c0c852823d212526063948c328403425c85d8981040135c63948d709ae70c54386872923f635ca6b8c34d2d3e4104619d2691b8e49ea5a0c34d1c4243048aa8e23047636cc88f87af8e5e1ca4b4f474b807204ea15bc2b71bb21cac1a6874b0f5e58c47d74a93849637a23d7c12f06111d2eba59699054a36cc79142b79bb21cac3848349062a377415b874b1b260a4c00c800b016606ac0838b41152605c43d74b41839e426c1088e80856f2d0418a8dd90e5637741a682b705320a945a28d65012a02cc00582931fb52d1611a823b1ae12d061938dd90e5637740d58a93039e0ada549ca9302de2d0215bcdd90e5a1c9c3958ddd069a374c6198faf21ba375414d823f2322424c15b97a0968319dc44382e916821a8c5a24ddd869a376e6d991549bb30d3442f4981a12e42f485d823f1301373612590ba9b330a9c1548fa11b323b3cb4f823d1f3d372e1528fcd048e092411d8edf1ff64a1c7dd485fa002217c15382a91f5d2606955908890bf3f9415590c086131e446b383152632217c2398acd157e0c2456a485f862a1e44147867309d2212c98c98f3069a2afc56d8981138a4f1c42f8a6d15a9260617490408f23359c1a68315159a1e443958981064e2a5c55f88d511ae06ac4f68dcd04e609ec55780690d422b6c1748dca93031e4439587270e5a0d2418a843913022afc6e4cdef1b3a57a46e449818f221cac393872d06920c54719912b1c6a47744c0824b049215047ad956121a9375e123824b21a524d62bc886e8f230c541a68d67159a37343c88349157e477c21c829d23391e4655f8327152e06ac0d789ed15ae09cc13d8aaf00d2553c56d82e92b061e4449a8d8f15aa0a8c2878fe526961da411c4d919b22452a6e6d247157d372e92391bb1b66092c6cb8f468d431a5435085cf31a937267e2829b227936763a58dc92136370c869824b1b3a338c2fd80951b8e13e26e4c299227a09248cd4dc78f3a06acc814dc585ce3e926d9d1bb049243026d1cd9d21a6367e11d91289b3b08fcb204d978b0655826cad14b2366092485a474b9b261d2c7ea4d9385320a6c7d44d91a2d20a7489e4d8fa48e447c11d823f047a43048dd95631e8d363611d823f1e6a08f41838f409aeb00ec0ed44e9851e0a342a880190471137626e84e90e6135ce82f918f054246e26b8cd6d054a3ec41218fca9adb5c3c8804d67931e2b7a6b2cfb91f6209247cf4c219f823f8411f8fb4982b010cc944ac78c56560242fc34d02660ba42b38fc10e56494c7f082491f490c2660a845f062a04fc384834d069204cc7f98fe51f9e0c9c6108ad7240a217c41a82a7053a1f5c7d78fdb158e0c247de8d39830e3d242a181e298673f3c92382a505524294929918a982b117c18a813f0e120d3460a4c2188be04fc38481af152e305609a850302de3f947e793150f361e7c3eb881f07462b1e153829d1f5e0c4411e823f1dc2558c7fe4a2b8152432a501d21d18425094cc281b1131e2b1c13d8a2b14065e2451d4ac7958e30545a693ad1885308625c8a491a722b1c60a8a35184230cc85c850302de01bcbb293bc9a7309ec5144d359a6a28d413a8a169a6b09cc13d8bb89a47348c124824b1c9d348e74282471cb933f607880e51d95338e7ab82491df5335eb4c8249048e3d9a669c2c7237d254e4a9942493bb052c25889dc99a33e5c7cc86391f29333e44987a302f12f3621295d886eb1b341ba874e978f143425e931c923b2cec6678aaf17922f345e097ff28ae608c41a8837178e492c95792df02523344034941b17a2246c48e929e99a35ffc41c9339100a19dc993850d16da2f12667cccf155e2f245e0941b17a21b34668941b17a205a417b92992b0e2f1a668c0712ab5333e5578bc917822f0c19093ee999b1434a9e4cb7878650e2338c4cb0ce11c160d692bc8bcb1c142f2871e98ab1304a8a4c299dfe428488582411e5d2fd6280870305de1b0ca274be3a5ca4c6c9fc4bd39e7a42c4120911893b7653c5b049cb9926481464549a185320a7486f498f8692060a4c0d20f2f4124fe7888245049a4222480c901127e451414c90a2927f0a9c14e9094922f3c8414e8f309203454c84b82a12275222e17d95170ded1ef628294808de30d3481f439f896a201499c94ed073d1686101836e8b3f1a5433a43c18a220fb21b7c0270b3d0d4e28883e886170144b25863485fb15fc43742e589fe63f40bc4199866606acbb6416b8876525a038c70103320f041b782fd00e226d40b593a705c905ae1b783c1033205acca1837505fa324a038c37505fa0dbc0b583c1033201c4ca18c9305cb5dbc5ae40898956))) (q (ReplayFast.packedGroup 6 0x6bc5148c09015213fc6ca408383fe020c51441ff836206ac60484cd1691020e384816f0152020c60481af275a2d22041c4ff32ee05fa02cc327204900160418059069a0d2418a81ff13be23e4051879106122ffc54a8a2904f601a43068005056e4aac51b4a9582de06c40d58c0916925024b6e400583fe277c47c8059069a0d2406e8791000a18346d192ab04aa198c7b889b701ca3a0251bc2490c1a0adc3318255136e3e0c0728eb891f323e41238a369517181c90393370ce928de4ef83491e2a360c6b98d850f5d277e0ff8083131e0c541848c1113af2ffc1938b49035606bc5148c0904f62f2c034841b084230149108c028d43553c39586a08f2308ac3c881073235271e11d823f21b9268e11d82471e3d26066bf90a483ff37fc4d181ff0e561cbc04183151c02429488782411e6626045d849a383fe1ca43978bb883ff461c0ff89d7214923ee61488fb049a33ea47dcef304863c320ffc1ff214a443c42bc243230d1e46115879104cd07fe42b92ab0146042c3319187231207fc9ac4857812a2d04059803f006e3f3c0ac8ea08f23041c4e44383ae220e0a041c083062a4c6418a8083069a63cc42f43af9e0208f48484383a11208fc85d41439aca08fc7d540838106050c1a6834904260e0c8438e111c262f4c39789808707268c86a89a3053210e2041c34d062a13a404187690425020e18a834d09d2020c109d90b07063eba041c315069a13a4109872b0e4e1cb42fd813f08ae0ebc27c8dc7062a0d3427482130e56020c3959698875f13a46ea83af0492382c14c8e1a875f37ac14c8de68427228c09f87690a1e5e7c100d8e90e61057e386946931d1050e1848143069a0c5424c815f18ad0746ac7817882bf0ba45a04143828604d46284143862a04fc1a6814281070c546ee98f30532464202cc05901062f020a1cfcf10be3ebc39582491ff9020e02c8083023f0c545ff408385ce2d0202cc98f069a0c5402c8d6702de074408f8bbf010609cc13a8b531476310c0d88c3f09fe080461b8499188e0bc40af8129028605fc12582470c1a42ea0a1c50f0962052c3cd879f255e492c99c8837292a058c9a380b500ca081c208811102861cac536415f829620f4988815e840312c40a5813111c21e7c99c815d04224faa08fc059131e2f4408f80591ace0d340e7812f1b89050e85d82010496184c77b810b0cc5047e0e8834d06920c540a1801908ba048408f821305ce04fc28781cf1b1a36f49359088842701644c78bd08287074402c8d67131e0d3418a874b028606c40d5813b027e126401f821317e62d1c9d78bfc84270c5409f834d0f2235a4173850f08ae0d340e7824b1ae242ea0a1c3150e96074402c8d67131e0d340a180a304260ebc0e7827504962a2c3068d23042242ea1d7c0eb1d0e081475542138152289a0a1c059131e0d340e881291ace05e49578837075e0c543a58791144e09ec5fc89c50c1a348c77f80f10bf6271c1f78445008e084c0a147918f223bdc1038e568f2308141088e4e875f0c5493b4213944e2fcc13d84ff10ae2fe4a648bea83a301644c781d104262f4215ec2bd075e3f0414f913a875f0a9414c8fbe857b425cb448fa08567006400580b284270d340e782e7212d074618a8059131e3042041c1ab035e28ec61f8bcb0822106c2128421185e310c4ef8c2680b3074485282b3062a01645568083036206ac5db941d1671020e159831500b22ab450b8d3501062ce40d782bd19c5020e18a82b300b20d240e88a171a6a2ab40b78709064e183456390d3176608fca2c952680b30c541a4834d0566074413a82730f220c9c85a821303f20844868907d1d02016447c8107006e28d404180b3012e0ebc5f748f98692370c6e08efb1e2a1ebc6eb4791862a0acc0e8827304ea1e4447d81ab027e291447c89ea91f72a545a5813f11f304c47d74791869a0c5451b88fb169a23e49ed8791169d28de1a683150356126451b879185e22d020e8c2b30e120d2418a81d10e5e1cac3c88d9d155a0af459c83271b6e08ec6f791691be226045368fc5176a0f8c8b24db7862a2ab40b7928701461cac3978349061e378c6f087dd13021e8c536817f0a062ed26cec1d10f224a1c394872f069a36dc102823b040e377c6f18d9d1d2536de0e8879105663804395872f062a2ec43978315210226025d8ca6d07c60354603479183a21ca4397834d0f222ec482082051aff443c1208f3297632ec45dccdff1c025a7a5d8c205048e35fc6be969e8f230acc18a8bac857b06ac0d78a17176e2f2c212860d17710746159834d062a0af43c883271bb607445d88aad167206ac0d78a17176e2f2c208841b17662714a304bb1840a10d64eb918683a30d3415982bd0f22376c19383151b6e10d410581d11762041c7504bb18f220c5438b93c70e1a1c3c9429751176202cc00c8291210e0c1c8874bb1801600fc01b804305223a6473490191d3910d65568b39035606bc50b8bb717964f1c212841b084213cc5dc8bb3086a2ec26dbc205155a2ce40d581af1a6a285c671cbb717962b1c20d8bb28f234f1c1a4870f0f22091c15b8ce31b3f0254c744791a2ce09341218d73250a441215ec2b31bba1e4415e4d9d820e4f726b9cce31e4d1e46142879102de19dc18a8d7317593656ae1817e9b2702a47994d7385e2221c60686a3180d) (q (ReplayFast.packedGroup 6 0x112430685fb0cc64aac9b649df85f61bda41dc1ab2f2d206e0a5938f07460b7c40d8351249620ea4ecc6630b22199a34dc50f0e1a1a6c39a443d86c610f402849d78c560144b77406782d2052c9e98066938327040fe81fb1cb5270672882151e11263e11e8f54922f419c48b898f047a3d424c7d125122f092c11f8f1291f735945a2814382863e82436c72b12691e9e09f986d0f4d0ebe3c89041114621b4c508d99075d23e6154901290db0a9c6e547dba4a2076c01d810e8ceb443c12491368c07424c4e390a487071cac3948382887b10f420443af875e428a1c1c6750c050ab61c182ac8f4f50ec9cd411f823e21ba347c6130c2a623461545f5812a5ba22b6d13b214e09248c742fdaa4617d2156cd6d212d0736b1080cb3041047e17e87db0dae047c0b782ad000a0c5438b87a7027e301c2818131110e05f47c5879f103e023c2b688f91f0a34e42358f8d03de47fc3348357039a1a3c129825b1cca21b47c38f990f765b4247cc24704923b349438f968f4f17ec22b850f2cee11cca39876932065e7cc748db109f10bf600287db257a0ab408f83150f4e0184961947305fa59dc47c81312e4e23ea47ccf891f1608f476647a7800a0dac83883150fb623e424c813f0146001495e82ad0e56558c1f187a691f72d2c618941d186d1e9e3d3813131b63e2c11d8f888f4f2d2c3d38c3091f3047c0b782ad000a0c548ff834724a2060c6d489350e5e1cac39489171bc649a447d8f8914da04c45a588f9186d245e0c18315023e05bc1568005122e23e45a4493586d6263c49a9038931f0dac8144917800a0c5411a836b122e4b0c81c9251126b08ec8084917846a0ab400283150e5e1cac39496851a6601846d4926911f629b461b83e30262636c11d8f8a91f7640c93d48f98e12540c19387a9206a1f64187823d047e08ec77547db855a0c545a49727023e001418a89d902960c9c812946f186a59bca0e8c3a855b0cbc00283150fb6142cae595f106ae032c8ff8087055a2b144f58aad00e609cc73942ad8fb6142c0028357062a661424881a302ce0b7caf880cb2b9612e415688f9186a4914a3c48f9a3fe12e418a813f000a142cae588f92b9a280a47cc0871f1639cc0988a1e8fb71f6c437c315157d1f6e18a8c09023e05bc00284ff08de20dc957817d02fe04a43ed886f00951f6e00283150146326c03096952d090ab618a82ad027e001447c8315000a047c197835723fe1f6a47cc04b065e21be12a852106ae17840d281a723fe08e42788549206d1f6eb1c828d10de1f6c81a8307205d21be80e87db975a58841398a288f97001403047919dfe23ea156c005062a143c35184bd0932270480641cd807636d4af386f6817717ec1f740838a1e51cca55976a800b020c18a8005131e0d3405d8d671096316c0e695e9126a011417e87910dee32843b4975305d207fa0e6c16f039a323caa08ca1055a19dc44342ad92fa071437b92bf0af216f4a1d8a8b278d07360979473039a59dc47e87c31942325c33b84ff262a0ba4156879e8f87143c23b4791800a0bf443795e9062a39c4085813f09764f1a350c24b21fd13362668fb5223a0a8c88844cd899a3eec14d9116899b0aa414e8fb286133ec41258ed084a3443478e824b2269093e127823d048a3f2a127ced3047e3b720ffd0631e3502ee0ff824f01760c240418251035606bc5ed8a4684a302ec1938309010628140d88bdb16b902ee1848083147a06c40d58c5316aa04bc05d424f861202a406e8083000a0d3418a824f04a257a449a804505fa1da437b80b32ea6315c174970684a3093c4a48083061204bc0548315000a212c0e2834d04a209cc13d8bc100d21a843c88c57046a0ba461095631dad09467e08fbf1da60a746cb8fcc849f0c240548083025e05e43d087c301ba07fc18a8005109607341a6834904a213347df8307049d133618a8349069a0014041884b01ba0c240548251025e07fc13d80690f220c1c26695631da91e4600283151dc20374ab080412b3654dc2bc8011012a59ec7b5808101ca399a266c307047e3f5a128d5e9008a0bf43b480b32ea61f2cb83829d122e3c3c11f8f3883ff0c2418a80051096020c1a6834903fe02a4128870902de04bc0bc879b0fae0c3c26695e905fa364411f8790899b3f1476d823f2ac63fba21cc90900d10adea55931c84a304bc0bc879b255e492c41b960516aa06bc2378c5283ff0c2404181ff147a06c40d58c5304a22d520ffc30902de1c240ff831501060d2409782b702f107fe1848315000a212c041834d069213340ff81ab035e28f4523870902de13fc18795b7274507fe184808303fe2d5451e81b118a6094627f956e83ff0d241a68083062a001442584cd061251cc384816f061e1f6c3ee87c30f464fcc128824b08721e4439797a508ee07fc5ad4791a33646cc14e91da887300141a4872b087257a47f7829b2335094600281cd069a0d248a582511b2217f439687271b91133611e82451b221cac8b341ff82de1c2409795030f521f64187823d1f8a57a46c84083862a0014a39898f06122ffc6088083181a59dc60381ff099a02a451481ab204a2d22266c349062a263c002830918222ffc0418c0d28e659dc0ff870902de301c281817f056f1e6c3eb9697061d07fe60389d7027e5a92041c16f1822020c1938b490356) (ReplayFast.packedGroup 6 0x153c0d781b1148a01a4947848d088a2c7405488491eaa54dc04880072a02036a58ecb9f19f606c452281af163a153c0028b99121202a460395c7173a052c6234c078f365c5c5ad4b99948a2e646a78bb5ae2e14143cd80f8973f33ec0d88a45163a153c6a8844532da48742468d25173e473420b95011a6d2e7e58e8cfb035e2e7c0a5854f1aa2242459181b1148a001462380a92b8e1e6c925835b176a525258ec54f19f601a4225c44b251d21268e68f8101d2458a345c66707ce30541f6454f99f614246a9863718863244260921d18aa5aac345966700a20d24522827b002a301c69c8b1c802b1304b7c86cd109200542a781c7001a071437e85d9010208aa648cad519f6354c6488c071aa926b606589ac9aab5804522827b207d301e0b78005069206c40d78c07148a09ec699916b173a0c9c6aa4c9199f61424b0b921d1ad22c8458285a71ada14d4b008411085a32445224d6da43a2c140d88a4504f6108c8bc842d192135a6b93816f19f635b4b008d689ae364bcbf187229adb05bc0d88d69948a34d46464d6782f235969f080fa9aa7417467d81b1148a09ec8b14d398a12487462a9499160a2c44208806f06b602dcc084d358e0e34ce282992f272258ea691c2f706e933ee6218c8699c72a84bc48b2099232a84582948f16212c7658e81af15410fee27e870707f5311e6aa946f1aa5310e3fd8ad48333658c0cc4c3786461b12618c4ff2b8930be054981c9853138c27983e8943f4abc07c47fb8ff61f3462847fb98a21fec50f846f106e4b5cb9384ff00d262046464c278d86614a50fc46f106e4abc0b784ff184e30a450f80f91489287e0d580cb2b7605fc05181cd0226030421880508ff7314431b8c2f0c524f44198875309c613cc388849b0da653c4028846f106e4abc2f9901b0eae2fcc22484412c1a15dcbaa857907de287c0438e8701463b0c75d8ec12b8e178c01a87fa985f31442378c27106e4abc6148c2f1862291261ac46f106e4abc618c16f32d530be224818f00a256ec0d580c101961822614cb5b283a323a613c31f065e26c2610d81305ad301e38487071aa93016352983e8f9b1f346304c0385026024ae24bfd800a0d5a5fcc1f903ed2fce302993097df62e4442c16909fe22145f5d21300d12b662128ad8976f4abc06b4bb5aa4234da4e0c31f138205f25a6c2eb2f79170e22085c2969720dcc654b478bfe3fd25a2c0cb2b4e280e0579412825b1b34c95874f0c6218b4388812c93cb64bc034407f80fe05924ecd63b09b264ba1a7c1ab069d27060b39342934310845e545a584f602a4791412da5f6222a052d3650fde1e2c3f69339050201bc49f936902b603ec1cf85a50292053409680a4932309ec0548f2e9063168c7b746c58e0664ec27e84b1258e5fbc9af8835106e210436286c725ca4b5c3f987431eee0cfc2b485e3106124fe0378c9106891b7e36f889c91f70c9c0c848a38a124e72436d6fb10970f6434b47db84a62d023d3c1cb038a465a377c12f1321182608a80370225170621e961f022916de7e09153054644ea2bac93f22363c4412090ba8977279490143af968e431a1c1c25b32710c0618082ad0492417a180c299053a5a720a1c143232642c415391a4855b3bd484a824b2159050e4d090c1054246f2042c6090fb6280c3e5860d0c120c541808383010a047c3ed8a0321b6421c150829d05460ab40a18469007e11249e5813b13b212ec1d743018c121f6c0028a0310d90216304811f0fb60c5450180850e5663cc3c8908710961bbc156829b11f5021630487db062a280c042813f0a1e4d2c1809715089218349e589d909761e9a180c60d0f210216a968609023e1f6c002831514060214b8a838311460c04375945f08e617042db93cb09c613cc394943b001a0df42ba43afae2a007ca1d93ca8707270414740858f221cbc394865b168a0ebc08b811306021bac02a945f0b6e0214006800b051a0e0a5a2c051087a1474066933c93831c349e546ef86021bbca96484b8c121cb43939715062a04fc236967508920f9c4ec83c50f4d1f6e3048005062a280c19c863701ba51cc4258b451696427495f81db2d0a1f6cb7e803b0cbe098c08f8bb7169a09444e08bb521fe0a8c7d849c193823c325dbc24f176e2efc11f8e551e0e3ca42d78f2c977f3d941518f38976f08f41229143054646125a5cb4b044e54b25a6cb4d220e00c45da910b22123a44870856b07322ec25dac24b226643945da8e96969b3c647298f050b5e3c5a5a5c609168a00145018357169a00ec08b810f1696196c12f8230969b182418a8b45140657845a5c00525852d1630483152ac215e4a964609969a2d2c5a28041177218240ef82f506b2042c0838bb697735784af38732976f199c332956305ea5bb4b564bb5842a499c3a34bb1809e162cb174bada4ce51b25a9ced31caa05647914b4fb1ee455221ec365087916861cc85a0969b2d140e2959916965b4cb8a85b928764b825a5ca03131f458c111c98f224d08162cb805c83f307e41028223169645540f890f4969707ccac241f9a182429410881f91d0e088c841420596963aac1028ea09697082caa9453b8a7618725a3d121047645625a2ca031683449cbe39162880f0d8c1b2840700a12ce611396d2958f02549438a95b1d21cda545c60d0e6528de08682309407)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5ec1408c5b17a24c5417c879f255e1bdc40293390fd6168c2e983450fbe31e20aec15d034611ec01c8131067610946e3433b85020cec5ae8d9d1811057623d895d126619dc0ae8dc492bb25740e0475f8c2a53ea0d1c03908f6068c3af84250262371e05482e48ebf0cec2818131322a2d720d1c1c10d4a11ec6e2895d02bb481442087f310724ce441b92af094a037419c81bb0502140c74198cd0262510c47097df063e0b7c0b3875f02ba068a4aec71712b9371601c8dc08e0b0c8c51e447b838211ec01c92bd09820ce46d184c10e0a28f40b79443110e1e6c957867725ca1fac52783230e120cfc3a082df314d11ee0e0847b148e1d6451e447b807204c438b85031b8225749028837255e16d4a2193d902fa05e404784d701460d9c23d8c4f12c31444992495d80723704629896112ba370e0b794432b420c8c38485e9910e1e6c3cf92af0fae4b9440f87eb061e17a41864dc1992e1d6462d4da39aa206ca0e0c0690382368c01c8503149a31640b78ca31b6f0c8c6174da39b4636646db415d828e127c0ae927d2ef90ac6381879b0f4a0ac26dbcda303821bf451e4da39b4600e462d8db182de34d26d1c1c10072293a6cec325026a19f215ac50905691afe21686be8703140c1c0417b85d601b40bd93649b331c0c0988ccf8152333cc974381910e0e041d14d9186462ffa601c421269d25de18d905c8ebf2f0450c8bc90646300a2c6d2af06bf1facc03433b9b222d920e0c58d067625dc6cc816f28860c8c38495a1110e1e6c3cf92af06be1f5c972881f0fd60c3c18681c10bd317a433486c78956140c3a0833f0d8e1d7a6ccc58d067631644bbc70312ee34de0b7944306461e6c95787a50fae1fac44a830f068208fc7fa49778a0604c4c8a84c1316a2d5219dc0391946163403484c100720cecc5a8b648b1b16344bb897b992a481441b92af288631624bbc97700d11bf638185030df925de38185031a6e314c37ed44306461e6c3d2827f05634b9444a82b10e85163601c858c8bcb1be493a86fc8b1b01a46518d37192d14f60e381c504551466aef8466867705a428c80390a06115409884ab28fa40940a5817d0cee19ec344897b12ee1e6c3cf87a10f4a4ce440f93cf112a4fac0ae808f0bca0b7c19d82eb00ca0d9c5e8930318f20e3c1ca8399104a19442c6853c9b2b051c6394d91ab1a5f0c81247b18e061ec26c6c511062e1cd26adc68d1ab51abe357860f278d361614080689b07470419d91b09ae301bc20b8ebc9a9f04c4281944302fa05a45b94b9988be1c5c346977880732e6401c89db204a2d825cccd711a9e01a419a803918ae510c3d288951ae205bc443867712de25b42819881193e1c2c2858b992c9135fe284842d28c135c601c89cb88be315c4e59442834f0cd40d3963900a20bf20d3c335081e036424f81a6834b0cd40d281a709ee127c3a74d55843a338e19a826e93974abc41b89ca92271d4c3a8849f322d00e601c891309821b3419c98d325f2501a489c03912261b344b3d577063e4092489c913007124fe0e5800d003e071409e82d89227634c6718b5c906318cc02892fe8b774cc4a8d427f868265143f54039922600e419c827f036604c422f8f9d027e35fc82e427f8d9a0cd4207875300a218c4316806904fe0a0426086cd0e9e138c29784110ea6184c2dd944302de1e8444393cf0cee20c432845bb89821b343a784e30a5e10441ba89452df24bec16f8f6f0b4616ec49f8c4c84ff0dd451e9443255e1fac45796f905be0be41a2827f143100e6489803919c600e44b34ce388de563441b92af19c5259e629896716b91f7e9a6842331d500e63668185067206ec39e833528fe103c3a787532c7213dc38881a5052a097419c81bb209200e41c58c5900d2314c3ef8425083229523efc1310a06314c499948b05ca1a2401883690fee28f43ef832d180500e622980391a4334846aa8cd4807304c419c81bb08be3e4c09e80392efa3af26aacd211972348420a8cc2922735546b881ad122535fe16782c12e6935c66b88d549ae70334c454d719ae211bc41b92af288601a469b947f18b134de237883702624abc96b8d369ae301a46b8947f192935c62818c5328861e9444a98809adb033497b4d69850a09141884d559aa60ce40db986900d1354e2608d51888e65b269bd3d9325d33ee285951d0e161a94b9a8f6f0e620be43b14ce3a8862d52623cc8b0b2633ec6718c471a6e353e986848f251d338e6458ce3188d34e6282975f280603e2692d4bb2b723fd206bc50501ad21deca488768b27164c0344b998c1e1cc22c9cc8b188e0bbc69285931a722e6452293650fda487499c8c6f05de21fc24293689733142c91e81ad19c62e646374d39988e34de1778c51254a2d6a692c0691916311c1778c8730b211ba4a9c61312a5324606c92388b27322c0348c8d188e33ec2c98a4505de25644aa80a5243a31ba2c9c2ef192225ac647859316b5338e6289935191d324662897b716b626b619a89ac8f9b31443e68c86988f036c6304c43884622744028c06814b108c0524c15830a06cc77e4c07896e01bc9d24b9f8a0a62049d98376973b1204a794157b1da055c9ad4b99a926582258ec1291131212619795f081b7036c628454f8c2a35c206dccfb01b657342a7806881b733ec2a781af173e01a44848ce319f6) (ReplayFast.packedGroup 6 0x290a13fc3392cee1a8c77283d72bba1cc491294da826f2424a3f8c8f148a5ccc628806906460a04a7d8615085a31ea052c17b0346029413f890902da2934651981918b20c8c09b82e3181d04de355927f026e04e4191897300d2548c14094fb0c261854c9f8c8284ff068c052827f121205b42c6870300d20d7c2f3840117fd179e2f3838686bf0c8cc71835e8b1b1b1462d98e30fd601a460882810b191b16355927f0252316c96f87a5112a1c1c4f242b18bfe01a213fc1a31212068c0b6817b04fe04a493f86ab025e28a213fc505149e28f4382806925be0ac413f416d8d9a0cd41ba992b0d56536c318914d1edd029601c8c8d034624240d18c55007205ec52280a50e0631440348c7b06460a040b640a580a2068c90e803902f629140d18c8f12aa255c4ac806918de0cd4b7c82df0149179e0948cce880304bc66743bf8846153a0d1c17b0072068c20083bf0df6179a1dfca470e2e0efc2f3847302521864595895f05be4f6c03498070fda62f4402933918e201bc2118d148803068c0bd8039080224a42f3833903761b1437e8c588d8b1b1437ec0f30d8d1b164a18947128a25243628387063e04e409b82fc85c70b8c0978b2a880305ec0d18619148e314c64a816f0a0a30ba1fcc4bd0d5665ea0d1c17b00720ce40d183f91222100435184bd149e1d0c62d440186720fe44888c96823b04746c643f9a8fe10020d1c17b0f9a068c37e84bd149e1d0465187430cee0fe4bbd8129095a596c63c474389fe4cac993812918f21f5498a47418f9a068c62d46fd8f9a325c0d1c17b0e820ce40dd84ff0d9a634c2078069034661ecae28837255e1bf498a81292cba0c6c82a46fdb1a601a427f95c510821fcc41b92af05021b342078051128a069c1a2800700120b8c37e8bfe83471b342078051066a12f451e8a4d115e05bc0d383a703461d523a0c17b0e82634c19c81bb0e860c646c290328e8712f4355895f034e04e49954741948e05ee486817a8d8f0c8c27f870932ee4c520bdc0390d8e0c340bd87df0df711bc41b92af09fe11cc094931527b259dc1b384bd0d4611f40a2850f06722264409894508de20e4402883525ca12c427f93171d061d0c3a082df05d61b0424093530df62f0403485a30ba6190c1ce8c4c913325142399677008e04a425e81450d46115c2908147093e521c44c82df05d61bec5e085bd0b920f1ca6b47df82f61f7c494c46f106e4abc27f8929025e0b8c0be931702ce34da494cbff125a24a461b8c0e9a6f0ce418f8d911b2a4d0a3efc30d097a05ec27f846f106e4abc355847d10821fcc41a92e509620ce43ef8403169a2f023efcd4d29b64d0c360831f0e824d7c3848c5888fb13940b3985682f70c340bd8473025212f40a2861916560b7c629895f0e124f6c03482792546184c30a988d18f905ee0bd861918a630243848d3682f70c3464a86190e06314c0bd87df01e611f20bdc5050d560ce417c94db0d82520c44d92af02f5353624f94da96572cac23e4d37825e0b8c23ed2db067e121423e93d6978f102402847df85d62f22363c90d0d8d047638784730d4612f422b900d30da0474a1d93370b2a1bd2363c0390d8e634c3ef49d398b62f6c60849cf838e07241334911897a11cc35185110e164fd4a148734921f110cc5b46c78d8e00e43efc401192e13fc2378837255e1f7c094812f070e30423efd31518b51b1e01c86c68f9b00e42f346c78bce032c36346fd870e04a49d4931512891b1e77284bd066a1b3448983750c621aaca6d86f5264e17622f3c3390f9911ee2f6861088031fec6a6430d8ff6321a0d1c37b26022f1a0c8c367139d05761918c56807305740c880390a06068c62b40c780a2031a0c8c19100720c9481241918802064401c815d0a0611ec4e5890f12222dcc4ae8d4f0e12221c3cd879f255e1e943eb92e5103e1fac44a830f061a1d0c1a085e70cd21b1c11f8f7688f712ac3ef84510072145c0ae850308aa032c0d694330226327c05188cf18ae1e6c3d2816f08ca22541b3850913a506460c8840182ba292a0c8c03902ba1bf438b81911396243c4888b7312ba353c384847a83231f7c200803902ba01a462b8c810646510c9a481908dfb00e40ae8d3716e62e8c37e8ba69a6f25ac3ef4c218c561afa4e9c7070e3e20ac2fe89cf877a0f9a4e5c323064a2dca4aec16902de2dca3efc15d139500e601c815d19411f660bc83670fbd18661918c52867b275c1b2959700a105ee3ec817a82bb0574484815d007218642818131067a4b249028677106e4abc2da808f06ce1444306895d279525ee33b9642867b325c2558339067a18346048c53062e4e7c915495d89e64c841f7433d8d4a655c6298bc90646510c175833c8fbf028cc064619807205746e0861912f6140c90288370b6a023c1b392af288604c496b8ff502f2028c2fe980d0e8b02a451e46198072370430c8cd913a6273c6e146198e0634dc629417b863605ea30bc6170c3217ba367d25d07d505ee0b78709064605ec98a45e9816a109481d458d85c60d1223dc5e92b4105760ae80688677359407c41c18e8a1fa20bdc1291841057623d81c1007205740bd845f027e04c419c83171fd9068e0b78db682f704c4352850302f6068c19d93150646163219dc6a50a1613044a4894517820be437c86f70d9e1b2c2e495328347)) (q (ReplayFast.packedGroup 6 0x25c40a447cd8e86128a328d2c5090a4df20a4c03905de04c428184a9281a0d142428149029a1fac3f6937d255e16d499c94050d0a05e4047815b073231922abc4a30e86328a251c0a5023a311a189c6150ca2218440592e51911047601c82ef023a1d041898b5509461ef4358932700721f3408e87410d860bbc4ca8c4d10fe28f208ec03905de128c3de8557023a1f749528b648fbb128c2ab87bd023a00e425b82ef309e04a45bb9737203d155e25187bd023a1ac499389950f9a00e41778a4f0aae31e23eac5a7171d1f3e361935b309a220a3e6d02700d1155e21185568f7b029419c82ff00720bbc19c83172361131626281da8c3b163c30e427f815e09fa3d8c24b1de11d9e07f95368ebb5bf43ae44658a0611923afc497206d080e10198ee8eaf0964afa418b86c6062a3a4c0fd13911d0e63f80388e8364d401c408f8a06023a37ed20900711bee06d8af68deb215401c40a58dae029230fc6230c3e189c028855c8dc312cca5846c7883a5362362c4231a3d131615f84c486870a041a144658956119233ec13332b9193620b948e8bcf562401c45c788f200e2251c4a32cdd11e636b833905fe0bbc8254325acb60b3c9934313807212dc0b48313064a19dcca884788b3f0fdc83b44a3a04e128a2c6c31905fe219a2abc0390a0e12e4bf044a380d200e42c682ef0aae4d943f688452672128c2d38c772cb64c9c09498008aaf00e4177858d05020d143f684a30b4e1facc71855718991636034858d035a29342c681ad0aae290401c82ef0b4e128c3cf859f0b8e612496f459f835a28f22c6c58d00723164bdb8b628b1b00e42ab858d30822d622c6c03905de169c25197588aaf00e4177965b264e04a433b87bd260d128e42295d530921b8223fd47311f903de17785a930ce5f7a01cc0f700710cf619a81a282bb0cd4314966110ea244a08ec6970d624efc1eb972081ef11fc251833d023a12e494780dd014a328462b806902ba1c2407b82812546184c30a994119010cf608e80a5097254540288339067a25b419b44d58d665fca251c0a5193e029462b811d09721f3c6d8847e893f4b94c7043cb8196273c1e5447f814a292c062811c88070dc42ea41978272065a190d65710fa21b207bc11d09724a3c052895d067206cc92797f7082211fc19080f7093e100c547449f8ece0a0453b930f242223ea07bc0a5150e03dc69d447f814a28445d48ba31726272c140875e88075cbc6a144018252613a1afd2af25ae05f4c24871a80d7141495792d700d64ad219ecda3255909fe224925a82f7028cad34039814a00e4645411d82f60474052827f080632820c5c5450aae0cf20bdc18b014a04740bd8339036e0d7c27f8a4b08de20dc5db8b6086bf13fc052846f106a20dc5b0924b255e05a4a4a817f016a028cc17417b82f609fa187c3350c52032c489417b831604741af942b061e05ec11a83a7014a11bc41b895b14950c3e0528c9e82f705bc383817b061d0e9e314899682f713fc01c80a5188e1f743eb931b0f46222429492df25ea128c0bd435f82de047427f8039014a311c0c58339063e276c314942b193e11bc41b92af25ae4bd433b81370eaa13dc48c83a6866f0cd4b9f430d87ae47520d1c7572c91062e08e80a50316653c9f7418b831602945b0418b80d2062c08e80a5149659cc62b418b823a062c0528c5717b630320c5c11d0346029418680390b260cdc358850f014a0d7c62b832303150d7e0528ca0866f35842018cdc861b029408e81a3194201a464f82e18f6211ba0d1c11d0196068a13fc0a518ad068e19a84ff007202942c9891318ae25b431986310c5a11bc18588370d6614341bc8fa2831713fc90982790fd63a0c95784a3181504de247849f08fa4d0a08ecc93014b04744848137023a029426083391b4659ba09bc0a5023a04dc26083391b464af209bc11d007204dc0c598b902d232340348c8f288a225cc7287a90c7a4b5c7fa418b831605a40d18677191a3144ad2944483475cd416f92a518a1062e1908c50826f029401c8b5a823b029409b811d067206dc19c9421066d047605281370072062c18681a306be11cc094827f064a047213fc4ff04fe11cc0948069182220f495787eb106e0b84618946b175e2f44527841918f24cec642435f84fe10020d1c1a304ff59dc1b084730d46143c25e86cd2a3a1c2ca6087490dea17ac95c93190b3e61b42ae418b831609fc1af84012e6e2212200cb6508e604a43638b5486bf062c13f8bef16b509fe366870b04fe11cc94b82c126cd09fe9e4831f1362062e0c58c8703472d74be18473025201a464b82790cf9062e3858c8708e64d9c160929882f719dc94d416d8c9a204443184d5266904de09b80a502da05ec0a593ef18e6352a0bdc16d16c62d54ca18b4882db2d74604973918a504de09b87cd014a05b435584bd08de20dc95793de82db11bc41b92af09fe2d540799314826f1f3409b8c950d5612f42828c5306424a6c4464137814a2d7208ec83d03164abc23f8b4a814b00e40bd81a3014a04dc48483391d7e142c290816d0d463b9408e416d82da09fc13b8ebf08e604a4b9984110a160ce4c5e835f0152359c037894e86bf59dc23986a31dca0f5c399873128521c3c99b929685c702a46b3427f9d7e142cb998a4f115e09fc3829733147a01a4a7d8615085a) (q (ReplayFast.packedGroup 6 0x11e60b480b720761e143c39513255e1324b1d40338066001495e443dabd2433a207cc9f2f1231621d0c2e9194100ce019849908e659dc35182fb26320784af14391804a319a1bbca8f15224adc52f432dae2e6382176c2e919250a26bf994c4850f1a8c09f427d825204c4c4d80da843f52b49a641c3a8a2324a0bdd5d7276a336a0b9c0db027e058e0988fec829b1c0c3838ce4828f0094600411d89561e5a055cfed28223ada052c0251895011e0d7966e8073009463440338066036a012c02500720bbc0528047023a4bacac685e7063e311c094850f01561c2c3de86b130d502ae01c80250296047437a883926721edc17788410fe60d140b484ff106e4abc0bf80eb067202ac0c281b7103a1f4c527411d81560094be08038808f00e401280ab067206140db8efd02d2011c27f86f5106e2074957963b1499011e0558039004a0ce40c281b70511009602380250072047417792eb063e519c4334025823a00e417792eb004a5b5a08ec0ab004a2d72023c0ab067200940db8976804b009401c82ef008e047437a88410fe6051ca158854828f047437a88410fe620e499c8837255e13fc01c84b705de051c3a0906d2b7a0d144be881112f20c7c05180a904f2293c03480cb02c6569a0a3c6f510821fcc41c9339108a20dc95784ff0a2600e425b82ef01560ce462d8949128a1b0c17683772eae4bac1a28bc100d20c7c13b87050196058c0a6816709a64d0c2488147093a1edc4148b5f072231320a6c17b02fd0476023803905de02ac0528651066a50ac629806906ee09e43f587ed0fde4abc42293cf2886311c358932718e24d6c2d386c1081e1d4c63e86132ff9011e01c84b705de0ce418d804709fe1bd497588371072210418f92af26721fcc1a2811d05da09dc3ee86290be6062c0a68c59179e2934ade8163019605ea0a6c6f51072211401c82ef25d60c7c25b80a50e86311c34f8874823b00e417780470dea20e499c8837255e4bac18f84ff06720c6c25b80ab014a6534181905d0376032c4e787dd087a058c08e817b2b79047662d868518b1011e19c831b00720bbc05580a5008e0cd40b98c5312be258c64a87431a722e7c6238a4700d2032c3148ce3023a143445d8c7107422f240f48b4514063d7c10f8f3f2292091c859411d866a123c24887f50ea9011e05580390b8e336c30c82ef067e1fa464b948519290096012811d008e0cd437a88410fe600e4177837700d2519c0a6411d804a011c37e803905de4bac6c889d2808f02ac19c81b70072029408e40258156302409786510e7a0ce418b803905de02ac05282ff08f209f47ee81bb066a4c6406e80cb02e6469c8c68f7b0e9604ec0e18ea5004a00fc023804d1e7e46a4046835d017a1df43bf875b0fc60a1c1964651815619443a08c9690fb05bc4438c468d0b00e437a8839108a20dc96b883525ca1b0c34285a32ead05ce0a781732685171e3a085c690eb00e417792eb063e1bd441b92af09fe02ac19c8875026e1d3a34fc6770d3e1acc371937b10621b04bb0487581560ce427184f7268600e41778491028e2c7499446fd8dea20dc95784ff00720bbc05583392b821bf40978147138109f6055827c82c7019403d807702c603040a3947090cf1bd442087f310ab0b0c1a24813889242da408c03905da2f423eed85500d11f3e0ec85c50b0d1f3694e80f88d0b349401c46518156314a2e3c0ab192d16362c781e730c6186a2abc7490122566c11544a38a1a3f42232c0090fb91136224860d0cc109f619c81b70b8d053601c80a50672163208ec33905de5742055c11d014a02ac62385030aad05261ee8f5481ef071484540ab829202ac08e80a5188e1cf4b6b84a2815704740528c470072194434282ef026209f422684a901ee09e41bb940d0fd61fb40a692af0b6a4ce4cbc8179011e056c055969288a31054189427d84fa01a2226c03905de09f422680688627169c189444d8f9e00e213ec27d023a0294623850b0c1a111494795cd092219442518677063e4f2c27984f707820f9c0d480430ecd052601c844d0292047405284510b260bbca2192af260d11362288068829300e422884650f9a01a413e850b029211340529493023a164c09882ef0ca219dcc6c88111ff246dc160813e9023169c5b447cd96ca1196228827d02921f34ab9827d0a1648f408e80a50b2600e409882ef28861194a1a8c790f3e0e64aea47cd829206b413e974518b511460a4827d08a25d74247942d029209f4a198b6482931f3413e811d0072029419c8c470292204c408813105de510c23293d5286a2814034879f06ce1214032930b108a5754247849b26b6168c1db8a4090231c2c4084813947a052608e80a5188e00e4409885502911abe357833c90ab238c0344149823a0294623827712860522409c27d0e160ce4408d41520c11f36527811d014a311c281803904ee1f3407c92af0fd6624a3e6c993029119462818651007109f63e6827d0e8231623efc4a90d021462251c03902624aa213ec4a30a0609f42abc1690fbd09f63e68b6304fa26b42ab47df82624c4c01c84a902625faa13ec7cd149a09f425187df2fd240923efc27d00720ce406e8c148fbb0f1ca92427d8946155c3e68b6301ba1f74140827d066a316401c8069179e55dc177943509360194a9f977e8ca304c417786508fbb) (ReplayFast.packedGroup 6 0x15fc0e283d707ba47247aa8223005603ac2f8861b23ae195c12e8f81009a023405687790eea495c3bd926323a2164405f83f304b60c2a30dc3dd1eaa03ac1eb91c900561e5c8e885ef21f6611c3dc8777015a022cbcf45ef8afe087408d436d805607bc10e90fb009e01d43b5876d0f761fe41b4853903cd080e8b191d504060d761258f54840747542b88eb722c63a341b691cd06ba095c12d90fb0bde47443a396b7040517be2bc96d316725584b5683979b062b3a1aeceb706da4734078864923ae178c1ae925503de0e5c8e8856107361e7442688530f76205cc2399270f0d0e5e0f780f11672087487d98470c3a1eec1fb87c51f020a0c12c8d8286db071475b83d923920d748eb85f704ae097412d90fb1f0216bc07291d10af21964b698b390b22558418596ad1b0610c451f435da39215ac75b835d23a20854c82926330e21e721aec5e30c7a00ac2b5835d2da62ce410e91b121f606fcc23858f0f721f042f788470ff21f9c300836906da186c33d83970a02056428c45719d6e1f748719163219e081c01483dd07c647348e480f10ae20e541b48b4110021dcc84780751f02013c3db47978c821e5a3f5cf5523aa1f8e1259162820b041482e47dda2c6628c8ea47878f0e43ea3e9c64b17591ef675b91c9320a00ac2b2908f2c565b3a30ed84730c618723dbc25521f51e7631c96cc8f2f0854075823d224e009c1cc85652d9e2ec442990fb0ee263c43c3c2551f011e161c9856524b11dfe07f905c8efb27a40378ab48eb71bac02f475593f201bc584474ba8e647223a1c3350c52244a34dc06d0d351d06b6f8b008e0b470437ecacf2e762b3237ac61515bd1b7ec8291d08d470c0c8d8469b80de2f92268caf115da2b8cc9d84d909a11a4e5528aa70b4e2a72347ca0b1422169c5074619864664ea2f3d85b15c20c9c58045e18d024e4a2b3d2cd0fd1136e5b4806f140d11e62fd83e707da010c1be8541250911467c58f8504923e5a21ec5430aa21842214c5f90e290e86361870311590c862f0979e85db1c246338069299e317a10fd2552da60faa0e9d5f907d60f9c276879c8303140c9c58823103e1e94447818109b256a20c8c36b1f2d05ce03784b5100a4ce410f40c588aa023c0c884da815732a46578681196100d601980830e2e38c47178429015605cc09f86a730da117c28780c512720c8401f8a03177252bc09090cf2332074c1f1927b23921c9401a869323b1074e8ea8ac7326d05ce0558429010600cc7f6813102e6143c0628c3f03a60bb4ab1830da50e2d02176c733158e365c5a041d39fda04c40b980c5004a30640428c3908e630ec25b893712721a6c0e9965b240e307c2d391d10b221a3c8eb4173804a05cc60b40ab8852020c01982ed025204fc3b494c71eaa02a41d08a3314765e943068697243a433c51a83d7085a02ac51782472cee28c4228924485db3fb4098843d02e60bb451980a91eaa596c186443d804a30641768c168853020c019812f1fda04fc2878321007e2ee45638b4086433d5419083a1a3aa1ccc126843c86435e9487141d38a1e30ec3618c392cb6307c2d3906928e61f0c65b86770dbe30aa0e1d0331dd2091c80540838106070c019817303a6046460441d383a628cc0548f55061a0e84b2d430d9466307c0378eb7048300dc64c41d38d2e11fc86782ed0ed2531c7aa824d0482074c8ea91272e4211142f8949a85db11fc86786972df6074c4368f5483a7093418641c3810600cc0128c190386031409f8163182d070e0128a2d05da02a47f68f550262305c08ec5090641020e0198e2f1c6204bc7f6813f023a020c8b181c3219e438c124803f23aa143477294af08f5047608e80dd006604bc7f6813f0c6e458c0e190cf21c6074c12491d50a1a11241f183d5239a41748e48f3708523ada0e1c7692f4a0114ba98e8c810700cc0978fed08f232540418033025e3fb423c81c2810700cc0978fed08f2020c6ae411d806604bc7f684790ed204fca638f5501522a1408e8ee53156438a23cc769027e11fc06294c721c50bb609f847f219e1a5c20884b90ed20094a638f55015209345358a69243a4a3ca8a91d50a0a50445308a6514c60f5cc82861506fe05b20bdc0372a11020e28282ed192612dca28817a806700cc18e811f028d00ce18b812f010604fc2f383170106036c2558033192e565464a4083862e00cc18e8479097a126404182fb0acd11e609782ed192612dc30c990f08f22d74bce901e88f30014b1c84788c3300148294567869a186480a449d83f6420a23ccf9d0de2278c09d9015007e61821d0c769298d04765419451150100ce09783a1006611e406d813f093a04740d88f9c823b583c097834d023a3f947e782e716c629345e7947d04f619dcaa78068893b06bcb074479874200cc260812f0a0e046496e86972cce06bc208849d0ace05a4947951500d211e4282870310ba4e44c3f447988f229322b3cb63140a1c0c6678438893b11fc2838ca3149e2d9405480d70f4a2254190849c874304bc35180db027e179c255951f027e04bc35c85670742565464f46a389720c74002942487430e845cc8d628d3f091c6e64685804a2f0a328c11f063918660e78bc88bcf00147ce432189720c8223cc4791905171e2288c2c8a9f1c0c2a744d38846317224ecf031e8e3ccc15382490e35)))) (q (q (ReplayFast.packedGroup 6 0x3d541b783d7320909968b1800105f608ac29e82310b7a14741358265044514762f88239003a1e9cac9439984be0d52107c20f07310fc624783f080bf5b9c00b8597251215cc2ec84c3038e17ac84f96c300bd10de2f585731eda14742ce81c72d221d8c21b875f0dd510de21b94a509861e1c27085648dd74a243b1909f0dd61bcca2e474b8afe558c3a5855c8f4f162c959888a8f3334240128b2c8eff18cc02881c90f311de615981768eb70cc41a8863300a25c9c2b981a30ef25a44b5691ff2f7261b43d3412382460a32132c2fb06a209942f5875b0a7a3db42c583dd0f0e545a3a5d7db24e10e668e58eb10732470a070c74b01c21dfa0a7c14f2d151e1e1b18365178d1d2e3a58ec88eff3dd407191588e973c940748f4c8e8f004497146958ae6173c08d40e181de03847be46019b7e37b41238d808bdf558cabc96d48bc73b647a584611ea5174e3008e9b1e4a03b48ac458d8b9e0bec116458b8d2a49c22b5c57b32591596959993c8ac34acca51400180023a3412b87dd0002158410e91d123aa197c8b1864700d115860008e8d04ae47548b191d70c7a01a48ea91630fe6197a02fd33700bd0d76110826106a1085e335976880a7162c3c38e9a8063001c00880b2800300048ea803122c63a34029835c8407089cb3f4053a1f6475402981ef21f6458c8e8864704063e041248749219e3adc11885af05ea1d2a101c027004a2eb407280e91d6e26dc8e64053812a458c8ea80530c7a51d48eb4053a2c6014c7c098a30fea089c2b24031a3aa458c1ae820323a247548b18647004e009487d800103de00c43ee8e8d0fea1d2406e8bad1f0100c610191d123aa458c3238561004e009487d800103de3adc118822f009e0b7c0208e8d0fea17bc06e8bad1f02097432f91d7133a085c68585e30b1a00c4a269218840747548b1835d23aa458c1018649239a18f48eb80010ad617242de85cf0fba3a343fa85f708621d1c31a4203a2c600042b585cf23aa085c1ae85d3004e00942e78ceb22c643ec8ea81ef00a61f747c082291d6e3a343fa825d0202475c8e685e30826080a2b5d1d522c60d748b190fb23aa00040f7877f0c6e18f432491d7239a16441ec91c90ad61f7411482271d6e4904027802b07161fda3bfd16321f647540298f810fba3a343bf87f480a7009c01281ef00a6092486782291d6e0394930828290033dfc11f8f728fff499cc23413b80820acc09d88588feb0254acd47878f0e45622b8c9f9004a2992000d0fb0fea47443ff916303fa47543ee824b24aa3d548e48571000247323ffceb70fba49540f247f786d25b143fb47fd80ae490a3fad16323aa1fce12582491eaa5b4c86747ef89ca53d23f3d5ab06e91cee271873a8f73138ca7547b789ca54aa10bcd01004a2c920fac5790ff907ce0f98e8b21dd07ce0f981f520f642ca0f9ce7f03e63a92107c20f238a0e6c757420f87260e54759420d841a432473f821721650836107820b041a3aca107d1ab041e3a923ced8e90ea11e6612d81a28f2f086c10c875a8f0f039c7ba4779866262541ba47478c6601440e4825b26fd18063a386008eef5b4c0ed81df05ee1aa437b47758a421e623b9d48703511d6eb7683508e8f03c40758f4c8b17162c75880e91cc51afe339829482f705ec119467ba9a22a9230ec6bf091a545230dc04100920fba300ce5901de3af22f7c733058e2ee22d9c06f17d116c60378d2e8b3f165c379875a8b1f09248e7458b81e203947be456581fe0d62101c58f20e65b420f3d25507d507962d791c8837f162475b83dd07c647348e499050c7e15948739262806306fc31c85890bc65b0490c87b9108e20b433c8600804f458c01381e5006247342cf85b3007615fc10191d10c96077c0f7821b044a43ec00091c907c63d5411180ef04ba3e041dd87bb0f8a0a0c12d8d828003162c3258565072616c4426884f0f761fe40f3800106d1080e10185b3815a07922cfc031239a0794013916323ae02b46da8665072f190c03440ad861a438a018c1e5004e458c1eb83dd23923d54018859f007615fc1118db503be474410d90fb072e475c12e8f81011a038405683ba872f009c2cf81e50afe00ec0ef821b21f607bc1ee8f5507ae47240189163072e3e0404680e12d9602b6beb80ac872f009c2cf81e50afe00ec0ef822507ba458c111967f04b20e5a2cfc1e507e70f7487141e5a2c647541ae85b3239a47541f991d10ac2458c32387dd004e07942cf90fb03fa162c746825d1f02096c07483bb0f821eec41987c50b620a0c1c98d832392089492a459f84ae3a320f2c3f30b66199c8e6916323aa4744323802723ae178c74681e521f607f42cf87491f0107968eb91cd04aa07922d9d1d522c6009c1ae8571936e3a321f9c7dd040736d401341e59f0262241fb8b14804f458c75b857104060fcc8e680f106da3d5411181e523a208541cd80271f0209541b790fa804f009c04698f12a0e02b20f2ceb722c615c410183f3239a0db47aa8027044603c42f790fb009e07ec2d991d704ba3e0404680ad03ca1de22d9c1fb009e0db47aa802701e2190cc2387b90f7e1eec3bb87710f8a02b48268283011a0e547c091c904b249541138d8286db03c41f196d5239207bc015839506da474432592630aca2ec43ff90fb10a608642d991b12b7e0564af48fec87e7) (ReplayFast.packedGroup 6 0x13e036807314e101360128aae804f140434084a925a5000675b800122c6013c02f916300523adc0138025009a01d487d826323ae02348e882150c822f82046c04d00be01d410290fa80eb00a4013802500be3adc8b181fb143a2f7c5f0804d00ea473420c80cf17b901d60138025020a2872026c05f22c600a475b8027004a0004026807523a208545f0864123ae095c29c4075809a017c8b18eb71c6238bc00085972512023403a91cd009a017c8b18029004e00940008be117be2874321841923ae10dc5ee407580be00042b9804d0b2e17649448e2f1c62458c75b8075011b08441ae407580be00a4013802508862872026ceb71f02017c8b18029004e009400090fb03f62f8402691d10776192c1b4404d9d6e458c87d81fb0052009c012805f1242248c0008573009a17ac2c8876300ea096c911830a80bf458c75b800100be013e07580f1009d017e02f80bf04aa040404691cd22c647443258029004e009475b839b19d60ed400083e30445040602f80bf043a09545a040bf811a473402f81ef22c63adc013802508b243ea046c05f22c600a40138025011a098c8eb80bf23a219040828a64817f017c0468255011a08745a0408d9d6e000487d808d03ca4742046c00100be458c04680bd8be2026c11c408d9682088c11381010aad017e8b180291d6e009c01280011f02039402f91d1011a4734325839b14ca33ac08883e30769023602f91d122c63e040f78001011a0db48eb408d811a095c202408d80be47448b18eb71f0203940f78027004a000487d87d303ca473202fc1ef22c6017c8eb804d043a02341cb91cc811b0fcc000404da2c63e048eb80011d6e03940268029004e00947188e2f21f65b2c29e87bf0f7647343c087c505060dbc2f893230a220f747aa826f011a0c7c05f80bd27de5a7c30a870b1a0d017e02f90fb043a095c5a0405f8b2200042f585731f02017c3c38075039215747b692710b16482c911877f0c6901d62c880010bd6458c1118b411eda07143a5405fa2c6164400085eb0ae63adc0728029004e009410185d5080a07247b6851107ba0f5c2b0805112c222da027c149239900a60278eb70002458c02f81bf0052081c10a90cf23a25b542cb86550cb63d548eb91cd0ba601d47c08255044501d6b6a857f0c6e013404683f7017e1e0c40c82230d2a109c1c585da805306fc02f804f00523e0413182050cca09542024029837e017c31b91631d6e009c01280e5045e475c14187c70f8a1dbc3bd802923a263043de4029809a000432d91cd07ee00a405f8395011a01d2117c0e5009a18dc01380250002195c32a91cd23a20e6c01487710f920a0a0dfc04f04be07bc02f9163009e00047c0822f23a206fc8eb866506db0f5c3de41bf845e0db202fd163009e3adc013800100be474410a851d037e02d4131839923ae19045f8853b0752288229dc1ab168609960a584b1292106fe28e91631d6e017c8e88215009e00047c080e504ca475c32087bd144206fc1eb81108a73449c5a0823d2daa3d52132c257168200042bf96d504c91476027851d04bf095412f835104322d0228ed1631d6e017c8e88215004e00947c080e50a3a475c2c486410f7a0a0c3e387c510a2210c29c91cd07360fdc29d96ce8a730f5c000451d80be0db40274405a2c60dbe00083dd04450db612b87971681017e8b1804f1d6e38c471780010b2e15cc02f81ef0422175c1aec59f2361017e027859700be0d741b7805d06da013a1b7d16323ae473432180010ae6165c7c083f7045e2fb491b85d886db088412f835086bb00042b9836f045f087411087db06a1017e000835d00bd013e027863721f63adc01380250002458c0fd836d23a208bc8eb98470f761f1414183a981d60ea2117d0fb1d6e013c8b1836d23a207ec31b8027004a000432b91cd01e22eb41178f8086db07ec01380250002195432d91d706da47321d4c1bf1ea901d68e483e31ea9013e02790fb1d6e009c012800122c607ec03a91d7308e0db43e091cd106610148e883a90abe15f4c8296ce880b00042b983a980020dbe1ee82658752000203ad0fb009e099475b9163000201d4117c25d168217bc11140758002101411791cc8053000482680751eaa00a4b6a90ce84cb3adc8b181fb004e00940008f8106de47442b9826523ae0db48e683dd0753263c08d90e286df458c75b80e503f6009c012800107761f4c1b4c7bf239a1dc41ee8eb71eaa438cc7892553209099600085eb0ec61644911826484070e2c0fd83a906de47243b5876d00561eec3fc96c70a720da2027c04f03de3adc87d8027004a458c10191cd08b30db411791d686db03c429e422fa2c6000412e8b4106da088a101c00122c6013c0f790fb1d6e009c012820323a208bc2f78f5501d611648eb98470c82499a22cc25d131d080e8b1800107ba438c1018222880b17ac202859104cb1d6c31a41e587ae0792027c027004a43ec0f78f8122c63adc072804f239a1f4c8e8853d23ae000422c82650a3914f632187fe86df0e2c1d4908f00564722027cf8106de104475b800108b207bc132804f0a3b17ac3ad85910baa488c31a404f9f0243ec8b180e5009e009c012800123ae09ac1379847250e0c7c19887bf0f763d543c087c5011a02f405f828313ba185464b436fa1f6458c75b80e503de00048e8822f0bde)) (q (ReplayFast.packedGroup 6 0x94069806b243a148c0c6806f0422108c12a80bf006a0b8ec27812904f60b8a12ac42300de00942818255194e0c4e13d833a84ab108c0128c071886200c95793ff02de32ca108c0d300d1081e0988503082e01bc25b8025195a05bc07c8887277a1e7c36e96d8831b00942918ceb19e233a401a8ca502de1534054889b255e0db2080cacf020206ccb3780d300d6142490e818d13f215944fd83a113ea29140a582ef0b4e0e6483586c3292627fa0c6c9a5082206cc1038b0b0f322c5c553806f0502063481589531669081ea12848f05de081cc25831f04220d0c33d8b1484230bbc5848a9d1606159c9b2420784220a0432a9381062504061038697082212e402880d300d6142490e810113f227ec45283a113ea169c177837f0dd2227419b89fe8203081c069806b020a487434b8ad1082212e428482ef02021c2c35697e100a223ac19e4101a43a0404568420793da0144069806b243a081c56d82550d8255a40344207a43a2c2458588df160a0bbc9b287ed108a4ce41038ac530ba1c2c3574255a616040617782550202108c621865482030bbc58a8b1b0d8621fa069c06b0a124a3c30684452b9a12340dc810121d261e491c804301a602ca080c06b088a4a3c25c8509243a040405f8acf0c1a04c41cd88230f4a4ffc0bc816f0146329465383eb06ce29441bf806f082e20ba1cdc60d011e0e8c1b3897a8203009456d802513da01acae6844503724a3c247930b05de009494784b9243a61741cd938302022b9a1cdc0251636105c037928f097211143068509243a0c5c23c827707360f041f380a306ce03ec1cf8788873713cc1e390211d4e05941cd4101a43a0bbcc2e8025088a040437e833e820301bc17780250c1a1fa43f692e5108a4ce49b4815b090a534cbab867708c2168c9e5839f0cba1c0420b86130e7e2c6a035c06b077e040490e83bd080206ccb3780bf093e04c425485d794ce33b467a89a716fd12a625485652f7e29a2254c13100be33dc67789a71701127e57989f115fa2bd457d84a9153510060808c6700d604041de8319080231a402f80bf09aa01444a5833c8803014490e8af315fe236c4f88afd15ea2b8457d8423180e1c1c40192d7011a0cf426a80be820301ac08083bf8c661872080c10506320ef4028802500d648740808c15077e27e42b288a513de0e842d382ef0e0e100452284d506790efe17784b7077e01bc034842326ca21fc2d38b9d0fd90efe012962c877b01ac12fd5cd251e588c0d9406b8a12097c0354205893e1532035c20518d60ef4102921d0bae1c0c0358afd14ce342467683bf19e901ae90e867d017e1a5c2088695147e1c0c054806b10c6226c03494cf2f96194a34acaf313e22bd46218afa8cfb1c0c0fd85012b52222497294bb026219c63a08afa8baf29a46878d0b19ee310c67743bd840a2b3c10284450d2e31a41de8c66840b1424102825f885a545429a848d192206ca102c205243a175c208825f0cab00945878b3513fe2c6c5988c0705de5594404425fa43a0094102825e8baf48741028697004a175c33886548baf009432b80650ce22c3c59a89ff16462c6c59885d705de4f12338c02504bf195c12f80688caf2cbc5998b37161a27f46218b188cab2c3c4ff8d71163508162228697040917bea7494b2840b00940808adf040a00945fa8ada80b7016c91c415582aa1d822f3cb732cda2e6a205c5fb04b2096c20545e1896e1b0c33e86870ce1176e25b82ef301e42fc44984852ab10ef636b805f017d05ae384851725ca20ac2a694b9077a05ac5bd45d9895604c48018178872f1a041cb435f8bfe0d7a2ebc415094d0d7e282835e8bab12ac9ff813120050c4e5558a9f06262a7219dc0a90675167e0828c668b3b097c5674589804a2b322baca51004a27ba2b2ca09004a279a2b0cb79004a2a722afc9ed0aaf009451f43a194c200944f9438d88aa1404013868103f602341d081551112224c4128821071905ae309816a8a7b2e34bc48cbe8a77035c3ea86528a3b2d1c444851d168e22449e788930f46035c1378b92832f021c28d8457097213540cb808100ae5eaca8482cd059649fa29cca5d2f12284a28eca112e2e296a28ccd1100b232ba1b6c36d02fd134e2a385590d6a24fa268c5a7074105ce2918035064a134cb90836718d24b7c62e81730f3d0db60bc850306d912a62d3864c89030cb402c8a4488b3035caf78652886f2cc4552978915d5109e4fd8a8f1422016452d440586b6568cc4044018bc202321fbc5412cb10eee1ee8e7687735c64a4e847a82db184c0b643a98eca4d6a1cdc6cf0ae90e6628a9544872f478c9c442fdac720bf21c0c5ff04f602a48a883dd1e450dbe0a5816930890db6200859286d32e2c0378a10818b03149dd435d804a1eca185c02515a10a0e568832515a9097e381802513da17fc12f8ad284df185420e872284bf185420e872310c2218c40592e525ae1cfc7bb8481263d09560128b3127062baa117c02513fe4e0c4f742158bce4a942684211804a2cc496c8aa4840f1a1c09983b8818b1e7c3d2881f018908160128ad48407009454b41fb89521a04280851883cb009456f40ef81d203bc72640ed81da3b1a0dfc0a9030304c40c0414985e202a40334105804a2b6a080c02515b902fe62386fa811b1404ad44075882e2c5a02fc6810701) (q (ReplayFast.packedGroup 6 0x9ec2ff8f3307ba461a0abc15702d2052c08095570f9a32ea0abc90b03450556035814d2cde0d24002834d0d2e111425c804700a2142490e81551a3626f469e806f0b4e068c2a184d506e2158c616941105d23aa20aac06b029a59bc1a48005069a1a5c22284b9008e585c0138509243a0554038874f0da61b44a5f84030ac6504425c851b08fe128c05482331e4616941398bf682ab59bc002834d0d2e111490e819702aa04a4054886d24fe2d4c166979b04e609ec5fb414d80d6011cb0b802701b605340ab8183063e4094502415780d6009c023814d01b6585c90e805f08aa12dc53c8a73142614541bf816928fa0dbc0a593ff0db2121a0a6c0db029a28ac08f414d81b6014490e818d029a57340ab414d80a2063406d921d069a0d240a681578a06017c68d8d3d0846055a0c6c0db0262585c90e81912b9a06320aac0a902f21e6c3cf87a1249620143c581548323036cb0b921d069a0d240a68131031b02a40bc879b0f3e1e849258805103e1e2c9c4815582aa1074603903b016e2e320aaccdf06b62e920a6c509243a4a3c222848f0319011e013806b0a12011c0a68315000a14d4b37811f027e04bc52580a91d9a0f740c887f508a10536023802700d605546a18d4114ee1c0c0a686972cde11140d78d3b172605a4699414d804e011c0aa8a77243a3464037806b01b604c40b08b93035e57340a6416182d2052c2ea4155808e009c035921d02aa1a5cb378445035e05845478a8d14220cb452d4161acde06bc0b0895d033a2ea406b929d2f21067628e8ba3065a33720b0cd2f174e357c6b1816902961b1a0aac047004e01ac28480db0a0605545478a8d02c206bcae685350a662a1c20884912a1a296c444988082c3109c06d4155804e01ac06d8047243a034c06d813102aa05367ce96b1296e39e40378d2f1a5205346674155835e25749ff879b0f4a492c44a97911746179c5d340d3a43a57340d7813112ba4ffc3cd879f24964ce4bc88b8b2ba64d32023c02700d6148c02383150065011e013806b02aa034c53d8a7914aa5b8cbc480db008e2832069c02702aa01ac29180d3006659bc1a681af0d2e1114208921d032e056c0b08d1d1a7e06745cb416182c201bc75081b910e609ec5c841b9998a2dac0cec5a708b1058665a88731709056e6a28cc92f122e52069c509243a036c06995cd0a6a104428181570262140c3ef96e31995055e69e8d1b199209ec037833a81a7036c0d780d300de02a409881790bb21e7c0a5881f27122e520aac06b02aa055c34b966f088a06bc527853902b60cb451e415b940e08145074157a43a01ac0aa815b06fe145425b850901b6115409881612b9a14d420883770d8607ec54485a7113a211440281571051058606d81af02c22a44bdf8a1482c304c428187df1426016452e415b94e629d452996e32f12036c0238a0a82ab01ac90e815b02c2040420b815501b659bc0d780691886301c5d58803100a4abc432853a82ab105c037837f02aa1e7c40693ff09ae05bc1fe80b5033a04045b88c4316ed06760d7884882c3056c90e81612cde06bc0ce966f035e1a5c20881b90a9e2e3c66081691a6906e629e8d30833b34ac6968b8910e632ea0b0c15b243a036c0b093ff02de330465f8719197505863cd879f25ca207c9c48d2b1a62153465f40d3835e034a0add21d2b9a4a3c0d784b901b604c4069806f082e05543cf997882ab04c425b88052672207c9fe815b0dba0e8a069c0db026202a40bc879b0f3e492c40f93892f022e32013cadb00d6142490e80d3004e0c5443780050a6a59bc20880db027e0674b93813305d205544fa8b15163601bc2d386c3075105560b089f902aa27fa0b0c1330d0e0ba425b806f00d2169c0b08765090a1b920cec86f000a59bc06d8133284a123c1748b0913e62c0c13d8155161e4dac1a38fc082ab0ba430a85e0804f034c03581b9004e27b45699617152e04061bf84170a2a12dc0a580b729a2193491886db29bd009e03580d3037212dc284921d0cae009c4fc89f52c2627fc2d3837f082a1b0c30a889d0e065384a7f8845100a2284267935b31d6209a013c027020210dc2d38c430c9a2aaa013c4b7035e14d4b37841101b614040138b1509a22c6a013c6810a0201bc28a837f004e129c621888f0339009e340850108aa12dc59886c303f6009c0aa92a0837312dc028921d16122c344f98b0303722c3cb0b8a9d040e036cb37834904aa01c4562874f0ea20ba434186c10c2621dc3714255acde0d2490e88df042313540d142078a02101457141b9a9c2227c9e7826e81a701440358509243a57349478445035e0d340028349091e12e4069818d8e9e1d4c279871100e2188c34584d317e5040654f8b1b10e62b92069cadf2c3a2a5cbb18acc80d7142403580d3085a545429a81b9091a3242069c101004a08440d9966f017e487409885d70202009410881b32cde02fc03580d30a124874103818d2926612c18f90252c122de20c6c025031a09541a18a62831b00940c68a60840f00942b88ceb040e33ca108c1010422155a1a1c41506fe14542d384b5004a29ac361889d108a201437398eb105215d42679740842304041c88101004a0144069806b04220d0c034836d017e00944a5833686db009462f8423004a301c40192af27fe05bc6254343820200943ca42118202) (ReplayFast.packedGroup 6 0x294a0fdc015148d070613d80a9038213fc25884250a4e21043c686f105ca03ec0ac90528383064405485ff038210948388eef07ba41920e0c5ff01520054649801500be41c477780db07ba0c94832842318e106f640293390dc1067637086c482e705cc0ce8173002a2a2466f8c351ab106765268191084a065e5e58c588323005464a4173802a06d40b981910bfa141400a819714b229fc23787073109065e00a81971aae33745e5841b136a34ea0cbc5fd0a0a065cbff8837255e4b5cc7f963a832f141400a8cd50e0e60c407c4191983a00540c881970bfa141400a805f01b60c9428697c5033a5ffc41b8839255e4b5c4029339310264bc38d8a5316da4f620ceca6f0b4e5e3c8c0419184f606441ee819d037210948bc41b9802a324a0cec01500be45e406d8423084a0c94638419184f6364a0b9c17300d106367a39155049646ea0b9c18d0bfe005439e8173230e09d40c88197950226fc52d4191869a46ec1a491dd002a06d40c28339052e0e5c06d832b064a1f8412087b51d8205647fe82cf059647dc0de90dc831b17fc00a81b5132226d45238a3d148612c420c83fa82e717fc13d918682db1a5c06d416b825211cc377415780da1df20aac7ed2ebd0536395918681a712dc09782e9203d009e18a8b32802b00546a884c1088e1a5c0698155029a3544260848f2c0206b40d88157004a140c0988b7f0a32009c44641579aa2130456d415582aa0054b0081b1062d055606980151aa213042479601035a06c4223869702aa0094623815726d60c7c8128b5682af04c428180252c0206c40d681572dc222320abc4550262140c01284470a122d9c5c1816f0a2e1c24062817d0c1a1e6c0b58b7c82ab0054069960103622b3c6a884c1091e1224b0081b10a124874177815502ae4fc49b58613063e1c2c0a5833f254e4a943f4816709ae2364571880b273a403c572901715d5055e177821482ab3544260848f2c0206b4284921d153223449c18aab201e2a94349949304f246020a6cc471641034e00a960103620c6a041cb33004a343a035cb19004a33da023cc25020230b2013c31f26d500562848027098214cc02383492cce242490e951500a20054002852300d627b4041921d0a12130429981af000a27b406984b52cce14bc2089515140a413c812960501b61eac355880504fa1bdcb90888d0b460d9c282839d06fe29e2069ca7314ea282c2408a5280d7142401384c10a66011c1a4966712124874a8a8051002a0014291806b0106034c03784b50a1213042998005035e599c2978411121201a40a6814b02c2036c355972104fa1bdc1b3934d0b460e920a6c18d16c5034e28484c10a6600140d7852f2a2a242490e80690822034c0a58c6d02d202dcaab924d2075034e0c68b8c80d7142401384c10a66011c1a4966712124874a8a8051002a06bc297841115a201a4569806f15be2a5c30a827b2055011e013921d008e0c6c67d8316808f011c0358523006501ae56780270982545421c86fd00d5011e02380270982545448480d3004a10e451f921d0a121304297841104f6009462e8c4b00de0cec171850318c1034e37e8069159e01ae4f68adf300e07045694047804e011c0128039147e24240358439004a312c6308025070e1aac094817280d700940348d9918d5011e01384c12a2a2b74023859d15bd011e21c802780d6009ca8a848f2ad6009c023806a80e354542468c20808f545424692390a1210b429a8005035e122434b83c30c3a48740238009001605dc315862f11461c54bd1843d0569011e3b39524804f0534525814d00d6011cb0b80270a12487406986972cde1044002834902aa14140ab80710e9e1d44ae986d10c26158c0948b6102d205f43cd879f2a224ce49a68d1882af585cb378005069205542828697088a1044028921d09aa25740ab816d2f2226ec0d1416d8a0a600c3d4415797460da41898b7282ab014490e815513c204a4b7d83790345034e0a6806b008e585c01380db026248744ae93ff0f3e4ce40698d191726052c9a640d392ba4ffc3cd924b0a064874069979117162e8c1b48b73082e0c4a0aacd2f1a82269c5d3414d80d6011cb0b802700a2142490e851b029a115c34b966f097211141a68005069205540ab816d00e2593c3a787510da61b4420185630d4e50440c88045042e52bc14484f8832308cc6b5883f14025dbc50b416dacde0d2402884d502da22f40d1416dac2e1a5c222966f069213540c88505082248740b6816906be135434b8411097212dc90e88791006065c1bf85a7073a518c1b38904832f22e40d1416d94161a3c454837f29f217fc0b641919186068a0abd66f0692001425b961700a2487453c8a73142614541bf814b02ae01c451c874f025e0ba46a386c12fba1e3c263882482af59bc00288cb069208420aac06b029a59bc1a48005069a1a5c22284b9008e009c284921d02aa055c0c880710e9e1d4436986d10806158c353941108fe08cc6b5883f17662fb41748380832359bc1a48697088a13540c680511372068a0abc15500d60534b378349000a0d3434b8445082212e40239617004e0144284921d02ae01c43a787510da61b44201856302521a9ca08861308fe08cc6b5883f015205e43cd879f2a22201459f8c071685055e282966f06921a5c2229617243a13540ab818d8152))))) (q (q (q (ReplayFast.packedGroup 6 0x2b5a09cc02b159a03d40158015027223bc4788b2d154e2c9cb4684b109fa224c98d92010a4e14944fd8419161640c40cc8b1682731c1c07a802b02ba13f4bff937b00be20e433b86810bfe201499c80db11d623b455283250a1a093409c9030849b2c244fc8755042f1084370415d802a2a8c00a8b250bfe23a4473819d13ee40c40d596250196057403d82f50c1200fc1dd419d802a2c942ff827b230e085c00a83250a1a2c1c2d38423033a2194329421781b6306c340918a81eb00ac07a8adc838300545948baf240a2c3419280da81eb00ac56681c1005603d456d8e6d0e0e08149bd8681049903d600a80f5165a2c9cb46820789fa489cb2341c180562b740c28015036a052c01581c115d227bc57697ff10724ce49f48ab105ea47920e0c185002a06d4015820715ae2b6c27e870726f6017c340836b01b6072446b81c0840f005401580f5165a2c9c4fd85ff084a12c41fd40f58e0e081427e80f4840b005456b413982725d6a0d3c5ff00bd03d6158805fb10a5ffa015c0f50056064402f8e6d061e085406d958d16c5065e1b5907082bb0cc4add81cd034d04060b3816f033e2dd202fc331042e014402f91e505820afc080815d2c16036a0aed1e5058205740cb9826820324d477181c9250a15040d1405f8662085c028819109fe06ac02f8b75122a05bc0d1820708dd017e64f8331042e0644ac680db066201444b98c8300d2068c20c9839032d00ae07a8101040a017c73686370962144c28280dd061e4f441989577042a2574ae987010d82036c22a888727fe1a242ea879b0f3e4abc412882b103e20dc047946b00560e3c1fa881480bf39b402f824d81b6085631483310be60702102c21509621414198821700a209346638cdd131610642ff81a30a4e411441b84d9040909364df8068842f033c29b42158662084402f80db042a2314bff88392672201441b92d7255e2dc42ff992f064a143438d93d916da2da210ad7ff106e4b5c957805f01b614140b4883d02fe04a410a871f0e361c0433b874f091e4caa10ac0a30bfa092c1269699059a0742108d7ff106e4b5c95788350fae14140b794570e0e571c96f86770e3e0914094824b06221bc40e9c28505b20746378915531ee05646da8ea0838318a49e883312aee068c27183f0820303d408084490662406c31485f28303461c4e39136820304040b9c01518a5040607a81010371057619891e502ba0b040cb41018a0a040405195c70f4a2254c408068820305bc9c280db02023bbc8f2903f057e6472080c3250e0e00541a6834900d264bc44987a325be04a40cb810102bb627c02881a28203071c0e297af2f5207dc49240f582e603d4080815d151a296c198816f1192231c25884ff03825dd453b85c303a229c20aec3310302232c46697750b8605720c0c05f01b60c940ae831f06664fbc5024101820200545418a81002a295c0b788bf11824e1406d83310a1a147cbba860b0d660de498e8477091e0b040e987530cb237f2080c34d069207040288181020213fc258815d151a231c52d8a7714e25dd40b781d18826149c41b92af03a24b7a0aec4ff038201440ae88b314ba294cbba860b00be1e4c06d8a1b0d660de43e7415d896213fc0e0805102de05744658a7914e65dd42098527040f20dc102d2af02fa0746470812901b6065e28692d482bb13fc0e080512ffe515c3839823106e19dc06d92af25ae1434ae392df0e3e04a4126824508ee5a9c1bc977482030d240e080510a3e00545418a8114ae22fc0b79775270a182c06d850d0d660de498e8477091e0b2c0e987530cb2161a07ac1730152040427f819701ea07440ae8cbd163e20dc957817f26aa25720aecbcb082210844d7901a81eb13fc05481d102ba108458f806f179620dc41c8841255e201499c878d02fe05e407a84d902d204c405a80db1f8e14345ba86e126f505760ae8207136610bc80d415d89fe5ffc41b92af01ae03e45b4833302b9074605483250ff604c40e84197815200541a68349036a07040288181032e08442108b1f17962104663878d040a2592108cd1907fe32f20cbc1c102ba081c2108196840f32fc1ff8d1a8383189c5eb94f083030c942e184d32ee9057627f80a903025ffc06d8837255e58ec0bc84d902524dec33b9783265504060b981b902ba064405480150302036c19281c1042226144c182070a1a557c359837919864c74080961916dd084600a80a92b8e1e6c9258211063e0cccb6e8b5c84230054054818101b60c940e082150822105c108862718f9085605495c70f4a22543d0878b0f3e4ce4402870700de060406d850d0a0a1b8407a8721016a0dac1ab957f03920b040289660838302a44d589a9197205bcae3879b24960704103c3312ee90706286955f0d660de468b931d2f2258645c3415d802a324c00a81b50692070466c89d113aa5dd42e18d27040e140c0ae80da838300540da8349015214140c080db064a0704103898513060572103c06f01f21e843c58207082218a4108ce7b0cc61d4c305860512be4dca103c0a901ea081605a8742838326ac4d4815c833b108c0378845100a4ce40ce41bd92ea571c0de879e82e701a40b981c083f730c441b92af25ae27620e0c1c1149a14142ff81fb08de20dc41c92af25ae201499c9881325e1c6c52d93d90d02036c192850d16da) (ReplayFast.packedGroup 6 0x5c407a844901e62b7c1088ca081e7005417b86f732ae087c079417181f22aac0b8814b06b60624a908b1a833b241c67c4173a6de092c4b2412b863601cc015820b09fa12c4bf78837255e03d407c8ade81eb13f438384b12fde20dc96b871f106a1f5c167867713fe05bcc158289048a092c094827d06221bc40e98a8e80e701cc18d40d191122f8c449407389fa01cc07a870709620b3c144867704fa084413140738e0e009c06884b1041601ccbf782cf1072201499c8adb13da55ec141821501b501ce10584b10e0e0bdc16786770dee655c2e68aaf13da2b44043827300e63a82068c70709fa0a5c0b784b1305611bc06882cf051220d441b8677025204ac3eb92d71eee15a412582450de20c44142828b0cd20b643e886ff03a21a42068c4a5034d009e00a8027192a03440158027002a325a0adc217040903460688068820300545ae40d181a2009c00a8c53002a2b5c00a8b4711125c5c5ae40d1804e0814013821700d2009c0b9801501a2009c1058101164e06744fb41018e0600540b78d33148d0346013801515ae2d1c44987a325be0b3413e40399a26009459b402781a2009c01c8adc804f01a4068802b194603440e08101004e103c5ba402781a20704015810102b6009cbc48aa882b71c24a0e967314262e9c237883525ca1534a5c98af02b507060688c5915ba59cc1058a4c820303440158101056207045778b7509fe09520e0c207155262640e042b1966e339c103c4ff059a12c4a9d816f04fa05f2080c18505ee03441038aef09fe11bc41b8841255e1e34197810101b61aac25e93cd08fa591415881a8820304c44708179020202a452e42b18bd22972103c2f7040e036c35593cd2c8a057456e4207a40a20dc957826f15b9069e098828881a3034403484fd0bfe081c7bb40d18056079401581a701a20b2c15882e505c601a2172c4fd15e209545bb42b185620b8c575870309fa12c423782cf106e19dc957827d02fa05e40b380a9033e2962171c2e115990ac627e8af119c217fc2378837255e4b5c38f871b05624f62165c02b01a20b2a12ac1692c8e20dc95793ff04aa20f2165ccb3195a0b84567425582520e1c3fd40d1859601a406884fd2d1a224c98d846f01eb4bbc54b40d180d213f44df84b12d1a0954068889315a627b498d80cd244603d2166c6770d565c0c06d42cb805601a44df8ade856319dc13e4289b1f65fba105c20b2c49098e5b0941d15b5069e015826300d213f462d8703034e0b84576426389620ac4bf7420b85ea20ea0fbc02515ad00ae01583390635068e7e5916f08c24612096d2050ff503ce0fc891c805703cc01598c503ee03cc01582f72532036c09681a302e6423430986cd06621d3cab580150416014469090f3130e10644bf420b89f6129400a8527106e4abc105826315de5cac5ba4263923a09d4165420b95d65cac5b841a381e600ac199992b0d9a585438984f703ee0bdc09680152ad6067c3188051034617946908453092206a413182e5059a4bec83f891e83ef07dc079812d05c600ac366956b00a24234318862d05ee4a6406d80150512325400a891d00d217fc13a820a85130054144420ba11a4fd437b84c31eda07d400a91512142082c56b816116b90b8e079802b066664ac36696150e2613dc0fb82f72532036c00a956b033e18c402881a305ca0a2633b92fb2e06239a0fbc0f300561b34198874f2ad6014417b929901b604b40fb828916c62f3c171897321e50b8e56e8171029631dc03985d485130a2496841f781e600ac36683310e9e13dc846862d0c6255ac02882f7025a58940d185e505c612440d4826305ca0b3497d86ed03ee249a0d1c4f709de138c366851f098643cc1dc81c50392068a171c02b05ee4a6417180da85cb005401586cd2ad6114c198874f09e6138c028908d05ee4a643f3893f26fe3db42bb83e685c7423419884fb094a4814bbd88370cee4abc96b87e704de62040fa81f9156d0b3e27e880681e700540798c628583139424883ca849b09cc75040f398d22b3c1268c4b09625fbc41b92af25be03cc16042cbaae24ddcb7a42c188de20dc95781fa857f01cc579424d849a319a15ac9330ff507ee13787fa8347444c3c8412d802a068c0fd802b056a274409642b585ea4a6406d8015056a19dc16082bf15d251f45b742bf856a19dc17a929901b6140400a92f51126208417a929901b60e8c15f42c1856a19dc17a929901b61404366801509565854380871d1126208423382f52532036c09882bf91ce04b20fdc1fb03470c6c17a802b2532036c15f867703460b044998adc85830bd494c80db09f61b344999647106e4b5c97a871d15321c04a8796f283470c6c01582bf0d5219dc17a929901b61b34b0a8333058224cc47a88f303450b063809214857f0c6c01582b585ea4a6449f812c856320dc144d2d72d1a01a2096c6cd2ad60cc4028812c84df05bc470424d8dae093212ac4fd2d1a1064aec424d80560c6a10bc02503f70054631418b830a21a20aed673149904e628281fa81eb149456840d189fa2f34b46402b80562b7407a802b0272057455388f111de0cccbba853f0c521d0c068879d04d201742e2860b2c19057609c80f50056057456697ff106e4b5c383808d0316036a10ac50d033301bc10b418b8c520cc410a85f30316234a0aec0150056)) (q (ReplayFast.packedGroup 6 0x35e082802503aa2b7a044c4af009a03140158025002a0224295852909960bbcc9d832504ee61741178413031e2c6a044c08902cd01360158025159a009c18a802b018a656406b82710099035e012871701ae040422f847332ce50a446a93da818b0314015802501e60b0c096834481e700941778ada818b056c0158027279251fc062831f0b1203cc5f54167804a48142948b231642132c30c415b8056009401383150dfa2fac096c7f102024c6c22f802b004a01a45d7828282031fc498d985081e700943f487f124964c6c902930f1541035e012834106462d3455e40c5804e0c542399429253100ae013802b062a2b3a015c027062a312c06b802700561cf40808c0501e500ae0158027062a040406b80c5025a5324a0e8a6b134233c2096d58d0ff50316306851102de13fc2898a0917062f2c3848411084203142b094c90ff5040606b80270c1a05bc01584ff062a00540db846f106e4abc0bf80a326da17ec64d40d7805613fc013831501ae04045b38cad0aea05a456c410181ae13fc0138315020215c407c8bcb255e624441b832502590406b398027062a28fc06bc0d7004e14440158015062a05bc27f805f08de20dc41c92af03f605f4358832502521f0c1b3815b031604045be415b804e0c54633410182022de202fc46f2452017a079c027062a1834079983f277e19dc43e40f38a2213fc53580f9179610843cf841119e2207c1cd94c919fd017e0b784ff02fa4fec0fd402b804e0c54625805f09fe009c18a816f005611bc41b92af01f205fc0be81fb014604a435880f3307e29aa079c0270d621f0c1b3850f265212341ef83152856032c2068cf1033a569a015c4ff004e0c540ad816f00be13fc0138315005611bc41b92af02fe05f40fd80a302521ac428787c306c2032c633894b25ce1834224827f06f60c7c3db877280bf035c02f84ff004e0c54079846f106e4abc07c88b5116e29ac19b81fa81e705bc02f80f30a4213fc0138315019611bc41b92af02fa07ec09484570d62143c99487c3091e12441b0816702e2266c6868d090e160cd43c9837b0ea62f8443d96a12ca105c6079805f08de04a40b380270d621f0c1b3850f10720c540808c6682cf009c28786b12652123c1ef8315261633c2080c41f267220145b6909880bf009c02f84ff004e0c54080815b88de20dc95780f9147d04060b780f3004e0c5427f8101095a14a441a883725ca4abc0be812903f61ac42879329091a35b4176410182de03cc27f8027062a11bc41a883725ca4abc0be81fb02521ac428783df265233b4675848d0a9a35b467440f38056035e013805f862a312a015c027062a05bc27f846f106e4abc137817d27f63182013c02b004e0642015c02b00be009c651405f80be00940138adc80bf009c634802715ba009c62c802701ae017c5b19789193d016602c8c5881af009c56e802718b2017c01382cd09fe2d8c193827d1119017e013820b18b2009c02cc4ff08de20dc50f8a4c804f009c015801500be325a013c05f02b6017c00a8c5300be016406b8027002a03ccbc4810081e72c9c5d08bb51501009e013805f00b2035c00a8c53002a2b5c00a81b92dc6036c440850d064a31c45238c7d00de105c05481bc81af082c02c805f002a314c00a81012f12324a047c8e9004a2662039c1f718c5016600a805f15ae016400a802500be318a02cc07300be005462982f700b2052c06d93ab0d824a5a039c05f004e0c6c039801518a60bdc00a82cd32ae1bdc2e68087148e2f2434d824c80e70c6c02f801516ba0bdc41d405f82e201cc0b3805f004e0c6c5668015036a1c0c04781c101b612c423782cf106e20e49578805267203cc06b8a3c81e7281c5b983250a1a06645b4408f8e060bdc82984b108de0b3c41b8677255e655c37b85cd010e39e40ac883d09b5017e039808f01e6009c38184fd15da591c02f88350bfa4b94a5d844902e5023e039816701e6009c18d846f106e4abc2da84fd25ae3ddc2fe808f01b620d497284490a1a05e40b4817f0146092c12283ed0bf6443a0bccb73297605ce309866281e7059c013801506360bdc07980db097a1aaccab86f7123a1d740fc40f38e0613f42529205059e20dc33b92d71eee17f422480f282cf059c0b8c0730056316a0b3c0730b1201cc62581a702e21c0c039820b02ce2bb44f797ff26f620e44029339064a14340cc8ae282cf01cc10581a702e2009c27e846f106e4b5c7bb85fd10821e3441c9339100a4abc41a92e50e0612c41678677065e059ca5d86130cc61044192850d189a5df43704167a562059c0bc850d092250f20b3c4fd14b658ec192888102ce32f466381a9016a05ca0d3c171004e01cc62586ab32ae082c56686ab05ee4a5436084bd0eba4f3427e84b108de4d7c41b831f255e4b5c23e8f77035217f40959537007e0e1a0b8c171034e0c6c03980db038312943819205059e20dc34092af15da4ac446741a782e201cc013831b0e06036c17b84a5034e27bc90282cf107219dc402933932ae1bdc55885a30b9a01b46018ae2834f036c9028837255e04c40c4c74502f105c61058acf004e1fec27e9205106e4b5c7bb85fd0b6a4abc047c1310fb2023a095ccd7086a5a6207ac981134630ca039c31b00e600ac095870709fa009c25897ef059e20d441b867724964abc96b871f0bfa) (q (ReplayFast.packedGroup 6 0x97400a800f003a02cc4c740a7821603fc3c34017802e0144218855b001e00840638786802f0a04007801d0042005cb74827d0aa6151405382850c2254e4007801700a256cc040826304fa154c2a282850c22003c00e80b305150a16007801d01660a12053c00f003a02cc1448285051209f4007801d0166154c2a28611014e06d4145c00f0a8a58dc0f180608513003c00e8021002e5ba2142c00f0a8a245c3c8802703c50a0ec5283e9085e1842053c05106c20d940534281801e008400e8017129a0094ba4427f852a069a139cde500a240fc8388273004a22dc4cf8999084a191c832906b08565eb213ec051085e18ac203427391ba229c14088ec84e303fc04894c72b3606a2137c3dd32d909b6c83901484c70014014415b8662348c0ad421f843e088a12ac41d082e33aa126c0af078e0f02117d8f5231247c432591ea809b01348b9917b0c7645f2026c04d0c8a18fc8c1404d809a45d2111ce9f0c8619248f6421f8c82192c8f440d781ae3e3a10bd16d1f9211848bf420b906e64cc57841a59dc6069449a41fb848a443a0f8d069075a64e207dc2bb01f507be92a8940837351cc15b41a5812a531a0cfc68717f50676b598204818f033c0634199a04e06e20c4d339108a65520c2cc3d1876356c6a4417f8c8a456a0bec2f105ce2b220a8c03320b9051e277943b0b361dd20a2c225000100d605c8034826f00ac01a412f826e04bcc84849c82733b1475d84611cdd04de0978e8703e23a3a097cea132124292096c5b31449040e73e8bbb188216ac61140fb85724caa07cd00705364022036c6a500d902e607c80b881af0a9c7c240b981ae02e207cd58d01b5035e3ac80da817300ac5aa40aba26245e411e8f608113009462f406d839607140cc405f8de2458a02ec32f05f9013631c9176805701342378837255e00ac0978bdb031101665a08ac721c500ae02c802b186a2ffa02cc059009a00ac5144059809a2f6c51e404d809a009402c8bdb189501660158146809b01340d5802b065e5914248805908c605140364059865e06ac1ab82fb2c4901360c88088805701740268027224600940158c6900ba0cd4015805900be11bc41b92d7255e12c427f8523017206ec05581a5059e1c7c33b836b026e1d5a05cc02b00b20174026862908de20d43eb84b101960e9c6718235014a05bc144977b0e0e0c4407d81290cee0a141818219035102ae26c870701ae15d202fc46f106e4abc01281fb01560ad202ec05d00be11bc41b92af00b20134012802b004e13fc291816f01f207ec0bf817d0d62143c05181292652124430681c1245a1cec9a18449063e29ac9738a6680bf11bc41b92d7106a4b9402c804d004a00ac01384ff0a4641740dd80cb00be32cc6578cb12976204c7bb405fa2c63e0406e846f106e4abc27f802502de07ec0bf817d0146092c094898f21c64754bcf857f00121124ad3965b03be47346da8f5f03de47443e990fa80b3016402ec0250056312a02cc46f106e4abc27f816f017207ea026c02720ba009c01585230002013401281bb02060434083807d00f647344c795b50392102c0a8404d809a00ac01280590606312c2378837255e13fc0b7826f02fa164c09486b10f8649540ce4059804a017c625404d80560094634802b004a01a44df8c4a80570134105805d004e01640158a8a8203088c06a40c5ab7e46c202ec04d004e0a5c19780c527a261d4314930d0e861c4c369805d2f0a09a2062c04d0202031462d97ff106a4b940c280250e064b04a5d83290fca4dec4a389430cfe19e430b8881189d031619780c518ae0406013870709fe11bc41b92d70e3e1f8cc1540fb89fe1c1c237883725ae1c7c41a87d709620a24094982b059e19dc0b78d69034d01b60d5832f2c8a0b040cf404d80d201b40268333030603ec09c8c5881f759cc026c06d066601340c18a3d137e2932036c06d00d1022619781ab06a901b60808089084a11bc420878d015209ec5e580fb00da2f02044c0890259055e06e8156842b024c3bc421180821dda0aec24b02b9081e013898c840b009c16941518f0e05420fcc02727c507de17797ce83ab009c3284033804e00ca0e9c4c3121d0746b018030839b009cb5641c1804e4e820dec027138906e600a94cc8353009c16d41a7804e0b5a0cec02705b9066601382d48323009c18e418f804e0c5a0c5c027063105e6013908082e70054c6c4171804e49420b4c0271c61059e19781cc82bb41bc3d8415b86625bda06cc01522c5035e282963a8113035c197802701b202241a78a4e811358940448a8e805719dc358802a81b3035c197802702b60bd41a78a4b147a11bc41b92af106a4b943eb84ff004e05bc384854d2972290c30980d903f605f413686b1025208d4bcc82d682b713fcb12815a825b04b40ae81392ce6339a0aec20b05c2057462c412d841604b4527415b9496309c50c412d841611bc41b92d7168e2932080c027065e5ab2079d08b2f3e41a206bc32f018b009cc4a404d83560132044ca2708de20e427f82f10b5222ac3c99405025229d41ef80da809b009c1aa402b9266036a013c027062a005403980c5004e01340158089020a4f9406b802515aa0bbc97640d78d6260fa044c027009a1c2ca0f80c4809b00ac0128acd004e0c5401580250dfa013408280d7011220d4972973115bd) (ReplayFast.packedGroup 6 0x4420b7c02b004a11240658195037a0f1c057922f0222044c11a8db5043606b43308d071a0a32ac2fe86050e0614140b7871f2f0a222418f977283bb5a1c0ef85790cc106f622481c50196068c0d6802b00e5068e0a785c0832b112406581a3032a18a43308d552da5065605880af019611240e285210afe0f94b4383d5037a188c30f82b904e6116c02484f9002606542e041bd838a5a1c1588449037a07740f6c28b0cc907760658449038a0124009807700c654642e041bd8892087433241a381961124088803b1b6a18a4671866104365a1a0c1c07d24b90606012802b1a0905662dc97b0824f51cc1f340498a4243c40e28023059601241f440fb838a09d407d8126823f3cf477082a31ed104060db811281a711d406940ff928206e206ac22505ea11a423f8028802f014400b85831ade57a406a8eb7236205647f640f9af3e2a5206bd79f131d023e0278be6802f03e42bf80d701aa023c3868016811f014407c857f1ade023c01440f980a21cca06bc05125250356162925519a61f0c02884c500120104399979f0202036a069c2db01b50146013800501fe0144002811f004e00540d180850302060c1ab831f01ae03e409f80d52e4e07745578b3d01a62f620c1c015023e068c042805103020d1c0c181bd03bb2f2459d8aaf17a213fca0741bd85be2ac45ea963516790606002811f039e060480241a380a2001401381ed03ba369c6d2900703463b8c3d78060834700146d28da7023e08540d181bd1f0a648439587272f4224d20f6c4e9051a0acc03041dd800a047c0ee902f05420a7c81e8f8b0e5606920eec11f00a200141239907000a0694394872f034601846bd8d792d3d068e00281a50e5208540bc92871b5249ea085d2552d0a494412140ffad0a494423592c281af009c07f866f2632035a07fc027051d03560138498818302c406040518216001402880ff037a009c00d805d007e010c928872b14da035406d410b800a014407f802724a224d207fc02700364a1404a805d2c4a1524a63800703da012a028c11f004e0b7492a968503ba076cbe891bf08d61f0c2a1800b01b60a4402881a3021603fc5df82a3047a094216ec0050f963b8c197832085b73f0c2f1824b1fd2471c23091d285b3416480582492065056e12b82210cbd003e007815a828f003c0a3405d801e017216bc00f29f10b56007877285a7003c2dd42cf801e0cf2166c00f07f10b2e0078a028587003c5f942c1801e4cda15dc00f11150ae60079774856f003cb0f42b5801e5f6a158c00f290d0ab600796ae8557003ca614297801e60a2145c00f2ea90a260079516850b003ca6b40c1801e0302141c00f0b950a06007950a84fb003ca1d4275801e4ea2139c00f26610996007887a84c7003c9034023801e008a127c547304d090e3dc974c847743242c7915a830309d403440d581aa060206bc0d704760a9447c423ba0a20aac80440f98476270c07c423b9f1a3e3c14c8f8481af035c7cd42078d0a2aba0ffc1ff1b7638741508e0283ff07fc6d98dce83ff0a641538e0c830b009c00a818483f3009c55f41cb9be64e5c6cd40d5846a03d453680db01aa08ec86f90d708c23eba0e3c0d5030208f47b4893b1eb9060689c8fbd08c244ba0aecde31bfe08f46c44151801e307430885550bd616ea028c15104a20144230830882a308fc1229046829b05340a8829b02ba3ec20a8c6a11e1d0536127823f048a0a6c790412f9cbe092c750411983fe042c14d80fe81fb03f408c918f054646e208cc0fd05520a6c8d0410ba2863ce411e911481ff093c7dc40fd9ff63f5c14e8fe081ef0ab48a182471e71031e1568faf0536273205ac34d1dc5029e48083010ada1a7c7a282a11ded023e00a930880a3441c78b401b80a2006c4a54051804a235200fc1c901ed006e02880a7068e023c08f81c9038a03d48958511016a006c852910f0542090c0a6918a803707240e2969b002a071400f801b138e08ec183872907aa374c6ea898311b213e40158176816b07240e281cb2162446411d9146814f023c028811f038a072c0a1872b0392363c92390870532271cb53408f9256023c02880a7068e07140e38bf91235023e0e28051014e0d1c0e3822d0aaa151c05a85cf011d029e0e281c7014e031c2c680b592e615642a386b7016a25b2063c1c9038a071c48d826701ea1d2409740b583920714341918b227208ec86f40a78aaa151c047c611039207144b980690bfe0602028c1c9038a2d02010c00f0bd61664a1d855d0cd61cd200ec4e32bf1005e10381f93296077a007c8d7002e00ac47f800f018e0d8400e81290f861ac400b810b2b3e24ba00ec01d002e00ac47f401d802e042c257800f00a20d84b5e80a3015225844584017801e03fc4b1400f818e014400784b92a29003e1318017001e023c08584b700a20d8c1ee98730f0e184c05a801d11ea5fbc41a92e5297618cc47b401d804a00ac1328902802f003c063850d002e01441b0921b196e06ec139400f8042031c0288361001e154c1b1801d0a8a143413180b3196e029c08c861111d253c40a840218a46031c00b805106c2003c010801d04c602cc28684310f0e03f401480271279098e063805106c20d942a985450a1a0a0a085c01712dd03fe75f80c791ae00944a688d7018e02e44b140c780a210b477384070f0e)))) (q (q (ReplayFast.packedGroup 6 0x80a071c025121204a455c82eb01c504a617780e38672242400a86a2810f242400a80e302522ab40be8087060a46c2043c19901c604a45658909159214242228a4926e205b434b89eb010e1a0435c81571d8904a60d58509121206640949465060a06b481386b88253038c0d58909088a066400a813502da12ec18281bd216605240e7812915722aec55989e9031205520a4c01520ae5bec35c4135835624240cc801508be04fc35c951f20ad038e0d58509121211140cc801501c62924ae693710d2e06bc09f86b9188e04c409a8fa71fd6073c0cf4131810e05240988e6b03023faa0a4cb51177a28e40a48c4481c706ac4848199002a409c07141bd802a06b4945858124be5ed20d6c01520ae42a409f81212cd1038e35c813f004a311c2b780e2835711140f092512d0a0faa0cad2850bf61504b7841818d024912077cdbf1c5609246f640e3860a12ec7f1905702622b0a019c0331d7a038c0778e6081db0bfc1194033806603b20a6ceb51d36092473f411983221cb4395814d03020b7c01394731b2e0324af49253017604620a6c1950bfa06040138d97019257a42c192530299069e57e802b1a05065664e80091ef206040138d972bd203240d3824b0329069e16f92470191065679e829b1dc106060d580271b2e327401d909d02d6060410c8227034e51cc8c0819522e106ae0138d97193a00ec84e816b030208641138ea1034f069c0978ec0834f009ca3981a71ece03ac87e91ef0b4247820d3c24b1ec63d7412581a38b5e3c2a0d0cdf71bf213e20cac5af21d9063678f823f1ecd062e0c0834d004e365c0b581839dde120c8384181804e365c0b5818c82df35f45498e1881df33f4077416b8e5606420b3c2251ae9058e0b182a70532383a0b1cdd1053a36e202dce1f054236f202ac0550bde020202ac05500b5056631e91ea81cf19cc38a40e381d2038c72a403381ce00ca076cecb01e203b20a3d8a103fd051672386411c7d04de1ed86c8822b19bcc6f410b8b22165c13440fb804a2b4a07cc02709d1037e13680c881a3369c6d682471af503360128b0a81930754064802503f103260138c0080bb2b040128c12806733f476580df1e550086010802b0065008602b80690042184c6b986f515a500ce02e816e8043015c02e802100d200cc0c585ff23ae4754024c57f24e500ce4b5802100ba060456e402192d601740c7802101f22ee4020898e8043015c034802104f2009c8b1402180ba008457c81370042017457c80330a22015c0e280490e6a1ccc386870f0afe00046da8d6f044a03fc0628d028093008402e8af90066015c16886a50d62164c0b18af8804301740158b010092008407c851100ba015c0e2947302160324058818f177103260158ac300d225843388af5028e106457e967702d604fc7708ff71f7a0914221823d01a2193a010c05d00562c0401080498e122b82010c05d0056045457e80f90a22015c0e2814503ae07640a38431019a62241e18d6d0192123424d802107920122010cd6d091a0f0c99684310192009c0e280af00420b2c07d925c828f12bc58080690ce22bd4a5c8419113e2284407931b2ae2149c37d84c905565ca457940218a22071421880cd31120f0c6b680c9196e00842468049828e01220a2c51124aa2acc0a289612daa32da0a2cb0100d219c457a94b90832227c9e78950822b009c288805d038a1a942c587350e66098c387857f01fe49545598d6f03a60afc75b40ff85f20a2437b40f980ba063c2888057022a0564279870f250a03e400480190d7e059c399857f03be060c1a9844701fe5acc0a281a681ff0564387928509e6060c1a984470a22032c27b805701fe12440d08f370001060e0ac851101960454387928502ce1ccc02b806907ae04446da9163239a05d632591d082cf13cc28887250d620fbc9db925c82b3144429087371c5e5a7a08acbb9001203e202ec1c500b9030606a835880bb06ac197805d0182059a068c0d100e621ac98d8861101655c45918b11160a185429284c92e5103460688b13082a2c1a068c41f08322c0a026c04d043e191c11140798a920f1414240578196112402b860d00f20444c06873b28e649540e0818280f3015c0e284490c1a032c0de80a101a2161403c870d04fa16e44eb844c80f3015c06894730892183406581bd01420f4c0e2824d0562144402481c100f24972068c44900ae183406581bd0142071412682b101a2041c288808507ce00741e28115031e1ce208ac1c51b2e0b1c15a85b902b21132050c51124aa077c0b8801d2ecd015e0658449038a02840d5814f0226045402b80d081430284015816f92d601ca068c449019606f40e281a303424954b4387ee81432b74068816f0892032c0de81c504ae0284158826105aa099427284f503d24954b4383e6814302bc0ba80a081a3032c0c5816f032a034405781750142096c38240d1889207140b78621019606f40ca82b10472099c18f80d10226068c0d096d524aa1fba068c18b035a2b5c56f84fd01a23ddc2fe8e8c80af015c165416f8892032c0de81c503ba068c0d5816e8347112408980af034505be22481c5019606f40ee819502de08d405781a3035a2b5c33185fd041508d622480cb037a07740b781950222044c6da81ad0cc217f456b820b89622b7427e97ef310e082a0dec0410076) (q (ReplayFast.packedGroup 6 0xb7c1a6818b00a204ac2348179007e49dc3b494af0566055c1558069032e08e4a3a806f07ee05147004157869a02140d24155859205461438190829b391470082491ba9052e90e9455085a1a5ca944127838a0724c9c4039807213e2035c06b082a0552071c25519e6108c67440d385660812050c0410141013e8d182a31ff9003e07180d32c2e003c02781270176019c52480d3009e049c05d80e3002a07c2033c0a3243a003416f8015016200dc01f814d10da036c23485dd011e08ec74480670bbd02ee02080ec809f487428480e301a600548348917009e497405d4127824e038c0a58447002a1fd4746414b8a82038c0a4c01502834a14c9c41278a12038c069801532da14d4244848f06961d3c27b801d0e76161409340e381a6003c00a800d0a1205040b9843d029206c41a580e30afa15fcbf9951f07e665b4247874f09e60fa41598295305a06a20a4c01506620d520a0c00d01a6003c2bd80e32cde5c9c60d40e3a5960d2c127927305ad034e00a9770801f14240a080e301a600540a49939001e052c34c86a91061052e12d8374801f48ec0078d530d9a16b43a9414981c6160c91d800f1aa6034c0a44129802a04a20a4c2cf0365050626086cd2802038c069800d05020542007c0d3001d04a6285978a81c7354cb9a8f6f01a61b3426080150a3e487409482f9044e16f42e482d3026a0a2422d932f051a038c0099515071104d62fb85eb327104a690e8f6f026a48747b7800d002a138c27784f702525cd4271923b069616b209ac00d002a4f0ca8d876303ea0e0a094d92b0ec607d48348127a9aa64e2069c1c9038a130400a801f04de64e2044c4c1002a0bec834808924aa0b14069406d855a0bdc03641238bee197a007c4c1001d00f601e81159c5e009ca39402d9b0200b46f640f382de04540798d770552361a08ac16f1b420aa472140f38bfa092c0b78d9b055237ea01ec1c508ae11742448115088610fc09381230082558c6cb92512ac215e41c28023028202546f1803d01b606ec079403d807a08fc0e54123824e045422081c509da116c24984df09120fbcaf0968500760edc14186070245049e0138e2e8247564c0ae40039bfe000c6c44115892612241d98db50761042e07585a081e7063c6d740f1869a263a076c1e305ea077a073c0d5002d038e379812309410386af08126819b005cac940bfb1d213e2031c4970926117403140b78afe01140ef408d8b4e2f12027c4b90a0e11fc17a804e81130b1c669847f08d101e603c8b40810f0024af040838af60f8c08a40799d1a558c4c74075958e41a2038cb412ac2263a023ca3916a2011c622406f8a8201e202fc1fd0fa5015602f9052809f07bc0dc40398ce610a2006c055001a14244848445002a01bc01c8a6713f64dc40b680cd0d2e28448128161063e013c4c48a22807301bc00689ed088a00340378055007201c4a5e816d147d01c6037800d03322932037c071029600e403786c30a12519402a93ab189501c6284946500aa242403880bf12622d5a038c50928ca01540cc8c69007201bc284946500aa01c491e8a9b2dc62d9a038d4bd016e2bca037c90900aa1424a328c668073015400680e30a12242401c806f151e51946884039801a038c28481991522519401c406f80aa00340718445002a01bc53589ff02da0334340881b142901be071850928ca31ac02ac0e303ca242408282ef0d860154a7b820280ab25ac01289ed001b01d40069345088a493c484819901c601c406680bf00aa05540448af3297a33c202ad24f017e4d1406e801500de415473a841700aa2bd40358cf5297a33e203ac00d268a111492789090332038c03880cd002a020c0129055110204a404380750111021e0128bf5011a2bc2041c025010600e4c9a8aee801b48740068445002a0374070824100a501766f18ded047e38aa006c0dd001a54dc22280150ba64874a71400d888a005409a80710326066c0a4810b001a005406e8009010e055c161845b0c0a24240cc80e3019a111428d908b075e1d24a63927b01ce19b48cb827101da01747b685d1086609a492280f1044207dc8a4408780e2064c0cd814902160034004819901c6037422280150a36021c0ab86050586116c09a80f324f6039c3368270826b010409a4157922e566cc9c410b8c4a11140858664829305240049027002a055c1b9925d01e5055e0a48509088a17ec1f441498a12111402192870bf60f9a09ac03b0ba503360d795cc81130334676407180e2022202ac3c30a12015205bc6c30e06145c25a838c8113022405b85091212111400a9371239a105c63a40b7816e04d406e81bf12121114623816d0366493a05bca9701c6242404480b715b62b7c42d8acc811304d40a4808915a505260a48909088a05b456994bd190105260718c84826b0664641813502910556586802519dd0526284819926e231da09ac19916c6005422280b7082e0e2c06e806f1d7a1d1cb5a8f7c82532c4420b8b04811b1c1c177808d0bb6225407892e881c7112c071825e80c7018c01140e38a1251940718acf03321424947848f28ca4d74222869701c6242405f8129026a259c5c041358d0251f45ab4129888a1a5c484928f01c602fc284935d28ca123c57e896716fd038e222928f091e242401280e3025223bc31481ed0e9904a6284935d06ba) (ReplayFast.packedGroup 6 0x136002905c80970014c9c4027800a0b62000c0050001006e3f58005831e0154027801b004e0644002804d009605746c5810f022e03d439481372bc20264005817732220082026c19100aa144402880270162016c02683d50e560f8c394808508d25dac23b94af0915016e0c880050036009c02d405582da006c81680711dde03240138191031e065c030823d0e565e9402a907505523e72038c075004e063c1599277069a00140418d972ac604ec03880b90145020e0648027009a217c10983e5010501d600d8027032e558c043405baac6065a027c07500b6006c01380c901123d1c0278f03054e0a9414c8f691dc22f4c0908292809f013c044c0750036032401380891b2e558cab08543014e566c1598769052203da053c089004e558c00d8107032d028e00d913923ee08fc8c54089809a01d40b580858192217c0a2814280eb01d4042818f069a021a026c01b0c06013433a4087803640b4bbb903e810b009cbfa40758036009c0b380f480b7028c02d801b01e9016e051804f8076009caf0804a809b006c30189c710ad012e00d8043809e461c0fd8f32807f01a401cc04323e247bc31e91808037063c00d92870036009c01f80390322012c043979e8097006c064872f0e56042cb4f80f900b500e600d80270072012caba979e8097006c01380392f4a0d34068801b0a1a115c01f969e8073047c23480390036009c08c89692bc100fe3948190807303e41a680de8037012c00d8119016a006c025803902320324013815131e6031a00dc04b0072009c00d80c90bf600fc0c8811f068e126426e816f0dee04fc2e485bd01e60a12025c02700964a142a095610072094c2fd8347012a63a40c8811f09324f1c396822b045a52240aa404b807200fe0c8811f05f62ff201cc191023e0224234850f01f200142fd802700ea029c04a9285255663a42a493c7007e596c02683d908e2122c01c808502b6012c10a4039a41600e4034404d8cc6482c02640a7804e064428780751dc502260c88005023e009c1ab851100ea022406b8019014e0a4c0af8730814f032401380a702f2031a06bc1910a2217ec08f800506ae02241f7802700ea0324c748239278e03e42a085510d7611b40634089804e064428880750bf6025494292ab31d215042a4855104a64f1c116822b0d7626dc331995f241501d62fd94730c360fbc04a975280e3009c0b8930513bd011e0db8021037500e606480390086467c14f90d8808747d48c386390c8e462201ccffd1ffe18e47fc403585821be200ac2392f2a17ec941400f8246245a003c0072d56001cb3780152a3e0d62003c015000e11fc871800714920472003c00f002a04fc0038071001e078c004803500865e7c01c4043801e078c00486d5047100e600a850b152900d600781e300125584a3980db002a5e7c16d4007802a438c00380150619001e01a81af001e292400a851b01de07c48349939000e002c284814b243a01d435e86b90a961b2c26098b2806b06bc5248015006a07c483480fd0e66001c01b80430a125154b5f80392932014c53e403994920054834850903e2002c004993901de06bc28d83cf007217e40bb84f8807300540a09068806b00541f9921d0a1200545a0928708ca5e7a007c03908fe04fc023800f001a01a404480150072160c2bf87330af251cc23f85410a7e2924a2a921d0c6a47e453e827b01b6035c01a8681184a171c6244035806a2b2206bc13319a1011e007800d00d2022400a80390b0615fc399857928e611fc2a0853f149206bc06d80d728aa487431a8241008d035e01c847f01b600542c1857f28e60b6a023d1f914fa04e4023868d0d0e16c2023c181008d022601c85830afe15e42a1854100360aec37b8211011100e6007851b026215ec2b985090c1e05240be80d7098215ac7769499314209bc09283cd007203c206bc1310af65fcc00d853f0a860b0c2b9857d0c1e05f409f80db035e48740348a49002a05fc1d581032a1205ec06b417f826215ecbf9951e829305240bec1310a1214d41ee801521c50526098801507e60054098857b2fe604fc8cb81af026214242bd801b0a7e150c16185730afa5fcc307852f0912526409f80db243a01a452480150a362d04081809d131104c600a90690a820522081c1030262085c13d89ea82a3009c0a84179803255d44388ccc82df13943d6416d831e00140c84163a50a41a20b0c6070b161a9407f409f844a35ba04ec5410472027404f84f906625e8a0abc1570c9205fa0abd1cb0c8e45620aac9b707cd035e00480d681fb474c866824922c103de07b80fc828f00ecaf040f781ee08fc2664145804e49e208fc0510321040612e810082170324013814681ef05142db40c7818e0af202dc16300b63812027ccd7009e06347aa802701920464a398f69023e03dc7ae81e30a8615e40c38f631e7a0a747a381670432068c72f404f849608f48ea9137019204648fb810b008a3d24027410b84964754013947323c204648fb80c9047a44dc0f181db0a8615e40c391ef23460a748dd816704323b0408590fc81ef032402280f6823f032401381db2dfa03de7a4811e818f031c12382491e860a6407b4145828a0aa414d9144828b3f3414e8fbe8173032406d81850d1a1a1c05c8b3280df04646cb8916809b0134034403f82aa064439582c90036))) (q (ReplayFast.packedGroup 6 0x4b2023c4bf0085000e0018046812b000c071406b800601aa044c003036d020e0018c5e8103000c57d40758006318a02bc1c502661c3428582b5022d005e02b83e3002e13dc27584f109ca5a7c08c405780360f643318621250a013a00bc089002e015ca39811502d20f4202bc017010201d200bc089015a02241eb80830102003400b8057012a630411481190222026cc7440958006040408c4017801a005a044c081003501d6063812b00ea0f42041d255000d020604083e31b3e013a040c3e301020454077408187c60f4c1f084f902d251cc0a6407f81060ed40214073af3e0462033c1190036564c042405d89c213cc07c40598006167a022c00300b21c5c022942b0dae0174021806380d2169c028405d8e160474bec4045808a51fc0d3405982e604a42bd800b059d015600180a4808b0094082947f15b9010e185800318b900fe00181ba8073000c63440358cb600a2018c0f101ce0e54081402f8006157a016c0a301d602ea014c10b014e0e5403640178006022200ac0030271004e0018206801f000c039400b838a07240324003805e29240014007815a017a001c003010a004c04a800f001601340098003000e06bc17b8015012a02cc94380668027000c032400b8006004c025800b0026000c0958095001d002e00980030096002c04a80070006531c069400b8016004e0018013005e146c0068509002e01640908119013a62a200bc02f000e000ccad80652f3e00640ce401580060212009c00300234a1c032400f82ca0322005c12b0007000c007857903be002c004979f2da6006a007c00b0026000c00b8011055e003a008c0cd002a0bdc37b858303be00240148010801f005417b800f0dee00442c19918805317dc01f40178fea002e005800d005d002e01780290026000c00b857f03be002c0048c1d24de005417b804d0a3606bc2608509243a179424a81770bd900a600980030422010a009c003005e004c03f8055014d004e017800324aa23f406d8013002e00a492a8043016e306c0e34029805e000c92a88fd002e023406d92550052049402296b303be15040084029802e160cbc981df0012004200ac00724a200a2009c00d0006004c2bf8d6f0191004e02787f50035004611c8042800700c40a1802f000e075c0ec80c10a360354198832f0a1248740068141007214b402e80810132094c11880030022004c0bb8062800700bc198800d243a1424003851b065e0714001802d07de4974cad8015003208e416683f6802b008c0a982372f56005401a4003800e146c0e2979f011a0064cad80d1027a054c0018594813300c408c409789f21c9423d40818e8e02040098177012e057402196e50ffa17b42cc8634812f5e7c01680be80bb0f342fd8042807300bc90e8509000e075c34b95250bf60462018c143005e001c0eb81d90182146c06a8331065e0854a9b959b00620acc04b81530a124874006824100d20514c16837d007265b41f38489091611ec392870d04fd00e600685090fea146c29683dd085a017401c821d0b2a026413540398462098401c4145909623f20a1c02f039a001a0a0c5092a2a10b41e184b92a4900160028156827f00140b1413b800a0582007c005001d04e600282f2824f001409340ef800a03ba09ac005026904de00281c280bb001402e4053800a014a060c005018104ce0028bb881ab001406a4131800a2b1a096c0050dbd049600282da803f001400f40c5800a0312091c0050ba504860028600823f00147a7411d800a566208cc005131d045e0028734821f00147a5410b800a4722081c00522ad03f6002873881f3001439b40f7800a457a07ac0051df103ce00290c481e300148ac40ed800a3962074c0051e49039e0028e9a81bf001489040d7800a3a5205dc0051ea9016600283508053001400d8147005100b6002802c805f00bc02c805f800a1f7202cc005005e3a343f592850a821fd405d8359020e00a2017c005005e017c02c92872f3e438c00880090afe564caf080ed03be073412d82530cca08c42208449010101e600291632cfa3d5202cc00500be263c5a096d500820f7406087670052458c7c091d1239a086c02c405f800a00bc7b6805f131e2d04b6a804101820874073405f800a4a1c8718db500510166002833900bd00be002851100b2035c5dc802f00f1035e002851100b2005c306806901ae0f7406f40e78ece09aa06fc0050052458c8e6822902e9035e002860d00d2183c2888059038a034400b81eb01ce0d44060898f04b6035c06f8a37045d037e002851100b2005c114802881af0014288805901ce0d441978017036a0302068c0050a2209f4068869d0e690346002827d04c64f02064c0050051031e0028e30814b029456640b9800a475a05ac0051b5d02b600280ac80c7072405f825900c5017e87d80e900bd029e0028eb6814700148b14099842a48d2047c00523a902360069592811306ec0264087800a430a042c00521c5020e002820e80eb00147174071800a389a036c005239901960028b4080c300144008f7480ab0014030800d243a01a403280550bba2392032c00500ca0184003821105ee07cc01896e704190186003800d243a01a4030805500da1304096826f00b50186002921d001a1b5c2ee808d23a1016e002987c80ab48740474051800a4742027c0051d19) (q (ReplayFast.packedGroup 5 0x10ec0174043821a00ba020c07b005d00f6067802e8077032c017403980ee00ba01bc0af005d00ce083802e805b030c01740278012019a010c0090091007603e804280370024c1a4019887e010a002c005011d002e0198111005d00260048511001604c4027400b80360026004802f001600642f88239013601e200cc11900170044004991b002200dc004802f0a22002c30680650c1e0f741f183d51b6a051cb6a802d00d6006405980930276025c02c806904f62d3a00ccdb5092600f483c84090086006413b809500e1006627884ef1be637d41c981a080130024030801d0109002600480530031007e08780f3048e040a00cc085004e15fc00f80190021007e00880210086009c2bf801f0012043401d8d6f2e66016408c85f100c615fc332967900ae275a010c009011201140104027803a04ac0048511004e03f4385873b0042111c044402780ba04ac28883ef276e01b200ec0530013004401c801d00be002405880af0212028403e81970a2263a40e08194803b00240588039015e007401380a4803b002401c8511009601bca3980fd00820072013d5e7004d00e600480af2f3e002405780110e92002c03296d5056e053cb008014801300240c1401980fa35ba004c137003202d40048daa803305a40a38010801317c409b857f003e1444b4f979f02361c3439280090032578414b80ff1b6a027c01c406da4ba1ac4a3940619b6a0042029c1070021010608480108073031402c403595ba009401c403181f6020a016c2252da900a600b8c28802300b401483e3006a00040188029002200b2018c029005a0f7401680292daa00d4034807f008216fc2c8804300da00c2020c07f006a00a402084bf09825f12020cd51008100d60208029005a00d4021844f013a001a020c029005a00bc02080530122566c056404180520f740164029805a017c02080290fea54dc04780a7005200bc03080e5014501ae273816901c100a6047802d010202a405b8069013200142c880b1015e00a42bb992907c249240359305009604d409f406b811e001404c85910bfe049c16686ab03a202e403580f1047e51d406f4029810202dc0148042816f02a405b40b984fa4f1a05bd21d000102a6040802d002e00a4003809d0085029e073823f01ad027603f95f32da502062248080805b006c08c802d01520274040802c813b029c016809d0222097433240a9817a0442053c02d017a029c088406d80da190c05c40a78cb602062238000805b00bc0168080814b144410040818246039c076812f04ee09ec054808f010202761eb865b088204b402140998132192431d80f6813305640784035806a) (ReplayFast.packedGroup 4 0x200ac01280018006012c024803f0001000e0058017008a0fac018801100e6022c00180132d46047c043801f003603a410480f480070114005800d002e0fac039802d005e00440028029283e00c400e800300850016003800d00d201640188011000a08bc010800f0b4e0022007c00d00d2142400e8019002600cc2d4811e801300c40284007802a002c00b8009006a001c02c80550022007401c80410966008c1f585fd310e003a011c03b006e00cc0a785f500460714032400b806201a40138037007a51d4002802100c9001e009803b00b200c40268667000e011cb6a800a808f011c333404daf4e01a2018c03100c202b2018c031008b0044019804c80630fac00b80308087021c00f8393023d00f6332803c807f010c026403d845e01a200dc01b0f0900c6034800900b600d2012c03f0099006e012801b00570034034827b01b1006e012800d00d2012400d804d0012004401a80330bfe023c0158415003a013a015c009010e0234055401b806200f40128045009a0044019850900366222012c02500560052027c04703ce04aa023d6a3015900960128074803710b41e1800d003635fa00cc047003214c200dc5eb003500fe06e803e805f044c017401d803a00ba025c449005d0126223802e808b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37237 : (runProg 6 (evenMask 217) (s37237,get4 s37237 0) p37237).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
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
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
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
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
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
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h16 h22 h27 h30 h64 h76 h78 h87 h88 h91 h93 h102 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s37237 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3641,(R (R Z7292 u64 64) u128 128),(R u1 Z3 1)⟩,⟨Z998,Z4768,Z998,Z998⟩,⟨Z2021,(R (R Z5588 u27 27) u91 91),Z2021,Z2021⟩,⟨(R Z2755 u38 38),(R (R (R Z6492 u64 64) u88 88) u128 128),(R Z2755 u38 38),(R Z2755 u38 38)⟩⟩,⟨⟨(R Z189 u76 76),Z3863,Z7406,(R Z189 u76 76)⟩,⟨Z1221,Z4895,Z1221,Z1221⟩,⟨(R u43 Z2222 43),(R (R Z5690 u27 27) u91 91),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2958,Z6785,Z2958,Z2958⟩⟩,⟨⟨Z383,(R Z4210 u93 93),(R Z7568 u88 88),Z383⟩,⟨(R (R Z1463 u76 76) u91 91),(R Z5156 u78 78),(R (R Z1463 u76 76) u91 91),(R (R Z1463 u76 76) u91 91)⟩,⟨(R u45 Z2335 45),Z5779,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3105,Z6944,Z3105,Z3105⟩⟩,⟨⟨(R Z696 u30 30),(R Z4530 u93 93),(R (R (R Z7681 u64 64) u88 88) u128 128),(R Z696 u30 30)⟩,⟨(R u107 Z1815 107),Z5275,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2556 113),(R Z6066 u30 30),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3388,(R (R (R Z7144 u30 30) u64 64) u128 128),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3713,(R Z7322 u16 16),(R u65 Z32 65)⟩,⟨Z1024,Z4795,Z1024,Z1024⟩,⟨Z2067,Z5621,Z2067,Z2067⟩,⟨(R u87 Z2817 87),(R (R Z6566 u64 64) u128 128),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z244,Z3885,(R Z7430 u88 88),Z244⟩,⟨Z1316,(R Z5067 u78 78),Z1316,Z1316⟩,⟨(R u107 Z2241 107),(R (R Z5706 u27 27) u91 91),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2983,(R (R (R Z6828 u64 64) u88 88) u128 128),Z2983,Z2983⟩⟩,⟨⟨(R u65 Z440 65),Z4274,(R Z7599 u30 30),(R u65 Z440 65)⟩,⟨Z1575,(R Z5180 u78 78),Z1575,Z1575⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5803,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3183 u30 30),(R Z6971 u88 88),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z772,Z4582,Z7728,Z772⟩,⟨Z1861,Z5304,Z1861,Z1861⟩,⟨Z2626,Z6218,Z2626,Z2626⟩,⟨Z3455,(R Z7190 u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3764,(R Z7343 u16 16),(R u65 Z67 65)⟩,⟨(R u22 Z1101 22),(R (R Z4840 u27 27) u91 91),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u102 Z2087 102),Z5647,(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨Z2847,Z6690,Z2847,Z2847⟩⟩,⟨⟨Z328,Z4032,(R (R Z7452 u64 64) u128 128),Z328⟩,⟨Z1345,(R (R Z5116 u78 78) u93 93),Z1345,Z1345⟩,⟨(R u107 Z2274 107),(R Z5724 u93 93),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2999,(R (R Z6880 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R Z509 u76 76),Z4468,(R Z7638 u88 88),(R Z509 u76 76)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5202,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2507 113),Z5850,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3234 u64 64),Z6993,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4680,(R (R (R Z7775 u30 30) u64 64) u128 128),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u45 Z1905 45),(R (R (R Z5352 u27 27) u91 91) u93 93),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2665,Z6318,Z2665,Z2665⟩,⟨Z3506,(R Z7228 u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3826,(R (R (R Z7376 u16 16) u64 64) u128 128),(R u65 Z130 65)⟩,⟨(R u87 Z1192 87),Z4859,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2175,(R (R Z5666 u27 27) u91 91),Z2175,Z2175⟩,⟨(R Z2889 u88 88),(R Z6736 u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z356,(R Z4156 u78 78),(R Z7489 u88 88),Z356⟩,⟨Z1424,(R (R Z5138 u78 78) u93 93),Z1424,Z1424⟩,⟨(R u109 Z2315 109),(R Z5749 u93 93),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3074 u64 64),(R (R Z6916 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u12 Z589 12),(R (R Z4495 u27 27) u91 91),(R (R Z7658 u30 30) u88 88),(R u12 Z589 12)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5255 u27 27) u91 91),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2523 49),Z5870,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3327,(R (R Z7026 u64 64) u128 128),Z3327,Z3327⟩⟩,⟨⟨Z933,Z4722,(R (R Z7829 u64 64) u128 128),Z933⟩,⟨(R u102 Z1987 102),Z5378,(R u102 Z1987 102),(R u102 Z1987 102)⟩,⟨Z2681,Z6420,Z2681,Z2681⟩,⟨Z3609,Z7253,Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3660,(R Z7297 u16 16),(R u65 Z20 65)⟩,⟨Z1002,Z4774,Z1002,Z1002⟩,⟨Z2044,(R (R Z5593 u27 27) u91 91),Z2044,Z2044⟩,⟨Z2771,Z6518,Z2771,Z2771⟩⟩,⟨⟨(R Z193 u76 76),Z3873,Z7413,(R Z193 u76 76)⟩,⟨(R Z1275 u27 27),Z4899,(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨(R u107 Z2226 107),(R (R Z5694 u27 27) u91 91),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2963,(R Z6794 u88 88),Z2963,Z2963⟩⟩,⟨⟨Z392,Z4236,(R Z7573 u88 88),Z392⟩,⟨Z1480,(R Z5161 u78 78),Z1480,Z1480⟩,⟨(R u109 (R u102 Z2357 102) 109),Z5783,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨(R u45 Z3121 45),Z6954,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4540 u93 93),(R (R (R Z7686 u64 64) u88 88) u128 128),(R Z746 u16 16)⟩,⟨Z1833,Z5281,Z1833,Z1833⟩,⟨(R u49 Z2576 49),(R (R Z6098 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3394,(R Z7175 u16 16),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3719,(R Z7328 u16 16),(R u1 Z38 1)⟩,⟨Z1031,(R (R Z4826 u27 27) u91 91),Z1031,Z1031⟩,⟨(R Z2075 u38 38),Z5632,(R Z2075 u38 38),(R Z2075 u38 38)⟩,⟨(R u87 Z2822 87),(R Z6582 u30 30),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u22 Z261 22),Z3982,(R Z7435 u30 30),(R u22 Z261 22)⟩,⟨Z1323,(R Z5071 u78 78),Z1323,Z1323⟩,⟨(R u43 Z2245 43),(R Z5711 u93 93),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2987,Z6843,Z2987,Z2987⟩⟩,⟨⟨Z459,(R (R Z4421 u27 27) u91 91),Z7608,Z459⟩,⟨(R (R Z1593 u23 23) u27 27),(R Z5185 u78 78),(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5811,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3193,(R Z6975 u88 88),Z3193,Z3193⟩⟩,⟨⟨Z776,Z4602,(R Z7734 u30 30),Z776⟩,⟨Z1875,Z5311,Z1875,Z1875⟩,⟨Z2646,(R Z6244 u16 16),Z2646,Z2646⟩,⟨Z3462,Z7194,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3773,(R (R (R Z7352 u16 16) u64 64) u128 128),(R u65 Z71 65)⟩,⟨(R u22 Z1108 22),(R (R Z4845 u27 27) u91 91),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R u102 Z2091 102),Z5652,(R u102 Z2091 102),(R u102 Z2091 102)⟩,⟨Z2856,(R (R Z6710 u64 64) u128 128),Z2856,Z2856⟩⟩,⟨⟨Z333,Z4040,(R Z7456 u30 30),Z333⟩,⟨Z1349,(R Z5124 u78 78),Z1349,Z1349⟩,⟨(R u45 Z2299 45),(R Z5736 u93 93),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3021 u27 27),(R Z6892 u30 30),(R Z3021 u27 27),(R Z3021 u27 27)⟩⟩,⟨⟨(R u43 (R u12 Z516 12) 43),(R (R (R Z4472 u27 27) u91 91) u93 93),(R (R Z7643 u30 30) u88 88),(R u43 (R u12 Z516 12) 43)⟩,⟨Z1654,(R (R Z5235 u27 27) u91 91),Z1654,Z1654⟩,⟨(R u113 Z2511 113),Z5854,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3248,(R Z7001 u30 30),Z3248,Z3248⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4696,(R (R (R Z7781 u30 30) u64 64) u128 128),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u109 Z1931 109),(R (R Z5358 u27 27) u91 91),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2669,Z6330,Z2669,Z2669⟩,⟨Z3550,(R Z7233 u88 88),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3830,(R Z7389 u16 16),(R u12 Z150 12)⟩,⟨(R (R u87 Z1196 87) u88 88),Z4866,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2179,(R (R Z5670 u27 27) u91 91),Z2179,Z2179⟩,⟨(R u49 Z2902 49),(R Z6752 u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z363,(R Z4172 u78 78),(R Z7506 u88 88),Z363⟩,⟨(R u12 Z1429 12),(R (R Z5143 u78 78) u93 93),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u109 Z2320 109),Z5754,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3078 u64 64),(R (R Z6923 u16 16) u30 30),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4499 u27 27) u91 91),(R Z7665 u88 88),(R u45 Z622 45)⟩,⟨(R Z1754 u38 38),(R Z5259 u93 93),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u49 Z2527 49),Z5972,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3339,(R (R Z7036 u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨(R u87 Z968 87),(R Z4752 u78 78),Z7837,(R u87 Z968 87)⟩,⟨(R u102 Z1991 102),Z5388,(R u102 Z1991 102),(R u102 Z1991 102)⟩,⟨(R u49 Z2700 49),(R Z6454 u88 88),(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3614,(R Z7261 u30 30),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3686,(R Z7303 u16 16),(R u65 Z24 65)⟩,⟨Z1006,Z4781,Z1006,Z1006⟩,⟨Z2049,(R (R Z5597 u27 27) u91 91),Z2049,Z2049⟩,⟨(R Z2782 u86 86),(R (R Z6530 u64 64) u128 128),(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨(R u65 Z221 65),Z3877,Z7421,(R u65 Z221 65)⟩,⟨(R Z1304 u91 91),Z4903,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u107 Z2230 107),(R (R Z5698 u27 27) u91 91),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2970,(R Z6806 u88 88),Z2970,Z2970⟩⟩,⟨⟨(R Z402 u88 88),Z4243,Z7578,(R Z402 u88 88)⟩,⟨(R Z1491 u30 30),(R Z5172 u78 78),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u109 (R u102 Z2363 102) 109),Z5787,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨(R u109 Z3143 109),Z6961,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z751,(R Z4548 u93 93),Z7695,Z751⟩,⟨Z1847,Z5294,Z1847,Z1847⟩,⟨(R u113 Z2602 113),(R Z6134 u30 30),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3433,(R (R Z7179 u16 16) u30 30),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3741,(R (R Z7333 u16 16) u88 88),(R u1 Z42 1)⟩,⟨(R Z1040 u88 88),Z4831,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u102 Z2079 102),Z5638,(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨(R u87 Z2831 87),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u102 Z286 102),(R (R Z4004 u27 27) u91 91),(R (R Z7443 u64 64) u128 128),(R u102 Z286 102)⟩,⟨Z1335,(R (R Z5077 u78 78) u93 93),Z1335,Z1335⟩,⟨(R u43 (R u12 Z2249 12) 43),(R Z5715 u93 93),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨Z2991,(R Z6850 u30 30),Z2991,Z2991⟩⟩,⟨⟨(R u12 Z472 12),Z4432,(R (R Z7622 u64 64) u128 128),(R u12 Z472 12)⟩,⟨(R u87 Z1607 87),(R Z5189 u78 78),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨Z2483,Z5816,Z2483,Z2483⟩,⟨(R Z3205 u128 128),(R Z6980 u88 88),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z823,Z4612,(R (R (R Z7740 u30 30) u64 64) u128 128),Z823⟩,⟨Z1884,Z5343,Z1884,Z1884⟩,⟨Z2651,(R Z6280 u16 16),Z2651,Z2651⟩,⟨Z3467,(R Z7215 u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3795,(R Z7360 u16 16),(R u1 Z99 1)⟩,⟨(R (R u22 Z1117 22) u30 30),(R Z4849 u93 93),(R (R u22 Z1117 22) u30 30),(R (R u22 Z1117 22) u30 30)⟩,⟨Z2095,(R (R (R Z5657 u27 27) u91 91) u93 93),Z2095,Z2095⟩,⟨(R Z2865 u64 64),Z6717,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u87 Z340 87),(R Z4122 u78 78),Z7463,(R u87 Z340 87)⟩,⟨Z1353,(R (R (R Z5129 u27 27) u78 78) u91 91),Z1353,Z1353⟩,⟨(R u45 Z2307 45),(R Z5740 u93 93),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u107 Z3037 107),Z6904,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4480 u27 27) u91 91),(R Z7648 u88 88),(R u107 Z556 107)⟩,⟨(R (R Z1673 u88 88) u128 128),Z5245,(R (R Z1673 u88 88) u128 128),(R (R Z1673 u88 88) u128 128)⟩,⟨(R u113 Z2515 113),Z5859,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3261 u128 128),(R Z7005 u30 30),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u22 Z895 22),Z4702,(R (R (R Z7790 u30 30) u64 64) u128 128),(R u22 Z895 22)⟩,⟨(R u102 Z1975 102),(R (R Z5362 u27 27) u91 91),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2673,Z6344,Z2673,Z2673⟩,⟨Z3561,Z7238,Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z160,Z3849,(R (R (R Z7394 u16 16) u64 64) u128 128),Z160⟩,⟨(R u22 Z1212 22),Z4873,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2203,(R (R Z5675 u27 27) u91 91),Z2203,Z2203⟩,⟨(R u113 Z2934 113),(R Z6766 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z372,(R Z4180 u78 78),Z7525,Z372⟩,⟨(R u12 Z1433 12),(R (R Z5147 u78 78) u93 93),(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u109 Z2324 109),Z5760,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3094,Z6933,Z3094,Z3094⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4505 u27 27) u91 91),(R (R (R Z7672 u64 64) u88 88) u128 128),(R u45 Z634 45)⟩,⟨(R u102 Z1769 102),(R Z5264 u93 93),(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R u49 Z2532 49),(R Z5994 u30 30),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3357,Z7074,Z3357,Z3357⟩⟩,⟨⟨Z990,(R Z4758 u78 78),(R (R Z7847 u64 64) u128 128),Z990⟩,⟨(R u102 Z1995 102),Z5408,(R u102 Z1995 102),(R u102 Z1995 102)⟩,⟨(R u113 Z2714 113),(R Z6464 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3618,Z7270,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3696,(R Z7310 u16 16),(R u65 Z28 65)⟩,⟨Z1017,(R (R Z4787 u27 27) u91 91),Z1017,Z1017⟩,⟨Z2057,Z5612,Z2057,Z2057⟩,⟨Z2804,Z6554,Z2804,Z2804⟩⟩,⟨⟨(R u65 Z231 65),Z3881,(R (R Z7425 u30 30) u88 88),(R u65 Z231 65)⟩,⟨Z1309,(R (R Z5062 u78 78) u93 93),Z1309,Z1309⟩,⟨(R u107 Z2236 107),(R (R Z5702 u27 27) u91 91),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2976,(R Z6818 u88 88),Z2976,Z2976⟩⟩,⟨⟨(R u1 Z408 1),Z4252,(R (R Z7587 u64 64) u128 128),(R u1 Z408 1)⟩,⟨(R (R Z1568 u78 78) u93 93),(R Z5176 u78 78),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5799,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3179 u64 64),Z6966,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z756,Z4572,(R (R (R Z7704 u30 30) u64 64) u128 128),Z756⟩,⟨Z1853,Z5299,Z1853,Z1853⟩,⟨(R u113 Z2612 113),Z6176,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3439,(R Z7185 u16 16),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3760,(R (R Z7339 u16 16) u88 88),(R u65 Z63 65)⟩,⟨(R (R Z1093 u86 86) u93 93),Z4836,(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨Z2083,Z5643,Z2083,Z2083⟩,⟨Z2841,(R (R Z6650 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨Z315,Z4014,Z7448,Z315⟩,⟨Z1341,(R Z5085 u78 78),Z1341,Z1341⟩,⟨(R u107 Z2269 107),(R Z5720 u93 93),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2995,Z6859,Z2995,Z2995⟩⟩,⟨⟨Z505,Z4452,(R (R Z7632 u64 64) u128 128),Z505⟩,⟨Z1625,Z5195,Z1625,Z1625⟩,⟨(R u49 Z2490 49),Z5845,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3209,Z6988,Z3209,Z3209⟩⟩,⟨⟨(R Z827 u78 78),Z4658,Z7764,(R Z827 u78 78)⟩,⟨Z1888,Z5348,Z1888,Z1888⟩,⟨Z2661,Z6308,Z2661,Z2661⟩,⟨Z3500,Z7223,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3813,(R (R Z7366 u16 16) u30 30),(R u65 Z117 65)⟩,⟨(R u87 Z1188 87),(R Z4855 u93 93),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R (R Z5661 u27 27) u91 91) u93 93),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2872,(R Z6722 u30 30),Z2872,Z2872⟩⟩,⟨⟨(R u87 Z346 87),(R (R Z4146 u78 78) u93 93),(R (R Z7482 u64 64) u128 128),(R u87 Z346 87)⟩,⟨Z1357,(R (R (R Z5134 u27 27) u78 78) u91 91),Z1357,Z1357⟩,⟨(R u45 Z2311 45),(R Z5745 u93 93),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3056,(R Z6908 u30 30),Z3056,Z3056⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z4491 u27 27) u91 91),(R (R Z7654 u30 30) u88 88),(R u12 Z579 12)⟩,⟨(R (R Z1677 u88 88) u128 128),(R (R Z5249 u27 27) u91 91),(R (R Z1677 u88 88) u128 128),(R (R Z1677 u88 88) u128 128)⟩,⟨(R u113 Z2519 113),Z5864,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3318,Z7014,Z3318,Z3318⟩⟩,⟨⟨Z924,Z4712,(R (R (R Z7796 u30 30) u64 64) u128 128),Z924⟩,⟨(R u102 Z1982 102),(R Z5370 u93 93),(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨Z2677,(R Z6366 u30 30),Z2677,Z2677⟩,⟨Z3591,Z7246,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z177,Z3859,Z7401,Z177⟩,⟨(R u22 Z1216 22),Z4887,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R u43 Z2211 43),(R (R Z5679 u27 27) u91 91),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z2947,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2947,Z2947⟩⟩,⟨⟨(R Z378 u16 16),Z4202,(R Z7534 u30 30),(R Z378 u16 16)⟩,⟨Z1454,(R Z5152 u78 78),Z1454,Z1454⟩,⟨(R u109 Z2328 109),Z5773,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3101 u128 128),(R Z6937 u30 30),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z4510 u27 27) u91 91),(R (R (R Z7677 u64 64) u88 88) u128 128),(R (R Z692 u16 16) u30 30)⟩,⟨(R u102 Z1774 102),Z5268,(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u113 Z2552 113),(R Z6038 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3375,(R Z7113 u88 88),Z3375,Z3375⟩⟩,⟨⟨Z994,(R Z4764 u78 78),(R (R Z7852 u64 64) u128 128),Z994⟩,⟨Z2012,Z5414,Z2012,Z2012⟩,⟨(R u113 Z2725 113),(R Z6476 u88 88),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3633,(R (R Z7286 u64 64) u128 128),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3653,(R Z7294 u16 16),(R u1 Z9 1)⟩,⟨Z999,Z4771,Z999,Z999⟩,⟨Z2022,(R (R Z5589 u27 27) u91 91),Z2022,Z2022⟩,⟨Z2762,Z6494,Z2762,Z2762⟩⟩,⟨⟨Z190,Z3864,(R (R Z7410 u64 64) u128 128),Z190⟩,⟨(R Z1226 u23 23),Z4896,(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨(R u43 Z2223 43),(R (R Z5691 u27 27) u91 91),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2959,Z6788,Z2959,Z2959⟩⟩,⟨⟨Z384,Z4216,(R (R Z7569 u30 30) u88 88),Z384⟩,⟨(R (R Z1464 u76 76) u91 91),(R Z5158 u78 78),(R (R Z1464 u76 76) u91 91),(R (R Z1464 u76 76) u91 91)⟩,⟨(R u45 Z2336 45),Z5780,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u45 Z3108 45),(R (R Z6945 u64 64) u128 128),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z4534 u93 93),(R Z7682 u88 88),(R (R Z697 u16 16) u30 30)⟩,⟨(R u107 Z1818 107),Z5276,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2557 113),Z6070,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3390,Z7148,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3715,(R (R Z7323 u16 16) u30 30),(R u65 Z34 65)⟩,⟨Z1025,Z4796,Z1025,Z1025⟩,⟨Z2068,Z5622,Z2068,Z2068⟩,⟨Z2818,(R (R Z6568 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨Z247,Z3886,(R Z7432 u88 88),Z247⟩,⟨Z1317,(R Z5068 u78 78),Z1317,Z1317⟩,⟨Z2242,(R (R Z5707 u27 27) u91 91),Z2242,Z2242⟩,⟨Z2984,(R Z6830 u30 30),Z2984,Z2984⟩⟩,⟨⟨(R u65 Z446 65),Z4276,(R Z7600 u30 30),(R u65 Z446 65)⟩,⟨Z1576,(R Z5182 u78 78),Z1576,Z1576⟩,⟨Z2435,Z5805,Z2435,Z2435⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z6972 u88 88),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨Z773,Z4584,(R (R Z7729 u64 64) u128 128),Z773⟩,⟨Z1862,Z5307,Z1862,Z1862⟩,⟨Z2628,(R (R Z6230 u64 64) u128 128),Z2628,Z2628⟩,⟨Z3456,Z7191,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3765,(R (R Z7344 u16 16) u30 30),(R u65 Z68 65)⟩,⟨(R u22 Z1102 22),(R (R Z4842 u27 27) u91 91),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u102 Z2088 102),Z5649,(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨Z2850,Z6694,Z2850,Z2850⟩⟩,⟨⟨(R u87 Z329 87),Z4034,(R Z7453 u30 30),(R u87 Z329 87)⟩,⟨Z1346,(R Z5117 u78 78),Z1346,Z1346⟩,⟨(R u107 Z2276 107),(R Z5733 u93 93),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u43 Z3005 43),(R (R Z6882 u64 64) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z510 u78 78),(R (R (R Z4469 u27 27) u91 91) u93 93),(R Z7639 u88 88),(R Z510 u78 78)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5204,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2508 113),Z5851,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3235 u64 64),Z6997,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4684,(R Z7776 u30 30),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u109 (R u102 Z1918 102) 109),(R (R Z5353 u27 27) u91 91),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨Z2666,Z6320,Z2666,Z2666⟩,⟨Z3531,(R (R Z7229 u30 30) u88 88),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z139,Z3827,(R Z7378 u16 16),Z139⟩,⟨(R u87 Z1193 87),Z4861,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2176,(R (R Z5667 u27 27) u91 91),Z2176,Z2176⟩,⟨(R (R Z2890 u88 88) u128 128),(R Z6739 u30 30),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨Z357,(R Z4166 u78 78),(R Z7492 u30 30),Z357⟩,⟨(R u12 Z1425 12),(R (R Z5139 u78 78) u93 93),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2316 109),(R Z5750 u93 93),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3075 u64 64),(R Z6917 u16 16),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R (R Z4496 u27 27) u91 91),(R (R (R (R Z7659 u30 30) u64 64) u88 88) u128 128),(R (R u12 Z590 12) u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5256 u27 27) u91 91),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2524 49),Z5872,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3328,(R (R Z7030 u64 64) u128 128),Z3328,Z3328⟩⟩,⟨⟨(R Z934 u86 86),Z4724,Z7833,(R Z934 u86 86)⟩,⟨(R u102 Z1988 102),Z5384,(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨(R u49 Z2682 49),(R (R Z6446 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3610,Z7255,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3680,(R (R Z7298 u16 16) u30 30),(R u65 Z21 65)⟩,⟨Z1003,Z4775,Z1003,Z1003⟩,⟨Z2046,(R (R Z5594 u27 27) u91 91),Z2046,Z2046⟩,⟨(R u102 Z2772 102),Z6520,(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨Z194,Z3874,(R Z7414 u30 30),Z194⟩,⟨(R Z1278 u27 27),Z4900,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u107 Z2227 107),(R (R Z5695 u27 27) u91 91),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2964,(R Z6797 u30 30),Z2964,Z2964⟩⟩,⟨⟨Z394,Z4238,(R Z7574 u88 88),Z394⟩,⟨Z1484,(R Z5162 u78 78),Z1484,Z1484⟩,⟨(R u109 Z2358 109),Z5784,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 Z3134 109),(R (R Z6958 u64 64) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4542 u93 93),(R (R (R Z7687 u64 64) u88 88) u128 128),(R Z747 u16 16)⟩,⟨Z1837,Z5282,Z1837,Z1837⟩,⟨(R u49 Z2579 49),(R (R Z6100 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3395,(R (R Z7176 u16 16) u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3722,(R Z7330 u16 16),(R u1 Z39 1)⟩,⟨(R Z1036 u88 88),(R Z4827 u93 93),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u102 Z2076 102),Z5633,(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨(R u87 Z2823 87),(R Z6586 u30 30),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u22 Z264 22),Z3984,Z7436,(R u22 Z264 22)⟩,⟨Z1327,(R Z5072 u78 78),Z1327,Z1327⟩,⟨(R u43 (R u12 Z2246 12) 43),(R Z5712 u93 93),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨Z2988,(R (R Z6847 u64 64) u128 128),Z2988,Z2988⟩⟩,⟨⟨(R u12 Z460 12),(R (R Z4422 u27 27) u91 91),(R (R Z7611 u64 64) u128 128),(R u12 Z460 12)⟩,⟨(R (R Z1597 u23 23) u27 27),(R Z5186 u78 78),(R (R Z1597 u23 23) u27 27),(R (R Z1597 u23 23) u27 27)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5812,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3202,(R Z6976 u88 88),Z3202,Z3202⟩⟩,⟨⟨Z811,Z4604,(R Z7736 u30 30),Z811⟩,⟨Z1876,Z5312,Z1876,Z1876⟩,⟨Z2647,(R (R Z6246 u16 16) u88 88),Z2647,Z2647⟩,⟨Z3463,Z7198,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z87,Z3774,(R (R Z7353 u16 16) u30 30),Z87⟩,⟨(R u22 Z1111 22),(R (R Z4846 u27 27) u91 91),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z2092,(R (R (R Z5653 u27 27) u91 91) u93 93),Z2092,Z2092⟩,⟨Z2859,(R (R Z6712 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u87 Z334 87),Z4042,(R Z7457 u30 30),(R u87 Z334 87)⟩,⟨Z1350,(R Z5125 u78 78),Z1350,Z1350⟩,⟨(R u45 Z2300 45),(R Z5737 u93 93),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u107 Z3028 107),Z6895,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),(R (R Z4474 u27 27) u91 91),(R Z7644 u88 88),(R u43 (R u12 Z519 12) 43)⟩,⟨Z1657,Z5241,Z1657,Z1657⟩,⟨(R u113 Z2512 113),Z5855,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3252,(R Z7002 u30 30),Z3252,Z3252⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4698,(R Z7782 u30 30),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u102 Z1970 102),(R (R Z5359 u27 27) u91 91),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2670,Z6334,Z2670,Z2670⟩,⟨Z3553,(R Z7234 u88 88),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3831,(R (R (R Z7391 u16 16) u64 64) u128 128),(R u12 Z152 12)⟩,⟨(R (R u87 Z1197 87) u88 88),Z4867,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2195,(R (R Z5671 u27 27) u91 91),Z2195,Z2195⟩,⟨(R u113 Z2921 113),(R Z6755 u30 30),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z365,(R Z4174 u78 78),(R Z7507 u88 88),Z365⟩,⟨(R u12 Z1430 12),(R (R Z5144 u78 78) u93 93),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u109 Z2321 109),Z5757,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3087,(R Z6924 u16 16),Z3087,Z3087⟩⟩,⟨⟨(R u45 Z625 45),(R (R Z4500 u27 27) u91 91),(R (R (R Z7666 u64 64) u88 88) u128 128),(R u45 Z625 45)⟩,⟨Z1755,(R Z5261 u93 93),Z1755,Z1755⟩,⟨(R u49 Z2528 49),(R Z5984 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3351,Z7040,Z3351,Z3351⟩⟩,⟨⟨(R u87 Z969 87),(R Z4755 u78 78),(R (R Z7841 u64 64) u128 128),(R u87 Z969 87)⟩,⟨(R u102 Z1992 102),Z5389,(R u102 Z1992 102),(R u102 Z1992 102)⟩,⟨(R u113 Z2708 113),(R Z6456 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3615,(R Z7263 u30 30),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3688,(R Z7305 u16 16),(R u65 Z25 65)⟩,⟨Z1007,Z4782,Z1007,Z1007⟩,⟨Z2054,(R Z5598 u93 93),Z2054,Z2054⟩,⟨Z2787,(R (R Z6532 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z225 65),Z3878,(R (R Z7422 u64 64) u128 128),(R u65 Z225 65)⟩,⟨(R Z1305 u93 93),(R Z5057 u78 78),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u107 Z2232 107),(R (R Z5699 u27 27) u91 91),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2971,Z6808,Z2971,Z2971⟩⟩,⟨⟨(R Z403 u88 88),Z4244,(R Z7579 u30 30),(R Z403 u88 88)⟩,⟨Z1492,(R Z5173 u78 78),Z1492,Z1492⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5788,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u109 Z3145 109),(R Z6962 u30 30),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z752,(R Z4549 u93 93),(R (R Z7696 u64 64) u128 128),Z752⟩,⟨Z1849,Z5295,Z1849,Z1849⟩,⟨(R u113 Z2603 113),Z6154,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3434,(R Z7182 u16 16),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3756,(R (R (R Z7334 u16 16) u30 30) u88 88),(R u1 Z44 1)⟩,⟨(R Z1041 u88 88),Z4833,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2080,Z5639,Z2080,Z2080⟩,⟨(R u87 Z2833 87),(R (R Z6626 u64 64) u128 128),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z4006 u93 93),(R Z7444 u30 30),(R (R Z294 u78 78) u86 86)⟩,⟨Z1337,(R Z5078 u78 78),Z1337,Z1337⟩,⟨(R u43 Z2250 43),(R Z5716 u93 93),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2992,(R Z6851 u30 30),Z2992,Z2992⟩⟩,⟨⟨(R u12 Z475 12),Z4436,Z7623,(R u12 Z475 12)⟩,⟨Z1608,(R Z5190 u78 78),Z1608,Z1608⟩,⟨(R Z2484 u128 128),Z5839,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R Z3206 u128 128),(R (R (R Z6981 u64 64) u88 88) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R (R Z824 u76 76) u78 78),Z4614,Z7744,(R (R Z824 u76 76) u78 78)⟩,⟨Z1885,Z5345,Z1885,Z1885⟩,⟨Z2653,Z6294,Z2653,Z2653⟩,⟨Z3488,Z7216,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3799,(R (R (R Z7361 u16 16) u64 64) u128 128),(R u1 Z100 1)⟩,⟨(R u87 Z1185 87),(R Z4850 u93 93),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2100,(R (R (R Z5658 u27 27) u91 91) u93 93),Z2100,Z2100⟩,⟨(R Z2866 u64 64),Z6718,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z341,(R Z4124 u78 78),Z7464,Z341⟩,⟨Z1354,(R (R (R Z5131 u27 27) u78 78) u91 91),Z1354,Z1354⟩,⟨(R u45 Z2308 45),(R Z5741 u93 93),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u107 Z3042 107),(R Z6905 u88 88),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R (R Z4488 u27 27) u91 91),(R Z7650 u88 88),(R (R Z559 u76 76) u91 91)⟩,⟨(R Z1674 u128 128),Z5246,(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u113 Z2516 113),Z5860,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3262 u128 128),(R Z7007 u30 30),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R u22 Z901 22),Z4703,(R Z7792 u30 30),(R u22 Z901 22)⟩,⟨(R u102 Z1976 102),(R Z5366 u93 93),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2674,(R (R Z6346 u64 64) u128 128),Z2674,Z2674⟩,⟨Z3566,(R Z7239 u30 30),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3854,(R (R (R Z7396 u16 16) u64 64) u128 128),(R u12 Z161 12)⟩,⟨(R u22 Z1213 22),Z4874,(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨Z2204,(R (R Z5676 u27 27) u91 91),Z2204,Z2204⟩,⟨(R u113 Z2937 113),(R (R Z6767 u16 16) u88 88),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z374 u16 16),(R Z4182 u78 78),Z7526,(R Z374 u16 16)⟩,⟨(R Z1435 u27 27),(R Z5148 u78 78),(R Z1435 u27 27),(R Z1435 u27 27)⟩,⟨(R u109 Z2325 109),Z5770,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3098,(R Z6934 u88 88),Z3098,Z3098⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4506 u27 27) u91 91),(R Z7673 u88 88),(R u109 Z657 109)⟩,⟨(R u102 Z1770 102),(R Z5265 u93 93),(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u113 Z2549 113),Z6010,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3359,(R Z7098 u30 30),Z3359,Z3359⟩⟩,⟨⟨Z991,(R Z4759 u78 78),(R (R Z7848 u64 64) u128 128),Z991⟩,⟨Z1996,Z5411,Z1996,Z1996⟩,⟨(R u113 Z2718 113),(R Z6466 u88 88),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3619,(R (R Z7271 u64 64) u128 128),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3707,(R (R (R Z7319 u16 16) u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z1018,(R Z4788 u93 93),Z1018,Z1018⟩,⟨Z2058,Z5614,Z2058,Z2058⟩,⟨(R Z2809 u23 23),Z6556,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u65 Z232 65),Z3882,(R Z7426 u88 88),(R u65 Z232 65)⟩,⟨Z1310,(R Z5063 u78 78),Z1310,Z1310⟩,⟨(R u107 Z2238 107),(R (R Z5703 u27 27) u91 91),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2978,(R (R Z6820 u30 30) u88 88),Z2978,Z2978⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4266 u27 27) u91 91),Z7593,(R u1 Z414 1)⟩,⟨(R (R (R Z1569 u78 78) u86 86) u93 93),(R Z5177 u78 78),(R (R (R Z1569 u78 78) u86 86) u93 93),(R (R (R Z1569 u78 78) u86 86) u93 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5800,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R (R Z3180 u30 30) u64 64),Z6967,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z758,Z4574,Z7708,Z758⟩,⟨Z1856,Z5300,Z1856,Z1856⟩,⟨(R u113 Z2613 113),(R Z6186 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3451,(R Z7186 u16 16),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3761,(R (R Z7340 u16 16) u88 88),(R u65 Z64 65)⟩,⟨(R u22 Z1096 22),Z4837,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2084,Z5644,Z2084,Z2084⟩,⟨Z2843,Z6674,Z2843,Z2843⟩⟩,⟨⟨Z318,Z4016,Z7449,Z318⟩,⟨Z1342,(R Z5086 u78 78),Z1342,Z1342⟩,⟨(R u107 Z2270 107),(R Z5721 u93 93),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2996,(R (R Z6868 u64 64) u128 128),Z2996,Z2996⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4456,(R Z7633 u88 88),(R (R Z506 u76 76) u78 78)⟩,⟨Z1630,(R (R Z5196 u27 27) u91 91),Z1630,Z1630⟩,⟨(R u49 Z2491 49),Z5847,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3210 u128 128),Z6990,(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨(R (R Z829 u76 76) u78 78),Z4662,(R (R Z7765 u64 64) u128 128),(R (R Z829 u76 76) u78 78)⟩,⟨Z1889,Z5349,Z1889,Z1889⟩,⟨Z2662,Z6310,Z2662,Z2662⟩,⟨Z3501,Z7225,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3818,(R (R Z7368 u16 16) u30 30),(R u65 Z118 65)⟩,⟨(R u87 Z1189 87),(R Z4856 u93 93),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R (R Z5662 u27 27) u91 91) u93 93),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2878,Z6726,Z2878,Z2878⟩⟩,⟨⟨Z348,(R Z4150 u78 78),Z7484,Z348⟩,⟨Z1358,(R (R (R Z5135 u27 27) u78 78) u91 91),Z1358,Z1358⟩,⟨(R u45 Z2312 45),(R Z5746 u93 93),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3061,Z6909,Z3061,Z3061⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R Z4492 u27 27) u91 91),(R (R Z7655 u30 30) u88 88),(R (R u12 Z586 12) u16 16)⟩,⟨Z1678,(R (R Z5252 u27 27) u91 91),Z1678,Z1678⟩,⟨(R u113 Z2520 113),Z5866,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3321,(R (R Z7015 u64 64) u128 128),Z3321,Z3321⟩⟩,⟨⟨(R Z930 u86 86),Z4714,Z7813,(R Z930 u86 86)⟩,⟨(R u102 Z1983 102),(R Z5371 u93 93),(R u102 Z1983 102),(R u102 Z1983 102)⟩,⟨Z2678,Z6386,Z2678,Z2678⟩,⟨Z3594,(R (R Z7247 u64 64) u128 128),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z179,Z3860,(R Z7402 u30 30),Z179⟩,⟨(R u22 Z1217 22),Z4888,(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨(R u43 Z2212 43),(R (R Z5687 u27 27) u91 91),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2952,Z6779,Z2952,Z2952⟩⟩,⟨⟨(R Z379 u16 16),Z4204,(R (R (R Z7538 u30 30) u64 64) u128 128),(R Z379 u16 16)⟩,⟨Z1457,(R Z5153 u78 78),Z1457,Z1457⟩,⟨(R u45 Z2330 45),Z5776,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3102,Z6938,Z3102,Z3102⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4511 u27 27) u91 91),(R Z7678 u88 88),(R Z693 u16 16)⟩,⟨(R u102 Z1775 102),Z5270,(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R u113 Z2553 113),(R Z6040 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3382,(R Z7128 u30 30),Z3382,Z3382⟩⟩,⟨⟨Z995,(R Z4765 u78 78),Z995,Z995⟩,⟨Z2017,Z5415,Z2017,Z2017⟩,⟨(R u113 Z2726 113),(R Z6486 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3635,Z7288,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3654,(R (R Z7295 u16 16) u88 88),(R u1 Z18 1)⟩,⟨Z1000,(R (R Z4772 u27 27) u91 91),Z1000,Z1000⟩,⟨Z2032,(R (R Z5591 u27 27) u91 91),Z2032,Z2032⟩,⟨(R u102 Z2763 102),Z6496,(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R Z191 u76 76),Z3866,(R Z7411 u88 88),(R Z191 u76 76)⟩,⟨Z1254,Z4897,Z1254,Z1254⟩,⟨(R u43 Z2224 43),(R (R Z5692 u27 27) u91 91),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2960,Z6789,Z2960,Z2960⟩⟩,⟨⟨Z388,Z4220,(R Z7570 u88 88),Z388⟩,⟨(R Z1465 u76 76),(R Z5159 u78 78),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u45 Z2339 45),Z5781,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u45 Z3113 45),Z6946,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z724,(R Z4536 u93 93),(R Z7683 u88 88),Z724⟩,⟨(R u107 Z1819 107),Z5278,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2558 113),Z6072,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3392,(R Z7173 u16 16),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z35,Z3716,(R Z7325 u16 16),Z35⟩,⟨Z1029,Z4797,Z1029,Z1029⟩,⟨Z2069,Z5623,Z2069,Z2069⟩,⟨(R u87 Z2820 87),(R Z6574 u30 30),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z249,(R Z3978 u78 78),(R (R (R Z7433 u64 64) u88 88) u128 128),Z249⟩,⟨Z1321,(R Z5069 u78 78),Z1321,Z1321⟩,⟨(R u43 Z2243 43),(R Z5708 u93 93),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2985,(R Z6839 u30 30),Z2985,Z2985⟩⟩,⟨⟨(R u65 Z449 65),Z4294,(R Z7601 u30 30),(R u65 Z449 65)⟩,⟨Z1582,(R Z5183 u78 78),Z1582,Z1582⟩,⟨(R Z2456 u64 64),Z5806,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3189,(R (R Z6973 u30 30) u88 88),Z3189,Z3189⟩⟩,⟨⟨Z774,Z4588,(R (R Z7732 u64 64) u128 128),Z774⟩,⟨Z1863,Z5308,Z1863,Z1863⟩,⟨Z2640,(R Z6234 u16 16),Z2640,Z2640⟩,⟨Z3458,Z7192,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3767,(R Z7348 u16 16),(R u65 Z69 65)⟩,⟨(R u22 Z1105 22),(R (R Z4843 u27 27) u91 91),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R u102 Z2089 102),Z5650,(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨Z2852,(R (R Z6700 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨Z331,Z4036,(R Z7454 u30 30),Z331⟩,⟨Z1347,(R Z5118 u78 78),Z1347,Z1347⟩,⟨(R u45 Z2297 45),(R Z5734 u93 93),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u43 Z3011 43),(R (R Z6883 u64 64) u128 128),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R (R Z4470 u27 27) u91 91) u93 93),(R Z7641 u88 88),(R (R Z511 u76 76) u78 78)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5205,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2509 113),Z5852,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3236 u64 64),Z6999,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4688,(R Z7777 u30 30),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u109 (R u102 Z1924 102) 109),(R (R Z5354 u27 27) u91 91),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨Z2667,Z6322,Z2667,Z2667⟩,⟨Z3545,(R Z7230 u88 88),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z141,Z3828,(R (R (R Z7387 u16 16) u64 64) u128 128),Z141⟩,⟨(R u87 Z1194 87),Z4864,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2177,(R (R Z5668 u27 27) u91 91),Z2177,Z2177⟩,⟨(R (R Z2891 u88 88) u128 128),(R Z6748 u16 16),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨Z359,(R Z4168 u78 78),Z7497,Z359⟩,⟨Z1426,(R (R Z5141 u78 78) u93 93),Z1426,Z1426⟩,⟨(R u109 Z2317 109),(R Z5751 u93 93),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3076,(R Z6919 u16 16),Z3076,Z3076⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R (R Z4497 u27 27) u91 91),(R Z7660 u88 88),(R (R u12 Z591 12) u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5257 u27 27) u91 91),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2525 49),Z5962,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3335,Z7032,Z3335,Z3335⟩⟩,⟨⟨(R (R Z957 u23 23) u27 27),Z4732,Z7834,(R (R Z957 u23 23) u27 27)⟩,⟨(R u102 Z1989 102),Z5385,(R u102 Z1989 102),(R u102 Z1989 102)⟩,⟨(R u49 Z2687 49),(R (R Z6448 u64 64) u128 128),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3612,(R (R Z7256 u64 64) u128 128),Z3612,Z3612⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3683,(R Z7299 u16 16),(R u65 Z22 65)⟩,⟨Z1004,Z4777,Z1004,Z1004⟩,⟨Z2047,(R (R Z5595 u27 27) u91 91),Z2047,Z2047⟩,⟨(R u102 Z2774 102),Z6526,(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨(R u1 Z195 1),Z3875,Z7415,(R u1 Z195 1)⟩,⟨(R (R Z1301 u91 91) u93 93),Z4901,(R (R Z1301 u91 91) u93 93),(R (R Z1301 u91 91) u93 93)⟩,⟨(R u107 Z2228 107),(R (R Z5696 u27 27) u91 91),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2965,Z6801,Z2965,Z2965⟩⟩,⟨⟨Z397,Z4240,(R Z7576 u88 88),Z397⟩,⟨(R Z1489 u30 30),(R Z5163 u78 78),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 (R u102 Z2360 102) 109),Z5785,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨(R u109 Z3137 109),(R Z6959 u88 88),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4544 u93 93),(R Z7688 u30 30),(R Z748 u16 16)⟩,⟨Z1840,Z5283,Z1840,Z1840⟩,⟨(R u49 Z2586 49),Z6110,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3399,(R Z7177 u16 16),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3724,(R (R (R Z7331 u16 16) u64 64) u128 128),(R u1 Z40 1)⟩,⟨(R Z1037 u88 88),Z4828,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u102 Z2077 102),Z5636,(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨(R u87 Z2828 87),(R Z6594 u30 30),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R Z269 u38 38),Z4000,Z7440,(R Z269 u38 38)⟩,⟨(R Z1333 u30 30),(R Z5075 u78 78),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u43 Z2247 43),(R Z5713 u93 93),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2989,(R Z6848 u30 30),Z2989,Z2989⟩⟩,⟨⟨(R u12 Z470 12),(R (R Z4423 u27 27) u91 91),Z7614,(R u12 Z470 12)⟩,⟨(R (R Z1598 u23 23) u27 27),(R Z5187 u78 78),(R (R Z1598 u23 23) u27 27),(R (R Z1598 u23 23) u27 27)⟩,⟨Z2479,Z5813,Z2479,Z2479⟩,⟨Z3203,(R Z6977 u88 88),Z3203,Z3203⟩⟩,⟨⟨Z812,Z4608,(R Z7737 u30 30),Z812⟩,⟨Z1877,(R (R Z5340 u27 27) u91 91),Z1877,Z1877⟩,⟨Z2648,(R (R Z6248 u16 16) u88 88),Z2648,Z2648⟩,⟨Z3464,Z7200,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3793,(R Z7357 u16 16),(R u1 Z89 1)⟩,⟨(R u22 Z1114 22),(R (R Z4847 u27 27) u91 91),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2093,(R (R (R Z5654 u27 27) u91 91) u93 93),Z2093,Z2093⟩,⟨(R Z2861 u64 64),Z6713,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z335,Z4044,(R Z7459 u30 30),Z335⟩,⟨Z1351,(R (R (R (R Z5127 u27 27) u78 78) u91 91) u93 93),Z1351,Z1351⟩,⟨(R u45 Z2301 45),(R Z5738 u93 93),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3031 107),(R Z6901 u16 16),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u43 (R u12 Z521 12) 43),(R (R Z4476 u27 27) u91 91),(R Z7646 u88 88),(R u43 (R u12 Z521 12) 43)⟩,⟨Z1663,Z5243,Z1663,Z1663⟩,⟨(R u113 Z2513 113),Z5856,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3258 u128 128),(R Z7003 u30 30),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z883,Z4700,(R (R (R Z7786 u30 30) u64 64) u128 128),Z883⟩,⟨(R u102 Z1972 102),(R (R Z5360 u27 27) u91 91),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2671,Z6338,Z2671,Z2671⟩,⟨Z3555,(R Z7236 u88 88),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3842,(R Z7392 u16 16),(R u12 Z158 12)⟩,⟨(R (R u87 Z1198 87) u88 88),Z4870,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2201,(R (R Z5673 u27 27) u91 91),Z2201,Z2201⟩,⟨(R u113 Z2924 113),Z6761,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z366,(R Z4176 u78 78),(R (R (R Z7511 u64 64) u88 88) u128 128),Z366⟩,⟨Z1431,(R (R Z5145 u78 78) u93 93),Z1431,Z1431⟩,⟨(R u109 Z2322 109),Z5758,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3092,(R Z6928 u16 16),Z3092,Z3092⟩⟩,⟨⟨(R u45 Z627 45),(R (R Z4502 u27 27) u91 91),(R Z7668 u88 88),(R u45 Z627 45)⟩,⟨(R Z1756 u38 38),(R Z5262 u93 93),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u49 Z2530 49),Z5990,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3352,(R (R Z7052 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R Z986 u91 91),(R (R (R Z4756 u27 27) u78 78) u91 91),Z7843,(R Z986 u91 91)⟩,⟨(R u102 Z1993 102),Z5399,(R u102 Z1993 102),(R u102 Z1993 102)⟩,⟨(R u113 Z2712 113),(R (R Z6458 u30 30) u88 88),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3616,(R (R (R Z7264 u30 30) u64 64) u128 128),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3690,(R (R (R Z7306 u16 16) u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z1008,Z4783,Z1008,Z1008⟩,⟨Z2055,(R Z5604 u93 93),Z2055,Z2055⟩,⟨Z2795,(R Z6534 u30 30),Z2795,Z2795⟩⟩,⟨⟨(R u65 Z226 65),Z3879,(R Z7423 u88 88),(R u65 Z226 65)⟩,⟨(R (R Z1306 u91 91) u93 93),(R Z5060 u78 78),(R (R Z1306 u91 91) u93 93),(R (R Z1306 u91 91) u93 93)⟩,⟨(R u107 Z2233 107),(R (R Z5700 u27 27) u91 91),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2973,(R Z6809 u30 30),Z2973,Z2973⟩⟩,⟨⟨(R Z404 u88 88),Z4246,Z7584,(R Z404 u88 88)⟩,⟨Z1558,(R Z5174 u78 78),Z1558,Z1558⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5796,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3153 u93 93),Z6963,(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨Z753,Z4556,(R Z7701 u30 30),Z753⟩,⟨Z1850,Z5296,Z1850,Z1850⟩,⟨(R u113 Z2604 113),(R (R Z6166 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3436,(R Z7183 u16 16),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3758,(R (R Z7335 u16 16) u88 88),(R u1 Z45 1)⟩,⟨Z1042,Z4834,Z1042,Z1042⟩,⟨Z2081,Z5640,Z2081,Z2081⟩,⟨Z2834,(R (R Z6628 u64 64) u128 128),Z2834,Z2834⟩⟩,⟨⟨Z300,Z4010,Z7445,Z300⟩,⟨Z1338,(R Z5079 u78 78),Z1338,Z1338⟩,⟨(R u43 (R u12 Z2251 12) 43),(R Z5718 u93 93),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨Z2993,(R Z6852 u30 30),Z2993,Z2993⟩⟩,⟨⟨Z478,Z4448,Z7628,Z478⟩,⟨(R u87 Z1618 87),(R Z5191 u78 78),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R Z2485 u128 128),Z5841,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨(R Z3207 u128 128),Z6982,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R (R Z825 u76 76) u78 78),Z4616,(R (R Z7747 u64 64) u128 128),(R (R Z825 u76 76) u78 78)⟩,⟨Z1886,Z5346,Z1886,Z1886⟩,⟨Z2654,(R Z6304 u88 88),Z2654,Z2654⟩,⟨Z3491,Z7217,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3800,(R (R Z7364 u16 16) u30 30),(R u65 Z115 65)⟩,⟨(R u87 Z1186 87),(R Z4852 u93 93),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z5659 u27 27) u91 91) u93 93),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2867,(R Z6719 u88 88),Z2867,Z2867⟩⟩,⟨⟨(R u87 Z343 87),(R (R (R Z4142 u27 27) u78 78) u91 91),(R (R Z7467 u64 64) u128 128),(R u87 Z343 87)⟩,⟨Z1355,(R (R (R Z5132 u27 27) u78 78) u91 91),Z1355,Z1355⟩,⟨(R u45 Z2309 45),(R Z5743 u93 93),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3047 u91 91),Z6906,(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨(R u12 Z568 12),(R (R Z4489 u27 27) u91 91),(R (R (R Z7651 u64 64) u88 88) u128 128),(R u12 Z568 12)⟩,⟨(R (R Z1675 u88 88) u128 128),(R (R (R Z5247 u27 27) u91 91) u93 93),(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,⟨(R u113 Z2517 113),Z5862,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3263,(R (R (R Z7008 u30 30) u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨Z907,Z4704,(R (R (R Z7793 u30 30) u64 64) u128 128),Z907⟩,⟨(R u102 Z1979 102),(R Z5368 u93 93),(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨Z2675,(R (R Z6348 u64 64) u128 128),Z2675,Z2675⟩,⟨Z3585,Z7240,Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z164,Z3855,(R (R (R Z7397 u16 16) u64 64) u128 128),Z164⟩,⟨(R u22 Z1214 22),Z4875,(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2205,(R (R Z5677 u27 27) u91 91),Z2205,Z2205⟩,⟨Z2942,(R (R Z6770 u16 16) u30 30),Z2942,Z2942⟩⟩,⟨⟨(R Z375 u16 16),(R Z4184 u78 78),(R (R Z7530 u64 64) u128 128),(R Z375 u16 16)⟩,⟨Z1450,(R Z5150 u78 78),Z1450,Z1450⟩,⟨(R u109 Z2326 109),Z5771,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3099 u128 128),Z6935,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4508 u27 27) u91 91),(R Z7674 u88 88),(R u109 Z659 109)⟩,⟨Z1771,(R Z5266 u93 93),Z1771,Z1771⟩,⟨(R u113 Z2550 113),Z6014,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3372,(R (R Z7109 u30 30) u88 88),Z3372,Z3372⟩⟩,⟨⟨Z992,(R Z4761 u78 78),(R (R Z7850 u64 64) u128 128),Z992⟩,⟨Z1997,Z5412,Z1997,Z1997⟩,⟨(R u113 Z2719 113),(R Z6470 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3620,Z7278,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3708,(R (R Z7320 u16 16) u88 88),(R u65 Z30 65)⟩,⟨Z1019,Z4789,Z1019,Z1019⟩,⟨Z2059,Z5615,Z2059,Z2059⟩,⟨(R Z2810 u23 23),Z6562,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u65 Z237 65),Z3883,(R Z7428 u88 88),(R u65 Z237 65)⟩,⟨Z1311,(R Z5064 u78 78),Z1311,Z1311⟩,⟨(R u107 Z2239 107),(R (R Z5704 u27 27) u91 91),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2979,(R Z6822 u88 88),Z2979,Z2979⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4268 u27 27) u91 91),Z7595,(R u65 Z434 65)⟩,⟨(R (R (R Z1570 u78 78) u86 86) u93 93),(R Z5178 u78 78),(R (R (R Z1570 u78 78) u86 86) u93 93),(R (R (R Z1570 u78 78) u86 86) u93 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5801,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R (R Z3181 u30 30) u64 64),Z6969,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z761,Z4575,(R (R Z7711 u64 64) u128 128),Z761⟩,⟨Z1858,Z5301,Z1858,Z1858⟩,⟨(R u113 Z2614 113),Z6194,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3452,(R (R (R Z7187 u16 16) u64 64) u128 128),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3762,(R (R Z7341 u16 16) u88 88),(R u65 Z65 65)⟩,⟨(R u22 Z1098 22),(R (R (R Z4838 u27 27) u91 91) u93 93),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2085,Z5645,Z2085,Z2085⟩,⟨Z2844,(R (R Z6686 u64 64) u128 128),Z2844,Z2844⟩⟩,⟨⟨(R Z321 u23 23),Z4022,Z7450,(R Z321 u23 23)⟩,⟨Z1343,(R Z5087 u78 78),Z1343,Z1343⟩,⟨(R u107 Z2271 107),(R Z5722 u93 93),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2997,(R (R Z6873 u64 64) u128 128),Z2997,Z2997⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4460,(R Z7635 u88 88),(R (R Z507 u76 76) u78 78)⟩,⟨(R (R Z1647 u30 30) u64 64),(R Z5197 u93 93),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u49 Z2505 49),Z5848,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3211,(R (R Z6991 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4666,(R (R Z7768 u64 64) u128 128),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1890,Z5350,Z1890,Z1890⟩,⟨Z2663,Z6312,Z2663,Z2663⟩,⟨Z3503,(R (R Z7226 u64 64) u128 128),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3823,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u65 Z126 65)⟩,⟨(R u87 Z1190 87),(R Z4857 u93 93),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5663 u27 27) u91 91),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2887 u128 128),Z6727,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z353,(R Z4152 u78 78),(R (R Z7485 u64 64) u128 128),Z353⟩,⟨Z1359,(R (R (R Z5136 u27 27) u78 78) u91 91),Z1359,Z1359⟩,⟨(R u109 Z2313 109),(R Z5747 u93 93),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3067,Z6913,Z3067,Z3067⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R Z4493 u27 27) u91 91),(R (R Z7656 u30 30) u88 88),(R (R u12 Z587 12) u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5253 u27 27) u91 91),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2521 113),Z5868,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3322,(R (R Z7021 u64 64) u128 128),Z3322,Z3322⟩⟩,⟨⟨(R Z931 u86 86),Z4716,(R (R Z7814 u64 64) u128 128),(R Z931 u86 86)⟩,⟨(R u102 Z1985 102),Z5375,(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨Z2679,(R (R Z6398 u64 64) u128 128),Z2679,Z2679⟩,⟨Z3595,(R Z7248 u30 30),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z186,Z3861,Z7403,Z186⟩,⟨Z1218,Z4891,Z1218,Z1218⟩,⟨(R u43 Z2213 43),(R (R Z5688 u27 27) u91 91),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2953,(R Z6781 u88 88),Z2953,Z2953⟩⟩,⟨⟨Z380,(R (R Z4206 u27 27) u91 91),(R (R Z7563 u64 64) u128 128),Z380⟩,⟨(R (R Z1460 u76 76) u91 91),(R Z5154 u78 78),(R (R Z1460 u76 76) u91 91),(R (R Z1460 u76 76) u91 91)⟩,⟨(R u45 Z2332 45),Z5777,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3103 u128 128),Z6940,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z4512 u27 27) u91 91),(R Z7679 u88 88),(R (R Z694 u16 16) u30 30)⟩,⟨Z1781,Z5273,Z1781,Z1781⟩,⟨(R u113 Z2554 113),Z6062,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3385,(R Z7139 u30 30),Z3385,Z3385⟩⟩,⟨⟨Z996,(R Z4766 u78 78),Z996,Z996⟩,⟨Z2018,Z5416,Z2018,Z2018⟩,⟨Z2734,(R (R (R Z6489 u64 64) u88 88) u128 128),Z2734,Z2734⟩,⟨Z3637,(R (R Z7289 u64 64) u128 128),Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3656,(R Z7296 u16 16),(R u65 Z19 65)⟩,⟨Z1001,(R Z4773 u93 93),Z1001,Z1001⟩,⟨Z2043,(R (R Z5592 u27 27) u91 91),Z2043,Z2043⟩,⟨(R u102 Z2768 102),(R Z6498 u30 30),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨(R Z192 u76 76),Z3868,Z7412,(R Z192 u76 76)⟩,⟨Z1260,Z4898,Z1260,Z1260⟩,⟨(R u43 Z2225 43),(R (R Z5693 u27 27) u91 91),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2962,(R (R Z6792 u64 64) u128 128),Z2962,Z2962⟩⟩,⟨⟨Z390,Z4232,(R Z7571 u88 88),Z390⟩,⟨Z1477,(R Z5160 u78 78),Z1477,Z1477⟩,⟨(R u109 Z2356 109),Z5782,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u45 Z3115 45),(R Z6947 u88 88),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z738,(R Z4538 u93 93),(R (R (R Z7684 u64 64) u88 88) u128 128),Z738⟩,⟨(R u107 Z1828 107),Z5280,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2574,Z6094,Z2574,Z2574⟩,⟨Z3393,(R Z7174 u16 16),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3718,(R Z7327 u16 16),(R u1 Z36 1)⟩,⟨Z1030,Z4798,Z1030,Z1030⟩,⟨(R Z2072 u38 38),Z5624,(R Z2072 u38 38),(R Z2072 u38 38)⟩,⟨Z2821,(R Z6578 u30 30),Z2821,Z2821⟩⟩,⟨⟨Z258,(R Z3980 u78 78),Z7434,Z258⟩,⟨Z1322,(R Z5070 u78 78),Z1322,Z1322⟩,⟨(R u43 Z2244 43),(R Z5710 u93 93),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2986,Z6842,Z2986,Z2986⟩⟩,⟨⟨Z455,Z4306,(R (R (R Z7604 u30 30) u64 64) u128 128),Z455⟩,⟨Z1588,(R Z5184 u78 78),Z1588,Z1588⟩,⟨(R Z2457 u16 16),Z5809,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3191,(R Z6974 u88 88),Z3191,Z3191⟩⟩,⟨⟨Z775,Z4600,(R Z7733 u30 30),Z775⟩,⟨Z1866,Z5310,Z1866,Z1866⟩,⟨Z2645,(R Z6236 u16 16),Z2645,Z2645⟩,⟨Z3460,(R Z7193 u30 30),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3771,(R Z7349 u16 16),(R u65 Z70 65)⟩,⟨(R u22 Z1107 22),(R (R Z4844 u27 27) u91 91),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R u102 Z2090 102),Z5651,(R u102 Z2090 102),(R u102 Z2090 102)⟩,⟨Z2853,(R (R Z6708 u64 64) u128 128),Z2853,Z2853⟩⟩,⟨⟨(R u87 Z332 87),Z4038,(R Z7455 u30 30),(R u87 Z332 87)⟩,⟨Z1348,(R Z5123 u78 78),Z1348,Z1348⟩,⟨(R u45 Z2298 45),(R Z5735 u93 93),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u43 Z3016 43),(R Z6889 u88 88),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z512,(R (R (R Z4471 u27 27) u91 91) u93 93),(R (R (R Z7642 u64 64) u88 88) u128 128),Z512⟩,⟨Z1652,Z5207,Z1652,Z1652⟩,⟨(R u113 Z2510 113),Z5853,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3237,(R (R Z7000 u64 64) u128 128),Z3237,Z3237⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4692,(R Z7778 u30 30),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u109 (R u102 Z1925 102) 109),(R (R Z5357 u27 27) u91 91),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨Z2668,Z6326,Z2668,Z2668⟩,⟨Z3547,(R Z7231 u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3829,(R Z7388 u16 16),(R u12 Z146 12)⟩,⟨(R (R u87 Z1195 87) u88 88),Z4865,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2178,(R (R Z5669 u27 27) u91 91),Z2178,Z2178⟩,⟨(R (R Z2892 u88 88) u128 128),Z6751,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨Z360,(R Z4170 u78 78),(R Z7502 u88 88),Z360⟩,⟨(R u12 Z1427 12),(R (R Z5142 u78 78) u93 93),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u109 Z2319 109),(R Z5752 u93 93),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3077 u64 64),(R (R Z6920 u16 16) u88 88),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z618,(R (R Z4498 u27 27) u91 91),(R Z7663 u88 88),Z618⟩,⟨Z1731,(R Z5258 u93 93),Z1731,Z1731⟩,⟨(R u49 Z2526 49),Z5970,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3337,(R (R Z7033 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R Z960 u27 27),(R Z4751 u78 78),(R (R Z7836 u64 64) u128 128),(R Z960 u27 27)⟩,⟨(R u102 Z1990 102),Z5387,(R u102 Z1990 102),(R u102 Z1990 102)⟩,⟨(R u49 Z2694 49),(R Z6452 u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3613,(R Z7259 u30 30),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3684,(R Z7300 u16 16),(R u65 Z23 65)⟩,⟨Z1005,Z4780,Z1005,Z1005⟩,⟨Z2048,(R (R Z5596 u27 27) u91 91),Z2048,Z2048⟩,⟨(R u102 Z2777 102),Z6528,(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨(R u1 Z201 1),Z3876,Z7419,(R u1 Z201 1)⟩,⟨(R (R Z1302 u91 91) u93 93),Z4902,(R (R Z1302 u91 91) u93 93),(R (R Z1302 u91 91) u93 93)⟩,⟨(R u107 Z2229 107),(R (R Z5697 u27 27) u91 91),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2968,(R (R Z6805 u64 64) u128 128),Z2968,Z2968⟩⟩,⟨⟨(R Z400 u88 88),Z4241,(R (R (R Z7577 u64 64) u88 88) u128 128),(R Z400 u88 88)⟩,⟨(R Z1490 u30 30),(R Z5164 u78 78),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2361 109),Z5786,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u109 Z3139 109),Z6960,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4546 u93 93),Z7693,(R Z749 u16 16)⟩,⟨Z1841,Z5284,Z1841,Z1841⟩,⟨(R u49 Z2588 49),Z6130,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3432,(R Z7178 u16 16),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3733,(R (R Z7332 u16 16) u88 88),(R u1 Z41 1)⟩,⟨(R Z1038 u88 88),Z4829,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u102 Z2078 102),Z5637,(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨(R u87 Z2829 87),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u102 Z277 102),(R (R Z4002 u27 27) u91 91),Z7442,(R u102 Z277 102)⟩,⟨Z1334,(R (R (R Z5076 u27 27) u78 78) u91 91),Z1334,Z1334⟩,⟨(R u43 Z2248 43),(R Z5714 u93 93),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2990,(R Z6849 u30 30),Z2990,Z2990⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z4424 u27 27) u91 91),(R (R Z7617 u64 64) u128 128),(R u12 Z471 12)⟩,⟨(R u87 Z1606 87),(R Z5188 u78 78),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R Z2482 u128 128),Z5814,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3204,(R Z6978 u88 88),Z3204,Z3204⟩⟩,⟨⟨Z813,Z4610,(R Z7739 u30 30),Z813⟩,⟨Z1879,Z5342,Z1879,Z1879⟩,⟨Z2650,(R (R Z6258 u16 16) u30 30),Z2650,Z2650⟩,⟨Z3465,(R (R Z7201 u64 64) u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3794,(R Z7358 u16 16),(R u1 Z91 1)⟩,⟨(R (R u22 Z1116 22) u30 30),(R (R Z4848 u27 27) u91 91),(R (R u22 Z1116 22) u30 30),(R (R u22 Z1116 22) u30 30)⟩,⟨Z2094,(R (R (R Z5656 u27 27) u91 91) u93 93),Z2094,Z2094⟩,⟨(R Z2864 u64 64),Z6716,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u87 Z336 87),Z4048,(R (R (R Z7460 u30 30) u64 64) u128 128),(R u87 Z336 87)⟩,⟨Z1352,(R (R (R Z5128 u27 27) u78 78) u91 91),Z1352,Z1352⟩,⟨(R u45 Z2306 45),(R Z5739 u93 93),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u107 Z3033 107),Z6902,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4478 u27 27) u91 91),(R Z7647 u88 88),(R u107 Z551 107)⟩,⟨(R Z1672 u88 88),Z5244,(R Z1672 u88 88),(R Z1672 u88 88)⟩,⟨(R u113 Z2514 113),Z5858,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3260 u128 128),(R Z7004 u30 30),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u22 Z894 22),Z4701,(R Z7787 u30 30),(R u22 Z894 22)⟩,⟨(R u102 Z1973 102),(R (R Z5361 u27 27) u91 91),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2672,Z6342,Z2672,Z2672⟩,⟨Z3560,(R (R (R Z7237 u64 64) u88 88) u128 128),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3847,(R Z7393 u16 16),(R u12 Z159 12)⟩,⟨(R (R u87 Z1199 87) u88 88),Z4871,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2202,(R (R Z5674 u27 27) u91 91),Z2202,Z2202⟩,⟨(R u113 Z2928 113),(R (R Z6763 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z369,(R Z4178 u78 78),(R Z7522 u30 30),Z369⟩,⟨(R u12 Z1432 12),(R (R Z5146 u78 78) u93 93),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u109 Z2323 109),Z5759,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3093,(R (R (R Z6931 u16 16) u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R u45 Z628 45),(R (R Z4504 u27 27) u91 91),(R Z7669 u88 88),(R u45 Z628 45)⟩,⟨(R u102 Z1768 102),(R Z5263 u93 93),(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u49 Z2531 49),Z5992,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3353,(R Z7055 u16 16),Z3353,Z3353⟩⟩,⟨⟨Z989,(R (R Z4757 u78 78) u93 93),(R (R Z7845 u64 64) u128 128),Z989⟩,⟨(R u102 Z1994 102),Z5404,(R u102 Z1994 102),(R u102 Z1994 102)⟩,⟨(R u113 Z2713 113),(R Z6462 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3617,Z7268,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3694,(R Z7307 u16 16),(R u65 Z27 65)⟩,⟨Z1009,Z4786,Z1009,Z1009⟩,⟨Z2056,Z5611,Z2056,Z2056⟩,⟨Z2801,Z6550,Z2801,Z2801⟩⟩,⟨⟨(R u65 Z227 65),Z3880,(R Z7424 u88 88),(R u65 Z227 65)⟩,⟨Z1307,(R (R (R Z5061 u27 27) u78 78) u91 91),Z1307,Z1307⟩,⟨(R u107 Z2234 107),(R (R Z5701 u27 27) u91 91),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2975,Z6814,Z2975,Z2975⟩⟩,⟨⟨(R Z405 u88 88),Z4248,Z7586,(R Z405 u88 88)⟩,⟨(R (R (R Z1566 u78 78) u86 86) u93 93),(R Z5175 u78 78),(R (R (R Z1566 u78 78) u86 86) u93 93),(R (R (R Z1566 u78 78) u86 86) u93 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5797,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3158,Z6964,Z3158,Z3158⟩⟩,⟨⟨Z755,Z4568,(R Z7703 u30 30),Z755⟩,⟨Z1852,Z5297,Z1852,Z1852⟩,⟨(R u113 Z2605 113),Z6174,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3437,(R Z7184 u16 16),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3759,(R (R Z7338 u16 16) u88 88),(R u65 Z62 65)⟩,⟨(R u87 Z1084 87),Z4835,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z2082,Z5642,Z2082,Z2082⟩,⟨Z2840,Z6638,Z2840,Z2840⟩⟩,⟨⟨Z309,Z4012,Z7447,Z309⟩,⟨Z1340,(R Z5084 u78 78),Z1340,Z1340⟩,⟨(R u43 (R u12 Z2252 12) 43),(R Z5719 u93 93),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨Z2994,(R (R (R Z6855 u30 30) u64 64) u128 128),Z2994,Z2994⟩⟩,⟨⟨Z495,Z4450,(R (R Z7629 u64 64) u128 128),Z495⟩,⟨(R (R Z1621 u91 91) u93 93),(R Z5192 u78 78),(R (R Z1621 u91 91) u93 93),(R (R Z1621 u91 91) u93 93)⟩,⟨(R Z2486 u128 128),Z5842,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨(R Z3208 u128 128),(R Z6983 u30 30),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R (R Z826 u76 76) u78 78),Z4620,(R (R Z7762 u64 64) u128 128),(R (R Z826 u76 76) u78 78)⟩,⟨Z1887,Z5347,Z1887,Z1887⟩,⟨Z2659,Z6306,Z2659,Z2659⟩,⟨Z3498,(R Z7218 u30 30),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3811,(R (R Z7365 u16 16) u30 30),(R u65 Z116 65)⟩,⟨(R u87 Z1187 87),(R Z4854 u93 93),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R (R Z5660 u27 27) u91 91) u93 93),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2869,Z6721,Z2869,Z2869⟩⟩,⟨⟨Z344,(R (R (R Z4144 u27 27) u78 78) u91 91),(R (R Z7473 u64 64) u128 128),Z344⟩,⟨Z1356,(R (R (R Z5133 u27 27) u78 78) u91 91),Z1356,Z1356⟩,⟨(R u45 Z2310 45),(R Z5744 u93 93),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3052,Z6907,Z3052,Z3052⟩⟩,⟨⟨(R u12 Z573 12),(R (R Z4490 u27 27) u91 91),(R (R Z7653 u30 30) u88 88),(R u12 Z573 12)⟩,⟨(R (R Z1676 u88 88) u128 128),(R (R Z5248 u27 27) u91 91),(R (R Z1676 u88 88) u128 128),(R (R Z1676 u88 88) u128 128)⟩,⟨(R u113 Z2518 113),Z5863,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3317,Z7012,Z3317,Z3317⟩⟩,⟨⟨Z923,Z4708,(R (R (R Z7795 u30 30) u64 64) u128 128),Z923⟩,⟨(R u102 Z1981 102),(R Z5369 u93 93),(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨Z2676,Z6362,Z2676,Z2676⟩,⟨Z3589,Z7244,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z173,Z3858,(R Z7399 u88 88),Z173⟩,⟨(R u22 Z1215 22),Z4886,(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨Z2206,(R (R Z5678 u27 27) u91 91),Z2206,Z2206⟩,⟨Z2946,(R Z6775 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R Z377 u16 16),(R Z4188 u78 78),(R Z7531 u30 30),(R Z377 u16 16)⟩,⟨Z1452,(R Z5151 u78 78),Z1452,Z1452⟩,⟨(R u109 Z2327 109),Z5772,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3100 u128 128),Z6936,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z4509 u27 27) u91 91),(R Z7675 u88 88),(R (R Z665 u78 78) u93 93)⟩,⟨Z1772,(R Z5267 u93 93),Z1772,Z1772⟩,⟨(R u113 Z2551 113),Z6034,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3373,(R Z7112 u88 88),Z3373,Z3373⟩⟩,⟨⟨Z993,(R Z4763 u78 78),(R (R Z7851 u64 64) u128 128),Z993⟩,⟨Z2006,Z5413,Z2006,Z2006⟩,⟨(R u113 Z2720 113),(R Z6474 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3632,(R (R Z7282 u64 64) u128 128),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3710,(R Z7321 u16 16),(R u65 Z31 65)⟩,⟨Z1023,Z4793,Z1023,Z1023⟩,⟨Z2066,Z5620,Z2066,Z2066⟩,⟨Z2815,Z6564,Z2815,Z2815⟩⟩,⟨⟨(R u65 Z239 65),Z3884,(R Z7429 u88 88),(R u65 Z239 65)⟩,⟨Z1315,(R Z5066 u78 78),Z1315,Z1315⟩,⟨(R u107 Z2240 107),(R (R Z5705 u27 27) u91 91),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2982,(R Z6824 u88 88),Z2982,Z2982⟩⟩,⟨⟨(R u65 Z437 65),(R Z4270 u93 93),(R (R Z7596 u64 64) u128 128),(R u65 Z437 65)⟩,⟨Z1572,(R Z5179 u78 78),Z1572,Z1572⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5802,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R Z6970 u64 64) u128 128),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z767,Z4576,(R (R Z7726 u64 64) u128 128),Z767⟩,⟨Z1859,Z5302,Z1859,Z1859⟩,⟨(R u113 Z2617 113),(R Z6198 u30 30),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3454,Z7189,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3763,(R (R (R (R Z7342 u16 16) u64 64) u88 88) u128 128),(R u65 Z66 65)⟩,⟨(R u22 Z1099 22),(R (R Z4839 u27 27) u91 91),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R u102 Z2086 102),Z5646,(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨Z2846,(R (R Z6688 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨(R Z323 u23 23),Z4030,Z7451,(R Z323 u23 23)⟩,⟨Z1344,(R (R (R Z5115 u27 27) u78 78) u91 91),Z1344,Z1344⟩,⟨(R u107 Z2273 107),(R Z5723 u93 93),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2998,(R (R Z6877 u64 64) u128 128),Z2998,Z2998⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4464,(R Z7636 u88 88),(R (R Z508 u76 76) u78 78)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5199,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2506 113),Z5849,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3232 u64 64),(R Z6992 u30 30),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4676,(R Z7772 u30 30),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u45 Z1904 45),Z5351,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2664,(R Z6314 u30 30),Z2664,Z2664⟩,⟨Z3505,(R Z7227 u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3825,(R Z7373 u16 16),(R u65 Z128 65)⟩,⟨(R u87 Z1191 87),(R Z4858 u93 93),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2155,(R (R Z5665 u27 27) u91 91),Z2155,Z2155⟩,⟨(R (R Z2888 u88 88) u128 128),(R (R Z6730 u64 64) u128 128),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨Z354,(R Z4154 u78 78),(R (R Z7488 u64 64) u128 128),Z354⟩,⟨Z1413,(R (R (R Z5137 u27 27) u78 78) u91 91),Z1413,Z1413⟩,⟨(R u109 Z2314 109),(R Z5748 u93 93),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3073 u64 64),Z6915,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R (R Z4494 u27 27) u91 91),(R (R Z7657 u30 30) u88 88),(R (R u12 Z588 12) u16 16)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5254 u27 27) u91 91),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2522,Z5869,Z2522,Z2522⟩,⟨Z3325,Z7023,Z3325,Z3325⟩⟩,⟨⟨(R Z932 u86 86),Z4720,(R (R Z7817 u64 64) u128 128),(R Z932 u86 86)⟩,⟨(R u102 Z1986 102),Z5377,(R u102 Z1986 102),(R u102 Z1986 102)⟩,⟨Z2680,Z6412,Z2680,Z2680⟩,⟨Z3606,Z7251,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3862,Z7405,(R Z188 u76 76)⟩,⟨Z1219,Z4894,Z1219,Z1219⟩,⟨(R u43 Z2214 43),(R (R Z5689 u27 27) u91 91),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2957,(R Z6784 u30 30),Z2957,Z2957⟩⟩,⟨⟨Z381,(R (R Z4208 u27 27) u91 91),(R Z7567 u88 88),Z381⟩,⟨(R (R Z1462 u76 76) u91 91),(R Z5155 u78 78),(R (R Z1462 u76 76) u91 91),(R (R Z1462 u76 76) u91 91)⟩,⟨(R u45 Z2333 45),Z5778,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3104 u128 128),Z6942,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z4526 u93 93),(R Z7680 u88 88),(R (R Z695 u16 16) u30 30)⟩,⟨(R u43 Z1789 43),Z5274,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2555 113),Z6064,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3386,(R Z7141 u30 30),Z3386,Z3386⟩⟩,⟨⟨Z997,(R Z4767 u78 78),Z997,Z997⟩,⟨Z2020,(R (R (R Z5587 u27 27) u91 91) u93 93),Z2020,Z2020⟩,⟨(R u22 Z2749 22),(R (R (R Z6490 u64 64) u88 88) u128 128),(R u22 Z2749 22),(R u22 Z2749 22)⟩,⟨Z3639,(R (R Z7291 u64 64) u128 128),Z3639,Z3639⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37237 ok37237)
