import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s28238 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342691) (lf 57349) (lf 57349)) (node (lf 1342130965958639626) (lf 109961766567966) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 1080987069898670280) (lf 936826796945555464) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1974385) (lf 8560118009296671146032) (lf 1974385) (lf 1974385))) (node (node (lf 109960357789828) (lf 13087522846) (lf 109960357789828) (lf 109960357789828)) (node (lf 34638307581975) (lf 9298167911833444024360) (lf 34638307581975) (lf 34638307581975)) (node (lf 104576584825608356753915930) (lf 114358336602120) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17249001705) (lf 129756331606078) (lf 17249001705) (lf 17249001705))) (node (node (lf 12282159239) (lf 17047249022) (lf 12282159239) (lf 12282159239)) (node (lf 1441187618913452080) (lf 131955220676686) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1925351) (lf 91270203031590) (lf 1925351) (lf 1925351)) (lf 17249067261)) (node (node (lf 8412490009117514285188) (lf 112161729380376) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128107132035209) (lf 140746615840776) (lf 128107132035209) (lf 128107132035209)) (node (lf 132506789159081) (lf 8781397866791225835556) (lf 132506789159081) (lf 132506789159081)) (lf 3260715))) (node (node (node (lf 1204363) (lf 3408241) (lf 1204363) (lf 1204363)) (node (lf 12684992677) (lf 8855301933377975222302) (lf 12684992677) (lf 12684992677)) (node (lf 9003002017000365523092) (lf 1062937482117349384) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507191877809) (lf 1062963873080770608) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1417349) (lf 11274616867) (lf 1417349) (lf 1417349)) (node (lf 1515577) (lf 927841590339813430) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 792721504877281294) (lf 1810525) (lf 1810525)) (node (lf 1153056760108089528) (lf 1062977069367787624) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 10805797013) (lf 1135012670153392192) (lf 10805797013) (lf 10805797013)) (node (lf 565315) (lf 9298023804341949300790) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 96767761170480) (lf 7315693605) (lf 7315693605)) (lf 17248821441)) (node (node (lf 1384489) (lf 17046683672) (lf 1384489) (lf 1384489)) (node (lf 1679437) (lf 17181696160) (lf 1679437) (lf 1679437)) (node (lf 15772246187) (lf 114360215650340) (lf 15772246187) (lf 15772246187)) (lf 3506491))) (node (node (node (lf 13221568645) (lf 3506557) (lf 13221568645) (lf 13221568645)) (node (lf 1071953479747289230) (lf 864785697729937448) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1728711) (lf 6936723444023752441864) (lf 1728711) (lf 1728711)) (node (lf 16443662515) (lf 1153024871048380472) (lf 16443662515) (lf 16443662515))) (node (node (lf 3288457225) (lf 1597612) (lf 3288457225) (lf 3288457225)) (node (lf 8254890027) (lf 1144037462198173792) (lf 8254890027) (lf 8254890027)) (node (lf 2072797) (lf 1153029266276384782) (lf 2072797) (lf 2072797)) (lf 68727329235005)) (node (node (lf 10551960982613777399822) (lf 1080980471888609364) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 7822338331541218279556) (lf 8265069192104676802624) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449944167) (lf 1062950677867495480) (lf 7449944167) (lf 7449944167)) (lf 3440913)) (node (node (lf 57727112224777) (lf 927853678659469336) (lf 57727112224777) (lf 57727112224777)) (node (lf 14832738501) (lf 1062965522348212272) (lf 14832738501) (lf 14832738501)) (node (lf 132507057823917) (lf 8560118003799113007142) (lf 132507057823917) (lf 132507057823917)) (lf 3375433))) (node (node (node (lf 10134610055) (lf 1335320) (lf 10134610055) (lf 10134610055)) (node (lf 132503030833321) (lf 7822284270745919422504) (lf 132503030833321) (lf 132503030833321)) (node (lf 5973286937) (lf 936846588155150344) (lf 5973286937) (lf 5973286937)) (node (lf 1135041812513980628) (lf 8781532987974186729532) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 46730922074117) (lf 13087801408) (lf 46730922074117) (lf 46730922074117)) (node (lf 35738356211743) (lf 123158187999296) (lf 35738356211743) (lf 35738356211743)) (node (lf 141302345441489) (lf 114359141908500) (lf 141302345441489) (lf 141302345441489)) (lf 9335178535360133824700)) (node (node (lf 417827) (lf 900806791724777496) (lf 417827) (lf 417827)) (node (lf 12101532535098123534344) (lf 9372081008709192351820) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 62129453998121) (lf 129756332032108) (lf 62129453998121) (lf 62129453998121)) (lf 3522847)) (node (node (lf 101716705222821) (lf 7822176178857304195102) (lf 101716705222821) (lf 101716705222821)) (node (lf 8781650092566125297806) (lf 17181597758) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13503521126143666995278) (lf 8707709972986590625834) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 3490135)))) (node (node (node (node (lf 155659) (lf 3309929) (lf 155659) (lf 155659)) (node (lf 97318390292645) (lf 123155906297886) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728707) (lf 936830095480487944) (lf 1728707) (lf 1728707)) (node (lf 62129722695729) (lf 8560136023695180660784) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1138699) (lf 878307491057238046) (lf 1138699) (lf 1138699)) (node (lf 101717107957911) (lf 12215222326) (lf 101717107957911) (lf 101717107957911)) (node (lf 2056413) (lf 1153029265873731592) (lf 2056413) (lf 2056413)) (node (lf 17248985305) (lf 1071984262045827134) (lf 17248985305) (lf 17248985305))) (node (node (lf 10330573011789929414664) (lf 927841589735833654) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 141300197728433) (lf 131955623329876) (lf 141300197728433) (lf 141300197728433)) (node (lf 1925315) (lf 792727003643379754) (lf 1925315) (lf 1925315)) (lf 17249067249)) (node (node (lf 10846928731713944436742) (lf 131952938975256) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 8560226109437932765320) (lf 116009483894820) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449976939) (lf 6789194542823244169252) (lf 7449976939) (lf 7449976939)) (lf 3211569))) (node (node (node (lf 1597587) (lf 3539313) (lf 1597587) (lf 1597587)) (node (lf 11879669927) (lf 9298059819944828796958) (lf 11879669927) (lf 11879669927)) (node (lf 680007) (lf 6272631650169745866760) (lf 680007) (lf 680007)) (node (lf 132507057660081) (lf 1153049059767681072) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 2080497675) (lf 864783498371137576) (lf 2080497675) (lf 2080497675)) (node (lf 35737953443865) (lf 1144014372453990454) (lf 35737953443865) (lf 35737953443865)) (node (lf 6241820749) (lf 114359947870222) (lf 6241820749) (lf 6241820749)) (node (lf 8389615731) (lf 1071986467645800556) (lf 8389615731) (lf 8389615731))) (node (node (lf 12684845205) (lf 954873085252239432) (lf 12684845205) (lf 12684845205)) (node (lf 1663171) (lf 9371846809433940754486) (lf 1663171) (lf 1663171)) (node (lf 15906709733) (lf 1062946279820984368) (lf 15906709733) (lf 15906709733)) (lf 3219847)) (node (node (lf 57727112241189) (lf 1008906378532012056) (lf 57727112241189) (lf 57727112241189)) (node (lf 1495245658989871172) (lf 1044957720103157796) (lf 1495245658989871172) (lf 1495245658989871172)) (node (lf 68727060930661) (lf 1153029267752779812) (lf 68727060930661) (lf 68727060930661)) (lf 3408193))) (node (node (node (lf 11074183301) (lf 3408255) (lf 11074183301) (lf 11074183301)) (node (lf 1450033) (lf 112161460944936) (lf 1450033) (lf 1450033)) (node (lf 2023647) (lf 8707610875103090622472) (lf 2023647) (lf 2023647)) (node (lf 2007157) (lf 1071971072872398904) (lf 2007157) (lf 2007157))) (node (node (lf 149536802717704) (lf 116559776604244) (lf 149536802717704) (lf 149536802717704)) (node (lf 11585104751533024952346) (lf 109963377180726) (lf 11585104751533024952346) (lf 11585104751533024952346)) (node (lf 778271) (lf 792721505279934484) (lf 778271) (lf 778271)) (lf 14020088513050138345532)) (node (node (lf 8191075032088930599054) (lf 1080987068958376032) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1630279) (lf 8855392024062220468288) (lf 1630279) (lf 1630279)) (node (lf 7986798631) (lf 114361827065916) (lf 7986798631) (lf 7986798631)) (lf 3195157)) (node (node (lf 57728185999369) (lf 1135020364117164056) (lf 57728185999369) (lf 57728185999369)) (node (lf 1695823) (lf 116012436881464) (lf 1695823) (lf 1695823)) (node (lf 130307497500845) (lf 1153024869840420902) (lf 130307497500845) (lf 130307497500845)) (lf 3375437))) (node (node (node (lf 13356032135) (lf 107215269134360) (lf 13356032135) (lf 13356032135)) (node (lf 11289920813158002606098) (lf 7527172394363048755240) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 15101272265) (lf 828737102388068360) (lf 15101272265) (lf 15101272265)) (node (lf 8523800631) (lf 1071971073140834364) (lf 8523800631) (lf 8523800631))) (node (node (lf 14295408787) (lf 13691805772) (lf 14295408787) (lf 14295408787)) (node (lf 8523341879) (lf 112163608428616) (lf 8523341879) (lf 8523341879)) (node (lf 8302034753247350751392) (lf 1153049057888632852) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 14093884496544902398014)) (node (node (lf 1466531) (lf 1144001175226662936) (lf 1466531) (lf 1466531)) (node (lf 110514274869385) (lf 9372026976508780085344) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282160193960348811304) (lf 1071984265401319528) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3260709)) (node (node (lf 128105521160357) (lf 9371702681051725103134) (lf 128105521160357) (lf 128105521160357)) (node (lf 123709085573325) (lf 129756533751916) (lf 123709085573325) (lf 123709085573325)) (node (lf 16175194347) (lf 140748897370154) (lf 16175194347) (lf 16175194347)) (lf 3490139)))) (node (node (node (node (lf 1138821) (lf 3244397) (lf 1138821) (lf 1138821)) (node (lf 11611234469) (lf 7084369466302363254814) (lf 11611234469) (lf 11611234469)) (node (lf 64327135043605) (lf 792721504474628104) (lf 64327135043605) (lf 64327135043605)) (node (lf 1657386792527921200) (lf 114361020956720) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 1171595) (lf 954870333990141982) (lf 1171595) (lf 1171595)) (node (lf 100617327796375) (lf 13825835086) (lf 100617327796375) (lf 100617327796375)) (node (lf 1826971) (lf 1098992667415445512) (lf 1826971) (lf 1826971)) (node (lf 17248887001) (lf 140753461166142) (lf 17248887001) (lf 17248887001))) (node (node (lf 1269787) (lf 1135014320695902262) (lf 1269787) (lf 1269787)) (node (lf 141300197695649) (lf 138553498501216) (lf 141300197695649) (lf 141300197695649)) (node (lf 8929278100447367282850) (lf 114360619106346) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 141304358904001)) (node (node (lf 10847144912192639614982) (lf 12885426200) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1663051) (lf 122607358967856) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 1153018272636338212) (lf 16040960235) (lf 16040960235)) (lf 3277107))) (node (node (node (lf 2483101701) (lf 3449251) (lf 2483101701) (lf 2483101701)) (node (lf 16040468647) (lf 9298086841542593069086) (lf 16040468647) (lf 16040468647)) (node (lf 974919) (lf 738665109840494600) (lf 974919) (lf 974919)) (node (lf 9445818464107210014896) (lf 8707709977384637136946) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10671480971) (lf 954870334661230632) (lf 10671480971) (lf 10671480971)) (node (lf 12953526455) (lf 1008918478260535372) (lf 12953526455) (lf 12953526455)) (node (lf 15101305037) (lf 1153011674090078222) (lf 15101305037) (lf 15101305037)) (node (lf 16980599027) (lf 140753864622196) (lf 16980599027) (lf 16980599027))) (node (node (lf 1810593) (lf 1144024269602144328) (lf 1810593) (lf 1810593)) (node (lf 97926681115941660810297348) (lf 9371864823832450269238) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443613413) (lf 846774597218435122) (lf 16443613413) (lf 16443613413)) (lf 3293443)) (node (node (lf 31338833174537) (lf 918839882200645656) (lf 31338833174537) (lf 31338833174537)) (node (lf 14027432139) (lf 950357389318963242) (lf 14027432139) (lf 14027432139)) (node (lf 13429788193594314408036) (lf 1153051257985663012) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3522881))) (node (node (node (lf 1006706695) (lf 3539327) (lf 1006706695) (lf 1006706695)) (node (lf 7583834161) (lf 131952670539816) (lf 7583834161) (lf 7583834161)) (node (lf 2023575) (lf 936842190108573704) (lf 2023575) (lf 2023575)) (node (lf 1675407238955302996) (lf 1153052358839484472) (lf 1675407238955302996) (lf 1675407238955302996))) (node (node (lf 3422724115) (lf 139649520484387) (lf 3422724115) (lf 3422724115)) (node (lf 12953559213) (lf 123157516910646) (lf 12953559213) (lf 12953559213)) (node (lf 1826975) (lf 1153011674492731412) (lf 1826975) (lf 1826975)) (lf 139105067245805)) (node (node (lf 999886538786652302) (lf 1135039060579942512) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 13490512007) (lf 9298239982621621616704) (lf 13490512007) (lf 13490512007)) (node (lf 15638257831) (lf 140750106132540) (lf 15638257831) (lf 15638257831)) (lf 3424537)) (node (node (lf 92919941079177) (lf 1144037459110920216) (lf 92919941079177) (lf 92919941079177)) (node (lf 12322920488879339913230) (lf 140750105501756) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 9298240007368015970476) (lf 8781695105466144456742) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3359055))) (node (node (node (lf 2751668233) (lf 138549404860440) (lf 2751668233) (lf 2751668233)) (node (lf 133052920774802) (lf 9371846801737359360040) (lf 133052920774802) (lf 133052920774802)) (node (lf 1007709) (lf 8707691939896383438856) (lf 1007709) (lf 1007709)) (node (lf 2023607) (lf 1153049060572987452) (lf 2023607) (lf 2023607))) (node (node (lf 2080579607) (lf 14228676692) (lf 2080579607) (lf 2080579607)) (node (lf 35738356260921) (lf 138551887888456) (lf 35738356260921) (lf 35738356260921)) (node (lf 876647) (lf 792723705108496420) (lf 876647) (lf 876647)) (lf 141304358985975)) (node (node (lf 10773348921001831055364) (lf 918826688060915736) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 119311039013061) (lf 1004393985495842824) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638257865) (lf 140753461575790) (lf 15638257865) (lf 15638257865)) (lf 3211559)) (node (node (lf 128104984289417) (lf 918828892587393054) (lf 128104984289417) (lf 128104984289417)) (node (lf 132506252353743) (lf 1071984268823871592) (lf 132506252353743) (lf 132506252353743)) (node (lf 17114734831) (lf 1062963872678117418) (lf 17114734831) (lf 17114734831)) (lf 3440993)))) (node (node (node (node (lf 1138823) (lf 3211631) (lf 1138823) (lf 1138823)) (node (lf 11879686309) (lf 9371765731446508404766) (lf 11879686309) (lf 11879686309)) (node (lf 134704470204565) (lf 87970057535496) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192107185) (lf 140749300023344) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 11476787339) (lf 1080971123556745246) (lf 11476787339) (lf 11476787339)) (node (lf 1107986675685277846) (lf 16912842876) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 2056395) (lf 1153051256106614792) (lf 2056395) (lf 2056395)) (node (lf 1153056760913527000) (lf 1153049061109858372) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 1269907) (lf 918839888039215168) (lf 1269907) (lf 1269907)) (node (lf 1153027620096901280) (lf 139654889193596) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 7047258181) (lf 140748898172970) (lf 7047258181) (lf 7047258181)) (lf 141304224686305)) (node (node (lf 100616656707719) (lf 14227767320) (lf 100616656707719) (lf 100616656707719)) (node (lf 13893214411) (lf 14966980768) (lf 13893214411) (lf 13893214411)) (node (lf 16846282987) (lf 936852087592419364) (lf 16846282987) (lf 16846282987)) (lf 3178809))) (node (node (node (lf 4630814725) (lf 3391869) (lf 4630814725) (lf 4630814725)) (node (lf 16040419471) (lf 9298239963929923944478) (lf 16040419471) (lf 16040419471)) (node (lf 1777875) (lf 1153011673687425032) (lf 1777875) (lf 1777875)) (node (lf 9445818463007429755056) (lf 140751448457266) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 113810124955783) (lf 1144021519011135528) (lf 113810124955783) (lf 113810124955783)) (node (lf 4228358195) (lf 1135023665873649748) (lf 4228358195) (lf 4228358195)) (node (lf 16980353237) (lf 1153024868229808142) (lf 16980353237) (lf 16980353237)) (node (lf 1144052860663513322) (lf 1153052362329145452) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 990895282853200020) (lf 1135019269370642508) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 117111478853765) (lf 9298167919530025418806) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547813) (lf 101165807681592) (lf 16443547813) (lf 16443547813)) (lf 3293449)) (node (node (lf 26940786647049) (lf 1144019866924613656) (lf 26940786647049) (lf 26940786647049)) (node (lf 130306155323589) (lf 116012436815920) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057873069) (lf 6789194543922755797030) (lf 132507057873069) (lf 132507057873069)) (lf 3227973))) (node (node (node (lf 9597689991) (lf 107212987154456) (lf 9597689991) (lf 9597689991)) (node (lf 16174686381) (lf 9371765736944066543656) (lf 16174686381) (lf 16174686381)) (node (lf 5973385289) (lf 6936768480020026228744) (lf 5973385289) (lf 5973385289)) (node (lf 16980549861) (lf 140750105329724) (lf 16980549861) (lf 16980549861))) (node (node (lf 12013756563) (lf 12215148598) (lf 12013756563) (lf 12013756563)) (node (lf 138551351550124) (lf 109964048269376) (lf 138551351550124) (lf 138551351550124)) (node (lf 1585320401457348696) (lf 1153018271562596372) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 9445872513900345131228)) (node (node (lf 123158188531870) (lf 94568603435032) (lf 123158188531870) (lf 123158188531870)) (node (lf 1646665) (lf 9371873843126332932172) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 130852622024766) (lf 15503777959) (lf 15503777959)) (lf 3408159)) (node (node (lf 128104984289447) (lf 6715371534432717832222) (lf 128104984289447) (lf 128104984289447)) (node (lf 131405666967751) (lf 14161674302) (lf 131405666967751) (lf 131405666967751)) (node (lf 69826572574799) (lf 1153018273038991402) (lf 69826572574799) (lf 69826572574799)) (lf 3375445))) (node (node (node (lf 79791760605869319544422404) (lf 878294296917508126) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 34638441930791) (lf 9371864816135868874792) (lf 34638441930791) (lf 34638441930791)) (node (lf 679963) (lf 936852085713371144) (lf 679963) (lf 679963)) (node (lf 17114783927) (lf 1153052359107919932) (lf 17114783927) (lf 17114783927))) (node (node (lf 10671546515) (lf 16107724912) (lf 10671546515) (lf 10671546515)) (node (lf 11806208975238779568176) (lf 138552156323916) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925349) (lf 1062939682751217700) (lf 1925349) (lf 1925349)) (lf 1153061709118619870)) (node (node (lf 125905692598437) (lf 1144006672784883736) (lf 125905692598437) (lf 125905692598437)) (node (lf 119310502109321) (lf 1004403881100640264) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638241481) (lf 6789149506826970382372) (lf 15638241481) (lf 15638241481)) (lf 3424553)) (node (node (lf 8560081976655523119240) (lf 1135001674701570078) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 132506252353737) (lf 140753326932051) (lf 132506252353737) (lf 132506252353737)) (node (lf 17114718439) (lf 1153052357899960362) (lf 17114718439) (lf 17114718439)) (lf 3539297))))) (node (node (node (node (node (lf 155653) (lf 3178857) (lf 155653) (lf 155653)) (node (lf 11611234443) (lf 112160789856286) (lf 11611234443) (lf 11611234443)) (node (lf 1080987069898653896) (lf 1152999579059339272) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129856946281) (lf 1153022671488221232) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 900812293645844612) (lf 819744752982736926) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 93696104730989123407855638) (lf 9371954888128416448552) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827037) (lf 1044909887320473608) (lf 1827037) (lf 1827037)) (node (lf 17249001657) (lf 130855843250238) (lf 17249001657) (lf 17249001657))) (node (node (lf 819742003734659206) (lf 864791194952532022) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115557171377) (lf 138552290541646) (lf 106115557171377) (lf 106115557171377)) (node (lf 1990887) (lf 114360350670886) (lf 1990887) (lf 1990887)) (lf 141304359002353)) (node (node (lf 1026913085091496068) (lf 113261241024536) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 128107668906121) (lf 140751649439752) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638012073) (lf 1153012775078117412) (lf 15638012073) (lf 15638012073)) (lf 3309867))) (node (node (node (lf 1335435) (lf 3457393) (lf 1335435) (lf 1335435)) (node (lf 15906218149) (lf 9298023791147809767454) (lf 15906218149) (lf 15906218149)) (node (lf 729159) (lf 1098966279136378888) (lf 729159) (lf 729159)) (node (lf 132507057856721) (lf 1071971072335527984) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1679533) (lf 11275624488) (lf 1679533) (lf 1679533)) (node (lf 35737953558569) (lf 954863188104085558) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510321749) (lf 801728704132038670) (lf 6510321749) (lf 6510321749)) (node (lf 1153055660596461752) (lf 1071984268622545000) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 1319067) (lf 1135014321366990912) (lf 1319067) (lf 1319067)) (node (lf 581699) (lf 9371810780636921724982) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 882802294725836848) (lf 7852564549) (lf 7852564549)) (lf 9482770506746634698944)) (node (node (lf 26940786663461) (lf 900819985864507416) (lf 26940786663461) (lf 26940786663461)) (node (lf 59928551710789) (lf 1004393987374891044) (lf 59928551710789) (lf 59928551710789)) (node (lf 1941613) (lf 1044925280483262500) (lf 1941613) (lf 1941613)) (lf 3244349))) (node (node (node (lf 1220741) (lf 3539325) (lf 1220741) (lf 1220741)) (node (lf 130853696258190) (lf 100066832859176) (lf 130853696258190) (lf 130853696258190)) (node (lf 2023635) (lf 747672309095251976) (lf 2023635) (lf 2023635)) (node (lf 16577880243) (lf 114361557827640) (lf 16577880243) (lf 16577880243))) (node (node (lf 149536802717704) (lf 100067102187574) (lf 149536802717704) (lf 149536802717704)) (node (lf 4228276267) (lf 1144046258291196016) (lf 4228276267) (lf 4228276267)) (node (lf 794719) (lf 1153049057485979662) (lf 794719) (lf 794719)) (lf 14020088513050675347548)) (node (node (lf 10551960982613777367054) (lf 1135023667417153620) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8412634141899923931268) (lf 8855365002464456196160) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274535) (lf 1098979474886524984) (lf 7047274535) (lf 7047274535)) (lf 3457297)) (node (node (lf 31339370061833) (lf 1135019264605519896) (lf 31339370061833) (lf 31339370061833)) (node (lf 15906480325) (lf 1071972721602969648) (lf 15906480325) (lf 15906480325)) (node (lf 139104396091597) (lf 1153022670817132582) (lf 139104396091597) (lf 139104396091597)) (lf 3424585))) (node (node (node (lf 11208351879) (lf 1597464) (lf 11208351879) (lf 11208351879)) (node (lf 132504104607917) (lf 8265006128515753967656) (lf 132504104607917) (lf 132504104607917)) (node (lf 15101272277) (lf 8707664918298619166728) (lf 15101272277) (lf 15101272277)) (node (lf 2023543) (lf 1153029269363392572) (lf 2023543) (lf 2023543))) (node (node (lf 10182981044251920580612) (lf 13423108168) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 69823350956087) (lf 131954281152576) (lf 69823350956087) (lf 69823350956087)) (node (lf 123709622460577) (lf 936856484565254164) (lf 123709622460577) (lf 123709622460577)) (lf 9445872510601273245884)) (node (node (lf 1351843) (lf 918821190502694936) (lf 1351843) (lf 1351843)) (node (lf 12101532535098123517960) (lf 9372081009808703979598) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 13282160193960349040680) (lf 130855843659886) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3178789)) (node (node (lf 97318121808009) (lf 8264898036627138740254) (lf 97318121808009) (lf 97318121808009)) (node (lf 8781650092566125265038) (lf 140751649931332) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13503584177088541573198) (lf 1153024870108856362) (lf 13503584177088541573198) (lf 13503584177088541573198)) (lf 3359067)))) (node (node (node (node (lf 548875) (lf 3342697) (lf 548875) (lf 548875)) (node (lf 103915728511147) (lf 131951999451166) (lf 103915728511147) (lf 103915728511147)) (node (lf 1990867) (lf 738678308946083848) (lf 1990867) (lf 1990867)) (node (lf 1657386792662171752) (lf 8707709976285125509168) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 2885804043) (lf 900827138461597726) (lf 2885804043) (lf 2885804043)) (node (lf 135802102669491) (lf 12886310976) (lf 135802102669491) (lf 135802102669491)) (node (lf 1810587) (lf 1044949471886901256) (lf 1810587) (lf 1810587)) (node (lf 17248985273) (lf 140753058463806) (lf 17248985273) (lf 17248985273))) (node (node (lf 10330573028832560988180) (lf 927848737836482614) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 141300197728417) (lf 138552693194836) (lf 141300197728417) (lf 141300197728417)) (node (lf 1925283) (lf 801734202898137130) (lf 1925283) (lf 1925283)) (lf 17249067233)) (node (node (lf 10847144912192706764834) (lf 138550008840216) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 8560262138234951729288) (lf 116009618112550) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7315742763) (lf 6936768495413189017636) (lf 7315742763) (lf 7315742763)) (lf 3244337))) (node (node (node (lf 7158066364012550996100) (lf 3178869) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879669903) (lf 7600977379558972555294) (lf 11879669903) (lf 11879669903)) (node (lf 974931) (lf 6493992579054663139336) (lf 974931) (lf 974931)) (node (lf 141303419314385) (lf 1153051258790969392) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 2080497671) (lf 900827139132686376) (lf 2080497671) (lf 2080497671)) (node (lf 1405158271937331240) (lf 927851485944463432) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 8389369941) (lf 1044923084010487822) (lf 8389369941) (lf 8389369941)) (node (lf 1024123) (lf 1099008065410072684) (lf 1024123) (lf 1024123))) (node (node (lf 1319061) (lf 1008916280780783688) (lf 1319061) (lf 1319061)) (node (lf 1613893) (lf 7600977392753112088630) (lf 1613893) (lf 1613893)) (node (lf 16443580645) (lf 1071953479075741744) (lf 16443580645) (lf 16443580645)) (lf 3227907)) (node (node (lf 31339370061863) (lf 1135007169977434136) (lf 31339370061863) (lf 31339370061863)) (node (lf 1495254455082893380) (lf 140751649669156) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 62129722662989) (lf 140751448342564) (lf 62129722662989) (lf 62129722662989)) (lf 3440961))) (node (node (node (lf 13221666949) (lf 3441023) (lf 13221666949) (lf 13221666949)) (node (lf 4362477609) (lf 113260972589096) (lf 4362477609) (lf 4362477609)) (node (lf 1826967) (lf 8781397851398063046664) (lf 1826967) (lf 1826967)) (node (lf 68727329415253) (lf 140751448506424) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 18254004232) (lf 116561320181844) (lf 18254004232) (lf 18254004232)) (node (lf 1548349) (lf 112162400469046) (lf 1548349) (lf 1548349)) (node (lf 1843423) (lf 87970862841876) (lf 1843423) (lf 1843423)) (lf 14020088509751603462204)) (node (node (lf 999887088878043286) (lf 1135030262339436640) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 5302198343) (lf 9298113881832055013440) (lf 5302198343) (lf 5302198343)) (node (lf 6912794663) (lf 1044938478381236284) (lf 6912794663) (lf 6912794663)) (lf 3277077)) (node (node (lf 89462576903014139050622984) (lf 1135023662652096536) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 12322920488879339946054) (lf 116012436914236) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 139104127393965) (lf 114360349868070) (lf 139104127393965) (lf 139104127393965)) (lf 3391821))) (node (node (node (lf 7305658333200028598407) (lf 109964249595928) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 100067571941522) (lf 7600959370658021179432) (lf 100067571941522) (lf 100067571941522)) (node (lf 1843417) (lf 7231952413996934955016) (lf 1843417) (lf 1843417)) (node (lf 2023667) (lf 140751448539196) (lf 2023667) (lf 2023667))) (node (node (lf 14295408773) (lf 13825761358) (lf 14295408773) (lf 14295408773)) (node (lf 8523341855) (lf 113263120072776) (lf 8523341855) (lf 8523341855)) (node (lf 9445746397716005191840) (lf 1153051256911921172) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 14093884496544365527102)) (node (node (lf 1351717) (lf 11274616856) (lf 1351717) (lf 1351717)) (node (lf 128107132035271) (lf 9372081019704308629600) (lf 128107132035271) (lf 128107132035271)) (node (lf 13282160193960214593576) (lf 140753058922600) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3309861)) (node (node (lf 128104447385737) (lf 11544018974) (lf 128104447385737) (lf 128104447385737)) (node (lf 132505178595533) (lf 134154580263028) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203907735783) (lf 936856486041649194) (lf 140203907735783) (lf 140203907735783)) (lf 3318163)))) (node (node (node (node (lf 1204357) (lf 3309933) (lf 1204357) (lf 1204357)) (node (lf 12684992683) (lf 7600878300367170224158) (lf 12684992683) (lf 12684992683)) (node (lf 102762974726248130400632900) (lf 801728703729385480) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192107241) (lf 1044931877553029168) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1269899) (lf 1008895937332641822) (lf 1269899) (lf 1269899)) (node (lf 135801968418983) (lf 14228488276) (lf 135801968418983) (lf 135801968418983)) (node (lf 1728715) (lf 140751448113160) (lf 1728715) (lf 1728715)) (node (lf 17248886969) (lf 1062963874422947908) (lf 17248886969) (lf 17248886969))) (node (node (lf 2080595979) (lf 1144014371850010678) (lf 2080595979) (lf 2080595979)) (node (lf 141300197630113) (lf 139653010145376) (lf 141300197630113) (lf 141300197630113)) (node (lf 1876069) (lf 1044928582776586282) (lf 1876069) (lf 1876069)) (lf 17249050865)) (node (node (lf 12282306727) (lf 13422362648) (lf 12282306727) (lf 12282306727)) (node (lf 5302231115) (lf 116011094507580) (lf 5302231115) (lf 5302231115)) (node (lf 16846266603) (lf 936849888569131044) (lf 16846266603) (lf 16846266603)) (lf 3326259))) (node (node (node (lf 4630585349) (lf 3187075) (lf 4630585349) (lf 4630585349)) (node (lf 16040468623) (lf 9371873817837565493278) (lf 16040468623) (lf 16040468623)) (node (lf 581655) (lf 936838891573641224) (lf 581655) (lf 581655)) (node (lf 8892402629997261095088) (lf 1153024870645727282) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 113810124955787) (lf 1008913530189774888) (lf 113810124955787) (lf 113810124955787)) (node (lf 12416639145) (lf 1135020367338766414) (lf 12416639145) (lf 12416639145)) (node (lf 16980386013) (lf 1153018271159943182) (lf 16980386013) (lf 16980386013)) (node (lf 16980599019) (lf 1153051262549065832) (lf 16980599019) (lf 16980599019))) (node (node (lf 14832607393) (lf 954875284275494988) (lf 14832607393) (lf 14832607393)) (node (lf 97926681115943859833552900) (lf 9298086854736732602422) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676933) (lf 97867272798258) (lf 15906676933) (lf 15906676933)) (lf 3326211)) (node (node (lf 57728185999399) (lf 1008911876090232856) (lf 57728185999399) (lf 57728185999399)) (node (lf 130305886871749) (lf 950362886877184042) (lf 130305886871749) (lf 130305886871749)) (node (lf 13429734148749317144652) (lf 1153052357497307172) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3547567))) (node (node (node (lf 2617319431) (lf 107212987195422) (lf 2617319431) (lf 2617319431)) (node (lf 1369155863667154984) (lf 138549740404776) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 9076798002143725928598) (lf 8560054936911655288840) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16980549875) (lf 882808885621538876) (lf 16980549875) (lf 16980549875))) (node (node (lf 10134659219) (lf 139649520484419) (lf 10134659219) (lf 10134659219)) (node (lf 139101174472877) (lf 131953610063926) (lf 139101174472877) (lf 139101174472877)) (node (lf 1843297) (lf 1153012774004375572) (lf 1843297) (lf 1843297)) (lf 141304224719085)) (node (node (lf 12953329823) (lf 1144046259834699888) (lf 12953329823) (lf 12953329823)) (node (lf 15503843527) (lf 9372026958916594040896) (lf 15503843527) (lf 15503843527)) (node (lf 16577847527) (lf 13959954494) (lf 16577847527) (lf 16577847527)) (lf 3490073)) (node (node (lf 128104447402149) (lf 1135039055815114776) (lf 128104447402149) (lf 128104447402149)) (node (lf 100949364644899552838074382) (lf 140751649865788) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9298240007367613317292) (lf 1153049059096592422) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3408207))) (node (node (node (lf 4899151881) (lf 138551552344088) (lf 4899151881) (lf 4899151881)) (node (lf 1089971177395601554) (lf 7600977385056530694184) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 761883) (lf 8781478916191355863048) (lf 761883) (lf 761883)) (node (lf 17114783987) (lf 8781713131959281877052) (lf 17114783987) (lf 17114783987))) (node (node (lf 3691192343) (lf 15033720928) (lf 3691192343) (lf 3691192343)) (node (lf 35738356260913) (lf 139651399532616) (lf 35738356260913) (lf 35738356260913)) (node (lf 876611) (lf 828752502127525924) (lf 876611) (lf 876611)) (lf 141304358985967)) (node (node (lf 10773348921001831055364) (lf 927833887449874456) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 128107132035269) (lf 950356287525617672) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257833) (lf 140753864228980) (lf 15638257833) (lf 15638257833)) (lf 3227943)) (node (node (lf 128105521160329) (lf 954857689606422558) (lf 128105521160329) (lf 128105521160329)) (node (lf 123709085556937) (lf 140753059340392) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175194319) (lf 1071971071932874794) (lf 16175194319) (lf 16175194319)) (lf 3473761)))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 1204359) (lf 1204359)) (node (lf 130304007577765) (lf 7527136360068471586846) (lf 130304007577765) (lf 130304007577765)) (node (lf 9003002018649834406084) (lf 882793497022201864) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192074449) (lf 936856486444302384) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 13624500363) (lf 1134996726899245086) (lf 13624500363) (lf 13624500363)) (node (lf 9076626847213796245654) (lf 17047060606) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1663131) (lf 1153052355618258952) (lf 1663131) (lf 1663131)) (node (lf 1153056760913526968) (lf 1153051260133146692) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 1269899) (lf 918841539252813888) (lf 1269899) (lf 1269899)) (node (lf 1153027620096835744) (lf 7600923349557583544374) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 7047258149) (lf 801737501433020464) (lf 7047258149) (lf 7047258149)) (lf 141304224686273)) (node (node (lf 12282290311) (lf 15033171992) (lf 12282290311) (lf 12282290311)) (node (lf 15772278987) (lf 127557510103144) (lf 15772278987) (lf 15772278987)) (node (lf 16040943819) (lf 8560136017098110894116) (lf 16040943819) (lf 16040943819)) (lf 3227961))) (node (node (node (lf 1122437) (lf 3416479) (lf 1122437) (lf 1122437)) (node (lf 16040386703) (lf 9372026940224896368670) (lf 16040386703) (lf 16040386703)) (node (lf 1777863) (lf 6272640657369000624136) (lf 1777863) (lf 1777863)) (node (lf 1990771) (lf 846777889176649784) (lf 1990771) (lf 1990771))) (node (node (lf 13892706439) (lf 1409059) (lf 13892706439) (lf 13892706439)) (node (lf 4228358187) (lf 1144030865128407124) (lf 4228358187) (lf 4228358187)) (node (lf 1810645) (lf 114358739255310) (lf 1810645) (lf 1810645)) (node (lf 2072701) (lf 1153055660864077932) (lf 2072701) (lf 2072701))) (node (node (lf 1302559) (lf 1144026466477916236) (lf 1302559) (lf 1302559)) (node (lf 125907571875973) (lf 9371954895824997842998) (lf 125907571875973) (lf 125907571875973)) (node (lf 15369543845) (lf 882806692772347960) (lf 15369543845) (lf 15369543845)) (lf 3293455)) (node (node (lf 57727649128485) (lf 954873077803057176) (lf 57727649128485) (lf 57727649128485)) (node (lf 14027432133) (lf 122609506582576) (lf 14027432133) (lf 14027432133)) (node (lf 139104127639725) (lf 936845490656772134) (lf 139104127639725) (lf 139104127639725)) (lf 3260741))) (node (node (node (lf 10134560903) (lf 107213658325016) (lf 10134560903) (lf 10134560903)) (node (lf 12953460905) (lf 7379562412976084877352) (lf 12953460905) (lf 12953460905)) (node (lf 5973385241) (lf 936845488643506184) (lf 5973385241) (lf 5973385241)) (node (lf 16980549845) (lf 936856487249608764) (lf 16980549845) (lf 16980549845))) (node (node (lf 7748434236364146507923) (lf 12214362166) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362592311) (lf 112163071557696) (lf 4362592311) (lf 4362592311)) (node (lf 193520556818524) (lf 936849887495389204) (lf 193520556818524) (lf 193520556818524)) (lf 9445872513900345131196)) (node (node (lf 303139) (lf 10603446296) (lf 303139) (lf 303139)) (node (lf 57729259970569) (lf 8855446073854818779212) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870068535266164902) (lf 17181179966) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3440927)) (node (node (lf 101716168335497) (lf 7084306415907579953182) (lf 101716168335497) (lf 101716168335497)) (node (lf 131405666967695) (lf 127557509644350) (lf 131405666967695) (lf 131405666967695)) (node (lf 69826438324303) (lf 8707664936990316838954) (lf 69826438324303) (lf 69826438324303)) (lf 3391829))) (node (node (node (lf 110512261111943) (lf 10603487262) (lf 110512261111943) (lf 110512261111943)) (node (lf 31339772698647) (lf 9298086847040151207976) (lf 31339772698647) (lf 31339772698647)) (node (lf 1007691) (lf 8560136001704948105224) (lf 1007691) (lf 1007691)) (node (lf 16577781943) (lf 1153055657642852412) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159251) (lf 16912769148) (lf 12282159251) (lf 12282159251)) (node (lf 1441187619047702584) (lf 139651667968076) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990885) (lf 140748495519780) (lf 1990885) (lf 1990885)) (lf 1153061709118554334)) (node (node (lf 125905692565637) (lf 1409048) (lf 125905692565637) (lf 125905692565637)) (node (lf 128106595131529) (lf 116012436488200) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241449) (lf 6936723459416915230756) (lf 15638241449) (lf 15638241449)) (lf 3162411)) (node (node (lf 8560118009301034123400) (lf 1144008873956327454) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1008921229322191048) (lf 140753327775852) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16040911055) (lf 1153055656434892842) (lf 16040911055) (lf 16040911055)) (lf 3162467))))) (node (node (node (node (node (lf 90119) (lf 3211625) (lf 90119) (lf 90119)) (node (lf 15772000427) (lf 113260301500446) (lf 15772000427) (lf 15772000427)) (node (lf 696403) (lf 720657313366704136) (lf 696403) (lf 696403)) (node (lf 62129856946225) (lf 7231970450385677025328) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 109962438189190) (lf 878301993499017246) (lf 109962438189190) (lf 109962438189190)) (node (lf 93696104730989123407757334) (lf 9372026945722454507560) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810643) (lf 140746615668744) (lf 1810643) (lf 1810643)) (node (lf 16577798329) (lf 17181573182) (lf 16577798329) (lf 16577798329))) (node (node (lf 31337759285257) (lf 900827140072210486) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115557171361) (lf 139651802185806) (lf 106115557171361) (lf 106115557171361)) (node (lf 1892547) (lf 1044926383753330726) (lf 1892547) (lf 1892547)) (lf 141304359002337)) (node (node (lf 1026915284114751620) (lf 116559775957016) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8560262142083443769540) (lf 140751649488910) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8855486620552901755048) (lf 8560054952304818077732) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3326251))) (node (node (node (lf 1597579) (lf 3482023) (lf 1597579) (lf 1597579)) (node (lf 15906349229) (lf 9371810767442782191646) (lf 15906349229) (lf 15906349229)) (node (lf 974937) (lf 140748226887688) (lf 974937) (lf 974937)) (node (lf 132507057856689) (lf 1098992670099800112) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 112161729888388) (lf 11274838056) (lf 112161729888388) (lf 112161729888388)) (node (lf 35737953558553) (lf 1008906383632629814) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510321741) (lf 846764700405825550) (lf 6510321741) (lf 6510321741)) (node (lf 2056315) (lf 1099005866386817128) (lf 2056315) (lf 2056315))) (node (node (lf 12684894363) (lf 1144021520621748288) (lf 12684894363) (lf 12684894363)) (node (lf 1614019) (lf 8265042165009354391606) (lf 1614019) (lf 1614019)) (node (lf 7852564517) (lf 114361021759536) (lf 7852564517) (lf 7852564517)) (lf 3162371)) (node (node (lf 31338833174565) (lf 918834384642424856) (lf 31338833174565) (lf 31338833174565)) (node (lf 59929625468997) (lf 950356289404665892) (lf 59929625468997) (lf 59929625468997)) (node (lf 68727060930667) (lf 140748494716964) (lf 68727060930667) (lf 68727060930667)) (lf 3350935))) (node (node (node (lf 1351813) (lf 3359103) (lf 1351813) (lf 1351813)) (node (lf 130853696225422) (lf 105564391079976) (lf 130853696225422) (lf 130853696225422)) (node (lf 1728663) (lf 936839991085285384) (lf 1728663) (lf 1728663)) (node (lf 16846315699) (lf 140749836894264) (lf 16846315699) (lf 16846315699))) (node (node (lf 18253725704) (lf 107214598930486) (lf 18253725704) (lf 18253725704)) (node (lf 4228210715) (lf 1144052855360962684) (lf 4228210715) (lf 4228210715)) (node (lf 778319) (lf 1153051256509267982) (lf 778319) (lf 778319)) (lf 14020088513050675347516)) (node (node (lf 86441664369572064459407374) (lf 1144030864524427348) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8412670170696942895236) (lf 9298086860234290741312) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927751) (lf 140749837697080) (lf 7449927751) (lf 7449927751)) (lf 3490065)) (node (node (lf 57728186064937) (lf 1144026463994478616) (lf 57728186064937) (lf 57728186064937)) (node (lf 15906611405) (lf 140751649767472) (lf 15906611405) (lf 15906611405)) (node (lf 139104396091565) (lf 8560136018197622521894) (lf 139104396091565) (lf 139104396091565)) (lf 3490121))) (node (node (node (lf 13355835527) (lf 100066497314840) (lf 13355835527) (lf 13355835527)) (node (lf 1080969475564863656) (lf 9298023796645367906344) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 14564368585) (lf 1153019370268934152) (lf 14564368585) (lf 14564368585)) (node (lf 8523800691) (lf 1044949475376562236) (lf 8523800691) (lf 8523800691))) (node (node (lf 1243039678052057092) (lf 13423370312) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 69823350956063) (lf 138551351017536) (lf 69823350956063) (lf 69823350956063)) (node (lf 141302345375905) (lf 1153029266679037972) (lf 141302345375905) (lf 141302345375905)) (lf 2089087)) (node (node (lf 1368227) (lf 954849988058529816) (lf 1368227) (lf 1368227)) (node (lf 114912455614661) (lf 9372081013107238862932) (lf 114912455614661) (lf 114912455614661)) (node (lf 108807456308923179341512744) (lf 17181573280) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3195173)) (node (node (lf 128104984289445) (lf 8855193846986918133790) (lf 128104984289445) (lf 128104984289445)) (node (lf 8781650092016033906830) (lf 140752455237700) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13503584177088541540430) (lf 114360618303530) (lf 13503584177088541540430) (lf 13503584177088541540430)) (lf 3391835)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178861) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879686315) (lf 138549069316126) (lf 11879686315) (lf 11879686315)) (node (lf 1728659) (lf 747685508200841224) (lf 1728659) (lf 1728659)) (node (lf 1657386792662171696) (lf 8781496952580097933360) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 2885902347) (lf 918823944785068062) (lf 2885902347) (lf 2885902347)) (node (lf 101717107859607) (lf 13423181896) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827019) (lf 1062963870396416008) (lf 1827019) (lf 1827019)) (node (lf 16443580601) (lf 1071986461069115454) (lf 16443580601) (lf 16443580601))) (node (node (lf 10330573028832560988168) (lf 954870335600754742) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 106115288670369) (lf 139652204838996) (lf 106115288670369) (lf 106115288670369)) (node (lf 1990851) (lf 846770199171924010) (lf 1990851) (lf 1990851)) (lf 17249067201)) (node (node (lf 10847144904496058220550) (lf 139649520484376) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8560262142083443769480) (lf 116009886548010) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449960491) (lf 936845490522554404) (lf 7449960491) (lf 7449960491)) (lf 3162419))) (node (node (node (lf 1089541) (lf 3277173) (lf 1089541) (lf 1089541)) (node (lf 16040468651) (lf 9298077834343338311710) (lf 16040468651) (lf 16040468651)) (node (lf 679959) (lf 6789140484234552836104) (lf 679959) (lf 679959)) (node (lf 132506789224625) (lf 1153052358302613552) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5301854223) (lf 918841537642201128) (lf 5301854223) (lf 5301854223)) (node (lf 1405154423445192728) (lf 954873083708735560) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 8389369933) (lf 1062937482520002574) (lf 8389369933) (lf 8389369933)) (node (lf 1040507) (lf 140753327751276) (lf 1040507) (lf 1040507))) (node (node (lf 12684894357) (lf 1080973874818842696) (lf 12684894357) (lf 12684894357)) (node (lf 46734412161093) (lf 8265060179407863906358) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241477) (lf 1098975076840013872) (lf 15638241477) (lf 15638241477)) (lf 3252619)) (node (node (lf 26940786663433) (lf 1144014369366392856) (lf 26940786663433) (lf 26940786663433)) (node (lf 1495254456089550922) (lf 1044957720237375526) (lf 1495254456089550922) (lf 1495254456089550922)) (node (lf 68727060930637) (lf 8781695104366632828964) (lf 68727060930637) (lf 68727060930637)) (lf 3473729))) (node (node (node (lf 13221798021) (lf 3473791) (lf 13221798021) (lf 13221798021)) (node (lf 62126769446953) (lf 116559507521576) (lf 62126769446953) (lf 62126769446953)) (node (lf 2023623) (lf 1153012773199069192) (lf 2023623) (lf 2023623)) (node (lf 1675403390463279188) (lf 1153049060304551992) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 1204243) (lf 123156846370912) (lf 1204243) (lf 1204243)) (node (lf 8389140541) (lf 113261912113206) (lf 8389140541) (lf 8389140541)) (node (lf 1827023) (lf 1062937482922655764) (lf 1827023) (lf 1827023)) (lf 141304224768245)) (node (node (lf 999887088878043278) (lf 1135030264486920288) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 13893181639) (lf 9298167925027583557696) (lf 13893181639) (lf 13893181639)) (node (lf 16040927463) (lf 1062952876890751036) (lf 16040927463) (lf 16040927463)) (lf 3375385)) (node (node (lf 97318121824421) (lf 1144030862041055256) (lf 97318121824421) (lf 97318121824421)) (node (lf 12322848423038629232654) (lf 1062965523153518652) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 9298240007368016167116) (lf 1044926379994890278) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3440973))) (node (node (node (lf 1122313) (lf 116561319460888) (lf 1122313) (lf 1122313)) (node (lf 133053122240674) (lf 8265042157312772997160) (lf 133053122240674) (lf 133053122240674)) (node (lf 1777865) (lf 936849886690082824) (lf 1777865) (lf 1777865)) (node (lf 2089207) (lf 8707908141265799938108) (lf 2089207) (lf 2089207))) (node (node (lf 116558232961156) (lf 13826023502) (lf 116558232961156) (lf 116558232961156)) (node (lf 69823216672799) (lf 123158724870216) (lf 69823216672799) (lf 69823216672799)) (node (lf 843877) (lf 1153052356423565332) (lf 843877) (lf 843877)) (lf 14093884494345342271550)) (node (node (lf 1315073083908046852) (lf 864783491727163416) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 114912455614601) (lf 9372081028500401651824) (lf 114912455614601) (lf 114912455614601)) (node (lf 16175145191) (lf 1071986464424575084) (lf 16175145191) (lf 16175145191)) (lf 3326245)) (node (node (lf 101716705222793) (lf 819749700785061918) (lf 101716705222793) (lf 101716705222793)) (node (lf 123709085573321) (lf 17181696208) (lf 123709085573321) (lf 123709085573321)) (node (lf 16175194343) (lf 1153029268155433002) (lf 16175194343) (lf 16175194343)) (lf 3375457)))) (node (node (node (node (lf 1335429) (lf 3342701) (lf 1335429) (lf 1335429)) (node (lf 130304812884139) (lf 7822239229252087496734) (lf 130304812884139) (lf 130304812884139)) (node (lf 102762089264516544363790356) (lf 828750301493657608) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419363565) (lf 1062946276330946608) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1400971) (lf 1008913529518686238) (lf 1400971) (lf 1400971)) (node (lf 828762948696850582) (lf 15033794656) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 2056403) (lf 8781695088973470040072) (lf 2056403) (lf 2056403)) (node (lf 17248755897) (lf 140751448604740) (lf 17248755897) (lf 17248755897))) (node (node (lf 253979) (lf 1144021519950659638) (lf 253979) (lf 253979)) (node (lf 869298094524989600) (lf 138554572243056) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 7315726437) (lf 1062942981286101034) (lf 7315726437) (lf 7315726437)) (lf 17249050849)) (node (node (lf 11342766215) (lf 13690830872) (lf 11342766215) (lf 11342766215)) (node (lf 5167996939) (lf 116011631378500) (lf 5167996939) (lf 5167996939)) (node (lf 15906726091) (lf 8560118002699601379364) (lf 15906726091) (lf 15906726091)) (lf 3424567))) (node (node (node (lf 2483200005) (lf 3219847) (lf 2483200005) (lf 2483200005)) (node (lf 11476983951) (lf 8855446048566051340318) (lf 11476983951) (lf 11476983951)) (node (lf 974871) (lf 8560027915313891016712) (lf 974871) (lf 974871)) (node (lf 9445818464107209818288) (lf 1062947375842574386) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 13892706443) (lf 1135014319756378152) (lf 13892706443) (lf 13892706443)) (node (lf 12953526441) (lf 1008922876307046484) (lf 12953526441) (lf 12953526441)) (node (lf 1843421) (lf 936849887092736014) (lf 1843421) (lf 1843421)) (node (lf 17114816755) (lf 1153052362060709992) (lf 17114816755) (lf 17114816755))) (node (node (lf 1548437) (lf 1008918479804039244) (lf 1548437) (lf 1548437)) (node (lf 117111747322053) (lf 8265096208204882935862) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676901) (lf 140749435043890) (lf 15906676901) (lf 15906676901)) (lf 3350935)) (node (node (lf 57727112241161) (lf 1080969471201902616) (lf 57727112241161) (lf 57727112241161)) (node (lf 13758980293) (lf 116009885745194) (lf 13758980293) (lf 13758980293)) (node (lf 13429788191944845590604) (lf 1153055656032239652) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3178821))) (node (node (node (lf 2617368583) (lf 107214597963811) (lf 2617368583) (lf 2617368583)) (node (lf 11879686313) (lf 139649252048936) (lf 11879686313) (lf 11879686313)) (node (lf 1777753) (lf 8707628889501600137224) (lf 1777753) (lf 1777753)) (node (lf 16443662549) (lf 114361826263100) (lf 16443662549) (lf 16443662549))) (node (node (lf 12013707411) (lf 139651064365182) (lf 12013707411) (lf 12013707411)) (node (lf 16980123837) (lf 138550679928886) (lf 16980123837) (lf 16980123837)) (node (lf 1585320401457348696) (lf 1153014973027663892) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 141304224719037)) (node (node (lf 15100813471) (lf 1144052856904466556) (lf 15100813471) (lf 15100813471)) (node (lf 13893165191) (lf 9372081002112122585152) (lf 13893165191) (lf 13893165191)) (node (lf 16040911047) (lf 127554087092286) (lf 16040911047) (lf 16040911047)) (lf 3522841)) (node (node (lf 101716705222823) (lf 1144052852273938456) (lf 101716705222823) (lf 101716705222823)) (node (lf 131405666967755) (lf 140750105600060) (lf 131405666967755) (lf 131405666967755)) (node (lf 1957999) (lf 1153055656166457382) (lf 1957999) (lf 1957999)) (lf 3440975))) (node (node (node (lf 4899282953) (lf 139648916504600) (lf 4899282953) (lf 4899282953)) (node (lf 1499191) (lf 8265060171711282511912) (lf 1499191) (lf 1499191)) (node (lf 680011) (lf 9002839845076273135624) (lf 680011) (lf 680011)) (node (lf 16577880247) (lf 9003074060844199149628) (lf 16577880247) (lf 16577880247))) (node (node (lf 2080563219) (lf 15033983072) (lf 2080563219) (lf 2080563219)) (node (lf 35738356228145) (lf 116561923440716) (lf 35738356228145) (lf 35738356228145)) (node (lf 106994141370981130044981282) (lf 114360216453156) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 140204578889967)) (node (node (lf 1315106069256880132) (lf 1008898681950502936) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 114912455598217) (lf 1004399483054063624) (lf 114912455598217) (lf 114912455598217)) (node (lf 16175145189) (lf 6272640672762163413028) (lf 16175145189) (lf 16175145189)) (lf 3309863)) (node (node (lf 6789194545579406164104) (lf 1008900885134966814) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 132505178579145) (lf 140753059438696) (lf 132505178579145) (lf 132505178579145)) (node (lf 17114718443) (lf 140751448391722) (lf 17114718443) (lf 17114718443)) (lf 3490145)))) (node (node (node (node (lf 1335431) (lf 3342703) (lf 1335431) (lf 1335431)) (node (lf 12685025453) (lf 7600923336363444011038) (lf 12685025453) (lf 12685025453)) (node (lf 8117540287063797563540) (lf 114359947821064) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192074417) (lf 1153029268558086192) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1417355) (lf 1135014319085289502) (lf 1417355) (lf 1417355)) (node (lf 1107986675685179542) (lf 900819992575541302) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 2056347) (lf 1153055654153191432) (lf 2056347) (lf 2056347)) (node (lf 1153056760913395896) (lf 1153052359644790852) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 10671579283) (lf 954870336271843392) (lf 10671579283) (lf 10671579283)) (node (lf 1153027619828400288) (lf 7822284278442500816950) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 7852630117) (lf 828759099197292592) (lf 7852630117) (lf 7852630117)) (lf 17248952545)) (node (node (lf 15503646887) (lf 16107044888) (lf 15503646887) (lf 15503646887)) (node (lf 13893197963) (lf 129756533358700) (lf 13893197963) (lf 13893197963)) (node (lf 16040943787) (lf 8707709969688055742500) (lf 16040943787) (lf 16040943787)) (lf 3359035))) (node (node (node (lf 10000343173) (lf 3441021) (lf 10000343173) (lf 10000343173)) (node (lf 96768433111182) (lf 9372080983420424912926) (lf 96768433111182) (lf 96768433111182)) (node (lf 2023641) (lf 6494001586253917896712) (lf 2023641) (lf 2023641)) (node (lf 7852679219) (lf 936852088934596664) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892837519) (lf 1409187) (lf 13892837519) (lf 13892837519)) (node (lf 4228358171) (lf 1080987067414872160) (lf 4228358171) (lf 4228358171)) (node (lf 16980353229) (lf 140747018321934) (lf 16980353229) (lf 16980353229)) (node (lf 68727732084797) (lf 1153055660998295662) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10551960965571011592206) (lf 1144026468625399884) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 125908377247941) (lf 9372080996614564446262) (lf 125908377247941) (lf 125908377247941)) (node (lf 9003074085041038983332) (lf 114361558630456) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3375377)) (node (node (lf 31338833158153) (lf 1135017065582231576) (lf 31338833158153) (lf 31338833158153)) (node (lf 15906513101) (lf 1044951123838697520) (lf 15906513101) (lf 15906513101)) (node (lf 130307900154029) (lf 8560081975002093977638) (lf 130307900154029) (lf 130307900154029)) (lf 3293509))) (node (node (node (lf 11208302727) (lf 11544059928) (lf 11208302727) (lf 11208302727)) (node (lf 16174686377) (lf 7527136365566029725736) (lf 16174686377) (lf 16174686377)) (node (lf 6510288969) (lf 8560081958509419560968) (lf 6510288969) (lf 6510288969)) (node (lf 16443547861) (lf 8560172059089269456956) (lf 16443547861) (lf 16443547861))) (node (node (lf 1220629) (lf 13087719478) (lf 1220629) (lf 1220629)) (node (lf 4362592287) (lf 113262583201856) (lf 4362592287) (lf 4362592287)) (node (lf 193520556818520) (lf 8707709960891962720276) (lf 193520556818520) (lf 193520556818520)) (lf 9445872513900345000124)) (node (node (lf 319523) (lf 819741997224149016) (lf 319523) (lf 319523)) (node (lf 12101532535098123534404) (lf 9298167931624653324364) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 1908841) (lf 140750643003460) (lf 1908841) (lf 1908841)) (lf 3473695)) (node (node (lf 128105521160359) (lf 7379454321087469649950) (lf 128105521160359) (lf 128105521160359)) (node (lf 8781650092566125297862) (lf 129756532932670) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826438291535) (lf 1153019372550635562) (lf 69826438291535) (lf 69826438291535)) (lf 3359063))) (node (node (node (lf 110512261111941) (lf 10940039198) (lf 110512261111941) (lf 110512261111941)) (node (lf 65424767508519) (lf 8265096200508301541416) (lf 65424767508519) (lf 65424767508519)) (node (lf 614427) (lf 8707709954294892953608) (lf 614427) (lf 614427)) (node (lf 17249001717) (lf 140750642249790) (lf 17249001717) (lf 17249001717))) (node (node (lf 10671546503) (lf 16913031292) (lf 10671546503) (lf 10671546503)) (node (lf 1441187619047702576) (lf 116562057658446) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1876163) (lf 792724804620124198) (lf 1876163) (lf 1876163)) (lf 1153061708850118878)) (node (node (lf 774711505958748292) (lf 100067101294616) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 128107668971721) (lf 122609506254856) (lf 128107668971721) (lf 128107668971721)) (node (lf 16175145161) (lf 747687702258040868) (lf 16175145161) (lf 16175145161)) (lf 3195179)) (node (node (lf 8560118009301034107016) (lf 100066161770526) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1080978823360118984) (lf 140753461166163) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 17114718415) (lf 1153019372953288752) (lf 17114718415) (lf 17114718415)) (lf 3195235))))) (node (node (node (node (node (lf 155655) (lf 3228009) (lf 155655) (lf 155655)) (node (lf 1053936882281627786) (lf 116558836432926) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1745107) (lf 6789068426640514777096) (lf 1745107) (lf 1745107)) (node (lf 62129856913457) (lf 936852088397725744) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 109962438189188) (lf 864780749256523806) (lf 109962438189188) (lf 109962438189188)) (node (lf 101717107957927) (lf 9372080988917983051816) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810635) (lf 936856483759947784) (lf 1810635) (lf 1810635)) (node (lf 17248985321) (lf 1062977062656868414) (lf 17248985321) (lf 17248985321))) (node (node (lf 10330428896601853558792) (lf 918841538581725238) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 141300197728441) (lf 123159530176596) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990891) (lf 140748629737510) (lf 1990891) (lf 1990891)) (lf 141304359002305)) (node (node (lf 1368103) (lf 123156845821976) (lf 1368103) (lf 1368103)) (node (lf 7969930299079227113608) (lf 140751649538068) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1925227) (lf 1153014974101405732) (lf 1925227) (lf 1925227)) (lf 3178801))) (node (node (node (lf 1335443) (lf 3506545) (lf 1335443) (lf 1335443)) (node (lf 8707709976289488486564) (lf 7527172388865490616350) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 729111) (lf 6125057697579801018376) (lf 729111) (lf 729111)) (node (lf 141303419347153) (lf 140751448440880) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1171471) (lf 13087604776) (lf 1171471) (lf 1171471)) (node (lf 31339772715033) (lf 1135007173199233078) (lf 31339772715033) (lf 31339772715033)) (node (lf 8389402717) (lf 87970460188686) (lf 8389402717) (lf 8389402717)) (node (lf 8523849851) (lf 140753059315816) (lf 8523849851) (lf 8523849851))) (node (node (lf 1269909) (lf 918844288233209928) (lf 1269909) (lf 1269909)) (node (lf 1630403) (lf 9298059833138968330294) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 1044931881311469616) (lf 6778560549) (lf 6778560549)) (lf 3187075)) (node (node (lf 22542605918217) (lf 954863182198259736) (lf 22542605918217) (lf 22542605918217)) (node (lf 12249124504285601153092) (lf 1004399484933111844) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 62129722712141) (lf 936856485638996004) (lf 62129722712141) (lf 62129722712141)) (lf 3375425))) (node (node (node (lf 1613957) (lf 3383707) (lf 1613957) (lf 1613957)) (node (lf 130853293572238) (lf 109962437656616) (lf 130853293572238) (lf 130853293572238)) (node (lf 1827015) (lf 8560036922513145774088) (lf 1827015) (lf 1827015)) (node (lf 9224480056519836713138) (lf 1062963873617641528) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 18254004238) (lf 109964250415176) (lf 18254004238) (lf 18254004238)) (node (lf 11585104751533025017882) (lf 105565330604086) (lf 11585104751533025017882) (lf 11585104751533025017882)) (node (lf 1040479) (lf 1153055654555844622) (lf 1040479) (lf 1040479)) (lf 14020088513050675216444)) (node (node (lf 88521357582479) (lf 1144030866671910996) (lf 88521357582479) (lf 88521357582479)) (node (lf 8412670172895966150788) (lf 9371873836529263165504) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449927719) (lf 103364830937148) (lf 7449927719) (lf 7449927719)) (lf 3522833)) (node (node (lf 57727649128457) (lf 1008919572671741976) (lf 57727649128457) (lf 57727649128457)) (node (lf 8707854109071898132676) (lf 140752455073840) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127590573) (lf 8707709970787567370278) (lf 139104127590573) (lf 139104127590573)) (lf 3342667))) (node (node (node (lf 11208417415) (lf 105564055535640) (lf 11208417415) (lf 11208417415)) (node (lf 1466419) (lf 9371810772940340330536) (lf 1466419) (lf 1466419)) (node (lf 1777877) (lf 6936804508817045258248) (lf 1777877) (lf 1777877)) (node (lf 8523800679) (lf 1062963873886076988) (lf 8523800679) (lf 8523800679))) (node (node (lf 1243039678253408260) (lf 13691543628) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 4228309023) (lf 139650862661696) (lf 4228309023) (lf 4228309023)) (node (lf 9445746397716005191888) (lf 1062963871201722388) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 14093884496544902529118)) (node (node (lf 1400995) (lf 1134993975837704216) (lf 1400995) (lf 1400995)) (node (lf 128106595147973) (lf 9298240000213807661152) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282128667113555558440) (lf 1062977066146562152) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3227941)) (node (node (lf 101716168319113) (lf 9297915704756752678942) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912858317001) (lf 127557510496360) (lf 114912858317001) (lf 114912858317001)) (node (lf 140203907735787) (lf 1062942977796063274) (lf 140203907735787) (lf 140203907735787)) (lf 3440987)))) (node (node (node (node (lf 1106053) (lf 3195245) (lf 1106053) (lf 1106053)) (node (lf 130304007577771) (lf 139648580960286) (lf 130304007577771) (lf 130304007577771)) (node (lf 1744981) (lf 765699906710355976) (lf 1744981) (lf 1744981)) (node (lf 1657386792662138928) (lf 1153024870511509552) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 5033517067) (lf 918841536971112478) (lf 5033517067) (lf 5033517067)) (node (lf 135802102669479) (lf 13691617356) (lf 135802102669479) (lf 135802102669479)) (node (lf 2056415) (lf 1071971069651173384) (lf 2056415) (lf 2056415)) (node (lf 16443449529) (lf 140753326932030) (lf 16443449529) (lf 16443449529))) (node (node (lf 10330573028832560971784) (lf 1008913531129298998) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 141300197695665) (lf 131956428636256) (lf 141300197695665) (lf 141300197695665)) (node (lf 1597603) (lf 93469226287146) (lf 1597603) (lf 1597603)) (lf 141304358904033)) (node (node (lf 88859811120682653817520134) (lf 12214255640) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8560262142083443753096) (lf 116010289201200) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7181262891) (lf 8560081973902582349860) (lf 7181262891) (lf 7181262891)) (lf 3195187))) (node (node (node (lf 1409359877) (lf 3252619) (lf 1409359877) (lf 1409359877)) (node (lf 11879637135) (lf 9371864810638310735902) (lf 11879637135) (lf 11879637135)) (node (lf 778263) (lf 6936714436824497684488) (lf 778263) (lf 778263)) (node (lf 141303419117745) (lf 1153055656837546032) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 9961593097067773902854) (lf 927833893154439208) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 106115288719529) (lf 1144024268058640456) (lf 106115288719529) (lf 106115288719529)) (node (lf 15101305045) (lf 140748226936846) (lf 15101305045) (lf 15101305045)) (node (lf 17114833147) (lf 140753461969006) (lf 17114833147) (lf 17114833147))) (node (node (lf 1548449) (lf 1135017070347386952) (lf 1548449) (lf 1548449)) (node (lf 97926681079912863791333380) (lf 9298077847537477845046) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241445) (lf 140749300826160) (lf 15638241445) (lf 15638241445)) (lf 3285391)) (node (node (lf 57727649128487) (lf 900825483422728216) (lf 57727649128487) (lf 57727649128487)) (node (lf 1495254456089550916) (lf 140751649685542) (lf 1495254456089550916) (lf 1495254456089550916)) (node (lf 68726792429645) (lf 1153049058962374692) (lf 68726792429645) (lf 68726792429645)) (lf 3506497))) (node (node (node (lf 1105927) (lf 3506559) (lf 1105927) (lf 1105927)) (node (lf 7583703081) (lf 123156577386536) (lf 7583703081) (lf 7583703081)) (node (lf 1630359) (lf 6789167505832317108232) (lf 1630359) (lf 1630359)) (node (lf 13724936101522781798484) (lf 1153051259327840312) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1543675923) (lf 123158389948512) (lf 1543675923) (lf 1543675923)) (node (lf 173731159212093) (lf 116560447045686) (lf 173731159212093) (lf 173731159212093)) (node (lf 2089183) (lf 140748226986004) (lf 2089183) (lf 2089183)) (lf 141304224768237)) (node (node (lf 999887088878010510) (lf 1144037463741677664) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 15503794375) (lf 9371954901322555981888) (lf 15503794375) (lf 15503794375)) (node (lf 16577798375) (lf 1071960076145508412) (lf 16577798375) (lf 16577798375)) (lf 3408153)) (node (node (lf 101716168335525) (lf 1135030259721961496) (lf 101716168335525) (lf 101716168335525)) (node (lf 12322920488879339945998) (lf 1062972120223285308) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8855504637150434525356) (lf 1153029267886997542) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3490125))) (node (node (node (lf 40133852209157) (lf 123158389325848) (lf 40133852209157) (lf 40133852209157)) (node (lf 1089971177395601554) (lf 9298059825442386935848) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 761931) (lf 8560117987306438590472) (lf 761931) (lf 761931)) (node (lf 2023655) (lf 8781695117560772362300) (lf 2023655) (lf 2023655))) (node (node (lf 1237015) (lf 14228414548) (lf 1237015) (lf 1237015)) (node (lf 1581121) (lf 131954818023496) (lf 1581121) (lf 1581121)) (node (lf 876645) (lf 747687708834709540) (lf 876645) (lf 876645)) (lf 115457101795695841518534718)) (node (node (lf 1315106069458231330) (lf 900812289282998296) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 128106595147913) (lf 1004392885984198664) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789404841) (lf 140753327358060) (lf 132506789404841) (lf 132506789404841)) (lf 3162407)) (node (node (lf 128105521225897) (lf 900814494077878302) (lf 128105521225897) (lf 128105521225897)) (node (lf 132505178595529) (lf 1062977069569114216) (lf 132505178595529) (lf 132505178595529)) (node (lf 140203907735759) (lf 1044949474168602666) (lf 140203907735759) (lf 140203907735759)) (lf 3408225)))) (node (node (node (node (lf 1597573) (lf 3162479) (lf 1597573) (lf 1597573)) (node (lf 15906218155) (lf 9297978755151535980574) (lf 15906218155) (lf 15906218155)) (node (lf 102762974726248130400632852) (lf 846764700003172360) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107217) (lf 1071953475719905328) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1663115) (lf 1080953531370700830) (lf 1663115) (lf 1663115)) (node (lf 1107986675685277862) (lf 16107536496) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1728667) (lf 1153049057083326472) (lf 1728667) (lf 1728667)) (node (lf 15638143161) (lf 9003056050843736145988) (lf 15638143161) (lf 15638143161))) (node (node (lf 1302683) (lf 900827140743299136) (lf 1302683) (lf 1302683)) (node (lf 1153027620096901296) (lf 139654083887216) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7852597349) (lf 1071950180540858410) (lf 7852597349) (lf 7852597349)) (lf 17249050817)) (node (node (lf 15503532199) (lf 13825064984) (lf 15503532199) (lf 15503532199)) (node (lf 99740291179273090748661770) (lf 14161674400) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726059) (lf 1153022670682914852) (lf 15906726059) (lf 15906726059)) (lf 3506487))) (node (node (node (lf 4630683653) (lf 3375485) (lf 4630683653) (lf 4630683653)) (node (lf 16040419495) (lf 9298167906335885885470) (lf 16040419495) (lf 16040419495)) (node (lf 103367511432038938879508502) (lf 8781388844198808289288) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 9445818464106941382832) (lf 140749434241074) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10671480967) (lf 1144006675268616232) (lf 10671480967) (lf 10671480967)) (node (lf 105565532897448) (lf 1080980470345105492) (lf 105565532897448) (lf 105565532897448)) (node (lf 14832804045) (lf 8707709957593427836942) (lf 14832804045) (lf 14832804045)) (node (lf 17114816747) (lf 1153055660595642472) (lf 17114816747) (lf 17114816747))) (node (node (lf 1810581) (lf 1080976073842098252) (lf 1810581) (lf 1810581)) (node (lf 125908377215173) (lf 9298113876334496874550) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443547845) (lf 846777895753318456) (lf 16443547845) (lf 16443547845)) (lf 3547567)) (node (node (lf 31339370061861) (lf 1135012667535654936) (lf 31339370061861) (lf 31339370061861)) (node (lf 15906480331) (lf 114361021128752) (lf 15906480331) (lf 15906480331)) (node (lf 139104396091627) (lf 8560054953404329705510) (lf 139104396091627) (lf 139104396091627)) (lf 3195205))) (node (node (node (lf 4765048839) (lf 89620801110040) (lf 4765048839) (lf 4765048839)) (node (lf 12953460909) (lf 7084369471799921393704) (lf 12953460909) (lf 12953460909)) (node (lf 6510288981) (lf 6789194527430081380360) (lf 6510288981) (lf 6510288981)) (node (lf 139104664576213) (lf 1062952873400713276) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12013723795) (lf 12214255651) (lf 12013723795) (lf 12013723795)) (node (lf 16980091053) (lf 139650191573046) (lf 16980091053) (lf 16980091053)) (node (lf 1585320401457348696) (lf 936845489448812564) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 141304224653501)) (node (node (lf 15101075617) (lf 756691601501437976) (lf 15101075617) (lf 15101075617)) (node (lf 8486430125394151096454) (lf 9298086864632337252424) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577781927) (lf 129753110380606) (lf 16577781927) (lf 16577781927)) (lf 3359007)) (node (node (lf 97318121824393) (lf 92369580261406) (lf 97318121824393) (lf 97318121824393)) (node (lf 114912858300559) (lf 140752455172156) (lf 114912858300559) (lf 114912858300559)) (node (lf 69826572574827) (lf 936845490925207594) (lf 69826572574827) (lf 69826572574827)) (lf 3457359))) (node (node (node (lf 40134926082057) (lf 756694358199435294) (lf 40134926082057) (lf 40134926082057)) (node (lf 34638441930803) (lf 9298077839840896450600) (lf 34638441930803) (lf 34638441930803)) (node (lf 1007699) (lf 1153022668803866632) (lf 1007699) (lf 1007699)) (node (lf 17114783975) (lf 1153051259596275772) (lf 17114783975) (lf 17114783975))) (node (node (lf 3691241495) (lf 16107462768) (lf 3691241495) (lf 3691241495)) (node (lf 35738222010417) (lf 123158993305676) (lf 35738222010417) (lf 35738222010417)) (node (lf 1892581) (lf 1044925284241702948) (lf 1892581) (lf 1892581)) (lf 9445881521099734106334)) (node (node (lf 95119098552453) (lf 1134999473395925016) (lf 95119098552453) (lf 95119098552453)) (node (lf 128107668906181) (lf 950360685572194312) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789388457) (lf 6494001601647080685604) (lf 132506789388457) (lf 132506789388457)) (lf 3326247)) (node (node (lf 8560118009301034123428) (lf 1080958479173025822) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 132506252353741) (lf 1071986467847127148) (lf 132506252353741) (lf 132506252353741)) (node (lf 16040943823) (lf 1153049059365027882) (lf 16040943823) (lf 16040943823)) (lf 3514795)))) (node (node (node (node (lf 1597575) (lf 3375473) (lf 1597575) (lf 1597575)) (node (lf 15906250925) (lf 8265006123018195828766) (lf 15906250925) (lf 15906250925)) (node (lf 9003002018649834406036) (lf 1044923083607834632) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141303419363537) (lf 1044949474571255856) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1679499) (lf 1144021518340046878) (lf 1679499) (lf 1679499)) (node (lf 1107986125593821334) (lf 918834391085056054) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9224371956932425629850) (lf 1153002877996924942) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1108019664322756792) (lf 1153055658179723332) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 10671579275) (lf 1008913531800387648) (lf 10671579275) (lf 10671579275)) (node (lf 1597507) (lf 8265006136212335362102) (lf 1597507) (lf 1597507)) (node (lf 7315693637) (lf 846773497706807344) (lf 7315693637) (lf 7315693637)) (lf 17248952513)) (node (node (lf 8486322021408760414342) (lf 16912449560) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8634004080183119200394) (lf 17181597856) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846250155) (lf 1153024869706203172) (lf 16846250155) (lf 16846250155)) (lf 3391803))) (node (node (node (lf 11074084997) (lf 3473789) (lf 11074084997) (lf 11074084997)) (node (lf 130853696258214) (lf 11544100904) (lf 130853696258214) (lf 130853696258214)) (node (lf 1777815) (lf 6789149491433807593480) (lf 1777815) (lf 1777815)) (node (lf 16846332147) (lf 8707709980683172020280) (lf 16846332147) (lf 16846332147))) (node (node (lf 927828394254614662) (lf 1409091) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 4094058539) (lf 1135030262943416416) (lf 4094058539) (lf 4094058539)) (node (lf 1810637) (lf 936856484162600974) (lf 1810637) (lf 1810637)) (lf 68727329366077)) (node (node (lf 10551960982613777399830) (lf 1008922877850550356) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8412670172896167502018) (lf 9371864829330008408128) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892455) (lf 1044936279357980728) (lf 1892455) (lf 1892455)) (lf 3408145)) (node (node (lf 57728185999397) (lf 1144024264971190296) (lf 57728185999397) (lf 57728185999397)) (node (lf 130306960629957) (lf 1044957720908464176) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104396091621) (lf 1153018272770555942) (lf 139104396091621) (lf 139104396091621)) (lf 3342661))) (node (node (node (lf 13355786375) (lf 13087637528) (lf 13355786375) (lf 13355786375)) (node (lf 16174817457) (lf 7600923341861002149928) (lf 16174817457) (lf 16174817457)) (node (lf 6510288921) (lf 1153018270757289992) (lf 6510288921) (lf 6510288921)) (node (lf 139104664461525) (lf 8707746011679214305340) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 46730922074131) (lf 12886237248) (lf 46730922074131) (lf 46730922074131)) (node (lf 8523358271) (lf 116561118134336) (lf 8523358271) (lf 8523358271)) (node (lf 141302345474257) (lf 1153024868632461332) (lf 141302345474257) (lf 141302345474257)) (lf 9445872513899808129212)) (node (node (lf 352291) (lf 864777994168942616) (lf 352291) (lf 352291)) (node (lf 12101460469257547055112) (lf 9372026965513663807564) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 62129454227529) (lf 127557308776552) (lf 62129454227529) (lf 62129454227529)) (lf 3490079)) (node (node (lf 128104447402121) (lf 7527028273677414498334) (lf 128104447402121) (lf 128104447402121)) (node (lf 8191291231262545068174) (lf 130856044576830) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13503584177088541573222) (lf 936849888971784234) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 3424599))) (node (node (node (lf 92368171745412) (lf 10603749406) (lf 92368171745412) (lf 92368171745412)) (node (lf 34638307680295) (lf 8855392010868080934952) (lf 34638307680295) (lf 34638307680295)) (node (lf 1007643) (lf 1153024867827154952) (lf 1007643) (lf 1007643)) (node (lf 16577896633) (lf 127557308317758) (lf 16577896633) (lf 16577896633))) (node (node (lf 12282224791) (lf 17046986878) (lf 12282224791) (lf 12282224791)) (node (lf 1441187619047669808) (lf 123159127523406) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1876131) (lf 828753601639153702) (lf 1876131) (lf 1876131)) (lf 1148555360443678942)) (node (node (lf 1026915284316102818) (lf 109962706092056) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 119311039013001) (lf 1044957718224109576) (lf 119311039013001) (lf 119311039013001)) (node (lf 16175145129) (lf 8560036937906308562980) (lf 16175145129) (lf 16175145129)) (lf 3244331)) (node (node (lf 1400875) (lf 105563719991326) (lf 1400875) (lf 1400875)) (node (lf 1080987069898670284) (lf 140753462091886) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 9372026984762366017742) (lf 936849889374437424) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3309923))))))
set_option maxRecDepth 524288 in
private def p28238 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30cc0168039006a321c604832508323cfa10ac15b0a4a05ba0b9cc4518b605cc3bd876f000230cc0ad82751e1a06242788547000a01546478c01040208e4628417382d209ac6228c5b02d20004619815b0042004c01480cd01b2035c06a8c09006a3c8413684fb0a0e18ec32286430c82324429281730ece1da4417881b10221d2c4168f47040e0efc63c8215191a03940008c330a4a2dec5be840f0822321c1a2834706ce0e8464586090b650efe0008c330a4a0efc64686bf0c9e16d21dfc001186600d45bd8b7d01ca103c2088c87077e0d1a7a3cc511ebe150c4038c8a9e430004619876f188a056c278818b031a015460085870002035c06c802102d22df413686450c863c846468f4703f23d0c6288c8105760b6c1738c79148a275c182814a9e8f161c5be8f4318a2320415d82db05ce0ba463c8f47060e0c1437c814b141d3d1e57386930df13d0e10b82069e43162c2c48c510472323a786c0011866056c13a8287188a068c0c54ef9803609aa403c69319251a8e23284528d37056c28d817483c301a40cf418580963be2000cf4f18a23d64110800082fb1a6c21e86a2800305f40c281cf18da000462d8c8105ea078463c8f531515002e100800b09e91c9e417880683c33d3c7ab8c50830b000462d8f4718f23d0c0be81a11e9e31446228001030a07a4645854303c23d7c393878718b6094c3048c8d044605f40c28f6115160abc78641e19e9e31440b1858b191a14d40f08f4f1e4231427b0cf6118c13d8e09a8c089ec33d3c62882c319011d2629787489ebf057c3b7877b031a3d7600282009eb70bdc1294185830a3d3c62882211eb331e47abc2bb19010616022800102fa058c0fd852f03093d563bf872d1e153d4e60e830b19253d46392800c9e9f08440b18f4f0a5e07827a7c2111e9e31b40be800118b6322c0fd82371902323c17a860715162a5c38f86369e9f08447a7859d02c602541034f4f82fa07a4645800118b6323c303816304222a5c31985350b2e061400882069e9b20bc3d14f4b82ba09e40c581890a8e0154647823918013d2630385629e8f04bc60e4f45864a3cfe1e183468eab0c84291841106650efe1df83b3093d05f6022817c8e6f0434371c7370ea9193e32783a11e7d060e0b1852f030505f60be8c791e6e32440008c5b02c6060c29785351916323435f86e30c721c4c38f8f4315c91b8e79b8c9102fa31e464686bf0002316c3048b151e8a1c5c36dc6db09121b8a7a2c17d18f2000462d8ae31e870bcc6404f4182c6060a79fc40f08220d1c6434f3d80ca114a79dc325068d1eee3dd881b10591cbe3dd872f105a19320bec163008a08840be4f39906a1e220bfc16302fd3cde29c8f3582c601140c14f0d82c63c3240ac0d51e311cd639a88149e6720cc3b74f3182c6013429d81828ee720342d946158c2a324a396c72d0ee5200627a873510013cbe2e68f2b8b26165424f4f298ede20cc3c34f278d16324a790c58b04463232000c001039a08640b1804502f91ed61148c508f231cbc3c8478d82c606123a4c16303c100060008c910e5308640b1853903c301140c2418f8f1a20cc3cc4001988a000410c81e118da09e46404007864a013429d8342800331140ae8f2118123c9c0d081e51916145c2a18001081e10446438325009a14ec1a283590ace3ca44014001988a3c9c0f28c8b0a86145c0d086491e4230245bd87b5190e0c94026853b0002159c1ac8345068612dc233841e8003057440188050e4e1ca43b78749031e000400347b59e4e079464585430a2e06840ae8f21181200dc3da86010ac6200c40287270e521dbc3a4818f000f001c07247b59e42302401b8f2703ca322c2a182190342057479483210a2e1ed4401882b0666158c32883a10b5a1aec7984f279e42302410c81e118da3c5464383210a4600dc2088f271916150c0d98f2b0ca21aec797876f0e4e1ed440183330ac60e8430085ad1e6317446464f2f98da06cc2a18f2d82ba062a795c1b30a8605744158f298e4e1dbc0c54f2784323c960b1852f02fd3c8e419877a9e4304ac60e4f1f8ce20a6c21f869e9e3b119478dc4bb083d1ee641787b89e33190413841e1808a078478bc16302f93c560b1804d0a760602789c8111e2320bc3b34f0f8a4200d40ba4f0d84d609b400984fb0309174e257846309d117462e884f90ba53c2e0af805503193c2639e8f07908e1d5a782c4370eb620c43ef4f0380a6150c0c64f018996101c23184529dff06bc0d18c349dfb132c235871d09d50d9e1bb836708a53bee77b85fe871f3b540a8811f823e00aa0c7c543031d0e261c7843b07113be619284190a6e0d1a77bc59b0b32127a77ac39b093e16641f2411b8232046c01547db8fde15ae41d87da8ad315ac27685689de720ec3f74ef187260ea2777c39d07c93bb626784530de2127a217c435085e1ba2775c4cd069a0e641f383de9dd30d341f14ee7869a132c1f683de9dcb132c1f984b109cd3b8e1cc83c69dc330f462b81b318b93b7e0868edd8eae211c3a64edb8dd23b663af87f7109d3b5e2a0858d0bc13b5607c811d02a13b4e2dd85c70a213b46261845709461362767c11702953b3607b813e9d9712941d44ec9991e32343028c5a9d8f130c22f84dc9d8b1294761c4c309ab117c26a40938126025c24f4ec181aa09ba75fc15b02e1) (ReplayFast.packedGroup 6 0xd1e1a388449ed3133c7674ee79dce1d5a645c6b70d6a14423afc75f19160bf27b3c407083d3d9619a841a9ec703dc3bd4f61894e3d7e26187ed09b53d7669c82f71a413d66203841a9eaf1fdc3fa4613897a164430980029ea703541354edd9dba042a7a7c0f10ef5021e26785f10df90216042800f010d3d3625986dc8dab15d436a4f4b8baa183a7a3c42709b13d0e2ae8f3f85421a8279cc6550cba3c9e2fa85f90a213c86039835e9e3317c437b4ef38e1219b426786530cb21abc7794f0d8d560b343634ef989821b7a779c6f70bce17ac2884753898e1d4a773c8470fd93b2626880ff02951d4e26c87ed108e1d5c42287528613131c1844c919da20bec647c7f519171fdc3d74c8788da15f4350476f899611ac3b74c618d4e3b446008c518fda311642388449867131c33482e30dd1302618d868b06293006263866905da1ba23b7c1570edd2df63748b7b908a20e642387a705f51d9e17284c90613129c18487671072109441d87ef09b1290633482e30ecd15662658558905b132c25a84ea8fb70d341c647b58dae1b1a3c7c83b10711dee26482dd022a04fa3b7c4b50e4213aa20bc40508ae105c3ed8ed08ecf131c35383090dd220e441d88488ea704fc21a86e88ab311ac2ac46d79de620e236ac66d099e15b428886b70bce1bda31ac4070cba3bdc28845d38ca6196428845878fee1d7a2acc4b30e2a13aa1dfc757068f211c3d343098d4e1b1a183c4cb0ba5084e233869c82e300e40b8420b88ca12ec20e41e1896e0cd420e4191873a3b9a0c5c5590aae114a0bac6790df105be0b2855903c10366283850b01b209c2005c7f70ea5000e29485ce800332040058c61058631440b7823702ce0ae463c800318b6000461986d7042605d46468ec90b0e14840c587650ece20d44178789102216c435d819104a60bbc16c419198b6000461981670dae3b2410981b718da2a5c16c83070c69062e0008c331902002c63082c318a2059c36b8c8d057231e40ad8b7a82df32040058c61058631440018c5b000230cc0ad8c4504fe068c0c88c010472323c2a3816f031506460018c5b000230cc62281a300163184640827f02b601540b7818882eb059c04a882c800732040058c61000230cc0ad81751922149431e82c318a208ac114822d18023114647805504fe151c0c8876f0ee220cc41a87630f1e000c13441759902002c63082c318a2324c15c8c790daa0c2410582d88007000c0ba416f877e1dba005cc810f6a31141a3876310661dec3b7800b18da0004619816f18b606dc0ad82791e96062c0c48c5109e23d723dacc8102de316c0058c6d05ea000461981b7068e1d9441a878904a61ed46288c1d1eae04bc63c47b582de05a411b8ec90daf165c04a8f42868f002c6368001186605bc62d81b7068d13ce7a68766878b11b42294293855225ea0b6c1690c860a4c0b6819e82df05bc60e8313192505be0b78c7919020aec62883c503420d1c3b188330ede13ca1e2c00b18da0f141788001186629040d282bb0f6a31120b7c3c502de323464983090dae0b620b7c16f000230cc0058c6d02b60694622822f180208a4628858b011608043bf882f0ece2dee7878f6282df000461985211902002c636815b02de1d8c419876f0ef613cc628858b16f609e4622822f0f7a30025bdc0011866056c100800501160624600822f188913ce00584f318d90f161e2820d18a120560b488148efb16343de44ef80aa056c277818d09da13c40b783b70f7913be0ad876f0ee220cc41a87630efa05bc27787bc878b320410e83c4900f018422947bd81160802392c6710c7711b42c1869e89e700046198229188a32040d28f4a878b0aec63c43b79e461d8a1dac7eb0f790d9e7998762861f056c0ba40cd876e0f1424f4013869e0e32005c00b00260c3c649401389e60a1c622828b051209d40b480011866056c5bd8b7d002609c478c84fb0a1a19146488525019a05d40b7802d007200d40d48c871812322c1b38137024e0d0c1da849e819b0004619815b0ec620cc3b788070c75004e2798287188a0a2c1448275002600a406680d518121c947938c908e4b0004619803502b614940ba87630ed220cc40d876f0e9603942078411190e1c94296863a8e4b0004619815b16f62df41a283670c77322c2a181a9031513ce0058169000230cc0ad826d04d613ec28686410026033406a8c911812149401a81750eca1da441a881b100a1d2c072840f0822321c15b8345034207bc0ea83591916311420cc5430acd09ce17589fe80d30c8420883308017316c0008c330016068c62281a1050e05a40dd8c8b0aa2067c033806900362dec5be826f0c861a5c229417382b605ba0b6c01b04e5002e0b9828702d205b477c800a82db05cc14381690a0609b2005c173050e05a40008c3302b62df40cf81dd1916146c20c8c511eae31e4136826b0c76033406c80d701aa302401a816d0ec620cc392877b0ff6002c647823b19020544600808b040213cc006864f0156324c18389fe8c9f0b7416d89fc801716342a0800a8833322c62d817308320a1c11b8c8f1902181c786864f18f13c360b4826d0a0e20b610982068c9f0d1c17987651e72094a20cc28702d20084135417382e60efe4198763068f0004619815b042a32441a38c8d0a4205ba1a3c0011866056c0b685310002)) (q (ReplayFast.packedGroup 6 0x3afa80dc0f901b5406635786fa8fcb1cc43f250178a5a0d0a80ac1930539404e0c981faa00304343a89000a0231abc37c50018fe213727fdcf071feb1fb426e4f6d87260f2a7a8c04b06853c3e0c982949e0717641e54eff8ce21a7a77ac34d0709211e1538ffa907719243614835807a010420e4833820220c602f8452867b0cf47ac482f895e139a412c0fb005520761d383cb0fa21f2240dc6bb1fe918d632a8634902f1314800441b880e106a407c4c31ed91fd626187f4871f13441c746d58e121b5220bc4a3082d202e2668ef482e3149c0b847bd82ba1ef23ffc1ad1dfd1ff60da8f028fef056c7874141899205020c4c15d0311137626184dc84d30584134418d82ba0632100c15f04010cbe190832e86630c84198433386420cca1e6c4c50799136e26184da8dd3131c37441458992051209ec4c90279050e26481428dd7131c37546e7898e1b9a377c4c70ddd0f4e26283d287a313141e843cb898a0f2a1e7c4c5079d1f863fb87e08e671fdc39947458fee1d123e2c7f70f891cae417872a8f3720bc3cd47e3906a1f8a3dbc8350f6d1d9641a87648fbf20d44074743904a1d0a21bc831086d1de641887788f8f20ec3e347cb90761f2a3d2c8470fbd1e76423879c872f1e941cb47fb8f4a20723f5c7a510151efe3d287be8e771fac39d47398fd61ce23a5c81b0e9513d641984f48fd320cc7a847e79066205a27ac7fb09e91f963ff84f48fc71ff427a44818fce12023f0c7e909011f7e3f184808f8f1f9424044378fbe10da399c7e1086d0e5e3e38396801b1ccc006472b8e5600327d5c6ad022a3eaa26bc4c309ad403e07b813f899204fa7d9c64101ae0a241374f6588ca12dc7b246ed898e1bb27c8c4b91f653ba61f78ee89ed3054c7b44f5382d23d4a105c4070415155e2678f9082db155c0b64755806e1d523bec15f0ef91c9615987249ddf1334777433f864a0cfa1a2c3250689191e205864681b7103406d418182c606020cfc165033d13ae26584ea89d3132c27444e78996139a210c40708411076203841c873f0ca41cf4341864a0d021a1c32506850f7e26683de86af0c9c1ab420782ce081a1f0c4cd07c10f7626683dc87c713341f143e5899a0f9237fc4cf0dfd1bde26786f68df7133c37d427182d209c2137c16904dd09ae0b4826a84db05a41364ec182d23b020a7c4d1029d3b3e2688ece829313440a4414b89a2052a0a6c4d102991be626786f88dfb133c37e4fed88d23fb2806c1531f1d3ec63578fb09dcb11a47724ed589a23b52805c04100fd402608b900781fe05462688150a00b119c32d869ca0070cb41af5001827a11f41e64fff8b5a35ba7fec01b01d93fee07984d588be130c0868f7509a91cde22f8ed10e6e1fe27fcc03b00fd3ece203865f1f6516de2db86729fef13341a684529feb1b9435387230d8e15f4324869e9fe71e7c3ac4ff186de114a7f7c0ff05313fb626584b107e613a27f5c24f0c1d1f3e3fb87ce9eff132c7bf4fe98a5e161226cc4c309b13f9e26480f1027d3f963a8810c9fc70d1c17f4fe18f4e0bf27efc6b30d6214427eec48b093a1b823e1c8310f853f6e7ba81069fb314442e9866b0d313f5e2128b7c9f7f12cc7df4ee98be63ba278cc7030d5e3c62422c847098e21143744f19899e3c627eac7130d5e3ee62678fb89fa71ab426382e90cd21ba23a9c7531fa3109c2128eda9f9f1034229417589a205d2774c4d1017a3ba220ac4050829106e20d8f65066e173a7d1c4c91f453f362c886729f970d2c1b0441f88ce107a309c6130db53f2632d8a929f8f19b434e4fc5865a0d72398c00d0fd61cc27bcc4c91ef13f0e078810a9f83068c68e4ecd89920bb476647b3839230e23a3c7b30e8d312e3a88740986f325461b81a918951f4642387d0821f01c403a897e820f043c21381069f7f1c6441c4fbd8ea21eaa20fc407083d3d962038f6483c3101c0f04fbb8ff21ec41804fb98be21bea411c82510453ede21f84510d393ed6337856d0d313ece19b841a9f63133c380866d0df1107e32d841e9f5f1e9c17f4ee19b7a072477043bf85ba03c417d83bf0ef53eb63c787a89f570bac76dc4c71db52df62638b7c8e371c6c12f83169f53029c0624f938986129c3538f92852f17646a74295852a114414b4edb9db604fa7cbc4cf0e0e3e5a7d3c2cd05f53e962d68d569f4704fc7d0c3bf05fd3e7e1a382fc9f3b180c3614f1d880e3c723cfc83b0f3d104e202832d08253d8e01d80a48fbb17d43394677908e1f7421b46738ce619dc288475785c21d5c7b14c8f991e0bfa78dc4071e353e6e23f8c009073132c1fc846909cd1d5e3ab82cd10711ec63d987b09f3321343ebc8250fad3e5e35786f89f2b01cc0864f6f89920bb47b74f938dd2314426c4f918e0a12cc2754f8b899605547c54f8f822e3b227c6c07300013e2e07f8ece9f1302c40154f87882204227c2c6b10db93e0e338869c9f031a9c6004f7f89620fdc2734f7d886604227bdc07302113dbe3538f6f1d99135e22e84d6883f12e420f4f47908e211461947f58f4e1ebc42387f70eae1fd47a3813e9ef3135407887f9027e1d863d9876085070a0c3cac8310f293dde0858f758fe21d4641887509ee719bc33585109ee312d47b34f6f9db230027b6c7a70f5e211c3fb87570fea04fc23984d89ed70b8c5bdcb7b1865) (ReplayFast.packedGroup 6 0x1e6e423874c86173b9c768400d9516055c00642ab862e096c042400d952a25ec0068a8b05aa0c2c3cd90c10e2e0ac41558aad00e613743fc874711890aae545830b001a1e6c158871705aa09d435d8ed10ff21d1c5468073062e096c0428c7718fe0aac167479ba1821e6c42e885f130a25f4251815309b225643f68f07188a2b04766898c8f37054c7d8879a801b003454a48cb88223e7240bc2cb0d8d00364bd8a8b001a205c54982b11da21fe43a3843f087a0a740c990d9147d205e5458153102e27cc55188c9a11a3b1a423cf072125205e545830b001a10f476887ed188a205c42390d11fa627ea423ced10fda3c1c6228a8b0616003421e8817108e233c553484795160c2c006843d102e2a246308a9a902f3b443f687d11e0e054c3868847102e27aa462c3170492032a40bc0f1102e424c55088c38bfa1bf2423c9ef21262a723d1c54d191516962288150801b0c2c860800d12f50c4e42f885d0e1a19b4849897d05621be437e831306c71a8435b86b50a9a14ac288400d908e1e8c5498a8b02a627ac76887ef0fe21d443e1878f0f961fb478384a309862a2c1588671210203c43e88f07080a2abc56288d311a201cc40b81150d5604241b1813d0f4a1b0c07080df21a602a405585a500191e8e4648a8a8f3727ac76387ed1e0e03c44658f07022a40ba155c7a30f360aaa1b1c649205a0d8a423ca8b1186211a155d0d90555230e33c870d05621a8434e86f90a561ad433048479516054c76387ed1e0e211c4f990931545211e336870d0946211c34e86a113d614ac336870d01e2045409f82e70df21bf446188c50bf2322a850ced1211b0b9c08a87ed1e0e403a185c46d0615233e7668ac486170c2c54a47978f2e1e542c3870790963b32185ca8b06161c1c4674f97832628fa467c8cf12f52afe08a82eb0d5a1d4a467ca8b1d8e1fb47838153119d27d60c981f6919f2a6c84089ea919b054c4f548cba1022aa2464cec702a62a243f68c451e0e2a6c76689ea8e0f27d438388cf119a2b02383c70711962324560470785aa1abc38384c10dbe168c76887f310462afa560caa505aa1abc38384c10dbe14c47cb8fcd0df52afe84690a0954b1c1c35784c105aa1b724fad0c1061a0c447d890d71582054c4fa8aa505da38641278abe954b0ac455250d78542435c4c28abb02a63b1c4f987ed0fe203c47838c450ea20434766807115460abc51f50d792f60ac4863c4a3108f0a844238abf856a28fa185c30b1525262e0388a3e86271c347e3430b95322a2c4c5897b152a2a2c76887ed0fde1fcc783882302a627ac55f8a89218e1924338869d06160c4c86b50c781e212ac08a813d014e02b486e8a911dd62a3a55fc4ab157e318451f8a9b0b06431a86ec7cb0f1e434a86dc0ff02a208ec14e50d9849e01c406550d78ce21924392869f147e423412780710d7e31641c08e06a1ab160c35050d38b5a41ba423c07109aa211c07890d182a627b24fdc15313f5433e056813ca19b096c18b5081822a4202863c66d0e1a1a82860d0c1130a117c55a50c188b6115c4c3498b856a28fc15882a12182262c25582a102a6431c4be89ed154a432e03890c981e21352863c4ab157f431c4bd498b954e262c55f80f300e21cda863ca95218b01c442350c3865e0c3c3dfc7bf0ed943064c28ab915462ad485fc071094e211a85ece1d0822336285dc57f02f942e62998342a04703dc81150b7815a411a85ac7cf109d42ce35587a4a16319a421b884aa12f425c09e50af8a6e0cfa856c70b1f8d42ae7ab84d890871d1c42150a9869a0f72853c8410b7f3d5c26d45b78b7e16da852c3930f492e6e0238340971702b40a04b8997122e2c0d48b9a882b128c22b832d0829428e0a880b1816202dc01548178696205a771c3eb1dc51dce27a8772a14319b4350509f8e02406284ec0bd02a10e5e3349032801b0e5c006509b8af614427a5c0a701823d2c1f250998a763cea84bc43307994256195838aa1270b9c08a900ea1230f441e7843308fa04f2847c34d07fd42362ae85830c22093c51f508b8bf217d42e950898b22173a843c05d03ed421622683e4a1071f5c42686eca1030bac7f3507f808e0d0a83ec4c701e619a4399884f0dcd41ee1e58f990dcd41e641a81fca0ef03c4056810920eb1d443ea414b88a2052a839c3f9096a11a42745071869602b43ea87c306c13df63e1835e86c70d8c1b084111ef941be1d6847b0d8541b6219810ca0d719c4350506980820202833c4650cba0cdc7ac50658cf21bfa831c0a702a141862c1857b0685408e08a9022902f02b440b505f909603cc21b505d881e0cb48218e9aa0b71f5c3ae50598d4e1b9a82bc44d0d41415623e83a8a0a711ec373505188fe1ba27cdcf07188a3b367cd8ecca09f1c1435786790df120be231882ea09b00f404047d58eb61f5440b504185da4104600504b8e26107c32d812d0db54126219835e9f6b3ed47ef86dca08f0d2c1e650458ac61f8c402504380820d02412c101104941064278587028540fe235871d09cd40f6235871509cd40ee3f68f07027940e662884d8882b10542b590378fde136281ac0f9005540ce35386e8a06316b4306502f85ce04fa816c55d0d3d40ae29b8342a053029c813c34b07a1409623584b509d1408e35682e71db540861c983cca03f11f41e6501d8a36))) (q (q (ReplayFast.packedGroup 6 0x3a8470f86051d4506060f18180987b32546e881a71b591ffe61e8dbd0ffe35fc0dc8c46a35f19fc22951ad84ae0c5a8d5c11523530bac8d3c6e9234b10d409f51a380e213525c5c2eb171546861f58ac091e30c948a688f095830c941948ac0a33f1abc26783290812130408b849e9b7b30f462e8d8f034e36f20f2c1e51e494676233919b897610728ccc46708390c2e185813ea32f03fc14e509b92360cb448e4f45927a24c419689469deb1c2437d4bada29e17342c986f697530fbc77a4ba3895e1072365c573213516662a685990a210d8e235870b0cda42b437e83630df11b1636284710d952dfe238847f1ef12dc63b088510dd517b602385331e8917a62f685e90a211ff603680ca82bb05743fe4b6f96e22e8c5d481b516dd2dc65d68b7103522dfa5d6c1a703822eb25dfc05d00fd2dd65df8b74a32b443c2b15193894a2afa8c0d1811d7d46467dd8ed0a31f132c2688158a31b04547f3518b8afe1c8a8c2c1df2309460639c876a977f2efc5bf81b917512efe0dd9180974f0e040414b75974e2dd40e08bbea3130b9c51251878efa1dfc78887f6a30b154402e819ea307162c1005181838e2dba8bfc5890b65408e3349022a2fb181c129517b8d4e1d4a8bcc4a3157d45de1758a66a2eb014c8b15173811608028b8c3bd220145be2c68200a2db0ef41fd51578112455a888c51b0c0e15048888172a2d7181c8b4c5410ac9459e02a9162a2cb01540c651638a8e06328b0c601229d16f62de8510a2bf024405f515d80aa150c0c6515b89b613742378423079945663f58776a2af016405f43b7876e08028aac1bb0382315a8a9c0311d7d45461ba800689db13b427885b2a29f16442e6514d88ce12e432d8f58868b0dec29680410689452e29485310d31452622e9126a107117426e4ee7884610cc26c8ee7027d3c0e426884f0fae3d5c1e5842309b135b62ec8f030cd2420a2bdc57b0d3d35a6020852d06f60d0a695cd6d1a5618246b45147a28e36546bf81b11869451e8a381a5037a311a8a3cc6f034e37028a2c8230fe535de25c84bd1e75341629985370db530f661e81bb035e071c6134c3d9a0a07040d48c3c9a0b35dc6154c1f983e34140d38cf69df31abc77c4de9857e37a28a1c7470ff145061738e189a330b0c68c4d77836a35da89fc1e31e2d44f629a817ea27712bc23184eaa2730f3c89bc46f09b144d60a982d5063540b62c0902c8173129426c40b3817202cc0154caf818232ba899c3fb226318e41ed8630a25f05940b181f8a25b0124026841ca25712ec7ac49f393e61362894c4a7094a2be286ed0dd0fdd449e25384d888f711ec1e550b5872617641d690b50dcd449676986dea24709b432286430df144560608cb89f13441c88a8ecf022e053407580fd1f1144860cb855a873b3b541ce8151071e126c1aa83de873b113c07e83df073a00aa88fc3e307c2113c24d815083c311940f0511d8b2a0e7a88dc0db0055446602180470839047e883814f029a03f408f51178ce61bf288ac4bb1d9e441c08b843f01fa053420e8091008e00aa3c6c0450f191b1e35586c6a227322c3eec6f90fba1bea888c565221f1fac3b650378f9640da807c30b201d443628d8ebf06ce0632885c6691f253fce7f982c6a20b054c88251098f7e0cba80dc11d203544162609104a20f03e4767510585aa440e08b8138a2030f6c1ff50ff87260f3a87ec5c50dbd43ee24c86faa1f303cc07889fca06b03f481a4f0387260d2c781414b891612240a586f8a1ef16b435586c8a1eb02f40a650f382320e7c24f471b8e360512878c5d50df943be08c81388fc31f844204edd81ee3b748075077869641da876c207047243ae35b86fea1cf43a48738ad6a1d30ba41738a0e9ffb003c7fe50e785d627f2872c5c5044d438e1f78636a1c301cc26a507780e641da86fc47109b143763e583ac954714ac55150d982be05c2279c173059f13cc16745c38b86171405250d78cd22b0e56184d88f1b14d4111878c9eef3ddc76250d381e6042a868ca0d15aa0bb458c50cd9eea1362863c6431d81430602180eca05f11a427542838cd20a0c425502d869a0fbc1c64fcd85c203dc40782fa84170ce4075820a9f3b1cd42d94ee39e460802766c5c31dc53186158867111892b0e42287ec958312f42e183c695770abc8664ab98a623f3255bc78f0eb12ad60088080955f0ac47c14aa38a521b6a4fdc0bd07c926362d683ac930b160c201400d9516055c006485d8cf2021a38dd05b07a10c4e24384e6801b0034545831310ba0b5454b82b10e3521768608fb1152a054c42e898512b225f44fd898c90bb217454949fb9da227ce7cd87ec90bb054c4f589f310b927de02e8ff893e70b54863871a90bb2b0c42e9080930f010479d485f8652127a189ca8b02a64304006885f130a261c4c4895909460c4c55f898c91a701d406443138e3e128c336885d062611b44bf86fd09ae17542f787ed13061f441a580ad07a1217678387ed10b9217e545815313d6217c4698ab9156a2aec4f7c4a7157d234e42f8a9509462afc54d48d18fda3c1c84048cf8ff21d1c06448c58e3e321a42fca8b02a64304006866d0e1a1bf442f85f113ed217e336870d0dfa217c2f88ab690bf19b43868a9510ba03c437e87ed1e0e045409e80ad152e17bc548485d89461362423c5ef07b9) (ReplayFast.packedGroup 6 0x386a973c2a10531217e204885e8def189c37b52e58d56129c89386d70d914a161cc928507c94b8e849898ea5c301cc80052df9cd61afc75651f9816a47e296ec44d00d54b6e056909087cf0e641f390a8a5b343b411f52d780e6032289bc75d1e0e1f5c3f6913707994b5607889a0a5a3129426c87ed1e0e1f4496852d388e61362968c393212f02b484b52cf8256078289cc75d1e0e1f5c3f69138908f0e641f588469efb3df426b52cda3960a72965c6af20c94b260c385d504814b1e2ae860aa58b14cc79d52c385d60b9c59152c199f6068c68352bf80624af62908ebea57714840b952b980da07ea95bd179161106660cc806aa56b1fd417e52b38ff61dda815c41d20563d9a958c34b21061fb43e88f6ca55f42ac3d752ad80923c5a955cc2519f6069c68352a982d2059414f52a784664192952d1450c1d4a8e0d69174a5430bc417a8d1ea53f38f46a3529d9a0a3cea94dc4890df14a6629985311eb11e9635387a4a52f0b9c7bc480780ca201a7bcc4a71ef1479625391e4a52b0164015529381e203dc4d5482b85c203dc7d144f589ea20aa784cf0901912fde0c98bf6a4b7496c0a052918f620bf2947c25105f94a3608a8b8aa517149c187528981260e7a929c3a724a61b0a3afc75f027d4a1e0c9867905394a16220849ea497078404f924aa50712ac786528187d213a27becf7d0fe1492e105924b23a949fe3fd876ca4fb0f64229527b8bfa419293cc5f30c6142561a49094a4ef0934180527584960bfa939c34b23af02b41c991d6a4e3084490348178f1e205a937c4ad1e1929061668a409f43045416e8fa1028149b623483ed09cd475e8eb81428e1f19e438745a18b420e7a935c251060149a60568393095a132408a82dd0d5605042148759085a1f1a85bc393216d0a2614484529ee3118c7b8526788d20d341f68386a1fb1c6487e506f8f961e3c83752658e7a0322931c73d018d49862319119246d497e3d582fea4bb0274412470f8e1e021a92dcf09018d496612a8a8aa4af029c063442989920e4c05691dd027a10a492ac7c70eb1494e195864918794946379849ea1ff02b409e905b21fd16de35787030b6e3c62398c7310ee9493e1da8330a49b0b741758b4ea49720941d7524989260f920c5c18b033d48be27b922e9aff143428483291afd491e1f2861f07bd05fe0f1817ea48b083c2e850ad843242b284cc04d21311bde30b86f6a48701cc6124481886e1202920cd05067d1f9606f87e49897312c064523f820a308a91ec4f909f61ae233dc0d504e119d633d86751da548ee25d84211e3a483483f523986aa0ff291bc4631ee240ac5d15235824e127a1d7c3510d45081e2cb820687570eac23783aea4670bac1738b3aa363093c308483fa36220fa80bc373202d48c629985950b9948be28085cca45b3094657ccaf1a5d48ae35f8eb2a45318fc35c5227832a07e2912c0ad0799488e02c807e999b33346a05221844617420bfc539043205fa666cccd020a308290fc24f149d48760c9921b852a0a7407d8270a433066c14e5217841a481a90ac5372427011c79d50cf81e2433a908c6790df9483e10f85d0a41b14c42998420a41713ec28385cca413095c18a51bf899246fa085c2ed0215481e04a80a4a40b0bac58952038a723d02900c4bb23cf3c748f347078eb61c1a8ffc35507c947f625d849ea3f713341a686a281871d0c06151f9817600aa8fbc6310be60fea843d08703f947d60398b268b7316e42885087a10e02028f9c3ef0c651c46388885ca3e3097c18d45b78b6e1b7a7bbc0f31eed46e608b8ecf029a02448dc508f8716423c1c451ef83ae47b602e8082a3d70f841f2834d080543ae8a790eb0b9947a624f8ef70bfa0e7a8f3c0070841106e232841aa3cb3f0c8f1cf751d8547860788faaa3bf0b341df4e4388d20fb43ed4d399a7213947214819849628fa3f1c7e3103147761c980ad027a475e82d83cc9dbb475c7154c019f5a0c02085c0f302163b743a6847f188a30028edce2f1a5a139471251d9822a0b747d151d79a5213947104ce79d56339c2088e929c6338c46a04e359c6a35328eac0e901d600aa8e9c5ad0d89474668f91cf9c1e139470350c1859a2a6271ace7709ca399a718ce4f09ca391a6f3c705202115be2b7857719152fde2f8824497df430409c4bc197822fbc3038bf69bb7376c6f38e35057e395a6edce311bc20ae46ed4e3185860aec71851cd864e102422950f38042103487951cb84621bfa8e4c443081609c414d51b785ba46da8e3c52d1e75471602c91c38076020a8e0cdf51c720afc73551bf822a42ca8dec0b51ddd221644188850055226e44d889d005546ee23483ed09d146e607e80d3005546de16d82df143144460dd9110a1ef12b487b50ed813243b2820c0f7208145560df9154a36b1a9c619518f83ae27da89fc30d231d42b601f913e82e311ac856415b82b605c25d1c463174540f6259903c9f2311947c8447b8bb211ec37551b38d4e0b943a951ab858e1e843cf8587109246aa8d8c8230c211a8e20386a2a08f3c1c26486ab0ef6045421687a4903b0e4c40e4f5d8726411a751c66d08a53a8616690f69c7b3d7417882f31a39374672a82f51c7936f620788f09b5b117c22d893e9b03119c8954c3d88c612bc7ac4c37987a30dc0da81c11b0135fe35c849e992b)) (q (ReplayFast.packedGroup 6 0x11ac38a8ef2a6fb1c74779537b83be020a77ac46b1de712d40aa84ea8def1abc33686f71de61b6236ac6d50d6a3bd27d3c4a708be4abc7d353798a0619829bbd09321bf3c1c7b050518f4e437c3fa8c45084a41422a7c6dd02fa1a742a78fde9ed70a947b54fd19fa24a868d487ec8b4b169437f4f7d88ba0d2c7be529f895e20d491b4e3d8a5205f223bc0b908ee1fb269bd29f1c7a4a8469b4f559eaa1ef2906c66d0df90f0e90684211ece0f0c232907e8ca3148c328524fa44a1bfa8b9c58b22e51eee2908035249e1fda328c41100d21eec328472f88221cbc0345375887e0a340b74d0da6e6351c15c82c31a19484e2969212a6e70ae415f8d0ea6e315440b74f358a5e3cd21c1c3831fe105be0b7819f00ce114a927c76b0822493a9b7c03526dd004600c801100fd4dbe290830f0ec63c8c9b6c58b0f794dae302917e99cb00d401c8ce4a6d30a3c8c2463d8c7a09a2869c525006a3afa3c2c7770f0a3a0e0c68005040135667418d5909ca3a427d3c2a51f4d3e5615290d2829311847ca411d823a05229b3c0ff26cb02f4931c11702a1356e1d0840f065a2e6c60d4d35815a40449314d199ab6346469a5363834e06e46df5361a6ba423c201535f98fe0d6c731535d88da11ac201535b8eca056a9acc39b07c94d5e30386091d7127962ec934893bf279c4f285ad13bd437625690dca6ab3cc47a0852f071543761c985ad21ba136a9a9cf051a7f450c0634cf79a7e33da9a8ce270c0e3a9a9a7c64104d91c0e357870302e946e609591b8865f14640ae832f0f6e1dc25ccc46522312e5e5cb8b99093d217e268811710bd4b9e3f687f90f3a1ec416382fb04ce4b9a9a6c43510894d2e33882b320294d263e88c45079d3b6617286a70dd63b647f353478bde1abc77a534588d612d42735343a33219829a0c03f030533de6788cf3038a33da99fc117029934fe99f81bb036e34fa99fcd27037e347299ec41115e9429635784b30e0a1b72142c6690509414e12c8f998bd218c2782c4a509b511be40f88270fa23d5c26d84dd08de108c1e54477898a129485243d3880e102c33043cf87a20f3c2189052828b0f4c374884b109e10dc2c3847902890f4e23f84771e0a05120a0c143028210cc21a847d08fe0f4c7cc86eea0bb1fb482e533b82aa3b3a99cc35b065d4cde1718f9f23693e9e16d8fa6a66711ac38584ea9f7709447dd84daa653045416e8140a3670b948d953278d5e1c042fe86faa5b7424c56352d38e1a48c633688c2a44b15e42b88c8a9fa304543568fd109b946ce6228f07264d44e617582dd168d41760a18141084e4b4a808c7d11e0e4b6a469c24b11a5272e15589cb0146260a4e5c9bb0cda134c09d81590e1a40444dd84d302760564386866d20ba1fb405682ab097e3b4433686f90dfa1ad42ea8115227204f421384d9094e272c4388873067a3c9a89cc75d22721f5c21183d0a123129c26d505d815a3c1c3e890910df93fee1728ea1a03e1fb491242ab93763ec44dd84d302760564386866d11860aaa19ec65d08ce0cf25abcffb23190ece1d9923095770d6482e490b894e46ca484c4ad1d410aae1558f070fda26ec336813b09a60564386845f121213642538b02921302b48789138855704ec269815913761c3433682ab08da1bf40788115027a02b437c86b512120ac455786a10af2242c18b812d03c21982485c2b10cda1c3437e86f90d6a08c490d4909a12626ec09d84d302b20bbc25f890b12123c9c833933285574ca44dd813b09a6056438680f1022a424c09e80ad025e134c20082ab16ae2ccc0398aba8557134c20084a7266e01cc870800105420aaa99bc0a315554ca609d84d302b226ec979c66d0e1a021a842d0850df92aee55d9137810a00025c5c2eb022a02b45c54ee78ae21a625c5cb8b1dce44da967c5d50ddd26f622e89bc9dd710c437749bd815a4ca24ddc9bb137a26844dd89bd022a03c476387ed1e0e04f405680a71dd62c124decabf2352128c3f68ec7259e26624ddc13b09a605649799023157e46a425384a30fda420c99b89bb134626f4998c46726614cde8d493358fda3b1a999c0a300194cc638b865b155d415e21d9056a65f0ac418b51a9822a311478386ad23514cb617285d923494c967418e810c0639fa97ac0f725e94896056932509ba11cc23784230282416c91250918baa4242995c25514a94a4694887f89ebf3e6c7af5329869644da993c141028611fc217532589b6407c3f653238bf60f92990c4bf0776107298fc57f0d41211642287a6a34b3c1c62286eb0dda11fc8d2531d8c824c6e29c8660a1bf0b943d387af101e31147ab90df085d4c66159869ea62f0cac6c053158cde1a82989c561192d4c46014801701d94c3e36581fca61b065c0fd530b8ae21a82984cf7502114c1e2988660a60b1a9c3645303881a102c13742a385460bfa980c6ed086211ea97fc7090cda3f1c34c857f056d4bf67ab9126a02715fc8094fcd88be0a947e652f78e9a1d4478387f125ed4bee3a6810ca5e301c497852f99eae161c97bcec308e63f9a4f9c45f01e20bb433489f316fe11cc76d52f58cd23b6a40dcc8708da206a8f2c45f23c916fe2df884ea5e7028c54d406f80de038408452f1854e043280fc7d11e0e02b40a181410866407a977c0f102854bb622f9126a5d7128c57a52e98822) (ReplayFast.packedGroup 6 0x3c4e24a848f08a5179622e8fca8bc7162429085b11e26454a278c5e309e21792258c4b109cd3ef6078905c8b7317042dc4fb58a2e0d6c0344f1988d61c2c34c4dbd84120602607c1e724052aae9018698952f303c60982bf182d26266de89889523449c21290329313119c7da479b85aa13045f745d78bb23db2037ca9926fe01ba21ec0f3152101be2eb815713d601bc54c8a8b15562a2417080f70f3626247df897f087a260481e83f124e6260a21ec7191efe10f478c902315351e6e545879b152e3efc546479b81ee0a943cd814895572a2c1288aab15113ebe17f8fbd02912aae07b897b054a4762548c07308c20a9445fd25f021922ee12882e31c623eba2ebc559153111ee0788f9b054a1e5a037ca9900de413c54d406f953225ec2ac93f902ae2a2c172806f1f7e055c545903d1fc20fdc1f88a3f20960a4c555406fa7f2055c54582e501e21c5481e846b0ce21ab4840811523c246a43ae8761086219943338a97117622fc3e0873d0e9a1f5c428847b04a21bac5488fa30bae0fb41508a8d0d3a01bc7e453fd84a22a5a9fcd3f927f705544f553f99f1e27aa9fbc4e51c213f8633882b31fc14cb6338857f05661a8298fc8cf09b9489633c82b10e1a489437c50ed8ea2052268cd0ed1a31423e036908e85470b8c15152cd8cf24b323cbc74d02910a1607b879705094c06384885c9e430cb4790502f85c63e6c1528fae9fc311ac38e931e9f4b46a47f0436786ce45d2718cc450fa21764980482d88d620b2562c4671e352ace3b78a8a954f0b940a04a8f8b5a1a9c98285d913f33db441b47e18fc243da0a0c5d9079e02b40a046ed8d4e0b3416f8f9e84cb2a344bd93f70ede156413246c584664cfa132c6011fda174425a91bb151e09947d28a8b096a2acc3628aa71f1e27e407880ad02864ccc1e78ac48d8b094425a82a505fe1e9c6229333158a176433486ec84cb12d48178a8b04ca1b143858ac48d8b0b8c1728aa71f1e27e2132cfed096a46ec5478a8b04a218042e885ad1dba099499986c51c620b8c54d4e3195424e2c55446c5896a4ccc8dd8f8f0e4a0acc3248e3105e21b1441b8a9b13d64cb45484f9f9f3e1baa1b3c36722a54fde8398a968fcb03fc3f2498788d620e41fc857d190e12bc0be844d130d3dee2308f7aa7430d2c9cd5075814e0f32838c0ad069603c483a8148a0bb11840399070930f0e149d08537130d3b361c08402897b12f476649bd815a26f480f905ca7eb19bc2b686a0a67300cc99c53f3803e00a408191cca44b19b423692250d411e8e336920d0f461be297dc40d080e125c5f74aad807a03b2555ca3f1032043c9f9897f15562ab4078901f08b64bea9f9d3f3130602b480f873d11a54fce0788c4b015a2a429f8c45f25e303cc9784fb5a29a196c25c8d051f694fbe0a98f88829b053c0a68451093a1be24bec97d01ee256296cc0ad20224992825d14d209614cc96c4c4b80e6312c0a453ed9eea3e5230cc5910c32173a9f5c46b09d14fa61dd9016a7cf14b483f53e5820a306a017c105005e01e20c5c453051e062a8acc54322b14f8e2a181b522b315948ac8f0a8fd3057c04580510fd14f863f385e0a7bf00ec9114069806e01a29eec05b00fd4f6e3428452a7b30dd404053d785ba275a9eac4111ab93c762968625808e0d0c78e8f3a800718940014181807e06029e9c041217146962268698a02b141c3304edb86b20202049c5d10b9e130435980928547092c15147e58ce240522afc2e5234910b6216842b1db501be22d80f100e601bc0648361021202a4055855f0fc90f3e3b088510eba1f5c05685d9079d4f4642487590d5a10bc3bd53cf88da19c415990d4a79b149c19893cb8f7e056a9e4c42502194f1e01d8080a78b40d422947958cd21e5421b82850692061c2ad53c385ca46a41668fe0a7830454166875ea77f450c46953bd8946129c5854bf18c0a18245f850fb86560d7a842d0fb21094eee35f83aaa773092c06453b78972127a9dac0f5031d4ece69f84daa117422c84f53b180e6032a2cdc59b073d497e3a8925ea75f03c49d6c2a91dbd4eae3a287aea75304547bc53a7a6ba0f7a9d2c52d0d314e8e27b854d0cc21a627fbc46d1fed4e86236838ca53719b494d9332a73f05a40b28294a673146499c4e838a8e1634741539d9e663c8c78584f10f794e6e17280f123ad4e6664d8eb506b63a729cbc5290b994a1626684bf25094c0e05e86ff093212741f2844f02a13b069818ec10c8a127a9cad10701614b6620f914d01d60d0a5fbc19317ee17c496c4fdb9fb613629c9c3ff1eca10026accd570c0635629c8c2cd14194e3e2a1938d8b163d52915ca01065a281a70bc40b04e10d761d3860306b9385626786f30126430c24f4e139c26385c3018e14876f0edc3fb435786da017c1ab51e9899e1bcc8f450c39dee0f541cf43c58b0a19c41e24e699cd239943018e669dbf01c422d8edf23193ade9158eb68e3700e4861463d869602b438d418f855a063c31e538b8bb21a9c818881f1edb1f446228f6d271310c437351b9808646e29c3c45f1f254a062589280a70b4bf4420431582a60c529c1c6d7017146ae356811505d646aa855d2af05f9193621290aa89eb13d432646fb85664a1a37bc6af0df612cc81e86f70cda11ac84585f5214a1b6416b914b0b9d4e061f8903ea6ff)))) (q (q (q (ReplayFast.packedGroup 6 0x225443780f1022a02b409e875d10461f5c2df82b1204e24ac2368c61279e1a844a488b30aba3faa2dfc86f112a03c408a890f27e60b9c2df463d9f6204a22dfc46d0c7a24aa250c87300e624ba14bcd4726e634ca094c077063e240409488f5094e2afc1fa888111c2403446e4129863e23d448088fd11da01dc192801700524534076812910d221b422b84a31716441442c412988be00a400b8325229a03b447686ad00ee128448e910511220454175928d01e202b4968901f052e1fb409444a188be128c5c588e1220a2202216c115219d10a625684a91de90fd62df8fd287a31c3490643cd864a005c0148025003e22448a6889a863f01dc3b788e0861703c421442978ec221443ae87d70bb20bac77583d080ef01dc431417585be22d2099c2dd1fa104a6192914d02520c2c4994129864a45344768025003e02b44de89cb017e3b44654892907ea250203bc17511da01dc099890105be0b343558f6b094204a414b81151ef223d214bc29705520a8435582cd1ed6128416f831f10a6225443c845f224e3e4c18487ed0fe21fe421a86670cca192462287c30ea21ec439286eb116a0bf444585db1132092464081930afe4ae214bc2df059a1aac8ef82fb16fa22543d7842525f904a620480770d7605d426588ed096a35fc088813312020b3435584c5002e007c0948393095a2a3c14b88990e3a3f8477e887900fe04940388c7e852f0b7c9e8842d0f8d04a620480770d7605d426588ed096a35fc088846b0266240416683250a1214141e686ed111e22441fb841d0bfe22640908129052d1bb68ef8ed90552176447c8fe107ee22b2250c0170052009400f8fbf110a105633191e0879b12ac1e6888f23be2b0415489371fc222b21e6c3cd07ef11ac38e8f7e879b0f3444c85d904a21bb21e6c4ab158223e2099c50d02ea142403b86bb0d720b34476885f094212d425d84bf1b5a04cc4a78947127a3e9c89389150ff23f2c3a3846d117224c47a28c91082a04147be413391da05d4286850900ee1aec35c885f097612d425f82cd0d560c9416f83cd127e24d47b5890f1f9611b4495832d1f1e04cc72943cd85be143428486bb0d72217c25d84b51b5a12fc25082cd0d560bbc18f91271f4e3e4c3f687ef0fe21fe433184350862199c33287d1188a1e3c3e187510f621bac45a82fb05fa176c15083f710aa2544483881b072624141e680c119010fde07f87ed0fa2045c973815108fa41d203bc8ed02ea142428683f711aa1ab416f8077113a1ae408b885f094212d425d84bf1b5a25344a189391da20e4c3f690d715861f444888431079a231e07f906280ef0fdc03b88808dc70acc12e901280ef0c948a688d505be4dfc6d6807710a21fe47e986e309ba243c495846d1f951b8e1ac88f080ef23b49bf8325229a235416f86e300ee42c44948ed10fda311445a892d0e263a141fd80a3118d42c616f88f099030d2c2f2810d06be1464154904491e34dfc00b801f010201cc640407791aa1b8c192914d11da4dfc6d682df098a005c00f8ef5125610141a588f1121e01dc0408c81990a3204389840080ef4dfc03b87e5116523c607990b11fa51b8e3718325229a4dfc6d6846d1f9623d416f86ad11da23c44a88953909e3d5c26e49519fa622d456948f188da0c9419387130afa13741c587ed00da3114374842f0cc604341508c8691ab0fdc0ba8325064e227c4aa93ff08b64dfc4a78ed10fe21fe43a887b10e8e23c44a9871311aa15f4236838b1f9601b448a80f3054a043246ac931002e007c039808111aa324c05183fa9173045c16d891501fe3f2c0a8846d014e24c446988b90fcb0acc3f248f182ea045c47882db122a03fc7e5815108da094405392d7126123c60ba825105fe0a8415282a9122a1f9445c48b58d5a176437543f79e9e3c1c3f6940107ee36b426e88f487ef23b40ba890108d6132ca008f4f0ec2214408a82dd01e204ec35691e120461bac9a084310bb24fcc47888b511f247749d78fe107ee22b245ac2dd01e225447f093ad11695006192914d11f94ffe1928947229a255277ac3251de94d063318671122a0b7c3744ef5929a453449f48f191e2250a0bac1751dea4d0416e81151ef223d44768025003e1c2c25a9333017e0b34056812f19714d060ba88809f7f005c0148025003e040c82e8fbf110a3e9c44a4fbf859a0b7408a83bf1ef20a944874ef59f6223f20bac66d002e007c4588ef502ea467c4888fbf08da0204814892f00e63fbe200800082eb3bd445888f51fde0b34476817509563bd4458866d002e007c81493411f7e11b4040840100023eec039892ca7f30c9419484bf078d4d067dd8ad2a05319b48144fef854219b4286802904e23fbc46e4ef591624d0477a50298e12021a77ad19f11f922c6235870b1de505d64588ef511624fe40ba919f128505d649f8dad0cda3e9c893890d0fda03fc7df81750fa211b424e9211125205442ea902891634fe433687010e121c2c4a18941127e36b41668fa7224e24343fc8fbf0f621a543f288b124ef0aa493b53f9a7fe1c2c33684671f7e0c948a693f8a7ff19b42338fbf08ce0c948a68ef327f323f446e93419f4e23d292fc64925052b0616691a92786045441b8ed90c0a4c121fbc3f715814176265846b2399412e0f593409f9719c47dfc4d101fe4732369c6d30b99) (ReplayFast.packedGroup 6 0xb341844947a026136a4a2c947128a00aa6a3c3111a8d40de1f28076a04f19b437f501d85c6117c17d901d1ed5254e22f89531865407623892aea02b38741ad8c5ea027094494844f5815a407c93243098d4e129c22f8309224e3e4c3f687ef0cca199c622878f0dd64c1428e858909e93f8e61982a51fc5403e12582a900e20bf45be87ab086a10947f24ff3a0423fcc21190369fe7408484a8ef0987f06a461f4fefa25a41e223ad07b08ea41f27f5c5d90d4e12b42d683931eda1f2441b92528b434f2c2d04fdb98fe367c0e08e709fa3117c7ed4fc381ae040a7dfc32706520f7403b4fb788764692209c4a908253e6625c86b10cae1b722f4c5f300ee17a27bfc407276d3c9651f8d2f1a0e3de40d78f251ad53de69608d2e9eef02c408f4f599ee61a727a8c6711f6e0a727a4c6ad022a0bac7f990808adb15b42e94e018ca619642bf8f98981b302c0d48c0c93bb01cc4ee48cf919e3b1a69fcd3f1d8d34c689d80ec9a1b12941fa4a8594f22a142d68a869a17012433d84fb1e810a5e14b8d0d1a620aec6854d958cda1be2369c6270da5363e6ca81bd0386363a6cace01037236523b9c51d0ee53cb625390a712113ca635787010dbd3b1676280f120752a466228f5715211fd608a82dd0fea0bea793c0ff21453c662218ef71ee53c0e61e8f511ee13bd623087c30ea241b41af4eeb8c0645fa770c51b03823afa323c6530c8d3b7e1e986989ca7119c2294e4b8d4e410235bc077222617fa35ac6b50d6e3c9c88b4e338a863d52698cd0d1a610b0e72c82c31c6538e60b28167047d385e971895a85870b0c6f14d67a70643da620cd67188136e62338db90cba1a62157c2af2439370608a92968daf1b5c3614db98a5a14ac7ac46fd889a1bf26d6c2db1cb135fe336846b02e214ac3504d679ace37126bdc511033a486a6bcc23b1b91359e0e08d7a9a67103470b483f8b5a20fc484464d8d5a0b7c17d8b7d0c9a1eba695c375208532060d7915c97d72fa435f8bea98cb185c8a745178a82145c0e28f48958714941874813838a45f2404c03f03ce01fa138cac304e113b61da8813101213b42b24bb38c0248825c5c543112909c65d9840b081a09c45c54c6183d2060a623c6270b9930ae02092c4981f146c0d485430ac92fde1ac8084976b186c8804bb18ee21d9480e432f86b60cba5c6c03b00ba077c5d34b8b976a0ae45d8456389da158a561c12f1719102601d8409081a024494a4ac18a8e459c95985e09577101c8fe441388b2104a4e5d1b30fd90d1e17f83470dd526f619f90af274926260398c88930f029c931495186b60cc2167c2cf061d253e3109100929b0b948284651806e19424a4c45126e90cbe019832e9283118497048d58072235249cc713131124de2309076926b129486249338e3a261a497c03927992446231929e91fb103448845a18a4e23f2214c4a50851148e3368f1880d3148c03444b7807e303a0f2c21903c9088e111913c8137026c2d0433d896e0cf2462d1a100ed206e462881a925b117c7bb491f87422aea48ac4091afd244622291c8921f117c7e14907896643f2482c4af24c123f601c833291e30b749e044d7a77e135a476c115094e0b3495a48dd897e12ec79d48d58a4e44240ad48bb9d6636c40e08c98917336540da8d78916b42f4717472f8a461cba459c8b3116a3b840e281c3188d22d64598c3f1b72071c6e048b3916622d40d681af18dd22d64598c57036a3802459c1ab036606c462e48ad98ee069c6cb48ab89f24052453cd2b113b227430286071acd227669486031a4d22561298f291e5922162fe93028b4b17f405e908526061bc42d248739d4e3ab43018eae90df1044675486d80e62392435c70b253521a615288ba90b711ac9be4859894a3d7a42ac1c5037e30aa429c4a507263c0c7b686e70fda109426c481788da0e2a3f0c07127711bb6173900e8c7b1ab41748ac28b7f03c476f44c582a647c2237c5d91f3d0d7676887f10f861fbc3e584a308ba0d2c1c9832d06ba4ac218fc6ab098a0e4c3f04277814e053a12dc67904ba2fda094c11501e2477203bc07711c2218c12d8017003e11bc04081290e1a0c7c28680290b7e0ad4979928710a610041378073120a3a1472582771c7116fe00b801f010209fc429425b88de04a4386866d0a0a13f421f85bf0d42096c376427f80e601c4455425b863e04a431e827f08de19b438686fd0b7e10fc35088551f6e192400b801f010215fc200800104b63b1c25083170fde1aac253881690ab175400b801f01021c34476887310d621542bf84010002096c713914901821fb43e8902690ab141427e86eda5e616122dfc0ef002e007c237808104fe18f4094831f05420ad437685bf10d6216c03a88528ddb005c00f8081094e128442945bfa3464384455446f82521c34476827f0cda133c1928017064e007c23691cd10b216fc03f838b0aba1bf42ea88f908de183c12788a68b7f11b4434427f825219b418f807711da005c2868029003e247c437870d0b7e1be4906849d0dda09bc42a846d04fe01fc434c2b521a909fe236890f064a0c9c282801f0716160c459819f00e23134642827f18c921662368325002e0c9c462857d056a4f741c54855863e04a403b891f10de005c00f8081125601cc429d2f31fdd1bb615890da8b7f1c3433684cf21e2)) (q (ReplayFast.packedGroup 6 0x21463f889712f201d44b9905b12e1225e4df91c912dd21268f0843127351b6625a88391fc2021436c8c7f0fb326bc03a896c8def12d441c8fe1010a31fc37b896100ea255a387c0870e1e097a37bc07113b9021e04391a5112e28d236cc08514b631fa12fca091092021e336808683871b6416286f704be4cbc707876f246638ec6a381c30afe42ec3248975162646a4811874d0fb22cb459289a90826118403980f1166a042425d84671fde47c24bacc870cc62c4c81191e11351070e0e18c870afa198c73881c512ea478454149df8376367a37bc76f14111b6697982c48387021463f81c312ea01cc53642c5858a286c55886d913be1bda515c251144303c43af46f78db21bdc8618ae69133048c24f4897a586396237bd04f0cda11ac5eb93f311be1bda36cc9ff0db2288450746d993fe11ac25986af0cda427c79486d9211228ac44b88990ded1d7e08a875e946b289450882e91cb128ae128821f1c1d286e51a8a1b145528ce8118ad2945739649028a0886330ac418c4a298462372206cc0d9093d288616f8e5894373ec41624849a49a3962162c849058a35440ab8e6b0cda230c1ff49b592122adc7a74849858a35444da89df14162ac450188491419277e16e8e58936b2ac425a89b5024628844e28e7717a62f5c7958f2f272e14c429149b595622b6c4ef89b516a2045435584ad061648c45a149df909226dc90680f1022a17542fe90ff168921262d68e770cda11ac5d642c596b621246a882c51c1e277c73b8e59157a289a4f8c4ad2609277e1628e0f1cb2289c51d8251138b286c2d68a22868f19c441993c6863f0e4c84b42c5868e28a473b92451bc6174412484b517a2095472c82c5010a31fc18f89c505be27a4038921c938b296c4af431f85ba296c17589b8858b49b44e289df13e228ac25682df14660b1418f4a2b85be28ba4f8ca1b144a4e2c50e49c5938a44e41c982dd13e212b435586c9237e20da1a3c34714533964513ca2b05d60b745a949f185d62d521a3c3471cb227c412a8a2693e301bc2d689c513e1289e0428c7f1476289c2d68a2900e6259a513ca2700e6258a51dc9c50b5a0bac58c49c585d60b7459f4347896a49b41a38e59145644e44e282eb16a649a45b64a2b94420b7c51d49c585d62d7a1a3c4b524da41e45b483471cb227144efca2305be28f24e2c2eb16aa27545b2925315090d1e12485ad15ea27144ef8a2b143628bc4b186ab0bb20aa416f8346938b2714861c2eb1cb1271659f89c524a629e25b4c4b508d2139c105906716d141e69e78e5904aa46dc5454b699e82367c5b48e710c0639e4824c233046208b465c8dc91bc6150c0d4938c96d3103c1ac8373070230f47318c7f0d1a24bc0de8e4096b7212451ac1571aa1212655888490ba2168c6a882571c1e28d455ec5d117a62f5c04e813102463cbc91e8529093e39c43038e79218639aa51acb6916b628d45b384ad235241e2424c8491561261608a9254909339dc42482571c1e2af45b38609049e39ac738898515012af657b85ad161d21264248a98956305646a84849957a16b4558459f8b3e1ae23e9c07308c21f0c3a890488797131c3e387d310924e241e5509789921f1c3ac87d3212d421e01d9086835b06b46c14e3b9a8e38ea94fc2ed25e94a6e2d68ada94b701cc0388a5a9a8f351c72c5049a0923dea23ac4610cd217641a58474a5330ba4563529784c61c7c18b5295904a47ea2efc58d00a6151c0c692b30bbd1c6638c8705162d3e860568fa09cff3a2c73f84e51aa94a46272800092f301cc03a897891db0b744764a8f895a2a3a142c2ed05094a362a385e08e5f00dc39750c38926430a775c5151dd5254628c8950890b121497d4949888a25222f4c3270bd13b860188ee08c8f19ac3234d7f8e1635fa499c3f7126517ae02393e88bcf17ac2f385ef00ee14423cac4c70f29024e04e80928def1c1437b4d5b86b2356a0a2c4c7028917262e4930ea49f19b492750c3890e430a943c2eb27a149860b39394a4a70b749d75221815a496a90ec2dd12d1486e0388000910b19e444251fda76a0b1a8f8c0dd205517a627e850d0bd1473664586fea06f09447d247dd864e0ca481b46b58d6a1f723afc2dd0ebd47261258fa4a36701c460a51a5a36e39627f1c2e116792ca61718fe288df09442374a7180e201cc5388fe11651468603882a90219465e32486989adb0b8c6b65195880e4a64797517f87be01da11ec16502ce08f27d2c2e51f4945f62dc905293f719bc33585b88bd317a419489fb00ed453e3f28a4ea297125c0a84f7d88223df289ec57d08da2ea2896c5551df53d1e3528f46a03b0a9480e4ee3811e163c77151179c36139470e511384962942884c7e513d543f61289336a1e34cac54d50e18a5a16122e4c16502c607d2061c0c30f5916f62e485bca1b7396417a8e408c73098431c50d78cf2465a86ad0bd220e01dc7bb50bd910a02f4228814ea1633cd411350afa32a05ca853c0f321c11ed63da91268db3452c25986590db1425616d8a168c7317042bb8638a10b0b8c21e507d999233642728cd69fcb1eac21a8fe4a0f320dc982505ba16e416c94650778c12357a83ac75d0e860312836c66d175b452c5d650638ea24bc2828c70d2359410e0be866b0cc140ee2a686a0a02746a43f684dd084e10947d5430985be) (ReplayFast.packedGroup 6 0x6ec1fd93d30792398c76b927f21b100be3118ecc80072f4c5eb802f0006011429a8e6b0127087c31480930149000e7358c7f1b3e00bc10f82490b46134c31486d908060ffc9078359069a081c2608de3000639c428d80e30baa253c30c8cb91a0a398c1c58455046237249f1832f0c1a083e8a280b881c731fc90784c1000639c410f80e30a62341473d86dd1cc612648f58091014a010c66f90d30f7e3ed2071d20f0982087c5e98bd701c6173a001c21f17a62f5c00180e39e56048c6a8402f8f1a39ac63f8e0f1b3e06e401884d3005e39c428d80e306b23afc28d81b90eda1fac060916b197226fc73c40e39b3e146c63f8e0f0372100c30b8e7912c2398c9af916b26b62012017cd9f1c1e17ac731852709a6188c20183590372168c8a9892f11aa1d8c2518ed11e663c8c3f780c10f9632e41d689bf072a39e48b792a301c6378a004c011001200bc85684d31b3e083c735838386fe39c40d4918f1b910a3e1478452841f39dc2698e6b0076485c6f185210b160dfc738838306b20dd4731820f02b639e43b687eb13bd0e0e1bf8e710076485c6f184030c4239e42a08383238a020c65c805d1eaa37221c1c03b242e378c0eb82611b9202947aa858086ff18b4766402f80120044707802f0706412c73881af038a3724720805d1011062e9ee808306da0dfc0c5438389a639ac707803b1cee4544731851f24e2378c1c18359070215947388cb90c1245cc8ac8f231b921e1c02e82531012436a1c1ce7708060fec1e48979197249e430081eb09e2186c02e84c4805f383c0048bd317ae367c01781a1036e06ec0d18e411ce2372402e918526d20a341c191c289e300ec5d3402f9cee383c6cf8009002200bc735835906ea0e047318e7102b618243b687eb0ad100be7358e771b3e00ec269840307f60f2493c86011ad2186c7318e7902b616243b187e7251a372402e937a80130024022802f043213c42d8c1a11e2d13c673b81e51ce208640229217014a378c048858b197228fc0e68e331b9100be004804518fe0044707802f0342071c0c18e70805f134c0178e6b1c1e31fc2788359222a159673b8e710a2a383c3048045012202941088de30b1614bc6e4823b1cf218c48b5854107fe200c1e493e08a5f150c2b287eb0f0913c67078c7f222a44cc201402f9cee39ac7078c7f222a134c63f802f06fa0dac1ac85eb1cc600cc28f8321008a02445da80a51cf208446f184f11b92074c9aa44f182be162430280532546151c2ef87710eea1ddc79988010fbe1ce43c386650b6201e412982df270d00be88a852f008a100c1fd8bb50c020f2473c8589005e37240e98f40805f4a8c959928c801331fc73b80111b3e14840178e0f03724afc3b687eb00120d640608cb909e239c4304916b181e1c3a278ce6b03724afc1ac80c119721d8c79184d317a22f542f58e6311aa24bc25283a31da21fb45da8e790c0a178c2788de322de023485944f183724afc0608cb90ec63ccc95180e3846a3722004cc7f002200bc2698e6b001247dc20140098022367c70781b91cee4afc73587630fce3c8c79984d317a22f549f38e630012235449784a507463b443f6840307f6180430d83c91cf24a8c2f18dc912de378c8b7808d0f4a13c2004d3e71cc600446cf80311c1e06e473b92bf1cd61db439a87690e961d8c791852109a627746f182270b1645cc65c8091014a100c02186010c36337c2d98e79065a45bc004807301c5277670781b9257e1d8c799801109a6100c30d8e79254637244b7c0c112dd00be0178e768fd3011c90b402f9b3e148463f84d31cd61b6495f802f0ec61db42f580470fce1fac73892171bc61fa41ac89df1cf2253c65c939d14511fa673584d308060fec300862107923b5c73c46d99b3e31fc5e98bd703423f6c0d381bd0c5a372472083ff0806154434b8949069a4f6a017ce63064239ac2908c7f0062134c0ad87630ed61db439c87eb13ba100c1ac892f0fd202840218a3f19be00bc73889df1cf2253c1168cb90db2378a4efc60322d100be0ec81ef1b923904029802e8fd3398c73584d318fe14840ad876d0fd627742018359242e277c6f146d980a21fa403c80df0db1277e4978ed10ff21d1c0ad87631e4609244ef8dc9045e45cc65c49dfa73a031a4eec6010c5a18847388e7906b645a20c0c535043606024dfc617220126be65c877d0efe3c44187420f929e08c465c8dc903524e743b1815a840f083c11691bd040d25e601f8059226207ac04149758a9a07ac7f4496f846a32e24b0c53320fd225e14382b690931a140b7470f9af239e236cccdf025635422c0c0911971131673c8dc90b122b0212fc51b215d070e4cd82a515a102de2a580570319021e01f92228023021c12f808703861c3c36c8e59098a4d9c07f811702a202dc00882df1625004613a86011cd60fec0088e0f109206840c985811b922e2c73848499366298c0388c7f070201fc738803f13bd004612e825900211b6638780870db235440a98ae08023298c4d9807118fe00447b1470fa052070a37bc2570635070e04381c304bf05546a841c384be021c16281c326ce2b8436cce590b4b0b7c16d8b3a858b045c2d2425f87fe39aa0e1c1531aa1021e16281c304be12d441c808704ea1c3c37b86d9268a3f841f8808518fe225c039807114e229a44248a6a912f))) (q (q (ReplayFast.packedGroup 6 0xb6437a87a90f1e24240518afa8deb268493582a51f162b5a36cc0b50e3a1c2c58b82510596283c96a875e8b6716b42d946298b5a27c2237c12f250102d62c78629016a0b2c2374677817a4cfa310c5010a061ae2237c15508d611bc94082df21fa3e2c3108aca88df1a9c16f90fd1f1611bc566462d95962a3c5664629816a163c23582cb025e16d616f8619250216d45018621a51e18767d689088c330b7c353846f140a16d612893c2816b163c38e86a7059602d40fac5b5133902d6177858f0d760b6438e82cb141623e49e1824905de1b9451386a7133a282c47b8f6b1e92477c94391e1022a092c569826705421e7c3318ed914a20b242ea819303f607fc0fa855d0b0609040bb8aef03163ef405a8b008ba326748408a0a8b1f1c542c745a18f5a1d0c063458f8b42163c2e8870b163209440aa84b50596177c2f191bb0c320a9415482df251e1eb43a193b114de1f94593461982aa12d42ef85e32376186213bc0ef04ed186612883010f561d443d38c4505be1ab47e98b7d086a10940868f8b23e9178e3568f6b1f162cca2efc5df0f4e0b7c94745df988a05d22e8c5a10b1e1c74165870b16da173e35685b59ed63e2c56945a18e1616822d9c0731841168658c85a1059616c61288fa51419168638e8b148b1f1c544cf458b898e19a482f91b48b0312b457a4569896a055499d843f09d10a3e04e811b0256446a146c28d051d00ce01989508acb035c13545638ba63d6208ec0f902391536193832922fd152600c8ab48a6b14c471e40938126362c62c81c11c11147e0e98381007e47b2029c1c100a5145622892dc89db01cc60b415d82ba347a262c3590805120602d883088b31a1434b93dd1fe2021222acef70aa61bd42ff43ad9cca36640e08c78872b19c4247849500fe02142368832870731041c181a9036a30ba1c1cd9b18f6069c6e2437f880e394a1b3c1231dee09ea109c65504250cce281855327450cbe89c8a1c862f04ac09883d3268618fc008429b89a24f12140d035029d09f681a815084f704c4944801082bb057465242098c8a09ba103d08703f9078e159906a839b3cdc36d418b904a0a6a0c0c671056d018605f8f3d00c202fa0bfcf231d0505760608c1681c7154434b8848816f017401d818a8127024c61781c71b35024e0dd81b918f502361ac83fc80a70d6c46a402f86b20d0a008c1311131001601d93dc800739ac0178011000a000c73b80531ce241246cf8045043216c48248d9f0742023463f82311b92150c10c81e31e2a398c0bf8e7b046237241168de327be32e478587710f6e1d541618d0b19bd02361188dc91cd60e841dd832f1cc5014e0088005011a37242a6861d1cee07946cf822d1bc6162c05b81a1034e31fc1198cb90f7a1dfc02980931cc5014e01c8052816f07946cf822d1bc6153430e823319724e743b192bf02b631fc73181f101270dec870408d802208c40024011811a0042029cf112515004673c8e77000a000c1d080531ce23bac40688111e461ee4008809318fe078c01f80b71bc61df49118cb8816f078c6de82090a7214ec73d8e630eaa4ab466f4093802239e400183a11dd620443dc880d1e664ce4731809302ba3722049c005039a086478a40119cf2000c1d08eeb101a3c8c79980051b3e00446f1877d197208bc6e481a91d05004600183a11dd620447888d9f1dc231fc393880d1e66180c0088dc90352303c8b3815b06b232e4731805920d1014e02981e50009014e73b800500a631fc73581f101130e0404240539b3e148473c80050112378c02980310a4208bc4d740898a420044029cdc9034e0d9a008c229000b39ac0178093000a00440018e771ce214547078609074202946e481af0a86014c6f182110112079c51f408984220222052c03f00ba074403f4093800a412c008408f80b2020a004c3810011014e2c58f9d0f0900167358e771c1e367c290801100060e841dd8e6300720014738860903764af43b687350fd6158a002cd9f007239dc707852117a22f542ae8b8d1b92068c95e88d50b421d8c3b684591e663c8c39a936b1cf2023c6f18227147e460c05b81f3000a014c720408f80da2f445ea8239197201548b280b7031215241b087c10cee0a0472c401180220236735802f877a000a008ce6b1cee00bc63f8e0f00060e841dd8e630a3e00443a48e710c12071c9af84ed2671022670790db062e2a2a029c58b0a3e1d8c3b5876d1e663c8c1da87350312460c19985b504fa09ec046808f09561aac240402f800600bc1de8e6a805f000c1d08e0f1cee367c2908c7f006206e495e876d0e6a4dac73c8011222a367c7078c7f037228fc01892bd0ec63ccc11d8dc903ea014c15a81891b5a2a2a008c0a30005002630d8974800700440048003005e02240c08d9e811339ac017821f000600ec05280911972025c90b8de309a62f4c5eb862906fe0e0c049920f07fe39c468291eb1cc608c401c8dc90a862ec4785402f8f1a000c7358d9f1c1e00ec2d184d3005e39c40dd8395240e02946f1808901c639e430b9089080617446828359040d0e56269802f1ce206ec2d182171bc6038c73c86172202100c65c835906ea022c103ce6321b224bc46a876309463b4479187ef04021f2c2c783ac81c700bc738851b0376038c1ac837522d6398c402876521b1038e0178e710c0e) (ReplayFast.packedGroup 6 0x2122406c2a1113a03cc4068849146d243e4d58967101a274a483c30d06221dbc15a82b1054224444878907141637045874907920e282490f914092230ac44c7899d101a256a44eca3916ce274c17392f727e11bde44e876f05620a8437b88fd91fa028c4888b2f16722cf48c98a169223241c51b902316d5241e079884891fb273c4b3901313a91bde168870d0ded227616880a304ae1dbc15882a118120c6c3868695120e3c6c06e889d109a2b448f289fc909b26a4426895c913b227485f88fc920f241c4c7890f95a227f40788848920f0e6444e90c511fb2c4c46ad023141122764cd895b1133404c4d0484da02626b2424c45f00e24002418cf5321de09aa40dcde91c6d20264048fd2901b093c8a04809a0c6212a0d6c80d10124d8c0d64811869e0d4c1fe480d901230e40d18c4c9013317c9b18d90900b01c406248018f022b4a3fdc4a523450bb68f1890e850724d451740f781ee0bb41418f808fcf117c07893091d851f7e3e987f08f9f19242e747bd8b2217fa3dcc9fd0c32283a3dad2a509b11e9632486bf258e1a7a3c9cf130dfd1e4674282bb1be91e1e3018e228f0301c412788ce8c271abc380909f0dba184c0be4755a2864ec20eec197046e473205bc1db016d038e0ee80e28e4301049ec4439888610e237ec0b51c690e762a6839c833304040cc400583da0012109c66b0425112e22589488d6302d448345e98a1e17a2323c6b10c8d1bd605a90a48db312947f946c98e263802363c933103510e621c8ede8893112478c462d816a4742314c0b5239d02c605e80770161187677a87f0884f0b942134619a0723f4a2f7c0a70fc111ce41b8a911081109e3d3894d1e0e31142398471234d063e163842701ea063c2d845e3849647f22efc4111a45173e25387b48b63129c2d845b58d6a064403b45b1a70a1b1a2c3c0731efa3dea2c0c40509561f1a237c5ef0dfa211a0c8c5fd242105c60c88ad8827b1d64150878f24be05c205ac0b5096a11ac09e43e783523132197cccf27aa35ca139c34b216e475c3eb8435109a40ca134c4611e4106460928adc827b04bc2754125a0e23d0c7de40d1a36e1b6205ac0b501a21c844c840b58e1611bc25a872104d211ac05a8581106a0f9c078827301a20b2c2c384ad0b5a1aac36488371082002c092813d237648dc06e8f7b15b104f609d91a90f4904961348587095a0b2c23785ad0e42034435586c910821f3c41b8f0707ce12d435d846b016a160441a80f1027609cc2658125025a2454488919b1ee20cac1b4868b0cfa0e9c1bf847d07263f9c09e86d9065e029c9cf81911049161e13980d10e422b6a2c0c3e704e61c7413480d10e420b2c1cc8adb15c616b43558ae70d92159e8d4883687cf1c2c1f380d10e4211bc4ff872104d212d405a827301a205542a491bb15ce2b6c7f58adc88df1c8438e80d115c50f9e385826904e60e6438e80d1096a1c8405a82cb13fe2b6c0aa854923762b8c2d686ab15ce2b74364875513f10e66255858084e711ac38580b507321c7439080d104d22b8c573846f04e509a638a8268873305547f6854884d31c840688ae4843b16b476e40d18e160342100c7390101034638e80d10596080458b89a11456283a100c21d040202d40aa85491fda03441658afb0c3a1bd210ec71d01a22c5a100c0d10e2a2c620ffd10f0acd07d635686ea81a31c5438e81f503fe03444ad93c304a22672068c1ff0e421c740fa82d905961a9c7b580b500da0b7c2c382a9040203c408a8a2123c23d248d49287206e3b6412484250cca199c3a6879f15a603445284201816a01b435382cb05be161c15482a11ed611ac25a84cb13fa282c4eb86710c3216d4128928f09ca3e7c3d481930baa1e3c47e86291066280c1f38399043907fe38e81f5059616c458a40d18326175408482c901a207fc2c6826904821e4c3c887fb0f02178410083c922ad07d62e780b5096a05542a4907323763fb416581f521fa3e3c31641f58d4e07d22e7c155096a02d42a4907323760b2c4cf85cf0bbe178a3a4c5fb22411ce602d805f1e0115262a4801f278d15269e38549001e007402c82808b0f3f5c17d8fe516f90876834821c878f4eac065421d844a0f1a05ac12f0e161dbc05a871d15c602d43b78587043a1d247c782cb05ae2b94573929915b618a441b8c45072e2b1a10ec76f016a1c74571870b0e92161c3b782d7016a2b9405a876f15ce02d43b787392536087411282a10f0d1ce6165873912bd1e963558b3f144a2d1c185c4ad022a0c2a3c3c1351999161e051874884e71aac3aa82730dd6213c2c38787210228723c3c42d13fd1ce68d489b1106e18a210ec70b043a02d438e82218ede2b8a10ec76f04421c5439c8693016a1e1c10e8a8a8f0f045c25a84cb05b2245405081551f160adc89787348f0b08d499f42218e2a08823afcd591aa91d562ec8adc84431ce43b78693016a1d240978225043a08843aa82b30ebe1e1452247558db2355c3aa8d208f0b304469381c119e11dde8bb89da8ebf0924127896d13b6299453386ab05d6420444e8b708eab182473f47498ede02d454547398e2a04bc3b780b515ca1dbc05a82d90146089494d8d408db31b648c48b228db30bac36c4735a20e3dda387c3cf21011b661748a108b1f0aa48d940b5816a163c35d82ef0e3a0b2c3858b170db2)) (q (ReplayFast.packedGroup 6 0x4f0c037405788d60b9425a871d1dfa0fdc81f83f11072015c996808501ee262c64240f7947e260c40c810f09e9015e172813b00ae25f44c0898324e625fa02bc057153e2a849d08a9c80af03c403786a7098e0a9461980f7253e3e6c334884f02c211e43a6812b120a2a4c22d810d0e6601c4191805681c32a549fd80e1152a01bc35d90c081c32a54132835900de037c35384b5016a132c0708139092e045c4ac846b1ed613b41a389ec81c32a54132835900de037c35380b5099603844ac846b1ed62e4c27689ed209a19c441940e1952a09941ac8549016a13b44bd40df953625ec06f8a8b152a21ac0aa806f01c2477c4f540e1854222f4460836281bf1dbc54a40578d4e116c20282a5050a162c0858f6f2082015c2a580df01c2044c39891648f5f0b3451047a58e6a0c023c3c4a7059a1fd23a9c45f26923fd230ec0730c3a420a39ac7a70f5e1f447ab915a8e3f1a7c8c58a3e875b09241d68c948e2f325c0d38dd2886f4d44757442b9c3e1e1c71043ad8c0e3aa2049cfdb012618bc1d643918bae176440f860a839b086c0e643118ae64c32169d34f1f0a09b2168c66f2075098e1e7918c8213042438b82d304c646b2157ca432046275a12bcfdf2249055e78492ee8213098c08482d102ae4822084c257201a0abc0848a0c855f0abc1688263252d0abe12b900d0212282412b8109201a220412b8109201a282c12b8671014610ac13182af0e3e042480683110722275c20184228857098c9cf81930b020a72211c1a100e244da1c8c6a708be129c26c87f310461fbc3c7867108da280c2d686c30c9218ec34f89d70aba46c2188d00d141d0abe12b8109201a256a084c10906222c42084c0a305a2108c21b831116260abc13182d1252e4824084846706c312ec050812b20550abe13182d104ae4e7c904867106c2133415784bb20ce0e441948325062e36021c8c58123f50abe1b0826305a2095c188843708464a5c0518b130ce20abc1c88071149d0e4658783990d4e03c4264811521020bac8d48fab0eb21d8439e842b0f8e21441c886eb243e175406480a723d51606050925c86c3098c1688311086e108c94b858116250abe78782af0c8218ea1afc20b25290426587810900e62bb2084c6a701e2420417591a91f561d843e0874d106e1094218885102121bac5768b0706be0d8425588ca8b032c3c3878afe88ef4e7c6bd443793360c4680983110e3e2c62216c667086e4162188c4a7157e098c16882570e3e482494b89bb06222c5c2538ec30fe6208c3f7878f0f961fb4783867109922bec2d686ab022a10b487b86c31d8a2c1432480a708ee0e442c083a7262e2c3223bd1eb0baa1e9421d93a6857b0af423b42578ede095c39a8ad10e6a1d4c3dcd01313f91e6e06e87d28ea71cd438f8ad68e6b095c39a88d50e6a1c7c589473584ae1d4c39a8a0c8ea71cd438f875304ae117c25387b88ea71d4c25383f48ea71c7c4d047358ea61cd438f89f316311d4e6e087358e3e028c39a89d510b2270a39ac4a71ebe268238fc2d108450c566e18c4d037a360a12bc2d104c6095c18a46d78b5a1b5c05c46f7899226148c646ef84da4d3c321869c8ddb15cc98a4677a0861a822a2c327064a0e12109c2130cba45f21c7c545089e0d541c745459dde0f9424d827c886f151421b45bf8cde11b4985442384c641421e6c0851732488a186c1a5187109de6d78e4d037a325a131c26305a209dc38b80a1061a045c88281530cb61e6c98880270e690d0e6fe82bf1bb10c3636d821f22690a0e25292ea84ef098c35d82d104ee0ac415a876f0e2e028c1868283081e119c32d914d083e3e641e686db1a0a012c1a1831b1126215c43b888d126a220a141ca090506108c4fe845f0c32202425189e08847258c4b2884d094a115c30c4283943225a414189e8861b0ad405182630e2e1dbc158827705a20a8418684670cb6453420f8f990db60c94682804b06860c6c4799013116e21d4489893512750c6e2dd8ed31ee63b9a186c30d2466266c58385bf149d0c36809830d01e20c6c52c87fb16610c6e22f90930eb63c1c3a887ed27e202e453c430d822a2734376884c84ef3ec4131c2d104ee098c186815306350c3618682a105621dbc21188fd25e609da211c76f04ee4bcc2118a090562256c05186f688471c7c3b782b104c60a84355880100e203c40518677246646343ad876115ee2b44589875110a2108c33481490dde2bfc57685d50ea519de07887fb0cee0bac57d480193360c464d082eb06211d4e2be90e2884703c480f91d70e9a108c08646f793fa24d4501431b8e3e0c6a33bc4a721960c4625386ab022a1d4c4d0427785a20ac415a82770cee028c529896b1486054c3b78a4f094e117c26c83110fda31147e98a548cef09dc186c2b514a60ad43b78a4f05620ad44b58a431b82275a13bc6770ede2c4418686770146054c15882a1133e1bdc597827710011bde0518677133e24d457c414b8e1a052a33bc30d01460b4437b876f161e0ac40a9876f049e0c4457b8b13271619dc57f46f7861a028c0a982b105421bdc5698849101a2b2a424c2b1131d20363c0827784ee1fea37bc30d217e054c76780fd267e441c048886310c2028401543118e1a053489183d1063608e44a791c0861b1dbc15882a10dee0c441868907121e203459c8a172526) (ReplayFast.packedGroup 6 0x2c5c0c88a0b02122b8c4ce82df0d5a254c56980ff26ce1f949318b0114a2029c12582a90e6a0bfa107c24b00e24c7a0ecc10915c626740ec8a0b1f622c5484887f90e8e083c56980ff0fca498c2f78a50841f3ec458a810915c63e9c4ce41d982122b8c4ce82dd27523ec458a4191832204cc57141919466064499892b6832327bc58a410385de02060848ae280ef205433d86450dc1009600b86db0a6a12cc235854e803f083c8184017802e23d4012802900ed005e01285e9004a07640848103122e218c0398191094e134c00b801f010201dc19281591112306c60e87e707d603748ce909a8207087408484d3002e007c01281d90102218c081825b0bd20564921888a84b7218c22f8191043a449c08187f90e8e00940ec85e900ee0ca41939247014e222c03980c4843b0644084821d094e00940ec886300ee0ca41938931124a01cc8a487ed0ff23c1c3a3825b248e029c96b85e9113e432417a92ee84b7042410e802503b224c443184d3002e007c040825b24850876012850d0a1e13f413241918322009410e8017003e0764040886300ee0c9413f914d268e1c4c7a28989126109fe012850d0a1e13f44aa82658e12179c906421d80ee0c9419384bd108e25520c8c017003e00940ec808100ee0c940c884bd07d612847df861527f10646a0088e90322009410e85e91121087643184d3002e007c01281d901020424192821d00e60cb460d825b8bd2056210ec02511ca076603b832522790646431845f004a04240818923118a246c46880b88207117c17292f916fe213c37585d50fba029c4e584dc805312d49c0402590c601dc014801f03b212d408181d9096a01dc2668025022e4dfc48a40258212238447c81d904b6009400640a38d4e2dc2012c32500ee499c28484fd04a2009481e80a30b9a0874000402584a20c9403b92670a1213f41f481910e2a13942e68025043a308460c82e5127a16b44aa421d80e609fc250892704aa0872012c0170052009400f888b111e16cc44d419184a2141427e8191111601cc62f82550b0a4c4c43c419191ca01cc48082e51909040e33693330e1641740aa81910205096e2358077002e007c03f808107da160c2a241d991f2003408480a303b2094447041d991ea076422d84dd0ff21d1c06588f503b2116c251825b0baa1ed42ae84dd0ff21d1c192806d26c2495c2a6425b91ea076422d84dd0ff21d1c92b87dc83b323d400680a30212076422f84dd0fda099412d88e884cb31147838325002e00a4012801f229a130448e8f4f11223f2c42f919f121a1a94619894484b7096ca00894284b710a422f84dd0fe6208c3fc87470fde1e3c0ec8109064a16b4132891d04a21844306855d0baa1f7405380c9211e096a132c3251b02192435586c283b3003408481d902b2028c00b80290a1e4d74058854c84b724a40a6893e83b3005c00f846d0102119c00681d9125201cc60e80a30805076600b801f08da02040ec86490d121a3c9218c251a8a24ac082841683b3119c9888017003e11b40408325065e1a540ec886d180907660ec841127ca34ea0ecd23f1a8505863678010829b1d54763410982120032087c2d7001903e6051800c81bf0a0c26d406f81a2348202bc3bd0961003607c80df153600341778fb105b1003602b80f912f6117c06f8a9b0cda230445e82cb15160b54386810f153200342d88649029a0ac4912817d00de0c740ec8f50829b03e416a8a9901be2a6c02b8a891b8227ac7b4814d0aca3462087c0f905aa2a6402b82cb0cda1c3408786490b9e1a9437c410f8e1a19b42678467080e03e47e38699155e0c1418182b501c63c9207cc97b01f2043c545816104b60034386831884b703e40878a8b02c212ec38886790e1a119c15883d125a636e4168939f0bea1ada087c0df1536096c07c828504ca1fe43d89109021d0a1607c805708be03c440793a90ef6043c54c8f070fda0acc7688fc90c25096e16e89eb02c2015c07c845f05261c0c54c9127059a1fe43d8825b050a0c0212dc25b10310a4e14993fd00ae117c26e87f90f620c041668fb115310a4e07c828585420aa47cb90d684cb3b1c02b40f982c203e45458a891f62015c7d38a988297010c86a40f9850a099407c88bd13d623047c440f982c20a1413289eb022e3da40a580f917dd0a1606f8a9b15120a4c549828500ad0a4e850805684cb015c22f80df119a0994554811505562a7c96892d315410a166e08a990cb62a92132c8c900ad058654d80df92f6058402b89f304ca037c5498a89266227bc54c426582c2037c02b8a8b04ca19247e48a9921821d9a132ca8b02c2015c21382e512f6043c4f98a8901be2a4c23384bb1b023d9c392832b01ba0384546416193d625ec0b080df152622f40a9c153022e43d403b93ee82c32a2c02b845f01be2a4c37284d30d5a0b7c2338161153243042538f930b9e1934331864905420a4c38f869c82c3037c54986ad1516045c02b914d083e0c9402580e9117a254c7938a8881c31f7c84140df81c2037a089cc451fa5038602b84a301c22afc4f540e180ae115c25184d90ff21ec40708a8b05be1f94087ca3f10320a4c17f410b89a6056207bc45709461b5a070c05709462afc06f900d13d5037e544866900ae115c251863c80df28fc042810f1849015e54a8ab3152a037c070805727fa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x41947d8846d06c61a942db85c18f9e3bfa2dec0ff05964d9c3f28afd149a0544154824b014e1e922ddc45708be26622dcc2cb133e407456a45b794a60aa44cf4191821227fc05a8a09021e28342db8191141e4c040408f2d0a3b03e45014191821227fc05a8a09021e283425382cb05be064405a8a0912b6117c0878a0d021227fc16585b125ca1474355860125da1fc43e187ef0f1e1fb462285b70ce2129c43f887b05be0c2432693870dd6192c15082a90862199c2c486c7208a1dcc7e28a008b6f27f405a8a09021227fc0878a0d1f4e256a215c611228a13721d6c42b075a182464a45b389620dfa2ccc57f0c65161605a81c315c1160618e821c8a1b19ac33782d705261b820ecc71503b10036286800c86c30d8400641cd839a0032109c21300190a3e147800c89eb13d400644ed89da00322b7d0b1001915b631c800c885310a40064343868600322b1c6b100190c8e191800c85270a4c006454f8b76003210dc21b001905de0bb800c844b089400642118422003210cc2190019087e10f800c842f085c00640a181420032106c20d00190816102800c8407080c006426184c2003212cc259001905e60bc800c88371704006417b82f6003218dc5cb0019076641784af08c602d420f865b229a3e642a781d90db6012c35983b921720c6c20d425784ae00322a7c0b51a0a197c61e454d816a196c8a68d051e05152e35686f6816302c4140454989621a7a2a2c4c10dc105fe799817e8a23104473a450f826e48d203cc105037a460403c435f88ba264a00bc01706bd143600b858084af005c12b4477802e11da18dc0170635084e00b82128a13005c8fc438f802e0e3a059c0170165077600b81dc851f005c1474505802e3f6227ec0170ac5062e00b818a8537005c14d4281802e0a0213ec01704f913d600b89fa89db005c2de44c7802e15b225ec0170d9112c600b8f728893005c22444a1802e428a23cc0170d6910a600b85b8884f005c3d14417802e3ce21f5c01720690fa600b926087a3005c36a4363802e493a1a3c0170a9d0d0e00b90528653005c9254327802e1722192c0170b6d0c8e00b8674863b005c8dc4319802e15ba18ac01723a90c3600b8824860b005c2cc4303802e1b2a17cc01706c5047e00b811e85d3005c7c442d9802e422a16bc0171fbd0b4600b85d2856b005c31a42b1802e19ca155c0171915046e00b811a8527005c7694285802e1442015c017005509de13b8285037e070463b42858f66365a141c3590b0909fe6fd8cd5082237b206ccd3301b106c618a88ad03620c32132c507233a19820ecc0b51e99009e2e2800c8047042446f886103b2009c47f82df0046099443e8427022a242c47d827f05422afc25188ef23c2198c389900484cb009c132427f82ce058c17d82ff05960924872800c804f0764011827f004e21f213fc27f0506218213fcfd503b1009e01388d910c23e9c7ea88fa83b309fc47d8285004621847d381d8850b008c43e82dd050a129c1668191928e0642142c27f11f50a0e16e8023275223ea13fc27f1f62008c47f901310f909fe7d8826591fe09940ecc1d911b1099643086ad12a6008a0ecc0ff0ce24aa2011c02311e5009e33c816502d203fc14f402380463ec4011870b03b2218447d802710fa4d1413282490f5d099647d80b50a16059c0b184ff044e0ef447385cd24d20fc44754027804e005410e81551a61008e084802311bd076608488de8047008c47981d911fe099443e824910c209fc81e87af11f509fe4308283010203c41248aa711d60fb44718faf055209fa141c4b507ee00a481f83f911ce23ac43093a111c509fe451825584aa0032132c24910c23e2c46c8b290d4e4dfc47d41d991fe23cc08482df05d20bac4818f8b110d008e47981d90212059c0b180b5044e008c132815511be0a8447d887d23be2182132c4b508d6096a011c02302561562011c21d0e2a058c0b380b5044e005401185c30212059c0b488ff11be21f4040903704a20d0a12dc50b09fe13a427583bd188d07660ec939f11b1089e113800c83b3042447988ff11be02d469b8155204621f204ec09d0019020600b8081141623dc0c88b0f237208720a5c0ad20ea433a081c15502960872040c081133a040c58b81d9162a1a9c17282cd2356408c8ef900f04ce2b4c1508f0f14a107660c88b0f0e2a005c0818b1705ca0644587899d01e204ec25a80b511ee076436f86db0d4a1acc2e8875b0ec22144235865b0ba62c2420a840508b6494c12d8a5083b30764110c5c70019076600b8191161e267409d80f102062c5c20a82210cb62c2422d84050ca611ac17284b5016a23dc2e886ad24a61d6c3b08a5110a2076412dc6ed0ae60a841598ad30cd24b3c3ca4221802e26740c88b0f096a02d447b86dd0ba23f7c3ad875108d61a7434c82a10ae2052457741d984ae0032081c01703222c3c05a88f70dca040c38c86f51bce406455c8ef88207267458a810315a60a943ab410385ba2c5400b810303222c3c47b82cd06c60a84159911305f1040e0c88b0f03b2040c571822102aa0b74505422183b2040c5718221162e06444358b0e8443064458782e305ca2b4c7c58a0a83b307643d38f0703222c3c10e8a0b231a267210ec4b5016a055488141d983222c3c110899d002e1e9c78388f71e9e46e4505419183b2) (ReplayFast.packedGroup 6 0x81c096421385ae1b7a096c85b08d604b44fe420780e6118407982a5021a1d347a385628017002c0a2885b141905160a290230286002c38e84b510720fdc0148fe113562ccc59393a1165d05160a282e502861c7435690810ec2214401382610dd617542bf8630828b408c0a1871d096a20e40a289a308d604b20a2d02305ca050c38e84b510720fdc05a846b025a15344d29241134e0cb473e4143828625ac0a1871d096a20e40a2807513250516125871d096a20e4042825918bd050e42d814313ae1c7425a8839010a16e20a1c2e50052050c05692ef1e0e1e9c0a282a924e90516172802902861c7425a883908d60514523414384b21c7425a8839010a166c525400b8e3a12d441c814300160b9410380730426021464242138e3a12d441c81430016081c23d85c105ca09cc0148fe11599081e38e84b51072050c2e0800b05ca09cc01489968017216c4ad871d096a20e40a1846b0052216c2e1800b14260b8c152839701e643b4425400b8e3a216c25a883908d6170c0a1846100e609642e084ad0d4e1aec1a5858b0afe008c10382a10426175431885a3001613d48cb86c2801711840398837108220f4622800b0f8a3bd48da81071e420cac06e91991429084e1a5839320f63db421a8796840f12d441c846b004615fc12c817d27ea084c33b8179040d162e042859b1702162c4ec45c384b24cb4042859b13ad170625a871d1072050c23580290d4e0fdc2e282e50b82170c4e080a7203e410439e89a511a64cb44b845c590b60fdc50145c385ca17044e080ad19791706172847b028a2cac996808514e616e612c859a828b11840788125069602b433181448b430b34807414390b60fdc0148a0113260b940788aeb015a050c3ae87610fae21445749021086240ca2cdc24b00e2317a2c2c3e90501135e0d48c4287a301ac01543bf94b61f621b1cc7f193a1afc64c4313865a4eec20942e99a4a32a40608c1c85971efc03442c987c60f8421d8312858f042492c8a64855b0244031802a852b0f542cd42258c8a1ae20c8c1b718b904be6c7812f0382362209acbff0c0e2fd2099c4cd24f904be0e38d8e821f12ec087412d8e264cb2087c467056a3c6a061c12d016a266c05a812d0212043c2c28ae10186282416583be821f04b405a80c31412042457082cb1e9e0efc16e81150eb20a84154879f149e043c58886ab058e099c78740c3825a02d40848ae101860204128812f014e168409680b502122b84061808104a2266c165830124ee453c2c240c3a05204b405a810915c2030c568858516260b8c3568132818704b405a810915c2266c3f28a4f00e2092c154812f014e0b2c0618300826704b405a810915c20b2c5bd8b12825f04bc99f412d826604b40848191044a2b7c0998ae7026a27bc5724225894604cc084819115ce2afc0964191821204cc0c887090e02020457281330596264422f8362832304bc7d8819083eb117c5ab419183220204084813315ca03e41128fff15b5064601185f107a209641128630825b04cc1658109021e2644572845f0d5604b40408d6703ea3b1c2e78adb08ce1fc4324912b1eca3c6c195879b15b104b60998191025a07d20a9cec3132104ce17481530322045409984a7275245ec4d08153032204cc17493a90d561e1c253811509ae0b2c14a8275260202041268f61055a1e7482387991dc60b2214ac153032204cc17493a921be385a099c10f02a6064414a813316310a560a98191021e0b2c14a8ad51f9a267a2d8c25101010a560a98191022a135c174810f05964c04040824d14a6064c1598295133e099c97c8b7f0f420b1a26bc10f02a6064416588ed1442267a06dc0db00550ba60a982dd0321054e09d815303e901960758407062a0a04032829a82a7008c09782e8825b008c0a9812d053b40a4573412d8046054c0968ae5026b04d420f412d8046054c4c8845f05961a9c89387ed0b9e31140968fd3158d04b632484bb022e3b2409684671ecd07d60c881f5053a130e0848990853b07d408b829d098603fc8068ae702a2029c98080810f021bec52244c3853a07d40848ae703ea16ec1658fb115ca16c4324812f1f622b942dd82cb1d9e10fc97f808106c7359c16ac0f915b50a760fa836315be0b5480693bd053a2b3a1b1c1f5022e0d8c11d80ff201a3b443fc874702a21f940538805148910b63f28a4486c7128c14ec5bb0c3108ee0848ac683eb16ec26182cb04760a741b1901d11b6235c56786ad05be10142518ed11922251c3f687ef0fe20a840878081188a1e3c3e185b903ea1ba421792e50b6210b433184310cca162436387731e422b221b1c29d047616ec165836309ae2b5c7d8902915aa02046b385bd81f22b2a26bc2cb054a0b6c6484363853a08ec5678b0d1f4e3ec4585429d8476263c16d8999094616ec16589470c32020481489a0847719c407f85bb022e008c16585bd1332128c76887e50ff225ac0a887b10496029c855830109ae0b7c150899313420a742368fb10476267c1b186ab0b8116f62dd81170b7a170c128824b021e020476887ed188a1f4407f82cb26ce1f949808a4b11422294529815114aa4b942d880a705be1d4c819864b0bb6177421890210ee5170e76887f90e8e128c07f82cb2156464416f82a902a2029c96b80ff0ce20a8414e802305961f9411d8a55148e)) (q (ReplayFast.packedGroup 6 0x54c3f887510f861fb462281170316264422f902915ce082c318855d0afe15f45228ad9077e4bc42f28ac726ce2b72105c00b0415083e00586a50d4e3ee457341e18016009c57284a702a61fb4622811703162644005902915ce078431b820b8baa17cc82c8add0cd21d4c4638ac683c3002c2bf857d084629120c5c7f90e8e1fc43a8800b1322117c124825d148a01c49788ac7200e029c0644093861a3f3c015402982562b12005c0270126062c28e80932052062c507800b1e0a1fb43f78c450f1e00a41e48a0d0d4e129c43d887f27220b7c98290330dd61994333854c8053002c78287f90f621fbc3c787ed0126062c50683a12052283c35384a7005219c42698a051eda175412c939105be0bec17e93050542092c2d186c713ae0fec2cc418ba052062c58c800b205203e457d81e10fde1e3c3f6879d1e0e00a413a82dd27521e1c476877b022a0b3493786ab0bc5078697689a0831700a4338800b00463fec0c58b03099a4a8478290831da22be457883291615062e4f7800a812700a43f2809281c30b3458140938016024c01385b721221fe43a380e10052045c92b9006824b0bc470840e1804e024c1508029022e002c269902901860bd417b9367200e029c33887e50b6e0384253847301f21b1c1fd8e54812700a49b38029022e002c0618023200e1f94092845d08be16ec4c9896b097624e4833820b079a15f44cf8f41059a024a092d029001600a408b9007014e1f940708125132e083c525412580521f9408b9007014e002c39a812512d6092c16f82fe824b002c26e87f90e8e1fc43a887ed0fa200a408b9007014e1f943f0812500e6291c236857d00da002c07c86d9149104963f0810d086603e48108a4881c3268452a845f041d00a600590290186009c01480e1024a2b5c46b88db159e2b5435384571da21fbc3c780f91596062c1e485f304b207844f885cf0b46192c130833f15920cb472d8e631cc218ac2a685411cb909862be91f283c3062c005802701c2049456a80f915962b3c76887ef0ad61f2c2f9825906262b24236857d17520fbc3ed8c2b0c65062e0059029004e03840928ad5159e2b5c1668acd05be1a9c22b85cf0c92263c76887f10ea21fb46229033085e403c648866304e6290c150863b15910496814800b004e03849de85bb09b21fb46228125236a3e9c4d041258c322c62070c027001640a407081250316037456281e10c92098458c899f0d5a254a130d1291f4e29044d0418b801640a40c58b19133e254c22f8f9508e243320c5c00b2052062c4d091b5109e3d5c78281cb81f226520c5c45f27da4bb2092d0290016009c207818b15ad038620780e1024a062e46b88db15aa0c244c74125824a2bc44cf82a502f703cc4a040e195ae2c6457989a1094e0a948534029801640a401380290976419c32e8ac51b020374195817b0316049456480e1131d062e57980e113410496171812482f72bc4070899e824b19a4885938706bd00a600585bb004e002c9de802909f613e481484d90fde1fc43c7875102f60494324868b2636062c30c80f915f6268449a82a501e62954086826100da0c9a0c5c02700164ef47868ad482f70cac013800b277a40a426c87ef0f9605ec56b8ad5031627f448580f908fa3b2c565418b81f22b2c1958b9b1de23ba4566417b80164ef481484d90fe21d443f787cb0c32268407c82a501e64bc430e8afb021a2954579806d08da40b47788b0482d703e457d4125804e002c9de902909b2106c3fc87b10fe21d443bc87ed188a15d429e816b02f205ec0928ad516320a8c5294125a05204948da8a5525e22682092d02915ae290c353812513fa0b9421791a1131d0496521824b05de0adc4c78071055246840e580ef030e09649319223116500a620d857500160bbc26980290976419c32e833d02fa0adc13091f70ad900a62ba800b004e4ef42dd84d90fda1fc4622875100523f4c4c78ad50d4e0b7c375842f0baa46843188261148500a6013800b277a40a42dd84d90fe21d442ba80c315ae2c344d082a501e64bc439b8a5500da09840bc81f90c6208dc11340278046030c013400b801600a45049029162604948118ad0824b04942bf8259056627d401180c3004e1b8c01f81930ce240a40058b13162200a450482cd2356099c04e818a825b027418a4125a052002c58982590052282417282ef149e092c0ac8d208053002c8148b130186008c01481251622009e2608713004e1b6c36f86590ca61acc2638342824b293c4cd86a705be1682014c00b133640a458980c300461f94568802916221a9c1668f6a80531c4c013812d0db5002e42d90290016283c25a846b005240fc38e89a1160a0fe45799071024a0a943388ad68137026c88e82268b0f01649e34563854a323a2a6c5ad0b1216bc3f185e08a9312ec15a443585520bfc3d387ab188a1d442a684350a91153603682a9021a10942a4c6ad0dd111fe07882e505fe3e8c3d387ab08fe31143a893c90dd114be16e909486c303e41b044bd80461522012c7150049099627c82648947040490c447b8c2e45c222cc03925150ab60b282ac872f076c4fb436782d21904142428f8236127a139c4a30b0d081e0988366835f06bc297414581420a3a0a1c1f308b104b612e84bc8017051438e84b51072216c500814510b6256c00581450286) (ReplayFast.packedGroup 6 0x8842a7831b096209540ce83470d4213f43298551011211dc0d882ae833b008c25882ef05420adc17f87ad10461844306855d0baa14140ce82f6839b0bbc25a871500464dfc81e846b01861b6c36f86590d66084c258825517c2132c0058023018607346d280f910220274050845302a60c3464282b7055e06f4722441b8e2a0ca41288e18882f4dfc38a8329141e094420b82dd1c31105e9bf8a0f0016008c0ec8b0d1342494c87843fd85660c4a1fdcfe314790fde2358676842702d4259821287e33ab475386091c4d0c16295830487a326dc5118b21169a27cc5aa43cd92da276c5338a6313e6295a1dfcbc117e22ef43018bc2875f195c32f8284872b39943048e068723382c73686071ce50dfe32a8ac4867f384c19f86090c0a3a2219fc33f1d0d0d7e1598f1e85b3307c61b860305b233e209ed147037e04f21abc44f088a49441f2434b98de455461643438ce2453423393191e610cfe3038e8c867b0ac437f432980160202192c6a70b5a0e42171c633075a020214fc30d053d095e259846b016a1bb4012865304ad080629285271d2d07565ed8bdf0c062f720a5c16302ce089a09cc2e303a9041628491ff005503462358f82813f030c09c406581f2118c2579119004644ec0328efd0102015c18380b509960274082813901d20c5404f80d104d609446909217052d041623184af2232008c89d80651dfa020438a8057060e02d4265812702362e8c7b88905013e17ac1ba868b0cfa0ebc0688d55183234e469b80ef199609440e4810504aa052a096c12d016704e488c811a813f19c408083af24720dfa032c09f13fe118c257911900c9027e23184af01662b7488c809e81672644078832915ca02cc56d8fed15b20d2c49b807308c202b43ea80dd0f8643ec5d140b3801602047f5805715cd027e005802303b2264418383ed15b203c42319281246e03747bd874f0f1e1d440398adb0016020457285ad095a015c57386a70e0e1b0c56386490ce230f410090b918410196011821d01d2019456e80b3023d0196011821d060e118c1948ae5064a2b6c04f83bb00ca19f461e432980460c9e00581d8864b002c0408feb15ce008c86a40cd82623cac066827a863f1b3435c43138ce211ac35041b5836a35d217ec3bb0fd10be617c8db7034e314a17cc1c1035230ea171c2e31b9a069c64142e38382135a16cc1c10352312216ac12b19f507560ea8da2853b06d467741d59afa06d461841b381961d0c3f98f04830336bc6c181b5187105c634c818102f904f60d981c9184d015e3b784b500461c2c336813d1b720b8c09e84b526661c2c23580570b7e0d8202bc29d027a008c20b870b0016015c14e817103aa1a3425a9333268a11ac33682f702564c820b8c2b70bf248420a5c97711e2255a09ec2d5053a04f427b9378827b052c385846b1de619b409e82f905420b642358ae515be05c44ff8add080a12ac77286ab022a0c7c56d42f98e16008c6bf82e38556365216cc46b0e163bcc327805704920a7432482e321f20bfc3d4878f23b228349418a06827b052c385846b1de6015c124829d004602d46ca92110b6a0be42ea85390a560acc0508313072a0b6409e89d727223f6a09ec057049234d457e813d132d0b664ff8d3515b9052e385923080af12d40058081016a1c2c011829d00ae0b6417e8417044e1dbc6ca82f90d1a02840a5823703421ffc1ca82b6829711ac336870b0d420a8417e8057016a0b6411384e705921dbc14e800b066603e490a8d9501420c9477985fd046e0ff41938329056607e4036814b05f6193c70c432985420adc4eb839507160d244b5811523be297c8ee8a5c864f03bc789835703f2275c078896d12e609447d0432588d61c2c17e85d500ae0b243b78ef30bfa0c24189cb031a6a2832184c25115c90bf6385920c82970b8c56e89ff022a052a17dc00b0b610bde408855a85b30a743858539004611e2164c0b50591015e14e802300161c2c235805705b241b2171c99f12b626443ab898e82e327fc0b8899085ab0a7401182d8859312cc79442a38b3a1644113429d8e16002c6ca848908d619b4273829d01f2230c1fe429d8a4615e4011870b084d04f67a7813d23bd0a660618d5084e7045c260831d0271099e02c802a84c3125c240811a84bb10340084259977218245f4420f880e03e484c41c5838a3d6a105c09d005507860f0824b049e2d220f0ca6104a229fa0c5c1c910a905ee94291ea82a7120403f4129888a110420683d0804f10ec21f806a8017042400582d50016009c094871d15c104a60058f050fda31140948ac71fa60a72094c00b025227fc08b9007014e4d9c56e8f050fda1f44810843306923d7456c80ff1322134421687fb054211b433882991a66114a094c4a5001604a45638abf26022b9a094d08d1e09009e005802715c20fdc42d84b515b627fc41c899115b201cc0a98add069604a20a9c4b510720fc42f980010b0e0b22013c00b004e27fc0a98ae710ba2b1c84982e71e0e3a843f68add1e0a11bc56d41538016054c57284a7004e2afc4ff41538016030c01184c1064a2b9c01389ff127245e456f40278016009c572820f03c2129c0a987ef0f1e134c0c585a30c461b0c324817d054205ec8b68623004611b427a869882f7002c4c893671dd22b1c0bd8ad88317002c0138ae5094e))) (q (q (ReplayFast.packedGroup 6 0x332224bc09d01b505c60848170890b045c13e40db8236036a23bc237044d11ce0848ae088e302740aa80bd01420a0215bc109056d0526078814885ef00240d3860305ed0e567128ea50c123aaa061c0c3072901960618064825b030c096414b8186052a1c1c0c3070511be061929c80ef030c03b4273818609ca151c0c3054502ce06180b286c7030c1b1409b8186026a22ec0c30a190096061802485a7030c1694433818620c20aec0c302b910be0618fdc885b030c2b742c381860b0a211c0c312710a5e06182968837030c54b4417818612121fec0c31cd10ec606192de8743030c6e843918186398a1b3c0c31c090d8606186e08697030c36d433d81861b7a18dc0c31c190c660618e6e85ef030c73c42f58186353a113c0c3044d075e0618bca83a3030c66f41cf81862e4a0e3c0c31c1106fe0618e068377030c68f41b98186319a0d7c0c31cd5069e0618e708347030c73d41938186383a0c3c0c31cb105fe4f3807112cd004e2368571002505ce9eb87768287030c6a4411f86a61d22001c0c3000502968838165055a047a047cd931bbe392465a8cdb230e391a043c51b0352106201fc57706320cf2004c0f90186023c65b80871c16050c1088de101160d9c0608c7d007e39cc0048e6d1a9a1bf473b861f02120ffc1e480a51b8e015464087750e7602bc09d81588287030c01f8e73010e382c0478cb706ce089c04a821b1b3a35340608c7d0dfa39dc30f8109179a2f3c07c840306b20e041ba8123026204ac0088e6d1cbe385466e81bb0e4624bc3668510811f030c01f8e730dfa0d9c73b861f01f24402043c0c3011e31f401f8e73045a37840438dc7043236740d3823309de32da047c0c3010e371c06182191b3a00ec01f8e73045a37845e68bcf046632dc04784ef0352050c736408f8186367471f81a509dd021e061803f046239ca01fc0c31cce030c0b9817f1c1600fc0438dc7039e074c71f8e6d1cae0bd410888130f161c9c28b8e751bb6064c9a7408782fe061c2ea8173042208fa01fc0c3007e31f40bf8e0b05ee021c6e392a30ee21edc0b9831b018601140c18f311e6e39b472f8fb51ce9021e0618173008a480c73a808f05ee0424043812b01f2480466e8f3114c2104472f408f818600fc63e817f1c16030465b82f71cae05cc0228063012204240b182f51c7e1bf40ac83eb112e051201fc0c302e605fc2ea803f03d60e44194403f818606fc6e381b900b205fc70581a31bc216340b9803f0baa023c278835906ea39b41c88e5f0a3206ba0dfc0a502e506e6061817f034637840b9803f1c16021c65b808b2592371c0e891ed0a3e0d641ba8e6d1cbe14648b588031e4645ba0d1c21102e505fe10c8172810f05cc10c8173010e17541088242810f030c0b9808718fa030c0bf82191c1505fe06181a1038e3cd4736408782e606840434173818636740d1836702e605fc63e8059018606845e68bcf09e239b40d481bf0696371a0bfc0c30372069c0eb41738186068c1b3817302fe31f402c8e0b1b3a1c8472f852702b61db43f5858706b20e048b58e6c82ff030c1b0817f1b8d0d8606181a302e608d4113417f818605cc70583671b3a05fc9514173818636740b98c7d06ce068c1178dc722ea05fe3b8876506c105ce06181a300b20d9c0b98e6d03e213c20b9c0c31b3a146c0d181730ec6030c117822b1b8e05fc6f043678186399a0ebce0b045e371a0d1c0c3196e075c70581a3018231f21b0c0c31dc2056c73685eb1cbd068e00581a2869702dc71f41a38186399c06181d71c1636740d181a106c2077c02e8e6d0a3603e43908e5f02b61db43f5916b06b20d2a1b0c0c30346068465b8d9d1b8e01548b187710eca030c0ad8e5f07760dd41a5c6fd0805068e06181d71c1632dc6ce89f71b8e01540d191630ee21d940ad8e5f06ea02121a3c67108a5075e0618cb71b3a2f345e7834b18fa00ec1068de10efa1dfc788872d1cce075c1b08dc7171a47bc05b8e6d06ea38fc28d8e5f037e00e475f41d7818606840eb834686c3030c8b381a9011239b21a5c06d018632dc6ce8c7d1cce08346f0877d0efe3c447708e6d0bd6116472f4347a2ce371a18dc12b19b90c26295836685ef030c6a642ef8186352a15ac60906510abe0618544827b04f4157412f825e0d2a157d147055e30fc61642af838222e2133c03b0122099a0e6c1cd1d6a3acc3028e2884370ec414a4213888e155415a41cda6ae38ac30186091c5906766758ced0c0633a2032c4ff0a1617340a54017802e086c1094017802e015c0ce8b1906523e2c4da8a0e802f0674338846b1f160bbc1948023039a068412682a900e211fc506938b140a027403282af002e0d82157c2ef1f1607340d0807105520ca4126847f033a28349c58a0500ca19c415783ed00020b7c21a42af80e2068423583a10846021491584e5137a3222032c4b5237601940428a011ab6281a0e6cf8b039a275c10dc023001a4d2a0e6c329136a06743388f8b06520bbc5068a5305ca0acc18481cd04aa38420e6cf8b141a0ca45538b0305ca0fb4578807309464f1c0e68c84842706744cf832900ae26847c5895b12d609349e141cd89ca30620cec057033906c645f934d05fd02d638a80b505660ff45518256833b12d4194800b0046030c2358715207a4dfc20b82df083609240e685a30436) (ReplayFast.packedGroup 6 0xd3c085432388da042a03cc2eb0a9500d601a8078863b07cc04441dd82ca0772186cf6f1f3611f43e483a885170d4c99142818a02324a0c0c1810e2e07041f3426788824922131c583021502d601180b484430fe408541d987e6042a03dc28d056d004e2e18544800f017c0b1804d0a7642640038d7700f63cc4630865b083e11741a18f530c8e088463080130cb6108c0b181d9023e4e4a110c2d705260d82061c0c3001101ee03d804d01db4184798407b82c614ec84c804d1aee001c232865b08ba1a7a02fc2210082017c79d853706820da41bc8d2b09820abc03d80ed01a63c4c131812b09d1098e15786af010a05643388262810b008c18e407b8442010402f8f3b0a6e0abc24a84c1085e0d041b4837909f611bc011809f013a021403d802b0e2a056480d829b0ce209b2042c2210082017c79d8537055e1abc24c834106d213e427b8d2b1ad2488c80583df00ba002c19485ff075a01de106824680bf196c20f84b904420d84359848f013a008c18a805b00be01dc0428f910b6501de25c822106c20274011831500ba0104074826702560a0403b86af069635a403d871303b20d7c201826285130a2c1444221a7a60da41ba8041044235dc6158d690cb6145c011854f06461234351809d0619153e2328f67004608842a782b700f612342e085b28a2f0884232854f0cb612f2246c48d091e12445cb851589a2132c0ac43898712042c2e58c5a87730ee496245019d4e0d6c74a44ed87763cea250ceb308cf32641ad8e9a885311148a54027804e145434f43ed87da042a156c4dd1c31098e8738d5284bb081409b419181aa064434f8eff218d064623380ec82f714dc1e941378a161404283822709da10a42a784f902f6049c09b8191055a103425084d11e5d05ee12e8227026205ea12ec0a1044e164c2ca82a30a2e09742658011081a098c121425d844e16542c9851701420274285825c8943006c206915f099a3cba12ec12302b213441f5825d0941145e04f8119055b0284151819104c70ab411f41918546090a0c5c5170aee14ac1318522825f04bc0c58d8f032230d22f0cd611ac6181469245df902e042a2eec2cd14a50b9e16d82e70a55176e16689e683eb11cc26181f509e1071e0e380088ba7300c660835b198517460e683288b9f330c9ce8df68b97386c1ad8e1e886f119c4038314843710dc0404097812e086a1c5c2cb21a50c6e1c5810a851f130414743198de614220e3c1c70636182418c45c98652093c12885448b8f19b42d845c5a04e14222e1c0171491150e2a181a922191706069820a8b7f10fc18693708aff15fc2d6859c838f181430181c68b77122424e809e893f089c04d86cf093d16e61388bd90576075a2dbce43021516d603d810a831f063c19445b18016142207bc6a90c9603da2d7c50900050d361a6810a88d33fdc085427d88d2042a0c7d377031d00664f29334801f0594007801900c609f21e8c4110a19042608483d0879b04241e641e182120782037c10900dd05ce08481728b4304244e2459d821224822cdc10914c5166608488a882b304240ac458d8212219a2c5c1091641162608489028b0f042456d457f821224622bec10915b915de0848a5e8aeb042450e456f82122c6a2b6c1091681158e0848b1c8ab704245a2455582122d322a6c109169515160848a448a5704244ed452582122992291c10914cd147e08489b28a3304244dc4517821225b2288c10915c914360848ade8a130424391450582122d5227ec109143d13d60848a2289e304244ff44bf82122b9a251c109169d122e0848b1e853b307c0e0829c87630ec4758412d897604b20bdc109097e130425d84b50912087c09b85ed0652002c905930702f60cbc39184a304a204241948ae115b62b9486e8ed115ba1fb485e927b1e0e4b6c4ff417b821212ec10f84c1097e002c25a8329091612242438b0715be2c2c57a90dd04a24d4c57e8d2f014e05ec2fe872288f30e2408542c98dea0b24382853108f113769fb8d2089a742a4085c10b06510c0604e80a11a7e093605384848217042c180824d11622bb2200c5631d8d09360858fb115e2134c12682db094e0b344a343019402042c180805715d90c0626982510602134c4768af08603134c12682e11d422bac993810a849b2b24126810b82162bca13ac5ad0011093612680570601093602b840104ea134c576818f91da0b7408a82cd0d561e1c12693a91ec23c1c3ce818f0ef5135e16e81f488033ec457843019402402405384d30c022bb44428aeb0e6a100412883011f62135a180c301037e0a8411790d68217137408584f10ab22bb2278c9931d8e1fb426e84c100460ca42698993021613bc8d48aeb013a280408b809f008602f414044ef82ea31447634273804609ca26ec99309e22bc435384d301f213bc59484dd159113c6084800b0dca1c8c08580f908063592085c10b09df0bec26944dd89a6005c57444d9855201c423f410b89a60b7c085815515da13644c983291d8e4d9c3f68e3115d513664c984d30d5a2ca456444d789a60b34578410b9402134c9e182e5204646a43d382ff0216135c57640258046009226bc4d30046264c5648af1055202d4523410b8212042a051d08105d6028a269c10915b1082e050820a898f3eec19444238046108a255cc5f09ca3042251cd2d0bbe)) (q (ReplayFast.packedGroup 6 0x13600583bb008e0d04231802f0a6e3c6c095913b024e101c2f584b50102066400383bb008e0d04231802f0a6e3c6c09581270bd6132c026808109f6089c2cf8abb012e229a026c14b064d00fe30182f4800f002c04e82190f1a03e484c853b009a00bc1a888dd000e083c0b180ed032a022c28484cf0cda00fc129880723ce02cc08d8159053606ec10982e2807f0654003808b0a1219b426780ed013a03e484c853b009a00bc1a8820f02c607ec01f8209025907ee0ca80070116142433684cf01da020404e82190f1a03e484c853b009a00bc1a888dd1e62083c0b1915106ca06ec2298159025a019c0fd868b2402049c0ccce15114d022e0ca80ed010208643c680f9039a0fc488080ed01021e3407c808b04be06648a88eac84bf18247538cc322a202be0608c968117065410c82110f1a03e47158dd91966022c713918322a20ffc3c18c5f07921cec6578051015e06e609d8158832b03b404082190f1a14ec02680f9005e426446e80071e62083c265805703720fb40ca882d039a04ac091820723ce3bdc9144199998a030464c41958a76013407c802f041e3cc446e9099010203b40dc83ed06ca454426582190f1a0d440b184e5025a066445384e500ae132c040809d043208443c681a102c60a540ca81fb0d161a0c9008437024e3b0477d853f04be34246508d29271a33f212fc41b018232ac3048cac8373015c26582190f1a0d440b182e3204a139c095812323ce3bdc0878449063e047c10340ed809a03e407640e3828e0fa2069c0e30531010e0698043189d034e0dc82bb18d1001e07c80068087083462b825f060a31cc636804318e2181428b8080808731b463b85470046152c12f8c6d0c4631dc5bc8b770d221a041de8043098a0dac22980d302560274058854e8a9731b41de854b180e315c12f8c6d0c46020463b824f098a0dcc63585710f1a30b22b8c38b0d0e31d22a5c54b18d9097e636825f0f1a315c63782b518e1152e2a38c7684bf31bc62b8c2d025e152c6388609010231dc30f8c730a82097a2a7c1591829152e62b8b7916ee152c040860718e631dc04b8c150022139437986cf0a11152e3138c76860b3054636861b010217ac6358c5704a2025c5bc8b77002204ac0118c07233a0c141e88c748a8f139460a45178c5631da280c0f90b990b0e17982c289f3130c166899e89b30ffc000444b8a120c8c77643e982563b3a140c28108f10bce179881a85d305a40b382c305d20bce15d82b91bb90ba60b4816710360b0a13cce4f1c9a180c72842538046101c336843684470a241374209890a05620f9c393074e20743e5834910424b1c08541df84fa0d341ef41c58cf203fc2298f13254e10a20dec48709320d820ddc4c507fe0c8c1a6829a8357002c90741a58686042a0a1c43f089e0e1202ac745018d00b60168d1102860aec6a9403f869e1204085402d8376349400d82171ac2084467a803f005a4af43b2878900aa08e42f081aa807f06ec69282170422172400d805502ce097411c823507d2358c2f082e31a06354c2a38081034a225401f90e8837708ac02ac20d00a906de301832880ab32a400d8d2505d21724108821719ea358495d87630eca3ccc3c481b71a0601548ae81891abe07cc69e82791aa506de0a181db03be34f46af9077038906ae00d8253034b050c1798d52833f12d413e84e8803713e40d081a5085a0684111801b09f21a4c0d5401b833e006c0dd8cfe834b084427c81a5036e1a4c0ddc19f1f8233ca0dbc2110357006c7bc41a58422006c7bc8211033e006c67f869309f1067e00d819f19fa06dc677419f8356069467840e38d7e35ca00dc4f90036068479a401b89da13e4678801b1a3a06f46088b8d1a49006e27681bb09f215440d0844b01c608d4690814f09b20a1c11b819f003605b403782090dfd038e2768b8f172213e414b828701c5136615c84d889f313b469384f919fa06a467882110a011416453832889f3068427c81bb056e0a1c68d82b91a4113e627684f90a0306ec68482bb1a4113e61088cf689db093c19444d9846a27dc6518d1b0182304a0ccc671100e0662200c37b080112467c58a42891b117c76387f10ff21d443a391a10fc203bc4c3446d814e0da63c08328868b028404e824d2765017e1c2805f0215006600c8328812719e42678092856301041a28369105e3b6c340873883bb0ac40ee446582b2027a1f7c55d07dd11761ad831a888f0d24801834c885f16b4194442581f200ba211c0f915e906c60d882ff084a2112201c34d0709092e12584d888030d0c1c243fb84a20b6c20043f986460d3408543f3817a401a1f7c32b08f10f9e9f88f751d8d0f7e08591c707010c2e355830a875b12b48374357899a0d5a1d4c4472259033609180cc84c31244130438d8bb614aa14ec06d05390e1e1fd8504816712ec05940e181c215f218fc63f063d0d6602384ec860b18fc18242018a360802041c35901050d061ac834082170e340854385870a042a1c0c38702150ce619c810a86fb0fbc085437386e6042a1bac37502150cd619a810a86ef0ddc085436d86da042a1b2c365021501f603e810a866f0cdc085433b8676042a1bdc57102150dbe1b7810a86f315e4085437186fa042a1b5c36b02150da61bd810a86bf0e04085435386e2042a1a8c46502150d3e1a8810a8687) (ReplayFast.packedGroup 6 0x3402b84551e263bec281807b01ae0b0a035c127009a0d4c007840d088a0334110808106e60d941ba80071de604f40a581cd044e082c11c823700d504f62038443088a0334026800f044202041b9836506ea0d4c12a813d008e02741ac84ff025208cc0ea879302e504f624a8443239608c40b981d4824f0334026800f044202041b98375000e093c0ca8127045208c40ea827105760bda093c04d000e0dd41b98180819b013400781d9030e12d429983ed0442132c1a980070bda085c10f809d019a44ec09b813d0da6049c78d4187880e17b2033c06705223f0a0b0cfb3235d03362f6812b0246033478d86d1232904060808346827b101c24f919481f70b3413a403f85de00fc004407b84de0b0a031c59126b1009e14d8158801f018c10b807b009a0dcc03180fb077608e401385d1242a003c157800b0b89003e003807b077601341b9806301f608e41ba823503f2059c007836506a604f405e8160827b123c24a813d001a0d1a09eca4305ce0cfc19440fb800e01ec1dd8063040a059c026837306ca0dd41a980fb244e07e411b813d030e14cc19d85d10236066c37f8793091212641ab81608337018c0268375000e01ec1b980fb040a07e409e81870a6608dc2e8868303f9061e0b381dc827b018c026837506e6001c03d80fb03f208dc1dd802706ca002c1ff83e5090e12641ac85330a6e17441b0850881f70eec0b0807b004e013400783bb008e0ee479d853706e60d941be808101f60f940e381bd020903ee026807b001e018c023820302ce0dd42fe848502e6056406fcd2118320304653407b841a018a013c063041a01341ba8373000e037c0fc833500160ffc0408353001e018c1028203066e0ce403d816706ca085c01380bd01760cfc0b982e70126290a013c04d06e6001c1a98375001e018c1028203066e0ce419a807b042e17440b3800b07fe037c07684bb03f2101c1b28027030a027c0ac867d0535037e026833500160ffc003837506e6003c031820504060cdc19c807b02ce0d9411a83e5071e121c24c849b02b248b404f82170b8a06140de407b82ce08b411b829503f2002c1ff85fb0bfa0a1403d82d7020a16ba03dc4cd080e143c1bf4063809a0dcc1ba80070776018c00583ff099a0f542fd807b04aa489c897822701be14cc09e8047080e0b5c147407b80c60eec00580fb009a0dcc1b2835300f60cdc20383ff004613341ea85f70bf617f4142819b030e0bcc32286410a1e18920cdc285080e1424168837f0c8e12f41448f5280f7003c00383bb00c601ec026837506a6037c005823107fe02740118047025212140dd812d801a19c409940df8bda089a03dd101129e185c113406381f60eec007832b00c6092412a800b0336029c03d812d018e1cfc3a187cb0fe6037c53a89e314fa496c25490548377290c4eb8a4d2142293a096c3bb00160ffc0cd80bb00f601341a9802302b204b20cdc0230335009e7b3831500d6040415b80268337091c02683650776002c1ff83e50932020407d8373033614cc29b81bd0b8a06d67458e910c063a3a0cdc04d06ca0eec00583ff07ca121c1a98359067206ec0ac8297025a066c219406380c6090a0ccc37f05090646005850080c7001c1dd804d06a6089c29985ed06e603ec031416180160ffa031c091044e097411f8e3900c60c5478d86d31c323a2c74891111b4903ee00383bb009a0d4c0cc816101f609741138243047e38e404e85330bda018c18a8f1b0da6000a07dc00f02c206641dd804d06ca0d4c12a800b07fe000c26681910b8a16bc24484950932127437882c507ca112c40382e7148603ec0ac829702d2082a0c8c00b04aa003c0b0819100f605cc17392cb148506460b084c10776002c1ff804d06ca091c1f281650932126c10f8361008e06140dd846482c3066400383bb001e01341ba81910776089c30b847b0bda04f404b83ff0006057420384cd02c1066600383bb009a0d4c0cc81b504ba089c299861708f617b409e809707fe08f425c828b099a0b5c1d78f7f024e3d9a0dac1990776003c0c8c255001608cc1ff85fd004605cc76a819124c5066615d819900460eec00583ff010201341b9821f008e06ec0ac81b48377002c03d838e836b344c68a86031a2d066600383bb009a0dcc1a9825d044e090c11f8e39013a14cc2f6804700c6237418a8f670da637646c38df9222237da09ec53318c9046617c8c29036a3612007c13d009a0dcc1ba8007001e056408c413d800e01341b98375001e1ffc0c0862f00f62dbc09e836506a610a476a86830046114c0c8c0fd041501ee05e83bb07fd003e0b28191045e01ec76a8117001e082a03dc191009a0d94118822f001601ec07c83ff07ca121c24d84648323002c003804d06a60d941ba83730102093c0ca8b75025e0a340d082b680f7002c0c881a1009a0dcc1b2835300f608bc11880f9030a0ffc1f28499043e0abc2e2817080f7064409581a1009a0dcc1b2837506a6001c0978b75082e01ea0cacbbd174a07045b94191825601341b9800706ea046660f829d181904162ee854481db126c08c810481d302140ac404d8016013407c84c4809b0134299808a809b013429b808b808e1092026c04d01f2011c1a0404d81f2008c2318f1b009600bc27d804d0016023480b80e9080e132c17e812b04160d5414b82230321)))) (q (q (q (ReplayFast.packedGroup 6 0x15fc19440f781ee0ca2009c0f900250be6277832885ef0bdc19442f5872a0ca20cec19d0651019619480f900c904a6094832885e70c94194425984b20ca2093c1270651026e07c809a826b04d419442ef88560ca200fc01f06510b9e387832885b3175c19442af81f20e6214fc9e506510a7607c8d2a852f03e42d08328852b26d4194427b81f209ea148c47506510a3e6b6832882330ca407c8118851b3fac194428ba3a60ca2144c83f0651041619480f902090a16434832885072a9c1944279879e0ca20bac175065109de1ae832884eb03e478e414182820ca2137ce310651040607c81010651097e9c5832881d303a41944253a6ae0ca2128c0f92679037e19480f901bd035e19480f901ad093e07c9214819b0334194407b81f201ea123c32901f22eca0d5c0f90355090e07c923a817702ec194423f81f243ca11ed031065108de484832884670ca407c9160845f42d4194422ba1ee0ca2114cf4b0651061607c81848447181c19442218bb20ca210dc5ab0651084e2d38328841f16a4194420981f20e7a103c0f9145d080e07c8b5883fb03e42c340b181620ca20fdc60b065107e62b0832883ef03e45b041e181f229220efc0f915ed0776307832883b3184419441d581f22be20e7c02d039e40f40ac832901f240f4128802306022bda0e7c0f9039e2cbc516856916ba12343f28a76839f03e4016813b02b240f457c41cd81f240bc56541c997ee00020e3c07308f106f62208b8317c611745f941bb817a15b2017c0f9008e0d0401785371ee1069e0fe81f700ba3b6a0cdcbf700fe0d3c1c24199846600fa0cbc69305d2109a0cace2f03261afc7154043855201c402140a58996133c052418b845a00fa0c0d18f00fe2e24240417384c605be1a7831a82db18043de41658c020c620b0c60108a904f630084c4811b180404641398c020ffa097c60109b101963008064825318040f041278c020ea208cc601232904163008f2e820318049cb40e98c020f1206fc601245d035e30090ea819b18041d940bb8c023bea058c6010bfd029630085088127133c751401d9d6e069a00ac01d002a3b6a047c3790961020670e8c5f06b638a2035c4811db500fe07c800b008e003c01f802f068214dc0528306807f002c265803f00d6011c12a800f04fa020425a856909ce488c047810b07be101c8af8681100d023e1a7915e810300fc035800f069a0f74005827d090e13a427380bb008e095403f810b03be002c09586871ee1002e007802d007e002c047806b0456003c07c8047010202c410f809281631a1c8e380e91589023e01f806b0456003c058407782b200b2035c06b00ee00fa035c03f231e00fc10f82290016020412a800f012614b42a88283001e00fc00580810452087c049837702ca01ac04782ab204d024e1fe9325057637c46f786031be5023e07c800f007e002c02381650452087c06680931e76003c27484e7099600fc11485b90002087c117800b01020954003812b1ece1a2c33e868702de0ff4992808f00260aec0e48dee819b02c428480f91aee0b5c79d865b06c102c63c8800280d70c8c03540a582563dc2049c3c1095e3cea026c637043500fe007804d047e00fc10b82e2807f001c12e800f007e38e407c92130116003c1bd8067033101ee005920a809b011c026406b8aa20692026c00f009a019e095802c809b003c01f80f91e76001c0b2825d009a065c0cc404d81f2003c01f8f3b01160d440b2800704ba06642a88bbf034900fe299852d05c5003e0268373001e088404080cd00d6139403d88a704aa01ec007806b09ca019c04e80cd009a0884040837306a6024c3af803f02e6155c0824093843a441c0258023016101ee007806b09ca137c033809d019a01340ec837306ca0dd41a98007014a01ec12a8233045a1b1414b804702d204a40498d0f1aae3554680938f194d024e265817305ce47a45218101023501ee00380cd014a003c03584e500ce027402684cb06e60d941ba83530296089c0fc80470b0208e409480df05ce05cc52181010125019e066804d06e60dd4003806700f60296118847680f71ffc1c18139045a0aec08c4067809a003c110808100d61394066837306ea001c16c800f00d61394066804d04420204265837306ca0dd41a9800700ce089c1df812f0f0a0a3419f805721cd019e007806b09ca0334026822101020dcc114806703aa09c415d81ce80cf003c03584e50452011c052804d0342132c1b28353052e019c0b6845280d70334026800f044202041b9836506ea0d4c003806b00f6035c09381810452060417b81a1099609dc179816102da1a62093c0d70462060206bc081039a089c11b87fe80f701ac066804d001e088404083ed03b2132c1b98353000e12d4275807b04ba073413d80470256048c06b80570c423bea03dc04d06a6003c25a84eb1de60334110808107da07641b9824904aa01ec118804702560bdc06b8057071a04540b9818b24420b3453d40d7883e11ba03dc0cd04aa0134007822101020dcc03d83530046027403581d906ca035c29b817081af12d4275812b008e132c31280d7056e058433f829e81af0c4c13c8a4312d60a942a2407b84aa09240268353001e3bcc1f685d5045a01ec43b8d35115d01ee026836506a6003c26584b509d607641f6806b040e088409184551e26) (ReplayFast.packedGroup 6 0x37541e88cd281070a847148e2f1c3a364401c84591a5e1d8c3b4876b0e960ed410b812b072e376466c88b51b7e01a407380e503524e740678c4a80f3011c0268081000a01e47148e2f1c3a317c80a8d9103820e2c697812b19b101e6026800505f60a0403c805b01063a62026c533001e08cc026407985f6037c002828100b601e4644808383fa14347db832d0bbd01e6140822309da030403c8083245a32c466385d3198204ac1c58c9e810711ec1ed805702d901e603c8ebd1d3a36cc6b8838b025633b2040c005008e01d410c8007048e06547db85c903ce12842ef4079a02a088c9cc4075800a011c03a81710b46007415a8255032901d619185a3076203e427180d280b744ac61e80f906a1011e00280470b4610bc02d819505f607f202dc1e503de001402385a3085e034c098812b076209d434b841d063a0d8c02d81a303a209441c8405b885e083c35f8db51d3e078403a871a808f0014023805b00f208340ca40799ade3aec098812b05f633ac13a8e9b08420f4202dc04700b6092421681e9044d016e0238009000a06540f7805b056e004c9a2808906c601c427c405b808e001402d80f90761016e02380051ade2fec01186850d2e027405083b106d6009a023c0030202165c2ae82cd03fa011c2398f050fe6208c0ec805b03d2172202dc249026d014e02b84be808f04042cb85950b26132c25a80d9058501069748cd6806714cc119803e800b1a34345868f000a00cc0bd81bc8067020401985310466064401f826480671a2c346805b0102001402088ab0d1e1ca4127820d012a0a0402b821d008e00cc17b404780460ccc058812d04aa0ada019c19d008e33940198eb3094222ec75c85410a3607fc34d40338fee1dac1da80331bee0aec0da4033836e2ff474e8c9b0066014c254842f0746267c50680791631011e6d78db3036e36c2020c0230d1a1a2c347865d233a011c020842501660d3c007810a80831974091800f011606941838bed0a910016040805b004619fc345868f012e00148ce84bb0082098404c809e800b1a2c02d8081012e22ac06881ed004619fc346868b0d1e02642dd803b000a3654130809f09061204229808306860db41a680b1060d02660f6867f0d1e44fc18c4097896e008c203840b17562e1c9838bfb0fee08343b18409072e09c47918b8526da2eba040c05b0d1a1a2c3478185012e02042068407155a06f204bd13f174102560b082808103016c12a868f0d1619fc346814b007a054a02dc05b0d161a342988233009a003c0408531032216542c983d30a1e0992040c135178d016e346868b00b6003c182405b8d1a1a2c182868f0d161a3433f8097044e17441518081012a016c04c80b100ae04e204cc0a1004619fc347868b0d1a026411380950ba213341ec84811db60fb401380af9ade34bc15a8d6a81332f145f982b517f5016e01184f706660f4c8ce812b062a20b402d8133027102062e88239050206f42e8922d024604c4040831b040e0d3402b81268103020425085d3056a02ba04bc0070d161a3425b81890502064c34785d123364c740c68023035a020415a8bf5012e02620d6c68d0d1e0c6c227834f0289064e4168160831b1a2c34684b70312008c3478ead001e466c250931d06360114227834f092d062625b868b0d1a052e0c282810296058607c8206829704ac41640d18a62064204cc539000e0c5a048c179000e2e8c108809d105a132c04883f7062e09949a281d30412025c1eb8240812320b49a284e30422034437782c280c34d143c6882d008a12d4265816309c601841a5833d0a7212dc24a82d7012201fc04484810aa61742048c78d069614e40b1825680c320b42718007174601845fb817903ce07ac33b4061905a138c3c6804502c60fb41af85d1012e0184221840d041616d455540618f1a17440038ba3105a048c02284b5099600440b0848100fe05e40f38676806336441138205196638ac290819318be00c402880611b7e06b475f87631e6606340c4853f1c320ae416d8dfd061206542794061840a38ac29080950296064c2a88e19057237f4184819506960b3c05082dd05e20b6c2428e03050e285a02acd9107da09f402a80991de602fc11a823900b236fc7168c5f035a45d43b887651dc238a41b9815b1c39015605382270b4601840ec8055104d018613e83ed064a003c0488bc5178e157418d844d1de60182192c09100b23bcc05f431f89960c662408ff886270bec9e180b4819b14cc066823309a50a9617d82a900e206c2126c2c50b6104966ff8125037d081e09c800f069a177a101c34d027107de050809d049a031a05ac0b503ee0c040e541f783be015c10182a503ee4dfc10342a5816a0bec3568b290395080e0e58057016a0b8417d82a5087a40bc17f81f70f4e40f480f83ed0405075609c802c816b02d40e541cf8aba0bba05ac1cf016a03e41918139069a13342de867103aa04ec0ac8023082e003422941d5a6ce147205ac1cf0b7a075405a800f229a108c189925303c10c4e9bf851c814b0294194416d82da0ca20b2c16506510c1e439832882c3058419440fb81f60ca20dac1b506510c161f8832883e707cc194413d931a0ca207cc0f9027a0ca2046c32901f2023209cc32901f204e2180c3fb0651017e07c805e8187030c194412f865203e409742fd81f2)) (q (ReplayFast.packedGroup 6 0x27a04bc083012a16d403e8263007a11ac012804b096a055426586e509ca0fb40f180970a6a007404fc4f50ab643440a04097832210e4285811b02090256012803d01be168c2358083009612d426586e5012e13941f6837502da025404f857d00ce1a9c256808300da012c0aa822104be3db474e84ed02521d3441b852b08b61b0c0788f86813f020c03680250096055427a85250ab613b411092d8812f022c03380250dca00f404c809706f208cc080859509a61574179857c8133037c066816d007d025e235803d010e026404140878882061c1c2403d8116019c025808709ca11ac04184cb085e2fa404b82630d021a1c1588153187a00f4673850c812f019c025808709ca10bc5f4846b0106025c2ea82e3007e095404cc385089a0c7a04bc0a300fd021e033846b0106009402584b502aa132c372934507da0d7c04384f5052e15d425686a717f22fec759839304420a3412f83cb04a6044419980ba810f4d141f682e70af9020e025808300e64a44033846b0096020c0398025096a132c273800f1912021c196842f1932143404ad19d02420462043c06719120cb42a6812b2339020e033808700961394045800f085e0fb413e807f004a020c04a855d04c615dc27681d92352207a04ac31b1f6e001482b408b804a1442043c025010e022c2db826324361492045c02500fe0b9c2ad408780ce009413e807f085e12b4043808b000201c42bb826308f2042c195844f061a4d2c2b7408b84fa0d342db838104c6033464680710a8901fe03f804a810f019c256822103e60fbc179407f82aa13c2012c04b02aa13c481e800f229a143484087590eb609e42b58751004a0fb42be402580ce052420982a10c920092034c66f0ae6047a025c087009601a4045807f017a01cc0a7843f017a053c07e8451088a047403f84b509a2016c105816902ce096c17e8c6300120afc62a408b80d215f40458510810f012c7c7808708e6019c256845f0c3208ea043c06700d2155422f80b9010e1fb4089858a810f3e3c025c04b010e15f4045c0670d4e12b41c982d90f9204f2043c0690dca13d42ce855b044202b40a0901121a21cf4006880526961492041c0670d4e12b4217832307260bcc16c855d0f9220dc1d386c3065619247db831a809713c403384cd00d21b94078804b00fe0d342d8802d0646020c036835f010e10bc3538d6f0116004c37285b1008e1a8405386711c96122a045c067095a10bc22f80b909aa1fbc15080898f1e20ec031408780ce16c42aa8109094a13543388f3e810716c46128071005a2e7c0b0837b04c60de42cc83cd001a03a2025c04b010303e4016404b81e2133425a93eb0102020c06e804b1ef5020e0178ba30a1902060338073081e0cb46ad829d172a3574270803b082a01aa03fc3ed033d01a6139806905d613c2034c55904e607d2033c1fd016a019c03f81fd0046147403481de80cf01fc0dc806680ff072c03f805703fa0bec0b5824b05ca078412a82ac80ff019c0aa851c80f3008c0fb406985f6129c1a2406780d2077c033806903fa1aec03c85b1059a0a6203cc02d058a04e2034c05702d601a403ac085043901a60fe83130a39019e0fe818f0a39018e34f85c702f9011e03185350321007635d80138542011c03382af00260bec00e82cd180208da00ec2a103be0b3426340138046160402382fb00ae0a8400981cb1342256c17282ff002e1e9c7cd898e8027011c17d8057003a1a4c03382af000a0a840348013056e095431691db0d7a01d403c8ad705c220ac17f847d0f521f2c09e407985f62ca4141847f159a01b403985b680eb07340b5401380ae0acc00b8013049605aa034c2fb0a3a283c3538b29002e27f2033c01d0d2a0014895800f0976019c7b34047800a011c15081fd08e612b403a850d01ee115c76887ef0fe21d4403f84f1098601e403490c880ff07f425684730542130c03c8069021a03cc11d82b3201211b42a2406983fa01cc034407983fa0a847e8892d00e208ec159854480eb07f456284c301ba24b4176823b09e23e3c071900880d31f2c21783ad0e5e0eaa023c01d014a0014023405b807601aa026c1530336061c5f4404780ae12fc02384f1009a3e2c11d404d80461a9c0fe84ad085e19a411784710af9011e02b84bf008e408c11d40478d061a5415980470a1a130c22d82b30a8a03c402b84bf054201c4086804ba3521d32023c5450986101c6c08ac50096054c038800f00010076002804700ea020402681ab003a3aec6d88d6f0762003c02d8e9b08b21dac1da8069025633aa034ce9b082201a40fc846703da2932026c075008e00140268ebb032a0ec417d800f00b602bc74d850d025621ba026c005008e01d4040804d00f2020c03682a105f613b403f8be51d323a7c5f183911b52085474a876d03fa02dc3f583ab1b9e021c3e68ef509f101fe00280470102013403c808305f601fc6d5805b05aa36d41e88cd080ff001402380750102013403c808309da0bec10b80a100da080401c815b0ec61dac3b68f331e460ed43f5808b0662103c03f812b072e09fc044939d1d0603143a38829010e07ea03fc331081e02547fe807f03b635ac20c8d068117028404580951db63ff402d8d64812b090c197850c8117056c3b18039042e0284098812b072e3b6c1e1804f00b202242a185ce8113) (ReplayFast.packedGroup 6 0x5403382fb037e2edc7108cd7000e386c19083a3074a00dc1088dd7002a057c26481150582007c3e380ab01521d648c1877b0efe03d4395401f802a132408a932905824952009c013003b087c00e4013802a00b400f812b003a004c01f819904620b746e58e811bca32ec6d0936f19c1007e00e818b0025007600a82fb0039004e00a82fb0026007616e8e108027004c10f802d003a369c65f8e930152019c109812b041a338c1db8dea803b005416e8cbb1b423a0405484590ec63c8c10691831bc9004e00a80a705f60b7408a925a8013019c00a80fb002a1aec0d5824704ba064428980d10202007c00e800905f6386c6c68e1f0712389425a80a100720c3c00993eb0ed63b6c09583b500820cc200fc6bb0065007600a800900520bec00e801f043e18a200ec067002a002417d83ed001e0b3411b8289108215743a287fd0012027413e801d02de02fc10f815c8053023400a80670052003c17d803b007a0cb4166821f06cd00f64cc8067002a0a5400e8a068077027400484b509961aec2318ba301d6008c07681188053019c00a85d505f608f4410878f046d004e027805d0a8636ea004c01500121aec0098029003e0e82004c067005210bc00f8009043e06fa014c01500ce0bec014855d051100a600a80670d76004c217801f001200a40c885950466011c09c83e5014e03e419182fb02c2018c03686490192210c145402980ce10bc00f80090a5214c435d80f90646004c031401f859a005200ec067002a0bec11b88410e8a01e200ac0670052092400a805304aa00747d884a30a3200f4291401d8052014c124801d0b1a147c00f807b00ed007e033801f00a6007428f8511085e00a4124803b02c1007e0338053003a147c014824900da06ca00ec0670a2210bc014805304aa00540308139003e128c2cd856d099e19b4038801d061604bc19184fd009a0dbc1bc8197038a012c153848a809b019c029801f0a22018400a84a3027200a412a859b00e20074191812f0cda133c21780a10099007e033805300c204e4288842f00520954124845f00b2007c17785d50aba002c034812f119e2fdc053814324c501a603681c680c3019c288842f0052014c12a824900c201b403880730b360c8c1a6845f039e0092030c067099a1444217802900a6095400a8061094619b4162815901020c8c10f80a118422e740a9406180ce00a412481b280a70054029405982b20752014c067010610bc25686ab010a01a478287ef0f1e1b0c32480590052143202cc06700c201a422b84050106021478287ef0f1e08ac355842f00b23ec402b8159058a04e407082bd1d010186042805900ae05640338083085e12b435580691e0a1fbc3c786c30c9208ac02c8fb10026015c16280e100d609dc2948060810b016402b847300ce021419180591f62020c00986ab095a10bc02b801b1e0a15143f782630111021602c80570101020e02c8fb10a2101fe07c826302c100ee2ae803b03b101ee03384a5068901ae3368fb101ad01a602c805708e501861918062807700ec4134059802a12fa025c4cf1c8e2f2406b84530a6614a40a1404781f2080a00ac015098500ee7ab8f04803303e42348138802b005402581590076006403980f900021f945fb403b80ce005400c80f900e61184025851502b21ab402c80470076129405c86190fe21f0c7c680bd00c2175413383e307c210ec2268447090e01ac41a856280c3019c00a804b02b2006423086ad00b2011c01d84a50c3202f405c87f10f861fb4622858900e603e400e8a43022e14543738431010a447c1348069021e158a02cc067002a088442982910915011e03380150ada15bc2528618803b06840e4401980ce007400c803b094a011c1fa8a42808f019c01d84ed007b01c40d9403b802a11ca00cc01d002a012c0ac811720120fcc05380190b3615b42768071053e499200cc369003215da012c10b001e0c6a00ec2630646009400a804b02b2045c372801d0982058423c805f07f21104093800a803b144403380150096056408b86e50d7610bc25686a7003a16c4191826300c61a8432484510d8620dc42082d91eae424484e856c804b16d4036801500960564012803a8043008420680d50536202c323866f09620a4c16881790a7900ee76a80230415009600a804b02b2029c0a380250e7a1d0c14f87f31d8e06ea012c1171f52054200ac083004a012c01e803b09ca023400a80a11db60d5402c8087008d0056033803b0096020c01e84e5001e02345fb801508d6009425a84cb024604ac050919b1db60d5402c8061123e2fec2a6806b1016007412a866b01220c0c0d3406180ce11ac01d804b010600f4272800f0256466c5fb81a1004a10bc10d854d058e0cb4030839109e636a201dc0670106012c01e8bf7034201ec265802508d612d4273807f012e02540aa82550076030c03581a70cfa19c400382f5011608ec61e84f10a1a1b04196830c812f019c0128be717d2096421782c680ff1a04343803b00d6075c5f5851080f7020c01e8bf7002a009403d807f03e20c0c0f5825c80ff01fc04a808b08d6025c20a869e812f019c35384ad0b4619242b386c2812b0094043c01d0a2100f62358083004a012c25a815509961b9401e809504c601f42da80970132021c1c28403089a0954032811b020a14c42bd801d0566))) (q (q (ReplayFast.packedGroup 6 0x2c432801d10e9002e0458085068900260008009001600747d889a08017001c042886500f5002609c89c70002001c4d48081011a02147d889d101561ab4110826f0cd20c8c83d881f069207742ae805e800f0004042800526fe008c9b381f70e7a01ec62289d1012a271a001c003027605640008007005a000c09c93271131001e001899a800b3ec4000400380ae005c4c7902313410006020800700060014000812b005d0006002800300e6001c005801104aa2fdc00084e51912023c004401180160014042800700060024047911680170014003812b174500160018073000e12d49f5800f001600242038463227644ac002801104aa2fdc02180528023001c25a93eb010a132c00184ab0cfa016a005c007096a4fac00780850006023c04880291a45002604280070006015c02c80a9002e01a2003c007000600ec042814c800f00fc045800301f200b4042815901120d12001c01b0016015c003801f000e002c0018031004a026400b8026800f0094005808500060044003805d0162005c03c4007804a0044005800700da021404b80ad02ae005c05940078012095400d80250066001c0058085010e010c03880050002003c27280cb0e821d440838c8901263272003c0090036095401280070067002c001806b0066025c02b804e804b002c00180450096025c02b8060800f002410f800b033e003c003808500e202bc0438c211816306c06580050e82308c3a887bb020d006e03a800a8013001c005827d00ca097404e8039004a040411380a1001205542c240098036002c01a8085001100e600d800700720d3c22780030016132c25a825d00ca082c11f80a1013a021491e822503220514113858500dd00e601a806500160214081801b0013002426e4035800e002c13e84b509ce003c275808518be38746c880550a4e32cc095805120fa00e401a91db000a380a01cc03905962b0a003c00b0432001c02b801b001609f47798067010a386200dc0170015001e10c800702c6002c13e84b50006015c00d869308f200940b784e5088202843c6811b024e141200dc003001608640318057000e021400d84e50712386c34391db0306024c0248cd68037002c042800300363044035804d009e025c04c84910169018e02b800702c609f425a84cb02ee0c44131817308f2009408d84e508821e3405d85048023015c005c063018216c405280030272004404d800b018605942fa85b904f5018e06083230b62000c09c80110802031401180c708f20e041318379089e0aac966803b00a601041f38062818f000c09c80c10b6219b419180a50022095410685b90631031606085b10cda0c8c0528003027200443498479070a07b42208318818708b400540c1800604e400881af041a1e42008c0110137000c0ea40118022000c0428139037e085c06140118006021409c8bbb1c4e2ee404e80c5013600440b282e30d260302062c1bf0422030e6eb82bb1c21005615280148183049400a404380860052004c0090a5e005205fc301002902e60d88014816f0be400a40b5801205fa033c00921a1005e00a801700cd02ce0048386816340bc00a40af8b1e0052055c067051e0052054d0850029028e0e18014813f2ca400a4099850a005204bc283002902560ba80148127002432840919ab6019a047c32d00cd02361c98066811712940334089801221c2043c2a90029021617d801481070b7400a408185b6005203cc009166501ae0048a7a80d3002459b406380122b52030c00913a901760048b6280b300245b240538012294a027c009150d01360048976809700244e440458012259a020c009133d00fe00489ce807b0b7c00a403785fe0052019c00913cd00c60048a30804f002450b401f801228f2001c0150006004c17d83ed003e009c01885b102c201b401b80cb0e7a3c1c00a832305f60d342fe82dd022a496c053813f04ce03bc0494031802a0bec0ac8d2e804f0274050801f00ca0fac9b2401f80ce0054004801307da000c00f821904aa028417d84cd02b2009c01b81b3139e2a0419181610302092c3368b6a804f004c1f6800300da058200fc00300260fb40b0806700120054036801305f60fb4162936704aa06cc4e78b6b0b4a10d454040038062004c1f680330006007c0134031802a0194013811700260dc41af82fb07da0d3405e82c50b622f149168131101604040188045013a023c14d403b80122c42019c02700260fb412640278076095400480150076086404e80a10066004c1b8835f0aba0fb41a684cd007e28dc4a58a81007a099c9ac808f08a6009c2df89cf25561a4c021403f807e019c00480150aba0bec9a9834d0366129426d87f3104608a41cd84930fda3c1c02084d710e1010600a801306e20d34266808f08a603bc3bd403f802a019c00482fb02fe06ca01dc00900260fb401d803704c605fa01dc55d007a098c01d403d80ce0054004801305f60fb42ea81dd103e209c2af8f571e0a17f45b5403b80ca0274050803300260dc41a684cd04ce4d6404784530b7e0912019c01500ce002400982fb07da029c06393530e7a28dc78393288027002401d8013141a00cc01dc0bd0142008c1ce4037802a002403382fb036628da019d03d00ed00a612a8bf6803f005400484f9162209542468a52803b34340334013805a04ac00e80130432) (ReplayFast.packedGroup 3 0x12cc0004003800600140048007017e2c4a003c007000a2b5a004c003010a001c004803d0d5a0054521800d00fe01b405c80a30f72000c0008009000e00f435680151486003407c807f0b6a008c09c809d00fa00ac1318323008e003c00584c1022e02f41f5802101b50036001800700262b4405b8acc801700042608007086634cc136826b0aca145428386430c8a003411f400980060214356809e800f002400380ff0006021493180a71a7d0026004800b149d003600c80128017000c0428005010e01c41e38037007a2c4a004c7e5000f01dc0ac86710046105c00680188007000c4ad800126fe00244cd8007058a)) (q (ReplayFast.packedGroup 1 0x60008003000a001c01e808300120ba41648a0e800b000c0008715000a0004001820d0586005c169400980061c5400040078006021415640058006) (ReplayFast.packedGroup 0 0x80750005))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28238 : (runProg 6 (evenMask 217) (s28238,get4 s28238 0) p28238).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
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
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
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
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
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
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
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
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h26 h29 h40 h64 h70 h76 h78 h87 h90 h95 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u93 := (R u29 Z1466 29)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s28238 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3774,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1065 u22 22) u23 23),(R (R Z5238 u26 26) u90 90),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R Z2100 u72 72),(R Z6742 u40 40),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2840,Z7647,Z2840,Z2840⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z4204 u26 26) u90 90),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1377,Z5410,Z1377,Z1377⟩,⟨(R u45 Z2312 45),(R (R Z6857 u40 40) u95 95),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3083 124),(R (R Z7804 u40 40) u95 95),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4468 u26 26) u90 90),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R Z1651 u16 16) u64 64),(R (R Z5634 u26 26) u90 90),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2511 113),(R (R Z7312 u16 16) u95 95),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R u124 Z3291 124)⟩,⟨⟨Z932,(R (R Z4958 u22 22) u76 76),Z932,Z932⟩,⟨Z1882,(R Z6025 u64 64),Z1882,Z1882⟩,⟨Z2673,Z7408,Z2673,Z2673⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3827,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u70 Z1138 70),Z5273,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z2206,(R Z6775 u16 16),Z2206,Z2206⟩,⟨Z2876,(R Z7674 u40 40),Z2876,Z2876⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(R (R Z4261 u26 26) u90 90),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1413,(R Z5447 u22 22),Z1413,Z1413⟩,⟨Z2329,(R Z7056 u16 16),Z2329,Z2329⟩,⟨(R u124 Z3103 124),(R Z7833 u40 40),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R u78 Z698 78),Z4582,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5670,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2529 49),(R (R Z7335 u16 16) u95 95),(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R u124 Z3309 124)⟩,⟨⟨Z989,(R (R (R Z4990 u26 26) u76 76) u90 90),Z989,Z989⟩,⟨Z1943,(R (R Z6292 u16 16) u64 64),Z1943,Z1943⟩,⟨(R u113 Z2726 113),(R (R Z7462 u40 40) u95 95),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3878,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z1197 87),(R Z5317 u22 22),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u107 Z2232 107),Z6797,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u113 Z2928 113),(R Z7740 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u8 Z359 8),(R (R (R Z4320 u22 22) u26 26) u90 90),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u29 Z1475 29),(R Z5502 u22 22),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z7157 u64 64),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,Z3177⟩,⟨⟨(R Z748 u16 16),Z4680,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1779,Z5769,Z1779,Z1779⟩,⟨(R u49 Z2576 49),(R Z7358 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3394⟩,⟨⟨Z1005,(R Z5029 u76 76),Z1005,Z1005⟩,⟨(R u70 Z1987 70),Z6478,(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2773,Z7526,Z2773,Z2773⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z4070 u26 26) u76 76) u90 90),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1240,Z5376,Z1240,Z1240⟩,⟨(R u43 Z2251 43),(R Z6833 u40 40),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z2997 u90 90),Z7779,(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨Z474,(R (R Z4432 u26 26) u90 90),Z474,Z474⟩,⟨Z1578,(R (R Z5612 u26 26) u90 90),Z1578,Z1578⟩,⟨Z2478,(R (R Z7266 u40 40) u95 95),Z2478,Z2478⟩,Z3209⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4928 u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1862 u40 40),Z5837,(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨Z2647,(R (R Z7384 u16 16) u40 40),Z2647,Z2647⟩,Z3467⟩,⟨⟨Z1026,Z5202,Z1026,Z1026⟩,⟨Z2046,(R (R Z6626 u64 64) u95 95),Z2046,Z2046⟩,⟨(R Z2810 u23 23),Z7601,(R Z2810 u23 23),(R Z2810 u23 23)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3799,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1122,(R (R Z5242 u26 26) u90 90),Z1122,Z1122⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6758 u40 40),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2853,Z7655,Z2853,Z2853⟩⟩,⟨⟨Z194,Z4216,Z194,Z194⟩,⟨Z1389,(R (R (R Z5431 u22 22) u26 26) u90 90),Z1389,Z1389⟩,⟨(R u109 Z2316 109),(R Z6868 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3090 124),(R Z7809 u95 95),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R Z587 u16 16),Z4486,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1666,(R (R Z5639 u26 26) u90 90),Z1666,Z1666⟩,⟨(R u113 Z2516 113),(R Z7320 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R u124 Z3295 124)⟩,⟨⟨(R Z957 u23 23),(R (R Z4962 u22 22) u76 76),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1886,(R Z6234 u16 16),Z1886,Z1886⟩,⟨(R u49 Z2682 49),Z7424,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3832,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z1175 87),Z5283,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u43 Z2216 43),Z6780,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2882,(R Z7681 u64 64),Z2882,Z2882⟩⟩,⟨⟨(R u8 Z302 8),Z4274,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1430,(R Z5453 u22 22),Z1430,Z1430⟩,⟨(R u45 Z2334 45),(R (R Z7062 u16 16) u40 40),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u45 Z3111 45),(R Z7837 u40 40),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u78 Z703 78),Z4600,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5679,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2549 113),(R Z7339 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3320⟩,⟨⟨Z993,(R Z4997 u76 76),Z993,Z993⟩,⟨(R (R Z1965 u6 6) u40 40),Z6332,(R (R Z1965 u6 6) u40 40),(R (R Z1965 u6 6) u40 40)⟩,⟨Z2745,(R Z7473 u64 64),Z2745,Z2745⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3882,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1201,(R (R Z5344 u26 26) u90 90),Z1201,Z1201⟩,⟨(R u107 Z2236 107),Z6802,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2946,(R Z7756 u40 40),Z2946,Z2946⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),(R Z4346 u22 22),(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨(R u29 Z1490 29),(R (R Z5589 u26 26) u90 90),(R u29 Z1490 29),(R u29 Z1490 29)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7176 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R Z3182 u64 64)⟩,⟨⟨Z772,Z4696,Z772,Z772⟩,⟨Z1784,Z5775,Z1784,Z1784⟩,⟨(R u49 Z2590 49),(R (R Z7364 u16 16) u40 40),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3413⟩,⟨⟨Z1009,(R Z5040 u76 76),Z1009,Z1009⟩,⟨Z1996,(R Z6546 u40 40),Z1996,Z1996⟩,⟨Z2779,(R Z7538 u64 64),Z2779,Z2779⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4084 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1278 u26 26),Z5382,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u107 Z2273 107),(R Z6840 u95 95),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u43 Z3018 43),(R Z7784 u40 40),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4440 u26 26) u90 90),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u29 Z1585 29),(R (R Z5617 u26 26) u90 90),(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨Z2483,(R Z7286 u64 64),Z2483,Z2483⟩,(R Z3234 u64 64)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4936 u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1867,Z5865,Z1867,Z1867⟩,⟨(R Z2653 u60 60),(R Z7389 u16 16),(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3493⟩,⟨⟨Z1030,Z5207,Z1030,Z1030⟩,⟨Z2077,(R Z6658 u40 40),Z2077,Z2077⟩,⟨(R u87 Z2817 87),(R (R Z7611 u64 64) u95 95),(R u87 Z2817 87),(R u87 Z2817 87)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3813,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u70 Z1127 70),Z5248,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z2175,(R Z6767 u16 16),Z2175,Z2175⟩,⟨(R (R Z2866 u40 40) u64 64),(R (R Z7661 u40 40) u95 95),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z4232,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1400,(R (R (R Z5436 u22 22) u26 26) u90 90),Z1400,Z1400⟩,⟨(R u109 Z2321 109),(R Z6872 u40 40),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3095 124),(R (R Z7816 u64 64) u95 95),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z618,Z4508,Z618,Z618⟩,⟨Z1670,(R (R Z5645 u26 26) u90 90),Z1670,Z1670⟩,⟨(R u113 Z2521 113),(R (R Z7326 u16 16) u40 40),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3299⟩,⟨⟨(R Z962 u23 23),(R (R (R Z4981 u26 26) u76 76) u90 90),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1890,(R Z6248 u16 16),Z1890,Z1890⟩,⟨(R u113 Z2708 113),(R Z7433 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3559⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3861,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 Z1181 87),Z5296,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u43 Z2222 43),(R Z6785 u95 95),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2888,Z7701,Z2888,Z2888⟩⟩,⟨⟨(R u87 Z340 87),Z4292,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u124 Z1446 124),(R Z5483 u22 22),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2357 109),(R Z7081 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 Z3137 109),(R (R Z7842 u40 40) u64 64),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u78 (R u70 Z712 70) 78),Z4620,(R u78 (R u70 Z712 70) 78),(R u78 (R u70 Z712 70) 78)⟩,⟨Z1755,Z5686,Z1755,Z1755⟩,⟨(R u113 Z2553 113),(R Z7344 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3325⟩,⟨⟨Z997,(R Z5013 u76 76),Z997,Z997⟩,⟨(R u70 Z1973 70),Z6406,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R Z2756 u22 22),(R Z7485 u64 64),(R Z2756 u22 22),(R Z2756 u22 22)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3886,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u8 Z1221 8),(R (R Z5348 u26 26) u90 90),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u107 Z2240 107),(R Z6812 u40 40),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R Z2972 u26 26) u60 60),(R Z7767 u64 64),(R (R Z2972 u26 26) u60 60),(R (R Z2972 u26 26) u60 60)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4365 u22 22),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u78 Z1559 78),(R (R Z5593 u26 26) u90 90),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7201 u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3189⟩,⟨⟨(R Z776 u95 95),Z4716,(R Z776 u95 95),(R Z776 u95 95)⟩,⟨(R u107 Z1819 107),Z5784,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2605 113),(R (R Z7369 u16 16) u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3434⟩,⟨⟨Z1018,(R Z5050 u76 76),Z1018,Z1018⟩,⟨(R Z2021 u40 40),(R Z6597 u64 64),(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z2784,Z7558,Z2784,Z2784⟩,Z3680⟩⟩,⟨⟨⟨(R u8 Z158 8),(R Z4114 u76 76),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R (R Z1305 u90 90) u93 93),Z5389,(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R u45 Z2300 45),Z6844,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z7790 u64 64),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4448 u26 26) u90 90),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1626,(R (R Z5623 u26 26) u90 90),Z1626,Z1626⟩,⟨(R u49 Z2495 49),(R Z7295 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3238⟩,⟨⟨(R Z906 u22 22),(R Z4944 u76 76),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1874,Z5976,Z1874,Z1874⟩,⟨(R u124 Z2662 124),(R (R Z7396 u16 16) u64 64),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3500⟩,⟨⟨Z1034,(R Z5214 u22 22),Z1034,Z1034⟩,⟨Z2083,Z6678,Z2083,Z2083⟩,⟨(R u87 Z2822 87),(R Z7619 u40 40),(R u87 Z2822 87),(R u87 Z2822 87)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3820,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u70 Z1133 70),Z5257,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z2201,(R (R Z6771 u16 16) u95 95),Z2201,Z2201⟩,⟨Z2870,(R (R Z7666 u64 64) u95 95),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z232 65),Z4240,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1409 u95 95),(R (R (R Z5441 u22 22) u26 26) u90 90),(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨(R u109 Z2325 109),(R Z6880 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3099 124),(R Z7826 u64 64),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4558,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R Z1674 u95 95),(R (R Z5652 u26 26) u90 90),(R Z1674 u95 95),(R Z1674 u95 95)⟩,⟨(R u49 Z2525 49),(R (R Z7331 u16 16) u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3304⟩,⟨⟨Z970,(R (R (R Z4985 u26 26) u76 76) u90 90),Z970,Z970⟩,⟨(R u109 Z1918 109),(R (R Z6272 u16 16) u40 40),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2718 113),(R Z7455 u40 40),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3581⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3874,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1190 87),Z5308,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u107 Z2226 107),(R Z6792 u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2892,(R (R Z7722 u40 40) u64 64),Z2892,Z2892⟩⟩,⟨⟨Z344,Z4312,Z344,Z344⟩,⟨(R u29 Z1467 29),(R Z5497 u22 22),(R u29 Z1467 29),(R u29 Z1467 29)⟩,⟨(R u109 Z2361 109),(R Z7144 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3153 u93 93),(R Z7850 u64 64),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨(R u78 Z720 78),Z4644,(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1772,Z5700,Z1772,Z1772⟩,⟨(R u113 Z2557 113),(R (R Z7354 u16 16) u95 95),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3357⟩,⟨⟨Z1001,(R Z5020 u76 76),Z1001,Z1001⟩,⟨Z1981,(R Z6470 u40 40),Z1981,Z1981⟩,⟨Z2764,Z7502,Z2764,Z2764⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4056 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z1231 87),Z5362,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u43 Z2244 43),Z6820,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 Z2983 124),(R (R Z7775 u64 64) u95 95),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4422 u26 26) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1567 u90 90) u93 93),(R (R Z5608 u26 26) u90 90),(R (R Z1567 u90 90) u93 93),(R (R Z1567 u90 90) u93 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7237 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3205⟩,⟨⟨(R (R Z828 u72 72) u76 76),(R (R Z4922 u22 22) u76 76),(R (R Z828 u72 72) u76 76),(R (R Z828 u72 72) u76 76)⟩,⟨Z1837,Z5822,Z1837,Z1837⟩,⟨(R u113 Z2617 113),(R (R Z7374 u16 16) u95 95),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3462⟩,⟨⟨Z1022,Z5196,Z1022,Z1022⟩,⟨Z2028,(R (R Z6606 u40 40) u95 95),Z2028,Z2028⟩,⟨Z2795,(R Z7577 u64 64),Z2795,Z2795⟩,Z3707⟩⟩,⟨⟨⟨Z165,Z4192,Z165,Z165⟩,⟨Z1365,Z5396,Z1365,Z1365⟩,⟨(R u45 Z2308 45),(R Z6850 u40 40),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u107 Z3044 107),(R Z7795 u64 64),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4456 u26 26) u90 90),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1646 u16 16),(R (R Z5630 u26 26) u90 90),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2507 113),(R Z7303 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3260 u95 95)⟩,⟨⟨Z922,(R Z4951 u76 76),Z922,Z922⟩,⟨Z1878,Z5992,Z1878,Z1878⟩,⟨(R u124 Z2668 124),Z7401,(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3510⟩,⟨⟨Z1038,(R Z5220 u22 22),Z1038,Z1038⟩,⟨Z2092,(R Z6697 u64 64),Z2092,Z2092⟩,⟨(R u87 Z2831 87),(R Z7631 u64 64),(R u87 Z2831 87),(R u87 Z2831 87)⟩,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3793,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u87 Z1071 87),(R (R Z5239 u26 26) u90 90),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R Z2101 u72 72),(R Z6747 u64 64),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2841,(R Z7651 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R Z190 u72 72),Z4206,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1383,Z5411,Z1383,Z1383⟩,⟨(R u109 Z2313 109),(R Z6858 u95 95),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3085 124),(R (R Z7805 u40 40) u95 95),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R Z559 u76 76),Z4474,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1662,(R (R Z5636 u26 26) u90 90),Z1662,Z1662⟩,⟨(R u113 Z2512 113),(R (R Z7314 u16 16) u40 40),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3292⟩,⟨⟨(R Z933 u90 90),(R (R Z4959 u22 22) u76 76),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1883,(R Z6026 u64 64),Z1883,Z1883⟩,⟨(R u124 Z2674 124),(R Z7410 u64 64),(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3829,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u70 Z1140 70),Z5275,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u43 Z2212 43),(R Z6777 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2878,(R Z7675 u40 40),Z2878,Z2878⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(R (R Z4262 u26 26) u90 90),(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1418,(R Z5448 u22 22),Z1418,Z1418⟩,⟨(R u45 Z2330 45),(R Z7057 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 Z3104 124),(R Z7834 u40 40),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R u78 (R u70 Z699 70) 78),Z4584,(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5671,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2530 49),(R Z7336 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3314⟩,⟨⟨Z990,(R Z4993 u76 76),Z990,Z990⟩,⟨Z1949,Z6296,Z1949,Z1949⟩,⟨Z2734,(R Z7463 u95 95),Z2734,Z2734⟩,Z3601⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3879,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R (R u87 Z1198 87) u95 95),(R (R Z5340 u26 26) u90 90),(R (R u87 Z1198 87) u95 95),(R (R u87 Z1198 87) u95 95)⟩,⟨(R u107 Z2233 107),(R Z6798 u95 95),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u113 Z2934 113),(R (R Z7742 u40 40) u95 95),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R u8 (R Z374 u6 6) 8) u16 16),(R Z4322 u22 22),(R (R u8 (R Z374 u6 6) 8) u16 16),(R (R u8 (R Z374 u6 6) 8) u16 16)⟩,⟨(R u29 Z1477 29),(R Z5505 u22 22),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7166 u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z749 u16 16),Z4688,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1780,Z5770,Z1780,Z1780⟩,⟨(R u49 Z2579 49),(R Z7360 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3395⟩,⟨⟨Z1006,(R Z5034 u76 76),Z1006,Z1006⟩,⟨(R u70 Z1988 70),Z6482,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2774,(R Z7530 u64 64),Z2774,Z2774⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4072 u26 26) u76 76) u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1242,Z5377,Z1242,Z1242⟩,⟨(R u107 Z2269 107),Z6835,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2999,(R Z7781 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R Z481 u14 14),(R (R Z4434 u26 26) u90 90),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1579,(R (R Z5613 u26 26) u90 90),Z1579,Z1579⟩,⟨Z2479,(R Z7272 u40 40),Z2479,Z2479⟩,Z3210⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4929 u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1863 u40 40),Z5852,(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R Z2650 u60 60),(R (R Z7385 u16 16) u40 40),(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3488⟩,⟨⟨Z1027,Z5203,Z1027,Z1027⟩,⟨Z2047,(R Z6650 u64 64),Z2047,Z2047⟩,⟨(R Z2811 u23 23),(R Z7604 u64 64),(R Z2811 u23 23),(R Z2811 u23 23)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3800,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1123,(R (R Z5243 u26 26) u90 90),Z1123,Z1123⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6764 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R Z2861 u40 40) u64 64),Z7656,(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R u1 Z206 1),Z4220,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1390,(R (R (R Z5433 u22 22) u26 26) u90 90),Z1390,Z1390⟩,⟨(R u109 Z2317 109),(R Z6869 u40 40),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3091 124),(R (R Z7811 u64 64) u95 95),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R Z588 u16 16),Z4488,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1667,(R (R Z5641 u26 26) u90 90),Z1667,Z1667⟩,⟨(R u113 Z2517 113),(R Z7321 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R u124 Z3296 124)⟩,⟨⟨(R Z958 u23 23),(R (R Z4964 u22 22) u76 76),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1887,(R Z6238 u16 16),Z1887,Z1887⟩,⟨(R u49 Z2688 49),Z7425,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3842,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z1177 87),Z5285,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u43 Z2217 43),Z6781,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2883,(R Z7684 u64 64),Z2883,Z2883⟩⟩,⟨⟨(R u8 Z305 8),Z4280,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R (R Z1435 u26 26) u60 60),(R Z5474 u22 22),(R (R Z1435 u26 26) u60 60),(R (R Z1435 u26 26) u60 60)⟩,⟨(R u45 Z2335 45),(R Z7063 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7838 u40 40),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u78 (R u70 Z708 70) 78),Z4604,(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨Z1731,Z5680,Z1731,Z1731⟩,⟨(R u113 Z2550 113),(R Z7340 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3321⟩,⟨⟨Z994,(R Z5000 u76 76),Z994,Z994⟩,⟨(R (R Z1966 u6 6) u40 40),(R Z6346 u64 64),(R (R Z1966 u6 6) u40 40),(R (R Z1966 u6 6) u40 40)⟩,⟨Z2746,(R (R Z7478 u40 40) u64 64),Z2746,Z2746⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3883,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u8 Z1218 8),(R (R Z5345 u26 26) u90 90),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u107 Z2237 107),Z6803,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2952,(R (R Z7758 u40 40) u64 64),Z2952,Z2952⟩⟩,⟨⟨(R (R (R u8 (R Z379 u6 6) 8) u16 16) u40 40),(R Z4348 u22 22),(R (R (R u8 (R Z379 u6 6) 8) u16 16) u40 40),(R (R (R u8 (R Z379 u6 6) 8) u16 16) u40 40)⟩,⟨Z1519,(R (R Z5590 u26 26) u90 90),Z1519,Z1519⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7180 u16 16) u95 95),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R Z3184 u64 64)⟩,⟨⟨(R Z773 u95 95),Z4702,(R Z773 u95 95),(R Z773 u95 95)⟩,⟨(R u43 Z1789 43),Z5777,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2591 49),(R Z7365 u16 16),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3417⟩,⟨⟨Z1010,(R Z5045 u76 76),Z1010,Z1010⟩,⟨(R Z2017 u40 40),(R Z6578 u40 40),(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2780,(R (R Z7540 u40 40) u95 95),Z2780,Z2780⟩,Z3672⟩⟩,⟨⟨⟨Z139,(R Z4088 u76 76),Z139,Z139⟩,⟨(R (R Z1301 u90 90) u93 93),Z5383,(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R u124 (R u107 Z2274 107) 124),Z6841,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R (R Z7786 u40 40) u64 64),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4442 u26 26) u90 90),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u29 Z1588 29),(R (R Z5618 u26 26) u90 90),(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨Z2484,(R Z7289 u64 64),Z2484,Z2484⟩,(R Z3235 u64 64)⟩,⟨⟨Z883,(R (R (R Z4939 u26 26) u76 76) u90 90),Z883,Z883⟩,⟨Z1869,Z5868,Z1869,Z1869⟩,⟨(R Z2654 u60 60),(R (R Z7391 u16 16) u64 64),(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3495⟩,⟨⟨Z1031,(R (R (R Z5209 u22 22) u26 26) u90 90),Z1031,Z1031⟩,⟨Z2078,(R Z6666 u40 40),Z2078,Z2078⟩,⟨Z2818,(R Z7612 u40 40),Z2818,Z2818⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3816,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u70 Z1129 70),Z5251,(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z2176,(R Z6768 u16 16),Z2176,Z2176⟩,⟨Z2867,(R Z7662 u95 95),Z2867,Z2867⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z4234,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1401,(R (R (R Z5437 u22 22) u26 26) u90 90),Z1401,Z1401⟩,⟨(R u109 Z2322 109),(R (R Z6873 u40 40) u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3096 124),(R Z7819 u40 40),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u45 Z633 45),Z4510,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1671,(R (R Z5646 u26 26) u90 90),Z1671,Z1671⟩,⟨Z2522,(R Z7327 u16 16),Z2522,Z2522⟩,(R u124 Z3301 124)⟩,⟨⟨(R u87 Z967 87),(R (R (R Z4982 u26 26) u76 76) u90 90),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u45 Z1892 45),(R Z6258 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2712 113),(R Z7447 u40 40),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3561⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 Z1184 87),Z5297,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u43 Z2223 43),(R Z6787 u40 40),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2889,(R Z7704 u64 64),Z2889,Z2889⟩⟩,⟨⟨Z341,Z4296,Z341,Z341⟩,⟨(R u124 Z1448 124),(R Z5492 u22 22),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u109 Z2358 109),(R Z7117 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 Z3139 109),(R Z7845 u64 64),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u78 Z713 78),Z4628,(R u78 Z713 78),(R u78 Z713 78)⟩,⟨Z1756,Z5691,Z1756,Z1756⟩,⟨(R u113 Z2554 113),(R (R Z7345 u16 16) u95 95),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3327⟩,⟨⟨Z998,(R Z5016 u76 76),Z998,Z998⟩,⟨Z1975,Z6414,Z1975,Z1975⟩,⟨(R Z2757 u22 22),(R Z7487 u64 64),(R Z2757 u22 22),(R Z2757 u22 22)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3906,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1223 u22 22) u23 23),(R (R Z5350 u26 26) u90 90),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨(R u107 Z2241 107),Z6813,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u124 Z2973 124),(R Z7769 u95 95),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4367 u22 22),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1560,(R (R Z5594 u26 26) u90 90),Z1560,Z1560⟩,⟨Z2435,(R Z7214 u64 64),Z2435,Z2435⟩,Z3195⟩,⟨⟨(R u78 Z806 78),Z4720,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R u107 Z1827 107),Z5785,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2612 113),(R (R (R Z7371 u16 16) u40 40) u95 95),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3437⟩,⟨⟨Z1019,(R Z5052 u76 76),Z1019,Z1019⟩,⟨Z2022,(R Z6598 u64 64),Z2022,Z2022⟩,⟨Z2786,(R Z7560 u64 64),Z2786,Z2786⟩,Z3682⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z4116 u76 76),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R Z1306 u93 93),Z5390,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u45 Z2301 45),Z6845,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3037 107),Z7791,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4450 u26 26) u90 90),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1627,(R (R Z5624 u26 26) u90 90),Z1627,Z1627⟩,⟨(R u49 Z2500 49),(R Z7297 u16 16),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3239⟩,⟨⟨(R Z907 u26 26),(R Z4945 u76 76),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1875,Z5982,Z1875,Z1875⟩,⟨(R u124 Z2663 124),(R (R Z7397 u16 16) u64 64),(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3501⟩,⟨⟨Z1035,(R Z5216 u22 22),Z1035,Z1035⟩,⟨Z2086,(R Z6686 u64 64),Z2086,Z2086⟩,⟨(R u87 Z2823 87),(R Z7620 u40 40),(R u87 Z2823 87),(R u87 Z2823 87)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3823,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1134,Z5269,Z1134,Z1134⟩,⟨Z2202,(R Z6772 u16 16),Z2202,Z2202⟩,⟨Z2872,(R Z7667 u40 40),Z2872,Z2872⟩⟩,⟨⟨(R u65 Z239 65),Z4246,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1410,(R (R (R Z5442 u22 22) u26 26) u90 90),Z1410,Z1410⟩,⟨(R u109 Z2326 109),(R Z6882 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3100 124),(R Z7829 u64 64),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4560,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R Z1675 u95 95),Z5665,(R Z1675 u95 95),(R Z1675 u95 95)⟩,⟨(R u49 Z2526 49),(R Z7332 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3305⟩,⟨⟨(R u87 Z979 87),(R (R (R Z4986 u26 26) u76 76) u90 90),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u109 Z1930 109),(R Z6274 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2719 113),Z7456,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3583⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3875,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u87 Z1193 87),Z5309,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u107 Z2228 107),Z6793,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2893,(R Z7733 u95 95),Z2893,Z2893⟩⟩,⟨⟨(R u87 Z345 87),(R (R (R Z4317 u22 22) u26 26) u90 90),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u29 Z1468 29),(R Z5498 u22 22),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R Z7146 u40 40) u95 95),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3158,(R Z7851 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z724,Z4646,Z724,Z724⟩,⟨Z1773,Z5701,Z1773,Z1773⟩,⟨(R u113 Z2558 113),(R Z7355 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3388⟩,⟨⟨Z1002,(R Z5023 u76 76),Z1002,Z1002⟩,⟨(R u70 Z1982 70),(R Z6472 u40 40),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2769,(R Z7506 u40 40),Z2769,Z2769⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4060 u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z1232 87),Z5373,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u43 Z2246 43),(R Z6823 u40 40),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u124 Z2984 124),(R Z7776 u40 40),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z455,(R (R Z4423 u26 26) u90 90),Z455,Z455⟩,⟨(R u29 Z1573 29),(R (R Z5609 u26 26) u90 90),(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z7251 u40 40),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3206⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4924 u26 26) u76 76) u90 90),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1853,Z5828,Z1853,Z1853⟩,⟨Z2626,(R (R (R Z7376 u16 16) u64 64) u95 95),Z2626,Z2626⟩,Z3463⟩,⟨⟨Z1023,Z5198,Z1023,Z1023⟩,⟨Z2032,(R Z6610 u95 95),Z2032,Z2032⟩,⟨Z2801,Z7584,Z2801,Z2801⟩,Z3708⟩⟩,⟨⟨⟨Z177,(R (R Z4201 u26 26) u90 90),Z177,Z177⟩,⟨Z1368,Z5401,Z1368,Z1368⟩,⟨(R u45 Z2309 45),Z6851,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u107 Z3045 107),(R Z7796 u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4462 u26 26) u90 90),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z5631 u26 26) u90 90),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2508 113),(R (R Z7306 u16 16) u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R Z3261 u95 95)⟩,⟨⟨Z928,(R (R (R (R Z4953 u22 22) u26 26) u76 76) u90 90),Z928,Z928⟩,⟨Z1879,(R Z6006 u40 40),Z1879,Z1879⟩,⟨(R u124 Z2669 124),Z7402,(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3517⟩,⟨⟨Z1040,(R Z5221 u22 22),Z1040,Z1040⟩,⟨(R Z2097 u72 72),(R Z6698 u64 64),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R u87 Z2832 87),(R Z7632 u64 64),(R u87 Z2832 87),(R u87 Z2832 87)⟩,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3794,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u87 Z1072 87),(R (R Z5240 u26 26) u90 90),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6748 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2844,Z7653,Z2844,Z2844⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z4208,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1385,Z5414,Z1385,Z1385⟩,⟨(R u109 Z2314 109),(R (R Z6862 u64 64) u95 95),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3087 124),(R (R (R Z7807 u40 40) u64 64) u95 95),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z579,Z4480,Z579,Z579⟩,⟨Z1663,(R (R Z5637 u26 26) u90 90),Z1663,Z1663⟩,⟨(R u113 Z2513 113),(R Z7315 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3293⟩,⟨⟨(R Z934 u90 90),(R (R Z4960 u22 22) u76 76),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1884,(R Z6166 u64 64),Z1884,Z1884⟩,⟨Z2677,Z7418,Z2677,Z2677⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3830,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u70 Z1141 70),Z5276,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R u43 Z2213 43),(R (R Z6778 u16 16) u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2879,(R Z7676 u40 40),Z2879,Z2879⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),(R (R Z4263 u26 26) u90 90),(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨Z1419,(R Z5449 u22 22),Z1419,Z1419⟩,⟨(R u45 Z2331 45),(R Z7059 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3105,(R Z7835 u40 40),Z3105,Z3105⟩⟩,⟨⟨(R u78 Z700 78),Z4588,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5675,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2531 49),(R (R Z7337 u16 16) u40 40),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3317⟩,⟨⟨Z991,(R Z4994 u76 76),Z991,Z991⟩,⟨Z1960,Z6302,Z1960,Z1960⟩,⟨Z2736,(R (R Z7467 u64 64) u95 95),Z2736,Z2736⟩,Z3613⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3880,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R (R u87 Z1199 87) u95 95),(R (R Z5342 u26 26) u90 90),(R (R u87 Z1199 87) u95 95),(R (R u87 Z1199 87) u95 95)⟩,⟨(R u107 Z2234 107),(R Z6800 u40 40),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u113 Z2937 113),(R (R Z7747 u64 64) u95 95),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R (R u8 (R Z375 u6 6) 8) u16 16) u40 40),(R Z4324 u22 22),(R (R (R u8 (R Z375 u6 6) 8) u16 16) u40 40),(R (R (R u8 (R Z375 u6 6) 8) u16 16) u40 40)⟩,⟨(R u29 Z1480 29),(R Z5508 u22 22),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7169 u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R Z3180 u64 64)⟩,⟨⟨Z750,Z4690,Z750,Z750⟩,⟨Z1781,Z5772,Z1781,Z1781⟩,⟨(R u49 Z2587 49),(R (R Z7361 u16 16) u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3397⟩,⟨⟨Z1007,(R Z5035 u76 76),Z1007,Z1007⟩,⟨(R u70 Z1989 70),(R Z6490 u64 64),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2775,Z7534,Z2775,Z2775⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4074 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1253 u72 72),Z5380,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u107 Z2270 107),(R Z6838 u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u43 Z3011 43),(R Z7782 u40 40),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R Z4436 u26 26) u90 90),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1582,(R (R Z5615 u26 26) u90 90),Z1582,Z1582⟩,⟨Z2481,(R Z7277 u64 64),Z2481,Z2481⟩,Z3211⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4931 u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1864,Z5862,Z1864,Z1864⟩,⟨Z2651,(R (R (R Z7387 u16 16) u40 40) u64 64),Z2651,Z2651⟩,Z3489⟩,⟨⟨Z1028,Z5204,Z1028,Z1028⟩,⟨Z2048,(R Z6652 u64 64),Z2048,Z2048⟩,⟨(R Z2812 u23 23),(R (R Z7606 u40 40) u95 95),(R Z2812 u23 23),(R Z2812 u23 23)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3810,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u70 Z1124 70),(R (R Z5245 u26 26) u90 90),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6765 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R Z2864 u40 40) u64 64),Z7657,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R u1 Z211 1),Z4222,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1394,(R (R (R Z5434 u22 22) u26 26) u90 90),Z1394,Z1394⟩,⟨(R u109 Z2319 109),(R Z6870 u40 40),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3093 124),(R Z7812 u95 95),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z590 u16 16),Z4492,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1668,(R (R Z5642 u26 26) u90 90),Z1668,Z1668⟩,⟨(R u113 Z2518 113),(R Z7323 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R u124 Z3297 124)⟩,⟨⟨(R Z959 u23 23),(R (R Z4965 u22 22) u76 76),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1888,(R Z6242 u16 16),Z1888,Z1888⟩,⟨(R u49 Z2694 49),(R Z7428 u40 40),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3553⟩⟩,⟨⟨⟨Z35,Z3847,Z35,Z35⟩,⟨(R u87 Z1178 87),Z5290,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u43 Z2218 43),Z6783,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2885,(R Z7686 u64 64),Z2885,Z2885⟩⟩,⟨⟨(R u8 Z309 8),Z4284,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R (R Z1437 u26 26) u60 60),(R Z5475 u22 22),(R (R Z1437 u26 26) u60 60),(R (R Z1437 u26 26) u60 60)⟩,⟨(R u45 Z2337 45),(R Z7064 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7839 u40 40) u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u78 Z709 78),Z4608,(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1742,Z5682,Z1742,Z1742⟩,⟨(R u113 Z2551 113),(R Z7341 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3322⟩,⟨⟨Z995,(R Z5001 u76 76),Z995,Z995⟩,⟨(R (R Z1967 u6 6) u40 40),Z6384,(R (R Z1967 u6 6) u40 40),(R (R Z1967 u6 6) u40 40)⟩,⟨Z2748,Z7480,Z2748,Z2748⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3884,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1219,(R (R Z5346 u26 26) u90 90),Z1219,Z1219⟩,⟨(R u107 Z2238 107),(R Z6805 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R Z2970 u26 26) u60 60),(R Z7762 u64 64),(R (R Z2970 u26 26) u60 60),(R (R Z2970 u26 26) u60 60)⟩⟩,⟨⟨Z406,(R Z4350 u22 22),Z406,Z406⟩,⟨(R u29 Z1523 29),(R (R Z5591 u26 26) u90 90),(R u29 Z1523 29),(R u29 Z1523 29)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7184 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3185⟩,⟨⟨(R Z774 u95 95),Z4704,(R Z774 u95 95),(R Z774 u95 95)⟩,⟨(R u107 Z1815 107),Z5781,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2602 113),(R Z7366 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3432⟩,⟨⟨Z1016,(R Z5046 u76 76),Z1016,Z1016⟩,⟨(R Z2018 u40 40),Z6586,(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2781,(R Z7541 u95 95),Z2781,Z2781⟩,Z3674⟩⟩,⟨⟨⟨Z141,(R Z4100 u76 76),Z141,Z141⟩,⟨(R (R Z1302 u90 90) u93 93),Z5385,(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z6842 u40 40),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7787,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4444 u26 26) u90 90),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1591,(R (R Z5620 u26 26) u90 90),Z1591,Z1591⟩,⟨(R u49 Z2490 49),(R Z7291 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3236 u64 64)⟩,⟨⟨(R (R Z904 u22 22) u26 26),(R Z4942 u76 76),(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨Z1870,Z5871,Z1870,Z1870⟩,⟨(R u124 Z2659 124),(R Z7392 u16 16),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3496⟩,⟨⟨Z1032,(R Z5210 u22 22),Z1032,Z1032⟩,⟨Z2080,(R (R Z6672 u40 40) u64 64),Z2080,Z2080⟩,⟨(R u87 Z2820 87),(R Z7617 u64 64),(R u87 Z2820 87),(R u87 Z2820 87)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3817,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1130,Z5252,Z1130,Z1130⟩,⟨Z2177,(R Z6769 u16 16),Z2177,Z2177⟩,⟨Z2868,(R Z7663 u95 95),Z2868,Z2868⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z4236,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R Z1407 u95 95),(R (R (R Z5438 u22 22) u26 26) u90 90),(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨(R u109 Z2323 109),Z6875,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3097 124),(R (R Z7822 u40 40) u64 64),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4512,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1672 u95 95),(R (R Z5648 u26 26) u90 90),(R Z1672 u95 95),(R Z1672 u95 95)⟩,⟨(R u49 Z2523 49),(R Z7328 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R u124 Z3302 124)⟩,⟨⟨(R u87 Z968 87),(R (R (R Z4983 u26 26) u76 76) u90 90),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u45 Z1899 45),(R Z6266 u16 16),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2713 113),Z7448,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3868,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 Z1186 87),Z5303,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u43 Z2224 43),Z6788,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2890,(R Z7708 u95 95),Z2890,Z2890⟩⟩,⟨⟨(R u87 Z342 87),Z4308,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u124 Z1457 124),(R Z5494 u22 22),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z7131 u40 40),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u109 Z3143 109),(R Z7847 u64 64),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),Z4632,(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨Z1768,Z5693,Z1768,Z1768⟩,⟨(R u113 Z2555 113),(R (R Z7352 u16 16) u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3328⟩,⟨⟨Z999,(R Z5017 u76 76),Z999,Z999⟩,⟨(R u70 Z1976 70),(R Z6418 u95 95),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R Z2759 u22 22),(R Z7488 u64 64),(R Z2759 u22 22),(R Z2759 u22 22)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3926,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z1228 87),(R (R Z5351 u26 26) u90 90),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2242,Z6814,Z2242,Z2242⟩,⟨(R u124 Z2975 124),(R (R Z7770 u40 40) u95 95),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4368 u22 22),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u78 Z1561 78),(R (R Z5596 u26 26) u90 90),(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z7226 u64 64),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3197⟩,⟨⟨(R u78 Z807 78),Z4732,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R u107 Z1828 107),Z5788,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2613 113),(R (R Z7372 u16 16) u95 95),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3439⟩,⟨⟨Z1020,(R Z5056 u76 76),Z1020,Z1020⟩,⟨Z2025,(R Z6599 u64 64),Z2025,Z2025⟩,⟨Z2787,(R Z7566 u64 64),Z2787,Z2787⟩,Z3683⟩⟩,⟨⟨⟨(R u8 Z160 8),(R Z4118 u76 76),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1360,Z5392,Z1360,Z1360⟩,⟨(R u45 Z2306 45),Z6846,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u107 Z3041 107),Z7792,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4452 u26 26) u90 90),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1630,(R (R Z5626 u26 26) u90 90),Z1630,Z1630⟩,⟨(R u49 Z2505 49),(R (R Z7301 u16 16) u40 40),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3248⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R Z4947 u76 76),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1876,Z5984,Z1876,Z1876⟩,⟨(R u124 Z2665 124),Z7398,(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3505⟩,⟨⟨Z1036,(R Z5217 u22 22),Z1036,Z1036⟩,⟨Z2087,(R Z6688 u64 64),Z2087,Z2087⟩,⟨(R u87 Z2828 87),(R (R Z7622 u40 40) u64 64),(R u87 Z2828 87),(R u87 Z2828 87)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3825,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u70 Z1135 70),Z5270,(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨Z2203,(R (R Z6773 u16 16) u40 40),Z2203,Z2203⟩,⟨Z2873,(R Z7672 u64 64),Z2873,Z2873⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z4248,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R Z1411 u95 95),(R Z5445 u22 22),(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨(R u109 Z2327 109),(R Z6883 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u124 Z3101 124),(R Z7831 u64 64),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u109 Z657 109),Z4568,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1676 u95 95),Z5666,(R Z1676 u95 95),(R Z1676 u95 95)⟩,⟨(R u49 Z2527 49),(R Z7333 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,(R u124 Z3307 124)⟩,⟨⟨(R u87 Z980 87),(R (R (R Z4987 u26 26) u76 76) u90 90),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u109 Z1931 109),(R Z6278 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2720 113),Z7457,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3876,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u87 Z1195 87) u95 95),Z5312,(R (R u87 Z1195 87) u95 95),(R (R u87 Z1195 87) u95 95)⟩,⟨(R u107 Z2229 107),Z6794,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u49 Z2902 49),(R Z7735 u40 40),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u87 Z346 87),(R (R (R Z4318 u22 22) u26 26) u90 90),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u29 Z1469 29),(R Z5499 u22 22),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2363 109),(R (R Z7151 u64 64) u95 95),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3165,(R Z7852 u64 64),Z3165,Z3165⟩⟩,⟨⟨(R Z746 u16 16),Z4648,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1774,Z5707,Z1774,Z1774⟩,⟨Z2574,(R (R Z7356 u16 16) u40 40),Z2574,Z2574⟩,Z3392⟩,⟨⟨Z1003,(R Z5027 u76 76),Z1003,Z1003⟩,⟨(R u70 Z1985 70),Z6474,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2770,Z7507,Z2770,Z2770⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4062 u22 22) u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1234 87),Z5374,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u43 Z2247 43),Z6824,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u124 Z2986 124),Z7777,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z459,(R (R Z4424 u26 26) u90 90),Z459,Z459⟩,⟨(R u29 Z1575 29),(R (R Z5610 u26 26) u90 90),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z7261,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3207⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4925 u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1858 u40 40),Z5830,(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨Z2628,(R (R Z7382 u16 16) u64 64),Z2628,Z2628⟩,Z3464⟩,⟨⟨Z1024,Z5199,Z1024,Z1024⟩,⟨Z2043,(R Z6614 u95 95),Z2043,Z2043⟩,⟨Z2804,(R Z7587 u64 64),Z2804,Z2804⟩,Z3716⟩⟩,⟨⟨⟨Z183,(R (R Z4202 u26 26) u90 90),Z183,Z183⟩,⟨Z1369,Z5403,Z1369,Z1369⟩,⟨(R u45 Z2310 45),Z6852,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u124 Z3079 124),(R (R Z7802 u64 64) u95 95),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4464 u26 26) u90 90),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R Z5632 u26 26) u90 90),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2509 113),(R Z7308 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R Z3262 u95 95)⟩,⟨⟨(R Z930 u90 90),(R (R Z4954 u22 22) u76 76),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1880,(R Z6008 u40 40),Z1880,Z1880⟩,⟨(R u124 Z2671 124),(R Z7403 u95 95),(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3519⟩,⟨⟨Z1041,(R (R Z5235 u26 26) u90 90),Z1041,Z1041⟩,⟨(R Z2098 u72 72),(R Z6705 u64 64),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R u87 Z2833 87),(R Z7642 u64 64),(R u87 Z2833 87),(R u87 Z2833 87)⟩,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3795,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1093 u93 93),(R (R Z5241 u26 26) u90 90),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6754,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2847,(R Z7654 u40 40),Z2847,Z2847⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z4214,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1388,Z5417,Z1388,Z1388⟩,⟨(R u109 Z2315 109),(R Z6863 u40 40),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3089 124),(R Z7808 u95 95),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R Z586 u16 16),Z4484,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1664,(R (R Z5638 u26 26) u90 90),Z1664,Z1664⟩,⟨(R u113 Z2515 113),(R (R Z7319 u16 16) u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3294⟩,⟨⟨Z936,(R (R Z4961 u22 22) u76 76),Z936,Z936⟩,⟨Z1885,(R Z6230 u64 64),Z1885,Z1885⟩,⟨Z2681,(R Z7422 u64 64),Z2681,Z2681⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3831,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1143,Z5277,Z1143,Z1143⟩,⟨(R u43 Z2214 43),Z6779,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2880,(R (R Z7677 u40 40) u64 64),Z2880,Z2880⟩⟩,⟨⟨Z300,(R (R Z4264 u26 26) u90 90),Z300,Z300⟩,⟨Z1421,(R Z5452 u22 22),Z1421,Z1421⟩,⟨(R u45 Z2332 45),(R (R Z7060 u16 16) u95 95),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 Z3108 45),(R (R Z7836 u40 40) u64 64),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z4592,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5678,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2532 49),(R Z7338 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3318⟩,⟨⟨Z992,(R Z4996 u76 76),Z992,Z992⟩,⟨(R Z1964 u40 40),Z6304,(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨Z2737,(R Z7468 u40 40),Z2737,Z2737⟩,Z3614⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3881,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R (R u87 Z1200 87) u95 95),(R (R Z5343 u26 26) u90 90),(R (R u87 Z1200 87) u95 95),(R (R u87 Z1200 87) u95 95)⟩,⟨(R u107 Z2235 107),Z6801,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2942,(R Z7755 u40 40),Z2942,Z2942⟩⟩,⟨⟨(R (R (R u8 (R Z377 u6 6) 8) u16 16) u40 40),(R Z4336 u22 22),(R (R (R u8 (R Z377 u6 6) 8) u16 16) u40 40),(R (R (R u8 (R Z377 u6 6) 8) u16 16) u40 40)⟩,⟨(R u29 Z1489 29),(R (R Z5588 u26 26) u90 90),(R u29 Z1489 29),(R u29 Z1489 29)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7172 u64 64),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R Z3181 u64 64)⟩,⟨⟨Z755,Z4692,Z755,Z755⟩,⟨Z1782,Z5773,Z1782,Z1782⟩,⟨(R u49 Z2588 49),(R (R Z7362 u16 16) u95 95),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3399⟩,⟨⟨Z1008,(R Z5037 u76 76),Z1008,Z1008⟩,⟨Z1990,(R Z6492 u64 64),Z1990,Z1990⟩,⟨Z2778,Z7535,Z2778,Z2778⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4082 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1254,Z5381,Z1254,Z1254⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6839,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u43 Z3016 43),(R Z7783 u40 40),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R (R Z4438 u26 26) u90 90),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u29 Z1584 29),(R (R Z5616 u26 26) u90 90),(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨Z2482,(R Z7279 u40 40),Z2482,Z2482⟩,(R Z3232 u64 64)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4935 u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1866,Z5864,Z1866,Z1866⟩,⟨(R Z2652 u60 60),(R Z7388 u16 16),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3491⟩,⟨⟨Z1029,Z5206,Z1029,Z1029⟩,⟨Z2076,(R Z6654 u40 40),Z2076,Z2076⟩,⟨Z2815,(R Z7608 u95 95),Z2815,Z2815⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3811,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1125,(R (R Z5246 u26 26) u90 90),Z1125,Z1125⟩,⟨Z2155,(R Z6766 u16 16),Z2155,Z2155⟩,⟨(R (R Z2865 u40 40) u64 64),(R Z7659 u64 64),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R u1 Z213 1),Z4224,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1395,(R (R (R Z5435 u22 22) u26 26) u90 90),Z1395,Z1395⟩,⟨(R u109 Z2320 109),(R Z6871 u40 40),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3094 124),(R (R Z7814 u64 64) u95 95),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R Z591 u16 16),Z4496,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1669,(R (R Z5643 u26 26) u90 90),Z1669,Z1669⟩,⟨(R u113 Z2520 113),(R (R Z7324 u16 16) u95 95),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3298⟩,⟨⟨Z960,(R (R (R Z4979 u26 26) u76 76) u90 90),Z960,Z960⟩,⟨Z1889,(R Z6246 u16 16),Z1889,Z1889⟩,⟨(R u49 Z2700 49),Z7429,(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3555⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3854,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 Z1180 87),Z5291,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u43 Z2221 43),Z6784,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2886,(R Z7687 u64 64),Z2886,Z2886⟩⟩,⟨⟨(R Z326 u23 23),Z4286,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1444,(R Z5480 u22 22),Z1444,Z1444⟩,⟨(R u109 Z2356 109),(R (R Z7067 u16 16) u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 Z3134 109),(R (R Z7841 u40 40) u64 64),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u78 (R u70 Z711 70) 78),Z4616,(R u78 (R u70 Z711 70) 78),(R u78 (R u70 Z711 70) 78)⟩,⟨Z1754,Z5685,Z1754,Z1754⟩,⟨(R u113 Z2552 113),(R (R Z7342 u16 16) u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3324⟩,⟨⟨Z996,(R Z5012 u76 76),Z996,Z996⟩,⟨(R (R Z1969 u6 6) u40 40),(R Z6398 u64 64),(R (R Z1969 u6 6) u40 40),(R (R Z1969 u6 6) u40 40)⟩,⟨Z2751,(R Z7482 u64 64),Z2751,Z2751⟩,Z3618⟩⟩,⟨⟨⟨Z88,Z3885,Z88,Z88⟩,⟨(R u8 Z1220 8),(R (R Z5347 u26 26) u90 90),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u107 Z2239 107),Z6808,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z2971 u26 26),(R Z7765 u64 64),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4352 u22 22),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R Z5592 u26 26) u90 90),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7187 u16 16) u64 64),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3186⟩,⟨⟨(R Z775 u95 95),Z4708,(R Z775 u95 95),(R Z775 u95 95)⟩,⟨(R u107 Z1818 107),Z5782,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2603 113),(R Z7367 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3433⟩,⟨⟨Z1017,(R Z5049 u76 76),Z1017,Z1017⟩,⟨(R Z2020 u40 40),Z6588,(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2783,(R Z7551 u64 64),Z2783,Z2783⟩,Z3677⟩⟩,⟨⟨⟨Z156,(R Z4104 u76 76),Z156,Z156⟩,⟨(R Z1304 u90 90),Z5388,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u45 Z2299 45),Z6843,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7788,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z512,(R (R Z4446 u26 26) u90 90),Z512,Z512⟩,⟨Z1625,(R (R Z5621 u26 26) u90 90),Z1625,Z1625⟩,⟨(R u49 Z2491 49),(R Z7293 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3237⟩,⟨⟨(R (R Z905 u22 22) u26 26),(R Z4943 u76 76),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨Z1873,Z5972,Z1873,Z1873⟩,⟨Z2661,(R (R Z7394 u16 16) u64 64),Z2661,Z2661⟩,Z3498⟩,⟨⟨Z1033,(R Z5213 u22 22),Z1033,Z1033⟩,⟨Z2081,Z6674,Z2081,Z2081⟩,⟨Z2821,(R Z7618 u40 40),Z2821,Z2821⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3818,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u70 Z1131 70),Z5256,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z2178,(R Z6770 u16 16),Z2178,Z2178⟩,⟨Z2869,(R Z7664 u95 95),Z2869,Z2869⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z4238,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R Z1408 u95 95),(R (R (R Z5439 u22 22) u26 26) u90 90),(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨(R u109 Z2324 109),(R Z6877 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3098 124),Z7825,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4556,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R Z1673 u95 95),(R (R Z5649 u26 26) u90 90),(R Z1673 u95 95),(R Z1673 u95 95)⟩,⟨(R u49 Z2524 49),(R Z7329 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u124 Z3303 124)⟩,⟨⟨(R u87 Z969 87),(R (R (R Z4984 u26 26) u76 76) u90 90),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1913,(R (R Z6270 u16 16) u40 40),Z1913,Z1913⟩,⟨(R u113 Z2714 113),(R Z7452 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3873,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z1187 87),Z5305,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u43 Z2225 43),Z6790,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2891,(R (R Z7711 u64 64) u95 95),Z2891,Z2891⟩⟩,⟨⟨(R u87 Z343 87),Z4310,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R Z1460 u76 76) u90 90),(R Z5495 u22 22),(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨(R u109 Z2360 109),Z7141,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u109 Z3145 109),(R Z7848 u64 64),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z4636,(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1771,Z5696,Z1771,Z1771⟩,⟨(R u113 Z2556 113),(R Z7353 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3339⟩,⟨⟨Z1000,(R Z5019 u76 76),Z1000,Z1000⟩,⟨(R u70 Z1979 70),(R Z6469 u40 40),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2762,Z7496,Z2762,Z2762⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4054 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u87 Z1229 87),Z5353,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u43 Z2243 43),Z6819,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2978,(R Z7772 u95 95),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4421 u26 26) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u78 Z1565 78),(R (R Z5597 u26 26) u90 90),(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z7232 u40 40),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3199⟩,⟨⟨(R u78 Z819 78),(R Z4921 u76 76),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1833,Z5800,Z1833,Z1833⟩,⟨(R u113 Z2616 113),(R (R Z7373 u16 16) u95 95),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3460⟩,⟨⟨Z1021,(R (R Z5195 u26 26) u90 90),Z1021,Z1021⟩,⟨Z2026,(R Z6600 u64 64),Z2026,Z2026⟩,⟨Z2789,(R Z7572 u40 40),Z2789,Z2789⟩,Z3684⟩⟩,⟨⟨⟨Z161,Z4190,Z161,Z161⟩,⟨Z1361,Z5395,Z1361,Z1361⟩,⟨(R u45 Z2307 45),(R Z6847 u64 64),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u107 Z3042 107),(R Z7793 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4454 u26 26) u90 90),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1636,(R (R Z5627 u26 26) u90 90),Z1636,Z1636⟩,⟨(R u113 Z2506 113),(R Z7302 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3258⟩,⟨⟨Z921,(R Z4950 u76 76),Z921,Z921⟩,⟨Z1877,Z5990,Z1877,Z1877⟩,⟨Z2667,Z7399,Z2667,Z2667⟩,Z3506⟩,⟨⟨Z1037,(R Z5218 u22 22),Z1037,Z1037⟩,⟨Z2089,Z6690,Z2089,Z2089⟩,⟨(R u87 Z2829 87),(R Z7626 u64 64),(R u87 Z2829 87),(R u87 Z2829 87)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3826,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u70 Z1137 70),Z5272,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z2204,(R Z6774 u16 16),Z2204,Z2204⟩,⟨Z2874,(R Z7673 u40 40),Z2874,Z2874⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z4252,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R Z1412 u95 95),(R Z5446 u22 22),(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u109 Z2328 109),(R Z7052 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3102 124),(R Z7832 u64 64),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u109 Z659 109),Z4572,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1678,Z5667,Z1678,Z1678⟩,⟨(R u49 Z2528 49),(R Z7334 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R u124 Z3308 124)⟩,⟨⟨Z986,(R (R (R Z4989 u26 26) u76 76) u90 90),Z986,Z986⟩,⟨Z1939,(R (R Z6290 u16 16) u64 64),Z1939,Z1939⟩,⟨(R u113 Z2725 113),(R Z7460 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3877,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u87 Z1196 87) u95 95),(R (R (R Z5314 u22 22) u26 26) u90 90),(R (R u87 Z1196 87) u95 95),(R (R u87 Z1196 87) u95 95)⟩,⟨(R u107 Z2230 107),Z6796,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u113 Z2924 113),Z7737,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z348 u72 72),(R (R (R Z4319 u22 22) u26 26) u90 90),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u29 Z1471 29),(R Z5501 u22 22),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z7152 u40 40),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3176⟩,⟨⟨(R Z747 u16 16),Z4676,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1778,Z5767,Z1778,Z1778⟩,⟨Z2575,(R Z7357 u16 16),Z2575,Z2575⟩,Z3393⟩,⟨⟨Z1004,(R Z5028 u76 76),Z1004,Z1004⟩,⟨Z1986,Z6476,Z1986,Z1986⟩,⟨Z2771,(R Z7511 u64 64),Z2771,Z2771⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4064 u22 22) u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1236 87),Z5375,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u43 Z2249 43),(R Z6828 u64 64),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2989,Z7778,Z2989,Z2989⟩⟩,⟨⟨Z463,(R (R Z4430 u26 26) u90 90),Z463,Z463⟩,⟨(R u29 Z1576 29),(R (R Z5611 u26 26) u90 90),(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨Z2475,(R Z7264 u64 64),Z2475,Z2475⟩,Z3208⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4927 u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1859 u40 40),Z5834,(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨Z2640,(R (R Z7383 u16 16) u40 40),Z2640,Z2640⟩,Z3465⟩,⟨⟨Z1025,Z5200,Z1025,Z1025⟩,⟨Z2044,(R Z6618 u95 95),Z2044,Z2044⟩,⟨(R Z2809 u23 23),(R Z7591 u40 40),(R Z2809 u23 23),(R Z2809 u23 23)⟩,Z3719⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R (R Z4203 u26 26) u90 90),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1371,Z5404,Z1371,Z1371⟩,⟨(R u45 Z2311 45),(R Z6855 u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u124 Z3082 124),(R (R Z7803 u40 40) u95 95),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4466 u26 26) u90 90),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5633 u26 26) u90 90),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2510 113),(R Z7310 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R Z3263 u95 95)⟩,⟨⟨(R Z931 u90 90),(R (R Z4957 u22 22) u76 76),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1881,Z6012,Z1881,Z1881⟩,⟨(R u124 Z2672 124),Z7406,(R u124 Z2672 124),(R u124 Z2672 124)⟩,Z3521⟩,⟨⟨Z1042,(R (R Z5237 u26 26) u90 90),Z1042,Z1042⟩,⟨(R Z2099 u72 72),(R Z6708 u64 64),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2834,(R Z7646 u40 40),Z2834,Z2834⟩,Z3773⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28238 ok28238)
