import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s31774 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342663) (lf 8781713122063677227050) (lf 57349)) (node (lf 57727649128485) (lf 837761899331797032) (lf 57727649128485) (lf 57727649128485)) (node (lf 11953940559313576148996) (lf 1144030865799495734) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66528037642341) (lf 7010501415318493364236) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 92918464454789) (lf 3539325) (lf 140753461166140) (lf 92918464454789)) (node (lf 16040583345) (lf 6862900447727854010392) (lf 16040583345) (lf 16040583345)) (node (lf 100949364644900102929432590) (lf 1144024264971223112) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194319) (lf 8707628892800135020558) (lf 16175194319) (lf 16175194319))) (node (node (lf 3422724115) (lf 927848736225869854) (lf 3422724115) (lf 3422724115)) (node (lf 34638441930803) (lf 1143997876692516888) (lf 34638441930803) (lf 34638441930803)) (node (lf 1728711) (lf 14966980688) (lf 1728711) (lf 1728711)) (node (lf 8523800691) (lf 127555697705016) (lf 8523800691) (lf 8523800691))) (node (node (lf 10671579283) (lf 109964249628744) (lf 10671579283) (lf 10671579283)) (node (lf 1564735) (lf 7084387486198430908456) (lf 1564735) (lf 1564735)) (node (lf 12986944728738600517712) (lf 114358336749576) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3350935) (lf 7674728330355460833316) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7158066364012550996100) (lf 3490135) (lf 8707718983484380266544) (lf 7158066364012550996100)) (node (lf 128104984289445) (lf 100065222787126) (lf 128104984289445) (lf 128104984289445)) (node (lf 13893165191) (lf 8265042167208377647162) (lf 13893165191) (lf 13893165191)) (node (lf 132506789159081) (lf 8781415867995595816972) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 9597722763) (lf 100066498052150) (lf 9597722763) (lf 9597722763)) (node (lf 1071961176328683662) (lf 756688308335345688) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 53331750395977) (lf 1008919572671742028) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129722695729) (lf 93469494558756) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10268876933) (lf 837769597188259894) (lf 10268876933) (lf 10268876933)) (node (lf 9076626847213796245654) (lf 954863187164315678) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120901657) (lf 1071979317867429924) (lf 8120901657) (lf 8120901657)) (node (lf 2056315) (lf 127557308317776) (lf 2056315) (lf 2056315))) (node (node (lf 10551960982613777367054) (lf 123156241842252) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 106115691372703) (lf 7600959370658021179432) (lf 106115691372703) (lf 106115691372703)) (node (lf 1925349) (lf 6789167505832317108232) (lf 1925349) (lf 1925349)) (node (lf 3375385) (lf 7674638259462424887334) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13221601413) (lf 3342691) (lf 8707718984583891894322) (lf 13221601413)) (node (lf 10994736881380117200906) (lf 1080969473349779520) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 119311039013001) (lf 9371954898024021098554) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040943787) (lf 8560117989505461846028) (lf 16040943787) (lf 16040943787))) (node (node (lf 43432789794827) (lf 131952335257712) (lf 43432789794827) (lf 43432789794827)) (node (lf 132504104607889) (lf 837753101628162072) (lf 132504104607889) (lf 132504104607889)) (node (lf 1080978823360086160) (lf 8855446074954330406990) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 141303419347177) (lf 129753513033766) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10268893319) (lf 864793387533336634) (lf 10268893319) (lf 10268893319)) (node (lf 12953526455) (lf 8855301933377975222302) (lf 12953526455) (lf 12953526455)) (node (lf 104576584825608356753915930) (lf 140751649767472) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1711431637323710524) (lf 8560036937906308562980) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 10773348921001831055364) (lf 14228676728) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1581121) (lf 9371954888128416448552) (lf 1581121) (lf 1581121)) (node (lf 7315726437) (lf 8707691939896383438856) (lf 7315726437) (lf 7315726437)) (node (lf 3162407) (lf 6567833617236861780010) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208417415) (lf 3252619) (lf 140750239547452) (lf 11208417415)) (node (lf 7315267621) (lf 116562058149966) (lf 7315267621) (lf 7315267621)) (node (lf 59928551710789) (lf 927847084408291392) (lf 59928551710789) (lf 59928551710789)) (node (lf 1957999) (lf 8707908114877520871436) (lf 1957999) (lf 1957999))) (node (node (lf 13892837519) (lf 116559172534296) (lf 13892837519) (lf 13892837519)) (node (lf 12416606373) (lf 1008889885857775640) (lf 12416606373) (lf 12416606373)) (node (lf 729171) (lf 14966423564) (lf 729171) (lf 729171)) (node (lf 7852679219) (lf 11811651632) (lf 7852679219) (lf 7852679219))) (node (node (lf 101715094462601) (lf 1144021520219095098) (lf 101715094462601) (lf 101715094462601)) (node (lf 94905178124558541550665754) (lf 116558836727838) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510321741) (lf 140753058463827) (lf 6510321741) (lf 6510321741)) (node (lf 9408965512754617893054) (lf 8781442902787499622436) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 15503646887) (lf 116558434271256) (lf 15503646887) (lf 15503646887)) (node (lf 1153027620231119024) (lf 864791192066850870) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16443547813) (lf 90169349013516) (lf 16443547813) (lf 16443547813)) (node (lf 3277113) (lf 855777391849996330) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1138821) (lf 3391821) (lf 7674674293757002055728) (lf 1138821)) (node (lf 57728186064937) (lf 927833891879370792) (lf 57728186064937) (lf 57728186064937)) (node (lf 1026937276696404162) (lf 1080963974181027894) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 62129453998121) (lf 8781388846397831544844) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 92919001391241) (lf 3441023) (lf 1153035866970128452) (lf 92919001391241)) (node (lf 16040419495) (lf 954849992621932568) (lf 16040419495) (lf 16040419495)) (node (lf 8781650092566125297862) (lf 927851482454802504) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203773452495) (lf 882783596854083598) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12013723795) (lf 1080953531370700830) (lf 12013723795) (lf 12013723795)) (node (lf 93696104703966975552176150) (lf 7379454321087469649950) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 2023647) (lf 15839518828) (lf 2023647) (lf 2023647)) (node (lf 16577880247) (lf 13153894460) (lf 16577880247) (lf 16577880247))) (node (node (lf 12550627467) (lf 116561654906947) (lf 12550627467) (lf 12550627467)) (node (lf 35738356211743) (lf 8264979106917989695528) (lf 35738356211743) (lf 35738356211743)) (node (lf 141302345474257) (lf 6493992579054663139336) (lf 141302345474257) (lf 141302345474257)) (node (lf 3178761) (lf 8707800041680603316260) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483101701) (lf 3318163) (lf 8560226095687728234544) (lf 2483101701)) (node (lf 101716705222793) (lf 102264245682234) (lf 101716705222793) (lf 101716705222793)) (node (lf 44535120437257) (lf 116560715415610) (lf 44535120437257) (lf 44535120437257)) (node (lf 1080992019110232232) (lf 6789194529629104635916) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 10403045515) (lf 107214867136570) (lf 10403045515) (lf 10403045515)) (node (lf 7583834161) (lf 7379517368183718068248) (lf 7583834161) (lf 7583834161)) (node (lf 12396716465226540220488) (lf 14228062284) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 13577312605488510992432) (lf 104464611000356) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14295441557) (lf 900819991971561526) (lf 14295441557) (lf 14295441557)) (node (lf 35737953558569) (lf 7084387480700872769566) (lf 35737953558569) (lf 35737953558569)) (node (lf 15101272265) (lf 1044957720237375526) (lf 15101272265) (lf 15101272265)) (node (lf 17114816755) (lf 129757942218856) (lf 17114816755) (lf 17114816755))) (node (node (lf 999903581552459918) (lf 139648916504652) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 140200686117023) (lf 116559507456040) (lf 140200686117023) (lf 140200686117023)) (node (lf 1925351) (lf 8560054936911655288840) (lf 1925351) (lf 1925351)) (node (lf 3490073) (lf 828753594928267302) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1105927) (lf 3342697) (lf 1044936275599523896) (lf 1105927)) (node (lf 3288686629) (lf 927851484065415240) (lf 3288686629) (lf 3288686629)) (node (lf 8560226109437932765320) (lf 954873085050814528) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315742797) (lf 1153022669072302092) (lf 7315742797) (lf 7315742797))) (node (node (lf 9731956875) (lf 13087408248) (lf 9731956875) (lf 9731956875)) (node (lf 11289920815357227327522) (lf 7600923333064909127704) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 942163) (lf 131955623395440) (lf 942163) (lf 942163)) (node (lf 141303419347121) (lf 101166478721066) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10671546503) (lf 102265520750650) (lf 10671546503) (lf 10671546503)) (node (lf 106115288719513) (lf 8265042151815214858270) (lf 106115288719513) (lf 106115288719513)) (node (lf 2056413) (lf 1071979319209607224) (lf 2056413) (lf 2056413)) (node (lf 14093884496544365527102) (lf 6789167521225479897124) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1368103) (lf 123158389522528) (lf 1368103) (lf 1368103)) (node (lf 35738222010417) (lf 7379535399074901999670) (lf 35738222010417) (lf 35738222010417)) (node (lf 7852630117) (lf 1062924286098374664) (lf 7852630117) (lf 7852630117)) (node (lf 3326247) (lf 7231916403891613597738) (lf 3326247) (lf 3326247)))) (node (node (node (lf 40134926082057) (lf 3449251) (lf 1071964470836232252) (lf 40134926082057)) (node (lf 4093943821) (lf 1144027564714475598) (lf 4093943821) (lf 4093943821)) (node (lf 59928551661581) (lf 116561118429248) (lf 59928551661581) (lf 59928551661581)) (node (lf 13503584177088541573222) (lf 1153051256375050252) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 114908697059469) (lf 1080971123154092056) (lf 114908697059469) (lf 114908697059469)) (node (lf 16443138213) (lf 954876380901392408) (lf 16443138213) (lf 16443138213)) (node (lf 974931) (lf 14161362986) (lf 974931) (lf 974931)) (node (lf 2007157) (lf 127555160834096) (lf 2007157) (lf 2007157))) (node (node (lf 972878684850667668) (lf 927848738507571264) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 138001528610987) (lf 9371954882630858309662) (lf 138001528610987) (lf 138001528610987)) (node (lf 1843421) (lf 140753864745076) (lf 1843421) (lf 1843421)) (node (lf 141303419248833) (lf 8560118002699601379364) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 26940786663461) (lf 1143997877900525592) (lf 26940786663461) (lf 26940786663461)) (node (lf 140750441873584) (lf 8265042165009354391606) (lf 140750441873584) (lf 140750441873584)) (node (lf 7047274567) (lf 101164465455116) (lf 7047274567) (lf 7047274567)) (node (lf 3375425) (lf 1062942977796046890) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1138823) (lf 3359055) (lf 855780690384879664) (lf 1138823)) (node (lf 101716168335525) (lf 92368641392680) (lf 101716168335525) (lf 101716168335525)) (node (lf 1026937276495052932) (lf 7600923351756606799930) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 108807456308923179341512744) (lf 747674507984289804) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 6198790635083801870468) (lf 13087211555) (lf 1153049061915164752) (lf 6198790635083801870468)) (node (lf 12819161231) (lf 6715371531134182948888) (lf 12819161231) (lf 12819161231)) (node (lf 8781650092016033906830) (lf 1144030867007455304) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974385) (lf 93468420816916) (lf 1974385) (lf 1974385))) (node (node (lf 1243006692703223812) (lf 819747502097350696) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 135802505339063) (lf 8855193846986918133790) (lf 135802505339063) (lf 135802505339063)) (node (lf 2023575) (lf 2097375) (lf 2023575) (lf 2023575)) (node (lf 1144050111280365750) (lf 15972810812) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 120956615032972) (lf 1080973874818842696) (lf 120956615032972) (lf 120956615032972)) (node (lf 69823216705591) (lf 864783492532666408) (lf 69823216705591) (lf 69823216705591)) (node (lf 1153045214564942032) (lf 8560027915313891016712) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3244301) (lf 8781713118765142343716) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630683653) (lf 3473761) (lf 8707908134668730171440) (lf 4630683653)) (node (lf 6789194545579406164104) (lf 1080966174814896186) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 99135754527523827993837576) (lf 1144016568389828666) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7315742763) (lf 8707655913298387664908) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624500363) (lf 109964250185800) (lf 13624500363) (lf 13624500363)) (node (lf 11879653521) (lf 819738703118647320) (lf 11879653521) (lf 11879653521)) (node (lf 132506252353743) (lf 1144037459110920268) (lf 132506252353743) (lf 132506252353743)) (node (lf 141303419363565) (lf 129753378816036) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 14295408773) (lf 1008906383028650038) (lf 14295408773) (lf 14295408773)) (node (lf 66524279136297) (lf 954865386187603998) (lf 66524279136297) (lf 66524279136297)) (node (lf 761931) (lf 122606955495466) (lf 761931) (lf 761931)) (node (lf 16846250171) (lf 134156257230956) (lf 16846250171) (lf 16846250171))) (node (node (lf 319523) (lf 1080977173353726030) (lf 319523) (lf 319523)) (node (lf 12819325087) (lf 954876381975134248) (lf 12819325087) (lf 12819325087)) (node (lf 1990891) (lf 7231916385199915925512) (lf 1990891) (lf 1990891)) (node (lf 3440927) (lf 882796790993616934) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2617368583) (lf 3342703) (lf 8707746009480191049784) (lf 2617368583)) (node (lf 4093992997) (lf 109960827437128) (lf 4093992997) (lf 4093992997)) (node (lf 1663051) (lf 9371846814931498893376) (lf 1663051) (lf 1663051)) (node (lf 7584194637) (lf 1044912086343712780) (lf 7584194637) (lf 7584194637))) (node (node (lf 113809185431687) (lf 819744752580083736) (lf 113809185431687) (lf 113809185431687)) (node (lf 12282388627) (lf 864774699392434200) (lf 12282388627) (lf 12282388627)) (node (lf 1990867) (lf 1144037459111116896) (lf 1990867) (lf 1990867)) (node (lf 132506789224625) (lf 114360618450986) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1253401) (lf 116561320296506) (lf 1253401) (lf 1253401)) (node (lf 12416524441) (lf 116558836367390) (lf 12416524441) (lf 12416524441)) (node (lf 1728715) (lf 17180549180) (lf 1728715) (lf 1728715)) (node (lf 141304358985919) (lf 8707628904894762926116) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 88859811120682653817520134) (lf 711652313672171544) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1441187619047702576) (lf 8855274924974350483510) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15906709733) (lf 1153035862943596552) (lf 15906709733) (lf 15906709733)) (node (lf 3162419) (lf 8781442906086034505770) (lf 3162419) (lf 3162419)))) (node (node (node (lf 79791760605869319544422404) (lf 3187075) (lf 1071971067906097212) (lf 79791760605869319544422404)) (node (lf 11879669927) (lf 139652204986494) (lf 11879669927) (lf 11879669927)) (node (lf 100344827939109294114947084) (lf 9371954901322555981888) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140203907735787) (lf 9529950222) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 114910844559501) (lf 878301993499017246) (lf 114910844559501) (lf 114910844559501)) (node (lf 16443023509) (lf 1080980469002928152) (lf 16443023509) (lf 16443023509)) (node (lf 581655) (lf 14161477688) (lf 581655) (lf 581655)) (node (lf 16443662549) (lf 17181311024) (lf 16443662549) (lf 16443662549))) (node (node (lf 1269787) (lf 1008911880586788928) (lf 1269787) (lf 1269787)) (node (lf 1126004372998078618) (lf 7084369471799921393704) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1040479) (lf 8707493781512778776584) (lf 1040479) (lf 1040479)) (node (lf 1157564758318907584) (lf 882795691481989156) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 31339370061863) (lf 864777999537930270) (lf 31339370061863) (lf 31339370061863)) (node (lf 614467) (lf 1008906378532192310) (lf 614467) (lf 614467)) (node (lf 15638257863) (lf 127552744914956) (lf 15638257863) (lf 15638257863)) (node (lf 3522881) (lf 8707718980185845383210) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204363) (lf 3490127) (lf 1062946276330930224) (lf 1204363)) (node (lf 97318121824393) (lf 900819990696493110) (lf 97318121824393) (lf 97318121824393)) (node (lf 13893181639) (lf 864793391090106426) (lf 13893181639) (lf 13893181639)) (node (lf 132506789404873) (lf 6789167508031340363788) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7379454317793767399558) (lf 107212585435160) (lf 9003074085033454960744) (lf 7379454317793767399558)) (node (lf 1071961176731369638) (lf 756688305382555672) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 62127843434573) (lf 1080973869785677896) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856913489) (lf 17181081620) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10268876947) (lf 116561320149032) (lf 10268876947) (lf 10268876947)) (node (lf 135802505322675) (lf 7084369466302363254814) (lf 135802505322675) (lf 135802505322675)) (node (lf 8120967257) (lf 1004399484933111844) (lf 8120967257) (lf 8120967257)) (node (lf 13872496543863466033208) (lf 129755123646526) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14765162636) (lf 14227701795) (lf 14765162636) (lf 14765162636)) (node (lf 12953575611) (lf 8855301938875533361192) (lf 12953575611) (lf 12953575611)) (node (lf 876647) (lf 747672308961034248) (lf 876647) (lf 876647)) (node (lf 3178773) (lf 1153055656032239652) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11074084997) (lf 3162467) (lf 9003074054247129382960) (lf 11074084997)) (node (lf 8560118009301034123400) (lf 105562780565568) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 114912455614601) (lf 116560715776058) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906726091) (lf 801717703512834060) (lf 15906726091) (lf 15906726091))) (node (node (lf 9731940491) (lf 14228414608) (lf 9731940491) (lf 9731940491)) (node (lf 16174686353) (lf 7600896311467144855576) (lf 16174686353) (lf 16174686353)) (node (lf 123709085524113) (lf 1008922878588747854) (lf 123709085524113) (lf 123709085524113)) (node (lf 132507192074417) (lf 96768163708966) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 2080563219) (lf 107214598504502) (lf 2080563219) (lf 2080563219)) (node (lf 66524816023577) (lf 7379562407478526738462) (lf 66524816023577) (lf 66524816023577)) (node (lf 679963) (lf 116010288382000) (lf 679963) (lf 679963)) (node (lf 1711434936395595868) (lf 6494001601647080685604) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1368227) (lf 123159530987616) (lf 1368227) (lf 1368227)) (node (lf 17114325175) (lf 116559507816488) (lf 17114325175) (lf 17114325175)) (node (lf 1990819) (lf 9002803816279254106120) (lf 1990819) (lf 1990819)) (node (lf 3195173) (lf 8560226090190170095654) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355786375) (lf 3482023) (lf 8781713129760258621496) (lf 13355786375)) (node (lf 7315365931) (lf 123154966773836) (lf 7315365931) (lf 7315365931)) (node (lf 15772278987) (lf 1080969471202000960) (lf 15772278987) (lf 15772278987)) (node (lf 131957302051044) (lf 140746884087820) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 10671480971) (lf 878307490654584856) (lf 10671480971) (lf 10671480971)) (node (lf 102816619585683) (lf 8265042148516679974936) (lf 102816619585683) (lf 102816619585683)) (node (lf 8117540287063797563540) (lf 1004399483054063624) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8892402629997261095088) (lf 134151828045866) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10330573028832560988180) (lf 1080966172667043898) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 34638710399027) (lf 1144001175227039774) (lf 34638710399027) (lf 34638710399027)) (node (lf 1663131) (lf 140752455188542) (lf 1663131) (lf 1663131)) (node (lf 9445881521099734106334) (lf 7010555471708161441828) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 15503532199) (lf 864774701003046936) (lf 15503532199) (lf 15503532199)) (node (lf 141300197744825) (lf 7600923349557583544374) (lf 141300197744825) (lf 141300197744825)) (node (lf 16443613413) (lf 6051171644292049518604) (lf 16443613413) (lf 16443613413)) (node (lf 3408183) (lf 828755793951522858) (lf 3408183) (lf 3408183)))) (node (node (node (lf 92919001325703) (lf 3416479) (lf 140753058463804) (lf 92919001325703)) (node (lf 12819243175) (lf 131951059992688) (lf 12819243175) (lf 12819243175)) (node (lf 61028331806735) (lf 116561654939720) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507192058063) (lf 738668408241160206) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 7674638247921714299016) (lf 878307491057238046) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1098979476094877844) (lf 1008889887468552216) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 1827033) (lf 1826876) (lf 1827033) (lf 1827033)) (node (lf 8121147507) (lf 17181327410) (lf 8121147507) (lf 8121147507))) (node (node (lf 1302683) (lf 1080969474624847936) (lf 1302683) (lf 1302683)) (node (lf 4362575931) (lf 954863187835404328) (lf 4362575931) (lf 4362575931)) (node (lf 2089183) (lf 93467615510536) (lf 2089183) (lf 2089183)) (node (lf 3252619) (lf 1071946878650122276) (lf 3252619) (lf 3252619))) (node (node (lf 57728185999399) (lf 1080950781652107294) (lf 57728185999399) (lf 57728185999399)) (node (lf 1613893) (lf 8265069186607118663734) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266164902) (lf 6272631652368769122316) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227973) (lf 8560226092389193351210) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 90117) (lf 3424585) (lf 1153051258388316202) (lf 90117)) (node (lf 31338833158153) (lf 864783497096069160) (lf 31338833158153) (lf 31338833158153)) (node (lf 11953940561512599404548) (lf 8855446061760190873654) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 66527500738633) (lf 7674584201973245181964) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 110510650499205) (lf 3359103) (lf 140753863868476) (lf 110510650499205)) (node (lf 16040468623) (lf 7084261376612771282968) (lf 16040468623) (lf 16040468623)) (node (lf 131405666967755) (lf 954876384122617928) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203773485263) (lf 1153018271159943182) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10134659219) (lf 116559172583454) (lf 10134659219) (lf 10134659219)) (node (lf 31339772796967) (lf 6715371534432717832222) (lf 31339772796967) (lf 31339772796967)) (node (lf 2023635) (lf 15571083368) (lf 2023635) (lf 2023635)) (node (lf 8523800679) (lf 129754720993336) (lf 8523800679) (lf 8523800679))) (node (node (lf 10671579275) (lf 927851487487967304) (lf 10671579275) (lf 10671579275)) (node (lf 35738356244535) (lf 7379535391378320605224) (lf 35738356244535) (lf 35738356244535)) (node (lf 1585320401457348696) (lf 127552476479496) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3482023) (lf 8560172045895129923620) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1089541) (lf 3359067) (lf 7674728336952530599984) (lf 1089541)) (node (lf 101716168319113) (lf 1144014370574942262) (lf 101716168319113) (lf 101716168319113)) (node (lf 1646665) (lf 8855337977568157040698) (lf 1646665) (lf 1646665)) (node (lf 1080992019110461640) (lf 9002776796880513089548) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10403029131) (lf 107214598701110) (lf 10403029131) (lf 10403029131)) (node (lf 1450033) (lf 9371702677753190219800) (lf 1450033) (lf 1450033)) (node (lf 62127843418185) (lf 1080977167783411788) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129722499121) (lf 96768029491236) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1253525) (lf 878304194132918326) (lf 1253525) (lf 1253525)) (node (lf 9076653869361651826838) (lf 8264961087021922041886) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101272277) (lf 140751649669156) (lf 15101272277) (lf 15101272277)) (node (lf 1040507) (lf 129756331606096) (lf 1040507) (lf 1040507))) (node (node (lf 86441664369572064459407374) (lf 123158389325900) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 140200686117047) (lf 954873083440201768) (lf 140200686117047) (lf 140200686117047)) (node (lf 1990885) (lf 765686707470549000) (lf 1990885) (lf 1990885)) (node (lf 3408153) (lf 8560081975002093977638) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11074183301) (lf 3178857) (lf 8707908135768241799218) (lf 11074183301)) (node (lf 12550758539) (lf 105562780926016) (lf 12550758539) (lf 12550758539)) (node (lf 128107132035209) (lf 9372026955618059157562) (lf 128107132035209) (lf 128107132035209)) (node (lf 16846250155) (lf 8707691942095406694412) (lf 16846250155) (lf 16846250155))) (node (node (lf 43432789794823) (lf 131954482741360) (lf 43432789794823) (lf 43432789794823)) (node (lf 1080969475564830864) (lf 9371783742546483036184) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 1080987069898670224) (lf 1080987070099226720) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132507057856721) (lf 17181229094) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12282175639) (lf 878307492936286266) (lf 12282175639) (lf 12282175639)) (node (lf 12416639145) (lf 9371810767442782191646) (lf 12416639145) (lf 12416639145)) (node (lf 1827037) (lf 140752455073840) (lf 1827037) (lf 1827037)) (node (lf 2089087) (lf 8707610890496253411364) (lf 2089087) (lf 2089087))) (node (node (lf 11342749829) (lf 139652205404286) (lf 11342749829) (lf 11342749829)) (node (lf 35738356260921) (lf 1080956277599633448) (lf 35738356260921) (lf 35738356260921)) (node (lf 7852597349) (lf 882780298319200264) (lf 7852597349) (lf 7852597349)) (node (lf 3211559) (lf 6789194546121779052586) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13356032135) (lf 3375481) (lf 936856480001851452) (lf 13356032135)) (node (lf 4094042125) (lf 1008919575893114958) (lf 4094042125) (lf 4094042125)) (node (lf 59928820162629) (lf 9371873836529263165504) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129856929871) (lf 1153049057351761932) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 7600770206283894702214) (lf 116561320017944) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12416606357) (lf 1080947480969445400) (lf 12416606357) (lf 12416606357)) (node (lf 974937) (lf 1004396184921784334) (lf 974937) (lf 974937)) (node (lf 16577896691) (lf 104465416306736) (lf 16577896691) (lf 16577896691))) (node (node (lf 101715094446217) (lf 900825489529700416) (lf 101715094446217) (lf 101715094446217)) (node (lf 94905178124558541550600218) (lf 1144030864188882974) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 794717) (lf 140753059438696) (lf 794717) (lf 794717)) (node (lf 141304358904033) (lf 1153018272636338212) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 15503515783) (lf 1008889889079164952) (lf 15503515783) (lf 15503515783)) (node (lf 140750441922744) (lf 9371810780636921724982) (lf 140750441922744) (lf 140750441922744)) (node (lf 15369543845) (lf 91268860657676) (lf 15369543845) (lf 15369543845)) (node (lf 3359035) (lf 882798990016872490) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204357) (lf 3440973) (lf 8560118009296671146032) (lf 1204357)) (node (lf 57727649128457) (lf 116559508013096) (lf 57727649128457) (lf 57727649128457)) (node (lf 954873085387358340) (lf 1144014369366933558) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 66527500509225) (lf 1153011673955860492) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 110511187435657) (lf 3473791) (lf 1153051260133146692) (lf 110511187435657)) (node (lf 12819193999) (lf 8264852997332330070040) (lf 12819193999) (lf 12819193999)) (node (lf 8191291231262545068174) (lf 1008922878186094664) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17114718439) (lf 1062927584633257998) (lf 17114718439) (lf 17114718439))) (node (node (lf 12013756563) (lf 1080971123556745246) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407757334) (lf 7600815249972386922526) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1826967) (lf 15973736558) (lf 1826967) (lf 1826967)) (node (lf 17114783975) (lf 13959299132) (lf 17114783975) (lf 17114783975))) (node (node (lf 10403094669) (lf 116561655914568) (lf 10403094669) (lf 10403094669)) (node (lf 69823350956087) (lf 8855274917277769089064) (lf 69823350956087) (lf 69823350956087)) (node (lf 9445746397716005191888) (lf 6789140484234552836104) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3227913) (lf 1153035864822644772) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630585349) (lf 3375457) (lf 8707800048277673082928) (lf 4630585349)) (node (lf 128105521225897) (lf 927843787484020794) (lf 128105521225897) (lf 128105521225897)) (node (lf 57729259970569) (lf 1008908577555447866) (lf 57729259970569) (lf 57729259970569)) (node (lf 1080992018976014504) (lf 792710504258076684) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 11476787339) (lf 105562780467235) (lf 11476787339) (lf 11476787339)) (node (lf 62126769446953) (lf 819738700165857304) (lf 62126769446953) (lf 62126769446953)) (node (lf 123709085573321) (lf 139652204838988) (lf 123709085573321) (lf 123709085573321)) (node (lf 13577312605488242360368) (lf 107763145932836) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1220741) (lf 107214598144054) (lf 1220741) (lf 1220741)) (node (lf 35737953558553) (lf 7379535385880762466334) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101272217) (lf 1071979318001647654) (lf 15101272217) (lf 15101272217)) (node (lf 17114816747) (lf 130857453863016) (lf 17114816747) (lf 17114816747))) (node (node (lf 999903581552427150) (lf 139651063988300) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12819325111) (lf 1008898681950797864) (lf 12819325111) (lf 12819325111)) (node (lf 1990887) (lf 6789194527430081380360) (lf 1990887) (lf 1990887)) (node (lf 3522841) (lf 7674674288259443916838) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1006706695) (lf 3244399) (lf 1062950674377441336) (lf 1006706695)) (node (lf 4094042155) (lf 116561655496776) (lf 4094042155) (lf 4094042155)) (node (lf 8560262138234951729288) (lf 8265042170506912530496) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129722662989) (lf 855760899175579660) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 113809185431691) (lf 139648916652158) (lf 113809185431691) (lf 113809185431691)) (node (lf 11289920813158002606098) (lf 954868684319883288) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 679955) (lf 1144046260975550576) (lf 679955) (lf 679955)) (node (lf 132507057660081) (lf 11408998442) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12282224791) (lf 107214866579514) (lf 12282224791) (lf 12282224791)) (node (lf 101717107875993) (lf 8855337962174994251806) (lf 101717107875993) (lf 101717107875993)) (node (lf 1810587) (lf 140752455139384) (lf 1810587) (lf 1810587)) (node (lf 14093884494345342271550) (lf 765702100633337892) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 10846928731713944436742) (lf 1144037463741677664) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 11806208975238779568176) (lf 837769591349788726) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7315693637) (lf 1071931485487333384) (lf 7315693637) (lf 7315693637)) (node (lf 3309867) (lf 7674638261661448142890) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9740061028098481635332) (lf 3473785) (lf 140750642249788) (lf 9740061028098481635332)) (node (lf 7315365925) (lf 123159530569824) (lf 7315365925) (lf 7315365925)) (node (lf 100344827939109294114947140) (lf 1144030866470584384) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13503521126143666995278) (lf 1153055654421626892) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 114908697059465) (lf 107212585238552) (lf 114908697059465) (lf 114908697059465)) (node (lf 12416491669) (lf 8855364980474223640600) (lf 12416491669) (lf 12416491669)) (node (lf 679959) (lf 14966669354) (lf 679959) (lf 679959)) (node (lf 8121131123) (lf 129754184122416) (lf 8121131123) (lf 8121131123))) (node (node (lf 7969822186296669536392) (lf 116561118781504) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 138001260109995) (lf 1080950780041494558) (lf 138001260109995) (lf 138001260109995)) (node (lf 1810645) (lf 6051162634893771505672) (lf 1810645) (lf 1810645)) (node (lf 141304291786976) (lf 8707691955289546227748) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 31338833174565) (lf 756691608480841758) (lf 31338833174565) (lf 31338833174565)) (node (lf 1597507) (lf 900819989085880374) (lf 1597507) (lf 1597507)) (node (lf 7047274535) (lf 9395732492) (lf 7047274535) (lf 7047274535)) (node (lf 3408193) (lf 1071950177185005610) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204359) (lf 3408207) (lf 882802288551755824) (lf 1204359)) (node (lf 92919941079177) (lf 1144006673993547816) (lf 92919941079177) (lf 92919941079177)) (node (lf 1630279) (lf 954868686601584698) (lf 1630279) (lf 1630279)) (node (lf 108807751456828358694338600) (lf 8707610877302113878028) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 7379382255801213173892) (lf 83572547674136) (lf 8781713142954398154832) (lf 7379382255801213173892)) (node (lf 16040583335) (lf 6862945483724127797272) (lf 16040583335) (lf 16040583335)) (node (lf 1712209) (lf 8855446071655795523656) (lf 1712209) (lf 1712209)) (node (lf 62129856946281) (lf 96766955749396) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 151734215417874) (lf 878304193193394216) (lf 151734215417874) (lf 151734215417874)) (node (lf 135802102669479) (lf 756691606870229022) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002143725928598) (lf 1004393987374891044) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 66528306077753) (lf 16375513148) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14765211796) (lf 109962102505544) (lf 14765211796) (lf 14765211796)) (node (lf 69823216705567) (lf 7600923341861002149928) (lf 69823216705567) (lf 69823216705567)) (node (lf 1153045214564909264) (lf 8707601867903835865096) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3244303) (lf 9003074047650059616292) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630814725) (lf 3490145) (lf 8781695110963702595632) (lf 4630814725)) (node (lf 8560118009301034123428) (lf 102264246042682) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 99135754527527676485877768) (lf 954876383183093818) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449960491) (lf 8781442889593360089100) (lf 7449960491) (lf 7449960491))) (node (node (lf 7453250302387237781643) (lf 13087408204) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16174686377) (lf 7084387477402337886232) (lf 16174686377) (lf 16174686377)) (node (lf 123709085573265) (lf 131949449314380) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507192107217) (lf 130852890460196) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1237015) (lf 1008913531129298998) (lf 1237015) (lf 1237015)) (node (lf 66524279136281) (lf 8264979101420431556638) (lf 66524279136281) (lf 66524279136281)) (node (lf 1007709) (lf 1004417077522071594) (lf 1007709) (lf 1007709)) (node (lf 1144052310303654074) (lf 17181802604) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 352291) (lf 113262784872526) (lf 352291) (lf 352291)) (node (lf 17114325179) (lf 9371873823335123632168) (lf 17114325179) (lf 17114325179)) (node (lf 1925315) (lf 7674638242969750470664) (lf 1925315) (lf 1925315)) (node (lf 3490079) (lf 1044926379994873894) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9597689991) (lf 3375473) (lf 8560226100085774745656) (lf 9597689991)) (node (lf 2885984269) (lf 1144024266179592264) (lf 2885984269) (lf 2885984269)) (node (lf 5302231115) (lf 927847081589702720) (lf 5302231115) (lf 5302231115)) (node (lf 893005) (lf 1062926485121630220) (lf 893005) (lf 893005))) (node (node (lf 10671497359) (lf 837759151089598488) (lf 10671497359) (lf 10671497359)) (node (lf 16308953267) (lf 9371810764144247308312) (lf 16308953267) (lf 16308953267)) (node (lf 1728659) (lf 14966390792) (lf 1728659) (lf 1728659)) (node (lf 141303419117745) (lf 127554758180906) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 31337759285257) (lf 1008908582051905594) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115288604825) (lf 1008893184392658974) (lf 106115288604825) (lf 106115288604825)) (node (lf 2056403) (lf 17181597756) (lf 2056403) (lf 2056403)) (node (lf 141304358953199) (lf 1153014974101405732) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10847144912192639614982) (lf 756688309945958424) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1441187619047669808) (lf 837769594302578742) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16443580645) (lf 8707908112678497615880) (lf 16443580645) (lf 16443580645)) (node (lf 3195187) (lf 9002803834970951778346) (lf 3195187) (lf 3195187)))) (node (node (node (lf 84122371432583) (lf 3219847) (lf 140751447654460) (lf 84122371432583)) (node (lf 12819243179) (lf 1080987065535823968) (lf 12819243179) (lf 12819243179)) (node (lf 100344827939107644646129676) (lf 1080969471739166784) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507192090831) (lf 129751902421006) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 114910844559497) (lf 837759151492251678) (lf 114910844559497) (lf 114910844559497)) (node (lf 101167016476820) (lf 116558434074648) (lf 101167016476820) (lf 101167016476820)) (node (lf 974871) (lf 14966784056) (lf 974871) (lf 974871)) (node (lf 16443547861) (lf 11945869362) (lf 16443547861) (lf 16443547861))) (node (node (lf 2080595987) (lf 1008911876090257472) (lf 2080595987) (lf 2080595987)) (node (lf 1126004372998013082) (lf 7379517376979811090472) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 778271) (lf 6493920521460625080328) (lf 778271) (lf 778271)) (node (lf 1157564758318907584) (lf 936838887815741476) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 26940786663433) (lf 900806796556959774) (lf 26940786663433) (lf 26940786663433)) (node (lf 1614019) (lf 1080963973643862070) (lf 1614019) (lf 1614019)) (node (lf 15638257831) (lf 129751768203276) (lf 15638257831) (lf 15638257831)) (node (lf 3547567) (lf 1153025969620500522) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335435) (lf 3244369) (lf 1071953475719888944) (lf 1335435)) (node (lf 101716168335497) (lf 116560447537206) (lf 101716168335497) (lf 101716168335497)) (node (lf 15503794375) (lf 9371810782835944980538) (lf 15503794375) (lf 15503794375)) (node (lf 132506789404841) (lf 765688906493804556) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 7379454317793767399556) (lf 89620802043934) (lf 1153051262549065832) (lf 7379454317793767399556)) (node (lf 1071953479747289230) (lf 954855490180153368) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 53331750412361) (lf 9372026963314640552008) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856913457) (lf 8707655917696434176020) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10268876947) (lf 1008898686447255592) (lf 10268876947) (lf 10268876947)) (node (lf 7010591510958326464662) (lf 7379517371482252951582) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288921) (lf 116009483075620) (lf 6510288921) (lf 6510288921)) (node (lf 113643491687329514818043960) (lf 134153170223166) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1302559) (lf 14228414540) (lf 1302559) (lf 1302559)) (node (lf 106115691405471) (lf 864783495485456424) (lf 106115691405471) (lf 106115691405471)) (node (lf 942183) (lf 8560036922513145774088) (lf 942183) (lf 942183)) (node (lf 3195157) (lf 6789194543922755797030) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13221568645) (lf 3195235) (lf 1153051258790969392) (lf 13221568645)) (node (lf 8560118009301034107016) (lf 927847086018904128) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128107132035269) (lf 1144030866067931194) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726059) (lf 828739301277106188) (lf 15906726059) (lf 15906726059))) (node (node (lf 9731940485) (lf 14228258883) (lf 9731940485) (lf 9731940485)) (node (lf 106114751733905) (lf 954865385784950808) (lf 106114751733905) (lf 106114751733905)) (node (lf 132505178546321) (lf 1080980472626806862) (lf 132505178546321) (lf 132505178546321)) (node (lf 141303419363537) (lf 101166210285606) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 3691241495) (lf 1144021519950659638) (lf 3691241495) (lf 3691241495)) (node (lf 66524279021593) (lf 7600923336363444011038) (lf 66524279021593) (lf 66524279021593)) (node (lf 1007691) (lf 122607358148656) (lf 1007691) (lf 1007691)) (node (lf 1711434936395595836) (lf 6789149506826970382372) (lf 1711434936395595836) (lf 1711434936395595836))) (node (node (lf 1400995) (lf 131955623747696) (lf 1400995) (lf 1400995)) (node (lf 140200551833759) (lf 1144030864859971624) (lf 140200551833759) (lf 140200551833759)) (node (lf 1597603) (lf 1153018270757289992) (lf 1597603) (lf 1597603)) (node (lf 3260709) (lf 8707800042780114944038) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10134610055) (lf 3506545) (lf 1153051259327840312) (lf 10134610055)) (node (lf 7315218445) (lf 131951059927116) (lf 7315218445) (lf 7315218445)) (node (lf 13893197963) (lf 1144019866924712000) (lf 13893197963) (lf 13893197963)) (node (lf 16108069098) (lf 8707718963693170966540) (lf 16108069098) (lf 16108069098))) (node (node (lf 13892706443) (lf 89620398833688) (lf 13892706443) (lf 13892706443)) (node (lf 133603213631667) (lf 900803496411463704) (lf 133603213631667) (lf 133603213631667)) (node (lf 9003002018649834406036) (lf 1044957718224109576) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9445818464107209818288) (lf 17181261866) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 84628054252196339615170568) (lf 1080971125435793466) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 34638710399019) (lf 954876381304045598) (lf 34638710399019) (lf 34638710399019)) (node (lf 2056347) (lf 936856480203276356) (lf 2056347) (lf 2056347)) (node (lf 9445881521099733975230) (lf 7674638258362913259556) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 100616656707719) (lf 900803498022076440) (lf 100616656707719) (lf 100616656707719)) (node (lf 141300197744817) (lf 954868686333149238) (lf 141300197744817) (lf 141300197744817)) (node (lf 15906676933) (lf 6789041407241773760524) (lf 15906676933) (lf 15906676933)) (node (lf 3424567) (lf 8707691958588081111082) (lf 3424567) (lf 3424567)))) (node (node (node (lf 110511187370119) (lf 3441021) (lf 1071986461069115452) (lf 110511187370119)) (node (lf 11879637135) (lf 1144046256412147824) (lf 11879637135) (lf 11879637135)) (node (lf 100949364644900102929465414) (lf 1008916274136842312) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175194343) (lf 8707601871202370748430) (lf 16175194343) (lf 16175194343))) (node (node (lf 936845489248256140) (lf 900809546275553310) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 134152365310100) (lf 9371954879332323426328) (lf 134152365310100) (lf 134152365310100)) (node (lf 1777863) (lf 14966833214) (lf 1777863) (lf 1777863)) (node (lf 8523817079) (lf 12348522552) (lf 8523817079) (lf 8523817079))) (node (node (lf 1269907) (lf 1080971125838446656) (lf 1269907) (lf 1269907)) (node (lf 4362575931) (lf 8264961092519480180776) (lf 4362575931) (lf 4362575931)) (node (lf 1826975) (lf 96766150443016) (lf 1826975) (lf 1826975)) (node (lf 3293443) (lf 140748494700580) (lf 3293443) (lf 3293443))) (node (node (lf 57727112241161) (lf 86871083253790) (lf 57727112241161) (lf 57727112241161)) (node (lf 55530505183301) (lf 1008922876978135094) (lf 55530505183301) (lf 55530505183301)) (node (lf 1908841) (lf 6493992581253686394892) (lf 1908841) (lf 1908841)) (node (lf 3260741) (lf 8707800044979138199594) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3457353) (lf 8707664940288851722288) (lf 77978150488493595035746308)) (node (lf 57728185999397) (lf 900812294115098664) (lf 57728185999397) (lf 57728185999397)) (node (lf 125908377215173) (lf 1008906380142968886) (lf 125908377215173) (lf 125908377215173)) (node (lf 66528037642313) (lf 8560027917512914272268) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 92919001325701) (lf 3383707) (lf 1153035866567475262) (lf 92919001325701)) (node (lf 12819194023) (lf 7379409281792660979736) (lf 12819194023) (lf 12819194023)) (node (lf 113813078204559) (lf 8265069196502723313736) (lf 113813078204559) (lf 113813078204559)) (node (lf 17114718443) (lf 828740400788733966) (lf 17114718443) (lf 17114718443))) (node (node (lf 10403094675) (lf 116561320067102) (lf 10403094675) (lf 10403094675)) (node (lf 34638441930791) (lf 6862945487022662680606) (lf 34638441930791) (lf 34638441930791)) (node (lf 1728663) (lf 15838576723) (lf 1728663) (lf 1728663)) (node (lf 8523800631) (lf 17181376568) (lf 8523800631) (lf 8523800631))) (node (node (lf 12550660251) (lf 116561654906915) (lf 12550660251) (lf 12550660251)) (node (lf 35738356244511) (lf 837761894768394280) (lf 35738356244511) (lf 35738356244511)) (node (lf 1585320401457348688) (lf 129751499767816) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3514795) (lf 1153029267752779812) (lf 3514795) (lf 3514795)))) (node (node (node (lf 872488965) (lf 3391835) (lf 8560172052492199690288) (lf 872488965)) (node (lf 128105521160357) (lf 864793392700719162) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729259986953) (lf 900822188109135930) (lf 57729259986953) (lf 57729259986953)) (node (lf 1080992019110461608) (lf 1153014972490792972) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 11476770955) (lf 102264245534755) (lf 11476770955) (lf 11476770955)) (node (lf 4362477609) (lf 6863008534118911098904) (lf 4362477609) (lf 4362477609)) (node (lf 62128917192781) (lf 123159530176588) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129454063665) (lf 101166076067876) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14295441557) (lf 864791194952532022) (lf 14295441557) (lf 14295441557)) (node (lf 9076653868811560468630) (lf 8855256897381701435422) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564368585) (lf 140752454975524) (lf 14564368585) (lf 14564368585)) (node (lf 1007675) (lf 130855843250256) (lf 1007675) (lf 1007675))) (node (node (lf 999886538786652302) (lf 131954482479180) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953575583) (lf 8265042157312772997160) (lf 12953575583) (lf 12953575583)) (node (lf 1876163) (lf 7231889363602151653384) (lf 1876163) (lf 1876163)) (node (lf 3424537) (lf 8707655927592038826022) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221666949) (lf 3211625) (lf 882806686598266936) (lf 13221666949)) (node (lf 15772115115) (lf 1144019868133081152) (lf 15772115115) (lf 15772115115)) (node (lf 8560262142083443769540) (lf 1144016568390189114) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15772246187) (lf 8781478918390379118604) (lf 15772246187) (lf 15772246187))) (node (node (lf 1216014781350232070) (lf 10939924600) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 1466419) (lf 7379562404179991855128) (lf 1466419) (lf 1466419)) (node (lf 8855446076609906933904) (lf 123159530373216) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132507057856689) (lf 96768432144426) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10671546515) (lf 900822190994817082) (lf 10671546515) (lf 10671546515)) (node (lf 12416639129) (lf 7600959365160463040542) (lf 12416639129) (lf 12416639129)) (node (lf 1810643) (lf 1044932977064828978) (lf 1810643) (lf 1810643)) (node (lf 14093884496544902529118) (lf 1153012775078117412) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 15369314469) (lf 1080987066810892384) (lf 15369314469) (lf 15369314469)) (node (lf 35738356260913) (lf 9372026945722454507560) (lf 35738356260913) (lf 35738356260913)) (node (lf 7047258181) (lf 936823494652952584) (lf 7047258181) (lf 7047258181)) (node (lf 3227943) (lf 792726996932493354) (lf 3227943) (lf 3227943)))) (node (node (node (lf 7305658333200028598407) (lf 3408249) (lf 1044942872669356092) (lf 7305658333200028598407)) (node (lf 7315365937) (lf 1080977169931173966) (lf 7315365937) (lf 7315365937)) (node (lf 44535388872717) (lf 1008922877649223744) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856897103) (lf 8781713105571002810380) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 79724190736521) (lf 1008895936929988632) (lf 79724190736521) (lf 79724190736521)) (node (lf 16443187379) (lf 83570937397272) (lf 16443187379) (lf 16443187379)) (node (lf 729111) (lf 14966620196) (lf 729111) (lf 729111)) (node (lf 16443662515) (lf 107763951239216) (lf 16443662515) (lf 16443662515))) (node (node (lf 828746454143238280) (lf 900827140743299136) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105015911276715) (lf 8855446048566051340318) (lf 105015911276715) (lf 105015911276715)) (node (lf 761933) (lf 140753327775852) (lf 761933) (lf 761933)) (node (lf 141304358904001) (lf 828752495416639524) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 8486322021408760414342) (lf 1080947483117223960) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 140750441922736) (lf 900819986133090358) (lf 140750441922736) (lf 140750441922736)) (node (lf 9003074085041038983332) (lf 93467883945996) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3391803) (lf 936842186350624810) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335429) (lf 3457357) (lf 8707691961886615994416) (lf 1335429)) (node (lf 57728185999369) (lf 1008898685172187176) (lf 57728185999369) (lf 57728185999369)) (node (lf 1026930679425286276) (lf 7379562422871689527354) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108807751488355205487820872) (lf 6494001588452941152268) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 110512261177481) (lf 3506559) (lf 8707908152260916215888) (lf 110512261177481)) (node (lf 16040583339) (lf 8855148807692109463576) (lf 16040583339) (lf 16040583339)) (node (lf 8781650092566125297806) (lf 1080980472224153672) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17114718415) (lf 140747018305550) (lf 17114718415) (lf 17114718415))) (node (node (lf 7748434236364146507923) (lf 107212987891742) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 954855490582806558) (lf 101717107957927) (lf 101717107957927)) (node (lf 2023623) (lf 2097235) (lf 2023623) (lf 2023623)) (node (lf 17114783927) (lf 15570108476) (lf 17114783927) (lf 17114783927))) (node (node (lf 14832279693) (lf 1008916278633300040) (lf 14832279693) (lf 14832279693)) (node (lf 69823350956063) (lf 837761897721184296) (lf 69823350956063) (lf 69823350956063)) (node (lf 1013431976714764496) (lf 738665109706276872) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3293449) (lf 8707908128071660404772) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630618117) (lf 3408225) (lf 8781587024572645507120) (lf 4630618117)) (node (lf 128104984289417) (lf 116560715972666) (lf 128104984289417) (lf 128104984289417)) (node (lf 57729796874249) (lf 1080966172667117626) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925227) (lf 7231916387398939181068) (lf 1925227) (lf 1925227))) (node (node (lf 13624270987) (lf 105564056191040) (lf 13624270987) (lf 13624270987)) (node (lf 1369155863667154984) (lf 954863186761662488) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 132505178595529) (lf 1080987063388209228) (lf 132505178595529) (lf 132505178595529)) (node (lf 13577312604388730732592) (lf 114360215797796) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14295408773) (lf 927848737836482614) (lf 14295408773) (lf 14295408773)) (node (lf 66524816023607) (lf 837756397210255390) (lf 66524816023607) (lf 66524816023607)) (node (lf 14564270233) (lf 140752454991910) (lf 14564270233) (lf 14564270233)) (node (lf 17114816699) (lf 17181769832) (lf 17114816699) (lf 17114816699))) (node (node (lf 8191210140077751713934) (lf 116562058567758) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 105015911309471) (lf 1080956277062467624) (lf 105015911309471) (lf 105015911309471)) (node (lf 1892547) (lf 792708305234821128) (lf 1892547) (lf 1892547)) (node (lf 3359007) (lf 8560118003799113007142) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617319431) (lf 3285391) (lf 1071957873766400056) (lf 2617319431)) (node (lf 3288686605) (lf 1008916277358231624) (lf 3288686605) (lf 3288686605)) (node (lf 8560262142083443769480) (lf 8855337980866691924032) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7584194637) (lf 882782497342455820) (lf 7584194637) (lf 7584194637))) (node (node (lf 87420906365063) (lf 139651064135806) (lf 87420906365063) (lf 87420906365063)) (node (lf 11289920815357025861650) (lf 8265006119719660945432) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1745107) (lf 139652204839032) (lf 1745107) (lf 1745107)) (node (lf 141303419314385) (lf 104465013653546) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 12282159239) (lf 927848738104918074) (lf 12282159239) (lf 12282159239)) (node (lf 12953526441) (lf 900806794946347038) (lf 12953526441) (lf 12953526441)) (node (lf 2056415) (lf 127550328823868) (lf 2056415) (lf 2056415)) (node (lf 141304358985975) (lf 7674611236765148987428) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 10847144912192706764834) (lf 131954482544752) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 11806208975238779568176) (lf 954865387798216758) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7852564549) (lf 140746615652360) (lf 7852564549) (lf 7852564549)) (node (lf 3326251) (lf 8560081977201117233194) (lf 3326251) (lf 3326251)))) (node (node (node (lf 9740205143286557491204) (lf 3506553) (lf 1044949469739221052) (lf 9740205143286557491204)) (node (lf 7315169293) (lf 131955623592048) (lf 7315169293) (lf 7315169293)) (node (lf 100344237589254090412032012) (lf 8855446067257749012544) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13503584177088541573198) (lf 90169483231246) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 97316510998665) (lf 1144021517937393688) (lf 97316510998665) (lf 97316510998665)) (node (lf 16443187365) (lf 9371873814539030609944) (lf 16443187365) (lf 16443187365)) (node (lf 778263) (lf 14161412144) (lf 778263) (lf 778263)) (node (lf 8121131109) (lf 130853695766576) (lf 8121131109) (lf 8121131109))) (node (node (lf 972878684850667656) (lf 116561320345664) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 855786745484361882) (lf 9372026940224896368670) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 794719) (lf 6789032397843495747592) (lf 794719) (lf 794719)) (node (lf 141304291786944) (lf 1153022670682914852) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 22542605918217) (lf 819742003264143390) (lf 22542605918217) (lf 22542605918217)) (node (lf 565315) (lf 9371846809433940754486) (lf 565315) (lf 565315)) (node (lf 7449927719) (lf 104463000387596) (lf 7449927719) (lf 7449927719)) (node (lf 3440961) (lf 1098971775351881770) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335431) (lf 3440975) (lf 936845484885508144) (lf 1335431)) (node (lf 128104447402149) (lf 837769595913191478) (lf 128104447402149) (lf 128104447402149)) (node (lf 5302198343) (lf 8265006138411358617658) (lf 5302198343) (lf 5302198343)) (node (lf 108807751488355205487591464) (lf 6494019602851450667020) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 7379454313395251101828) (lf 89620399390744) (lf 1153051260938453072) (lf 7379454313395251101828)) (node (lf 16040386703) (lf 7084306412609045069848) (lf 16040386703) (lf 16040386703)) (node (lf 44535523156041) (lf 1008916275747618888) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856946257) (lf 9932603412) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 151734014066692) (lf 878307491728326696) (lf 151734014066692) (lf 151734014066692)) (node (lf 105015642841255) (lf 9371702681051725103134) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777753) (lf 1004396186398179364) (lf 1777753) (lf 1777753)) (node (lf 13872496543863466164312) (lf 2097212) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14765211788) (lf 109964249989192) (lf 14765211788) (lf 14765211788)) (node (lf 69823216672799) (lf 954868685393625128) (lf 69823216672799) (lf 69823216672799)) (node (lf 843877) (lf 1153011673687425032) (lf 843877) (lf 843877)) (node (lf 3293455) (lf 1153051257985663012) (lf 3293455) (lf 3293455)))) (node (node (node (lf 9463472261) (lf 3514795) (lf 1153049059767681072) (lf 9463472261)) (node (lf 8560081976655523119240) (lf 1144016569598197818) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 110514274869385) (lf 1008922877246570554) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040960235) (lf 9002803818478277361676) (lf 16040960235) (lf 16040960235))) (node (node (lf 1155085) (lf 113262785069134) (lf 1155085) (lf 1155085)) (node (lf 12953460881) (lf 7379535382582227583000) (lf 12953460881) (lf 12953460881)) (node (lf 132505178595473) (lf 1144046255204073548) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507192107185) (lf 17181212708) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 2080579607) (lf 1080963977066709046) (lf 2080579607) (lf 2080579607)) (node (lf 35737953443865) (lf 8855274911780210950174) (lf 35737953443865) (lf 35737953443865)) (node (lf 761883) (lf 1071979318270083114) (lf 761883) (lf 761883)) (node (lf 8255348797) (lf 17181818990) (lf 8255348797) (lf 8255348797))) (node (node (lf 417827) (lf 1144027568137027662) (lf 417827) (lf 417827)) (node (lf 140200551866527) (lf 1008922876038610984) (lf 140200551866527) (lf 140200551866527)) (node (lf 1925283) (lf 8560081958509419560968) (lf 1925283) (lf 1925283)) (node (lf 3522847) (lf 1062940778772791334) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10134560903) (lf 3441009) (lf 8707800052675719594040) (lf 10134560903)) (node (lf 7315218469) (lf 113259361976396) (lf 7315218469) (lf 7315218469)) (node (lf 7181279307) (lf 116561118068800) (lf 7181279307) (lf 7181279307)) (node (lf 131957302051044) (lf 1071933684510588940) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 113810124972175) (lf 878304192119652376) (lf 113810124972175) (lf 113810124972175)) (node (lf 12550824083) (lf 900803493458673688) (lf 12550824083) (lf 12550824083)) (node (lf 134704470204565) (lf 1004392885984198664) (lf 134704470204565) (lf 134704470204565)) (node (lf 9445818464107210014928) (lf 129753781469226) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10330428896601853558792) (lf 1008913531397734458) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 864792845495894168) (lf 1080950779504328734) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1728667) (lf 17181696060) (lf 1728667) (lf 1728667)) (node (lf 141304358953151) (lf 6789194542823244169252) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 12282306727) (lf 819738704729260056) (lf 12282306727) (lf 12282306727)) (node (lf 1441187618913452080) (lf 9371783759039157452854) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15638241477) (lf 8781713103371979554824) (lf 15638241477) (lf 15638241477)) (node (lf 3309875) (lf 1153018273038991402) (lf 3309875) (lf 3309875)))) (node (node (node (lf 92918464454791) (lf 3375485) (lf 1062977062656868412) (lf 92918464454791)) (node (lf 11879669903) (lf 123154966970464) (lf 11879669903) (lf 11879669903)) (node (lf 100344827939109294114897932) (lf 9372026958916594040896) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16175194347) (lf 17181032462) (lf 16175194347) (lf 16175194347))) (node (node (lf 792713258540826760) (lf 878304192522305566) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 134152768077988) (lf 1144030863786229784) (lf 134152768077988) (lf 134152768077988)) (node (lf 103367511432038938879508502) (lf 679996) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 134706416615636) (lf 104465550524466) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 2080595979) (lf 1008913531800387648) (lf 2080595979) (lf 2080595979)) (node (lf 1126002723126591642) (lf 819747496258879528) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1843423) (lf 90169080578056) (lf 1843423) (lf 1843423)) (node (lf 141303352131776) (lf 1044925280483246116) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 57727649128487) (lf 116558836924446) (lf 57727649128487) (lf 57727649128487)) (node (lf 1630403) (lf 1144014369366573110) (lf 1630403) (lf 1630403)) (node (lf 16577781927) (lf 17181016076) (lf 16577781927) (lf 16577781927)) (node (lf 3178821) (lf 7674728333653995716650) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597579) (lf 3359063) (lf 1098975073886765104) (lf 1597579)) (node (lf 101716705222821) (lf 1008906381753581622) (lf 101716705222821) (lf 101716705222821)) (node (lf 13490512007) (lf 900822185156345914) (lf 13490512007) (lf 13490512007)) (node (lf 132506789388489) (lf 8560054939110678544396) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1006739467) (lf 107212988088350) (lf 1153052362329145452) (lf 1006739467)) (node (lf 1071961176731369614) (lf 8264898033328603856920) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 62127843434569) (lf 1144024264971583560) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856716849) (lf 8707691946493453205524) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1220755) (lf 1080971124227833896) (lf 1220755) (lf 1220755)) (node (lf 9076653869361651925158) (lf 819741998700740638) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120901705) (lf 122606552842276) (lf 8120901705) (lf 8120901705)) (node (lf 13872496543862660726840) (lf 17181425726) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10551960965571011592206) (lf 14227701827) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 140200686117051) (lf 9371810772940340330536) (lf 140200686117051) (lf 140200686117051)) (node (lf 106994141370981130044981282) (lf 8707610875103090622472) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3277077) (lf 792724797909237798) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10000375941) (lf 3228003) (lf 1153052358302613552) (lf 10000375941)) (node (lf 1400875) (lf 116561118625856) (lf 1400875) (lf 1400875)) (node (lf 114912455598217) (lf 8855446063959214129210) (lf 114912455598217) (lf 114912455598217)) (node (lf 16846282987) (lf 7231952416195958210572) (lf 16846282987) (lf 16846282987))) (node (node (lf 79174300680324) (lf 14228676752) (lf 79174300680324) (lf 79174300680324)) (node (lf 132504104607913) (lf 8264979098121896673304) (lf 132504104607913) (lf 132504104607913)) (node (lf 132506252353681) (lf 116562057953358) (lf 132506252353681) (lf 132506252353681)) (node (lf 141303419363505) (lf 11140562982) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10268893331) (lf 864793387331960867) (lf 10268893331) (lf 10268893331)) (node (lf 11511308769138242404392) (lf 954868684722536478) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 614427) (lf 1062946276331118640) (lf 614427) (lf 614427)) (node (lf 1711434936395464764) (lf 747687702123823140) (lf 1711434936395464764) (lf 1711434936395464764))) (node (node (lf 1466531) (lf 131955624009840) (lf 1466531) (lf 1466531)) (node (lf 17114325151) (lf 8855446054063609479208) (lf 17114325151) (lf 17114325151)) (node (lf 8929278100447367282850) (lf 828737102253850632) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309861) (lf 8707908129171172032550) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208351879) (lf 3178869) (lf 882809985133166652) (lf 11208351879)) (node (lf 4094042149) (lf 9664659532) (lf 4094042149) (lf 4094042149)) (node (lf 1053955576127045770) (lf 954876383585747008) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15906717924) (lf 8707800028486463782924) (lf 15906717924) (lf 15906717924))) (node (node (lf 10671480967) (lf 107212584878104) (lf 10671480967) (lf 10671480967)) (node (lf 133602945163411) (lf 9371846792941266337816) (lf 133602945163411) (lf 133602945163411)) (node (lf 9002984002601856041108) (lf 1071979315988381704) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9445818464106941382832) (lf 97868346441776) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10330573028832560988168) (lf 102265521111098) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 33539064487979) (lf 1008922875367522334) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956932425629850) (lf 1062977062656868435) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445881521099197104318) (lf 8560081973902582349860) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 127005875314855) (lf 83572548010008) (lf 127005875314855) (lf 127005875314855)) (node (lf 141300197695665) (lf 8265006136212335362102) (lf 141300197695665) (lf 141300197695665)) (node (lf 15906676901) (lf 639588116927201292) (lf 15906676901) (lf 15906676901)) (node (lf 3506487) (lf 9002839863767970807850) (lf 3506487) (lf 3506487)))) (node (node (node (lf 110512261111943) (lf 3473789) (lf 1099008059235991612) (lf 110512261111943)) (node (lf 16040468647) (lf 139647641436280) (lf 16040468647) (lf 16040468647)) (node (lf 100948774286038799349235726) (lf 1080973869248512072) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140203907735759) (lf 1153011674090078222) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 936845489248256136) (lf 900827138461597726) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 134152767963284) (lf 1080947481506611224) (lf 134152767963284) (lf 134152767963284)) (node (lf 2023641) (lf 13154017348) (lf 2023641) (lf 2023641)) (node (lf 8121147495) (lf 104465953177656) (lf 8121147495) (lf 8121147495))) (node (node (lf 1269899) (lf 107215269593152) (lf 1269899) (lf 1269899)) (node (lf 499771) (lf 819747499211669544) (lf 499771) (lf 499771)) (node (lf 1843297) (lf 101164197019656) (lf 1843297) (lf 1843297)) (node (lf 3318163) (lf 8707718976887310499876) (lf 3318163) (lf 3318163))) (node (node (lf 31339370061861) (lf 1144001176435408926) (lf 31339370061861) (lf 31339370061861)) (node (lf 42336097181701) (lf 1080980471016194102) (lf 42336097181701) (lf 42336097181701)) (node (lf 66528037642343) (lf 6789140486433576091660) (lf 66528037642343) (lf 66528037642343)) (node (lf 3293509) (lf 8707908131370195288106) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 1106053) (lf 3490121) (lf 828759092486406192) (lf 1106053)) (node (lf 57727112224777) (lf 92368641032232) (lf 57727112224777) (lf 57727112224777)) (node (lf 117111478853765) (lf 9371954895824997842998) (lf 117111478853765) (lf 117111478853765)) (node (lf 66528037642281) (lf 8707601870102859120652) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 110511187370117) (lf 3408255) (lf 1153051259730493502) (lf 110511187370117)) (node (lf 11476983951) (lf 711652309108768792) (lf 11476983951) (lf 11476983951)) (node (lf 131405532717199) (lf 8855365006862502707272) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040943823) (lf 8707691943194918322190) (lf 16040943823) (lf 16040943823))) (node (node (lf 12013707411) (lf 1008913529518686238) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 7084306415907579953182) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827015) (lf 15839420524) (lf 1827015) (lf 1827015)) (node (lf 17114783987) (lf 12751192124) (lf 17114783987) (lf 17114783987))) (node (node (lf 12550627475) (lf 116561655652424) (lf 12550627475) (lf 12550627475)) (node (lf 69823350956091) (lf 954865386858692648) (lf 69823350956091) (lf 69823350956091)) (node (lf 1585320401457315920) (lf 6125057697579801018376) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3547567) (lf 8560226089090658467876) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409359877) (lf 3490139) (lf 1153029268558086192) (lf 1409359877)) (node (lf 128104447385737) (lf 900822189719748666) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729796874309) (lf 9371846811632964010042) (lf 57729796874309) (lf 57729796874309)) (node (lf 1049465172316979368) (lf 6567833600744187363340) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 13624254603) (lf 102265521307706) (lf 13624254603) (lf 13624254603)) (node (lf 7583703081) (lf 7084369463003828371480) (lf 7583703081) (lf 7583703081)) (node (lf 62128917192777) (lf 131955623329868) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312605488510992464) (lf 11006345252) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10268876933) (lf 878307492667850806) (lf 10268876933) (lf 10268876933)) (node (lf 1515577) (lf 9371765731446508404766) (lf 1515577) (lf 1515577)) (node (lf 14564368537) (lf 1004399485067329574) (lf 14564368537) (lf 14564368537)) (node (lf 8523833403) (lf 17181573200) (lf 8523833403) (lf 8523833403))) (node (node (lf 999903581552459926) (lf 13087211596) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17114341567) (lf 900812292504485928) (lf 17114341567) (lf 17114341567)) (node (lf 1876131) (lf 7674611221371986198536) (lf 1876131) (lf 1876131)) (node (lf 3473689) (lf 1153018272770555942) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13221798021) (lf 3309929) (lf 936849882932019256) (lf 13221798021)) (node (lf 1053944578863022218) (lf 109960827076680) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7969930299079227113608) (lf 900825483691229248) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1941613) (lf 9002839847275296391180) (lf 1941613) (lf 1941613))) (node (node (lf 87420906365067) (lf 9664659523) (lf 87420906365067) (lf 87420906365067)) (node (lf 11289668611578869858322) (lf 864774696439644184) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1080987069898621072) (lf 1144037464882528352) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 141303419347153) (lf 97867943788586) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 12282159251) (lf 900827140340645946) (lf 12282159251) (lf 12282159251)) (node (lf 106115288719529) (lf 954873082769113118) (lf 106115288719529) (lf 106115288719529)) (node (lf 1810635) (lf 1062965522482430002) (lf 1810635) (lf 1810635)) (node (lf 14093884496544902398014) (lf 6494019616045590200356) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1026913085091496068) (lf 1080987068958376032) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 35738356228145) (lf 7084387493895012302902) (lf 35738356228145) (lf 35738356228145)) (node (lf 7047258149) (lf 1044909887320457224) (lf 7047258149) (lf 7047258149)) (node (lf 3309863) (lf 7010555475006696325162) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1122313) (lf 3424633) (lf 1062957271447273532) (lf 1122313)) (node (lf 7315267597) (lf 113259362320462) (lf 7315267597) (lf 7315267597)) (node (lf 59928820162573) (lf 1080980471687282752) (lf 59928820162573) (lf 59928820162573)) (node (lf 69826572574799) (lf 9003074034455920082956) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 97316511015053) (lf 1008913529116033048) (lf 97316511015053) (lf 97316511015053)) (node (lf 12013838485) (lf 1143997876692156440) (lf 12013838485) (lf 12013838485)) (node (lf 680007) (lf 14966636582) (lf 680007) (lf 680007)) (node (lf 9224480056519836713138) (lf 114361021104176) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 972861642219094152) (lf 107215269232704) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105015911211163) (lf 1008893186003435550) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101305045) (lf 140753462091886) (lf 15101305045) (lf 15101305045)) (node (lf 141304358772929) (lf 7674674287159932289060) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1384489) (lf 83572548370456) (lf 1384489) (lf 1384489)) (node (lf 1153027620231119024) (lf 954873084379725878) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7449944167) (lf 96766418878476) (lf 7449944167) (lf 7449944167)) (node (lf 3350935) (lf 1044928579018129450) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3490125) (lf 1153022671488221232) (lf 1597573)) (node (lf 97318121824421) (lf 1080956279210246184) (lf 97318121824421) (lf 97318121824421)) (node (lf 8412670170696942895236) (lf 864793388137316410) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108807751488355205487820840) (lf 6789149493632830849036) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 110512261243017) (lf 3539327) (lf 8781695128555888640080) (lf 110512261243017)) (node (lf 16040419471) (lf 9371657641756916432920) (lf 16040419471) (lf 16040419471)) (node (lf 8781650092566125265038) (lf 116561655300168) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9372026984762366017742) (lf 1153051256509267982) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1220629) (lf 1144021518340046878) (lf 1220629) (lf 1220629)) (node (lf 105015777091751) (lf 8264898036627138740254) (lf 105015777091751) (lf 105015777091751)) (node (lf 1630359) (lf 2097363) (lf 1630359) (lf 1630359)) (node (lf 16577781943) (lf 15838576700) (lf 16577781943) (lf 16577781943))) (node (node (lf 10335977612) (lf 1008916280780783688) (lf 10335977612) (lf 10335977612)) (node (lf 34638576148511) (lf 9371783751342576058408) (lf 34638576148511) (lf 34638576148511)) (node (lf 1153045214564942040) (lf 7231862342004387381256) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3326217) (lf 1153049058962374692) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483200005) (lf 3440993) (lf 1153035865627951152) (lf 2483200005)) (node (lf 128105521160329) (lf 1008908580776837178) (lf 128105521160329) (lf 128105521160329)) (node (lf 99135754527527676485877828) (lf 102262635069498) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449976939) (lf 8560081960708442816524) (lf 7449976939) (lf 7449976939))) (node (node (lf 11476885643) (lf 107215269789760) (lf 11476885643) (lf 11476885643)) (node (lf 12953460905) (lf 8264961083723387158552) (lf 12953460905) (lf 12953460905)) (node (lf 114912858284177) (lf 123153356161100) (lf 114912858284177) (lf 114912858284177)) (node (lf 132507192107241) (lf 127554355527716) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1745045) (lf 116561320263734) (lf 1745045) (lf 1745045)) (node (lf 31339772715033) (lf 7600896314765679738910) (lf 31339772715033) (lf 31339772715033)) (node (lf 1008925627771322520) (lf 1004399485335765034) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 16846315707) (lf 130857722298476) (lf 16846315707) (lf 16846315707))) (node (node (lf 303139) (lf 1008919579315667022) (lf 303139) (lf 303139)) (node (lf 140200551866551) (lf 92367030419496) (lf 140200551866551) (lf 140200551866551)) (node (lf 1892515) (lf 7010555456314998652936) (lf 1892515) (lf 1892515)) (node (lf 3408159) (lf 8707691956389057855526) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4764803079) (lf 3309935) (lf 140749836877880) (lf 4764803079)) (node (lf 7315267627) (lf 1080973871396290632) (lf 7315267627) (lf 7315267627)) (node (lf 8560262142083443753096) (lf 900825486644019264) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 925805) (lf 936825693676208140) (lf 925805) (lf 925805))) (node (node (lf 9731956871) (lf 878288798956634136) (lf 9731956871) (lf 9731956871)) (node (lf 12550856883) (lf 8855301930079440338968) (lf 12550856883) (lf 12550856883)) (node (lf 1728707) (lf 1080987063925211232) (lf 1728707) (lf 1728707)) (node (lf 141303419314353) (lf 107763548586026) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 6715326495144419672198) (lf 116560715268131) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953526425) (lf 9371846796239801221150) (lf 12953526425) (lf 12953526425)) (node (lf 1826971) (lf 129756532932668) (lf 1826971) (lf 1826971)) (node (lf 141304358985967) (lf 8560054952304818077732) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 10847144904496058220550) (lf 139651063988344) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1441187619047702584) (lf 8264979114614571089974) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6778560549) (lf 8560226073697495678984) (lf 6778560549) (lf 6778560549)) (node (lf 3178801) (lf 8707655929791062081578) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9740205152082650513412) (lf 3539321) (lf 1062963868517138492) (lf 9740205152082650513412)) (node (lf 7315365901) (lf 14228258936) (lf 7315365901) (lf 7315365901)) (node (lf 100344827885064449117683724) (lf 1008911877701107776) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13503584177088541540430) (lf 96766553096206) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 114908697043081) (lf 819744752982736926) (lf 114908697043081) (lf 114908697043081)) (node (lf 16443187349) (lf 1008922874964869144) (lf 16443187349) (lf 16443187349)) (node (lf 974919) (lf 14966718512) (lf 974919) (lf 974919)) (node (lf 1675405039932162148) (lf 134152230699056) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 972878684850651272) (lf 1008911876090232867) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1126004372998078634) (lf 6863008542915004121128) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 778319) (lf 630578718649188360) (lf 778319) (lf 778319)) (node (lf 141304291655872) (lf 855774093315112996) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 57727112241189) (lf 837756401773658142) (lf 57727112241189) (lf 57727112241189)) (node (lf 581699) (lf 116560446980150) (lf 581699) (lf 581699)) (node (lf 16040927463) (lf 114358605185036) (lf 16040927463) (lf 16040927463)) (node (lf 3506497) (lf 140748897353770) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1597575) (lf 3457359) (lf 1044931877553012784) (lf 1597575)) (node (lf 101716705222823) (lf 864791193677463606) (lf 101716705222823) (lf 101716705222823)) (node (lf 98531217785703672605851654) (lf 8855301948771138011194) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807751488355205353373736) (lf 6567806579146423091212) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 7379454317793297612932) (lf 83572547936280) (lf 8781713156148537688168) (lf 7379454317793297612932)) (node (lf 855780697633505422) (lf 7379454317788934766616) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 53331750412365) (lf 9371954905720602493000) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856946225) (lf 129752305074196) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 151734215417860) (lf 900827139132686376) (lf 151734215417860) (lf 151734215417860)) (node (lf 105015642841239) (lf 6863008537417445982238) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510288969) (lf 950356289404665892) (lf 6510288969) (lf 6510288969)) (node (lf 13872496543863466164280) (lf 127556100358206) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 120956615032972) (lf 113262784528460) (lf 120956615032972) (lf 120956615032972)) (node (lf 106115691405495) (lf 8265006128515753967656) (lf 106115691405495) (lf 106115691405495)) (node (lf 876645) (lf 6494001586253917896712) (lf 876645) (lf 876645)) (node (lf 3326223) (lf 1153052357497307172) (lf 3326223) (lf 3326223)))) (node (node (node (lf 10000343173) (lf 3539297) (lf 8781713125362212110384) (lf 10000343173)) (node (lf 8560118005452542083208) (lf 900825488254632000) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128107132035271) (lf 1080980471284629562) (lf 128107132035271) (lf 128107132035271)) (node (lf 16846266603) (lf 1153018271025725452) (lf 16846266603) (lf 16846266603))) (node (node (lf 1207006482449645572) (lf 14228258851) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 16174817457) (lf 837753098675372056) (lf 16174817457) (lf 16174817457)) (node (lf 132506252353737) (lf 139646433427532) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419363561) (lf 93469628776486) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 3691192343) (lf 1080971125167358006) (lf 3691192343) (lf 3691192343)) (node (lf 66524816023593) (lf 9371783745845017919518) (lf 66524816023593) (lf 66524816023593)) (node (lf 680011) (lf 140752455024682) (lf 680011) (lf 680011)) (node (lf 7852630077) (lf 17181868148) (lf 7852630077) (lf 7852630077))) (node (node (lf 1351843) (lf 123159530725472) (lf 1351843) (lf 1351843)) (node (lf 12819292319) (lf 1080980470076669992) (lf 12819292319) (lf 12819292319)) (node (lf 1990851) (lf 8707655911099364409352) (lf 1990851) (lf 1990851)) (node (lf 3178789) (lf 140748628918310) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208302727) (lf 3457393) (lf 8707908139066776682552) (lf 11208302727)) (node (lf 4093992973) (lf 14228258892) (lf 4093992973) (lf 4093992973)) (node (lf 5167996939) (lf 1008911876090331200) (lf 5167996939) (lf 5167996939)) (node (lf 131957302051044) (lf 1098955282677465100) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 13892722831) (lf 864780748853870616) (lf 13892722831) (lf 13892722831)) (node (lf 16308986035) (lf 954873082366459928) (lf 16308986035) (lf 16308986035)) (node (lf 9003002018649834406084) (lf 1004393985495842824) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9445818464107210014896) (lf 130853293113386) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10330573011789929414664) (lf 1080966172666970147) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1531963) (lf 86869472280606) (lf 1531963) (lf 1531963)) (node (lf 2056395) (lf 1044939574134595646) (lf 2056395) (lf 2056395)) (node (lf 141304358887615) (lf 792723698397610020) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 11342766215) (lf 837753103238774808) (lf 11342766215) (lf 11342766215)) (node (lf 106115691389105) (lf 864791189114060854) (lf 106115691389105) (lf 106115691389105)) (node (lf 15638241445) (lf 1153051256106614792) (lf 15638241445) (lf 15638241445)) (node (lf 3359031) (lf 8707664936990316838954) (lf 3359031) (lf 3359031)))) (node (node (node (lf 110510650499207) (lf 3391869) (lf 1071984262045827132) (lf 110510650499207)) (node (lf 16040468651) (lf 1144037460319125600) (lf 16040468651) (lf 16040468651)) (node (lf 1695823) (lf 927851479636213832) (lf 1695823) (lf 1695823)) (node (lf 140203907735783) (lf 6272631653468280750094) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 936828446616682632) (lf 864780749256523806) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 134152768077972) (lf 8855446045267516456984) (lf 134152768077972) (lf 134152768077972)) (node (lf 1777875) (lf 1728572) (lf 1777875) (lf 1777875)) (node (lf 2023543) (lf 129754318340146) (lf 2023543) (lf 2023543))) (node (node (lf 3959676955) (lf 1080969471201902627) (lf 3959676955) (lf 3959676955)) (node (lf 9224227823600260169882) (lf 7600878305864728363048) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827023) (lf 91268592222216) (lf 1827023) (lf 1827023)) (node (lf 3162371) (lf 1062939679261163556) (lf 3162371) (lf 3162371))) (node (node (lf 31338833174537) (lf 1008893187614048286) (lf 31338833174537) (lf 31338833174537)) (node (lf 1663171) (lf 954876382914658358) (lf 1663171) (lf 1663171)) (node (lf 15503777959) (lf 6125057699778824273932) (lf 15503777959) (lf 15503777959)) (node (lf 3195205) (lf 8560172049193664806954) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597587) (lf 3424599) (lf 140749300006960) (lf 1597587)) (node (lf 97318121808009) (lf 1080963975791640630) (lf 97318121808009) (lf 97318121808009)) (node (lf 15503843527) (lf 954873084648161338) (lf 15503843527) (lf 15503843527)) (node (lf 132506789388457) (lf 8707628891700623392780) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 2885804043) (lf 107213659177000) (lf 1153055660864077932) (lf 2885804043)) (node (lf 1071961176731336846) (lf 8855193843688383250456) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 62128917192783) (lf 116562057609292) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722695761) (lf 91270471270436) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14295408787) (lf 107213658980392) (lf 14295408787) (lf 14295408787)) (node (lf 9076653869361651925142) (lf 7600878300367170224158) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973286937) (lf 1044957720103157796) (lf 5973286937) (lf 5973286937)) (node (lf 13872496542763149099064) (lf 129755526299716) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10551960982613777399830) (lf 14228676684) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575607) (lf 900812289551695912) (lf 12953575607) (lf 12953575607)) (node (lf 1892581) (lf 1153012773199069192) (lf 1892581) (lf 1892581)) (node (lf 3293461) (lf 7231916401692590342182) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11074117765) (lf 3309923) (lf 1062947375842558002) (lf 11074117765)) (node (lf 7181131819) (lf 1008911879311720512) (lf 7181131819) (lf 7181131819)) (node (lf 128107668971721) (lf 1008908579166224442) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040943819) (lf 7674674273965792755724) (lf 16040943819) (lf 16040943819))) (node (node (lf 1171471) (lf 123158389719136) (lf 1171471) (lf 1171471)) (node (lf 132503030800529) (lf 8855274908481676066840) (lf 132503030800529) (lf 132503030800529)) (node (lf 1080987069898670280) (lf 1144030867410108494) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507191877809) (lf 127554489745446) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10671562903) (lf 864793393975787578) (lf 10671562903) (lf 10671562903)) (node (lf 11511308765289750265880) (lf 8265006123018195828766) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1007643) (lf 1062965522348212272) (lf 1007643) (lf 1007643)) (node (lf 1711434935858593852) (lf 7674593222366639472676) (lf 1711434935858593852) (lf 1711434935858593852))) (node (node (lf 1351717) (lf 14228414584) (lf 1351717) (lf 1351717)) (node (lf 9371810785588751548574) (lf 1008898683561574440) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1876069) (lf 8560117987306438590472) (lf 1876069) (lf 1876069)) (node (lf 3326245) (lf 1153051258119880742) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355835527) (lf 3277173) (lf 1062953972912341052) (lf 13355835527)) (node (lf 3288637453) (lf 139647641436236) (lf 3288637453) (lf 3288637453)) (node (lf 44535388921925) (lf 8265069192104676802624) (lf 44535388921925) (lf 44535388921925)) (node (lf 16108069092) (lf 1153035863212032012) (lf 16108069092) (lf 16108069092))) (node (node (lf 13892706439) (lf 927848735823216664) (lf 13892706439) (lf 13892706439)) (node (lf 8929061901273685835922) (lf 116558433714200) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9003002017000365523092) (lf 140752454746120) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9445818463007429755056) (lf 101166881374256) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10330573028832560971784) (lf 107214866939962) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 34638576115755) (lf 1080980469405581342) (lf 34638576115755) (lf 34638576115755)) (node (lf 1810525) (lf 1071984269629177960) (lf 1810525) (lf 1810525)) (node (lf 9445881518900173848766) (lf 8707655926492527198244) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 12282290311) (lf 927825095786348568) (lf 12282290311) (lf 12282290311)) (node (lf 106115624272048) (lf 8855301946572114755638) (lf 106115624272048) (lf 106115624272048)) (node (lf 16443547845) (lf 8707502790911056789516) (lf 16443547845) (lf 16443547845)) (node (lf 3178809) (lf 1153022671085568042) (lf 3178809) (lf 3178809)))) (node (node (node (lf 84122371432581) (lf 3506557) (lf 140753326932028) (lf 84122371432581)) (node (lf 12819243151) (lf 6198817661073102192664) (lf 12819243151) (lf 12819243151)) (node (lf 100949364644900102929465358) (lf 109959216463944) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17114734831) (lf 765690006005432334) (lf 17114734831) (lf 17114734831))) (node (node (lf 936845489248239752) (lf 107212987531294) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1499191) (lf 9372026936926361485336) (lf 1499191) (lf 1499191)) (node (lf 1777815) (lf 13959323728) (lf 1777815) (lf 1777815)) (node (lf 8121147447) (lf 114361557975096) (lf 8121147447) (lf 8121147447))) (node (node (lf 1532059) (lf 1144021520621748288) (lf 1532059) (lf 1532059)) (node (lf 532541) (lf 9371765736944066543656) (lf 532541) (lf 532541)) (node (lf 12986944728738600517712) (lf 9127297032) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326211) (lf 1153025969217847332) (lf 3326211) (lf 3326211))) (node (node (lf 26940786647049) (lf 819747500822282280) (lf 26940786647049) (lf 26940786647049)) (node (lf 97926681079912863791333380) (lf 116560447340598) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500755017) (lf 738667308729532428) (lf 66527500755017) (lf 66527500755017)) (node (lf 3342661) (lf 1153049059365027882) (lf 3342661) (lf 3342661)))))))
set_option maxRecDepth 524288 in
private def p31774 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f928f7c03501791f5e44287d6a30b15a40bc857b027e14ac85290d50b1e0f640ca9185032545c62b59170a3db1a148d051eb874e3c728f4d17b10c52076442881d09e94686383870b0b791eb61c487ad234143ee26690faa3cf14fc8b744db899a049429384daa3871ba438c51638aea12dc294858a8f5b1eb41bd91628fe71c8c8e191768fe31fcc3f851778f4245dc0ac517f90660dec8bf51e59116205e42c881682df15cc1ca816ea3c70d3c0b251e18e8e45f42c151df897a16428eec57b076a42b28edc51d23b3181438e51d78aea474216dc44f05b547561cb83de874305e41d0516d89a2157216dc3ab06e20dcc16d916ca3a7428401051d182960edc85251cf81b200828e6c4b5091d472e0918168a3931c8c8b751c58af647120b7c72302de428a8e3c5090a2247161cd90aca38722144419178a31f1fa43f78885106a1eb4419918f033d47068b48135106e067c3dac7f30f691f6e43487daa37f20bc8dec8690f4946ee2b491a282df05bc8b751b9823e008289dd13b033d45fe8bf83cea36f21e443b873ea36b0b141b851b38fd21fbc44288350f5a20cc0cf85350b0545961c5916522f144de89b8882a36315ec1d890aca25f15ec1d8912ea35f19f424451ad8af20ea40d3855b0eb546ae2bc83a92149460e8c187aca3531cac39485bc8f671ecc8bf83d0a34f15e439683b50ec1469606a848aa347133426d51a18276455a8cfc5630ada1fa4415887507a21614351873ea33b3bf41e48ee2a337019c0ae5199829642928cbc4cd09ad465641a8832a16742cc0ac5193826a455a8c8c579077a19fc3af409b883a144a04cc099000e026a8c7c4e50b054636342868b0b79462e167836ca3131c941bd873ca30f0b3c1b846778ce219dc2de518582da02840298118a2a315c48a85183910a20aa1d0c57b0742052c0d351518b0620ac44287ad11064542090c571024143660a490d8a30315a40c9517f906a1fba8bec82b22f7221444151798ae21c141c58746a2ef043c0c95175818e02ec01051738246064a8b8c125032545be2b88705072a1d1a8b6c2450b7945ae1d6814b215945a628d8582a2cf1d1c8b2c88322c722143f483cea2c30e342b981218ac644c48aa887709c621e441685828233048408c8020a2bf15d42b4858ea2bb1064226515ba18e1cf28acc87910ed455e2b9838502ee067a8aac5710e4644c43a3915390ee21e44435151833e13cc3a3514f87661d6a8a6c13f02d1452e2f78758a2931cf42c190c7a18e21da8a3c14302d14516167831ea2871ba439e5141906a1eca89fc719227b20cc41a886ca2770f3c89cc7ad226f22143f4513582861c3418f513387120cb477e51318e461cf2897c13f2159197e2ba865ea25b14942b584d8a2570ce4290815c8f8301bc2fbc7c110e21e222fac5f70bea144a894c72d224f1c343ad4063837217dc03147e190da1f7e41a87a88b2b174431241cd8ba219620e0c1bb039906be0d781c0839b029412340af815e15720e5c1af0fbe1f84438884d0f821eec0e681cb0b2a00040e047fd90521ff2892c7c50f6d448e2f58612a20b02948825121883a0082200c3ed0801447e292851280c7018c0f250cf808a433a88ec6350cad06260c481870041446e1cc836c8eef1ddc0025119830e0dc23e7c5dd0cad0ab63e782aca22f444432e51158c6e19723e8c8710fa11eae0ae87878f0e1eaa42fc05f0a2510461f9841090831fec426885e8f8b21c43e047798ef21f123c0c59d0f022102889c655222318dc31c855c8f9f1f0443887cea21f053419142c782020b1a886c17f06e1442e3e888710fbd44261f980470bc61032883c5b10cad441631d82468f3f06c40e6477d8efa1e7a881c63b0cb11f4e3e188730fa5440627f8322a1ff185c0cb50fd8a4a43ee2b584da8f231e443fcc8610ff143e60db80470bc6071a87bc6450162091a41ec779107a167232fc5670a46163232dc65b0b42197a87ac1b300a2073a879c8850f5943c62f78622a1db1cb460b4a49949243b4251849514c929268768a4f09322922548c337065a0ce45484aa786620cec55350ef8946181484650ed94aa296c24e8a46a1d701342f581cea1d308e411885d70c45439e058855ca1cb1b942e986f4a1c70d341f450e1815a15725b5c86710d21fb23c2cb6b16122d343038b4a8f0721ac43687830f0a20143d4843309e2056a86fc86b21bb216440250db8aea14a425c858ca1b3033486a4b6b96d62c4c3028b1096d718243058b6a8c571b34314c62b0b3e18a286bc1f503d2364286ac179034942ee2bb90baa1a7434c35286a320ad434e805869f201943461ba844f8e621cbc2de418383060082224c44f09f61122867c3f309aa177c20850cd87e6178c09784108c7b18fc31e855ca19714b40b5461782f605f401046158c2e165430a50c9830602ca863c87910594316229846ca187116c24848198f0a2062860c3b1184142fe1a8812902d513b627984ed0e8d42f62ba84ab2177106424750b9883215d4255848aa16f1cb43ae50b5851e0dca859c7ad110a1e821b7c74702df1ecc41a888c82cb05bc27f816486db0dbc2ad836ca163179c319866aa15f174c31150ad830a069a855c52106661c62854c3892145429e28884fd011e048c1a8816aa14b05e40d350a38276067a2bfc51b0afd428605180a70ab9) (ReplayFast.packedGroup 6 0x4a6e26f910905f94a663bd8822a52f1c343ad5295884a2072949c5d508194a460ea829ea4cf0754191510f83b6443a932d2670e29492e40f924b24ca0fe437484dea51f075411c47778eee1e62946c641048d4a2e89e8586a4cf13bc21752658c0a1c7a925c803103e181421784ef0e3948a6229847aa39b07548d9c2cf063546be022840ca31f034c90e50eb8702435e0ea831aa19b199c23d50bf838a070c2084aa7806e00ec26c4885829a21e602c851290e7159c2c54871828e0082434c32f2451219e2b1926490c315b48d947838ada463a28fc51f0f052166296926689e305dc278485182ee492a426c03f2199212625691ae907f15dc8e6483b866e2a9a41cc1f321ad0b1e0da82c6906b07ec87548298a4e42fa2c3c56d0b0d0b2e0da82ca859306d416442cd836a0b320e7c1b1039d074e0d881d2848306cc12043ff87da0ffa201c3ed080511f62b7847c8b0b15b42c247478ae21d1a0d1c573034506762b9819c834315cc0d047498ae21d223a2c5710e8912062b7848088f715bc23d447f8ade11fa2a0c8350a811dfe41a877e900f20d4403478b90c21e2a410c87310411fde43987f68f3721cc3cd47b990e61ee2406c859101913d643484f4903f21a4433480190f22002404c87910111f9e442881e8fc722143f144178fce105a413c7e710a120963f388488fff1f9c3ff479590521e523c6c8290f191e76426879c8b3b21c42ce477790e21dda2cec8390b39208e41f859c904320ec2ce4541904e150240fc8230a812006412854089eb207c27a477f904213d220bc801082d00163bf8004a5131bec90fc72702ee487a943c5eb03a306c40e852858276067e2b9819e8b0315b42c0528382f24a0609f81a68e9715c43a550ab8dfe42aa854c5732151452e2bc914aa4ab14b492a512d899a44b286cc57b21b143562bd90d4a16f15e485b50c38aee430a204c3f30811103e1f9840e8dcf1344373410d89a604320e3c1b7038d07960dc81e48b2315d42c8458f8aea163a2c6c5750b19162e2ba858a89bf133426f44d9899a136226ec4cd09b911761fb845c88170fcc205440d87e61032245c5770915164e2ba8592848f06ec123448d8aee1232244c5770911123e2bb848e892315dc24847618af21d823acc5790eb11d762bc875c85bf06f416f41ab8af606aa0d2c57b034942b62bd90ac834f15ec0d3475b8af21d6a3afc5790ebd48761d6921ca20b06ec88250f7837643da93fc0bb017249f60108119027a059a93dc56923bd06b62bd81aca3a315ec8e850a58af6429293cc1770702498a93bc65b24eb19347815273883212bc226527188a611aa2bfc51b0ada05748df857e8f571eac41b526f81a649b60c283b1035315ec0d451998af20eec8cc526b8ba61bd42d58624a2d3158c39186fb24c9452e385914aa29f15ac05d812d032120ce2b58193032a04b408f880e819b182c066480f81720082402c5770832144a3d4c7e50f5d1e9e43f87a5906a203a26bc5790e5a453a0aac56d22d220cc417883510d221b43d29242819b133403485210676055427984ef02ba1e9c3d48859106a201443684310e3e0fe437484d6818f031c0668020a487148419d80690c16490a934c13f23b9160e2b68582a4cf12ec04581670a1e1132932c51924c9489e19886ff0e3113c609a922682ab1334290833b0c161f8438e84f110d621b442c8835100a1ea4218815507f2043c26c47e18a420cec034860b02ba1f8438e5265a4261cf2906c3452419498e2b98135033d2dae5b583cca4c3043c8d1525f8c161c7292ec7e907a1496e30386fb0e39200e4348802a4b346fc0aa52578f4a21a43f683cea487490c0ae5255827e022c0b351fd8ae21c9c8fe52538e3a218c441c8850ae2220c3a35251a27a1c72927c88511064936393857107221c143a35151a2a21394271836ea3bf15d48ef524b8a321c9c1c99150a34b15ec20c84af2349492619892478dfe1c72893c57b0776449a922c45308e147ee2b991faa48713cc38e5241882a10ca91fc6ad10ce21a442a523d836e0bd291cc2f524720bda3bdc00510521dea912c3af244947062b991c0a47704d40ac50a38ae60e5485152038af2480a91cc043038d46be20c91aea46f143c0b346ab8e3a199c355886a902318a4796415f910a20420aac15f09ca055291ad17b10a548ce3f883d48d571aac42bc85910ad48961679224a46307b46d5522f9e3a0f1478a522d8fd20f4a915c4ad217548a609b830903f60572913c7250df6487a89dc573227548961a29134a4271c6443bd21310ed488e1c28135079e44e48ab5221a2b21faa90dc72d2435487e1c9836f8ae20dba90ac5212429459e2b89166a3731bcc2de4131826246e290ec57b029606140d6521b82fe461a90cc67f0ee947862b685630e46478290bc76706820f8a90ac1590fc21c62894c3970aea1d9c894521390f22192908c2cf063b0db4138831b8636144418e520f8eca0f8a1b7c36f033d483609281432417149c0b452098a92152c1b8516b8af645aa903c37b079d481606780fca4070ebc89452018a56472a8ffc17f0325472e0a18345239547f637d838722cd47ee0cf913907a547e689b83d0a3ef0b3c1a282f6a3eb15d43b491dea3e701fc0398020a29315b428c8563229143f626690fca3e30e9c1ef47d9860e0d843ec87e590f2)) (q (ReplayFast.packedGroup 6 0x50860bf8194a4c3148493090aaa80b091422e447b8a7611ea930d26102b14d46229866708e24d443a252158dfe48528e7d3eb280a42940bc81a9025a05248e7541f8a92152c1b951c38dfe148498f81770f6242cc40f810f2385507625d86210899506e33f875f0eba13f4385854909b2468c2ef91a8a833116c01054178c721172a0ac5250899504e3b283a907c9504601e804109b14af62b5812d2579503e06780f4a81b05e40ca40c7a7d6031aa05c5d1046920ce30b8832818f031c0c1d3eb035606a40a48182a81346843af54078192033c01054058ad642949f5817909fe05240d4819109b2028402080208333020403a8020831f063c2a58198a8071c9439e517582f243649f581a922ea063a8f6c75b23da1d72a00c4ad0cfa1b729cac47108ea11549ca84008c93146c2c1457f8942158c28d856d0afe056401384250856207429b84cb08d61924411877d02294ffe3b2875a8f7f06bc30888250f7d4ff6393939ca7f701d430b53f9830a06a29fbc4ff0a1e112a9fac42101a2122a9e4c08d27914fce38291e0901f02ec40753f1897603fa94fc181253d4fbe0a291c4a7db1c6443b8740a7d7051485253e982f2064a9f3d13f0b054f9630893e380de4f863c68846a7bf1cb48e3875aa7bb155c3ae52b582924ad2866c4a308a6105486653db81a606a29ecc51d15ad4c1e3b39306a7af034c0d55307a60e163c27e84ff23591dfe3bf871ca60f152c2a483a9260e0ea43ad53d58a5212e42c953d38c9a1c9439f53d181c206a29e7c3a707c94a160bb838f216704ec8599284a79b091c147872b0ec14f2e329873ea793188425d8448a78f13fc2c74fd39fa64f249e38fc504d238529e4c24904be097470d53c784a2094c7154fd39fa63d5c6fd82571e8d3f4e7e98df904c63d2a9e2c24904c209747f4501d84a2095480c4fd3849a092c6ff4e35a03a38d412b8fd2a78314649e053c38a66160a9e0c52115dd10de21f84370a253316347829a95e72bcc28d8cc4a77f094412e8fd4a73b4e742c053bd8df61bfc51153bb826e05629dcc6fb0dfe30029dbd1950b014ed638c913da27a16029d9c521103e46f438e84f302b14ec62588590a75f14d4299836ea36b0f648da5215826e48529d6c5290b1d4eae8f4924ca7531064256844ca74f0e2409d8861079d4e960bf9362a7470c6c1738230a6d34da42c153a1880e04b48965383a70611129cfc2cf24114e76441882aa737456439e528f855e4a3a9ccc0ab00414e5e0708490a72b16743fa53938c761f3a9c8c4b10d021b729c7c70d26f94e361ce938b8cfe1d729c4c5470b154e1e374881f21554e16973882aa70700ec208538187ee15729bfc5e10de94df633f875ea6f71d941ce93798cfe42da9bbc2b707320f829bac5110359077e12181df00410c761a0831ca6e71a2c8d4514589fe13f41cb9144a6e31f743ed914123cf22248f3536f82ee0e4c3939150a6db1bec38c441783aa08ca002c41700094dae31a85bca6d344f48555367874e1d6a9b2c7230df61d1c1c0935a863b0e5c167831d07c14d8e3968370a6c30cec303871ea6bf09141b9535d905e46f441587d7026e05640ae810f00ce0bdc11c82c503920c229adc2af07c14c4e0bb93128d131ffc3df46838d121a0c2de53598bb610329abc65b1e1d4bee09d92faa6ab21d439c535388e24d463d2888ca69f1c943f35345903e200c27a871d086604cc19393448eff1dfc43647b58f6a21ba9a6d1950b054d2e1a88164a6931cb43b05347a622065a9a2c06702d94d0e20c8488a68301e40a08166a4cb207c4019264a5fb193497e846aa67f022c0b2533d88a61f9a99dc4fd0a22059a99cc04108154cde2888168a66b105491440dd81b2037401053338e263c0a998c60b249120fe340883ea65f075c032532d81120592995c08902d94ca627d850f02d54abe38292aea64f178c208532585e6439417e5323902e20c2990c49724514c7e1c78177250949f60a0927ca63b17ec38a531b8832130a98cc50d09214c5e1dd81a6a62b205c445874aa6270e4c931531180821032987c6810911479623d91e50e894c3605080bca61705f405e53098ad20652983c511034d4c1625b93038ad214a42c653018296435297fc47125fb14ec39c42ef85de064a8e1d1c323454bee0bb92a0a5e31c8c37d92f0a5f30ef497bc72d0eb5026e02d809aa5eb1c8c3a252f389e61c62978c6670e894bbe1a19266a5db14ec3a252eb8a7e1d1a974d0a101794b9e879917b23cf479c85152e58e1a0ee43ad48738a4621ca971c4590ce61222970c0a506d94b7e39192dd8df61d1296dd16f23d242aa96cc18503594b5e01b8092a5ab16ac37a52a9828e4aa2969c6fb0e8d49863749260890f18f4243845ca48f0ccc92352d18832122a967c5df08214b3609b833302b94b2e37d91e09043183c410884490e3053443852c981ae1232963c0d701f94b164158582a5871a0424652c1a2fa160a95cc55b0ec14ade86c80e9017202ec95b529da53a435242dd0d90ad64ae240cc47b0d4e206442d52bf825e1bd295ec0bb03314aee2b490fea573453c0c880e901724ade86a92b5828a0082959c38125631bec957c7230e8d4ab628d8586a55713fc86a52a985a20432953c5df08194a9628f871ca54715a42c652a18e4e0e3c1b7529f828a043294ec0bf08f9) (ReplayFast.packedGroup 6 0x15e42bb8c630aea31c415c80f118ea127c6804509a9622c7c28485790aee318c2ba8c710a9e150c69682b918ea127c68080f10329142658f8d09070252c42bb854f0a9a15ec284827d04f609c41b98ce31a6a349469483931a6e2cec36984791a65142658f83812962153c2a6857b19a6142458a8b1906e252e46ac450987021424285832329720c92669cb1f070252c4284850b0a8613e41c98cd3230e0c8c19282e305ca468c6094cd3872a0e042a7854d162a0dcc13b8cd317be0ae450b4cd3872a15dca498bd8963f34241c082b519a633946738d27163e0e4c1ca8a14963f0e046738d27056e0abc2bb857b19d609dc8928b03163e2c94679866707ba34ac66e8d4899e715dc2bd8b1f29222c92672ccd31a123394673c27119d5339615a83810af2349c6728a35071e288a672c5790af627f2669ccd30a9e15341c0837304e2461c15a85791a22288c1ee8d5899a7153c2a6838106e609c413b9187056e0abc15a8577265e0e5468f8d0b1a422ddc6798ce703ee07ac0fc8cd319ca52946814d218cce287a66ec1f703d607e466e8d21294a357a997c5770af64cbc8928b1ea65f15ec89294931649449668f8d5999e60c146734d1f87ba3442684c54f0a9a0e0411e837319f2347c128825904ae33866728ce128923422696c579148934a62bb857b07262cec3338b409a4b15dc2bc8c1b1822289415c9493182d347e1c085090a16079c1578d591629344e670825719f1337e08e802099b700fca5a4835837a06ec1ba41b1836220d2114c5070a164cba10bc1e7045608a410b821d19ce33946698d03036200a42e38835224a06ba66bd4a106e1335666a86cf1a5a34940f68cde99ab335c6898d1f03f6335266bcd2919ae07bc66d4d2983da081c69454c180ae0242a5cc2e3297135562168a049a87350c692825d1aa952fe43083d2a97b06ec12385b3004134761248d1ca977520c6aa8d3704a23492a5cc54f0a86064aa5bc01d001e02f2a5ac5e1038d512601f9448a9670294123803f0b42071a6acd267162a0d0c58243019ab20c046a154b18782521aa57c5d7295b00fc0e354ab85160dd2a54c6e10599529e0bb9262a94b175c11394a38072071aa50c27306e90c0628485790a1615ec180549b88f228ea2cac6c10b29521e2ba85792935078e2d681e3004117ce2f981e4962b15e42bd8b152942522c5a1d4871685528658a85790af62c645f1949f87262f1aa4ec05703c9526e3b78d10a9330f6c688547585c20dc2693c5090a1651d266cd4991a4e33640f68d18a93352640f481f319a9526666b81ff1a2542c623c90b0a30f153c2a69186a92f012c03752fb8e0a4beaa4ad12528f9524e3338d0aa923199c6b3548f8ac64dba58ac57b162a52361c6838b070e2c5a58ac5790af62c545ea8385164d2c562bc857b07060e2459b4b058af215ec58285790af62c54583839317392c562bc857b070a0e1c58a548b872a0e445945489809a51eaa43c38f18350c061df827906410b261af83010591521602681d0a90715e42ba8770a9031a6ca3fc5e70c2151f6028947a960b2e04582838d171d51ee2f681cea8f3028407144178686105aa3bc0510bd6073aa3ac34106452e4e5cb8b93092e2e42a39c1cf28e31844a37c8250f9151b6295858e9b5708041038daa8f230bd426a82f2816f00b41ff8791016d51ae2ee865ca8d30e949ed5467882a126c23e5465933e266c0104ca381c24872643c2b507bd0a4e288875905261d6a33cc67918fa126c6514c77894a31da63dc499093a31ea63bc49f094e31da33cc4970942321a075c489092203ac263441f8cf2107c2444105811621640b3861d0a1e104422340a9820a02a401054638a2e161a38dc6ff0c161c6aa30c51d0c0a499298ac667219a1c1498a514f824a15ac29384d92346177c8a7819101721034045927d02cd517e7158f5704da4062829d05520121a848294ba58c0e18145d2545d9e5e3bb43508f2aa8b7049426c54598b66169432c4dbf9b7e3da47a081f71b2136fe6df81eb0406366a6dfcdbf03da3eb2418c857106150e616083e49b2f365c10081f50416361a6cbd439040e07bc6cb5457a8ae516480f5439a8723622a2ccf6304d238daa2bd4571ef6097c72c545784ba098c7055455806e025aa22d4451ea638941348feea88b511412b82511c155116a228f7a820f0bf408382dea87f5154a1f8e1b04aa37faa1fc25b287d51567298f7704a63fa2a29d45304ae09a47a854539c3e0944703545181ce03c4245544f8a3212949da535b869a4d6a7ffd0791ffe09447c7544d8bf6005c00783f3123a247c048844b0c0a245aa25d44b289a3df41328f6ea89b0974130905ea8973d64810826b202151262ee81c6a88f4ed4486525186624942a22ce5904a63fbaa21c60520f151066f282511bc150fe1368f4aa87b0d7c76d543ba27a1c72a1cc1fb1e71494628c860724a2160aa1bc5670a46163aa1ac5190b05464627e9190a86718849d4543189fe0e94852542f8ac21602a16c561094a16020ecc29903b2113aa15c04309bd50a62b59196a75f04ec37f8519072a4ebc9c2d3850b054a2e0bf81968eef009c93181a10a7205d40b9804b09ea04541f78776a4c3207c8de92608bff1464253928b23b10c260d881b5061115fe2ff857ea84f15ac8ff54258f3a0452a11c52102b1))) (q (q (ReplayFast.packedGroup 6 0x76c11c553b85520f4a90fc135243d523699c903f08152f561c4838517a93366a468cd9166d54e61e692210e75457629484ab22b954de37494c7170d54d691f871caa6746343b0552ba1e645eca955531871a44ec29f9166a16704dc0ac90b30f4214fc8bd916ea4470de4911552f8dd2531c5e651fb82ee0e148fd552d8dfe04d419c886310ca21b487987d722b21f7c931830719f614fc162810f0e721ba417d48838df60e341e991fb0fd214fc441552b871a54a6969853f24c5549e1d591b2a89f15a4291944eaa4b148419c871c90ef21dc39c54d788a61054a6b552383764aec0528020aa43186c30f91a8aa3f19fc1dc829eaa3b12c4340858d09f6123aa8dcf5f203a3f3aa71c6ff0df62f8a820c12329c540fe095818e9d033a2c73d82511d0133162d781bb0b6a33127ebcfd71fe241041ae905e9faf40fc7f483591fad40fe1af835b207d54661fa84cf0a2542fe85f823aa06b546481a86c32075546636686c72061545e6888527254e538293ec4ff24f9545616a950eaa2713dc2828166aa2316842d48626aa1f04f4086550d89ee14140b4533789fa4cda0f1c1e303c9542e0a08064aa1315242ad8190aa0f423c296808b017649fc2d385af082218949fb5505857212d49635503837a06e4190523789f648daa80c41d00c9423e045908f1a3933661c28cd8a9ff113422385d5082153f60298035012953ee0918d110ad6149ca7085df081a50440c754f982fa048c1a891ef02c9135e1d984d724324d22a7ad4f509d553de0bd81bd05be16dc30b54f58a5a3444092843502cd298e252849914c51aae37d86aa8c9704a4a7743fb8946192c1fd846a8e2f1c5c271871ea9e71a049a1534f82ee4d3aa78c14301120d2c0b6526787721c340a1834b24cd23c61c2837b11e153be1a8932ca9db0bf417986e505bd53ae05e8190a9d3036c86148f1a7a622043f894d491df23bc4788020a9cf0e141c48a1480f7050403d8166a9cb05fc8b954e3811e4d2aa70c12521f5537e091835102d14f1e0d481ab0a964f1aa6ec56b02fe536e0978192a5a312bc96854d98d0242eaa6bc6fb0e4e199c8f254d586f20aa41e6481995e22b5c574864d0c0a128c22984151031534e29484ab0b1950160bf819506e602e4a0254d1848602f2a67c6e9298f15a4a6354cd8966437ca65c4fb0b19437e06b868d091d10be8d184d50dd20fe438f90df085d53262b486e914e2531e291812f23455316259858d09f613fc2458559034949460a4810300412a5e3038605152d33661c18387164d335666a8cd88e370cc438d50d38dfe4942829d0d320a54f4e2b293d2a79b02ac9e653618a424d828ecc51723b1078e0dc81e2a9170e2ca45467998ee19e263dc49f18f536ae1028daaa98718eca3553df876a4f7a80ec24920392bce9e08af2a48f148492352cd8a424b32673c56919cd103e2ef840ea9771c8c8bc53d98a424f628a2c3412289486e1d7921aa62f052c98b48498af22122a5cc13f238952d62b490da89ab148c26a54a18e4e0e1c96951518e460e348a85419891e1234210941899e70b3c0e281c319e5526615e94938eca0f8288fc70b0e0e46a433b875c89d7133488f4487a1e615cc392915702ee13ac3f340ad8aba02b424352138df6484c898549185fa0bcc37286f4a90706140d2545b87e615aca27c12f09b14f6e1bd93d2a33b46741e183c51dbd11a68258e3b08d241129dbc17927b54eae0bc9468a6c703ec07a808d097d34c61f983f50b5a16942928d30a65f3fec815824b20dd470e1f98d11001e16dc2d28123265a071c37a82fca30f0aec892c39907bd42663039098a11f16b42d286271a1218926cdd3b710fd35a62b287390a7611c405a818e9acf194c32789a49ac705fc1ce93629abf0d3c1ef4d59910e456439c4d4b89324d42688c56b1a2135261c992b09a770e041ef4d378a46159c8cb4d3587ee0fd425980d7091534ce1f983f50b5a169429484b91a631114223808d0c4934be1f98d109a5b1ccc2ae4d2b8246063a694d08d20521a5c8474d278df64ff2692c21f038d34862ad81929a3f1584a274d098976342a41ccd971a1220e47a081ff1b3534761f983f50a5a112a68cc3930e8e3456279819e9a270af41f441bf837e50fc135945286cf0d9c2ae4997963e0f924c1c997092e12844c14997932e126c4c04d118a4e516a685c3f307ea022c2968446820b14b40824d099b2e36d47ae81ed1f45340e11094ae9a0315ac26c4cfb8672508a679c31b03b607740c4844f06e1032e065845b0915339e25985908e8319842fd86d689ab159c26c440f89aa103a39dc73b0a661d02672c56928d9338e1c7833323853386299853f2381337629093ab248d334e58f83de98c331846698d3104ba3452669c24b1a39318669d8d1904a234ba58fc39922092c560038011017919d6020854d8bb610422a1c67b0cea16f2284c63b0cb90c0623c8bd8842f085c58f827319d633e412b8b14842f2c7c13982af056652ec15982af163e0a042bc85750ee6359c2ba8579055e0acc10b82210ee6334c58f82730a86142415194b10aee153c2a68c611ac61c4c6b482e906ea0c02669c217055e0acca418d4a98c331cc3338c60963f142467d45438a1233eca4c8542962b33ac12c825119c1150e284854304e633ea2a1c5431a2633aa2a1d4b11a5a) (ReplayFast.packedGroup 6 0x49563b293cea42b0d341ef4d3b869a34ea8bac3a707c531b61ce92f6989b1144229871b17ed305e1d3949890532c0c5bf885116dd1c6e25694f28d0b1d941ce83e0846f08dc3428c7518da048c9418561189a305c5ef86ff0a321604417881f10521c64193871b229931362508c4d24aa290263ac123027e43548f1818f10b7039401a930c8d0b08dc3429265046e1a146369175189a2904250897b12f205e43ba865b0ca6319c42d9094982f45ac63a8c16a2eb08dc3428c6d159e45d45ef921524cb04bc63352158a3215842c1882f103e42ac37490fd18cd46e617e8d27807e02f263ac51907020eec6938c74a2eb08dc0a5868518da14640bc9317214a31d41c092ca8d0b1a1466191750a321584097812b137626f464684a114da1604063882b07020ea48d2d17b2562332a8bad1a50a3215840bc81930ad626ec4de8c8d094229b42c0917510560e041d4917b255e332a8d2c3a102f22ff42b581928d0b1a14661ccc321db04bc2b593e898471c8c61146858d0a04bc87646858d0a1ba487e90eda75629b24e2c17921da4292342c3a10d0a2712876c1a9014249424e2c3a102f2064c087812f15e22ff419992148d0b14642a3856b15e22ff4855886d232a50bc24b8a6d234a32ea18ec44b2636112211bc685063a31b428c8561105208dc5ef8143138a3134250858118ce20bc688856b0a4e0494a8b83f9154e49940b5860b06962e624e2c9c518ea20a439185190ac2160c41690d7a2b2308a4e2c1430af21c34a7a8c66846f0c7434288290eea31b428c856116821bfc4e28c4d046e128463a90a7872a1c8c9ce4829a14e1c6e2938c66846f14642b08c4d09421604417881f105643cc37f871b0e321c545cc8c67064e17ec68895172212021411b882905264c7c87649c58d0a0c746368b410a5a429c4e293af18e9429e37494e118cd2716342831d0eea31b42b08b4118ce13342b581230af214b437f8c6d0a32160c415882f21e6207c98f92270e321c5460b8b99064e17ec0bf872d214e023c994933f089a15743ac848309851a1618e8685159d25de2b084a12a951a1618e8b4118da1dd42b09545105e20ac879897717be46f440f86850dd2319c2b5812f21f61494626924317320d0c5e846858ac25514417882b21e625dc5ef91bd103e45ec4bd897921ae31d4386921b138a305c62694a72486319c1c08b990ad604bc3af875b06864a6c342868b0e5246e286bc5190df621449588719182e0e04193833b059e435c5cc49c58ac25514417882b21e625dc5ef897b12f21c3490d8c17294e319c1c0812f225a1d7c3ad840526e525de8de881f026a14642b689770dfe0ccc96690ab270a4c7c91d877718ce1ba463a8c17021e0e0487d890989fa4bda18ec31d138a2422ab9c08b23c7048c8f1490992162424091834f031e059401a8b3516bd55c622f87e6aaaf1c341d181430692063c0b281692a8714b4aa149c582460d3c0c78165266e27140a1920d239614b48a295430746555c6615543806a0f7c19180ed04322ef602b8094938b048c0c7834f02ca00d45de876b07d203b4aa189c4977b048c0c7834f02ca00d45de89c5938e27146618b3582462cd29f3c653265d2ef628c955f0246063c1a78165006a15942c1882b21e62ef498f8a31267e53ec61b4bbd824624d449b8bfd166b149ca7d917100f6185a18ec31d151a2ef459a8b2496db1bec9f34b3596ca0d0459a876b16da1bec29091e107020f8a59ac5210aca160c59a882caadf0df477d556d8ad62f4259ad15924362cd439283410aca2d7c2b5812f17a21ba46114bbd96ca2a342b28137066614842c1882f16be207c2b5812f2156491c93086e90a4a2f441a68784863b0c745de83412a9e29caab5c48d092210642634bbd977a2bda601d04b20fe0f6482f4bbd98060ccc37f81350a4255b4ab58c3d263e0e3c3d8881f237a1f6c38c9247259a0c1c18586e9058a07ec17b834d177955b60978cc2aad753746615569832e1cb40bf84cd0af215ac2ae864508ba02f4a08868d09fa4d22ab3d17b2561439e2bc872d21ce0dcaab2c3f909bd558e329873aa6cb0df478749578ca635a218ec957068214642b28583105620bc8bd91bd063a043c0978af1026a48ec0ab833b00ce2edcab1876b26ca332aab1c34107460abc9d1c1d527450c7618e95618682553a4acc33b1e050c762b28a6d12b21dac18e8a3126de29ea4acc3410ad62f4437485650a32160c416915912b21c94611c6530e7107760ee90ae97a355848d14959a43628c24abc5650a32160c41791bd103e20b4404882b21e62f4437f813b263e558c2b594dd157e25644ab90ab248e0ccc93086eb0dda14942bf8c22aac7159428c8583105643cc5e8931f22f6472457886ff0cb6159428c8583105e46f440f882b0fae491c1998ccb186e194c1ce93a51e060b141a68869176d2f4632d86531e1e0df45e894dd17f95586292929aaabf0e740bf872d06e6048c1a7933707be09dc9a4555da212137aa83c52d011601eca838166aab706dc17955598942293aaabc561186e4dbc66555558dd2554e29394e0aaa301dc224554f873e321a947c347251d5536290815d0e3a019c2fd8238aa9710ac23a554999c21d1aaa3c1c505f955162b08648aa8729ec9d78a1ea7fb12841c993fcaa830d1c15d91d4aa7f48ec8df8648aa7b)) (q (ReplayFast.packedGroup 6 0x506a027c13b0dfe14642b0954506664e14415882f21e6207c98f9247215617ec37494d9009e0c24a138c270fc22e3a184cc910fc22eea027c5190dfe5514417881f21561ba419992470bf6536409d91bd02ba20ac879931f0ada1d9402782c11a1a3bc41f284f504160e742128b82809f1d94aa2882f103e42ac3748333027614648de815d24761bfc41587d7061243cc2b093850ada1ddc92f838121f613f49be4005813608dc002804f13a20b0492a8a8f0ac20f84329872315121ce4a138875249e2a021f0c6e921fa2a220bac39d216d013e02784bb058214642b0817507c21ba487e8b3126e621d443f917b232a4934a178b63092e18745ad43e18a321584855886510da45648ca942f092e0f8430e8c2326e62cda30ec7650cfa212430e940087c34dcc5974175831e02e405d82c10a3247fca138547271a24144818b6302ea50bc24b871b16b505d639184bb0dfe20ac417917b103e4abc3a29247070219842fd92090db20b5433a95510041013e28c856126d21ba487e89f4800b013c002856107c22ae40ba86e921fa17a61f78af525ce21d20bac561000a0f8455c81750a321584913942f092e2bb42f483312a0a02345515227905620b48bd915923924dcc5614ab9858249522f4c6ff0a32158438c886510da45648ca942f092e0fbc2b5852528b6064c2ac937315710fbe9b98aba87c3001437f85190ac247fca138547271a2bd41ca8723273a125c38d8ae882eb47243918173a1ae221a027c005009e1ba487e89e0809f013c00285190ac205cc96290f322f6472498f8ac282e714642b085830dfe1464415882f21e6207c38c9227064e4c7c60b8a92809f001428c856126f6160c415917b239227a2002c13b08461bfc28c85610ada55141999385105620b441787d71012207c8de8309248e42ac966923b0bf61ba4033802721fa497c16084bb01fe0f8422480b50a7214f40b9817507f211b440e849707de17a40278004a9b30af4a6c525f8a320ccc41791bd24764b3437f813b10561f5c18490f3263e15b43bb838114e2497c51654d9869a4d7292fc76526f129fe92f8a7ea927075414c53fdaace21d288fc56110a22aea626c8872561076625694d88137076411b8c4d0ad6146404d911f23fe55842b08b1b1b362c5a88fc23703b2026c62689ed292615ac1a0929b0dd21bcc37893fd223d524e98d89eea23f4c6cabb911ea3370e8ca49511f966e23cc47a83a32b05026e626856b099a4e8429290fd0dd2447c16091ff0976063c0c980b90a9e05ecab085190ac22c5c477809b26e5447e626912d21fa1bc437986e90a4a516c4f6931b223e466c4f793fd8e4e55d28cdd31b2aee2cda414c7650cee1b6c21d86d683b308dc626856b0a32076416091ff032605c48cd88292ac24b462b08aa9154a366e2508d9b26e520a62b09545105643cc931838107be0f941a0834d0eca20a40aa8bc926262fb28cdc56b0326153c0b891ff0582146487e84bb0dd20f84ab0919a95734af44698ab910660344968519b8a4a516c95e84cd0a32158455288d10e4a20cc9c7809b80ee107443d80fd089a207caa5809a87c304d4aa2882b105e43cc8de9263033a0e0405f83df01fa0c9c8cd41d9846e313428c81d929e64c6c1f095850df615844ed93fd13ad56161cf856b06824a6c37886f313d2226444a95838eca1c3433b875eaa9717ec37b871487c315ac1a0929b0dd24c6c28c85612a8a20ac417917b103e0f8437d936f25621c6438a8381067617ecaa543e1873e15ac1a0929b0de21bcc98d9545105643cc2b082b7026a0f843b288cd14a6232c51a815502ee284c0ce80bf03aa150c14f510189fa4402a79c56129e64dbca138a14a5c34b8405e54f394461d941d388a11146506a0eccc4d0a4a43f4896945b0de61bc40ec911f29e64c6c28c85610b064dbc415917b25620e044eb86fb0a321ba42b08583105e207c38a85fb0e324dbc98d83410676552e50082b703aa105c174831aa9e7158428c8583105a456498d8a3526e71c949c7521582f64aa288fc3410746447a0eccc4d225a43f437886f30dd21494a2d93a10ad614642b08583105e207c90a86fb26de1c6450a817f032e275437d85610a32160c415917b2a920cec1c088a113fe0af42a194d103b20dca90ac5610a32160c417881f0dd2288c90a83270e321bdc3b283a726f948561d3911f8eca526487c82f3037a19dc88f875e989b14642b08c4d242a2d1c59084a106821604415917b26e60b0490783df25662d8a9b9c5190ac212842c0882d22b24c6c598926529e62d8a90acc4d0a321584aa5937305824854abf834107be0e04958888d232a5514a17958189422b5aabfc8511799485637d85192afa2f9c556813523c21f841c0921516f14dceaa5957f0ac24dcaabfd31b1435552eaa582c12ac24954600554baa96286aabec34123a94e362a4876527193136aa58c4caaf74ac43919579a2a64e3aabbc7252aeb0df48a4554b86820e7ca7ac2b707bd483e1d1920ea9e71c9c9c7c37d27954dce9b78a2ca653125c530531b86820e5c0bf82cf24120db4179819725ef0294693526587461d949c74c4d8ac2286c1608c4d092e2c845fb925518024dbc9328bcc8c3b187436d84590cb949968ff85470e35313650d818f016a12ec16085190ac2160441688091e163b9c1328c4d08e1) (q (ReplayFast.packedGroup 6 0x4bc5b18d5113e917a62f48561025e2cc4469924c97f304bc54445e997f20b04097925516c510c621885e917f12ae629294328bd32ae4160957c886310c455c85e917f304bc4fa4b5d97f220b255cc12f164117a62b0812f068234ec1c092b1110e45649b98b30886310c44fe926513d910c609782c116c610c4590451f8c16147a0abc12f16b9013e0028237009e17a40ab48e1892e50ba2f4c10f216617a4470937b275e27a2470c12b023a04bc08790b30a32158437f82c11aa22bd41ca8723273a124c250849715ae2ba447088e30c3b1064065861d004117a608790b30bd204bc4f045e9821e42cc2b0812f157217a288fd15907dd42ce09d9545066646fca114157809e00140ab82368bf3491c0ad81fb0615055e0e1813b021e0ccc0ab812f284646f48cd937b198d077e1ca90b282af043c1998521025e4a1461a404f800a08dc02781df02ae17e26a8c765073a50e22fcc12f1559077e11b8005009e055c2fc834103bd21de43b871883bf0e5c097811d02560b3c1b6831b0376238c0ef4685814a02f230ec0d100ee03f22fcc157025e499488f8af482af055c28c810f2a8a20bc8de923b06760c9c2fc812f16f20af43428c01277247841c08c87143517e6aa28519021e20bc8de923b06760c9c1cb812f023a04ac167836d063647340dd891903bd055e28c810f2a8a20bc8de923b06760c9c41590f30ac2055c2fc812f2afd17e60978c01179a2de493c949882af551428c810f026a20bc8de815700ce48ec19d8327105645ec2fc86fb2a924a241c0812f170e0adc9d145f9aa8a14640878135105e46f40ab806724760cec193882b21e604bc9328bbb18760af4a5383812745013e002804f038704bc577404f800a08dc095811d025e070c0278bfb059e0e5c1b6831b037626e40ef441b8836078433d85f8838704bc0e1926517f5070e0978c3509e2331a027c34117f5001611b8005009e1874545915303864dec5b441c38e4604dc37f81c30dd235445ae834d21fa2c3c3f08b48838715940e190aaa2a72ccc8a98b690eca2ccc1be8f14a2a704dc92683911112207c8a9924721560d343748b0f16ba182c87e8b488c3b013c00282370c3a46d4a138aeea3cf12d424651b5a6f60ccc09d86ff236a479c1ca91c90e46222496d87db0dd20c1c16282fb249e29ac947c56b24bf43f4aae524f873250e2913c5d90de9479ea138cc6a36b0ccc0bf813b0dfe47fca138549198e0e548e488890fb6454c8da8306a3371ec48f3515386661bfc40f87db2156308e18386e9058a0bda472cfef1faa09747a9461d8c3a2af497d8afb074e1d9447288e728362bba30ecc2322a631048e4872325b62224374881f186a491c2b58bd121fa0d3430e5153874e1d94a1c8a2e9847454c97d8c22a2a71d941d3838f06fa4182611c38f02760ccc29085650dfe194c1be937327da21d437487d7198e0c1c591c56b21fa137c162910905f5013e0028237009e2c8c6118397059e435e90491fe9aa31ba4ab68b5c98470d0461189f69a9315ac2ae4c238aca2ccc160919b07be2da41c0957a809f00140278aaf046e0d04611931b072e34ee16083de98470d0455e8c2315f6466c16089e298471c942b283932af24ac260bd159271d2d1625a868125911876610860b171110ce1c9957a88630e8c3b283e4809f001411b804f08620d04aa7843282e71c8c0b992b0886710cc278926514ed10ce98d8a2e88631594290857317d22874160861d064e0d345a28b7b179e182c03481770e4a4dcc43a887f10f6201c40f871d09de13a42199571086118762b283e907be1d941c08c072562221c8ac9373168a2f3a027c005046e013cab085650ae62d145e781770e4a4dcc1be887510fe45ec30e8d49180d18763b2861d1aa215025a2d42717f50f860ed802085a71594469404f800a08dc02783e1143a0d045a282d3145d2fe68ac9372968b0e8c3b2870d23361d7c82782770d6a29fe7ef825920b51876228845310922fe220bc7190387435c432404f800a08dc193804f0dd243f417b8bfb059e0b4420b404f800a08dc30e81c3009d105e932841683870c9c19d9265242a070a414c56526e5105e19d83270387070c169c4f114ed070e4aa895317120af4310839f082e4a3c0ea81c5038601f418d802105a6150c14c840581560a7a027c33b064e1594499893116f62f3c02782bd09e21c943d78c0722b21ce45fd864721fa44b420286f11051187600283e1a636287204dc0df0041013e5bd8bcf182e4c4c603400581361bfc28c8561046e001402783e1150a12842c0882d105e20248ac881f0c3a255c3748a890ad64a6a30ec327069a29fa1f0c61d07c20b040c780bb0a32308ca1784930942125c47d88fd168a2d1c2b588330326108406885590915308e0c782ff105620bc8bd881f248e42ac374871b0ad6509c26f819322124c440bd8b8385f62bb62d182de8e372d1c5b1860b255e34ec586461d8eca18741f0c51907c250bc25089f287c320bc40f90ab0dd2491c2fd83330dfe1464a6c89f30c1627aa027c519009e0f8438d8561244e50bc2508add156a4724469d15326e51c6ea1386ff0a32158457a83950e4656049ce43e18eca0f8430ec2c1279d10962b584de87c3013c28c8561084a0f842c044258942276a1f0c04f26f620ac879931f0eca23544698abb074e) (ReplayFast.packedGroup 6 0x107403e844a85cb159438d82e5063a2a4c5c5864d22ea196c8dc865b06820d341938569032605f40bd8171031e47fc23980bd000e00fc01a82fb05be168c2d5862503ca3ccc55183dd1072240c5bc447386820d341938569032605f40c791ff296a02ec3148f3307ba0f64551909905c2071c2d082471fae11cc5c35099a132512c1ca83932a5d42666008c3b071e512a551d0991545493e0298090a2eb15a40c9817d031e0bf401f91750ece16441f480f1017945d638d865b0ad247fc17b82c505fa15a40c981710c9a15948ba8f030e26493c1f78af5157621d4391837d07261f8c1b0524f9a0a52947944d598e4635628dcc7671e6545d63268f3097170c742b491ff05ca064c2ad8b8b0ece163c27e936697171c6c5c54dd38ece0e8c94b4d3d8ece45d2693cd051e052e2e5788c3709e2332a549c31d0ad247fc172871b0aca1ba45fc81930ab62a4c193834d068249ac5c5864d1e660f741ec856923fe0f943b38aa316ff181c7944aa396fe2a8c43b852115352dfe37f86fb16fd2e962d085b10de92e2e2b48b8b0ece163c27e93cf07ae1d6a5c5cb8b17fa2bc496d8cca953f14845784a93863a15a4172819302f6063c38d8bf923fe2e94157926b19b652441798a9f0b42168c16f864d2a9e2a4c57fc3db1e652a4e0c7856923fe0704326819302fa0f8c3b38a9315fd2a8e3928723171d2a4e05e80351a0a2a4c3038f8d0406374a549caa315262f161be839320bd2bfe8258fdb04a23daa54fc569032605ec8ff949105e6168c16f839f031e15a48ff871b24d6064c0be8bf907c61d9c6938a9f017a194c01a8d3d15fe2f1419d8393157d34f682b8f6b040e3702693d4910b4615a40c9817b23fe0bccaa782de9a0b3a5c0a98d84974b15a40c9817b031e1c6c8ff83df174a336c69e4ba582fa05ec6828d27007e52d45d24d3da9220bcc2d1839f05bd349e6938d05a9224c9417982330b460c5416f4cb98b42091a5e2c56515fe4ac4443915907de0cec5db4aff95fe0cec5e24ba5974a06dc2f086f50b5616dc857861700ea075c11c4ba5a9224c9411d85a50b4e4fea442c5a129210c76172831d14d5104ea0f91fe863b1c6c1e0819b009e193432d8f330e36196c17283c10336013c326831d069a0c9c9e085730ed60f741a08aef176a2fec09a8607054e1bfca9a8d3d0efe124c24c841321be32e2239c607054e40c218ec3c10336013c326871b239a11cc38d876b063a22148ff839d031e507c05291b8910b1c6c17283c10336013c326865b26ca30d218ec71b0ed611cc1e0819b009e1934172818f17f24a8444291ff073a4e94a0f83df21ca1a1413b8035269213f418e92c4910b2fe4374876b249e278c9508bf90dd219349628f031d2e341478f81531b0a00d49678f2308822e9468385790e1a22141578090a59f19342b2845f24aa28ba964c0350d094b162638f2309462932927c64d0aca0f7c9278f02a543177c020841097f32fe491344738782066c027864d0e36196c2398f32961b181c84d44738e361dac32d83c10336013c32682e508e60bf40c791f1057603c407694af21f2112458644738ed6196c0c780bb23e20aec07880ed24d62c34967844885cb11cc17285230ad6063c0c994112615310e29081350e321ed40d147a78aca11d43d3873897171c943918c42953f2a7c5c584f117890c5e18c83170a254a6e12e8f94a50b15ac176925e974b0abc5d2524f8702493c1d192850e4a1ce443a90f3294e4c7c5575285957a0ccc5e752558e4a10c49aa524fa49e14fc0bb873927fa3102927d24f10ea1ce439287231881493e879917b24c64ac457d42e585ca0f040cd804f0c9a1c6c8e6c65b1e6535666ac92b092af13e42ae42e58782066c027864d08e61c6c4ab83d9284e0d3432d82e521fa131c31490ef14990b961728f0f1e323bdc1ac8a2e92af1c6c4ab876aa36b15e487b80a50aba454e3958246a20f17642ed84de97f3168c88349578782066c027864d08e61c6c4ab4ba586660cec5bd49578ad62f4437886f3032605f40bd855b031e509c32d80bd001a003c01f941127420bcc27e84c705be0e8c3b0868314923c8a239d2bd08e6531ca2794b50de61032239c71b0cb60f040cd804f0c9a3ccc1e0819b009e19340c7871b0cb615ac8ff8957064e0d041a683dd07b22e942398abd153a0e3c153902088e71bfc32680b50aca148458690fd225a1ba41fc90ab10ee219429d880908e52e965e78b7b06fa0a9c80c4b0d8c522e9479449578e361dac1d38c8691a70ccc781471b8782066c3488005260a1da4a1b856923ea18741a6871b27b202643b485690326156c2c784fd26ce063c2b4819302fa47d405e803f000e1da4a1b834d06820c9c0bd81710b22124c8ff930511a61ba417d82df0b4616ac31381e512060adc41c490382761bfca9b92a11775234e37f871910ca20248ac89568e370f040cd8691000a1da42b491ff0c3a0f040cd8691000a15a48fa876906823c541be8a148c3b0adc1f444318ae64d3a0abc51d1915001611b8005009e10c40ab45e9883a1132218c43117f217a437f85190ac2043c199813711a61d0c391812f023a04ac4fa82c10c3a16049ce882b105e0e048bd881f237a34ec923815b05c60bac1a6871b00ce0db458684bb01fa0a1c6cb461d920a240c24984a1092e2d1c30e8b5a91a7))))) (q (q (q (ReplayFast.packedGroup 6 0x105c8f3c6e918ca04bc60bd28f05f515060028565182a1c942788c710e1a0ee42a094a7182e1eba62fc75b24321d822a0c005182a13c463887250aca04d4290865326e621fc43d87df103e05640ae810f0a82317c51f45418f4a001460a81770ae6150427491b90e321c742b586e921fa137c62583f9085a11aa62fc45108a6317c34680d70ebe479c3ba51418fd614fc32991b6911b46f4a114747867204d429085730df60e3439187470842222444687a1228244ac3bb8158884343cc8bd952883b7075454e40d190e2076c03a80d1084201923f3c45302be1f9c27392289883484460a838d188148461c2839318e147d61c48bcea3cf19f48f351f18a9234828dccc65070a30d28d2cacd070a2af2209c3392445001600284130ad214ac2c6920102460d3c8f194e502d246040c780ef006a050430e809529ee10f417b82f31a2206dc2f086170b6e1bd28c3c64d1ad117d62fa81e4a24b16942d68624a13f16b42db87112a3133160dc8cc49a5b16dc2d983f71a591e462d285ad0c45187609194ef29f116be2d385af0c4908ce2d385af037206dc3118232882700141a7812308260fa40c791e323721e441e0861d046e196c32691f1213e461c8d2955f2aae44928f8d05b0dd21c4c17e909b043e52ba8c3c64d0246063c8f1834f07d203b41f18381230d18760028413069e18728eac34f29e9104e002834f0f22001409191e3031e104c3b5955f2aae47c401a91b9224a087c8d281c715da0bda8dcc0ed006a006405e51a5843e336a892d49115da0bca209c005024644941cc8412a30f15946ac8a76a2eb470c05c91f2882734ec20951258eca15943c894f50702331cabd8c34882705940c792c90825446e04593f08f23001409294270ad634bc2938d110f2253ec0024791a74201ec8b8834f241a2cd4a7b81b70f2143be0239326a1331bec393839324a530062d085a90c492fe601e8684978b4dc41ca830697771c6443190f322f64bac9314443888618a25d1c4af258d041e08382f496e70e9c3b54b0d8b42168c3994aef8ad6137c87e9107268d2a8e7b68fdf04a2413a32cc5a70b6a196254bc56b025e2f42549c59f0e212566a5a8909a57a04bc469c52323764a9c26a47b5887a2a9c20647358316157228fc41d09d511be31d8246846301d40ed8230861311bc298847485cb1ed498f400585ca2a8c18488d30ad21cd400283e18ece0e74484858e800b0f844ac85690e6a05fc0ca803d000a043c171834125c20d34193838107b2163c9d685152236147a1f0c735000a0f84549890324ea1c6e38d833b06662de21f0c73507320f824acc735000a043ca5a8a9712b20bac17183411ac60c9c348865b27b219348dc93b9056a512c28f839516f22ab45f384a300d245d228fcaf5177630046488607248e128c034851e92b352d43488a970c5215a432d817f032a193489280f121de2e8c4ac8ad6952f0d348c347358ad200143268691021e2fe45498735152e0c9c1a091a50ece4eb43148b0d14152a5e32685690d222bbc3b38a97275a18a2577c64d1e062dcc577871b15760e7c5e24aef86764d94a9b473595262fe4002864d0d2252d4314873505d60d04577876707b20f7484c4aefa0fe2bbc84d51b9864e1a44314838107b2446c84d860519211cd615a873495df181457751a593c253248d28393072a2f328d2d2b1111246f4290923aa2eb147c8ed511b8df64ac4444881f23b61c74867c60717452fe60028a9317f219349b28a2c97f30d3415d873587be0e041f48767296a159439a8bf915ea4ff41f74bf98c9a0ccc9b2954f17991cd63268565201a412c39a8aef09464154259837d187630cc37d826326a12bbe1be8c1e91a70c2417280050d224f045fc88d3176a29ac3038aef05c60d045fd924910c645ec8e48d63198d2bbe15a8c6c91a72fe41848aef05ca001432686910cb60d3448188d317f531b61f483df073a1daa5fcc2e5000a0c242fc8c350c9a4d925c5c3e907be0e8c3b544338866176c2ae87310ca92bfe21d929295470b941848aa3000a193457f4b7397760cec57a4aa39546001434890cf17f249ac1788b8a952f1d9c9d683e320b6426c54b83a30c0a181c1998b729717193478f8eb11e521814303823a954700143268aa315ff2a4c7984aa3800a1a445fc82f10c9a2a7c57f864d1e1e3ac412e8eea953f0d341f04a93800a17e6348865a88e705fc39683728867176c31c865487c30abc1ef4309825e0b9211dc0330b9e10043fe87bd035d001608783c1033600142b4812f04760c9c1a68309153e2edc1a08af117fa1bfc1f087670b224eb4249843319190f8637f8135199647241ca888907c2207c3ed85f88867182c03492a486130f040cd80050ad21da42c784fd260a04bc11d834d23ea02641848c6d13c210cc23943098782066c0028569260a04bc11d834d23ea0c9c087812b05c60d04184817f032a1a1488d430993c24ee409a9423061246f4944919b179911ce5258a0b00d23732219c37d145908ee09783c103360014239865b04761d9c1f183a317fa2bc4329833320b508ee087812f08e62a7c2198af11206332c5fe823b03bd240e1cb921123a910ce2b28c370866332a38dca9b06622ab211dc33317f9077611881dd04750f868d287a0864313fc27e83212a060f82239c3c1033600143b4861c863b) (ReplayFast.packedGroup 6 0x116c0bf8339026a14842b487a32a5645da3d1c17f0f4253246488ccb24f612f4a46837f0ca63c247858f0f084e1b04786445b826a05fc2b48193021e33ec3d1915906fe558a190c45b16460c825eec80922b24bfa22dc0cd064252d422d8569274205fc3968575099a25ae09787e1a5d2065a22dc0cd0fc20c9c19d833312d61f841998321019a4e84a5a812f08b6285a5e0c3f90611116e0bf856908b6065a3f0c3210fc22c8a5ddc34305ed2c8ea5a8a3c8fc30c84a5a80cd0a42531c37487e129c61c6440f8a452336285a3f0c17f0ad204bc0cb93a1296a116e16783ab25c10c8659180cd06421f8490d817f0f4215a40ca80b5189219442b4860509462f6c2b2924710ca202422d8470964703340bf87a1064228f40e18c6686430c8457dc6910ca21db48e6496b972a25ac5ed43218642033257bcb95153b0d0c4b5c1d52a4d0c8619087e182fe28f43d0c12f15390c860bf856929ba06540c980b9017604743d0832706760ccc4b68c67172a2f6c25e82cf064216323d0c17f0ad2064c08e810f032a02ec05c94dd026a3124a1187a1237a04d463384bd12da25ac635858d00421bec210919b09fa1f841c08bdb172a0d0c8874a9d8ad2065c469c5232822234a441c2a9110520f637d95308f6312ac20c85292706457237ec5db0ba211121f8c339026a20f2066c3f1019a1ec437e494f8556181c91f93608f631ec419c9223129d28ae15486ac929f30dc455c64d0cb6229e1bf8f0e907b1bfc1c482cd0fda0f4a406c70d07721d823d8c1c30f611f7e38683b926f91ec619c922314591bf606686f90672488c61d46f98672488c4a787468d070ce429086fb071a2eea0d0c0d72a39033637e944f07f20fcca6386f10de61ba429183392446159409a85210ad20334a5a8abd114e28c432681a11456114c24c846b1016203440f926110fa1c6450a87390dee0ee43909532834352d445393a10a46133419c81350ad205343418a1529ce42f493080bf0f620682066c6fd289e0fe4a6386e90672488c2b292a7019a4af451386f914610336a2794c7254e003488483f30de21bcc374812f0a460ce491185210ad2070c3b186030cee289c4398a2b019a124c20a8a01085e17eca0d82b307020ee436b8a150c8e54b485546fd847e0ce49118a35114a1d1a22ac76326f90fc61f884551479180e3b193b088ab0fc422a860318251be62519461101621ec97e46038ca60df454e445587e2304c09a928918d50fc6a63944f0de61bc41f8833b066611543018a250ca60fe41f98523099a159409a8177105221d443f90f30f4a529c0ce8381017e1be49d08569157a22b450b8a41029a28ec229849908d51be61f992a7001a002450b8a030e1a46340ea876122a60a82301c13515ed11560978523289e531c2b494b5047e4a9c0e18aa70cb6194c68243f1a98e25643748a250ca6159409a852102ee1c94414887710ea21fc43d84e90dfa1be487987df103e10c40ce815d0e2e0fc4229845508ae019c02585fb115628ec062915d0f2628dc301883c95ef28949448a44959b12cc9fa445b88a6533462e414d8e1a15a42ba8805083212ac0a688710b16185c22d855d0e9e122255ec76322c52abe1248f7a953b070c9ab423fa86e197c25e876c83871d8c93d41a38aca068c002823f159a0dfc32981c3155e25ce196838902761e020e1c2cf24362bec37d838d0e4635648b381c30dd20c9c17b43078dfe0cb438c42d3955e0cb43d68abc83b71ba459141a3847e00145668abd234a0b4c1bc81770e4a20a443a888121e61f5c3f187f106c60d8411e82c503b62abc37f832d02760c2ca6a83cd0346072457b82a3017e19fc14d41db87720c1c193833703b60c6a183c3b906f253541e68af705460a9433f949315390b4e11f8abd000a2b3457d82d329410b3619c881f237a1f6c92390ab19f644ac183830b0dc204041664931871a0e2460347c1836201343e047d3870a47d2166c2cd0fa606c211fc23f067225cc5e0800507020e141c68389179e301c498893302fe1cb426b837309fa1c1c38582450b7a2fec5e2c12f0a8125ce4b9823f06722f0609a878092e708fc2b2838d07020ce4002897302fe0b3c90d83710ede0dfc390904f0ca61cfc1a1888117821fc45c4c2a507a925ce2b2838507020ce409a8c4112aa254c1bf870d0ca6317c390873f10fe22043ef87f122560f5403382a3054a0aa45c48c3d06860754a90823892df0bf42ec94908f0315941bf87808fbb1fac29f91b68f030f3c8a0913a81a30344010423f800a08fc1998bdd06762e5c1938781059e486c63890eb23ce15940b94781800a08fc1998bdd182a13c463883b90e1a317c2a4855b12de064a20bc0b9017621c211fc135000a105c5ee86ff047e30544b9878118e21c8c5e290f525b51e060bf8bdd0dfe25d44b8872d0766135c9d2837309fa1c1c38582c5048a16f418387810fba043c3ef9422a1eb0b148f34973800a105c5ee823f182a05fc4ba897107020e54638872d274a135c1b982d709fa1c2c12285bd0f0225be0978c648f0331942a0c6f321f508fe37f8565000a25cc4b781350a4205dc392838f06fa194c9b993ed10ea21ec37486ed0dd643cc3eb87e3103e31940d1830b06c6491c09785eb047e43f43c08c4b0f92182c87a4417800a15942908541059e486c63886fb0e46)) (q (ReplayFast.packedGroup 6 0x34442b4858d2376177c3da81670282059437483f907e6124c98293a129ca0bbc30b818f127e25e405a87250c9a1e9a1f8c0050c560534082856929ca304c295858d0aca2c8c624851d0f42319c3268605147a12cc62e83f110511e8625e8a3c8c570534082852b0ad21634091862b1a2246eca7d93a1087a436c0b282ef02fa02f40c7462b829a04142b494e52402048c295858d0926339441184b9096612f4a77862b10ca15cc43986ff027621f43d082a911e2307c28e864d2a6921f632d8c8d176e32ec329851d0c1610546ae877e90e72ff44788bcc90cb0cdc1968b7890470534082856924025394411832d1435208e50d87ad14591e966889517024a00ec0b247a18c0a433a38fc327227513ae1ca949e89cf15a4a72447d88fa157221ac3ab03aa0acc14f441b824647da1e6c607046d068e38683af269104160d18a6b034615940a684e70a5a001451f81050af21334688856b024a53849d086e90e3e283421a8a1d071204ec1e6841b145d0f3637f833706f6462443a887b11021f5c40f87f106161c5c0fa83cc886b15e40a1870d068a13ac21a90ca8e3f053427381250346001451f87a112e62872204c5db0811139e0d18a4d000a28fc0a687a5141a0cdc3058a6b149a14742b58527024a5384a8b86e92822139c38f47a5834629ac0d18a4d0a3a001451f814d0ad6149c09294e12a2e1ba4a088aa70f4a287437f832d0e32139e43291590c02139a3d2c143069605aa3bdc52d024a4e8403d8d1107e61dea0d1c14d034621cc3d2832702464cfa3d2c14d02460534411808b0a5a01ec4db89b90f49208e296856b29c234bc325920d29ba4e8437487d3166a254c411891a90e704140d1814d29f621cc1938337176a048c9964873829a048c0ab814d000a322ca778bb506fe0a94305887324362fec1c48b6b249121ce1bf8c35237220a491083cc90470dec32982a52a71068e0a6800512e225d40d14819883212bca7f4807a9421f8689b94d48f43050c047834b21951dee30b914e820b1e84535814d0ef61e846458123020a4104a83818e8f431f8408280050ede05342b5852729c234bca7d86e9100e29dc53985650c9a1e82403d3a10a4e53842b5812303364cfc90694dd00f60bbc49883bf0c2e41841bd89528fc300140a6897112ea28fc0d1c1a30246312c296808b00f61e9693f818e820b05343bd87e1191629ac091852d011612ec91b8105088e01043d247e1800a05343b7877b0fc2066c90694dd12621f9e1df8f1c8fc325c44ba8a3f1896022c296812300f649fc3d2c2b922351dee002814d0846068ca7d8cc7071a4ac4391888722b21c562b2837f279518062b2918889cf4a2c51741a3884653ec632414d800a05340d144e1855254d222ac70d07721152243c6070e2d11f639690e706e611ae322845c883705fc39687e0829b121ca5a80cd13c2121ca5a841b019a05344ef94cf296a201c4f2864d103227a49d084cd1126225c2b4857508d6275c0bf872d12d511ae24c864d08a615942b981770e4a462492a887510fe21ec27084e709d21324265815f0fce1e9440f871508fa1994331846b08e2180406080c3104600b43bd48198aca533c3d04807a96a15942b48abd100d053624393a1099a0334a5a8899112a14a420d84ab10e620643b6814d12e6275240cc569296a1594301880793d2531c37486530f411e8e1c692b08f430e346ac44878836033424387a1100e278443e8ad70cb64f644558abb0c9a1e8c39688190cc20dfc1d9880d155a0e2482f48ab8c0a19342b293db07e22ba243ec4870ad2339ca66876c900f1e8420d80cd121219342b289db0946201c9ed832113ad201e4ed860510fa215c51547a1890e106c06689e515e2197c24984b315d61e841908abe8f43114c329872506f6159439f887f0f4a11ac1fc944e890f106c066848713c2070c32987a2890f201c2b2841b019a1e840e189df08a6121c2c589d6890f121c43a94cf2311201e06685690c061e844f0856903411e8e2b28af5071a1c8c958888722b20dfc39f47a18aca106c066823f13d20e34958888722b2531c19086e92312275a20dc0cd05c62762190c17f0f410b8e06685650ad252d4562851d06422b3c326860505c653345648acb07e2106ca6e8ab288371c94a67873887e3105422984a310ea21fc43e815f0f4a201c42b847d08e2490435680bf016a019c15180f4864303340e182e3847e2b2a066c56908360b8ca5a80cd0e5a0c840bf83570f46486c1d98373048622ac1f88a1a91571cb40bf8373025e55a23d1c569157a52d419c813524361e8c50f42e386420b8c441c6911155202e302924685c7033420d8321067205fc3d0858b14da0ecc9d2872d02fe15a42ba94cd032650141718cf10ab9162e3b183b326f1116e29191ba87e30aa41f844338a52106425584468837116c1908339019a04d420d88830ad214a4348876d0b1612ac24994b5067204d453484530c9a53244a78a1314e215940bf85690aea1334a2783f9086611ac781880b06864984511441b88b60c8420d80cc907b0fd4890441b867204d420d837f1079232e1678bba883752d453894b5299229ec294833902fe14842b48575099a4e840978541032e159446588cd06fe194c97493ed089e1bdc9de861908352bee05a830888b72bec22d47a387121e0222dc321019a) (ReplayFast.packedGroup 6 0x12943268d1f016a1604374882d09be20245e0457f8aca2b146cd8ab2861315ac09794dd033604d4aa2882b105a20bc4049159103e46f42bf804f031e12943269187016a1ba4ab283088aff1eb4329882909422f1c4a0893d1ad21bfc92386eb0dda15fa439c52529ba14540458873114a22ac563834115c22b9c54b8ab70ac61ba41be921291575584a6e808b026a303c9448c5a914b53742b2810510ca2294a6e8ac515ba2ad442e8393189921ce2928515011621cc4558909aac22b1a455c52529ba022c48488aa8f531ea41b149098a4a13fc48483a306820f7c69d82bb0c5224c4780490998ae158c0aa8b91068625ca455cc47183a0d04ab74873a9ba022c2b2810510ca21cc452c4a10b0220b48ac885d10522aca439cac5156a0e8c1a0837d0ca634ec32d904a90cb15942b5812f29ba5514416882f22b221743d68653105205544a784a1170208dc1a18f051e061b1c77f485da2b22024097819b0682013c54b84a50fa71ba48c347ad90523032064c0fb01fe032402980208f4b1474998477b8ef653ea3d0c3c91e2918ae0c3951487e30214093816485a7167442e41dd83aa547a089c1930ab61d1a045c3c103ba022c3a187e681170b4c091808b03ba044c0028ca482270774169808b022653741f88327066e0cb40b28b7b011228721f8c3f117f61eb461a43f18fa618ac0bb837b07e244ec3f69553103e1ba443941138116077408980051961044e169808b03ba044c19b920d24ce2ed2089c2d3068a4894906808b03ba0f048dc83b91df9022e16981dd0782044c3f387a102461e940ee83c1114a21943d28519112e20bc40f81dd0782135c1d986f726764cdc38e835116f2182ca728be7283e063c045808729a12296193933709ad2196a6e87a5914a048c0ee87a506fe05345e647a590ca0c9c19b832d02ca2dbc04787a490cb0dfc2938519112e20dc3f8814d079e248c49083812aa6150437486f1231a47c4455876082270b4c0ee83c105fe22944329225059e1dbc77c81510226048c74c4113858e04043ea877d0225219645282d3241a30ec09181dd078247c43a3c70d0772317a169c1dd05a61d1c00294dd19491d1e3a382d31212537455687a186fe05323a3c2d312121d1c0ee83c10f421f9e3b7871e8f43146444b882f237a0ce491d810f031e02d4396817f106a537409a815d103e20b4404835703ba0f0426b867f07661e8427e850d0dee1c1c38590b706e61c74122892f17de0dfc32985bd12ee3c3c5f386c70df90b4e48481dd0fce219416981dd0fa60ce49118bcf06fe0f3c3d087ec90cb29a443288a51549219628c8897105643cc854886502e229de2b594da8fcf0f040cd8bd50ede1f9a534c37f14d11e8609a87a094d3146444b882f237a0ce491d810f244620dc3f8882d22b207740a683cf17960e041e086530e2a1cec39086e918be2f3427e90fa92131d1c0ee83c112120ce4290922314d229dc44b88370fe229ec3b78f0506862e3c1bf8b8894f70ce42908897105e46f454c923a94ef29a419c922303ba18ae3158c2a94d30774534871e8dcf1bc437349098e8e07744848a77114a29ec5614a99821e47c440648a58a32225c41b87f1105a456441587e30ac605dc1c2837b114929ee55d856b025e34844064a77800a2b82484c74714ee480c4844a7783ba29a61e0876f14571cb44064a2985520f424a7c4a72495252608793b29213537457a4747878207743ba871f86fe3c52203c3ab241107760ee852b25460774900857d080e05dc1c2837b0f5a1c7c0028bee8e3f14ac2b3812909aa468c2ef87b502ce0594099871e880f1d1c2be89090afa1d1c0ee8567025234bc26a94fb080e00144a48b34921318ac61448a58e4a0d8c1e8824f0e7d1d1e27381dc8df30a941548a0e847f0d148a341dd878207743a18909129e13c437c8747047e22924a7c1dd0e8615f41e0894f047e254e00289dc921307743d18889237a254c19c81351212508a4a9c57d29ba253e3158ade90cb2ab43d68aba8ce314e485441dd83ba21943388caa9213043c3d9c56923fd19c61e0823f14bd0776a58886503ba1d8ca1b8d0f0ad2070c301858f09fa1ecc3388a2b129e488c61446718e5a05fc3ac81950aba19c4850845c8f67486c3d98339156e0e1448447b38f66488c51441dd90ca07744a98a2b865a0ce45554953929e488c4a98c29026a15a40bf8193021e508c5f78ca7237a0e243f6953a92a7488ca6e8952929f1ecca6e8ade83bb219490d8a2b064e0cdc19c8a99156e0e141bd894f15be15a4a2794c70cbe148c09785410f6a124c37483f915c62b54884946103ba1fb415183d09457486c43287b3244630a44a9c953144704bc2b488d3031d1ece55b8177070a0dec1f8913b0fda207c43986e9298e2b7a0cfc7b3033d2796301867d0962151c2a484890a1a1d624dbc495266925ce0ea870d07720c8a4b8c00d231923c641588f106dd25ae28c889692a752d45144931926231f43058bac929f52d44ee49318c0e18145cf491b87664e92484c3b91e391eb619687ac91e314d42c148ab8dee1c345e78519227e225e2b18582912714649da480d8cfe203243ed23310dd21ce27292f290cb15f431548238d1a13023d3c51109ad1e8637f838905990fc61c29206829b146419693a6800b053408283f10c560014a7d852b024a))) (q (q (ReplayFast.packedGroup 6 0xe9c5738ab715562a5c39191c90dd20df49cd88868613022c0aa80d1033a14f4563419d81a20554193808b0336159408285190612013c2528581105a20248ac819d07dd0c2608285190aca2acc5658309107615fc54a9373011a21fc8ca82b10b022e8c24b8ac886132acc46c88d70a321594266812f242a15fc9b990fd2742149443f887b0dd2465440f85810926129424b82371592106406588710042201403b86f7263a4ea2068c155064e0ccc19d80d1080e0c2427c8bf116ea158c32482bb105631b41ef8d51070210845fa430981160c245eb440781a253740aa83270116066c2038541809e13e43488c6d05761c6a203d4dd06760ccc0458bdb061353740458af683b70b3c20340d182aa0ccc06881db06122fc429ec3272a9d0c2619983270ac6192441590f32a9e0c24a538bca89d3158c8e043098702321a0edc1db011631520edc08b18ae022c19385630c9220b48ac812f0ad6303c5e8872506fa450a068c15506760ccc193808b03360414aa2882b105a43cc404915901a2013c34884a5033a076c22b83df24f22f320edc56505764dcc5c3419d825e1f4c54b40d1820a5514416915910120cec199832701160c242b2812f0ad619dc3299373242a24fc4a18b81257a2f440c786e9017235a4068843682ab05540ce94dd15be0674a6e93c102aa022c2b281db09f224820edd4dd1595067604581db02aa067456f812f21f61ba4570890910e510c6097818e833b05540ed808b033615940828519033a013c2528581105a20248ac843107dd115e1a08b8a886304bc3e990fa833b2b2c5598725020a14642b2812f21f61ba42bf865326e60df443b887510fe45a4274919515a610c42c0845108a612945648849046d0556045815529ba067462a8457194913e690d839708eb0d0469d876b07c5115e29081350ac61924379882b105e43cc8de815d021e47fc22b94dd0a4204d42b98bef13321bfc9d7877719560e049c68ca7190e434c1a68ba888af0b3c1cb9208833b05540ed808b0336067402786910c9a196c7998f031e1e0f643b583dd274a3bac170825d1d61067629081050de6043c0c780bb016a04d4aa2882f237a05742b294dd0116194c0ce80672a8a20bc40f882d10122f6c45592470a1a17ec4bb8c491032112ca7f8c5d07f2124c862419d8a421d620aac1db02aa115c652819d011604bc2b5945b21f6150426c86e918ae4af40c78193262205c45f88c2b13421bfc1c7861706fa310c03b86e7017e12ec16080fc88af076c0aa819d0a4204d42b186490de620bc08788a50ad643ec93086e92aee2f2a0cec19d0116558462b419d8a42022c2b186490de620b408791592ac2067487d8c54833b1ba4607872506fa1cf20aac521026a076c045819b0aca0414aa286f3105620b4417810f21e620248ac91bd02ba009c27c87170612013c0c78691094a193405a865b230e11d42388f030dda14f422b8453069a067402580c50f261fe420081550bfe1bfc5bc4717aa8a20b48ac88090a421bcc087882f026a066c2b590fb24c21ba433b804f094a461a33bc829178d13e62908105026a551441791bd02ba019c379810f105a45640ed808b033613e41848341009e1a44326865b1a4d13e62908105026a551441791bd02ba019c379810f103e20b48ac88090aca43ec42e88650dd21c5c32993730bf635a49398437892e30420edc1db086e2b7c04581db0cee10dc27c85150aca2486082808b03362b2c556804f0dfe1a442528581105e207c38e860715360d3415d8c6c89f313e456f4873956e2aac39287ad8dfe0df443344f98a2a1eb221bc67703b6145427f84fd09f621cc21b8ca5026a158c32486f3105620bc08790f3237a47fc0c7815d0a9202ec05c806702fe04d42b98bef13321bfc9d7877719560e049d2934906e60b54147828900ca519221bc8730cee076c297851509fe13f427c84f70116066c2b281052a8a1bcc416810f1012063c05a8921009e1a44252864d0cb611c47818f2308a60d3421b84af16fe2ec2490c08b11572f6c9d784d718d521ce33b81db10e63294452c5630c9220ac8798c29263e2fba439c67703b614bc28a808b0336159408295450de620ac416810f21e620248ac8309009e063c34884a50c9a02d432d84711e4614f422984af24c62fdc1c78c328cef076c045867710e6451456548738cee022c484867703b6145404587ad833615940828acb009e12942c0911f105919de0ed8515011619dc8a28c550eb30b3c08286f3021e101e20391fe8cef076c04586772ac23152379c5632a7d19de0ed808b03360414aa2882d22b20c241a0804f0d2249da184c8291825076e28a94dd025e15ac2928873061219dc0c9817115c22adc555872506fa1bfc09d838f10ce076c3ec46778a2a14940978873061215aca6e84fd026a1eb40c981710ab622944d189a118562fc4392837d0dfe0e3c3ec82c50dce19dc65892db0dd2305a373c65b195a193c60146778ad604bc0c9855b0dce0b043b283e90eb24a1433b86f305f5229609a85250ad6145427e85630c9220ac41790f324c60e044528155129e22ac944931f17ea4ffc5f948ab985a2e141a68d3a914b2f941c78c1c8f5b14542928873061253740458c570ac6192441590f3181e4c7c5eb43098ad604bca6e808b03361594082830925a21bfc2bf804f031e) (ReplayFast.packedGroup 6 0x52142cd82ca80a705b40b48053006e02a265dc5c10bd610b434f8610991b17140d883ff0fee1f0a620cea704923b2a5d1cc41174511f6396857908f9101620282469907061439690b5234d31c6321824698db15ec0bc8ae898d7319c8be94a098cf14642c3447f82be45ec23f4c658a420ce438c4c5f8ab605ec4394c5d80ae084c04b4c539eaa3da40fa8f3a989b3a8c75282091d5d310e0bc81a898833104621825d04be394a621cc411c6209a4a2f4c4184d609b41308e2a974731045d18dfb04de517a5d1c265174531067af8e0704c63dda61ecc3d040207f47804c3d9dd2081476f4c3b854a282a61bc56f0ac24cf261ac3c100fd1206386876088ff120423f84ef25d930ce06a94c50a8e152c245850f03490b36415917b294220bc37d813707160b3260ec383240d305e98f918312d52b2656482f6981b1d9c1f14c07a3d252ea5fdd1e50a6e2fea601c5630b092ad655a858496f705fca7b47598eb2336216cc3a716f5061e0c382d882af14640ab4bfd81ca53f203dc52d00f52fee28e934497ef0ccc9304be5836e33ca5ebc3f528992f562b1915090674af44194bd18aca4f6a5e7d3190ebd2f0655a8586977705dc8bd90f30e4e34625dbc38d0cce1d2a5bac13b16e92ed6a55837095d72bac2c24b8fa5ce2e3a5d5c3b326911d2e879917b0e921d2c29f8d149747099c6ff4b8f905616125c5c7230e7d28a61bf8a28970b465444b4b818a360cac9d34b7f869a551a5bdc76527150dbe28d8135072a1c149c28ce10a6a0dba5bac70506dd2dbe28d889696d7203c87f48f184ba3e2a210cce1026a146437d842111e12c8e15283d295f713fc1924af78e421c5257ac37f20fd11c6329847081b70ce406d4aeb893e2982574c4cf27012b5612b8fd495a7158c39f4487866e121a564d37f05e52b0e30286a6957f158c89842d985b2543a55ec1bd2ab52ad64169159155b158c0aa486190c254ea553c13519f52a963928a9b8ac6225c863873e95331e743fd41558e4a193c0aa4a978a4a111253fc62108891f6653f904e81b7146430287d9094e20bc4a4924a8137036c04d4a7ba09e416c1358f6c94d318441ff87f7108928761fc8afa929f047490a494186822a5a49ec12f09bd24869e68298921315dc20f85bd089e45b246bc70d07461d7a30cc619089122ae16c810c914b373c7c381ed1f7121de158920487e30d441f848738a0a05048e948658e4e1e4a08dc13d0236059a42ec2551d95216624b8f2690933ad40f48ec2907f1e84782483580ce08e2207c045081d20663b98f14900b0de451443d18f060f423ecc4a70b0d1e863d08ef08f93209c3e447d3882a518c415815f26411ee60028baa8f5b4d343f747938df6494a315c11b0c551dde3dc81ae8eb30e345ea471b83e6522238bc3c3078e3b82373c0bb207d19de8ce8f068c97094476d457f84fe1d822a0c12329dd10be06b883e87fb15243ad407f811601fc1fe8c5481d714ac25e92a280ff01fc075808b07fa2b1c32f84b9188e12cc62984150a3a12f462c86050926159c291864b241a04a45c88bd7066210ba1fec07f064315f400242d1876642da0edc5db0bb2465a0b9c76f1e0903ae075808b05a2022c0a8807f03b605cc32f84b906410b8e1fe929883b7022c07581db05c6196c29ec37d09f3193c78742e3800a3162168c00518a9076e03f84bd011601fc32f8c5502a20b8a0b9c2e3181d03ae2be80ea820b081c75a40d1871e13a203fc1db01d6041406882d11346268409194ef23c605cc6958bab00fe01cc8ba80ed18560df430b92a92a1e0f7c0bb872517e20b141c086ff02760cc43ec42d183b60d3c06841db811603ac0828c5681d7034409181db01d603440bf91ff0a9220d40b942c187020c9c69d4173831e0d3c8f1862b22e903ae0ed80d12ae6076c06880eb29f60d3ca7791e32386063c03f807301da02e41ef8381074e158c28c81730b0220ac416917b22b24ac461d9373195505ce2b181730942266c6148ba928ca32ac30b837d255245a41988bee82e731e40b98c9081d7158c3749553069e53bc8f182c105fa470c0c7807f00e603bc076865b036e071c05c91750c2e0f7c1f485a1027a064c3b5824702d2151c3ab84fb01d619e49f3932f0c9e329a160c2c12aa614641a794ef23c60f7c1f482fd05ee470c0c7807f00e603bc1c08765036e071ca5780b90042177416886d92772198434084f90b0220ac0af917b0e96324465589b7197d13e627c8c79092e320a27cc4a10936327a0edc0d109f253740bf808b024653bc8ff862b0a92063c41a853d03b6315405c80bb0ac625b45ca8bdb23e649f437f833102ce224c29684a11891076e09181da8a7b048c0c780b9017605fc8ff8549106a18aca7785630a321ba420d8c5512da2e545ed91f324fa059c2968c49094244f43d244f981a2022c27c812329de158c28c8c1318aa2e549b9887f10f6465440f8581094a128411b8c4910b214b42fd823f24922f6a27cd5530dd204943bd94fb241a24fc99f89250e4a0c9c3d6404f8ac614640cd804f0c9a12942c08bdd1059101e43f83efa32a25aa0cec559032905561be873e81a303440ce94dd15be0674a6e8155064e022c0cd8541033a5374068808b15950c26046862127920afc85f419d81a20674570808b02aa03440ce8ac7064e158c1848adf190e)) (q (ReplayFast.packedGroup 6 0x14c2708a3d009e29bc3848a1b13c20ccc29088bd117215f4379856313ea0e6c0c28c4327de471c0d3850f02921bb40c9818f0a8e507c52b80a5004200fc01a8287051e320c329876b0bfa25bc74e46ed830a069c621812b138a49440ca80ab283d1bae2708a3d0ece29c4391876914da29bc3848a1b0666148437f80530e3a1e4c431839522f627d497881851a1e2982027c10f14de1c2450d89e10666014c2708a3d117a22e40bf804f13ea0e6c62193ef238e069c8ff818f0142295c28781490a8e157c2b4941f004229ac01f8035050e320c147876b0bfa09d41ef45fd94de1c2450d86ff09c228f41a683dd1416365c41c8c4d0d9a1224994404f80a6138451e810f14de1c2450d89e1066604dc29088b7117647fc0c7855f0ad202d45358a570c92013c9d7882d105e1bb43758a711012207c8de8765248e057453685fd0c0a009c252864d27291c263c384e1147a014c1cb8341059e050c18f870910df048c564478780a6138451e8397059e0db41a091b3117a27845c282f705ea043c5f28a0b0f0e27d4143921c8f0f29bc19d852100a6138451e86f3247629ac3c391290ed221bc538925b14d92e1653789e100a6138451e8397068246cc167836d170a1da45368a9d04e2282c93582a70676181c8054b8593c2014c16784e1147a0d0453583970dd20db48d98a6f12d620bc40f8b8514e20a240d14b8594de148402986fb0e320cec8694a2d970a21fa029ca6f145a27d452b8053000928b62708a3d00a629ac45e88b902f215a4a06819302560e944e24053945a014c536856314de1f7e20381548ddf0d3c1f140538dde29c451680530fbe2782575c193281a220609589c48fbf138451e87df13ea0ea43b2937d0a2246aa3efc4e1147a1d940bb84e9071e1f7a029c6ef14e2138451e8765117a22e41a78053110227d2029c3a9027e4a040d591ad09fa014a440c6ef14e2138451e8a6f145a1d9460b87de8ddf22045368a2d0dde286c926888722b22ab45164881945a1bbc50d924d11121f6c40f8705072215f42708a3d15d60c9c1a6834f141627845378af3249204dc440830b13ea07ec0f781f5074a0adc7ac8daf188600e49274aeb89c228f415b8a2d0dde286c5758c369877410452584a114ad2bae1d283de910305dc1c984e88e83145c25088290e7f431ca1746ef8ac6138451e8a2d26de433a301c51925950b4e16986ee89c30dfc39f89e10c0627d44408a7109c229ac2b1936f145a458487a86e90836286a39fc60313ea220453884e114d6158c1c6936f145a0dbc50d83ab06fe3c1a301c603064e220453884e114d6158c85689e10a36160c415917b106e1fc4417881f105a4564391837f0e7e0f5432382a309c222045388aeb14da1c8c1e08a6f0ede1beca9287410e89180e4408a7109c229ac2b190ad13c2146c2c1882b22f652ec50d814b076e05e40d68a6f294228b444084e107822a74a938a6f0ede09ec61d8603201d43d64408a710e4643fc8b250ad91024a0c8e883b1223628b2440d0fb13ea13841e08179262e43d451687a7876a1e9c85644e189c243ec4fa481386fe0f3a301c32d14360cdc86944e18c06138452546038c0615a48eb8575275a29b40bc83c111021db451691dd076a1cb42828511188602b43b044e194de475c50d860314da0cb437f851d0c0a295c251864d09c1180e0bc856923ae22f445c88130c06446c51691ff025606541d889c48c074c1452585690ec6180c8af859114ae298427f8493082a114c94e4813a3ae286c409881722b2222ca5d8a710ec6457c52b84fd25f220a4516488194ae2f448838880a237286c537832d06f647f453851078fe2441c50d510f827e537a87aca1b14d643d4883cc1d21ff0cb45374d218ac6146c3d68d20a1eb1fbc8ca896b14dd43ae98f872506f643cc8cf50b5877a4a0a651c52b25452bae5758a1b071643d2575caeb145a0e1c85a4aeb94d6158c1e090eb071a27d490e8ca3017e29845758667093e11fc41550fb811629ba87aca1b255e223c3f88a28a1d71d0c348877107563c7285aca6b0ac61c8c9b7837b13ea42d48cf50e78a324b04a5050db875a4a0a869ca9d141542d68bd90b50e9133c61db8cf08fc31f8492650cf874227d2865c13706660562862c32b22c942fe37d833922cd42f683f8f7b04aa3fba85ac667076e33c4530503fa6ea1d823efc7df143530de97d89f48e970e343a5925c8e2f125ca178c37105519de33b919d0e2e3bea7b4c399048d3bfe88384df234614949884efd93c2282c0348a4a9df3118c21483fe9083100442086ee89531a5423c84a88c973ad43258f1486bf3a64783835906be3b2a766cf0f04a23b52761c25b1d953a661ac835d1d99018603181e500c2144a6fdc26b1dd537e6a4a81ae9b9f004400480949b3711e452a4d69802200240484d5da87e514c13782591bf1100e2018114887f10fc31442cb8dc20b2a3e5c0c50f2a1f2a6a8c5c7035d05b6181816c9a430cac60e4d1f86564eea68cc5d50c4d34563b493b09a1f0e949e84cfb872a4c52679c4bd0ed2164a0c0c181034933c60a580e1035530ce2598c32966b53ec9d08b3499cf0494a134a999e3a50f477c44039532100a670c101022133660f681ff1f4d332e6e6842b20d5331e00d800d017932fe22c8490989b1464a1d4c3d987a31320b6c7c50fa2) (q (ReplayFast.packedGroup 6 0x1d8c161408f99ca1d8c3b3800900f6328c02c84c080f7328c03d800880f30024651807900f703c4695407980f2048c900800919ca1d9c3b182c306a241040888219003601ec0de85a70b6a258c4bc89250cae1814327904320ae0c0c7de407b801233943b38763058614aca6f813d0a1e048c9a083f1208242d403c8ca30afa130434694e9004223e4002896680f3002467287670ec60164a7d8c6880b34104161401b8c5208ac11681648013016467287670ec614ac2b48579024600240c8950902f2006c03d807906a241041f893410466185c15488c280f7048ca7782a9054a2f0c0458b108037048c2be801b29de01ec1538c5916820014639407b85f22c1a00dc1230a56006c1a8904129be0fc411988af0df90026091805919ca1d9c3b1852b1946002403d93410282059c0778bfd21aa006c03cc48309b627aa004c52b19ca328c2b487630ece016400481232402539403c80e929de03bc05d8167023652f404782a9087a1d3c0f1443d80b233943b182a5123a1bc2047cce50ec6048c03c94ef01761d9c02c857d23021e1c17c807f054e31ca03cc52b19ca328c2b487630ece016400481232402539403c83512082537c1f88111046604f421e80211a22023a26dc2a901162f0a241c2ab14f2022c4fc42f9973600145c840098172002482080798df2006e50182a71481002605080b902fa007400d80190012048c2bc84c105f2430c3a7848310e601e4a8942f98246143c91b8079a9be373a02ccce50ec614ac2b48ca300b201e4091835129de4104a6f83f12a1a143c260861d090653ac05090c2811f16dc042c2df159101e602c8ce50ec6136c2d5808f010a01e40f3856902a248040918351032208cc5bd92bb0b4a16dc2d987910dea195c17c82131ace3e9481c8e9b2062401480681010e260c0c16545ab811e021403c852b28b6049495d83510465136e0888058826727c40028a388223048c9a540598246063c02c81230a56059c672857902221d4409981b7007e1c6437e41338af2016409195130ad23394088875121424804a72852b02ce1d5c0a0923702361d8c65181330516064c26d8559092216ac2d784c1017652f22d7c52b02ce05049fb8d1d0082548a2d5d26b05f6091c2d882de826715e402c81232a2615a467281110ea24284900852b02ce04fc3ab814102361d8c65185af026618a42f984ab01c60a6a099cca324020164295811b0246059c0a08ce502221d5c3b3856929ca04fc2bc95130ea242842d78165064e04cc3b185ab0982038c9fb8d1d00821bc22d7c0e90176078e0f1829a8b5715a42be84ab11a6196c2d585af0de71bcc3c245ab8b561e7458945ab907207942d582df0e111e765cd91fb17191c2641c81e50b3e16ac37a82fa8b5f3d743849030890715e43a790a109061572088c0590a56048c91b933b023648042b494e519ca1d8c65181930ab61d840889411008200fc05d85af0896208a2d7d26b0bde0bec57686248223016409185690326156c0be852b02ce05049008ce50ec615e45bd85af02221ba417d81b724fa1c662d281c682234804295812302ce05042b4819316f605940a88edd1d263ba47778d7b02020bb401381111d461e7410387bb1aa1021e3ff878f00d9016638c810f0ad2064c0be8719021e063c02c8087296a02f23c3c17911f223dc30b4753828221e2379c0051261016638c810f031e328c672852b006a03bc5fe80950282016402b857919da1bcc289471982463a4a384c2551f9910f621e94fb08151bce3aa8753053d1bc667285790e121bf43ab86f28b5f44942d786fc89b714ac672945b09b61d5c3798b3489b715a426d86f10a56516c5e28d110246328c3da852b0af24cec0b3876112e21c2609e81410dfa548c0dc82968dfb15a40a0863d25751bce0dc81bb053518f609e8872890718f4241845c8ddf039c0d246ed8dda4f1480e8fc48ddb3d5c7bb824f1e951bae0a1834f2396478c69584fd2a851aae2858c5e8d53002c16f4673a1061c4c83c45fd840607dc79e433f8ce64d0a165c33f22160b2a270c15f22f648a4277874487df15a457541a78a3647820a4c05309c228f41cc84e1147a013c02983e3069a282c1f282a3064e29bc0a489e10a420adc536860707de27d40c281a9034e4f7c687827509fe29c4530941f0d56163c24f8a6a87df29bc2708a3d009e0f8c1a68a0b07ca0adc53686070682286c151814913c2013c537805309c228f4327924710c621ac8bd885723921aa453883318cc205d20a4c4e1147a013c37784e1147a0e64029404f80a6013c0a484e714d5052619883ef14de14643848a1b09c228f4029804f297227d409d86ff0292282c3038a6d0eca29c41ca91c91112207c3ed834f0246308c38c414994de14640278563029220ac61d8580866329bc28c84e1147a014c02794b913ea1c2450d86ff0662282caaf94e5187629c42af90a687df29bc28c870914361bfc38e8863029345ec2708a3d00a6013ca5c89f50e12286c0a491c914e1052602984e1147a557c027ca6f0e12286c37f89e10a420ccc027871d0dd621b41f78a6a809f17ec53784e1147a0524535876914da181c3028a0b14960d342708a3d0ece29c43b48a6d009e29bc3848a1b13c20ccc09b85fd14c24bc444688888bfb14a420c94d30f6212ac2a386fd2172122414190528293) (ReplayFast.packedGroup 6 0xa0c1408c428f2f1bec391864d0aca352c05a940c8f1f0d0448147898a7213d2149d32b052643a2357cebf040a3a7a318c63120123eac0f48f668c6318c47ad81f11e7d18c60f581fd1f41053e00b801f029e546230acfad04023e6a309c5fd1b3118360918abc8beb3a7c1008ebe8b3b12b49a14303a37e347a10ec5d10d5e195a0e8c04b085601bc9f0861480e321740388647111906ce2ea931082db027c23c87cb048101c610e81b302da093c12c86470f3a3c247708efb0bc643e443181e70442083c6bf8f0d1d7a17ac026859d1e1610b465d8843108e1f143c681d106063bcc1738e9502a6009c038459d807e03c499380bd109a15ac0518192843b06cc0b6824f04b22174323888d1e123b8410e90f88627144c18985f48b371a542f68479018a19ac4138796881f01049744087809600ac2e58429010e3be21f6c7f50fa222da0d8c1fb03610b2601a80ed261906ce0b6824f04b22174323888d1dc206cc0f3821f0442083c6bf8f0d1d7a06c62f5842b0056172c64681b10ca251c20d9c64710ba22343ce803f02da09641278ee1295e336c78681b31d2a0b2477d82e11de6040477d80310b963c541ee83ed080250943fd43ed8856109c6bf8f0b01da1b4c16142c99e261c4c1f68423085635fc07682c887db00c42e5840110821ff4327859b108e1832164cf130e26025404c80572aa63af40fc8bb8836709641278ee119b63c4ca578f0d05d60b9c77d8ef30366108c2158d7f01da048c04c41b38e2609641278ee10b9606cc32786150c1a07e42f38ebd04fa3c420d9c6e10b960fb431881b310861f442ce82c90bce3c1c1408f1082db21743238ea102da3b243ce8ecb04ca3b1410e88f682db191c42e8ea11242103c767816d0846217475081e71d960994762821f041e35e475b802b009a24da200c0310801103e42e8ea10bc6103c6bc88631179103e3098ec910ba3a8487c81e702da108c2078ed905e20ba47488ecb1d8e009c0a9826502023b141078eb7009a1e22309c85d1d4243e410e88bc881f217475090f9081e3adc10788bc881f172442e8ea121f2079c0b68423009a103c748802702a601c43c788251d96099476282211da61c4c891440f8b92217475090f903ce05b421182e71d963b1c13283031d8a088476987130bd6184c943416d90ba3a8445d8d79117a24d40f3820f043a3adc76489711d9e234c20782e91d223b1c0138153020233840b6879892e322f442e8ea1126a0884769820f1d6e22ec6bc804d043a3b240f3802b085624de76587371db20bc41748e911d8e054c080878980e205b43c4493590ba3a8432389218f3a23de66d88d39db21cdc76548bb917622f676282651d9522ee42e8ea10072191c10f879d01da373c05e416180aa058404848b983de17ac0289472916f0404a54479d8f3a37ac6f282591be522367508eb104b23a9a439c041081a43f4208486d9d9a2176135885c835b17ac0d648638072349242bc8571d4209a4765485784ae094c7534613a8de184a3ffc12f251d1eee794842b1e3d1ed676982571e191ec679893331e511e763ce8ed504ae3c3a3cec26f1d851c6679b8f2d0e263c1209ec13d0e321e141318787849a3b2a3c2cdeb0496379238cc13d0e323b123a7c5b10cb91c666f382571dc104f638c874f027a092c620474f8e323b14750825d1d951c663c38709007e177405e8ecb02fa1c6417881930f0a197238cc787007e02f438494b7198e1c6476382e70e9d1c666748ceb014e05f42ee9449058a19742d4863721a215742b5818d0e311e1e01f80bd0e1217743c3818d0f62092c6778ced0f391ec62ee8cf719f21e7688a90a08f0f00fc05e817d0e12177432e874f03261e162b58ba48e9f4a3c0a4471985ee0dfc1be834d18251c2638487191daa092c787471984ca093c76547099d8a3bac12c8ee08dfb32ac0458b59135626a452f86f9a1b220ca378d0d9101d036606c92b48c7f1db48af460f826e2fda255c52909564e249a144ed910e1ebc39384ed22ad011e023942a8be7034c98045afa56a144a057c38d015d14ee1c68bbb06f649720b5c1250a4e05aa298c519093614c4a33815f102e20ac44585810a664b4a298c5190df614ec298939c8b5704fc21e457f865a307226dc57b23a2427a241c07701062daa22ed3dd179d0f2e1e59139232510f606990d487e304fc86a827f25050fbe3748abe845b08b45ef837f17e6196c3298f0e86ef18fc22e42f999ca00243b6422d845a0f04604823717e508b6604857d045a2c940028bf2846705dc274422d943e0e9449a893704571b9c06341e382f20e6c1f741dd830a1cb41da8372835b073ca37860e83233fd42158da682830cdc30586fb189904f67628ee104a23a8a08dc3bd01c21d842ab855b0922143c0d640af8e460dfc8fc92d2811f07540ee867f124101ee92c858280f343dc31d80af048d01661969164801333943b18767001201ec02c94fb029100be0de81bb06ed006e00d807b00f2002467287670ec642d4045805929f62d4200dc07b001233943b3876300360164a7d401b9946023c2558ce50afa001403d807900121d8c29585692402048c00d90b516420cb408d81e729be0fc40888219043e0d4428785110cb6194c3468f6b1f5e3a7482b905929d2171c0178df929d63a1c2ad857e823701ec0048ce50ece)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c00b888b01224fdc2628a49079a359c84643cd92620f345eb488ba756013a3f5c04f07420d5c00f85b705be16cc2d2876b0caa1fac62183e504ea359c7eb47eb874a013a3a2d431009d1cf663a804e80a7260c482404f8e8a1cf4029888b009e13c42d985ad12f21fac46f890723321a3c4e5877311ed237e69991d711391fae00289a31a6622ca3a2c73d00a6013c3a289331a66228a3a2c745009e014c39e897912561fac8ac88df1a662f444d14979918634cc4e3492b8706201246ec49f11851cf6445874500a61cf402748bd8a5a53c4847473d86f61c941f9896b229220b4374915912d22ab44de405389e21d14027888b0e7a22f446e835707e61c941bd91490dd225a402948dd9a1224ac46e919900fe26c448248dd8a32237437e88e1105643cc8c991d1121d24ae28c83872595237646e88ed092e31aa45ec73d1116013c45e877f11ce268c49589cb23320014483492b8df6487c8e88906917b24ac027473d9116013c3a2873d117a24ae9828d09117d22f63bf893311ce14841f9857f0fda207c18386e912d226e23bfd4b50efd1cf6445804f0e8a13c428c88bd1256161c41691590e4a0dec2b1873d0dd224b2495c497125525a62929428917b25a44d888bc92d30cb437f851907e6003c00f83f5003a005c25d857f0fda1fbc40f91950e3a23842fd8a9728c922f61ab80528eff0fcc00783f5002e14a44bc84b70efd222e02789b1138121ae4838741800a268a24ed42d264626da027c7410aea0d5c2678569009e127440bc1791a5912762be88bd093a242c4e6800513491276027874509e212744ca89cf1202222c40b90cd134d127602784f110d623f4487849d29ae23fa435c5b3117a16b4027868f0f2221ac03f84f10c0a3cac33388cc90d715f40028980809f1d140278969130621aa4b4c56918da034c4b4404f935a260c1de90a509fe013c8af4969a1aa310c27f875122bd22f63a28741117a26a44b489ad801222644648413113925a63b189689353260c46485690b6e0d5c2d9873318da263e0458904917b070c25e857506ae133c2b48d2d0cbe05e4435c9c100fe24123a0c7450e82263c4ca837b0e4a0fcc8a486e9084a262a3a0c86b0e8222f2496c3f3084a24ba493c14b035522f6278886b117a1d12047c3b90e1a0acc0474915849a37d246ccfef203e093c83f4531817e14c245ec49b0e4a0dec2b19463105a456439e86e907e6267c212c12f084921ae4d188bf13920014483843d10cb13fca2d89b88eff02442234745915e1dfc3a28975117a26cc48a897d09e221943b1897b1a6617cc3038965124e147424e87a510d64374920806911b21fec4b648bd92fa1d144ba89a906ae16cc2db892c8e8b25f427889ad136a26a445e8744936b125c4b348bd8ac2259a3a2c97d12fe1bec393851906ae16cc00e939d0b020e04415917b01a61d14330866712f60ae445e49ad8efe13c44d689b391f201fc4be49ad935a25944b689b18a4a516a4d6c91512fa126ca31882f103e1e948cc89268eff22bc3bf854111b12196a1b896c8eff22bc3bf897b10ca25d425e865f12d921964bd896707e64f243a089648eff25f44d689b1124e1dfc47c82e5248d1dfe4be89b1124e0ccc09b86ff06ae007c2db82df135a1a4429088af09e215bc4d9879112ca1054432877f1aae35141ac8d4c90cb0e041de886512fd26ce348897d09e234cc4ba849f0ac631324d8c8af12fa47444d449af89aa0bc469b49ad915e25f41f983f50bf618144b2808d089614944b649a980fe23e24c1c52328b525e61f983f50a5212dc53f4969a322457a4a6cf071d323bd20dfc1bf1ab924f60f282a0925b1ccc2b48c6c92030e1c39386670e91237e4618bd1116522d6396888d8aea15a40bf8ae889e326b41f9944f127a26d444688df09e225a44d788b512020e3421089b2916b13c44b4893d136a223446f89af0a36225c415917b297624b42b189b321ce253490e80d3116924f64bc888d11be13c44b489b3067226bc28d83f30ac6225c416883722b21fc44c1894d183a462449686e90e8e26b42a4893c93071cb4437856b135925e64d984f112d2022c480497182fe0efa26dc52b027e136a446c3f31a2226b2437c57b030a2ba2278c4f129ba26b23fdc5671a5d13c6278890121da26b2278c01f0b6e13c416f884111be24b44a6838f02ee1fec27489ae90db0d340e3484187e616dc1a78d1110dd1fee1f9944f135913c63fd88df09e226bc1a0894d13660e844808135251226d490789b10fbf158c3ef48278a4e21023fdc4f1135e253441387fb1369209e2b183a126de2402278d201129a26cc46f83a11202209c90b84f0904f26cc1d184f189e226d2337c86d111919b62498d0b1305020e04180fe8b3319b42cc866e8f9b209c3e6459b8c5e166a49bc5c30856100249ac043038d1b8e3718a930de9248609b8333284646fca1a41298252482a481c76924f523de3338f3491a748f491c48bd848e0a72270c66709c122ee302879288f7105424e866708f64b7245bc1eb201521760878aa6909b04dc37f9247252a4b32423c3bd276d0bbe3b189e4824b15ac09295530a4e05e4177914c908304a426e43e18ad20f8206ac0d521a920961c592e7065648b23fdc3a30dd51fd698282f88fe7034c0d247d186f647f23e5c1370fe51e66070926c8507) (ReplayFast.packedGroup 6 0x516c3b4896c88af014c21a84ff030a115c2b4858d097a52dc0ca4457916a0f0421a84ff0c7d10d68d880528037014c897805300f6030402789550036136a0a0c815111211ea03dc05300f631d40278141275622a21f5d19705e213620a0d1c509fe516c1cd93f924de45ac0a08017001e024c2be80c109e216b42d283eb055e0adc13d8627123223dc26288dd038e22921f5c00f002e024c2d685a507be0d340f286271232071c41c414182820614a3483eb0dd20fcc4b4814887d726c447183a1018213c449786ff0666158c40b88928283013c4d8895080f7014c0608519009e13c41f983f50282250c1f588d5067210d403d80670ac6160c41784570dd22544292844b09ba17ec4a444578182146402785630b0620bc40f830718ca248c37d919912c101ee2b183390a320fcc03d810f225a254221ac8d5128e126ca31882f237a207c41585190ade0fcc1fd89230296466485290d512c20e0429843fba59a491c426842b19f90fae027805302820f361f98d1112a1057e09f93d682830304278815f07d605044bf86fb0e46158c28c945b0a4a259424d939d07020f320a0c3eb02be0304278945b0a4a0ec49db88cd1162158c301849b02820e2c44f8a9d11450fae1d893b702910f369db88ae857b0d14a93415f8e5a21bc2b5857d09e20fcc1fa899f092e477427f851125f2469c3ba86610d761adc3e984451315014e2788053120e057c15e8435009e23d41fd890f0e5a007c0078017003a0f3447780c10a32158c2c0882f103e0fac16c88f887d70fcc18386e907d510d624d889d1a1223f21fdc04f11ea0304029815f057a007c0078017003a0f3447783fb073247521fdc8f90716241c28c93f2879b0af402788f508360fcc2db85a51a221bd215ec0c100a6013c47a84f1003e003c00b801d120e233c15e88ef11160f343a291fe879b158c28c8581105645ec167921b24124acc48742bd8ac614644458581105e207c1f990ab120a1ba4212415f857a242c2d985a50caa057c79942bd87e6237c02788f509e2014c483890b093e030446782bd0ed6003c00f801d002e068c47786ff06660f3215ec4f100a6241c485849f0b66030402788f5001e007c00e85ad002e1984347875711fe0af41e68333274a0b3c47743eb904e2412171c3b5276d0af624b856109c613bc2c093232451057e32688fe82b3079414c40d1809e22a2061c6c91e4d0306464804f12be269c0688159139219b42b0912f121a03044ca88bd1272161441592e7139e0ecc45e89391a12423c897890d01860d4c8e140c392fa0e243ba8f1c818305644e4851709e2105406888c90cda269c027895f0ade0af439680c114560b6449c897d09ae04ec60186f7105643cc338881c8183013c4af84f11192269c0688159057a0ecc39689c90a2e105421185610cda114c448856f07e60fac4e684bf285a1274415882d105e1984332866302be20240d1876128ce0fec49c86f70186030409d84f50992132c1718d5a857b272428b89cf057a2734333849c857b0ae44e78517082a108c229856f11c220ac417883721e6057c3f89467136e02fc33082bd127204ec382878921450af64e7800f0b5a169421a891f0c4e071c61e8327069225f41c68b2282b303443fd89c081a3269c15e89c909e2125c2b088eb0a362324027895f11c220b44178809237a03444be926f11d613c4229804f12be243409a809111d6043c68f815912720cd454e891e81a313c428d88e1105e46f44168809092e158422988c9009e257c937890d056a0e641ef83272476043c048c18f016a11c2027c091009e034448693ab11910346312809108ae272402781770ac61c5c475936f09d2273c1c780d08e2f0fcc68889c08c4b13c404884571392273424f85631569115e04882bd93062702068d2651271024602783571082115c048876924f652dc3b485a50efe49ec2d68017057a0fa40c7834d05d6189c1a081e501a10af62b487690b22003c2d9801d0b4a0af43658247038e06fa068c00f002e024c41c889e812324ac0488457108205dc31287170ac6214447680d112751c5e1ab801f0b6e0b7c02785b3003a1d9438b8381048e2a6238bd1eb009d18960488457009e13c43128d0d24ca14640bb87250e2e158c42889aa8c4b1894415896a8c4b1d945dd896b105a456441489aa88af21040488177009e1c6431289c711d213a41c7822d11860ad422b462589e2189438c892b8e82024248ec6551ace3cca48bc34d11ef23dc302860b123923de4c88607122d1c660278091130615f442080050e321d9c4e186fb243e238a38cc9830b6e169437a8569275a1e4438c8f2d069a24c2420c04f10820e7c375484186ae007c2db82df10811cf61a791c281230fcc39e809111bf3444482488b892e23fa3a2c12f12090246048873d119e148402784f1113a23fc2b28903120e2d74470473d8122013c278873d0e8a0adca0983a102f215ec1ab84cf1a5a1c942af856b2782270c4dc888b072224ba445c6fb273a205e24b899e8fd73f947e5825d1e991d1602787692862457a048c04f06ae133c04885750ad21d1498388168e8b014c048c4f10122241c4858625893e14645e043cd921614642b18581105e207c1f9944723b21ba447e896912090246027873d0fd60ea454f85a50b5a189402787eb28b246ac3a283c107e6)) (q (ReplayFast.packedGroup 6 0x172462a8f05195204d41998bef07460e5c65592891851077e09a85c918aa32a43b38cab251230a429081490ad255048ff8bef021e0ccc0ef40598b922d4402c8cab108e0522056c3b50e5a05e42bd8569214a01ec6218505015901660af8bef0e46016465445c999520f0403f814882bf0f042e48c2902be05245a8807f1951172638085c919491c068eb8b5106fe0eac1c68f068b9326644ce85630b922d441c6936f18520dfc8b081210dd2106c56f45c982be30a4169d18f0291057e1db838705a62b7c0af814885a70dec39390bf1951048639190bf0ac6146c090889723c220ac41687010e0645ec8ac87491716172431782d28f531ea43d88f7504de38123d8c26b04da39423d4ce611f1a09a483a436781620d9a1f5d10907d505060a08667082a2fea3adc1ef1f511a3e34782bf033203f23abc7eb0eb609443ab475b8eb63dca1a9c35326590a4614882388f3f0d34a24479183ea1e423cbc04d0bd64f923c8c2ad28ed1dfe3bf901f15aa38da0e8c02b03a11a3e1fb868e8167151c2a580b28f13404c71682571f911e0e21580248eff24547f782631c491d6e3f5824b1eb51d5e7f2824920291d363a6875704a2097476247579d46092c750474d9d4e3b2c1248ee08e8b23943a28aaf203d1d169df824b1ec51d061fa83f70912006a376c6ed0e821d1412582651ea11d167af82591e8d1d0637693c504d6546a39fc225295d1cf616a91188e530fd41fb801b096a4c3a38cc61b0b791c5e0528f688e1700cc2e78df88dfb1bf47b28fd90492401a37ec6fd1f8609747a446fd84a2092c7aa416d8c6605b2347c3f50d1e006a26cc2ad09b1150e340801b0a851bde71a86f71cae09347f646f784c6092c71146af90923bc2347c4b50915060e0388f0281bb03740c1468b80e23b52281c1770f524c7a18fc5050a060c7a338cf291e3e109c791466d8b3e4b52332c68b0e162eaa331c6630d5e3aea331c6631e0207ac757466383de07e4752463f85e653b40c9801316f5160e50784a5140d0d7e4a6835f0b060d6c76346258ad2164230ac76d0b21183697a92350d4d17de1528a1086531734548833506522ac22f7c177070a1e0c1e745cd8b9a2a545488aa08b9b17345b88333173517361958a9116f9166e3b086bd0eb500960fd80250f811616394872b231a50222c1c35f1de515de0dc81bb053115be252873f27a513c62788d988a63076c29886d68a9b1d9ca3645318baa174c8cb44f189e23eca28bc5dd281513c61038f3c89df12cc96344eb96ee2ecc1ca8b0a89c70bfc1aa44dd8c76073226dc4cd0a0213dc2a684090076113226cc5ed0f3d134601d854c899f17bc267445988561162267c4d1099e17449b544cb8bb24472264c4f712ad114e2318452898b17b4a3e84bf8f9219aa035c5f700d512a625484bf098a09941278e1a898b387c1258e52897f12a4133824d04c63fa2254c4a9097e385412c8e2a897f09bc12d8fc4895338c47e78257203112762388c5a890b13346a4447b8aee1404242855c88e31bf465b446b903e46f4921436988464d621b3c36906cd1176028845c88a7114c21487f9103612a222ec09d0b3511660158c8c88af148486544538b963be210ec635043910d61a7860c867f116419f44018b9a10021fdc03918b90f4669a801a816302c423543cd811a5072192c07510ed0c8e1c684ea860f05dc2b1837b07a107860f0832283fb15ac208416f808219d4a0a9358829f053c0b78f5b03ea3e1a0b7c1ef03d240a20a7cfb91f42080479f411b829e046c62981f103f23d720a7c14f0c2a07f41028fa2829f3cec79c82091e81046e0f481ef116d034624b8a648183517406086970d363ca2060ceeb0d263ba2048cf351cea11e4793407ba3ba14448d340538d1a046a027c3bd0d1a038422e811b0e9a40fa00dc053009e5374060801b00f61464068804f09e216dc2d286f50f1e158c4cf88e3125a114c24b88e1216620b40878809012101ee03d801b0e820302068c73d001e007405e8d2a80f7013c27385b7018216944c186f5009e223439685750036066c2d6878f0e22053c294807b120651643c88d671e52245c3d8407b803603042be80051165014e029801b01160302029c0c1003601fc457404f809e030400d807b01a20c1c0b7892312c2014c3b489550c060e0415b834107bd014e183804f00f6014c3b5416f92c20fdc2d985b7099e4ebc4aa85750e6605bc0b885690ab90c1e0278951009e13c4060807b01a21d9c3b2895512b6127ca2d8525128e1e4430284bf1e4101ee03d80d18036030403f80d080f7034403d804f060e25542788325128e12ec42c894a864b0304027830712aa006c2788325079a2352192c94b026a126c20a85190ade0fcc47087d3105620bc330881f237a34341fd84f512461bec46b8960860f01ec48180d0830b14a48af407b8b66169448e401b809e006c03d895500a7260c4a8401b80f610d4029801b10ca47120a5c1850352471c641401b886a01ec02980c10036239c2908975029624cc22b89b907e615ac26f886f0dd21cb41838c071395052e03d843500a6052c1d6921d064a115e09789b8864b115ca2d84fd059e0db4143832488af003c2db85a50dea0b3c54e81c705f510d602980c109e210d427f8457111a516c39689bd0ad2270c3cb899e88af115c21a84ff22be) (ReplayFast.packedGroup 6 0x80c1028dc6911741241038dbc90fb07e40f78f6490bf0bac0c744f190be13c243bce8b1bba09b473c486f84da392a434cf7504aa3f9a42fc85f03de07ec6c648659cf2095473f485f9eea371c0f68fb290b33ecc79e82051f5121568378f7304da393a428c1ed08fd21367f282551ee5212621584c4908b194c02c43eb8a460faa2d7d12d215e137a2bdc57b0b5d210e95a90d48fef00e4a6040e381c61fdc42f4841a16e20f6638875c906b042416f48298c5e11fa3fbc05b01c51f26130907482c3015c01a80ef02c1184675385eb84c23c3a0a5c3f5029512fe211840c887310ac21c444f8bda12fca4443ff8376113c63841cf84da3962062c04b018900062f58611108621143e287f7039e00041ff443b88764422220c1fd222d10e601585c50627525c9f0948082c3058404a843908820c4a068c0d114b5153638d87c90a992076349947e816f1774431409d813a02da40dc5d70442071c021818e894f129c2529558833b151c0ce40b7884e11942e280b6894f296c2538a46902f176c9884815a0d637347db81b120f120462ea81b3235e065a401cd6923dd1fee66590788ff31b9c66f47f398f632142518ca08fd7128c52c47db8656488a3ebca2700d228023dcc7b9177d1f4e658800519a11f2e0028a5887cf05dc1f347c1958e001456847b192a6279a3d6c38713dd1e962b28b8a8b8f171c4ec47938ca62d52230c46110011d3e0028ba68e930014667473395c22a2c0028af88e3316840e0470f8c861cca386c0711e5d1c0e0388f0e8e03097c75342539c763d941298fd886173c3c1858ea68dd738ec7b2826d209519a60f98f448ccb168c3a741e18e1e078231ec64f0ca62b8a305c64f0ca63162303cba31fa6076c88145c9872a2dd22e3ca0300d228da2c2c3dd1e2915ce152901e8abf17b40e787c90cd105063338140890f3aec0f68ea4866f0aac19b887d090d0c1e1c283068a9b17b433545438e825062194c3c10651114e01584528a3b1a6485843a385164f3209fc3f5027d06961d181a489971ac426544ad80822bfa19fc4ad067d13d6290884c89db142c31e44c58b8e22e2261c39309d9122e04589d0889b20f4226447f88f21312198c2d5253d04fe2d285b7066100be017813f0c3e1c6222bc3f507ee052a20ac58523d90f9e1c2819e875f01a419a8d7c87530cd45c4439b899a076c88943498916006a19dc01b280d0cc62a183f7272e006a185c26d1bd5020607a90c90102066495a8180815b0cac05642c58e1a1cb41d7859a835748bc77840dd877a014c9f5801b01b9014e1de805301c214440d542bb9e160aec6bf84291e110aee7848e9508023c4a115d1a7076a144496c41e39d723ba40fd8d7a83bf456c44b41c98d1a006c8c641a78656495c68f41a5869244d20afd56b0985056e2ab855906e105561a68d1282430e1c1bd81208297124400d4141893e11fa09fc23928ea08d206cc6ff06665532056c38b0a360f3c06c90c480b30504614813f02962d4402c8c7515bd016602c8cab028230a40a58b5107422fbc1c88705015a069c652414b828230a402c8cab015a523c65241418296267c4cd814116a205241cd822a828332a402c8cab015a32940a093af17de0e5c375414180b202b46528cab02822b7a0a5cc550b922d440a5912f15bd052e0568ca50b922d448b58bef00b232ac1c58705034d05063c7836f17dd036629987ac80b301645a885c918aa036461480ad194a32a42b1814115be192441791bd103e20ac3eb8519073a1cb44cf899b274a05fc90d82c505ae0dcc5f786ff08ae42ac923810f0dd221a4332824517522dfc2de414180b22d442e48c5501b2557c61440d9995202b4652856300b22d442e48c5512d620ac41690f322b24c7c5f7926502aa329a02cc0591852036409fc2bb18a9036606c86e7029103664cf899b075205e40d480d9235501661da814b18aa0dfc02c40ad82b604fc3b38c5502822d44056833082b704fc0a08b51133e266c655815f18aa1da46548ca70df605e42b491850742078c56f8bef185214841998137249a0e4466e88890bf6181c8de87db17520c2c1a6940d03260724087888102b60f6c41a415f995232ac0a08b5102be2fbca5d8889103e0f0409f832d0eda4c1463c851d0f4a2ea40d28adf0a56443a0d2c14116a215a40bc815f0f962fba09fc1df194e04fc56f81a518aa32a42908339067632ac391815f17de06141c588bb18f10cee0d28c5502822d44149833198520aee1bd80588527477428892f8834b05045a883a505264f1a09fc14116a251b42a5813f034a0a4e069814883bf05045a8814923be12f42a5859309fe1fca0a0c5c918aa05040ef8adf1a56048c8f18035017a05f48c041418b9231540ef8adf0a5633cc2e48c5503be2b7c2958573194e32a40a08cab0a9a1d9c2a4855f0b264f546e98493096631e45f78c9f02760a4c42a887b0c9e0554561833118510a4e63c841519521bfc65386050a3a207c40184f52492476c9208d6117520c9c033914b05760a4a0a0cca71952077c56f852b0ae61c8c37d94b5194631e424984b30c0a050464f41df9952172462a81491206052419d93d518f2077c5d4860b10210cee0ef8ba90b9231543b38769195632a465387230a420cec303879321320e54614878f17dd077e0a485c918aa0aec1a681df07ce))) (q (q (ReplayFast.packedGroup 6 0x131c84890891162374200fc01f003a260c499886a803f036400e83f31a22052c28c842529ba1ba400f88d48297036428c801d28b613fc0a583f3084a1ba400f882f103e42ac0d1846b09fa537449185e91225068e00e945b0a4a036428c83f3084a5374374801f128d052e4b580d987e6007421286e913062724a2d8515003e53744af401f86fa14c200ec01d00b20f44a5b88c9003a15f400289391209007600e896d003e04fc4c7801b07ea10bc464401f803a1dd42d285b30caa359c57a401d803a007c9d5886a803f22fc00ec9411ace007c2d985a51282195c2dd801d11ea1daa00ec01b07ee16cc1fa801d1286514442e8f6907c9007e2d985a51282195c007801d003e1dac05e8d671285007e2d285b70b761d044a0801d001e02f42d985a50cae158c00d801f0b76005c249892b095252f4346814b1ac6068c14384571a56071c1708af30b0220bc40f91bd1192228c06c8898925725042d985a50cae007400780bd1255250e2d2800f1cd241fc22b8263038e0abc81d49418e52052249dc34105bd24ae4958456927305e4984493382f2343c00d486b90d62722458c42b116124c614784a8925f40ec80f892d84d63d8a495c2af038d1d060e4874088af06fc22b8ba291b3193c116485d925623647ea825920751fb616f82f6881b04bc21290fd12824a3c5c1840c8d570eac8c54435a2fe225a06ec03d01b90b6e097856b0a4e34441a78d2b086a50441f981690d5629da0f0c3ab03c20b6a3d1c56902f2065461980d30172006c45c8843097a1fb22f7c56306f617ba341d18b051246ca22dc7a30d06222437491bd10ba116a03dc3b500f51a9615186a5123d24ae46c824b04ca400a473d0bd11ce3e5412c8f5291cf094413590028d3f1a7c81490310d2a40ca34fc8e70d3e1a6481b48e791ce40aa48fcd290d3a1a8c84b46a58d361a94849491d84b239da48cc9191bb209bc73d491984d609a46ef48ff91fe09ac1348df291ff37841378eb083ab0abc0ea458587ba161443cc87904ba37ea43ccea304ca3ac242bc26f207518466f38deb04ba378214ec33b05391616308858490a70cec07d4481a12a09bc83941db8af20e6c0ed855b0902195a3f5c5d721e11a9e42b944110f1115e13b827508ad077e39181de89c323fc57e44998932138433388530d4d0cee06b833a8b9312bc69844a7894e29343f58a728a6714cc2e44917800a2d8a2f4c39f25dd01f603e85e88fe71bfc41793870fe524565fe829e8fa71f4c5b44237846e2d523e5c7cb13ed243e3b49436921b30fc5998005185523a678586a51e1907fe47481ff1aea082c7574669921e243466c866891df23bc580490f921a36540f48d9e921b36ec66c8f628f731ee45874907846e2eb247fc23715c523e60fa8d7683ff23a410081ff1b0523d600d80d7029716940a54127824e059401c803705f906f60de923c810b04a40b288f5002653b4a5185a3010923d60b4852d012a002c01c94ec91cf1a4c816483b84d2383240ece631c921c4c73546738ce6413a2c2c5851dc1036609b80d880f701ec47381dc8fe720bc40f8333248e17ec9ae44e1893213820b0c21b02c10b6615b82d88acf0cd441d44958fe612521f5c56707d51fde074930c8873082c21c46138b822072047ca2b011d086610c86128f2f084c3fb413f8b7604fa1a4c0ef01ca0d2405d80b9108518fe8ff863e8c6b07ec3cb44e58e624d7a14bcfd308de2e8a0ead29103aa4a3414b436180e23c62064d0f70e1e1572041c4bb0572020c06442cb81163112041c4bb010504e61b084e502720b2c29845778dd214c2281c38f0a05077e2b181de8a63158c516940287770eec941441580e23cca16cc67f074e15dc3b2867f05b20e9c9be84150a9214c2240c635090105d6052817487970e141e5475991ea0522191c759064523de09781488f27193c3c943638e4e0d8a1a5c143069605a247ac5230fb923be547800515cd20ee0a8883b065e2f82476ca8300fe2b42475c1531af523a66bd8ee9040e3a8a3f6c0f1198904ce0998a4286470c8c5a18be286470c8c3f648e7851e4fe23f6d48b16311f7630787ed0afd067e32782a91452067c29a87dc91cb533c0a448e3a99e2a223d6c38d0f59122e24589e691c31eec6c248dd91ba2bf246fc0d7096622d246eca8d000a2b8a403c387100d0f9e09a83e691af35ec772842b1dd123368f48c649187159402c48bd907617323e0c7c1150522eea678b30917315a4955858c916b22d424748b780e2361245ac48d09f6151c2c6406994a201a44f347b18f6227420b6c04b02d922ce2528a38915328149158a08914b265c3a2489f9122227a33cc59f0cf114c627e853081a3034453946798b52197224ac679192632b424a8cc0913f41b46e2842b20c51fce63b87f2830309347274145828a060243ec17912e10d261fa83f7069121e642b8dea893718bc24d844e855b0ab438d405580aa21e222ec45d1d0920f6904942082eb09dc13981751079052e2db83f70392052a309c0ed006a2ef212acfd9209609547b245fd8bfa184c7d445fd90fa07b42fe8f6490fb36340f58dbc90b3216443e904903d63dd2449cf7904aa3faa448c89120ca10b46e14891884e10a46e3486990d241d2446cd8d1b9209546d1487d90fa2162426c84d20dd222e4458f751b1a08347b2488b9116) (ReplayFast.packedGroup 6 0x11c070828701ae02ac2be85fb0db211bc313823510724574308840504be109c3a78b088c4f05fc96493088c2317ec11a883922ba101412f8427173d10162fd8839046a35546c3425f84be3e7c7ce88171075097e12e825f1f62205c708433f84ba3e0a174c25d1b1d091612e8f808483090430882630e0109063088ee104d23a8a085c63b0153174432e401b823a04ac00d4047896209d434080ab048a11bc36c8241050e0a2c06b80df080a16a419f92e30c4e089488489af174a15a40558c71037611ec02380a90036042c17b4245848a12c4340827504820a2c0dd82e90a8e482420f863385ae0d1a174c68104ea12c406f80d7048a090414581bb0c66155c0ad82e9008e1cf400d4047808e0522319c4b102fe16f2120c5dd101d027e319809f04810176050805d0041228e27e8afa87530dfc1d4489d859e0d1417948999e1637bc1348eac9103108c04b487190e221e651f84a5148121c662b88b318b121ae2068baa90ab3acc7558e6d1aea114c756484384ea09cc6214831a222176c32e457b821a0082098c12d099a04c430b805f0af51ca6aaa814883bf14640ef46ad8d5a1ca4810824b1fe11ca613287288d5b417c7f0824f20211a962ee911c8b0f1ab441885868d3f1a7c35286a1123d20ce3b786da901f175c36c47f98b8a109c2f38a6889c3171421586348337066c3fc8a8c8337066c567837f0cb618f4787419b833613842be88dc8ff305e453b8af089c30f0427047c98cb6194c45347a381761e8a228c3530e921db43e48451286e3322228c07f08a116ee8af862509fe16ec49c4451a86e2d7c4dd862508a224e23e4c76d074b50dc0a443538e920d4c3a48a791182296c00289f9003a0e9449c4397872e462a1d2c3a50965101620282988e931d246618b648e931d24656424999d21f2412582491a351f2669c82511a2d1ece00e83228ed705fc0bd893a8eb700f497447419bce09946f947358e6a389c1258e168e6b098c12b8fc080d301a4508472984b23f1a37cc2f10bc2528c0b246f186364404173823e8d5303bc6b480bc8d1b063439a4657a0de3dcc130901483c321e47878ea704c23b82007c00f03c1195600786f08c93003c37c409b801e026a041c00f01050b6600782d88c47003c3fc43ff801e0ffa2bdc00f0af5185e0078842805f003c0174081801e02020ccc00f0331120e00784828c1b003c95a44ed801e13b2304c00f16691726007880e8b7b003c4844417801e105a259c00f1101128e00788708153003c0544189801e062224cc00f1065031e00780c688eb003c8e74451801e4ada08cc00f023104c60078130881b003c8d043ef801e46a21c8c00f0c2d0d1e00785bc8043003c0104237868e08dc65a839116b243b402c4391819632c42b182db15ce192441590f3081a30c4119931f0702128c5fa423787de0d1c0658237195a0e449d58b528723003c4d087230dce0e445f892db0dd20164228883287230e7c2514237868e032c23a93ab078208dc301838109462c741c8840d165911d62b183ef01960dbc210936f070211d424c44a3868234ea24ccbcb081b537402c43ef868e0b6c57183ef00b2003c1c08d3b05b6236c37c8a87072a0d0455543ef85b6032c57092b1110e456402c800f0dce0b6c46d883329ba004c55b840d06fa0fba228c01329ba10321a3c6910cb6032c3b5864f1e65032e4ac8059001e0d4c2e484a30ca24eac2b4890312b218346668b61137e196c4618723068e32f425992a320de13ec1be80cb18721ecca1091450ff202d45ff8acd22de11449a943478ca2126467d860917fe2ee41a3954e8c1b0d4c2e493ab12b215f448b8605094619449d589590afa1bec00287230c1a126433088df16b517269d594b512b215f46478059000a2d1a1a9c959120633249d5890312b20d4a2ddc0e921a90d4e2be8059000a2d7a16dc34f0246059416d80ed1a550b6e1a98d2b05b6357c2e485bb0bd3512438445c985fa25bc5d287170dd916ee2dd85a10e2e321a2ddc541295916de1378f6b1e8607dc6c945b384d616cc6e081eb1b3916ce10181ed1f5d16b62d6826b1ae2080c72145ad9ad637dc0fb8dfc8b4b16947c682511ff9169613582591e9d16062c082050eb5160679e81f91ec90fce1f988548a2b42347dd81f920a90fce1f9826b04de380a285c50b1eea1f2480b450b8a16097413590308a173e341328f5c834b06943b544c7851603f2235c26b04de37f222bc2b90dd90fde007850b0a0a016c0c490e100410fd610794ac839f073c7bd8e0b04de3e520e7c3f5039e41fa1fac26b04d239a21f9cf8904d239721e8c043007a0c2e47f830a83473c2c1378dee8297194c3278c2c81a30344531814b093e29620a5ca6314a904fe7e68e1d04c63f9a06dc0711e450366479808b12b9035649c80e701e222e2049c1bb036e3f4a00fc93901ba00762b493e88037003c0dd9398802f041c46986a9038d003e007813f002e007c457801701b2022c44e40178e52003e00f80d9003616cc2d685a50caa003c00b8623003a25944b3897b09461814326908d0126426a00ec00f002e007c06c801d00360fcc688945b0ad6260c27f80d510d601fc46788fd01b6242a049c4b30ee9005e00e85c90035003e00e83f31a2200744c1801f003a1dd4a2d801d07e6003c2d685a5002e149404984a70c46)) (q (ReplayFast.packedGroup 6 0x53a405e803d0326156424882750c6318a42be86f31ffd189e2cb830a8c471d7c3ae84fd0a92163a235c46b0dd518467a48e1904d23f62300d3cf019517b638b828d051632fa2e6c5670b9916062b385810b9b196c0f045ad9c0e07ac70945818ace15f41a9865b0b5a16040df82770c9e16ca2dec885038116be6218939003a00f498645ad8ace196c2be8353055e15a42c09421037e06540c7817d048e16842d88c01257e1ea438986930b5d16062b485810ece032c19385ad06c61a14052817f0316010412384d5110916de800907b04a23e422d9ce6520f609a47c845af9f26399c134907c8b5b159c2d2c65b0cdd1676259801c8b0316042cbc5670cb5160619383e304e6239a2b8c5a510d1159e48789030291154633292268a9b3864714824b1c7514ee1258e2e88a7390c7228ddb1c7a35b42298e3e88d711ac72182691ed513ce12c8e6889c738641288dfc89c311ec2fe4019923221da005c019001602f2264c2511fe5130e01a803d02c912ae80f88571c6d11ee2d685b30b6d118642a8eb088bf35e41288d7488af1b443618ba28813125c93843d38722064a1e6c38b07a61fa43f7917b232a4f0c8bc43038a360c0c5b743c59e2a3ccc1358eb4873f02e405d836781a6185a1b1c19317f206521a8c6990ff10d2e1d5868283ab0e7c0ea43358ad616ba194c02b09c10c4617686f880bb06e402e423d807e1fda0e9c1b7007e205c05e86750a4a512432d83cd083a141c2b585dd0cba18e42668637072215720cfc37f033d038e20490ef26722e8a058c5dd0bae1b52030c061286e018493d814880c311ec03080e301621c8c38a887b103e074c37d857d09ce1ec44728c6483a71c8c38a887522f652ec1bf8743078215f44fd8a2109ce2a743d8823d066a074a11ec38d0e46459c279878083430dfc8b340b1816203ae2d381b7037616d432e866e816315a40309421017602e425e92a309ee05fc0c980eb07821d0c2ba811d0c46068411e80b106ce132415c833b064a1cbc194867701fa0d5402b88a2847b15a4030817f284202e40c981a1097a4a8c11e84c906ea505c1738456847b15a40309421017205fc0c98623097a03ac1e0873105721aac19283c528d61c22071d26f08ed01863a184ab047a12f432f8061071a0e1c598406180c211ec2be8311000a0d2c0718a808697528444391590e4e1c5423d4311847a12f432f8b6108f608f425e94b50cbe523461c837b0aca05dc393857109863c2467a8f0b08be200211ec06108f61eb41888a33069611ec3d685710e4e2eec261817710ea1f942b2837b0a7618043d2836305461ba4323823d298e1bb48778f0919ea11821a5c47b00c21eb44fd83118afa001437d8311150215941bd88e322a90c4619c87d101c715f400288bb062101863a183c119464c1407586bb09621b1c369847700c248041df83510ced0186a7d852b0e860f049008323077e048c8c0855502fa018478d8f070e6e3c62030c5750cda1b8c03080e3053d0c4637d88cd256105a62aa887d02860d2c0b38169006a02541888752895724e43d184768913169c0db85b50cba1bb223dc059260a288a23bc17914ee0522227c3431df510ce67484330496096469f44339a72093c6a7440f9fa61b240df42e985d236c2202c065004110063648624878b0d5411a86fc86d7370412c8da084ab09541b58f4904d63f6a1b5c25104b23daa194c36b0e1d037e06f81d284bf0dfc1be8a24846b173419488bd0ace2b420fdc9fd032f033453e404789621a0402388b4829f36246d88d731b7236d40d784270d121002037c06f205504ae095811d0041037e6df858101be16cc0fd820d1e75037e2d98dbf1b1607e46c340ab8156037c2278d8881bf09841328d8c815736dc6c9825d1b9101be1358f5a808f1a0425881bb0156037c06b828b050e09d40238ca30ad201bc0a78197046a0f1412f81e70c6254441aa824700360b3c0bf815b05f6174c2de43c58ad2345212fc68101ae15a40a784b101c20a2c05581bb04be186c30f83ff078a11ec24492e321ee18cc0ad43c58ad21564a65848884bf15f450389eb000a284211ac5750b3a458c21985510aae1b042078ba2829f01bc2588ca30d0209d402380e1050e035c05582ef0db24e440a7846f0ed2189c11a81d280df12c4651868104ea011c070828701ae02ac177806f0db24e4423787690c4e08d441c81d39406274c4f58a111426116c505406f84be15a4023827501ae037c055868108ee1a440cb81d3078a097413081e90216372483d804d0e36153401487c70c5a1e34123806f02fe108c214881120cd0f160e9825f02161a0406f80d704ea011c0cb8477080a0f146db844f84d636b2202d01b04d640da1e2c1ed00521a44a44844f0f86165c3bb41d38d02037c06b8275008e065c12f84b1194611dc34883c51b123d8402685ed1ec61da43608f5f0c5e19ac227884b03ce07dc3bc8f5509c6074a1e2c68101be035c13a8047032e097c070828b08ee1a441e28d8d1ef207cc227862f1eee1b047bd41978ad212c465180ab25920a5c5d1817f0d82065c25592d6878b12c42be810b0db6512c3b483c50265097e0238275050e12c412f84050c223cf479c82651e861b0431246118c223e741358fa50d823e9a308c25d04c23ed43608fb6880b3e8c7a0825d1f65097e258868104ea) (q (ReplayFast.packedGroup 6 0x176408d815900b60174882817f0c7619742ec8aef069a176c2e885bf0cb619e458f81bb0f3e48241f286b10d8e08c458a814f053e0c340f2414f814a06ec9048231017a0a1c0118449069a0d3c0a78efd1b01053e41c8449069a08dc0d787b70f7a1f143fe82bb04ba3ae40a794891dd908de77e8d74846302ec07e82d50675056602d805d220a0d3432d8679163e4b2407291ff28724824358829f02ab0c34a4e411b83261dac17d405d80b60d34a24874c80b7196c08d808519a6055416d8d3b02361b1c35886c1010a017402d87ff28920c240ac80e50521056607e83fb053505560ac811b82364ddc882405d8bb2199495f85d90cba18dc31d85b50cb62e9426690ed0ad6055404280a30d821b1c01f94490326153c0be817b25d20664347805d047105562ec865d0c76196c08dc64b02aa5122051c66f023619e4051411b8cde154402d40a3810a19bc630805b0146176432e86390c6e1212051c085027a15642a580850cde169436387570d821d943b4805b0dd23f4c63086470912199405182370492128424b818b02f612649fa829d0682105c1188d3b05e60c5c18a851f02362e8214ec0851fa602ec337805b099618fc1ec829c849319bc02d85a50eca1da43748647046e0b6c0bf8733121a1f4c2b2852106fa356437d82c127d9028e16d8249014633445b385650e461ce443a917b22de30141cb8bbb187d028e2508497014615642a580bb031605ec24c93f519121494241844c849305c46578cb716ae2b94274839302fe30ba02dc05b02b3021409e405b810a3f4c1248c610cde07dc05d85a50eca1ac436386c10912016c1ec8159023a0a7202dc6650cf202e416d83df05fa06340c58831037a29dc09582f5062e0c6407e84490a5e016a18cc0770a5e015218bc3190e21016e02d805f0a260c5c3884159810a19bc1ec865b0d6219e433282fb0ed6064ca0f834d06820b7c009815887a31354786436b8d9219ba1adc4e31c7508fe7be8e5b04d2417a102c46b0f5208141068d6b111609bc6c9421da096096c71d420386d636f20fbc7670195029e78c826f1bd9021615b82b5010a0f44053827704ea034624980d12176129a053c2b7056a0abc1ad8a0f014e0f6c1ee807103ee101422186a704060b2410e82a0840717f422f8487040608fa1adc64f06b5110e157833c880b0cf4331435b87ba0adc15a82af014e02141e8835b0cb607de7818ec108f607dc0f594a51d610f4604282b50926197c0a4435b8b06283219ec5dd065d02162c98084865f0fd40e341cb9da23c2c1288eac824f048c4b74085865e072c1ad8085055e0f741888127038e175c05382b508f60f4419e83dd08850f46786826f1be102160e582af07ba0cbc1888127038e168c05383db0de202141e89172810b0abc1ee8311024e071c2d180a707b61bc415a812323c60bdc964941f01090f460c5817f02f61fb2197c1cb06b6029c1ed83dd065d0d4e2be8352865f0abc15a82b7065e00fc681847b0d0a01c219ec1f9067a3af2197c18f07a20b9c0e3831b0bae134c202863d065e2362269c4431e05005e12385a10b62005a23dc4051e05110e77d826f1bd107de7818ec103ee3612202cec103f23ca21fac043007e063a042c83501090d6e15781cb06b60bc466d818e86b70f7415781cb014e0adc1ed835b1e063c647878ec1060a43e41be842516f21e3c5c3435b8c9e194c5d6433d9d8201c413792f71bc50c7e7568f2304d63c2a13ec5050a02134c202427b89f613fc03242199d4a3c0c1358efa839719bc10c81ca847f3a7c0fb8d748433029c15782b5056e0f74331830b0c521a149d0803d2649072e0e582af056e0f0410c89071785086615a83dd07b619bc0e5830b055e09d462187b90d0a01040118277014e0a8c10c85190c9e3ac47608e731e5e3c7c2c385c51bf108665d7830b0ca21a149648f03098600f46828aa08397029c15b83db07ba0f042be8353043213043278eb11d823c0c78c830503960cf210cc2b70afa0d4c05382af07ba086411f93030c5108fe3278514843319bc05382af056a0adc1ee85890cc6110c60085fd08f60d8c0bf81c082db3a04432826b07e9029e15a82b707ba09c413e827b0b260c7c10c816d037e130c05e80a72ad6057c06881a5909a069412c826b1e9906967fd82511f1105b613d831f0b2609f413882b5056e0f6c0b682af04320f741888127038e167c18f859304e20ad415b81a484330c7c2c9827b04fa09c415a82b707b616f43cb816d8e061c341b0868b116e1e740388e7306b605b401f80db017a029c0af41a584325274296823f05ce06922dec59304e219ba1fac91d1d010c7e1ee83db0b261d9c138879d0aea09c42b4866f056a2c540dc82af007e0fd41c8859f03260794173878f063e16be58692e8843308645de8039037d165e01b83908b270adc32d4591831e16062ee893489ab1ed47698df104a2512475744c18ace16042e684c107ba1d9c32d80cb08d609543428569008200f426a91ff0b79130631385cd0b02159c2c883e30b26032c8af81850c4a165c27d84c10bda09522c9c1750cb609522c8c6270b9a159c1eb85af0c4618c407883fd8b26164427e83fc8c63061441186248b5f0d342e683d70ace032c0c285af0c6609dc31846338ace189c0658625030a13041a6915f09f617341eb85af0ad2) (ReplayFast.packedGroup 6 0xacca5688e704ee09c413a81ad05720c5c368831503db239c0a892c9010f0c640438f951bae42747478fbf21164254214847903da22a2043c26b1f0a3e2c73e80871b290c6683f907320d63a340438dcc862f094415994ad11ce09c413a82b90d220c54184d2c905eb0bd4184826b1bae3a3c7df909b1092422a18ac0410d090c2640a907e85eb3e3c7c28f451b2a06c47ca42c99efe4184135908684a306b415c82b30d921ad410c94ad05920b4412842c9835a086415994ad056e1b2415c83f1059244141df83231efe132483042c9842e05fc32e86370c7212140a44251998e002c091866505be0bec3048550843334ac0d6c2b7056608d41aa81ad0d92413c15982b7046a0d5410c94ad035a14243648fdf04a23db210cc1ad0d961b2416482b9056e0acc827850900b643e4a518449044235b412b8da0835b0b241598691035a09c410c846b21f2528c16cc2f505b23ea482484691b7a116482242f59f5e415c6e0832920a10b661378d6d1c1e39040d88e3c84330acca56821885930acc36786c50d721b440d68275059252b453d42c988d643e4a51845320b609bc82741ad84aa52b410e409f8a3a1f3404f40518d2209dc13a8271209a3a147d4805108fe06b431790490d8a412a160c8930b6d0aee7088e551052394a053c0a71e0d08fe11f82bb04de09ac70042bb90de3dba14ec03d0d0a19ba14dc2b3295a19ba129c2b7056608d412985d90bb61774413812684a7142412986c905661644a22425385720adc1599449042e08d409384cd0a4e2f142b5865d0c6e002c888875b02fe53b202dc05b04a5096e16482a0843b0a6c10e825b04de3f6210ece1904b2087214dcfdb1c86095c8254291814a09cc42040699a7a4f3c1eb862305221afc03480f10c6101a669e885f00d1052e0a588d9071e1e4a148cd3d279e0f5c1fe4175962a15a41e94069805a34f4260817517460a4401a80ab069a1804672818500d105d60168d3d07ae188c0ba8277037d0a460168ba30dda18043424175805a05d43374269807e21b2124c27711cd08f63eb89d6846f3d549188f9a846302bc09a813713d908861bf85c6832f02bc0cb87db08ee15a43ac89fa832f02bc0cb8a211142104c4f6821f8b3a24e20cbc0af23ae065c4fd837b0672087c22a89f904421ba419b844f13d50886a638148843f0dec1e089fd070e01843b69060832f0f040578221043e01840cb8a5e844302bc22a821fa32643cc3f483850826201453c40af843e276405789e9112a122c1de84750291087e05789e9074e087c4f1876707c23034312915f030a0d344f389d70ace10fc4ed837d2886066a10fc0af13d20e9c10f872d02fe0dcc0a4817f0ad60d8a10fc0af13d2275c4f3814905b21f7c0cd40af815e0df44eb813da9ba0522057c0af0ca62772057c13d10ea087c4eb917b249a275405789d917760e844e8421f827a087c4ef89e7080e1e643d8421f815e276409e887f232a21d48bd89e725e2066c2b3896b13c504f63918ad30e7623944f140af801e278c030819b043e275409e89d1055202bc4f3421fa976223c3f8838b001e278c0308a29033505661f1808507bd04f600791d713c5003e09e815906fe003c10f872922c1087e4f6838b0c0627ea0dac055072105c61bd89ee801f06d430181430ac627ec462936f17aa048c1a28a3302e22274007841a836b1eb41c6841b0dd20dfc0ef89fa82b3122c09ec13d02b227541c5860313cd05660928148827b0f042be87430ede04f40ac81af946605ce1bd8f1482b3158c09e860321ce0e0494189d6827b48741d690db0e860f042be876f23162a7413a837f0ae6274a05bc135033d01c6051817302b20b9c05b81af027a01c20b9c65b057205ca007c5e1001d06be09e8ce9099a351c6a7835d06fe304c0428d64827b00fc0db8271014a070413a85a110c609f205bc5550aa6335a021c4cd21de010c051c5550a8a0652021c159008606dc28084f7016e04f421992f7014a028c07480ef04fa112c10a94ae827b0564021850109ee340c2258445043e048c35440b782b2140427b8581027a088405b844a827b140427b81af0896111407792f7027906be0ac8581036e140427b94a5099e188410a8447272608f414d4173899a05220acc5550a8a064a08dc23502e5028e28084f7088e5294222405b86b6095c308402d8cb60adc02d82412986164c02d8fd3005a0bc40c7402d8cb6164c02d8fd3049216040f387ff21de0564118877f005a1b1c36086b1035e06d413180a31fce046c7f541b5805a3f2c7e6811b1fa106be0168257049a028c80d811b202d04fe09f8257049a405a0acc59300b63f4c12485810d22079c08e82eb00860b9c37b85dd035e15340da86e1046e0fa436386c10d6219740c081590c5a170c2f38821118e024c429424980b6063a11bc7130efe1b040c042318f1209341318fe2835f1cd471c415982b238820c0ce1d0a7639420acce33049639520a7c673103a09a47b68f990e263e3a08dc46506a1028e7f2818120290176224867502de107424c405b8b26016c3cf88a500ba016c08d818d03160f6405181bb014a0d8c072865b0d620a7c02b812a823701740c6818b007a046c05181bb06c6196c36380fd023a0cea051c05b07b201743cf80a3091212ca08dc05b0f3e229202ec05d0c76016c3cf86650cba))))) (q (q (q (ReplayFast.packedGroup 6 0xed48ee83f718850066520813d14722894348801905f228fc28c837d0add00662b2864d144a1c9434880af0a42006451f8879285a20b440491590e721ba40a4856b086204bc50e84de803315f423b81328017063c0c994110721000e001800b05660cf2001c00b0006006415c92f6800734ac00c827104e6002c159800300aa01b418d82e700c901b61758065865e1c640c74055859e46cc90482eb23fd000e15b82b30006168402a8355046a134a02ac01904e6002c15c809503810146a56803f0b5d006638182b70572097c3558019076611ca005c00b0d920144337400b818a0154032800b02860d140b58345024d002e06281230015019602a86b500ca01b400180190b461764168810680db0314091806505fa0bcc37280550bb203140a181290de901960628163068a002e02a86b501220ae400180190b461764168800a80ab0144473400b80160262028c0c502a2024415c82b7056606ec13b827304ea09c40528055020a01b436786d1052200640a180510592021c2ea804103fa01941c881190042061c058810d05ba0322058ccd516090196a8080650be23462036c10500aa0244138827505721a44036831505e901b60588091014a037c02a8091014a09c413a82770376031400180190b4207045d5850d2a1601b2082c091018a09dc13886c90522006415e910480ab024415c827304e209dc02a40df856e1dbc3a382c518e1031606283c501be0ae4048810504e644140bf939f06c5041615982b90122031406f86c50d96041478a8cc7162a200c22f811b0892136c0b780410a0e0e44220411b85720adc15985c706f21aac11e410583960f4478a85db1006117c224842d020a281206fc0c5056e0ae478a80910566000c00c867f052219bc36286cb0bb6200c22f8449044103161b58091018a010415c8684818b1b24337827504e20acc15c86bd0da61b2436780c500ce1a44224831f08c20cdc06f826b0ce10316364809105720acc40180c481bf09ac7398ec1098a3ca2062cd751afe09ac6c240b185720adc05380b1013f11dc2be809e8163024405382b7056619fc22a876306aa08d414882550d961002053cca30da6339204fc0af026601840fd847081230314053827704ea02c406f86cb013e0ae415b80911475037e0e780b18d920c2a053c30b0d921c7a04fc19d0919026616f82fa80330ae423b8018808f1b4c0e74019856e0ae400185a1013e00642ee8047014e063c19182e71079011e0238095812a47fc97b941e812b05fc173818d06c60db2023c32303820d8200cc04700320adc1598d2b06aa046a023c003008e176c15c85d9084a052202ad2c904b5011e00c800305720adc34880470ba6177c3b7805511cd011e337800304e209d413b804705720adc15983150bca1b3c36881ed06a9011e15c8047053a0bf2023c0470da6239c36980030bbe174c15c869100ab09d4138830880a3354c691826b1ac9011e00185d300320adc3b782490da90066001859f05720adc1598055012a026400c8ca3162a200c0f2823508020954342803d05fa174c06f40198132025400c81bf04a6016a00cc099012a015404f80030b7e0ae415b82b30d2209dc13a8271008e006436486c50bb2094c0a78051013b0dfc521405184e2411c42c8050803311ac1f9823f00320274058816d1c2237fc0f582ba82db09b42338d9b1ef102c62d98fb51eee11e40f584ea813b0f0c04e826f293616ca04ec3c3013a09ac2d985ad08f213aa04ecdf71c120c141804099812a015404f8003056e0acc87c85dd0bc2175c04c86bd016205b413a8271030606b404e8e470e6e390a04ec26f20a2415c743809d20a906b68238e3b209a412c22e8fa883070acc15b8055040505b6101821c8163000c2ee85a70b3e0ae415b82b31946002c97b803f261a08d42a1816c81330acc00185dd012a015415b80b104ee328c11a87d8812b015415b82b319460d5202ac2b705661b4c02a8ce506a9015636986d10d96000c15c82b7056601542f0825904e2073c9648ce501bd015625884b70da61b4435f86cb013e000c2d1859f05720adc15986910e2209442ba859f02da09c40c1846b21f201c416c8039012a0264295805483070c5497b85e482db087458a94791279027e15b82b304e609e413f8281077e06b410c816d013e1b4c128818284b3178412a825199ca08d204fc003056e0acc12c809f0bc2094212cc5d704a3080c12a409f856e0acc04f8203994608d204fc35705720acc12a821d013e43e42738251100641247d490450362080a04fcfdb20b2415c743809f20a9094612c87371fb905b615b8273035a05b410cc0030d9217741298aa2835b0adc1598355000606b42ed82b91a2205220d6c2b7077e09cc273816d8ede1052062c40f2889000e10c8251000609cc14d4003862e1af415c81ad0da6328c18c8cc7018a1034001855b0b35031615c8b15198e0fc415985a90e5607942cd850d25c651e415080a5259201b608c933a80070c5c35e82b9035a1b4c6518319198e0d0458a83f10e861b3c15994ad04a2054415b8691038210340d285710b36155c1f7841f28f205b4150806304be0b0423c85991096213c3c58795069e2234216804b018a000c036434f806a0254296844522e210421a0c3b302fe1394435433789e222445024319862e0adc3b7431784a2) (ReplayFast.packedGroup 6 0x1f9a019c76f1e2900b6016804d010a0e64019402d856a00b2028c495034901360168069019500ce02683e48047008c019402d809a014401683c4806724bc01985eb1ef500ce019929a80a305840288071067a1e72038c05110be056413980a880a34bdc0d581ad02b203440d581ad02b206640b0821700e200fc0db8175031a0e6402841ad807e06dc1eb82eb05c20db40ba8084835705842f4419980d20e740424161809a0abc871415f839221aa068c399010b00b40af816102be0214068827303824d6c2d094ad0789057e02683e9009a21741a6804d01a252cc1e240d18332021415a815b04ee09d487b800301a2057c2408e5e833301340624161810a1052054c04d07d100ce132892c8047061c01980230e8a00b40cc927b02c21b74054828d0d021abc0d58b9282c306640c3803328ae1d1435981eb02c203a433481ad03da409c7b18e831f4e1c2c81e4199a8ae1d14882817f0066008c01692c90d0a19a401e81990bb22bbc17d836503562e520ccc5090e89061e08587448153079483940338e8a18ec0548745050e0a24a2b86dd03d60584019818682c3205c25d83148067515c3a282890dba07ac14386910c8e07b481390351ec640f40b08dbb0b9e00cc6d585e7033105863a2828928ae350c3488647204e40d46a08f63207a173c01981610bce36ec103819988561efa011d4570e8a441431d81bb014a191c0f38199050e0a240eb865d0b7e17642ed85d102560bec17e82d50436008401181f10ff63a346e6907921020c4c80f41f18dba07b48138dbb206a3d8c215823a83db09747c28d951f1e3e5c21c8e7c8333441431d81bb014a07c40f680750332197409582d50bb20bea0f8c63b259207b628b865c83d703bc96441e591e240ba04fc09f121e052204fc091074a1d8c04f41d593de1f744f641cf87de1dba0e5c04d0ed9021e1e3808680031714000408783e20c1426c40398072021c109859f038d06d631c868c835b1b1c35986c301de061e835901f1d1a41e484084391b99060e60a8437181d060607380ed04f505b674988eb1dbd019605c90d900ca19520b5cf131e6209947774169800607820b3c6cf039d056e78a815b200609bc712415b84ae13ca0a7cdd72116426c1948fbe827f1834a4140c5818a12aa099c6e7018d04a61be893e824f06ec244411b952a2c1c5ce8b9706de2dc208cc2232945041e76082651d71037e0ad90f6819304fc0c0404d810a037c02683df05d60322026c0df010a01346768cef020e04640528f690c86191434640df8232041c04280df0236053c1ef411b810a041c08c80df023600fc02680a507b23da42d0862d0c8252b477681e7024e1a4414582851cde3ae4094847f0d9a3b9a094c6d9047203bc3424127820e037c08c80a51ed21904042811b024e5294060835316e5049e08c8107010a01341ec8edf01be046c7758e9311d6478c31e404d824e041c08c8085025200b40f092f7029e0f7c2638107010a0464094802d03c202940a783df1ed21684a5685a925ee0b6c0fb8127092603a4026816703aa0a1411c843b0d9a0cd40994167810a041c08c8129005a07840a780a507be3da42d88365284e2b220a7c3d904d216840e091ff05c24822026c2a703c202941ef8f690b421904a5680c1087608540a78f2f1e3e36146938ec1291200ac026414f84ca1a5c788413395e6066c3a4822d19921fcc6334129820e062c0c68127023202940dd8085025604a487b846f048e31c40f081330b420bac2ae94ad07be0a2c1144129810a0e6409483de8267341c1328cf682530bac0168584824f02140648119020e021409383d904d20b8417585a121ae0702093c11b294a02941e083df1ed2168432094ad0182084c09382651e523b0414587911ce5049e05283df1ed21684a568213294a046c32080c107823c3475e828b0f2239c208dcb1f0f3e0f7a08cc085005a1c22086c10d0232098c12b8ec482331e1c770410d8f0a379a083c085005a04160828f0f1dd6098c6f94105820a09bc3a041059dc2099c6f540df810a032601681e0804f009c31a40b3a1b205e430b81450b9202cc0ca40698ece01a2035cb8f0a6a14ca026c04d00d503160628e6904ca3962062c26704c641fa058c0030ee9029e48d91b481333c247888d7f1e1a3b8421c8e708123339465182f9014e1b1c04a8091024614ac2b48575031e064ca86933702ca130c0da4095836e06ec37640918122328c17c84bd0fea14ac00485690aea048c8b981691a55024604880090246139c90087b281230be43fa8ca319ca1aec053852b0ad215d409191731a5602442aa809502ce058448a40958ad245cc2ad8d2b19ca328c36380a709da0fd4a2540918ad245cc30e8d2a810f084ca4e406f8cae01bc132825d1f1101b60368a3f142e28e452188f712d620b44178809103e46f40a4856b010e02bc0c790ab248e4b3430780b50e6e25dc2928a36810f22b4304406d948628fc2b1856d142e23dc28c813d144a25ac298882b105a20bc3748809103e46f40a4856b2aa6137c87e818f015e0fe451b80b5248e4b3427a842d0a6e11b451c4019829222b4304801880cb04ac198401988ee290c00c80af13e2291437d921f144a027c0328a3f275e0b3c50b406593e202bc522817f013e28fc2108381241223dc0c9405580aa040c8ee40558e5a)) (q (ReplayFast.packedGroup 6 0xb40364251805a20ca124c02d10e108fe01688ec847b00b4191423b805a1f0211bc02d172508d6016887c846700b4305422f805a1852116c02d103108a6016849c844f00b43a340cd805a0332111c02d09ad08860168b96843b00b45c8421b805a315a10cc02d1485085e0168a16842700b45124205805a28e2101c02d13e107ee0168a4083ef00b463141f1805a30420f6c02d167507960168bd883bf00b460941c9805a2b2a0e1c02d18d106f60168774835b00b45cc41ab805a30620d3c02d178d06960168c0e833300b45594195805a24fa0c3c02d0edd0606016877282ef00b459f4175805a2d020b0c02d167905660168b2882af00b41aa4145805a31ca09dc02d18dd04e60168c1a8267089c11782fd045e089c87282f2825309346d14125805a0dfc09440f78d82061a06ec02d057e025406e80950c360ffc016861b039e217206ec6df0db219ec0e740d1805a521a059c449001102c60168323077e1ab203fd4b32892000c384404f805a1dd43bf80c52726515a026c7fb0d8e227a01ec4a90f9e3f4a004c03d001201344238a50809b00f400480d102f201fc027400980fe2d1c2b5800900fe2a14068803d027202c417780b3009a2cac28d837b0a621ba45528647025e497c0b4400980fe00f402680d1001202cc06e8b2b169a14641bd8b470aee554a06ed0b5007901fe03f80f701a2022c64c407f81a2022c528802d009a037403f8c2481bb00b4092807f01a20e1406e80b304662b6a092c02d00fe264c016807f0ef6323a06ec03d00ab070c04f403d805a037402a803d0165015606e805501a2022c64e405581ba03445a78a5300aa2b740268c270be634845f6405581ba0494648404d81a204cc0268133016604e4068837f00aa1cb452882e3169a31fc329813b112e2a6c415853f21e620348548bea827704cc09c80d100aa02cc28d8adb19ce323a09cc0f718fa1f240684133827200b409980f701ba326c03d8b4b00fe326209cc13301ee293a099c02d01ba162c01ecc8101222b7464e80cd007a0342090c38921d5020e154808282270e2405b40f781a2031e34880c681e70c1c1c2817706f61c942f782ab0466467c87987e30272455a075c13b0712067a071c49f120245f495640dd805a03443a180dd0eda1c7a06ec74301a2018402640d1805a03ac01680e302f2258c0ca819309660e0401680d1016603746288603189d037601680f301c6258c0bc819301ba0652079c02d01d715ac62440e3805a28dc0168b3900fe313a068c02d188e034459c8091158a033462740d1805a28dc016801d1272258c86c801481970aa41e64055809a015404580ca80ab00b4045805509ae143421789f2806700b401940cb82fe013e0278054818f0dfc32793568167263452680b31692192464540b3805a29346258c35192902c602a8b4c814700b454e82c280ab01545a3802d007a01545a4812f01620e042b584cd01462d3c0598b2b0706044c58d40b382fe11f2058cb4901622a1419c8b6f106e1fc440940b191f61dec4f940a38c062d1c0978387071602cc5958b1b0dd2232c167842521f20bea02ac02d007a01543b780a30162325c0638387071630845f4918f1499031e56c83390a424ac4444888f191604bc40f87f10ad6063c9b683cf0fa21ba439b8eff2182421a058c055007a028c87680b0816714642b181df07862db2058cc9115ae26244c28b6f02420b3460f82d317cd028e0928c8b25060e0409286031921015601e8055024a4a0c1dd926902ae0e046458be7183e0cb421a4055807a01548cc80a2815300b43ba8f1481472fa4554833901522f241da8929014502a628c8929086a0e04051c1331431015602a898d19161924526405592d620dc3f8857f00aa307c4a28649144d015601687a6807b288c0518b47005a00f464880610eda16ec0a4403da3322f9c016801d021e24e401e809127b215a44c3859d00aa0e0460f837b034d028e016809115ad025e016807e810704ec28d832b297d01e636086c30021016e80a8dad0852404a00bc02d0e5a1dbc01140138d8e196a008d06b1b9a10a4839400d872215ea003c02d0106004400380a9005a0a941bf8ee101623c52003c0830ad252d4003800d01a100460658b18801b197c29183eb097a03cc0778606800f52d40038a23005a2f6a003c00d002615a4008818f032605fc00394ad0b4617843f640078022003400385690c7d004600680110ad215d404b93092842028c2ad80b3002e016c03c846a802f0bc42c080170439025e0548083001a02cc04b9449018e070c0308b270116302a063c8d9114d02ce01680e30469025e04b80f100d24a8c12a82710301025e15286770dfa0a1411b400d81c652d400680970dce0e4204bd4b501c600342b493090326005605c812a801b00b40548015001a24944688929012e0eba041c0830b4e16e455e92bf0379020e01690d901c602a407580f70692515401b8939018e034c1de81450166020c421822d0ee2196c15384aa81ef02a41cf80d3188603dc07a815902c2196c13c84e082c3115c365820482b3034c1cf80f507ea210c05940eb873e063a071c5ab01d61dec068cb21005a032c61a8bfe819701fc5f040a9805a2dc40548b0301162df2054c91116f219244ff4085a7c6184a038c0e326221684a6e81c080d3000c32d404d805a) (q (ReplayFast.packedGroup 6 0xc7411a80090e8601ac46b82651e521eec6ea8d9d0d36157a035cf0f00d601b42af86970d26405a036cdcb20d210ac83b406b9b323ec42158fb2802b0d0ca9e400d801a0a2c384400d836e033c24c90ef01760cec0bd80e501d200cc05c800d09fe143c28884a3020604249518447032648242a4801500d60a3c1d1823d04a212540c0908480d70a6435680b10cfe12540a5932e802b0a5414387610161003600682870e1100360db80cf093202ec19d80e50172005400682d505c2059433b870903920a3ca598d2702da079c0354015836e033c00a406b846609943488f111d7a0ab46bf40538892227c0044033817202ec1b381bb036e00cc3a6405189760022019c17914ee06ec0db80bb0dde03b407880e701aa13fc28781a929fe000c1408659091e014200fc61b068d00661be8198801f014c00c8477001e01ac4f6400f803201ac036857908ee226c019817f0e5a05242b58485001e007c2918473274a191416b8bc502bd003e007801908ee27dc0c9810f060500ce007801908ee27bc690803313ed01b60078019065601b4391838b0e0a0682036c47700da27f2007c0af001e020c00c84770116026c09e89ee8137014c23b8019011627b437f832d0e4a0dec39488668107003c23b80910f9501b600c806b8116003a029c019001e014c00c800f011611dc09e89ef0e4a01ac28c857d1e2a452455281bd0dd2191c0a487ff02d100ce04f800f00320ce423b80331462488c4fc40338066052200cc20508ee080c00780050afa01b400c814914ee156c113407b88320022029c07b01064664029408380f6024405783390ad2027c0e5822f08a206142c78f0500120d0c302843f1e5901ee04589f722d64664517818702e5014e029814880d7022c0b84053813e014c4fc820329ba00ca029c00f0afa001404582048067148c0198091015e003c19c8569013e15d4327837f1e1e0e6c0bc89ef100e27f400f8196806702440578569013e003c20981490a46116c51a801f01d6193c1bf8a1503b63c3a00fc01f001e0ef41dc80330702024411883b3033e15a404880af0292148c0ea4033812202bc04f89f908260ecc518402f8a52002200ec01d127215a42ba84cd0a4650dc3a88755214204c200fc09f03f60244057800f077a0ee41d98203042e084c00f800905ca202a00fc091015e15a42948ce30291003e0178a7d003e0ee40198a33001e02440cb8218806700bc53e921b003f28840078091015e0864195802f14fa027c53c88c5055200cc51983790796007c4fd4033801e00bc53e809f14f2086403d80eb13f500be0078091015e027c53c88c504320aa4019802f14420cac41289fb043e1f84051402f801e475c007809f14f200cc0178a670cce086415489fb013a1d2a019c00f118a08641c0838d043e27ea017c00f013e29e410c8091015e00cc980802e806723140a48033023e04b404d4033801e027c53c8219012202bc00e802f816e27ea007ca75043202740198a21001e29f40178a331a4202bc85a802f14661c940198a21013a29d410c89fb263e140c18387af049e4564569402f805e02bc6738148805f086453a809d006628840078a7d0e5a05fc0298a790a360cac09b8b8116de27ec4178837076a07748de87f10cfe05741d483d5269208ac0338a1105461c1c14384e5005d003e056800e806702740298a7900d628cc515803280d701ac10c8a7516de20ac879919323a227ea035c05314f229d410c80af001e050c53e83bb13f628ac51985ef060e0c9c4b985f680a71a4405f8053037a01aa029c219055202fc057805314660de41f3808313f5014e348921b00a5020e53a80bf015e146c3488053037a01ac9018082817f1a440298a7514f208640de80bf13f6032c519812101e5032e02981bd017e27ec53c8219240603ac51040bf843249a40d7405394fa29d410c800f14fa060453a8a7904320544035805314ce127c0718141255a28cc05f882b243a2edc4fd4053830205440358a7d0432014c070838d019627ea070c1510302014c070806b14ea146c53c821919e227ec09a886081c3060410c80e11e3a09fc3d040e184320f0c11640cb817e29d453c80e1240629f40658141893e050412940e1843229d428d8a791466020c53e80e301970384533408394660864893872106f6193c54d406b84322884035808314660e0c1bc9060810728840358259015e08641958a750a3629e4065829314f901ae0578a2114ea01ac04180a3876228ca041c38104320cac28d843480d70e040578219144229d453c808313f5014e53c8a7504aa02bc124882b22f643cc05182571442096c1c0805313f601aca538a7d076628ca029c053076229f49268a3284b702bc10c8a750a36096402980cb14f9096610c89fb07123c7212bc0af14f229d4124882b21e6086412b892713f63c741c6838514fa480c5194257815e0e0467883ab13f6529c5194255894a2972124c51b285a2972051c0af14ea0924051825390564ab2051c219015e0cac5108253070243cc1db80af04320cac51089fb01461e82124ca7514f2129412440a3a94e028c51942539e3a0f0c78a424984920ce452e41bf9fc63f9421484271b463f9ca5286c10dda03b40df418392621b62016c02d0305073e01681ce823700b408d409d805a0272048c02d01210066016801880db) (ReplayFast.packedGroup 6 0x7ca57404b84ba3aaa023ceaf04ba3ba2022cf8704ba40a2021c4271dc90106146910c807b3ab412e8ee6806707b41ca81f6805315f411d806111dd009e4238033033a034c9db843d0a1e009c014803d0921009e069817900664c240ce8003004e024c04081870046530c062403d851a1a1c141803c80534edc069817900664c240c0802904e6196c0ad402982f200cc9849363004f00cc00d40258a5a002200ac17f06e90036811842b2051001e0078015001a001a00ac025002a196a012c025061500560128007004e011c0128027000e00540b38052804f00540148006804b00540038025004e00a636586c500a5009e32d80259afe009c00a80291e1e01940208e4d1f620094832404180823c343c18ebc808339440d88e108057002425c800e8053206c0034027800e09c43818007041e164200ac00f000e000c00a8041008a063a00ac015081652d40544015800e00540788430802b197c054400d856200a2003c0070056003433a84cd102e010432d8127002a009c0b786c10c4252bc01140278056001c006804d102d00562ed81fd0a0e10741c888308023112c004400d800e196c00780070056009c00484bb0c32013c9e480530b2a008a003c00f000e0054025910900a6003478a4007802a001c78a94b50022106486f818080230054015808703c1001e00a802b0022010c36d86d90c42001a021c0430dda005414780fc8087004400a8095005600fc021804f21de43e42f18ab90a4a188406886d900fa52d405c81fd07220ddc06e855c809f014c9e494ae80230054004804b2212013c008404b801200ac055806f009610b40d9850a802b00ac00a84bb00b61bb40118071009d016e00a84bb2212013c78a4015805601ac78a805b19ee1c240f08019002a06040c682e7014d01ae04184b9001201ac0f040839e2a016e01586cd095a078400684b90379012e0558f0f013e016a006c02b000e013c0068d7f01d2025439f803f042a13e405c854104fa066c77d8f0f00563b84127815301063b2c173818b031a029c0e5400d9afe3c3c004805b04c2003404e806e801b3c3c027800d0fd6012a006c04f0fd600ac003804f042a002478781e7001a1d24042906320d2126c7d8400d805603f4277800c810f003407e404f8d220024015800703ce3c3c02786cd0d6e016c130824f037e35fc042906320d23dc4317873f042a41147d8808708fe41741458e88810b10a4785404f8056014c07486bb013100ae082802b1fa602bc88480af001200ac05680c9009e0214215809a815f028c00784bb0cb502b605186c30cb5028e07f800e813704a46b740859c9a09347f1402b8cb6042c007802b010a12ec00480232212009a042c0f9051e1b72015c10b001e1b1c015805280d74424032cd7f1e1a10ac784404f9b5a026c80b404d8976003a015c0f90306176c284401b831e006c01b8093023a048c015833b249d00ae007818f005603ec02686c702090136026804e8037063c00d84a90b023f4a00dc18f00ba006ca07800e80bb03d4007404da61205fc0be818f052e0fd42c081c7197212a2015d4570b020312003c029000e004c0dd805d03c200ac0148007002602140dd805d03c23b8403c80ef11d23c2c0728049001201dc0358499009a06b202ec0ef1e1602eca2481c721f23c3c2f08f09084a118c02c40138bd21d32003c029000e1d34a248702800f00a404281bb00263c3c0f090f92966014c03280e91dc235fc78680191e1239c404c86a104160bac35d828d06962c440d681d12266001a009c1bb0026014c02e8816810b52bc3a681e10d821372025c04b0d461a5480d404ba02a1a5c838402981e23c2c0738e7101da35fc00180291a063a9c32d8f0f0e0609dc1388f111d7a18bc34a8850805303b46bf80e71ce2012c0788f0b00a63c3487c865b085a19bc7538f0f04ee081c01480851e21027e0378261013b10a47b8409b8856404a03ccea704023c32035c07728923c5407680e501de0a94785874d0376126432d804d9ce21ac40ec8f1108f22ec2024cf0b1e12109c786402b902e134403b8498804f01e40264019831e00ac0c9856b00320d5c0138845013605ac024836505c219dc0b2806b0391012604190ef05ee1cfc024409b9e1e0bb40b2806b1e060f240e440839d2e099474a4049908a3c7c6c28f291dee0fb449b4027908a3baa00cc02b0326063c1fa80a5017a15ac87785690a8e4a34a59811100923b84749802702da00641bc8aba804f3bac77285cb1af61cfc10888d71dd203040138eb8809304440c790ef00921cfc10880c1010606f40548265029d020e9e48b450012003404c806d84ca2382024c06b108a3c3c00c83c91e0500ae1fa809502fa05fc1c882470b420cbc00a802b0092063c2568325001d00ae015804983160412015c17d02fe091c2d0832f002a08941fa80950722075c0f38049251a01b40b68eb91dca3a4c6bd8eed28f600ac3e1879b022d01ae693826500d501b60be817f048e16841978015044a0fd40888095072205e40368f0f1a4e003c192808303360aa400c40838d9a20fc11f406d82fe05f412385a1065e003c04a83f50722075c0bd833b04f63404422406b9df63a540a98d7e802b05f41fa817f048e168419780950722075c0f3862d02f64a34024801504720bac176818f001e0cec439827b053e)))) (q (q (ReplayFast.packedGroup 6 0x17642ed80b300ee008409582d505f50006008801b289200540008f0f1e463c0c1e48017003a0884a57821d046e018425280ba802f5124a5790f90ce1000600d8001295e43e413280488003006c0008016803b15a4017858c802f52bc1328f0c8003004400d94490bf61a84030801321f20a241328f091e163af42318000802b0b8400d9449003a018400b82eb23e2005402094b2802b3bdc7878ed5002a0d74004401784ca00747868ef31e1617041758e95020243e474a8f0908c6014a008c1e70026005c00881e7003b52bc00d40178022078431d80f70399004600b81e10022005c01285f503ce0074009402583ea07a4757401d802e07fc02b863b0376004403c806703ce090415282a704ba0a1c14481c1006a029c05280651d5a39b4759813f03120a1401084791d52007433c8154803b0dc406f872d258600cc0f2811d00e1005e03381e7002e0074a2485dd00260a1c08c805c803b005c03381e705d6004c144810500c2029c00c40178022019c00b801d04ca041c0fa8f28803b0074012820b11f1009675f81f31b05005e75e81f51e1900460338ee90022078c75c81ef1d46005c00ec5dd0231005e03380111dd23ae40f78ea305da3bbc77087371dd50046033802b05c2007400b802b00ce079c0188063007243e446b8011004a055a018c3571d263b7408081e705fe0b1c3ea90f90efa3b9401881148057005c0dc8ee100ce07fc02b802b061a0c3c76e805b00aa0d640048243048200d40c48071004100ae0f3949d0cf2078200ecedd1dc2079c004801306b20a14771401780ce079c17581ff02c6055c0f3806705d607fc02b803702c622040dc8ee91dc20c341878edd00b601541ac828900123bb400e818906e2482401e802b0d32005c032406783ce30f403394490035019e0338ee91dbe08346bd81f91d72079c08280130512029c030406780ce099478182091e51018634f806080cf3bec1048f0c80c31b64032405b86be0db400440559e2e3aa41008ee2803b0db413881eb04810026004801d011601ea00ec00900b6018400e805500cd007600e807c80c30074030807d804e2c5a030c061001101ee004801d17a60184004801d17a6019c02a805a80c302bc03d401d80fa30bc004805b00f6018405b9545105a456400e8af71019007600e806480fb0024045807b0012009c03080b700b614845968897105a456457b822680c3016c00e802d88aa019200ec08300b500260d281ab00b600740418065019e02dc4b5882d013e063c05a88090ac6194c01680ad00b600740d5808300ca033c05b856312d620b4404809f031e02d4329802d0cfa000c00484a103be025c01e86e90ffd00b60f8802d2489007603080b70356016c00e80c080c301ec0d581a706661bfc02d856d12d6158c415882f124201840ef881f237a043c2ff856b09ea491c9668065004e03243078539085a056427e84e919fe064c1c086bb257100760ca801d03bd0186030856b03bd018603d8521112e20bc03e81de80b7009c05480cb00b602dc0428065030e018403d872316de20b48ac8715185d018603d80b716de20bc40f882d101220ac8bd851b0672022c37d92df0e3a4db40628b310cc217ec37480030ad61b7426f86d7015a0fe43238b2d012a2cba02dc0cb0152019403d8151004e018402d40cb8356032c067c57d004e03060608158819702a403281870193000c78a8ef1013e063c04c826504963ccc2378eda81531a440e586910c9e4732041c083015203240458c2e8193220c054408381521a4404140c5825e2cc2054c1ab004e056405480c1800a0692054c6910afa06f404f80a90326152497240a98ab64b9204fc12f03bd00ee01d8092805700bc0154009813e0022042c085166d01ee05480c10332022c560400980f6002424740c1804e2a0204ec09d0255014602880b2817f014403240bb8d020192054c0911a56026404d80bb00e602a409386090042253c0ef8067179902ee00381250c1202040ef406786fe009c05b80bb00ce02ec05b8b81029a2b0205dc0bb01b2182205ec06b0221019e0338a808177009c598808b1871023e04780648173000c03240b7804e2432058c07b091d00ae015858c815f01940898083804e1f24596407d810e183a00ec01d043d01960138083028a019403e400f81fa003a004c009001d0146028800e81130224007407780ee003a056c4b5001d02ae25e800e815303b400740a781de003a04fc0d7001d01d603a800e813b033c007409b8176003a04cc0b9001d01ce039800e812f15945ee401f836e007a023c0471e1900f601e8f0a801715ac00540138026043204ac5610811009e01384768127108c2054009895e0022046c62100110226046800880ef01dc00440878a4a0022042c2cb0271020e03e80650f9232ca033c08300ce0202041cb6f0a3604dc19587aa80fb01f40ba408186fe001a03ec7c916a901c60a388aa80df1a440de406b8112003a032c097001d016e2be822911de2cdc0668c4480a700c4201404f8322109c2168da4809b3fe47fb84291b5100362248009009a013c0068db2809f109c2168db0809b11240268008808b11240048007009e011402984291b6a09746c84053867e4092027c4490012001c0278053085a0914006405385d2001a027c42708563602026d0291b6a10a4812401f8bae) (ReplayFast.packedGroup 5 0x2e05c80090046000409381870af2003433c80370066028c0078045013619d426d85db02de0da4043865d039e017c0da800a801b02e40f040098002001c05c805b0ad2189432f801d0056003c04d837d012600940c9800903c200cc022400985ce013c020803f28d6007c001c01700190006009800100b6009c32f8625007a019401440018172000405380608003006c0098027001202e41be80470022018400180010132216c010811b043a088411b84a1006a02c2010c0b9024e0224017803b0061006e05c8018802702e40938d2b0132026c00d802d00d601cc0108013009100b605c81270c1234ac33a802d0046015401b8044805b044419e401b817201a4695809b013202e4093801b00d601cc01081e100ae012200dc1231a56024405c933b030e04440f080570095002601680910172006c0048022803702e405e83110036015c026402d817201a40168009830e0024047804280d3008c033cf151de2092c1328edb29863cca016c027005a00a402d80270cbe01960b08059019a070a015c1270036063c98480a30056165a031c0b900c3041408694c304810016002817680bb12840014053806e00cc006402f805e04ca002c21b000a04ea021c0b90036004e009804300a6078200fc01f00c9016e0558064805300a4032405786ae01fc03240238046019202ac0f700c9014e1ab94b280a31a441194009801228ac032404f976a0022026c41b0011012e1118008809318ac0044047a9ba0022021c357220901063988008807f1cbc004403d8ec6019201cc6cd00c900de3638064806b19f403240338d820192012c17f00110036003800d04960092018c0431dd100be03a812a805701d405140258166013c026401980023b82001c0030032036c061865a80070094015806500060062012c025113100ae348802503464e4c7914025803209dc79280691e460c7c6818f210d2602e200cc0011dcd005e1478060802b02340324001802e00040938025002a041438480a50112003c04e8018802b000400b8025005e530c00a810d011a022400780510142074a012c74d03c218ec32d865d011a176c0448044802f000401780250e9a078431d865b0cba187c00b4025805e00040158105004a00fc0e284be805700bca6185dd021a00fc25f8031049600aa018cecf084e10a476994a51af100be785803d04ca092c79194c31da10096012826500570124a528006804b19c478f94a50852361200ac5dd00ca440c352869d1e22092c76b400180021d340f0863b0cba000401e81e1002a174400bc5db008e0124213804a802b000400d80990136049c3a681e10cb6441431d80f70cba)) (q (ReplayFast.packedGroup 2 0x2004c0510001001e2fc8000800b01bc0004003818e000605c800100c60204053837f003100060018001000e0df402340038016000405c90ef001a004400180bf0072001c03688d680070004004800b001a43bc01380b90146003c00194af002a001402e8058802302e4033400da1de02e4a61805300cd) (q (ReplayFast.packedGroup 1 0x14013800102c204bc00540018002001c002800b025e070a003c321000b001400380091e6500060038001008e0162005c5690326001c01280018a7a) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31774 : (runProg 6 (evenMask 217) (s31774,get4 s31774 0) p31774).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6277 := (m.poolC false [15, 53] [40] 0 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 53] [40] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6513 := (m.poolC false [24, 51] [40] 0 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6609 := (m.poolC false [30, 51] [40] 0 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6629 := (m.poolC false [33, 39] [40] 0 0 (by decide))
  have Z6673 := (m.poolC false [51, 53] [40] 0 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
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
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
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
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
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
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h42 h62 h64 h78 h80 h87 h90 h94 h102 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s31774 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3651,Z7627,(R u1 Z3 1)⟩,⟨Z1002,(R Z4788 u8 8),Z1002,Z1002⟩,⟨(R Z1755 u42 42),(R Z5697 u42 42),(R Z1755 u42 42),(R Z1755 u42 42)⟩,⟨Z2639,Z6938,Z2639,Z2639⟩⟩,⟨⟨Z179,Z3879,(R (R Z7795 u64 64) u94 94),Z179⟩,⟨(R u87 Z1183 87),Z4926,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2021,(R Z5795 u102 102),Z2021,Z2021⟩,⟨(R u87 Z2823 87),Z7103,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u1 Z414 1),Z4228,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1361,(R Z5055 u124 124),Z1361,Z1361⟩,⟨(R u107 Z2232 107),(R (R Z6272 u16 16) u80 80),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u43 Z3011 43),(R (R Z7357 u16 16) u80 80),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4592 u102 102),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1572,Z5363,Z1572,Z1572⟩,⟨(R Z2457 u16 16),(R (R Z6773 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3328,Z7468,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3722,Z7663,(R u65 Z34 65)⟩,⟨Z1028,(R (R Z4846 u8 8) u124 124),Z1028,Z1028⟩,⟨(R u107 Z1828 107),Z5720,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2673,Z6968,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z221 65),(R Z4002 u8 8),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1200 87),(R Z4949 u124 124),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2060,(R Z5818 u102 102),Z2060,Z2060⟩,⟨Z2853,(R (R Z7294 u16 16) u80 80),Z2853,Z2853⟩⟩,⟨⟨(R u78 Z496 78),Z4470,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1410,(R Z5252 u42 42),Z1410,Z1410⟩,⟨(R u43 Z2252 43),Z6340,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3105,(R (R Z7383 u16 16) u80 80),Z3105,Z3105⟩⟩,⟨⟨(R Z749 u16 16),(R Z4630 u102 102),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1604,Z5383,Z1604,Z1604⟩,⟨(R u113 Z2507 113),Z6808,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3432,Z7506,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3774,Z7708,(R u65 Z68 65)⟩,⟨(R Z1068 u23 23),(R Z4864 u8 8),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1881,Z5746,Z1881,Z1881⟩,⟨(R u113 Z2720 113),Z6996,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z315,(R Z4034 u8 8),Z315,Z315⟩,⟨Z1247,(R Z5009 u124 124),Z1247,Z1247⟩,⟨(R Z2098 u102 102),Z5843,(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨Z2877,(R (R Z7316 u16 16) u80 80),Z2877,Z2877⟩⟩,⟨⟨(R u107 Z547 107),Z4515,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u90 Z1440 90),Z5273,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u45 Z2312 45),(R Z6490 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R u62 Z3184 62) u64 64),Z7406,(R (R u62 Z3184 62) u64 64),(R (R u62 Z3184 62) u64 64)⟩⟩,⟨⟨(R Z907 u26 26),(R (R Z4684 u42 42) u124 124),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1625,Z5411,Z1625,Z1625⟩,⟨(R u49 Z2523 49),Z6844,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3498,Z7567,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3854,(R (R Z7775 u64 64) u94 94),(R u65 Z128 65)⟩,⟨(R u22 Z1108 22),(R (R Z4883 u8 8) u42 42),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1949,(R Z5771 u124 124),Z1949,Z1949⟩,⟨Z2787,Z7027,Z2787,Z2787⟩⟩,⟨⟨(R u87 Z346 87),(R Z4098 u42 42),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u90 Z1335 90),(R Z5031 u102 102),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u43 Z2210 43),(R (R Z6040 u16 16) u80 80),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u49 Z2902 49),(R (R (R Z7334 u16 16) u80 80) u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z599,Z4552,Z599,Z599⟩,⟨Z1489,(R (R Z5300 u42 42) u124 124),Z1489,Z1489⟩,⟨(R u45 Z2331 45),(R Z6685 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3263,Z7431,Z3263,Z3263⟩⟩,⟨⟨(R u87 Z980 87),(R (R Z4745 u8 8) u42 42),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R Z1673 u94 94),(R Z5669 u124 124),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2557 113),(R (R Z6917 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3585,(R Z7597 u94 94),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3672,Z7646,(R u65 Z20 65)⟩,⟨Z1007,(R Z4792 u8 8),Z1007,Z1007⟩,⟨(R Z1778 u102 102),(R Z5702 u124 124),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2647,Z6943,Z2647,Z2647⟩⟩,⟨⟨Z184,Z3883,(R Z7822 u64 64),Z184⟩,⟨(R u87 Z1187 87),(R Z4931 u42 42),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2043,(R Z5799 u124 124),Z2043,Z2043⟩,⟨Z2830,(R Z7138 u94 94),Z2830,Z2830⟩⟩,⟨⟨(R u65 Z446 65),Z4238,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1384,Z5199,Z1384,Z1384⟩,⟨(R u107 Z2236 107),(R (R Z6280 u16 16) u80 80),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u107 Z3041 107),(R (R (R Z7363 u16 16) u80 80) u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4599 u42 42),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1578,Z5368,Z1578,Z1578⟩,⟨Z2475,Z6781,Z2475,Z2475⟩,⟨Z3351,Z7475,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3756,Z7673,(R u1 Z38 1)⟩,⟨Z1032,(R (R Z4851 u8 8) u102 102),Z1032,Z1032⟩,⟨Z1850,(R (R Z5726 u42 42) u102 102),Z1850,Z1850⟩,⟨(R Z2679 u124 124),Z6972,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4008 u8 8),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u22 Z1216 22),Z4993,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R Z2072 u8 8),(R (R (R Z5825 u42 42) u102 102) u124 124),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨(R Z2862 u64 64),(R (R Z7299 u16 16) u80 80),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u90 Z501 90),Z4478,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1418,Z5258,Z1418,Z1418⟩,⟨(R u107 Z2273 107),Z6384,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u109 Z3143 109),(R (R Z7388 u16 16) u80 80),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4646 u102 102),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1608,(R (R Z5391 u42 42) u102 102),Z1608,Z1608⟩,⟨(R u113 Z2511 113),Z6813,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3437,(R Z7522 u94 94),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z88,Z3800,(R Z7736 u94 94),Z88⟩,⟨(R u22 Z1096 22),(R Z4869 u8 8),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1886,(R Z5755 u42 42),Z1886,Z1886⟩,⟨(R u62 Z2742 62),(R Z7000 u64 64),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u87 Z329 87),(R (R Z4040 u8 8) u124 124),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R Z1276 u26 26),Z5014,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z5857 u42 42) u124 124),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2881,(R (R Z7322 u16 16) u80 80),Z2881,Z2881⟩⟩,⟨⟨(R u107 Z556 107),(R Z4522 u102 102),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1445,Z5280,Z1445,Z1445⟩,⟨(R u109 Z2316 109),Z6560,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3235 u64 64),Z7413,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z936,(R Z4700 u124 124),Z936,Z936⟩,⟨Z1636,Z5654,Z1636,Z1636⟩,⟨(R u49 Z2527 49),(R Z6852 u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3506,Z7571,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z161,Z3861,(R Z7779 u94 94),Z161⟩,⟨(R u22 Z1112 22),(R Z4888 u8 8),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1962,(R (R Z5776 u42 42) u124 124),Z1962,Z1962⟩,⟨(R Z2809 u23 23),(R Z7033 u64 64),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z383,Z4108,Z383,Z383⟩,⟨(R u90 Z1342 90),(R Z5036 u42 42),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u43 Z2217 43),(R (R Z6242 u16 16) u80 80),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2946,(R (R Z7338 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R Z614 u80 80),Z4564,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1507,Z5306,Z1507,Z1507⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6712 u64 64),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3310,Z7448,Z3310,Z3310⟩⟩,⟨⟨Z990,(R Z4750 u8 8),Z990,Z990⟩,⟨(R (R Z1677 u80 80) u94 94),Z5675,(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R u49 Z2578 49),(R (R Z6922 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3614,(R Z7601 u94 94),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3680,(R Z7652 u94 94),(R u65 Z24 65)⟩,⟨Z1017,(R (R Z4796 u8 8) u124 124),Z1017,Z1017⟩,⟨(R Z1782 u102 102),Z5710,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2651,(R Z6950 u94 94),Z2651,Z2651⟩⟩,⟨⟨Z188,(R Z3962 u124 124),(R Z7836 u64 64),Z188⟩,⟨(R u87 Z1191 87),Z4940,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2048,(R Z5806 u42 42),Z2048,Z2048⟩,⟨Z2840,(R (R Z7175 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4266,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1393,Z5204,Z1393,Z1393⟩,⟨(R u107 Z2240 107),(R (R (R Z6292 u16 16) u64 64) u80 80),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3047 u124 124),(R (R (R Z7367 u16 16) u80 80) u94 94),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R (R u78 Z719 78) u80 80),Z4608,(R (R u78 Z719 78) u80 80),(R (R u78 Z719 78) u80 80)⟩,⟨Z1585,(R Z5374 u102 102),Z1585,Z1585⟩,⟨(R Z2485 u80 80),Z6788,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3375,Z7483,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3761,Z7678,(R u1 Z44 1)⟩,⟨Z1036,(R Z4855 u8 8),Z1036,Z1036⟩,⟨Z1861,(R Z5731 u102 102),Z1861,Z1861⟩,⟨(R u49 Z2688 49),Z6978,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4016 u8 8),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1233 87),(R Z4999 u124 124),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2083,(R Z5831 u102 102),Z2083,Z2083⟩,⟨Z2868,(R (R Z7303 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨(R u90 Z505 90),Z4494,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1422,(R Z5262 u42 42),Z1422,Z1422⟩,⟨(R u45 Z2299 45),(R Z6416 u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 Z3151 109),(R (R Z7393 u16 16) u80 80),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4660,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u87 Z1612 87),(R Z5397 u42 42),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2515 113),Z6822,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3463,(R Z7532 u94 94),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3825,Z7750,(R u1 Z100 1)⟩,⟨(R u22 Z1100 22),(R (R Z4873 u8 8) u124 124),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1890,Z5760,Z1890,Z1890⟩,⟨(R u22 Z2750 22),(R Z7004 u94 94),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨Z333,Z4074,Z333,Z333⟩,⟨(R u90 Z1283 90),(R Z5018 u124 124),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5867 u124 124),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2885,(R (R Z7326 u16 16) u80 80),Z2885,Z2885⟩⟩,⟨⟨Z565,(R Z4532 u42 42),Z565,Z565⟩,⟨(R u90 Z1453 90),(R (R Z5286 u42 42) u102 102),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u109 Z2322 109),(R (R Z6597 u64 64) u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3241,Z7419,Z3241,Z3241⟩⟩,⟨⟨Z960,(R Z4734 u8 8),Z960,Z960⟩,⟨(R (R Z1649 u16 16) u64 64),Z5659,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2549 113),(R Z6873 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3553,Z7575,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z165,Z3866,(R Z7784 u94 94),Z165⟩,⟨(R u87 Z1175 87),(R (R Z4893 u8 8) u42 42),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1967,Z5782,Z1967,Z1967⟩,⟨Z2815,(R (R (R Z7059 u16 16) u80 80) u94 94),Z2815,Z2815⟩⟩,⟨⟨Z395,Z4208,Z395,Z395⟩,⟨(R u90 Z1353 90),(R Z5043 u42 42),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u43 Z2223 43),(R (R Z6254 u16 16) u80 80),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u90 Z2982 90),(R (R (R Z7342 u16 16) u64 64) u80 80),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨Z618,Z4570,Z618,Z618⟩,⟨(R Z1515 u94 94),Z5353,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6727,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3314 u126 126),(R Z7454 u94 94),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨Z994,(R Z4774 u8 8),Z994,Z994⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5682 u102 102),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2604 113),(R (R Z6927 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3619,Z7608,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3686,(R Z7656 u94 94),(R u65 Z28 65)⟩,⟨Z1021,(R Z4840 u8 8),Z1021,Z1021⟩,⟨(R u107 Z1815 107),(R Z5714 u124 124),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2660,Z6961,Z2660,Z2660⟩⟩,⟨⟨Z192,(R Z3976 u8 8),Z7844,Z192⟩,⟨(R u87 Z1196 87),(R Z4944 u102 102),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2052,(R Z5811 u124 124),Z2052,Z2052⟩,⟨Z2846,(R (R (R Z7187 u16 16) u64 64) u80 80),Z2846,Z2846⟩⟩,⟨⟨(R u78 Z486 78),(R Z4292 u42 42),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1399,Z5248,Z1399,Z1399⟩,⟨(R u43 Z2248 43),Z6304,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z3075 u64 64),(R (R Z7373 u16 16) u80 80),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R (R u78 Z723 78) u80 80) u94 94),(R (R Z4625 u42 42) u102 102),(R (R (R u78 Z723 78) u80 80) u94 94),(R (R (R u78 Z723 78) u80 80) u94 94)⟩,⟨(R u87 Z1600 87),Z5378,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u49 Z2495 49),(R Z6797 u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3412,(R Z7488 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3765,Z7683,(R u65 Z64 65)⟩,⟨Z1040,(R (R Z4860 u8 8) u102 102),Z1040,Z1040⟩,⟨Z1870,(R (R Z5740 u42 42) u124 124),Z1870,Z1870⟩,⟨(R u113 Z2713 113),(R Z6983 u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u78 Z275 78),(R (R Z4026 u8 8) u42 42),(R u78 Z275 78),(R u78 Z275 78)⟩,⟨(R u87 Z1237 87),Z5005,(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2093,(R Z5838 u42 42),Z2093,Z2093⟩,⟨Z2873,(R (R Z7308 u16 16) u80 80),Z2873,Z2873⟩⟩,⟨⟨(R u43 Z525 43),(R Z4504 u124 124),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1432,Z5268,Z1432,Z1432⟩,⟨(R u45 Z2308 45),(R Z6458 u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R (R u62 Z3179 62) u64 64),Z7399,(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4676 u42 42),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u87 Z1616 87),(R (R Z5405 u42 42) u124 124),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u113 Z2519 113),Z6827,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3489,Z7552,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3830,Z7763,(R u65 Z118 65)⟩,⟨(R u22 Z1104 22),(R (R Z4878 u8 8) u102 102),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨(R u109 Z1930 109),(R Z5764 u102 102),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R (R Z2783 u86 86) u102 102),(R (R Z7008 u64 64) u94 94),(R (R Z2783 u86 86) u102 102),(R (R Z2783 u86 86) u102 102)⟩⟩,⟨⟨(R u87 Z340 87),Z4084,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1292,Z5024,Z1292,Z1292⟩,⟨Z2203,Z5984,Z2203,Z2203⟩,⟨Z2889,(R (R Z7330 u16 16) u80 80),Z2889,Z2889⟩⟩,⟨⟨(R Z588 u16 16),Z4539,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1467,(R Z5291 u102 102),Z1467,Z1467⟩,⟨(R u109 Z2326 109),(R Z6628 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3258,Z7426,Z3258,Z3258⟩⟩,⟨⟨(R u87 Z969 87),(R Z4741 u8 8),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1658,Z5665,Z1658,Z1658⟩,⟨(R u113 Z2553 113),Z6886,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3574,(R Z7588 u94 94),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z175,Z3875,(R (R Z7790 u64 64) u94 94),Z175⟩,⟨(R u87 Z1179 87),(R (R Z4898 u8 8) u124 124),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2006,(R (R Z5790 u42 42) u102 102),Z2006,Z2006⟩,⟨Z2819,(R Z7073 u94 94),Z2819,Z2819⟩⟩,⟨⟨Z402,Z4216,Z402,Z402⟩,⟨(R u90 Z1357 90),(R Z5048 u124 124),(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨(R u107 Z2227 107),(R (R (R Z6260 u16 16) u80 80) u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u43 Z3002 43),(R (R (R Z7352 u16 16) u64 64) u80 80),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4574,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u22 Z1521 22),(R Z5357 u42 42),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6766 u16 16) u80 80),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3322,(R Z7458 u94 94),Z3322,Z3322⟩⟩,⟨⟨Z998,(R Z4780 u8 8),Z998,Z998⟩,⟨Z1731,Z5688,Z1731,Z1731⟩,⟨Z2626,Z6933,Z2626,Z2626⟩,⟨Z3635,Z7618,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3654,(R Z7629 u64 64),(R u1 Z4 1)⟩,⟨Z1003,(R Z4789 u8 8),Z1003,Z1003⟩,⟨(R Z1756 u42 42),Z5698,(R Z1756 u42 42),(R Z1756 u42 42)⟩,⟨Z2642,Z6940,Z2642,Z2642⟩⟩,⟨⟨Z180,Z3880,(R (R Z7796 u64 64) u94 94),Z180⟩,⟨(R u87 Z1184 87),Z4927,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2025,(R Z5796 u42 42),Z2025,Z2025⟩,⟨Z2827,(R Z7117 u64 64),Z2827,Z2827⟩⟩,⟨⟨(R u65 Z434 65),(R Z4230 u42 42),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1362,Z5196,Z1362,Z1362⟩,⟨(R u107 Z2233 107),(R (R Z6276 u16 16) u80 80),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u43 Z3016 43),(R (R Z7358 u16 16) u80 80),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u109 Z659 109),Z4596,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1573,Z5364,Z1573,Z1573⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6774 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3335,Z7469,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z35,Z3733,Z7667,Z35⟩,⟨Z1029,(R Z4848 u8 8),Z1029,Z1029⟩,⟨Z1837,Z5721,Z1837,Z1837⟩,⟨(R Z2675 u124 124),Z6969,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4004 u8 8),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1201,Z4951,Z1201,Z1201⟩,⟨Z2061,(R Z5819 u102 102),Z2061,Z2061⟩,⟨Z2856,(R (R Z7295 u16 16) u80 80),Z2856,Z2856⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z4472,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1411,Z5253,Z1411,Z1411⟩,⟨(R u107 Z2269 107),(R Z6346 u64 64),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u62 (R u45 Z3108 45) 62),(R (R Z7384 u16 16) u80 80),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨Z750,(R Z4632 u102 102),Z750,Z750⟩,⟨Z1605,(R Z5384 u42 42),Z1605,Z1605⟩,⟨(R u113 Z2508 113),(R Z6809 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3433,Z7507,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3793,Z7723,(R u65 Z69 65)⟩,⟨(R u87 Z1082 87),(R (R Z4865 u8 8) u124 124),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1882,Z5749,Z1882,Z1882⟩,⟨(R u113 Z2725 113),Z6997,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z318,(R Z4036 u8 8),Z318,Z318⟩,⟨(R Z1253 u86 86),Z5011,(R Z1253 u86 86),(R Z1253 u86 86)⟩,⟨(R Z2099 u102 102),(R Z5853 u42 42),(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨Z2878,(R (R (R Z7319 u16 16) u64 64) u80 80),Z2878,Z2878⟩⟩,⟨⟨(R u107 Z548 107),Z4516,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u90 Z1441 90),Z5276,(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u109 Z2313 109),(R Z6492 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3211,Z7407,Z3211,Z3211⟩⟩,⟨⟨(R u90 Z923 90),(R Z4692 u42 42),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1626,(R Z5412 u124 124),Z1626,Z1626⟩,⟨(R u49 Z2524 49),(R Z6849 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3500,Z7568,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3858,(R Z7776 u94 94),(R u65 Z130 65)⟩,⟨(R u22 Z1109 22),(R Z4884 u8 8),(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨Z1955,Z5773,Z1955,Z1955⟩,⟨Z2790,(R Z7030 u64 64),Z2790,Z2790⟩⟩,⟨⟨Z348,(R Z4100 u42 42),Z348,Z348⟩,⟨(R u90 Z1336 90),(R Z5032 u102 102),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u43 Z2213 43),Z6120,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u113 Z2921 113),(R (R Z7335 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z605,Z4554,Z605,Z605⟩,⟨Z1490,(R Z5302 u42 42),Z1490,Z1490⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6688 u64 64),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3298,(R Z7433 u64 64),Z3298,Z3298⟩⟩,⟨⟨(R u87 Z981 87),(R Z4746 u8 8),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R (R Z1674 u80 80) u94 94),Z5671,(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨(R u113 Z2558 113),(R (R Z6918 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3589,(R Z7598 u94 94),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3674,Z7647,(R u65 Z21 65)⟩,⟨Z1008,(R (R Z4793 u8 8) u42 42),Z1008,Z1008⟩,⟨(R Z1779 u102 102),(R Z5706 u124 124),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2648,(R Z6945 u64 64),Z2648,Z2648⟩⟩,⟨⟨Z185,Z3884,(R Z7829 u64 64),Z185⟩,⟨(R u87 Z1188 87),Z4932,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2044,(R Z5802 u42 42),Z2044,Z2044⟩,⟨(R u87 Z2831 87),(R Z7141 u94 94),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u65 Z449 65),Z4240,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1385,Z5201,Z1385,Z1385⟩,⟨(R u107 Z2237 107),(R (R Z6284 u16 16) u80 80),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u107 Z3042 107),(R (R (R Z7364 u16 16) u80 80) u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u78 Z702 78),(R Z4600 u42 42),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1579,Z5369,Z1579,Z1579⟩,⟨Z2482,Z6783,Z2482,Z2482⟩,⟨Z3353,(R Z7478 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3758,Z7674,(R u1 Z39 1)⟩,⟨Z1033,(R Z4852 u8 8),Z1033,Z1033⟩,⟨Z1853,(R Z5727 u102 102),Z1853,Z1853⟩,⟨(R Z2680 u124 124),(R Z6973 u94 94),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4009 u8 8),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1219,(R Z4994 u102 102),Z1219,Z1219⟩,⟨Z2080,(R (R Z5827 u42 42) u102 102),Z2080,Z2080⟩,⟨(R Z2865 u64 64),(R (R Z7300 u16 16) u80 80),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z4484 u102 102),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1419,Z5259,Z1419,Z1419⟩,⟨(R u107 Z2275 107),Z6392,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u109 Z3145 109),(R (R Z7389 u16 16) u80 80),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z775 u80 80),(R Z4648 u102 102),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u87 Z1609 87),(R Z5392 u102 102),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u113 Z2512 113),Z6819,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3439,Z7525,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3821,(R Z7737 u94 94),(R u1 Z89 1)⟩,⟨(R u22 Z1097 22),(R (R Z4870 u8 8) u42 42),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1887,Z5756,Z1887,Z1887⟩,⟨Z2746,(R Z7001 u94 94),Z2746,Z2746⟩⟩,⟨⟨Z330,(R Z4046 u8 8),Z330,Z330⟩,⟨(R Z1278 u26 26),(R Z5015 u42 42),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5859 u42 42),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2882,(R (R (R Z7323 u16 16) u80 80) u94 94),Z2882,Z2882⟩⟩,⟨⟨(R u107 Z557 107),(R Z4524 u102 102),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1447,Z5281,Z1447,Z1447⟩,⟨(R u109 Z2317 109),(R Z6568 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3236 u64 64),(R Z7414 u94 94),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R Z957 u23 23),Z4708,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R Z1646 u16 16),(R Z5655 u102 102),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u49 Z2528 49),(R Z6853 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3524,Z7572,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3862,(R (R Z7781 u64 64) u94 94),(R Z162 u8 8)⟩,⟨(R u22 Z1113 22),(R (R Z4889 u8 8) u42 42),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1964,(R Z5778 u42 42),Z1964,Z1964⟩,⟨(R Z2810 u23 23),(R Z7036 u64 64),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z386,(R Z4112 u124 124),Z386,Z386⟩,⟨(R u90 Z1347 90),Z5038,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u43 Z2218 43),(R (R Z6244 u16 16) u80 80),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u62 Z2947 62),(R (R Z7339 u16 16) u80 80),(R u62 Z2947 62),(R u62 Z2947 62)⟩⟩,⟨⟨Z615,(R Z4566 u42 42),Z615,Z615⟩,⟨Z1510,(R Z5307 u124 124),Z1510,Z1510⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6716,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R (R Z3311 u124 124) u126 126),Z7449,(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨Z991,(R Z4768 u8 8),Z991,Z991⟩,⟨Z1678,(R Z5677 u124 124),Z1678,Z1678⟩,⟨(R u49 Z2579 49),(R (R (R Z6923 u16 16) u80 80) u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3615,(R Z7602 u94 94),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3682,(R Z7653 u94 94),(R u65 Z25 65)⟩,⟨Z1018,(R Z4798 u8 8),Z1018,Z1018⟩,⟨Z1784,(R Z5711 u42 42),Z1784,Z1784⟩,⟨Z2652,Z6955,Z2652,Z2652⟩⟩,⟨⟨Z189,(R Z3973 u8 8),Z7837,Z189⟩,⟨(R u87 Z1192 87),Z4941,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2049,Z5807,Z2049,Z2049⟩,⟨Z2841,(R (R Z7176 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨(R (R (R Z482 u14 14) u26 26) u42 42),Z4272,(R (R (R Z482 u14 14) u26 26) u42 42),(R (R (R Z482 u14 14) u26 26) u42 42)⟩,⟨Z1395,(R Z5205 u124 124),Z1395,Z1395⟩,⟨(R u107 Z2241 107),Z6296,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3067,(R (R (R Z7368 u16 16) u80 80) u94 94),Z3067,Z3067⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R Z4610 u124 124),(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1588,Z5375,Z1588,Z1588⟩,⟨(R Z2486 u80 80),Z6789,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3385,Z7484,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3762,Z7679,(R u1 Z45 1)⟩,⟨Z1037,(R (R Z4856 u8 8) u124 124),Z1037,Z1037⟩,⟨Z1862,(R Z5732 u42 42),Z1862,Z1862⟩,⟨(R u49 Z2694 49),Z6979,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z244,(R (R Z4020 u8 8) u102 102),Z244,Z244⟩,⟨(R u87 Z1234 87),Z5002,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2084,(R (R Z5832 u102 102) u124 124),Z2084,Z2084⟩,⟨Z2869,(R (R Z7304 u16 16) u80 80),Z2869,Z2869⟩⟩,⟨⟨Z512,Z4496,Z512,Z512⟩,⟨Z1423,Z5263,Z1423,Z1423⟩,⟨(R u45 Z2300 45),Z6428,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3153 u126 126),(R (R (R Z7394 u16 16) u64 64) u80 80),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4664 u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u87 Z1613 87),Z5402,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u113 Z2516 113),Z6823,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3465,(R Z7534 u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3826,Z7754,(R u65 Z115 65)⟩,⟨(R u22 Z1101 22),(R Z4875 u8 8),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u45 Z1892 45),(R Z5761 u102 102),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u62 (R u22 Z2754 22) 62),(R Z7005 u94 94),(R u62 (R u22 Z2754 22) 62),(R u62 (R u22 Z2754 22) 62)⟩⟩,⟨⟨(R u87 Z334 87),Z4078,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u90 Z1284 90),Z5020,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5968 u16 16) u80 80),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2886,(R (R Z7327 u16 16) u80 80),Z2886,Z2886⟩⟩,⟨⟨Z579,Z4534,Z579,Z579⟩,⟨Z1456,(R Z5287 u102 102),Z1456,Z1456⟩,⟨(R u109 Z2323 109),(R (R Z6598 u64 64) u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3242,(R Z7422 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R Z962 u23 23),(R Z4735 u8 8),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5660 u124 124),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2550 113),Z6874,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3555,Z7576,Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z172,Z3868,(R (R Z7786 u64 64) u94 94),Z172⟩,⟨(R u87 Z1176 87),(R Z4894 u8 8),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1968,(R Z5783 u124 124),Z1968,Z1968⟩,⟨Z2816,(R (R Z7064 u16 16) u80 80),Z2816,Z2816⟩⟩,⟨⟨Z398,Z4210,Z398,Z398⟩,⟨(R (R u90 Z1354 90) u94 94),(R (R Z5044 u42 42) u124 124),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u43 Z2224 43),(R (R Z6256 u16 16) u80 80),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u90 Z2992 90),(R (R (R Z7344 u16 16) u80 80) u94 94),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u45 Z631 45),Z4571,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R Z1516 u94 94),Z5354,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6752,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3315 u124 124),(R Z7455 u94 94),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨Z995,(R Z4775 u8 8),Z995,Z995⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5683 u102 102),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2605 113),(R (R Z6928 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3620,(R Z7611 u64 64),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3691,(R Z7657 u94 94),(R u65 Z29 65)⟩,⟨Z1023,(R (R Z4843 u8 8) u42 42),Z1023,Z1023⟩,⟨(R u107 Z1818 107),Z5716,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2661,(R Z6962 u94 94),Z2661,Z2661⟩⟩,⟨⟨Z193,(R Z3982 u8 8),(R Z7845 u64 64),Z193⟩,⟨(R u87 Z1197 87),(R Z4946 u42 42),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2054,Z5813,Z2054,Z2054⟩,⟨Z2847,Z7234,Z2847,Z2847⟩⟩,⟨⟨(R u90 Z488 90),Z4294,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1407,Z5249,Z1407,Z1407⟩,⟨(R u43 Z2249 43),(R Z6314 u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3076,(R (R Z7375 u16 16) u80 80),Z3076,Z3076⟩⟩,⟨⟨Z724,(R (R Z4626 u42 42) u102 102),Z724,Z724⟩,⟨Z1601,(R Z5379 u124 124),Z1601,Z1601⟩,⟨(R u49 Z2496 49),Z6801,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3413,Z7502,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3767,(R Z7684 u64 64),(R u65 Z65 65)⟩,⟨Z1041,(R Z4861 u8 8),Z1041,Z1041⟩,⟨Z1875,(R Z5742 u42 42),Z1875,Z1875⟩,⟨(R u113 Z2714 113),(R Z6992 u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u78 Z284 78),(R (R Z4027 u8 8) u42 42),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1244,(R Z5006 u42 42),Z1244,Z1244⟩,⟨Z2094,(R Z5839 u42 42),Z2094,Z2094⟩,⟨Z2874,(R (R Z7310 u16 16) u80 80),Z2874,Z2874⟩⟩,⟨⟨(R u43 Z531 43),Z4512,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1433,Z5270,Z1433,Z1433⟩,⟨(R u45 Z2309 45),(R Z6460 u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R (R u62 Z3180 62) u64 64),Z7401,(R (R u62 Z3180 62) u64 64),(R (R u62 Z3180 62) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4678 u42 42),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1617,(R Z5407 u42 42),Z1617,Z1617⟩,⟨(R u113 Z2520 113),(R Z6828 u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3493,Z7553,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3831,(R Z7765 u64 64),(R u65 Z125 65)⟩,⟨(R u22 Z1105 22),(R (R Z4879 u8 8) u102 102),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R u109 Z1931 109),(R Z5767 u102 102),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R (R Z2784 u86 86) u102 102) u126 126),Z7012,(R (R (R Z2784 u86 86) u102 102) u126 126),(R (R (R Z2784 u86 86) u102 102) u126 126)⟩⟩,⟨⟨(R u87 Z342 87),(R Z4090 u102 102),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1293,(R Z5026 u124 124),Z1293,Z1293⟩,⟨Z2204,Z6012,Z2204,Z2204⟩,⟨Z2890,(R (R (R Z7331 u16 16) u64 64) u80 80),Z2890,Z2890⟩⟩,⟨⟨Z589,Z4540,Z589,Z589⟩,⟨Z1468,(R Z5292 u42 42),Z1468,Z1468⟩,⟨(R u109 Z2327 109),Z6629,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3260,Z7428,Z3260,Z3260⟩⟩,⟨⟨Z970,(R Z4742 u8 8),Z970,Z970⟩,⟨Z1660,(R Z5666 u42 42),Z1660,Z1660⟩,⟨(R u113 Z2554 113),Z6891,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3575,Z7593,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z176,Z3876,(R Z7791 u94 94),Z176⟩,⟨(R u87 Z1180 87),(R Z4900 u8 8),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2017,(R Z5791 u102 102),Z2017,Z2017⟩,⟨(R u87 Z2820 87),Z7078,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R Z403 u80 80),Z4218,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R (R u90 Z1358 90) u94 94),Z5050,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u107 Z2228 107),(R (R Z6264 u16 16) u80 80),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u43 Z3005 43),(R (R (R Z7353 u16 16) u80 80) u94 94),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4576,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u62 Z1523 62),Z5358,(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6767 u16 16) u80 80),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3325,(R (R Z7460 u64 64) u94 94),Z3325,Z3325⟩⟩,⟨⟨Z999,(R (R Z4781 u8 8) u124 124),Z999,Z999⟩,⟨Z1743,(R Z5693 u42 42),Z1743,Z1743⟩,⟨Z2628,Z6934,Z2628,Z2628⟩,⟨Z3637,Z7619,Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3656,Z7639,(R u1 Z18 1)⟩,⟨Z1004,(R Z4790 u8 8),Z1004,Z1004⟩,⟨Z1771,(R Z5699 u124 124),Z1771,Z1771⟩,⟨Z2645,Z6941,Z2645,Z2645⟩⟩,⟨⟨Z181,Z3881,(R Z7807 u64 64),Z181⟩,⟨(R u87 Z1185 87),Z4928,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2035,Z5797,Z2035,Z2035⟩,⟨(R u87 Z2828 87),(R Z7128 u94 94),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4232 u42 42),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1365,Z5197,Z1365,Z1365⟩,⟨(R u107 Z2234 107),(R (R Z6277 u16 16) u80 80),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u43 Z3018 43),(R (R (R Z7361 u16 16) u64 64) u80 80),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4597 u42 42),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1575,(R Z5365 u102 102),Z1575,Z1575⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6775 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3337,(R Z7473 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3735,Z7668,(R u1 Z36 1)⟩,⟨Z1030,(R Z4849 u8 8),Z1030,Z1030⟩,⟨Z1847,(R Z5722 u124 124),Z1847,Z1847⟩,⟨(R Z2676 u124 124),(R Z6970 u64 64),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4005 u8 8),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u22 Z1212 22),Z4991,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2063,(R (R Z5823 u42 42) u102 102),Z2063,Z2063⟩,⟨Z2859,(R (R Z7297 u16 16) u80 80),Z2859,Z2859⟩⟩,⟨⟨(R u78 Z498 78),Z4474,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1412,Z5254,Z1412,Z1412⟩,⟨(R u107 Z2270 107),(R Z6348 u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u62 (R u45 Z3115 45) 62),(R (R Z7385 u16 16) u80 80),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4636 u102 102),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u87 Z1606 87),Z5385,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2509 113),Z6811,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3434,Z7508,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3794,(R Z7734 u94 94),(R u65 Z70 65)⟩,⟨(R u87 Z1083 87),(R Z4867 u8 8),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1884,(R Z5751 u124 124),Z1884,Z1884⟩,⟨(R u113 Z2726 113),Z6998,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R (R Z4038 u8 8) u124 124),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨Z1254,Z5012,Z1254,Z1254⟩,⟨Z2100,(R (R Z5854 u42 42) u124 124),Z2100,Z2100⟩,⟨Z2879,(R (R Z7320 u16 16) u80 80),Z2879,Z2879⟩⟩,⟨⟨(R u107 Z551 107),Z4518,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u90 Z1442 90),Z5278,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u109 Z2314 109),Z6513,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3232 u64 64),(R Z7410 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u90 Z924 90),Z4694,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1627,Z5414,Z1627,Z1627⟩,⟨(R u49 Z2525 49),(R Z6850 u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3501,(R Z7569 u94 94),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z139,Z3859,(R Z7777 u94 94),Z139⟩,⟨(R u22 Z1110 22),(R Z4885 u8 8),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z1956,(R Z5774 u42 42),Z1956,Z1956⟩,⟨Z2793,Z7031,Z2793,Z2793⟩⟩,⟨⟨Z380,Z4102,Z380,Z380⟩,⟨(R u90 Z1337 90),(R (R Z5033 u102 102) u124 124),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u43 Z2214 43),(R (R Z6236 u16 16) u80 80),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u113 Z2928 113),(R (R Z7336 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z612 u80 80),Z4556,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1503,Z5303,Z1503,Z1503⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z6698 u64 64),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3299,(R Z7444 u94 94),Z3299,Z3299⟩⟩,⟨⟨Z986,(R Z4747 u8 8),Z986,Z986⟩,⟨(R (R Z1675 u80 80) u94 94),(R Z5672 u102 102),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨Z2574,(R (R Z6919 u16 16) u80 80),Z2574,Z2574⟩,⟨Z3591,(R Z7599 u94 94),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3675,Z7648,(R u65 Z22 65)⟩,⟨Z1009,(R Z4794 u8 8),Z1009,Z1009⟩,⟨(R Z1780 u102 102),Z5708,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2649,Z6947,Z2649,Z2649⟩⟩,⟨⟨Z186,Z3885,Z7833,Z186⟩,⟨(R u87 Z1189 87),Z4933,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2046,(R Z5803 u42 42),Z2046,Z2046⟩,⟨(R u87 Z2833 87),(R (R Z7144 u64 64) u94 94),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z455,(R Z4244 u124 124),Z455,Z455⟩,⟨Z1388,(R Z5202 u42 42),Z1388,Z1388⟩,⟨(R u107 Z2238 107),(R (R (R Z6289 u16 16) u64 64) u80 80),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3044 107),(R (R (R Z7365 u16 16) u80 80) u94 94),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u78 Z715 78),Z4602,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1582,(R Z5370 u124 124),Z1582,Z1582⟩,⟨(R Z2483 u80 80),(R Z6784 u94 94),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3357,Z7479,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3759,Z7675,(R u1 Z42 1)⟩,⟨Z1034,(R (R Z4853 u8 8) u42 42),Z1034,Z1034⟩,⟨Z1856,(R Z5728 u102 102),Z1856,Z1856⟩,⟨Z2681,Z6975,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z233 65),(R Z4010 u8 8),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1226 u8 8) u23 23),(R Z4996 u42 42),(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨Z2081,(R Z5828 u102 102),Z2081,Z2081⟩,⟨(R Z2866 u64 64),(R (R Z7301 u16 16) u80 80),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u78 Z503 78),Z4488,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1420,(R Z5260 u102 102),Z1420,Z1420⟩,⟨(R u107 Z2277 107),(R Z6400 u64 64),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u109 Z3147 109),(R (R (R Z7391 u16 16) u64 64) u80 80),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z776,(R Z4652 u42 42),Z776,Z776⟩,⟨Z1610,(R Z5393 u102 102),Z1610,Z1610⟩,⟨(R u113 Z2513 113),(R Z6820 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3460,Z7526,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3823,(R Z7738 u94 94),(R u1 Z91 1)⟩,⟨(R u22 Z1098 22),(R Z4871 u8 8),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1888,Z5757,Z1888,Z1888⟩,⟨(R u62 Z2748 62),(R Z7002 u94 94),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z331,(R Z4048 u8 8),Z331,Z331⟩,⟨(R Z1279 u26 26),Z5016,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5861 u42 42) u124 124),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2883,(R (R Z7324 u16 16) u80 80),Z2883,Z2883⟩⟩,⟨⟨(R u107 Z558 107),Z4528,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u90 Z1450 90),(R Z5282 u124 124),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u109 Z2320 109),(R Z6581 u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3238,Z7417,Z3238,Z3238⟩⟩,⟨⟨(R Z958 u23 23),(R Z4712 u124 124),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R Z1647 u64 64),(R Z5657 u42 42),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u49 Z2530 49),(R (R Z6855 u64 64) u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3525,Z7573,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3863,(R Z7782 u94 94),(R Z163 u8 8)⟩,⟨(R u22 Z1114 22),(R (R Z4890 u8 8) u42 42),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1965,Z5779,Z1965,Z1965⟩,⟨(R Z2811 u23 23),(R (R Z7053 u16 16) u80 80),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨Z391,Z4120,Z391,Z391⟩,⟨(R u90 Z1348 90),Z5041,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u43 Z2221 43),(R (R Z6246 u16 16) u80 80),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u62 Z2957 62),(R (R Z7340 u16 16) u80 80),(R u62 Z2957 62),(R u62 Z2957 62)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4568 u42 42),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1513 u94 94),Z5309,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6721,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R (R Z3312 u124 124) u126 126),(R Z7452 u64 64),(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨Z992,(R Z4772 u8 8),Z992,Z992⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5679,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2588 49),(R (R Z6924 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3616,(R Z7603 u94 94),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3683,(R Z7654 u94 94),(R u65 Z26 65)⟩,⟨Z1019,(R Z4838 u8 8),Z1019,Z1019⟩,⟨(R u43 Z1789 43),Z5712,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2653,Z6959,Z2653,Z2653⟩⟩,⟨⟨Z190,(R Z3974 u8 8),(R Z7839 u64 64),Z190⟩,⟨(R u87 Z1193 87),Z4942,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2050,(R Z5808 u124 124),Z2050,Z2050⟩,⟨Z2843,(R (R (R Z7179 u16 16) u80 80) u94 94),Z2843,Z2843⟩⟩,⟨⟨(R (R (R Z484 u14 14) u26 26) u42 42),Z4276,(R (R (R Z484 u14 14) u26 26) u42 42),(R (R (R Z484 u14 14) u26 26) u42 42)⟩,⟨Z1397,Z5207,Z1397,Z1397⟩,⟨Z2242,Z6300,Z2242,Z2242⟩,⟨(R Z3073 u64 64),(R (R (R (R Z7369 u16 16) u64 64) u80 80) u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R (R u78 Z721 78) u80 80) u94 94),(R Z4612 u124 124),(R (R (R u78 Z721 78) u80 80) u94 94),(R (R (R u78 Z721 78) u80 80) u94 94)⟩,⟨Z1591,(R Z5376 u42 42),Z1591,Z1591⟩,⟨(R u49 Z2490 49),(R Z6792 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3388,(R Z7485 u64 64),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3763,(R Z7681 u64 64),(R u65 Z62 65)⟩,⟨Z1038,(R Z4858 u8 8),Z1038,Z1038⟩,⟨Z1867,(R Z5738 u42 42),Z1867,Z1867⟩,⟨(R u113 Z2708 113),Z6980,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z247,(R Z4024 u8 8),Z247,Z247⟩,⟨(R u87 Z1235 87),Z5003,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2085,(R Z5834 u102 102),Z2085,Z2085⟩,⟨Z2870,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2870,Z2870⟩⟩,⟨⟨(R u43 Z519 43),Z4498,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1430,Z5264,Z1430,Z1430⟩,⟨(R u45 Z2301 45),Z6440,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u62 Z3165 62),(R (R (R Z7396 u16 16) u64 64) u80 80),(R u62 Z3165 62),(R u62 Z3165 62)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4672,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1614,(R Z5403 u42 42),Z1614,Z1614⟩,⟨(R u113 Z2517 113),Z6824,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3467,(R Z7535 u94 94),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3828,Z7755,(R u65 Z116 65)⟩,⟨(R u22 Z1102 22),(R (R Z4876 u8 8) u102 102),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u45 Z1898 45),(R (R Z5762 u42 42) u102 102),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R (R Z2781 u102 102) u126 126),(R Z7006 u94 94),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨Z335,Z4080,Z335,Z335⟩,⟨(R u90 Z1286 90),(R Z5021 u102 102),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2201,Z5972,Z2201,Z2201⟩,⟨Z2887,(R (R Z7328 u16 16) u80 80),Z2887,Z2887⟩⟩,⟨⟨(R Z586 u16 16),Z4536,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1464 u124 124),(R Z5288 u102 102),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2324 109),(R (R Z6600 u64 64) u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3244,Z7424,Z3244,Z3244⟩⟩,⟨⟨(R u87 Z967 87),(R Z4739 u8 8),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R (R Z1651 u16 16) u64 64),Z5662,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2551 113),Z6878,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3560,(R Z7577 u64 64),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z173,Z3873,(R Z7787 u94 94),Z173⟩,⟨(R u87 Z1177 87),(R (R Z4895 u8 8) u124 124),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1969,Z5785,Z1969,Z1969⟩,⟨(R u87 Z2817 87),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R Z400 u80 80),Z4212,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z5046 u42 42),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u43 Z2225 43),(R (R (R Z6257 u16 16) u80 80) u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R Z7345 u16 16) u80 80),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u45 Z633 45),Z4572,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R Z1517 u94 94),(R Z5355 u102 102),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6764 u16 16) u80 80),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R (R Z3316 u124 124) u126 126),(R Z7456 u94 94),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨Z996,(R (R Z4778 u8 8) u42 42),Z996,Z996⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5686 u102 102),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2616 113),(R (R (R Z6931 u16 16) u64 64) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3632,Z7612,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3716,(R Z7658 u94 94),(R u65 Z30 65)⟩,⟨Z1026,(R Z4844 u8 8),Z1026,Z1026⟩,⟨(R u107 Z1819 107),(R Z5717 u102 102),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2666,Z6966,Z2666,Z2666⟩⟩,⟨⟨(R u1 Z195 1),(R Z3984 u8 8),(R Z7850 u64 64),(R u1 Z195 1)⟩,⟨(R u87 Z1198 87),Z4947,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2055,(R Z5815 u124 124),Z2055,Z2055⟩,⟨Z2850,Z7253,Z2850,Z2850⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4300,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1408,(R Z5250 u102 102),Z1408,Z1408⟩,⟨(R u43 Z2250 43),(R Z6316 u94 94),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z3077 u64 64),(R (R (R Z7376 u16 16) u64 64) u80 80),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4627 u42 42) u102 102),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1602,Z5381,Z1602,Z1602⟩,⟨(R u49 Z2505 49),Z6802,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3417,(R Z7503 u94 94),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3769,(R Z7686 u64 64),(R u65 Z66 65)⟩,⟨Z1042,(R (R Z4862 u8 8) u42 42),Z1042,Z1042⟩,⟨Z1876,Z5743,Z1876,Z1876⟩,⟨(R u113 Z2718 113),Z6994,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z4028 u8 8) u42 42),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1245,Z5007,Z1245,Z1245⟩,⟨Z2095,(R (R Z5840 u42 42) u124 124),Z2095,Z2095⟩,⟨Z2875,(R (R (R Z7311 u16 16) u80 80) u94 94),Z2875,Z2875⟩⟩,⟨⟨(R u107 Z542 107),Z4513,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1435 u26 26),(R Z5271 u42 42),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u45 Z2310 45),Z6477,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R (R u62 Z3181 62) u64 64),(R Z7402 u94 94),(R (R u62 Z3181 62) u64 64),(R (R u62 Z3181 62) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4680 u42 42),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u87 Z1618 87),Z5408,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2521 113),(R Z6839 u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3495,Z7557,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3842,(R Z7769 u94 94),(R u65 Z126 65)⟩,⟨(R u22 Z1106 22),(R (R (R Z4880 u8 8) u102 102) u124 124),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨(R Z1939 u102 102),(R Z5768 u42 42),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R (R (R Z2785 u86 86) u102 102) u126 126),Z7023,(R (R (R Z2785 u86 86) u102 102) u126 126),(R (R (R Z2785 u86 86) u102 102) u126 126)⟩⟩,⟨⟨(R u87 Z343 87),(R Z4092 u102 102),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1296,Z5028,Z1296,Z1296⟩,⟨Z2205,Z6020,Z2205,Z2205⟩,⟨Z2891,(R (R Z7332 u16 16) u80 80),Z2891,Z2891⟩⟩,⟨⟨(R Z590 u16 16),(R Z4542 u124 124),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1471,(R Z5298 u42 42),Z1471,Z1471⟩,⟨(R u109 Z2328 109),Z6673,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3261,Z7429,Z3261,Z3261⟩⟩,⟨⟨Z971,(R (R Z4743 u8 8) u102 102),Z971,Z971⟩,⟨Z1669,Z5667,Z1669,Z1669⟩,⟨(R u113 Z2555 113),(R Z6892 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3578,Z7595,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z177,Z3877,(R Z7792 u94 94),Z177⟩,⟨(R u87 Z1181 87),(R (R Z4902 u8 8) u124 124),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2018,(R Z5792 u102 102),Z2018,Z2018⟩,⟨Z2821,(R Z7081 u64 64),Z2821,Z2821⟩⟩,⟨⟨(R Z404 u80 80),Z4220,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R (R u90 Z1359 90) u94 94),(R Z5051 u124 124),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u107 Z2229 107),(R (R Z6265 u16 16) u80 80),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u43 Z3007 43),(R (R Z7354 u16 16) u80 80),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4580 u124 124),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u62 (R u22 Z1528 22) 62),(R Z5360 u124 124),(R u62 (R u22 Z1528 22) 62),(R u62 (R u22 Z1528 22) 62)⟩,⟨Z2435,(R (R Z6769 u16 16) u80 80),Z2435,Z2435⟩,⟨Z3326,Z7464,Z3326,Z3326⟩⟩,⟨⟨Z1000,(R Z4783 u8 8),Z1000,Z1000⟩,⟨Z1744,(R Z5694 u42 42),Z1744,Z1744⟩,⟨Z2633,Z6936,Z2633,Z2633⟩,⟨Z3639,Z7623,Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3658,(R Z7643 u94 94),(R u65 Z19 65)⟩,⟨Z1005,(R (R Z4791 u8 8) u102 102),Z1005,Z1005⟩,⟨Z1772,Z5701,Z1772,Z1772⟩,⟨Z2646,Z6942,Z2646,Z2646⟩⟩,⟨⟨Z182,Z3882,(R Z7814 u64 64),Z182⟩,⟨(R u87 Z1186 87),(R Z4929 u102 102),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2038,Z5798,Z2038,Z2038⟩,⟨(R u87 Z2829 87),Z7133,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u65 Z440 65),Z4236,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1383,Z5198,Z1383,Z1383⟩,⟨(R u107 Z2235 107),(R (R Z6278 u16 16) u80 80),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u107 Z3037 107),(R (R (R Z7362 u16 16) u80 80) u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4598 u42 42),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1576,(R Z5367 u42 42),Z1576,Z1576⟩,⟨(R (R Z2460 u16 16) u64 64),Z6779,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3339,Z7474,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3739,(R Z7672 u64 64),(R u1 Z37 1)⟩,⟨Z1031,(R Z4850 u8 8),Z1031,Z1031⟩,⟨Z1849,Z5724,Z1849,Z1849⟩,⟨(R Z2678 u124 124),Z6971,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4006 u8 8),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u22 Z1214 22),Z4992,(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2066,(R (R Z5824 u42 42) u102 102),Z2066,Z2066⟩,⟨(R Z2861 u64 64),(R (R (R Z7298 u16 16) u80 80) u94 94),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u90 Z499 90),Z4476,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1413,Z5257,Z1413,Z1413⟩,⟨(R u107 Z2272 107),Z6356,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u45 Z3121 45),(R (R (R Z7387 u16 16) u64 64) u80 80),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4640 u102 102) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u87 Z1607 87),(R Z5387 u124 124),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u113 Z2510 113),Z6812,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3436,(R Z7511 u64 64),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3799,(R Z7735 u94 94),(R u65 Z71 65)⟩,⟨(R Z1093 u86 86),(R (R Z4868 u8 8) u102 102),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1885,(R Z5753 u102 102),Z1885,Z1885⟩,⟨Z2734,Z6999,Z2734,Z2734⟩⟩,⟨⟨Z328,(R (R Z4039 u8 8) u124 124),Z328,Z328⟩,⟨(R Z1275 u26 26),(R Z5013 u102 102),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R Z2101 u102 102),(R Z5856 u42 42),(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨Z2880,(R (R Z7321 u16 16) u80 80),Z2880,Z2880⟩⟩,⟨⟨(R u107 Z554 107),Z4520,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1444,(R Z5279 u42 42),Z1444,Z1444⟩,⟨(R u109 Z2315 109),Z6518,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3234 u64 64),Z7411,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z932 u86 86),Z4696,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1630,Z5653,Z1630,Z1630⟩,⟨(R u49 Z2526 49),(R Z6851 u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3505,Z7570,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z141,Z3860,(R Z7778 u94 94),Z141⟩,⟨(R u22 Z1111 22),(R (R Z4886 u8 8) u124 124),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1959,(R Z5775 u42 42),Z1959,Z1959⟩,⟨Z2795,Z7032,Z2795,Z2795⟩⟩,⟨⟨Z382,Z4104,Z382,Z382⟩,⟨(R u90 Z1341 90),(R Z5035 u102 102),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u43 Z2216 43),(R (R Z6240 u16 16) u80 80),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2942,(R (R Z7337 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R Z613 u80 80),(R Z4560 u102 102),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1506,(R Z5304 u124 124),Z1506,Z1506⟩,⟨(R u109 Z2356 109),(R Z6708 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3300,Z7447,Z3300,Z3300⟩⟩,⟨⟨Z989,(R (R Z4748 u8 8) u124 124),Z989,Z989⟩,⟨(R Z1676 u80 80),(R Z5674 u42 42),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u49 Z2576 49),(R (R Z6920 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3613,(R Z7600 u94 94),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3677,(R Z7651 u64 64),(R u65 Z23 65)⟩,⟨Z1016,(R Z4795 u8 8),Z1016,Z1016⟩,⟨Z1781,(R Z5709 u102 102),Z1781,Z1781⟩,⟨Z2650,Z6949,Z2650,Z2650⟩⟩,⟨⟨Z187,Z3886,Z7834,Z187⟩,⟨(R u87 Z1190 87),Z4936,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2047,(R (R Z5804 u42 42) u124 124),Z2047,Z2047⟩,⟨Z2834,(R Z7169 u64 64),Z2834,Z2834⟩⟩,⟨⟨Z459,Z4252,Z459,Z459⟩,⟨Z1391,Z5203,Z1391,Z1391⟩,⟨(R u107 Z2239 107),(R (R (R Z6290 u16 16) u64 64) u80 80),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3045 107),(R (R (R Z7366 u16 16) u80 80) u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R (R (R u78 Z718 78) u80 80) u94 94),Z4604,(R (R (R u78 Z718 78) u80 80) u94 94),(R (R (R u78 Z718 78) u80 80) u94 94)⟩,⟨Z1584,Z5372,Z1584,Z1584⟩,⟨(R Z2484 u80 80),Z6786,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3359,(R Z7482 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3760,(R Z7677 u64 64),(R u1 Z43 1)⟩,⟨Z1035,(R Z4854 u8 8),Z1035,Z1035⟩,⟨Z1858,(R (R Z5729 u102 102) u124 124),Z1858,Z1858⟩,⟨(R u49 Z2682 49),Z6977,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4012 u8 8),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1232 87),Z4997,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2082,(R (R Z5829 u102 102) u124 124),Z2082,Z2082⟩,⟨Z2867,(R (R Z7302 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z4492 u42 42),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1421,Z5261,Z1421,Z1421⟩,⟨(R Z2294 u124 124),Z6404,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R u109 Z3150 109),(R (R Z7392 u16 16) u80 80),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4656,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1611,(R (R Z5394 u102 102) u124 124),Z1611,Z1611⟩,⟨(R u113 Z2514 113),Z6821,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3462,Z7527,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3824,(R (R Z7740 u64 64) u94 94),(R u1 Z92 1)⟩,⟨(R u22 Z1099 22),(R Z4872 u8 8),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1889,(R Z5758 u124 124),Z1889,Z1889⟩,⟨(R u62 (R u22 Z2749 22) 62),(R Z7003 u94 94),(R u62 (R u22 Z2749 22) 62),(R u62 (R u22 Z2749 22) 62)⟩⟩,⟨⟨(R u87 Z332 87),Z4056,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u90 Z1281 90),Z5017,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5863 u124 124),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2884,(R (R Z7325 u16 16) u80 80),Z2884,Z2884⟩⟩,⟨⟨Z559,(R Z4529 u42 42),Z559,Z559⟩,⟨(R u90 Z1451 90),Z5284,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u109 Z2321 109),(R Z6586 u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3239,Z7418,Z3239,Z3239⟩⟩,⟨⟨(R Z959 u23 23),(R Z4728 u124 124),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R (R Z1648 u16 16) u64 64),Z5658,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2532 49),Z6869,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3545,Z7574,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3864,(R Z7783 u94 94),(R Z164 u8 8)⟩,⟨(R u22 Z1115 22),(R (R (R Z4891 u8 8) u42 42) u124 124),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z1966,(R Z5780 u124 124),Z1966,Z1966⟩,⟨(R Z2812 u23 23),(R (R Z7056 u16 16) u80 80),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨Z392,Z4206,Z392,Z392⟩,⟨(R u90 Z1349 90),(R Z5042 u42 42),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u43 Z2222 43),(R (R Z6248 u16 16) u80 80),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R (R Z2970 u26 26) u42 42),(R (R Z7341 u16 16) u80 80),(R (R Z2970 u26 26) u42 42),(R (R Z2970 u26 26) u42 42)⟩⟩,⟨⟨(R Z617 u80 80),Z4569,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1514 u94 94),Z5352,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6722 u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R (R Z3313 u124 124) u126 126),(R Z7453 u94 94),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨Z993,(R Z4773 u8 8),Z993,Z993⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5681 u42 42) u102 102),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2602 113),(R (R Z6926 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3618,(R (R Z7604 u64 64) u94 94),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3684,(R Z7655 u94 94),(R u65 Z27 65)⟩,⟨Z1020,(R Z4839 u8 8),Z1020,Z1020⟩,⟨Z1807,Z5713,Z1807,Z1807⟩,⟨Z2654,Z6960,Z2654,Z2654⟩⟩,⟨⟨Z191,(R Z3975 u8 8),Z7843,Z191⟩,⟨(R u87 Z1195 87),Z4943,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2051,Z5810,Z2051,Z2051⟩,⟨Z2844,(R (R Z7184 u16 16) u80 80),Z2844,Z2844⟩⟩,⟨⟨(R (R (R Z485 u14 14) u26 26) u42 42),Z4280,(R (R (R Z485 u14 14) u26 26) u42 42),(R (R (R Z485 u14 14) u26 26) u42 42)⟩,⟨Z1398,Z5247,Z1398,Z1398⟩,⟨(R u43 Z2247 43),Z6302,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3074 u64 64),(R (R Z7372 u16 16) u80 80),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R u78 Z722 78) u94 94),(R Z4624 u102 102),(R (R u78 Z722 78) u94 94),(R (R u78 Z722 78) u94 94)⟩,⟨Z1599,Z5377,Z1599,Z1599⟩,⟨(R u49 Z2491 49),Z6794,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3390,(R Z7487 u64 64),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3764,Z7682,(R u65 Z63 65)⟩,⟨Z1039,(R Z4859 u8 8),Z1039,Z1039⟩,⟨Z1869,(R Z5739 u42 42),Z1869,Z1869⟩,⟨(R u113 Z2712 113),(R Z6981 u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R (R Z4025 u8 8) u42 42),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R u87 Z1236 87),(R Z5004 u102 102),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2092,(R (R Z5836 u102 102) u124 124),Z2092,Z2092⟩,⟨Z2871,(R (R Z7307 u16 16) u80 80),Z2871,Z2871⟩⟩,⟨⟨(R u43 Z522 43),Z4500,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1431,Z5267,Z1431,Z1431⟩,⟨(R u45 Z2306 45),(R Z6448 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u62 Z3176 62),(R (R (R Z7397 u16 16) u64 64) u80 80),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4674 u42 42),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u87 Z1615 87),(R Z5404 u42 42),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2518 113),Z6825,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3488,(R (R Z7538 u64 64) u94 94),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3829,Z7759,(R u65 Z117 65)⟩,⟨(R u22 Z1103 22),(R (R (R Z4877 u8 8) u42 42) u102 102),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨(R u45 Z1899 45),(R Z5763 u102 102),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R (R Z2782 u86 86) u126 126),(R Z7007 u94 94),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨(R u87 Z336 87),Z4082,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u90 Z1287 90),(R Z5023 u42 42),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2202,Z5976,Z2202,Z2202⟩,⟨Z2888,(R (R Z7329 u16 16) u80 80),Z2888,Z2888⟩⟩,⟨⟨(R Z587 u16 16),Z4537,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1466,(R (R Z5289 u102 102) u124 124),Z1466,Z1466⟩,⟨(R u109 Z2325 109),Z6609,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3246,(R Z7425 u94 94),Z3246,Z3246⟩⟩,⟨⟨(R u87 Z968 87),(R Z4740 u8 8),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1656,(R Z5664 u102 102),Z1656,Z1656⟩,⟨(R u113 Z2552 113),(R Z6880 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3572,Z7584,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z174,Z3874,(R Z7788 u94 94),Z174⟩,⟨(R u87 Z1178 87),(R Z4897 u8 8),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1996,(R Z5789 u102 102),Z1996,Z1996⟩,⟨Z2818,Z7069,Z2818,Z2818⟩⟩,⟨⟨(R Z401 u80 80),Z4214,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R (R u90 Z1356 90) u94 94),Z5047,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u107 Z2226 107),(R (R (R Z6258 u16 16) u80 80) u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2999,(R (R Z7349 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u45 Z634 45),Z4573,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1518,Z5356,Z1518,Z1518⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6765 u16 16) u80 80),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3317,(R Z7457 u94 94),Z3317,Z3317⟩⟩,⟨⟨Z997,(R Z4779 u8 8),Z997,Z997⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5687 u42 42),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2617 113),Z6932,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3633,Z7613,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3719,(R (R Z7659 u64 64) u94 94),(R u65 Z32 65)⟩,⟨Z1027,(R Z4845 u8 8),Z1027,Z1027⟩,⟨(R u107 Z1827 107),(R Z5719 u42 42),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2667,Z6967,Z2667,Z2667⟩⟩,⟨⟨(R u1 Z206 1),(R Z3988 u8 8),(R Z7851 u64 64),(R u1 Z206 1)⟩,⟨(R u87 Z1199 87),Z4948,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2057,(R (R Z5817 u42 42) u102 102),Z2057,Z2057⟩,⟨Z2852,(R (R Z7293 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨(R u78 Z492 78),(R Z4304 u124 124),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1409,Z5251,Z1409,Z1409⟩,⟨(R u43 Z2251 43),Z6332,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z3078 u64 64),(R (R Z7379 u16 16) u80 80),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4628 u42 42) u102 102),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u87 Z1603 87),(R Z5382 u102 102),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u113 Z2506 113),(R Z6805 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3418,Z7505,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3773,(R Z7701 u94 94),(R u65 Z67 65)⟩,⟨(R u22 Z1051 22),(R Z4863 u8 8),(R u22 Z1051 22),(R u22 Z1051 22)⟩,⟨Z1880,(R Z5744 u124 124),Z1880,Z1880⟩,⟨(R u113 Z2719 113),Z6995,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z300,(R Z4032 u8 8),Z300,Z300⟩,⟨Z1246,Z5008,Z1246,Z1246⟩,⟨(R Z2096 u102 102),(R Z5842 u42 42),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2876,(R (R Z7315 u16 16) u80 80),Z2876,Z2876⟩⟩,⟨⟨(R u107 Z545 107),Z4514,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1437 u26 26),Z5272,(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u45 Z2311 45),Z6478,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R (R u62 Z3182 62) u64 64),Z7405,(R (R u62 Z3182 62) u64 64),(R (R u62 Z3182 62) u64 64)⟩⟩,⟨⟨Z883,(R (R Z4682 u42 42) u124 124),Z883,Z883⟩,⟨Z1621,(R Z5409 u124 124),Z1621,Z1621⟩,⟨Z2522,Z6843,Z2522,Z2522⟩,⟨Z3496,(R Z7563 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3847,(R Z7772 u94 94),(R u65 Z127 65)⟩,⟨(R u22 Z1107 22),(R (R Z4882 u8 8) u102 102),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1944,Z5769,Z1944,Z1944⟩,⟨(R (R (R Z2786 u86 86) u102 102) u126 126),(R Z7026 u64 64),(R (R (R Z2786 u86 86) u102 102) u126 126),(R (R (R Z2786 u86 86) u102 102) u126 126)⟩⟩,⟨⟨(R u87 Z345 87),Z4096,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1306,(R (R Z5030 u42 42) u102 102),Z1306,Z1306⟩,⟨Z2206,(R Z6028 u64 64),Z2206,Z2206⟩,⟨Z2892,(R (R Z7333 u16 16) u80 80),Z2892,Z2892⟩⟩,⟨⟨(R Z591 u16 16),(R Z4544 u124 124),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1477,(R Z5299 u42 42),Z1477,Z1477⟩,⟨Z2329,Z6680,Z2329,Z2329⟩,⟨Z3262,Z7430,Z3262,Z3262⟩⟩,⟨⟨(R u87 Z979 87),(R Z4744 u8 8),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R (R Z1672 u80 80) u94 94),Z5668,(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u113 Z2556 113),Z6897,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3581,(R Z7596 u64 64),Z3581,Z3581⟩⟩⟩,⟨⟨⟨Z178,Z3878,(R (R Z7793 u64 64) u94 94),Z178⟩,⟨(R u87 Z1182 87),Z4921,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2020,(R (R Z5793 u102 102) u124 124),Z2020,Z2020⟩,⟨(R u87 Z2822 87),(R Z7098 u94 94),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R Z405 u80 80),(R Z4224 u102 102),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1360,Z5053,Z1360,Z1360⟩,⟨(R u107 Z2230 107),(R (R Z6269 u16 16) u80 80),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u43 Z3009 43),(R (R Z7356 u16 16) u80 80),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4588,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u62 (R u22 Z1534 22) 62),Z5362,(R u62 (R u22 Z1534 22) 62),(R u62 (R u22 Z1534 22) 62)⟩,⟨(R Z2456 u64 64),(R (R (R Z6770 u16 16) u80 80) u94 94),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3327,(R Z7467 u64 64),Z3327,Z3327⟩⟩,⟨⟨Z1001,(R Z4787 u8 8),Z1001,Z1001⟩,⟨Z1754,(R (R Z5695 u42 42) u124 124),Z1754,Z1754⟩,⟨Z2636,(R Z6937 u94 94),Z2636,Z2636⟩,⟨Z3641,(R Z7626 u64 64),Z3641,Z3641⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31774 ok31774)
