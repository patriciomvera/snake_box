import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s11174 : Store4 := (node (node (node (node (node (lf 1106053) (lf 954873085387358340) (lf 3293473) (lf 1062950674377408524)) (node (lf 3691241495) (lf 2023641) (lf 92368641425448) (lf 1044931877553012784)) (node (lf 97318121824421) (lf 7047258181) (lf 92367298854952) (lf 97318121824421)) (node (lf 3288719401) (lf 7315726417) (lf 123153624596556) (lf 3288719401))) (node (node (lf 2617368583) (lf 128106595147973) (lf 3391821) (lf 1071934784022216718)) (node (lf 1261716) (lf 15101272217) (lf 123154966773836) (lf 8560226100085774745656)) (node (lf 8560118009301034123428) (lf 15638257831) (lf 954857687056285740) (lf 8560118009301034123428)) (node (lf 134152767963284) (lf 66528306077753) (lf 129756532932668) (lf 134152767963284))) (node (node (lf 7379454317793767399556) (lf 61028331806735) (lf 3252619) (lf 828752495416639524)) (node (lf 1466531) (lf 1843421) (lf 8264979098121896673304) (lf 1099008059235991612)) (node (lf 33538124898317) (lf 16040960235) (lf 8322482222) (lf 33538124898317)) (node (lf 12953526455) (lf 8523849849) (lf 8560117987306438590472) (lf 12953526455))) (node (node (lf 927828394254614662) (lf 123709085573321) (lf 109964250021960) (lf 1062940778772791334)) (node (lf 26940786663461) (lf 1892581) (lf 86869740716062) (lf 26940786663461)) (node (lf 96768634470564) (lf 8523735119) (lf 105561438388288) (lf 96768634470564)) (node (lf 140200551866551) (lf 794689) (lf 90163980304396) (lf 140200551866551)))) (node (node (node (lf 872488965) (lf 5302198343) (lf 3211559) (lf 127550328635404)) (node (lf 3825410069) (lf 2023575) (lf 9664692270) (lf 8707746005082144538672)) (node (lf 97318121824393) (lf 15906709733) (lf 1008898683830009896) (lf 97318121824393)) (node (lf 106114751733905) (lf 860209) (lf 1008919574282502222) (lf 106114751733905))) (node (node (lf 11208417415) (lf 128107668971721) (lf 3440975) (lf 8707691946493453205524)) (node (lf 86441664369572064459407374) (lf 1810635) (lf 116557897203796) (lf 9003074058645175894072)) (node (lf 1053944578930204834) (lf 15503777959) (lf 94566322470956) (lf 1053944578930204834)) (node (lf 105015777091751) (lf 17114816747) (lf 6272559592575707807752) (lf 105015777091751))) (node (node (lf 11476787339) (lf 8191291231262545068174) (lf 3416479) (lf 1044925280483246116)) (node (lf 11611218085) (lf 1843423) (lf 900803496411463704) (lf 9003074085033454960744)) (node (lf 26941055082509) (lf 16040943787) (lf 954863184882860086) (lf 26941055082509)) (node (lf 33539064487979) (lf 8523817057) (lf 1071931485487333384) (lf 33539064487979))) (node (node (lf 96766755192968) (lf 123159329751184) (lf 116561319788628) (lf 8707655929791062081578)) (node (lf 26940786663433) (lf 1925351) (lf 1144001175227432990) (lf 26940786663433)) (node (lf 129754184655012) (lf 139654017663182) (lf 954868682440998976) (lf 129754184655012)) (node (lf 4362575929) (lf 3211529) (lf 91263491948556) (lf 4362575929)))) (node (node (node (lf 10000343173) (lf 1646665) (lf 3195179) (lf 738668408241160206)) (node (lf 828746454143238280) (lf 8120901717) (lf 1008911879311720512) (lf 8707691962986127622194)) (node (lf 97318121808009) (lf 15906676901) (lf 819749698503360556) (lf 97318121808009)) (node (lf 8929061901273685835922) (lf 13724918087124272316500) (lf 1008922872817385556) (lf 8929061901273685835922))) (node (node (lf 40134926082057) (lf 8560262142083443753096) (lf 3473749) (lf 8560036937906308562980)) (node (lf 6510092313) (lf 2056403) (lf 9664692344) (lf 1062957271447273532)) (node (lf 1417261) (lf 7047028777) (lf 1008911876090232878) (lf 1417261)) (node (lf 9076626847213796245654) (lf 8389500989) (lf 6493992579054663139336) (lf 9076626847213796245654))) (node (node (lf 1207006482449645572) (lf 1712209) (lf 116561319952468) (lf 765703200144965670)) (node (lf 88859811120685952419553314) (lf 1843297) (lf 954846691940007960) (lf 88859811120685952419553314)) (node (lf 59926672416781) (lf 8389500973) (lf 100063880609846) (lf 59926672416781)) (node (lf 1423205656265465900) (lf 8389599329) (lf 9003074032256896827400) (lf 1423205656265465900))) (node (node (lf 1220629) (lf 1744981) (lf 837753103238774808) (lf 9002839863767970807850)) (node (lf 57727112241161) (lf 1925315) (lf 1008898681950552104) (lf 57727112241161)) (node (lf 34637770743847) (lf 7449976913) (lf 1144019866925072448) (lf 34637770743847)) (node (lf 106115624272048) (lf 3244301) (lf 93462515236876) (lf 106115624272048)))) (node (node (node (lf 13221666949) (lf 57729796874249) (lf 3227973) (lf 792711603769704462)) (node (lf 1302683) (lf 5973286937) (lf 1008916277358231624) (lf 1062950674377441336)) (node (lf 128104447385737) (lf 7047274535) (lf 900814491796176940) (lf 128104447385737)) (node (lf 12416491669) (lf 17114783927) (lf 123153624793184) (lf 12416491669))) (node (node (lf 84122371432581) (lf 44535388872717) (lf 3514795) (lf 8707628904894762926116)) (node (lf 352291) (lf 9224371956932425629850) (lf 756688308335345688) (lf 1062977062656868412)) (node (lf 59926672416811) (lf 1049465172316979368) (lf 8053686318) (lf 59926672416811)) (node (lf 66524279136297) (lf 1148555360443678942) (lf 8560036922513145774088) (lf 66524279136297))) (node (node (lf 113809185431691) (lf 6510223439) (lf 107213927448620) (lf 828753594928267302)) (node (lf 1035927981128999074) (lf 123709958095064) (lf 83571206193176) (lf 1035927981128999074)) (node (lf 59927477723149) (lf 130307833233580) (lf 102262903865402) (lf 59927477723149)) (node (lf 106115691405471) (lf 8389402689) (lf 1071934784021839884) (lf 106115691405471))) (node (node (lf 14295408773) (lf 8117540287063797563540) (lf 86871083253790) (lf 1062942977796046890)) (node (lf 57728185999397) (lf 1597603) (lf 900812289551695912) (lf 57728185999397)) (node (lf 61026049810447) (lf 909393) (lf 109959485259848) (lf 61026049810447)) (node (lf 565315) (lf 3375385) (lf 1062946276330831884) (lf 565315))))) (node (node (node (node (lf 1138821) (lf 1026930679425286276) (lf 3195173) (lf 1098979471933243404)) (node (lf 6715326495144419672198) (lf 1777815) (lf 94567664648236) (lf 1062946276330930224)) (node (lf 101716168335525) (lf 7047258149) (lf 927833890268758056) (lf 101716168335525)) (node (lf 106114751766697) (lf 893009) (lf 8322482252) (lf 106114751766697))) (node (node (lf 10134560903) (lf 114912455614601) (lf 3457357) (lf 8781713106670514438158)) (node (lf 1802394) (lf 104576584825608356753915930) (lf 9664659532) (lf 8707800052675719594040)) (node (lf 8560118009301034123400) (lf 16040911047) (lf 954857687324721196) (lf 8560118009301034123400)) (node (lf 31339772796967) (lf 8121032761) (lf 129757338239036) (lf 31339772796967))) (node (node (lf 1006739467) (lf 100949364644900102929465414) (lf 3449251) (lf 8707691955289546227748)) (node (lf 1351717) (lf 1810645) (lf 837753101628162072) (lf 8707800059272789360708)) (node (lf 59927477723179) (lf 16846266603) (lf 139646433427502) (lf 59927477723179)) (node (lf 12953526441) (lf 1040509) (lf 8707691939896383438856) (lf 12953526441))) (node (node (lf 97316511015049) (lf 114912858284177) (lf 13087211596) (lf 1071947978161750054)) (node (lf 31338833174565) (lf 1925349) (lf 1008893186003435550) (lf 31338833174565)) (node (lf 1062946280693907620) (lf 140203773452495) (lf 927847084408291392) (lf 1062946280693907620)) (node (lf 864796144299327646) (lf 3219847) (lf 936838887815544844) (lf 864796144299327646)))) (node (node (node (lf 2483101701) (lf 13893181639) (lf 3227943) (lf 129749620326412)) (node (lf 3825410057) (lf 9076798002143725928598) (lf 100065222787126) (lf 8707908134668730171440)) (node (lf 128104984289447) (lf 16443580645) (lf 9371954888128416448552) (lf 128104984289447)) (node (lf 105564995944616) (lf 663601) (lf 113258020143182) (lf 105564995944616))) (node (node (lf 13356032135) (lf 119311039013001) (lf 3457359) (lf 1062930883168141332)) (node (lf 999903581552459926) (lf 2056413) (lf 116557897236564) (lf 1062953972912341052)) (node (lf 1053936882281627786) (lf 1908841) (lf 1144008871808794668) (lf 1053936882281627786)) (node (lf 101717107859607) (lf 17114816699) (lf 666607515668217864) (lf 101717107859607))) (node (node (lf 11476885643) (lf 8781650092566125297806) (lf 3383707) (lf 1062939679261163556)) (node (lf 15369314469) (lf 1827023) (lf 83570937397272) (lf 15369314469)) (node (lf 59926672416805) (lf 16846250155) (lf 1008906380142968886) (lf 59926672416805)) (node (lf 105015911276715) (lf 1040481) (lf 1098953083654209544) (lf 105015911276715))) (node (node (lf 114361021636750) (lf 123159329702032) (lf 123158389522528) (lf 828755793951522858)) (node (lf 57727649128487) (lf 1990887) (lf 774711502937882664) (lf 57727649128487)) (node (lf 26941189316623) (lf 139654017630414) (lf 1008911877701107776) (lf 26941189316623)) (node (lf 532541) (lf 3293449) (lf 1071947978161569804) (lf 532541)))) (node (node (node (lf 11074084997) (lf 57729796874309) (lf 3506487) (lf 747675607495917582)) (node (lf 972878684850667656) (lf 5973385241) (lf 105562780926016) (lf 1062947375842558002)) (node (lf 128104984289445) (lf 16443547845) (lf 864785694508711980) (lf 128104984289445)) (node (lf 12416606357) (lf 134706416615636) (lf 116556555026516) (lf 12416606357))) (node (node (lf 9740061028098481635332) (lf 1663051) (lf 3359063) (lf 6494019616045590200356)) (node (lf 158336117375000) (lf 1728667) (lf 139647641436280) (lf 1044949469739221052)) (node (lf 26941055131685) (lf 108807751456828358694338600) (lf 105561169854510) (lf 26941055131685)) (node (lf 9076653869361651826838) (lf 68727329366077) (lf 8560027915313891016712) (lf 9076653869361651826838))) (node (node (lf 1171471) (lf 44535523156041) (lf 13087408248) (lf 792724797909237798)) (node (lf 88859811084653856798556166) (lf 794705) (lf 1008889887468552216) (lf 88859811084653856798556166)) (node (lf 33538124849165) (lf 7315497005) (lf 927843785873408058) (lf 33538124849165)) (node (lf 1564735) (lf 8389599297) (lf 747675606019325964) (lf 1564735))) (node (node (lf 1253525) (lf 102762974726248130400632900) (lf 83572548370456) (lf 855777391849996330)) (node (lf 26940786647049) (lf 1925283) (lf 92367298609192) (lf 26940786647049)) (node (lf 25841409253391) (lf 909417) (lf 1144019866925105216) (lf 25841409253391)) (node (lf 12953567416) (lf 3211535) (lf 936842186350477324) (lf 12953567416)))) (node (node (node (lf 13221798021) (lf 99135754527527676485877828) (lf 3408201) (lf 8707655914397899292686)) (node (lf 1269907) (lf 8120901657) (lf 109960827437128) (lf 1098979471933276216)) (node (lf 128105521225897) (lf 7449927719) (lf 1008900880974053420) (lf 128105521225897)) (node (lf 16443023509) (lf 8121147497) (lf 1144037459111116896) (lf 16443023509))) (node (node (lf 92919001391241) (lf 59928551661581) (lf 3309929) (lf 792723698397610020)) (node (lf 1351843) (lf 6241820749) (lf 774702706844860440) (lf 1071984262045827132)) (node (lf 33538124898341) (lf 128108541313192) (lf 123153356161070) (lf 33538124898341)) (node (lf 66524279136281) (lf 1148555360443547838) (lf 6789167505832317108232) (lf 66524279136281))) (node (node (lf 113809185431687) (lf 5436448841) (lf 107215269593152) (lf 855775192826740774)) (node (lf 1035920284480454790) (lf 123709958095056) (lf 1143997876692516888) (lf 1035920284480454790)) (node (lf 97318390292645) (lf 15906717868) (lf 900825486644019264) (lf 97318390292645)) (node (lf 140200686117051) (lf 991329) (lf 765702099425329164) (lf 140200686117051))) (node (node (lf 1745045) (lf 9003002018649834406036) (lf 86871083286558) (lf 1071950177185005610)) (node (lf 57727112224777) (lf 8929278100447367282850) (lf 900812292504485928) (lf 57727112224777)) (node (lf 34637770711055) (lf 909361) (lf 1144024264971583560) (lf 34637770711055)) (node (lf 1614019) (lf 3408153) (lf 1071953475719790604) (lf 1614019))))) (node (node (node (node (lf 1138823) (lf 8412670170696942895236) (lf 3227941) (lf 104457765879820)) (node (lf 1253401) (lf 2023635) (lf 94567664681004) (lf 1071953475719888944)) (node (lf 92919941079177) (lf 7852564549) (lf 954855488033030184) (lf 92919941079177)) (node (lf 97318390276241) (lf 892977) (lf 139646433427532) (lf 97318390276241))) (node (node (lf 11208302727) (lf 128107668906181) (lf 3359055) (lf 6789167512429386874900)) (node (lf 1802388) (lf 1827037) (lf 9664692300) (lf 8707908139066776682552)) (node (lf 90068884478223274941366282) (lf 16040911015) (lf 1008900882584829996) (lf 90068884478223274941366282)) (node (lf 34638441930791) (lf 8389615675) (lf 1044909887320064008) (lf 34638441930791))) (node (node (lf 2885787659) (lf 131405666967695) (lf 3187075) (lf 855774093315112996)) (node (lf 88255274378863047984037892) (lf 778319) (lf 864774699392434200) (lf 8707908145663846449220)) (node (lf 59926403964941) (lf 15906726091) (lf 900819989354315830) (lf 59926403964941)) (node (lf 12953526425) (lf 8523849825) (lf 8781478916191355863048) (lf 12953526425))) (node (node (lf 114910844559503) (lf 123709085573265) (lf 13087244364) (lf 8781713119864653971494)) (node (lf 22542605918217) (lf 1876163) (lf 86869741076510) (lf 22542605918217)) (node (lf 129754184655018) (lf 139654017663206) (lf 927847084676726848) (lf 129754184655018)) (node (lf 1144019871287689374) (lf 3252619) (lf 1062939679260966924) (lf 1144019871287689374)))) (node (node (node (lf 2483134469) (lf 15503843527) (lf 3309863) (lf 130849266171916)) (node (lf 84628054252196339615170568) (lf 6510288981) (lf 100065222819894) (lf 8781695110963702595632)) (node (lf 101716168335497) (lf 15638241477) (lf 92367299215400) (lf 101716168335497)) (node (lf 97318323159184) (lf 7852679219) (lf 1144027563506466894) (lf 97318323159184))) (node (node (lf 7305658333200028598407) (lf 128107132035209) (lf 3375445) (lf 6494001601647080685604)) (node (lf 4362330137) (lf 1810587) (lf 123154966970464) (lf 1071961172301299772)) (node (lf 8633913990596238000266) (lf 8121032777) (lf 1144008871808827436) (lf 8633913990596238000266)) (node (lf 135802102669479) (lf 8389566573) (lf 8707529810309797806088) (lf 135802102669479))) (node (node (lf 13624500363) (lf 8781650092566125265038) (lf 109964250185800) (lf 1071946878650122276)) (node (lf 8412490009117514285188) (lf 2089183) (lf 83571205832728) (lf 8412490009117514285188)) (node (lf 33538393350157) (lf 15772246187) (lf 1008906380411404342) (lf 33538393350157)) (node (lf 1126004372998078618) (lf 1040449) (lf 8560172030501967134728) (lf 1126004372998078618))) (node (node (lf 10134659219) (lf 696403) (lf 123158389555296) (lf 8560118005998136262698)) (node (lf 31338833174537) (lf 1892547) (lf 774711503206318120) (lf 31338833174537)) (node (lf 61026184060967) (lf 7449976937) (lf 1008911877969543232) (lf 61026184060967)) (node (lf 4362543153) (lf 3178765) (lf 792726996127137804) (lf 4362543153)))) (node (node (node (lf 13221568645) (lf 44535120437257) (lf 3309885) (lf 8707610878401625505806)) (node (lf 972878684850651272) (lf 8120967257) (lf 105562780958784) (lf 882806686598266936)) (node (lf 101716168319113) (lf 16443547813) (lf 864785694777147436) (lf 101716168319113)) (node (lf 12013838485) (lf 2023543) (lf 1144030862041350228) (lf 12013838485))) (node (node (lf 9740205143286557491204) (lf 5302231115) (lf 3359067) (lf 765702100633337892)) (node (lf 303139) (lf 1663131) (lf 139647641436284) (lf 1062963868517138492)) (node (lf 33538393350187) (lf 128108541542600) (lf 105561438289966) (lf 33538393350187)) (node (lf 1515577) (lf 2089087) (lf 6494001586253917896712) (lf 1515577))) (node (node (lf 9961448981879698046982) (lf 5436465229) (lf 13087408252) (lf 8560081975002093977638)) (node (lf 88859811120682653817520134) (lf 1013431976714764496) (lf 1008889887736987672) (lf 88859811120682653817520134)) (node (lf 59927477723173) (lf 15906717924) (lf 1008908579166224442) (lf 59927477723173)) (node (lf 34638576148511) (lf 1024097) (lf 792711602964119564) (lf 34638576148511))) (node (node (lf 10268876933) (lf 102762089264516544363790356) (lf 83572548403224) (lf 936842186350624810)) (node (lf 57727649128485) (lf 1990851) (lf 819747499480105000) (lf 57727649128485)) (node (lf 61026049810471) (lf 7449944145) (lf 109959216463944) (lf 61026049810471)) (node (lf 12953567408) (lf 3244303) (lf 1062942977795899404) (lf 12953567408)))) (node (node (node (lf 1006706695) (lf 99135164195684672269221896) (lf 3424585) (lf 1044913185855340558)) (node (lf 1269899) (lf 15101272277) (lf 109960827469896) (lf 8560172056890246201400)) (node (lf 128104984289417) (lf 16040927463) (lf 94566053675052) (lf 128104984289417)) (node (lf 101167016476820) (lf 8121131113) (lf 1144037459111149664) (lf 101167016476820))) (node (node (lf 7379454317793297612932) (lf 100344827939109294114947140) (lf 3482023) (lf 8560081973902582349860)) (node (lf 1368227) (lf 8389369941) (lf 774702707113295896) (lf 1099005860212703292)) (node (lf 24741897609229) (lf 128108407095464) (lf 123153624596526) (lf 24741897609229)) (node (lf 35737953443865) (lf 1148555359906676926) (lf 8560081958509419560968) (lf 35737953443865))) (node (node (lf 927828394321764490) (lf 6510223437) (lf 107215269625920) (lf 936839987327369254)) (node (lf 1035927981061849222) (lf 123709958062288) (lf 1143997876692549656) (lf 1035927981061849222)) (node (lf 130304007577771) (lf 15906668716) (lf 900825486912454720) (lf 130304007577771)) (node (lf 140200686117047) (lf 991297) (lf 792723697592205324) (lf 140200686117047))) (node (node (lf 2080579607) (lf 103367511432038938879508502) (lf 900812294115098664) (lf 9003056036550084984874)) (node (lf 57727649128457) (lf 1876069) (lf 900812292772921384) (lf 57727649128457)) (node (lf 61027123585063) (lf 7449747505) (lf 1144024264971616328) (lf 61027123585063)) (node (lf 46734412161093) (lf 3490073) (lf 101159096745996) (lf 46734412161093))))) (node (node (node (node (lf 7158066364012550996100) (lf 1026937276495052932) (lf 3162407) (lf 114354578489356)) (node (lf 1677893641) (lf 2023623) (lf 9664659502) (lf 8560172052492199690288)) (node (lf 128104447402149) (lf 7852564517) (lf 1008898683561574440) (lf 128104447402149)) (node (lf 106114751766673) (lf 860241) (lf 139646433460300) (lf 106114751766673))) (node (node (lf 11208351879) (lf 128106595131529) (lf 3408207) (lf 828743699323617300)) (node (lf 4228112399) (lf 1810643) (lf 1008919575893114958) (lf 9003056044246666379320)) (node (lf 837764100167843978) (lf 16577781927) (lf 1008900882853265452) (lf 837764100167843978)) (node (lf 93696104730989123407757334) (lf 17114816755) (lf 6789041405042750504968) (lf 93696104730989123407757334))) (node (node (lf 2885804043) (lf 8781650092566125297862) (lf 3219847) (lf 936838887815741476)) (node (lf 10773348921001831055364) (lf 778271) (lf 864774699660869656) (lf 8781713156148537688168)) (node (lf 33538393350181) (lf 15906726059) (lf 100063880249398) (lf 33538393350181)) (node (lf 864792845495894168) (lf 1040505) (lf 1062924286098374664) (lf 864792845495894168))) (node (node (lf 114910844559497) (lf 123709085524113) (lf 116561319755860) (lf 792726996932493354)) (node (lf 57727112241189) (lf 1876131) (lf 1144001175227400222) (lf 57727112241189)) (node (lf 129753983303844) (lf 131407344877774) (lf 954868682172563520) (lf 129753983303844)) (node (lf 1581121) (lf 3178761) (lf 792724797103849484) (lf 1581121)))) (node (node (node (lf 4630618117) (lf 13893165191) (lf 3162411) (lf 1099005860212703244)) (node (lf 84122774184073) (lf 5973385289) (lf 1008908580776837178) (lf 8781713125362212110384)) (node (lf 101716705222821) (lf 15638241445) (lf 819749698234925100) (lf 101716705222821)) (node (lf 105564995911824) (lf 68727597867093) (lf 1144027563506499662) (lf 105564995911824))) (node (node (lf 1122313) (lf 8560226109437932765320) (lf 3391829) (lf 747687702123823140)) (node (lf 6509813785) (lf 1826971) (lf 123154967003232) (lf 1044942872669356092)) (node (lf 1053944578863022218) (lf 8121032745) (lf 105558217064494) (lf 1053944578863022218)) (node (lf 105015642742935) (lf 8389566525) (lf 6125057697579801018376) (lf 105015642742935))) (node (node (lf 1206988890263601156) (lf 8781650092016033906830) (lf 13087408204) (lf 8560172045895129923620)) (node (lf 30239724216359) (lf 1826975) (lf 8265096191712208519192) (lf 30239724216359)) (node (lf 59927477755949) (lf 8389501005) (lf 9371954895824997842998) (lf 59927477755949)) (node (lf 68723570860077) (lf 1024121) (lf 8707908112678497615880) (lf 68723570860077))) (node (node (lf 12013707411) (lf 1745107) (lf 13087244408) (lf 8707691958588081111082)) (node (lf 57728185999399) (lf 1990891) (lf 864783491727212584) (lf 57728185999399)) (node (lf 61026184060943) (lf 909421) (lf 105561438748736) (lf 61026184060943)) (node (lf 106115691389105) (lf 3195149) (lf 828755793682972684) (lf 106115691389105)))) (node (node (node (lf 11074183301) (lf 57729259970569) (lf 3195205) (lf 765690006005432334)) (node (lf 3959676955) (lf 6510288921) (lf 109960827076680) (lf 1044936275599523896)) (node (lf 128105521160357) (lf 15369543845) (lf 900814491527741484) (lf 128105521160357)) (node (lf 16443138213) (lf 17114783975) (lf 1144030862041382996) (lf 16443138213))) (node (node (lf 9740205152082650513412) (lf 13893197963) (lf 3318163) (lf 7674611236765148987428)) (node (lf 319523) (lf 2056347) (lf 711652312061558808) (lf 1071971067906097212)) (node (lf 26941055131661) (lf 128108541542568) (lf 113254932774958) (lf 26941055131661)) (node (lf 31339772715033) (lf 140204310388927) (lf 6789149491433807593480) (lf 31339772715033))) (node (node (lf 9961593105863866925062) (lf 5436465225) (lf 107213658980392) (lf 8707655927592038826022)) (node (lf 819747502366670982) (lf 1013431976714764496) (lf 9371954879332323426328) (lf 819747502366670982)) (node (lf 59926403915789) (lf 130307833233580) (lf 1008908579434659898) (lf 59926403915789)) (node (lf 106115691405495) (lf 1024065) (lf 78069352218636) (lf 106115691405495))) (node (node (lf 1220741) (lf 9003002018649834406084) (lf 837756401773658142) (lf 1044928579018129450)) (node (lf 31338833158153) (lf 1990819) (lf 8265006128515753967656) (lf 31338833158153)) (node (lf 61027123585067) (lf 7449944113) (lf 1008916275747618888) (lf 61027123585067)) (node (lf 12953518256) (lf 3293455) (lf 96761050169356) (lf 12953518256)))) (node (node (node (lf 2617319431) (lf 99135754527527676485861384) (lf 3375437) (lf 1062927584633257998)) (node (lf 1532059) (lf 15101272265) (lf 113259361976396) (lf 8707746009480191049784)) (node (lf 6789194545579406164104) (lf 16577798375) (lf 94566322110508) (lf 6789194545579406164104)) (node (lf 134152768077988) (lf 8121131065) (lf 139646433460344) (lf 134152768077988))) (node (node (lf 7379454317793767399558) (lf 1695823) (lf 3195253) (lf 8707655926492527198244)) (node (lf 1400995) (lf 15101305045) (lf 819738703387082776) (lf 1071986461069115452)) (node (lf 59926403964965) (lf 7449960491) (lf 1144037459110920238) (lf 59926403964965)) (node (lf 66524816023593) (lf 1148553160883421374) (lf 828737102253850632) (lf 66524816023593))) (node (node (lf 927828394321764486) (lf 6510223433) (lf 109964249989192) (lf 1044926379994873894)) (node (lf 1384489) (lf 876647) (lf 864777998195752990) (lf 1384489)) (node (lf 130304007577765) (lf 1957999) (lf 105561169952832) (lf 130304007577765)) (node (lf 140200686117023) (lf 8120967233) (lf 828752495148040204) (lf 140200686117023))) (node (node (lf 3691192343) (lf 1777863) (lf 92368641392680) (lf 936845484885508144)) (node (lf 57728185999369) (lf 7852597349) (lf 92367030419496) (lf 57728185999369)) (node (lf 61026049777679) (lf 893033) (lf 123153356161100) (lf 61026049777679)) (node (lf 97926681079912863791333380) (lf 3359007) (lf 1044936275599491084) (lf 97926681079912863791333380))))))
set_option maxRecDepth 524288 in
private def p11174 : Prog := (q (q (ReplayFast.packedGroup 6 0x4ee09d81908187030c09f81550c7111ae07e85bd0c7a039432a423785f608dc23583d508dd1a8e15b80a288db077c0f9446b85f611ac11bc3db079e11b202cc059046e092213cc2bf04f11a860248647869204aa238c1cf08e114fe29f83cb078e14ea092c1270252000c32340b7816e0492323c2e3019918de18781190c5b004c0664543864a036229fc54307b614fa303c02701ad17ce01280d686bb009419080da80670074019404f86ba013a152c01f0549178e19280da8b6b007c06a4419804205fc152412183860482157c08b00650a9618d80d28513012416d41af80e6028205ec3250179023e15782a5014501b6047806c801f003c0fc841900a1037614483b907760c940d780dc8b670d041aa40118046023c00845b18bee18ec0ab86828b5f05a409441818302033c32a40fd8b6203d407580fd0b5d16c62d880fb01ce16d22d8c62d0b610686275832f0b650046008803c827704ec323813d0c0d04ee0a0813b0bc5064633a85f302a618da037c1a100de064209fc6a10d4617c409f85e08d47051437c46a18c16192c09e86788c731a840a081530c711a862fa813b0bc9123e07380eb0c7511de350837f0d4511c62478471015e11da37cc1570c691bde1a481288c5b03c431646d5864a1b52156c2bf053a1bb213bc2cf077e0e5c13b420f85c60d9a052c09f014501e616180790149028605082ad0149016e107805b04911bd6122826886c3096c11a820906c118ce13282ca899f060c1ad43a781561bb41408283074d0fc61e384ce81570ab415581df01560fc2267c3cf09690fc60ef83ba86bb0d741f84083810618cc267866702a617b2319c1330292051c2f844cf827604f42fb4083810618ec2ee81410c65020e04185db029a18d225bc1330296051c33c429b827604fc3414083826e04d42f0406d80da020a14ac2950535101e15d8235085e0dfc203407f810201fc25b429b85220a6c267429789a20a5c2c8427583fa09d2379c47308f202bc25646f1851e101a377c27707711b8e1ed86e2839b0eac0e64527879e149a371c3d50a511b8616086ec8daf08d415142438412090a36ac02701b9024e01d8092843f07f415d821f04e91b3603d827881570a24055444b87560eea223c20b0491110600a8200887f0b04133440783fa09d411e8407086110be15d81fd085e09d221ec07b0725108610d842104790c4e1898202886f0b04165443587320eea121c23504850d861b08242846302fc36a4047816e011a0ffc0bf088103a60748230824b03c436640d3816e034a05cc0b9024907e60fc81fe84e709b413940a9858e02a2121c2c50485108e223843e882f111c20b4403888e100a203c43d08450a8e22582a2880310dc20043f7886e0fda1f5c43707d50a8e21a82a281ab02dc06a43bd859a101a1b5c0bf0dc102f605e86d685af02fc16b4369859a0daa16dc0bf06d1033605d80cc81bb02f406e4127817e049a165c2c905b5036e05e80da81b302f406c40d7817a035a13cc26f04f108060fd8200840707ec10142498596092216ec2c905b904be05f812e825302fc094412b817e04aa125c2cb0495091e1658246849f0b2c12743b9859a0ee2167c2cd07790646060819081570b3c05543bb859a0eea1dfc2cd077d173e05e86e2825b02fc096451582b6173a289c513079e145221cc2c105b30b2414f82d885d70bac19b4407872e101a210c4390841110e1878338885f10bc10d441d8886107213ac26d04e91bb616482d88dd702ec0cf46e983fa086a0f0c2cd03c1109616482a105b10ff6225842483c307841fe405d848a0172276c2c1014510ce1608073014909f6225843304f913ae27583cf09d911261608098885710f42154445838a024213dc26f04f50e9e16681df07760adc055427787520e9c17d404184de09da01fc03f0002010204cc0990145087e10f842f885e10e6224841a87f710bc22483fa880f0c741dc4329806e101c22283e6864f0ca4193828a86cb0d241b243fd87560e641dd41a588720ff2063c309066d02d605a80c681a3069418d80d08dcf012c15c4441864a0d2422080dc8dcb0c8408583368dc70c8408586d6808f011c0b9812484f70afc13d40d1816a038c0be80d08dc3012409546df8086013a36ec34106ad0fbe22383ee87c70f8c1f7804e8db70c8419b46d9863a0ce236bc02701b51b5606b80d9000a0ba409746d3888a101a205c31d066d0f961f2840a86870d0c1a282b88da31024208c4470821173e08080bb0da2033417082e30b9d1b46000800301b60ba409546cf83f6006c18b8202840b07ec00d83170409081e0fd801b062e081a207c445081d173e06d8441800a04aa20cc3f108821062202c0bb00360c5c066435d88821012096c34d009a04b21adc35b05c60d721ffc0b9004205cc069405f88960ffa02ec05d000a017a2d2c5cd0b9e08ec2d246cd803e0c6406945b389d60cc428b433d8246047c18783348677070c0fb42d780920d1c097426785920a7c13382d6849b0cf4170833a846303ac07085b2844b0b2c1264221844a0884145422f86920d9a04dc23104fe08ba003c09b013a001a365c449085d0b5614f82c904c21b2c15482d4849b082c12646cb84160b24130824886d70eac1de4369869204ba04ac36b05d20da2048c095050602421b8c37506e21ae2062c0b50189) (q (ReplayFast.packedGroup 6 0x4240e84237846e1a341bf868e846f0dbc1b9868a80670024019410587320c7a009c01302090136026834c83cf0aec37841d1804a178a0ddc1bb0cca05bc30a41bb82da05ac31141b382a206cc0b6816b0bb106ce2f5816f0ba504fe2f385fb02fe175206bc6570d1e05fc30d4041827e010406b40b3878e02ca0d0c1470031030e0618018827f0bc417a82f905da0b9411b40d781ae0f741eb846e81af035c22d41238062173206bc3cf08b9030e061813e81670f6c28540938c060e8c307409182b603f2036c28f07f609d201dc03b0c4e022c2d5403b8112021c2df40198076006403683cf0a5901b61e3803b803214ac1e1852880330ffc0d9840f016600ec2948483087e0ab41ad851d080210541a781fd0d3e0064220809108a212ea01dc1bb081e02cc21f82ad09f6100420a81fd01ae12f415084250556048c12683bd031200ec049806d0679048e059840f087e0ab4048842505560a840d9869d0342062401d809300da048a048c0190882024206bc40f087e1004156841509f607f40d980b3085a13ac12681a10062035a0ddc3cf090906ce20781bb036609e424141b38376103c0e882a10976079c05981b30a1e06dc2758189090506ce1418281086a077422981b3075213720e8c6e1081d06ee05981bb09ce07420ddc40f037610cc25e44fb879e147a27bc281077110a613c8366843710a41ce821a89cf07740f944b78b8a16ec0bc85a6885b06240f3c0b303ed006600c82008167103c25b842d0166079c21981c6816710b416086e1059608a405944bd879e12f2059c2ad082a0b0416c840103420b2c21982d109d6113c05983cf0976147401884e6882b14841e785228803145c1e78518816702cc28f41d18a1e0f3c28840b389d607f435781d1082a100427380310165139e128838f043d135e0fe85cc896f12dc0e0851287f70fec04644b787ae0f74294442d83860ffa207c6e30a4e14921ffc51307ba144c1eb85288723007c18c80f101a909c6138839081fb004c07e41f9801208e40fc43fd84ea10b41fe824283f30c040fc40478da6103c1ff82df008d129e33b865f02e618721c0c3db094d0c4e198849a860f0c4c12b83310ae902d618380b4863f07841a586f70771088618f822104990dc61c083710d660db435a43818d6e1aec1c086be8267135c25b81330ccd135e31d864b027218d2255c3a3073e1af2254c3cf0a7907660ec81f288ff0a0437640ab89560f3c2544099815602621e0c3c108fe14ec1e9853088ff0f641e885328783150429e83df0a690a6626b84d50782134a09fc13f0c7205640a185da845308a4126425788fe13fc0d784b903aa141c21f84fb053209e415685030a0a08241c782568983075427b83dd0a0d0f161e7854c83ab0f6c1ea850c8153139c1e284e4809301240934081812e02040ea80a8829700740a4c009006d051e0a384c0820b0094082803c828f052c2d681470292182a2d6c14b0bf2054c2d8414b82aa055c0a585f6898316b426085dd02b216c2260c14f098116b631f85e5029a192a1a5c34b025111960f08399025e0d2c1dc43ab87560ee20fcc21703f10d361a6812a84eb0a3c13a4407869a119212bc257080d13e6192836489bb0c941b344c182a21782253c3d50add12961ea84b088fb0f2c1ea84dc88d70f541e5859e81930c44064835880b3098c02c419d81820672234c39903ba0efa10ec20904a6087215ac2b5014502d600580b488cf12ac24e81fd094901d603a809084e707f4139824384a6090a189c32f065a13e2148c11b049909ce1898291057609ca22bc1e30775107612d86e88437107410d443187de0fa203cc43f00f110ae1cc83b880b7099402d430986120cd205bc0b7003e0ca2193c26304490c4e215843085d30b84174427b8d4a17fc11d869c82bb05741ad41fb8386115a0cfc1990141035e34e84410b8101ee116824c80df01bc0cf402981ae0364014832680f301e403d829d04f60c4c0fd4465809a04ba231c0bb017e058222ac45508a106c614082830361118616080a488bf0c2417480c688b301ec0504457830607da174c2e906a910d60ee843487270b8c177839288ab022404585ac88a70e641df44518c52021c2e142c3839e130215cc2c30571112e0ed81f4888b076c1b442bf83b607ca029c053057d093e0ed844a841701cc222405984160162125c24b049e082c135419d81760672227c07704011136196832f08f9072634c866f03921a4203bc0770141111e04e80a284ab097412a84a6885f096c196821e871f01c405042bf84c6111a13ac2bb04e9087e147821e85370a3c217413382660a6a14bc295052d09e6160863281bb0c74063406d80520372011c02300d907ee14e8278839b1a642fe823b0d2906460c38168813f027c0ed81cc808307ec17a82e508b20b040c882bf05b2010215fc2bf08a9064615f844e80830afc22982bf032207ec020838f08a1064617282ed066a0d3c15f81910d920cb422642bf8322115a020c29d057e010222cc393053a0afc366445783f60bb417282ad087e0cd422b846f08d21194230832d03fa1b141c283530d0e061c22c445788ae0f3c2314457869e115c23383cf08bd119e0fe83cf08cd115e0fd86c507120f3c344845f03120cc422b419185ca0bc41aa40fd82220332074c0fd08d603a431880f30b71) (ReplayFast.packedGroup 6 0xe243594001822a000419b8261088a0b5c0084015852e031c0704011802205941354011822a05740004003844e005419c820100220882000c001000600e434283730d0100e61bd83890d75000e13080e7031e045c0fb8001822a039c18880bb02be0ea4142813300ca01041308189019a00040018017007205b413b81df00c204f41a2835882db14fc0b8817503de00ec1698298826704cc135413d848e079410686ee81cf039c18f411f8386047a073c0e7050a04ee0c4826081cf0c7c073813d02da061c00c82b10266019409d416d827a05b4073c0e7063d07fe1ea83cb0969039e09e818f01ce07bc0b8853f06860b3a0c7c45f022903860708653091e1a0209ec13d02c2020c09ec13d031e0f04032806302ea13041bc823a827b04cc1e0413b82760de409e41f1861e1b6a0f6c1ed0da90016002836482570b84171812b01b5078607f82568307106420683eb05d905e618e824482cb05941344149803e05220b6c2950319059e0768698812b013404a83650d42092209bc30f030e04da0abc0a502f1045608a826102ae059c08081e1066e0c8c2a181dd07320e020b3c15704c2045406181670216060c19181ff09f1059e0ab80c304c20cdc002828c82af098408a82850312061c0508157033e005c19b826b03e603340ed830f024a07c4032824a82af04541308285030e0064061816d066e09ac0b386f70d42055a002c3250a86001406d428d859a05ac1a182e483c30c841464005800a078416d438186860eea181c30f0db105e622382da82af076c0bc815682cf1114024816684970c0c125436988fa0a6219bc33708d6166c1e18598866f0f1c1ed83cf0b390c8e17c86b906de1aea181c4a706fe19e40b9861e85f30dcc1bf86be85cb11a419b40e381c61a62158c4f107aa13ca142c28505130f6c1e784ae850b1294256426b84c614ec1ea854084c70f6c254424986460922130c38104c215ac1eb859884c30f741e941758cba19d40ba86b68477198c32680e50b9107c60f886b506fe1aca0f8c38301f30e1c35c40e781f2039c34b80e30c9105e60bd817881cf03e407780e70c81055e30f85d702ae18420bcc6450d56055c302416782ce05e40ab86bf02fe187a0bec3b907560d2a0bbc36906960b3a0b6c16d0cc105c60be81770cc605c433d417d8ce61ab40ba865a805305ac1668453077e0a0401440f98cbe18bc07c865882ef05f40bb865082f319340bf861082db17a40ab862e82cf18340bf85d68187059c06141338266198c32881790c2504ce09982f902ea1882099c67b02fe185a08ac115050a04cc341816d076e07c20b6c33b02d904ce099816d0d060c0c1b2831d03e30dfc340416d8d060dfc1c186810cfe0c740a3830f066a04d4117826302d903d61d6823b0b0503ae00280030079038607a80e101d6192207ac62f01ea197a08ac285028e0f341428147026a04541a4838507160ac435a831d061e0cd4130836683db07841444115850a0f2409a814703e204540f68117056104560fb811500d207d40ed828883e3037c14283c9026a0d240a3838507160ac430586b501f6045c0b686f504d6171c0f8861f0422076c1728129826204a21c0c3e1070107b61c2869903da0e042b583d3879e15b2181c1330692112c18143c9850a0f2409a43cd876e0ac21e4c2b1063a0d921dbc30f08150ac61c2816f87121ae2095c005025505b60b7816c83ff04140ff4285876e1a0c1b7868482d70a1415883b882d30f24274416582d2198c0b58620826b059409a8018877b10cc21c803e82df05bc25883df095d05be1e983d9095905b624a849307a212420b4c16d02de184a0a3c14702d200621dbc38506bb0dec35f425f823a0d7207dc22d04bd002e00580fa835b06b414542e580121b7c21882e487530c440af80fc8427010c109435782b61a821a7c017014103ee02780fa84bf0c7408c844284bb097412f42b585520ad2109c21304720c04007434d82620d6a12fc25f092d0916122822e8327064c05042878942096c143434385561a8a139c347080e1b9c097407584e601d42c0427386a20d3c28d42438bfa19040ab8698827b1934306813d0cf5086e139821b04850cfe18885b281f7002c07d405d80ca0172181c5af02650bd61a18356855b0b1436b429b8412094c14d426985ea1862125c65f06fe19820a8c2ab08fd01d61a98018807300e40e28074829f092c134414d8606143209cc6070be601a209bc077019904d61568139029a04dc09a414d827219e40a685f48273053c0a881390be1022619f8087011216ea19fc5a9011618920f3c23503cd0cde27b802886070cb427e40b38166095a14bc29703aa141a14bc1d5079e142214ac183030e095c1e78480852719c41ce866c80a301441f440fb860603ec06240b7801202da146c30f02260cda0b1c297052a0a3414984d28267058c0998018867b172c1d685c6863f0584041c08300310be60b981790cc50bd6329817f0d0906a60d4860685e30d041b342ed811600ca172c01d006d09be15982a701450806137820080a30fbc02842b98482106420683f700ad04d609a860a855b0ab415c85ed028617da15cc159028a199a156c5f90cd2050434142a584de0ae2150c3cd07ae167a143c49704ba12620f2c287076e091a0f1c1e3085607920e8c33f02ea0a9436880b88213))) (q (q (ReplayFast.packedGroup 6 0x10f202ec05d03ed05ae0af86a9073a1a920afc3a3073e1b2202ec05d02a6030c0aac24f002204e40aa405d80ba0ee407ec2b709d9017600880fd0dc20e9c16082cb09da05841a7805d000e04040af416585021b820b1c3b500a501ce2b08501037a01cc266402388e2008a04ec699028a17f2046c2c109da029404e80ea810309440468225010105861a780cc81df1a64077866082bf09fc141802c82bb1ae42e380ff0d3105461df8151059d02f605e824282a70d3400840938126183c1cf85fe81270e74049410388420e6c08140bd817a18040a9864282b712ac34b839d0d350136026813d0dce03aa098c25303cd010605f804082070b14081406188920182062c33d075e05b2020c31d0081000e1868002809f013c06240b78312049200cc131016d00460088018821b04c4086409582620252095c13102550556098817c829b04c43164075826201d207ec13101f904160988104827b04c41a5404982620122026c131009904ee0988636824b04c4092413982621bda09bc1310d4104ce098836a825f04c4202412d826204b2093c15f0031048e0ad8018819b04c406641218262062a079c131031903ae098812681d3058400c40e7830a0062063c4c3039e136203fc599039e155203cc69907421ae2020c34900f1001e020800680f3010417d403d807a01e42c283cf0b0d01e601e83c3078e160a01ec0e901d601fc20d803d065a04841048279018d00f6074801100320d4c075807f083607f412d8079087e113c0d7803d09b6039c2c6826506b61b0a073c1fd051e096c008801906a6039c0f3403d80fe109c1b081fd04b6004400c835300f210fc22780f306b600f42c5407f8d9601fa079c079087e113c008801906b61ac436181cf04ca11842a940eb80f203ac2ca80790786164a075c079078e0f3c2cb40e9887e03a41e783c70af903a621f80e90af100fe0a6832f007d033e00881a0817b05540ac85de816f191c06140af864a0bc2055c2c309a902a610b80b680bf017c2a64099827605ac2ab4097815202bc23e408d84aa023412c84a0811b095424f4083817e02ec231808281130b84107403b86f60e143634031811211540a1803a802300c40c3801103ed020612e82868063004401884e700a500fe1988578806300c4091848a80630044040803f086610e4046847509620fc424e8489057e00c203fc38f04e900fe040803f035e045c0088439011a01fc01883cf093500fe23080808063037c0db8031019e00fc2db82310a86181c25b408d80220a540fb4081866e00442368289035e1bca03fc3cf090d01b609b813c80a70fc402984b280bf0f0c2a74053878612c2008c0110892004404c833680230704008402388ea0594257401188b207140b481b50386008c0758011030e02840cc819102c2014c02f854a80a701c40b0807f00be014c271405f868e04ba029c0ab02c6164428385550b3209b415e80530aee01b42bf40538b320e94283857f08be014c1fc808d005e02f40344053812e0b1c02f82ad054602042c4823300a502ae25c84d109a610fc12684c90996113c198825b03fa087c34380f30c9d00460758023038a12b40e182c105961bb411483bd0872095c008844f0156128c24d813309ad03ae01181c5038603ac0508071079e04e427a854d097e152421f85450a8e00c4217413981d602840cc8191030e05841a38169025e03ac0c383cf014206640c8802303861424197826b0272117c0c0412f8582111c0974123879e1232075c3cf038612040e2802301d60cbc25781c305821bb41658439077a08a4227846702461272075c3cf08e9008e0e2808f038605a40da82d102c60f6c0b88187014201c40cc819102c20d1c0ea813703ea01fc0e9826b05ae04bc067806900d6111c075802f00460a9c111822b05160e540d38413034a02340ae417185a21bca0b6c3b10ba105ae1e78554827b04f42a5416988c2027e04f833682cb02bc23d409f8326027a0aec3d509b104f609b83c4815302a41e8816881830304375413b87b60f542ac413787aa0f6c2a84133889a0c4a070c0dd01c104561298114820f041c0f84121851e107208fc189026d03c600486de816f03c405b40b188ea02c424a411788ea0f3c239411583fa0a3c104821a821b1bdc0bb4103846a0824129827d083e08f2074c3c30af5039e043821c81bb0f7406e40e18ae20f0c2b740dd879e0f1c2b940c9879e131a063c3cf078e163a01ec2650d850096012803c817b181c074406d806201b2030c473015a11e2008c49b006211ca000c2610002004403080bd0c0e11a419b406180c2133c08a406180020044030826103ee06a40fa406180c200440008115063e0b5c130833703da1112030c00102060182008c011050900e60d581ac8023004401c8001022a031c19b826102d60b340c3846905ca036415582b705c20bd2063c261002200e4000833708d204e2008c115018e004413040c7800200e408a8005067e0c7a002c325000900e609d8001007201860fb82608073043403440018002098200ac3e307d100061428115000200460c3835a800304540008015067603740084015822a000400a834105d20d9a00ac11500020cdc01c836300c2005408a833f00010186090831103f61b7201cc341063a031c184822d0192047a008c01107160e1c34040118cfe) (ReplayFast.packedGroup 6 0x2e000800300a601741e78492801300040d7800307ba0182003c1af022d001602e80528007001c2e3800f0c3e001435c860b0006192c021800b0006030c0468000800f007c033801a800b000c325801f0b42168c00382e10012171c00286610216036406d802b001a03dc34c8039049a0a7c000400d800e007c00286610216003c00180c302560bf4305864b009e187a002c0090b8e001c18586c10006192c0728005003e003c30f860b0006192c00680090b8e039400e83e9006e00cc108808b05221a62004c0030c96003c30f860b0086007c033825f0d6a198400986bf005e00240714013801e007c003811d0112000416a824c8013001c18686b10c16007c03386b50472097c330800f0c3e0d7c0bf82410a6e0c9c14840078006030c00f86e50cc2001c06f80e7023a046c2e3869900121afc18e8019045e016419a4009801e187c0c1860a800f007c00180c3000e171c03386b500120de435f400985d60102003c00f0c3e007c37286610042000c325860b0086039420586bf02fe106420683eb07ee00cc02a80a7011602b4355869903de13ba002c4030169000e001830f020e004c33040038c1600142e38009001e187c00e838f0c56005c001801f0d72001c00986610202033400a80a3006d00560218014800f0094003800f0c3e00142e380030c160c5c358821702960fa420b81f90d6a099400040258d7e00142e3860b001e187c0128661002605fc18b830f0d6202a435c4025803e04040f882f90d71001e1c7862b002e007c04480130cc204040668011000e0002009c0050b8e000c305801f001e187c0098123008e19e2009c60b000a171c004800f0c3e00741c7862b002e000c00f80cd0336043c08986c1032a1a6403c86b90d26004c18c82ff03460e3435880d5004a1024108842304e20812002c045006a08fc007861f0c16010c001801f00ce1ad40168661005e1afc088808904b20534278801100090116007861f0c16010c001801f00ce1ad40168661005e1afc088817302f619e43558123027202540ed8120806b003c30f802d0cc20084001860b0086007c02b83f507e60f9420880d305be0c6435c830f0276024405c8678805f00840bf82b8805b007c033811103e204241b840038142007c0178011006a19e401685c700ce1ad406f860b001e187c2d1804503e2000c0cc86610d621a640b982390a5e06fc29c4045803e00b42e380670d6a1ae41ba86bf02120664077402f803e00b42e380670d6a037c305800f005e187a01ac01f005a171c03386b501be182c007861f024600be09d812f0d72084c358402d805a1ae406f81f10cc203b40cf8698805b00bc195819f02b9007e0a38683006a1afc1be802d0d6a011403d801e808b046400f4035828e003c0348035001e03ec03540358d720e24341401f80d2003e00d800f026a1a0c1ae817902dd006e21b8000801f019435a800f000210fc12680f8801f006c325800f00c6171c305800900ca037c073813700921afc1b885cf0236198434c801f06360abc1f386d301a216d435581a303961a4a00dc00f0c16019435a80630b8e145409183570cc204cc00f82e300361ac4097811306e1006e0438009042a00d41f4841703f21ae40898160801f182c33c80450186019435a80630b8e003c108821504321ac435c801b062e041c0898303019a198435f81d10522059a007c60b0cf2011406180630b8e002403286b5001e0294358809b0472041c3308087003e014401a40a5814a030a043c08b010e1a640cc862a801f030c00786cf0d61003e3058679008a030c35a8239001e0284182819b0d81029622c82068147084410b82030d61020e0b6816b0746050c1494073816212ba023c04707da03c2027c043009d00ee11b83890075013e006804e80b7058c25a403f807e06cc1348159027d00fe0dd80d6805b1a0c35c83770d7d004e1808012804f0aa40a74025803e0ca41c84013842e0c640608332800f0b0416480a501460acc15b8005004a0d3c16080a50892028c15980050106001c0098069004e0b2415b8025014206540cc802c8027001416080a30592029415982b7004a02840cc819504ce06bc0098449005b00b4057402581d209cc0a3400580ee001417380bb017e0bcc1aa80c2800b039c16080a301420ad422381af000e016c0028199015e071c01280c302ae1192012c0e7035e071c16080a3056e0ba4178842a800b0b0407380a501420014093819b032a02bc16080a3056e1124012802d8dc20a040d88456804b0b04133824d08b2113c0d78025005a00fc0628073075e0ec4354815f03c101ce126815b060e095c07f81cc805b00b435e86b90c121abc0ad80f4805b00b413d86a70d4a07ac1d98560805b07a4014808b018a1694039402981921312002c2c1056a028c003805b01ce0adc22480a50dc20b2c13f828300ce0194016800503c600a4057c0e101ba0a82002c005015e030a065c493079e125204ec0cb013a05140ac866a813b17bc0a1809c819719bc30081410d31030610b843b07d6052202ec05d033e054c0a3815300ba00440f781510386030c0aa8281072e0b74117826501e501760b2805d05c2030417180fd08520ee2060c05d05c603040a980c303ee017400880cb01e505b60ad816b02860a4c1cf867c8183093c094801080bb0174060819d05ee)) (q (ReplayFast.packedGroup 4 0x42b040138002137a008c00100e5003e09883fd06da0a6a006c001079e157a004c00d07ae0022006c00907ba15e2004c0010ab60f3c2ae40058892000e13080018002067c007800903e500060078005001a06240008153002607cc00180b3035e0da40eb81d9002202f404b81b700bd004e007816900010036006800f800a017401e4005800a000404f81f30006014a006c1f500130cdc001c05d03b600060a98001033e0022000c1af000607dc007818903e600340008011066e07540ee801300d9003600880bd001a0272009c1b70372031a007c1f3000607fc00081af0022077c0114003801e00442cc807f06a2000a007c00f0013030c067808f002204a41778009066e041408681ef00dd003e008800f0386004c09c8049002a023c137800d02260004004804d0126009c0ac808102be11da00ac0110026012409c803b04c6041c01f4013801e0cec00781c30022044c00080130106065c00a837f0392026200ac6a5028619b2009c00f0222082c00880010226070c1d1816d0336004401880aa801f0044092801301e601dc08f80cd00ea0c540af800e802700440928134801f00440cf809c801304b4004400d816e0042005c253046a082413682bb03fa040a004c129027a03ac1c9804b0549000e004800b0002000c24a805d00b5) (ReplayFast.packedGroup 3 0x2800700060f74000400380061392003c001000606bc1ee80ad09b1000e1eb80018002000c00384368003000c008829d00020074004801a8003001400083cf002500060068003001e008c14e81af079e000400b807d022a0dbc005400f879e0062004c00d01420024038800e80231b84001400d8022003400a4011800a003427080ad001a06bc266400d87ae0032004c2c10011001e132800680170a3c005400985b20022003c02107ae001c00f8085015a0044224847a80470a7c0044001800200a2010c0010195007e0008494803b00042b1401b8002159a00cc0010ac9005e0008568802b))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11174 : (runProg 5 (evenMask 217) (s11174,get4 s11174 0) p11174).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h8 h16 h56 h64 h70 h78 h87 h90 h94 h102 h120 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s11174 := ⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z1779 u102 102),Z3473,(R Z6997 u70 70)⟩,⟨(R u43 Z531 43),(R u107 Z2229 107),(R (R Z4797 u8 8) u126 126),(R Z7655 u94 94)⟩,⟨Z1016,(R u49 Z2525 49),(R (R Z5395 u102 102) u126 126),Z1016⟩,⟨(R u56 Z1208 56),(R u56 Z2852 56),(R (R Z5830 u102 102) u126 126),(R u56 Z1208 56)⟩⟩,⟨⟨(R u1 Z100 1),Z1866,Z3672,(R Z7142 u94 94)⟩,⟨(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94),(R u107 Z2275 107),(R (R Z4878 u8 8) u102 102),Z7754⟩,⟨Z1037,(R u113 Z2605 113),(R Z5496 u124 124),Z1037⟩,⟨(R (R u90 Z1359 90) u94 94),Z3067,(R Z6586 u94 94),(R (R u90 Z1359 90) u94 94)⟩⟩,⟨⟨Z193,Z2006,Z3854,(R Z7444 u94 94)⟩,⟨(R u113 (R u65 Z876 65) 113),(R u109 (R u78 Z2359 78) 109),Z5007,(R Z7792 u94 94)⟩,⟨Z1103,(R u113 Z2708 113),(R (R (R Z5584 u87 87) u124 124) u126 126),Z1103⟩,⟨(R u90 Z1440 90),(R u64 Z3265 64),Z6843,(R u90 Z1440 90)⟩⟩,⟨⟨(R Z352 u87 87),Z2080,(R Z4616 u126 126),(R Z7535 u94 94)⟩,⟨Z990,(R u113 Z2506 113),(R (R Z5290 u102 102) u126 126),Z990⟩,⟨(R (R Z1142 u70 70) u94 94),(R u56 Z2795 56),(R (R Z5766 u102 102) u126 126),(R (R Z1142 u70 70) u94 94)⟩,⟨Z1611,(R u64 (R u56 Z3284 56) 64),(R (R Z6937 u70 70) u94 94),Z1611⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u43 Z1789 43),Z3500,(R (R Z7004 u70 70) u94 94)⟩,⟨(R u16 Z577 16),(R u107 Z2240 107),(R (R (R Z4824 u8 8) u87 87) u126 126),Z7669⟩,⟨Z1021,(R u113 Z2549 113),(R Z5410 u126 126),Z1021⟩,⟨Z1244,(R u64 (R u56 Z2858 56) 64),(R Z5844 u124 124),Z1244⟩⟩,⟨⟨(R u65 Z128 65),Z1880,Z3683,Z7253⟩,⟨Z750,(R u109 Z2315 109),(R (R Z4891 u8 8) u124 124),Z7764⟩,⟨(R Z1090 u87 87),(R u113 Z2617 113),(R (R Z5506 u124 124) u126 126),(R Z1090 u87 87)⟩,⟨Z1391,(R u109 Z3145 109),Z6751,Z1391⟩⟩,⟨⟨(R u65 Z232 65),Z2044,Z3875,(R Z7456 u94 94)⟩,⟨(R u90 Z920 90),(R u109 (R u107 Z2409 107) 109),(R Z5026 u124 124),Z7844⟩,⟨Z1107,(R u113 Z2720 113),(R Z5696 u126 126),Z1107⟩,⟨Z1471,(R u64 Z3270 64),(R Z6853 u94 94),Z1471⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),(R (R Z2099 u102 102) u120 120),(R Z4688 u126 126),Z7574⟩,⟨Z995,(R u113 Z2511 113),(R Z5312 u126 126),Z995⟩,⟨(R (R Z1147 u70 70) u94 94),(R (R Z2837 u87 87) u120 120),(R Z5777 u126 126),(R (R Z1147 u70 70) u94 94)⟩,⟨(R u64 Z1638 64),Z3352,(R (R Z6950 u70 70) u94 94),(R u64 Z1638 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1837,Z3519,(R Z7073 u94 94)⟩,⟨(R Z612 u80 80),(R u43 Z2245 43),(R Z4863 u8 8),Z7693⟩,⟨Z1027,(R u113 Z2555 113),(R Z5452 u126 126),Z1027⟩,⟨Z1306,(R Z2970 u26 26),(R Z5854 u124 124),Z1306⟩⟩,⟨⟨Z161,Z1889,Z3712,Z7406⟩,⟨(R u16 Z796 16),(R u109 Z2323 109),(R (R (R Z4901 u8 8) u124 124) u126 126),(R Z7778 u94 94)⟩,⟨Z1095,(R u56 Z2647 56),(R Z5546 u87 87),Z1095⟩,⟨Z1410,(R u64 Z3173 64),Z6781,Z1410⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z2049,(R Z4028 u8 8),(R Z7492 u94 94)⟩,⟨Z958,Z2435,(R Z5044 u124 124),Z958⟩,⟨Z1111,(R u56 Z2749 56),(R (R Z5705 u124 124) u126 126),Z1111⟩,⟨(R (R Z1545 u14 14) u26 26),(R u64 Z3276 64),Z6879,(R (R Z1545 u14 14) u26 26)⟩⟩,⟨⟨Z459,Z2155,(R Z4740 u8 8),Z7595⟩,⟨Z999,(R u113 Z2516 113),(R Z5335 u87 87),Z999⟩,⟨Z1159,(R u56 Z2843 56),(R Z5787 u124 124),Z1159⟩,⟨(R (R Z1673 u94 94) u128 128),Z3375,(R (R Z6962 u70 70) u94 94),(R (R Z1673 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1856,Z3635,(R Z7109 u94 94)⟩,⟨(R u109 (R u78 Z648 78) 109),(R u43 Z2251 43),(R Z4871 u8 8),(R Z7737 u94 94)⟩,⟨Z1031,(R u49 Z2579 49),(R Z5479 u126 126),Z1031⟩,⟨(R u90 Z1347 90),(R u107 Z3044 107),(R (R Z5866 u124 124) u126 126),(R u90 Z1347 90)⟩⟩,⟨⟨Z178,Z1956,Z3763,Z7419⟩,⟨(R u49 (R u1 Z849 1) 49),(R u109 Z2328 109),(R Z4949 u124 124),(R Z7787 u94 94)⟩,⟨Z1099,(R Z2677 u120 120),(R (R (R Z5563 u87 87) u102 102) u124 124),Z1099⟩,⟨Z1422,(R Z3258 u128 128),Z6801,Z1422⟩⟩,⟨⟨Z330,(R u56 Z2057 56),(R Z4364 u126 126),(R Z7522 u94 94)⟩,⟨(R Z984 u87 87),(R (R Z2484 u80 80) u128 128),(R (R Z5054 u124 124) u126 126),(R Z984 u87 87)⟩,⟨Z1115,(R (R Z2783 u102 102) u120 120),(R (R Z5750 u124 124) u126 126),Z1115⟩,⟨Z1601,(R u64 Z3280 64),(R Z6898 u70 70),Z1601⟩⟩,⟨⟨(R u78 Z503 78),Z2203,(R (R Z4781 u8 8) u124 124),(R Z7601 u94 94)⟩,⟨Z1004,(R u113 Z2520 113),(R Z5382 u102 102),Z1004⟩,⟨Z1164,(R u64 (R u56 Z2848 56) 64),(R (R Z5814 u124 124) u126 126),Z1164⟩,⟨(R u49 (R u1 Z1688 1) 49),Z3432,(R Z6978 u70 70),(R u49 (R u1 Z1688 1) 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z1780 u102 102),Z3489,(R Z6999 u70 70)⟩,⟨Z559,(R u107 Z2230 107),(R (R Z4810 u8 8) u124 124),(R Z7656 u94 94)⟩,⟨Z1017,(R u49 Z2526 49),(R Z5400 u124 124),Z1017⟩,⟨Z1238,(R u64 (R u56 Z2854 56) 64),(R (R (R Z5835 u102 102) u124 124) u126 126),Z1238⟩⟩,⟨⟨(R u65 Z116 65),Z1870,Z3675,Z7167⟩,⟨(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94),(R u45 Z2312 45),(R (R (R Z4880 u8 8) u102 102) u124 124),Z7755⟩,⟨Z1040,(R u113 Z2613 113),(R Z5497 u126 126),Z1040⟩,⟨Z1362,(R u64 Z3070 64),(R Z6588 u94 94),Z1362⟩⟩,⟨⟨(R u1 Z195 1),Z2017,Z3861,Z7449⟩,⟨Z883,(R u109 (R u78 Z2362 78) 109),(R Z5009 u124 124),Z7819⟩,⟨Z1104,(R u113 Z2712 113),(R (R Z5585 u87 87) u124 124),Z1104⟩,⟨(R u90 Z1450 90),(R u64 (R u56 Z3266 56) 64),Z6844,(R u90 Z1450 90)⟩⟩,⟨⟨Z385,Z2082,(R (R Z4640 u102 102) u124 124),(R Z7536 u94 94)⟩,⟨Z991,(R u113 Z2507 113),(R Z5304 u124 124),Z991⟩,⟨(R Z1143 u94 94),Z2830,(R Z5771 u124 124),(R Z1143 u94 94)⟩,⟨(R Z1619 u87 87),Z3320,(R Z6940 u70 70),(R Z1619 u87 87)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u107 Z1815 107),Z3501,(R (R Z7005 u70 70) u94 94)⟩,⟨(R u16 Z582 16),(R u107 Z2241 107),(R (R Z4846 u8 8) u124 124),Z7678⟩,⟨Z1022,(R u113 Z2550 113),Z5411,Z1022⟩,⟨(R (R Z1249 u87 87) u120 120),(R u64 (R u56 Z2860 56) 64),(R (R Z5850 u124 124) u126 126),(R (R Z1249 u87 87) u120 120)⟩⟩,⟨⟨(R u65 Z130 65),Z1881,Z3684,(R Z7261 u94 94)⟩,⟨(R Z773 u80 80),(R u109 Z2316 109),(R (R Z4892 u8 8) u126 126),(R Z7772 u94 94)⟩,⟨(R Z1091 u87 87),Z2628,(R Z5507 u124 124),(R Z1091 u87 87)⟩,⟨Z1394,(R u109 Z3147 109),(R Z6755 u94 94),Z1394⟩⟩,⟨⟨(R u65 Z237 65),Z2046,Z3881,(R Z7457 u94 94)⟩,⟨(R u90 Z924 90),(R u109 (R u107 Z2419 107) 109),(R (R Z5033 u102 102) u124 124),(R u90 Z924 90)⟩,⟨Z1108,(R u113 Z2725 113),(R Z5699 u124 124),Z1108⟩,⟨Z1503,(R u64 (R u56 Z3272 56) 64),(R Z6854 u94 94),Z1503⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),(R (R Z2101 u102 102) u120 120),(R Z4700 u124 124),(R Z7588 u94 94)⟩,⟨Z996,(R u113 Z2512 113),(R Z5324 u124 124),Z996⟩,⟨Z1154,(R (R Z2838 u87 87) u120 120),(R Z5780 u124 124),Z1154⟩,⟨(R u64 (R u16 Z1641 16) 64),Z3357,(R Z6956 u70 70),(R u64 (R u16 Z1641 16) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1849,Z3578,(R Z7086 u94 94)⟩,⟨(R Z616 u80 80),(R u43 Z2246 43),(R (R Z4865 u8 8) u124 124),(R Z7701 u94 94)⟩,⟨Z1028,(R u113 Z2556 113),(R Z5470 u124 124),Z1028⟩,⟨(R u90 Z1336 90),(R (R Z2993 u124 124) u126 126),(R (R Z5860 u124 124) u126 126),(R u90 Z1336 90)⟩⟩,⟨⟨(R Z162 u8 8),Z1890,Z3716,Z7411⟩,⟨(R u16 (R (R Z803 u8 8) u14 14) 16),(R u109 Z2324 109),(R (R Z4902 u8 8) u124 124),(R Z7782 u94 94)⟩,⟨Z1096,Z2652,(R (R Z5548 u87 87) u124 124),Z1096⟩,⟨Z1411,Z3176,Z6788,Z1411⟩⟩,⟨⟨Z300,Z2050,(R (R Z4040 u8 8) u124 124),(R Z7503 u94 94)⟩,⟨Z959,(R u64 (R u16 Z2455 16) 64),(R Z5048 u124 124),Z959⟩,⟨Z1112,(R u56 Z2750 56),(R Z5735 u124 124),Z1112⟩,⟨Z1572,(R u64 Z3277 64),(R Z6887 u70 70),Z1572⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z2176,(R (R Z4748 u8 8) u124 124),(R Z7597 u94 94)⟩,⟨Z1001,(R u113 Z2517 113),(R (R Z5338 u87 87) u126 126),Z1001⟩,⟨Z1160,(R u64 (R u56 Z2845 56) 64),(R Z5788 u126 126),Z1160⟩,⟨(R (R (R Z1674 u80 80) u94 94) u128 128),Z3384,(R Z6965 u70 70),(R (R (R Z1674 u80 80) u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1858,Z3653,Z7114⟩,⟨(R u109 (R u78 Z651 78) 109),(R u43 Z2252 43),(R (R Z4873 u8 8) u124 124),(R Z7739 u94 94)⟩,⟨Z1033,(R u49 Z2588 49),(R Z5483 u102 102),Z1033⟩,⟨(R u90 Z1353 90),(R u64 Z3057 64),(R Z5867 u124 124),(R u90 Z1353 90)⟩⟩,⟨⟨Z184,Z1962,Z3799,(R Z7425 u94 94)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u45 Z2334 45),(R Z4963 u124 124),(R Z7788 u94 94)⟩,⟨Z1100,(R (R Z2679 u120 120) u124 124),(R (R Z5578 u87 87) u124 124),Z1100⟩,⟨Z1423,(R Z3260 u128 128),Z6808,Z1423⟩⟩,⟨⟨Z333,(R u56 Z2061 56),(R Z4580 u124 124),(R Z7531 u94 94)⟩,⟨(R Z985 u87 87),(R (R Z2485 u80 80) u128 128),(R Z5055 u124 124),(R Z985 u87 87)⟩,⟨Z1122,(R (R (R Z2784 u102 102) u120 120) u126 126),(R Z5758 u124 124),Z1122⟩,⟨Z1602,(R u64 (R u56 Z3281 56) 64),(R Z6933 u70 70),Z1602⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z2204,(R (R Z4782 u8 8) u126 126),(R Z7602 u94 94)⟩,⟨Z1005,(R u113 Z2521 113),(R Z5387 u124 124),Z1005⟩,⟨Z1165,(R u64 (R u56 Z2849 56) 64),(R Z5815 u124 124),Z1165⟩,⟨(R u113 (R u65 Z1714 65) 113),Z3433,(R Z6979 u70 70),(R u113 (R u65 Z1714 65) 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1781,Z3491,(R (R Z7001 u70 70) u94 94)⟩,⟨Z565,(R u107 Z2233 107),(R (R Z4811 u8 8) u126 126),(R Z7657 u94 94)⟩,⟨Z1018,(R u49 Z2530 49),(R Z5405 u124 124),Z1018⟩,⟨Z1239,(R u64 (R u56 Z2855 56) 64),(R (R Z5836 u102 102) u124 124),Z1239⟩⟩,⟨⟨(R u65 Z117 65),Z1877,Z3680,Z7217⟩,⟨(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94),(R u109 Z2313 109),(R (R (R Z4881 u8 8) u102 102) u126 126),Z7759⟩,⟨Z1065,(R u113 Z2614 113),(R Z5500 u124 124),Z1065⟩,⟨Z1365,(R u45 Z3115 45),(R Z6726 u70 70),Z1365⟩⟩,⟨⟨(R u1 Z200 1),Z2032,Z3866,(R Z7453 u94 94)⟩,⟨Z906,(R u45 (R u43 Z2393 43) 45),(R Z5018 u124 124),Z7823⟩,⟨Z1105,(R u113 Z2713 113),(R Z5678 u126 126),Z1105⟩,⟨(R u90 Z1451 90),(R u64 Z3267 64),Z6845,(R u90 Z1451 90)⟩⟩,⟨⟨Z389,Z2084,(R (R Z4644 u102 102) u126 126),Z7561⟩,⟨Z992,(R u113 Z2509 113),(R (R Z5310 u124 124) u126 126),Z992⟩,⟨(R (R Z1145 u70 70) u94 94),(R (R Z2835 u87 87) u120 120),(R Z5772 u126 126),(R (R Z1145 u70 70) u94 94)⟩,⟨(R Z1622 u87 87),Z3322,(R Z6942 u70 70),(R Z1622 u87 87)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u107 Z1827 107),Z3505,(R (R Z7006 u70 70) u94 94)⟩,⟨Z589,(R u43 Z2243 43),(R (R Z4847 u8 8) u126 126),Z7679⟩,⟨Z1023,(R u113 Z2551 113),(R (R Z5415 u124 124) u126 126),Z1023⟩,⟨(R (R Z1250 u87 87) u120 120),(R u49 Z2902 49),(R Z5851 u124 124),(R (R Z1250 u87 87) u120 120)⟩⟩,⟨⟨Z139,Z1882,Z3707,Z7399⟩,⟨(R u16 Z783 16),(R u109 Z2317 109),(R (R Z4895 u8 8) u124 124),(R Z7773 u94 94)⟩,⟨Z1093,(R u56 Z2645 56),(R Z5508 u126 126),Z1093⟩,⟨Z1395,(R u64 Z3169 64),Z6760,Z1395⟩⟩,⟨⟨(R u65 Z239 65),Z2047,(R Z4016 u8 8),(R Z7458 u94 94)⟩,⟨Z932,(R u109 (R u107 Z2420 107) 109),(R (R Z5034 u102 102) u126 126),Z932⟩,⟨Z1109,(R u113 Z2726 113),(R Z5700 u126 126),Z1109⟩,⟨(R Z1515 u94 94),(R u64 (R u56 Z3273 56) 64),Z6864,(R Z1515 u94 94)⟩⟩,⟨⟨(R u65 Z434 65),(R u45 (R u43 Z2103 43) 45),(R Z4704 u126 126),Z7592⟩,⟨Z997,(R u113 Z2513 113),(R Z5325 u126 126),Z997⟩,⟨Z1155,(R u56 Z2841 56),(R Z5781 u126 126),Z1155⟩,⟨(R u64 Z1643 64),Z3372,(R Z6959 u70 70),(R u64 Z1643 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1850,Z3603,Z7091⟩,⟨(R Z617 u80 80),(R u43 Z2248 43),(R (R Z4866 u8 8) u126 126),(R Z7734 u94 94)⟩,⟨Z1029,(R u113 Z2557 113),(R Z5471 u126 126),Z1029⟩,⟨(R u90 Z1341 90),Z2999,(R Z5861 u124 124),(R u90 Z1341 90)⟩⟩,⟨⟨(R Z163 u8 8),(R u45 Z1892 45),Z3733,(R Z7414 u94 94)⟩,⟨(R u49 (R u1 Z840 1) 49),(R u109 Z2326 109),(R (R Z4903 u8 8) u126 126),(R Z7783 u94 94)⟩,⟨Z1097,(R (R Z2675 u120 120) u124 124),(R (R Z5549 u87 87) u126 126),Z1097⟩,⟨Z1413,Z3211,Z6794,Z1413⟩⟩,⟨⟨(R Z321 u8 8),(R u56 Z2052 56),(R (R Z4044 u8 8) u126 126),Z7507⟩,⟨Z960,(R Z2482 u128 128),(R Z5049 u126 126),Z960⟩,⟨Z1113,(R (R (R Z2781 u102 102) u120 120) u126 126),(R Z5744 u124 124),Z1113⟩,⟨Z1584,(R u64 (R u56 Z3278 56) 64),(R Z6889 u70 70),Z1584⟩⟩,⟨⟨(R u90 Z499 90),Z2177,(R (R Z4749 u8 8) u126 126),(R Z7599 u94 94)⟩,⟨Z1002,(R u113 Z2518 113),(R Z5361 u126 126),Z1002⟩,⟨Z1161,(R u56 Z2846 56),(R (R Z5793 u102 102) u124 124),Z1161⟩,⟨(R (R (R Z1675 u80 80) u94 94) u128 128),Z3385,(R Z6967 u70 70),(R (R (R Z1675 u80 80) u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1859,Z3654,(R Z7140 u94 94)⟩,⟨(R u109 (R u78 Z653 78) 109),(R u107 Z2269 107),(R (R Z4874 u8 8) u126 126),Z7749⟩,⟨Z1034,(R u113 Z2602 113),(R (R Z5485 u102 102) u124 124),Z1034⟩,⟨(R (R u90 Z1354 90) u94 94),(R u64 Z3063 64),(R Z5868 u126 126),(R (R u90 Z1354 90) u94 94)⟩⟩,⟨⟨Z191,Z1964,Z3830,Z7429⟩,⟨(R u113 (R u65 Z872 65) 113),(R u45 Z2335 45),(R Z4964 u126 126),(R Z7789 u94 94)⟩,⟨Z1101,(R (R Z2680 u120 120) u124 124),(R (R Z5579 u87 87) u126 126),Z1101⟩,⟨Z1430,(R Z3261 u128 128),Z6824,Z1430⟩⟩,⟨⟨(R Z350 u87 87),(R u56 Z2063 56),(R Z4584 u126 126),(R Z7533 u94 94)⟩,⟨(R Z988 u87 87),(R (R Z2486 u80 80) u128 128),(R Z5056 u126 126),(R Z988 u87 87)⟩,⟨Z1125,(R (R (R Z2786 u102 102) u120 120) u126 126),(R Z5759 u126 126),Z1125⟩,⟨Z1605,(R u64 (R u56 Z3282 56) 64),(R Z6934 u70 70),Z1605⟩⟩,⟨⟨(R u43 Z519 43),(R u43 Z2225 43),(R Z4790 u8 8),Z7625⟩,⟨Z1008,Z2522,(R Z5388 u126 126),Z1008⟩,⟨Z1166,(R u56 Z2850 56),(R Z5816 u126 126),Z1166⟩,⟨Z1742,Z3437,(R (R Z6992 u70 70) u94 94),Z1742⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z1782 u102 102),Z3498,(R (R Z7003 u70 70) u94 94)⟩,⟨(R u16 Z576 16),(R u107 Z2238 107),(R (R (R Z4823 u8 8) u87 87) u124 124),Z7668⟩,⟨Z1019,(R u49 Z2531 49),(R Z5409 u124 124),Z1019⟩,⟨Z1241,(R u64 (R u56 Z2857 56) 64),(R (R Z5837 u102 102) u126 126),Z1241⟩⟩,⟨⟨(R u65 Z126 65),Z1879,Z3682,(R Z7248 u94 94)⟩,⟨(R u16 Z732 16),(R u109 Z2314 109),(R Z4884 u8 8),Z7761⟩,⟨(R Z1089 u87 87),(R u113 Z2616 113),(R Z5501 u126 126),(R Z1089 u87 87)⟩,⟨Z1385,(R u109 Z3143 109),Z6738,Z1385⟩⟩,⟨⟨(R u1 Z206 1),Z2043,Z3868,(R Z7455 u94 94)⟩,⟨(R Z907 u26 26),(R u45 (R u43 Z2395 43) 45),(R Z5019 u126 126),Z7843⟩,⟨Z1106,(R u113 Z2714 113),(R (R Z5685 u102 102) u126 126),Z1106⟩,⟨(R Z1464 u124 124),(R u64 (R u56 Z3269 56) 64),(R Z6852 u94 94),(R Z1464 u124 124)⟩⟩,⟨⟨Z398,Z2093,(R Z4684 u124 124),(R Z7569 u94 94)⟩,⟨Z993,(R u113 Z2510 113),(R Z5311 u124 124),Z993⟩,⟨(R (R Z1146 u70 70) u94 94),(R (R Z2836 u87 87) u120 120),(R Z5776 u124 124),(R (R Z1146 u70 70) u94 94)⟩,⟨Z1625,Z3351,(R Z6947 u70 70),Z1625⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u107 Z1828 107),Z3517,(R Z7029 u70 70)⟩,⟨Z593,(R u43 Z2244 43),(R Z4854 u8 8),Z7682⟩,⟨Z1026,(R u113 Z2552 113),(R Z5451 u124 124),Z1026⟩,⟨(R (R Z1252 u87 87) u120 120),Z2958,(R Z5852 u126 126),(R (R Z1252 u87 87) u120 120)⟩⟩,⟨⟨Z141,Z1886,Z3708,(R Z7402 u94 94)⟩,⟨(R u16 Z784 16),(R u109 Z2321 109),(R (R Z4896 u8 8) u126 126),(R Z7777 u94 94)⟩,⟨(R Z1094 u87 87),(R u56 Z2646 56),(R (R Z5543 u87 87) u102 102),(R Z1094 u87 87)⟩,⟨Z1403,(R u64 Z3171 64),Z6779,Z1403⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z2048,(R (R Z4020 u8 8) u102 102),Z7469⟩,⟨Z941,(R u109 (R u107 Z2421 107) 109),Z5042,Z941⟩,⟨Z1110,(R u56 Z2748 56),Z5701,Z1110⟩,⟨Z1528,(R u64 (R u56 Z3275 56) 64),Z6874,Z1528⟩⟩,⟨⟨(R u65 Z440 65),(R u109 (R u107 Z2129 107) 109),(R (R Z4724 u124 124) u126 126),Z7593⟩,⟨Z998,(R u113 Z2515 113),(R Z5330 u87 87),Z998⟩,⟨Z1158,(R u64 (R u56 Z2842 56) 64),(R (R Z5786 u124 124) u126 126),Z1158⟩,⟨Z1656,Z3373,(R Z6961 u70 70),Z1656⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1853,Z3633,(R Z7098 u94 94)⟩,⟨(R u45 Z634 45),(R u43 Z2249 43),(R (R Z4868 u8 8) u102 102),(R Z7736 u94 94)⟩,⟨Z1030,(R u113 Z2558 113),(R Z5478 u124 124),Z1030⟩,⟨(R u90 Z1342 90),(R u107 Z3042 107),(R Z5862 u126 126),(R u90 Z1342 90)⟩⟩,⟨⟨(R Z164 u8 8),(R u109 Z1931 109),Z3756,Z7417⟩,⟨(R u49 (R u1 Z846 1) 49),(R u109 Z2327 109),(R Z4934 u124 124),(R Z7784 u94 94)⟩,⟨Z1098,(R (R Z2676 u120 120) u124 124),(R (R Z5559 u87 87) u102 102),Z1098⟩,⟨Z1421,Z3255,Z6796,Z1421⟩⟩,⟨⟨(R Z323 u8 8),(R u56 Z2055 56),(R Z4304 u124 124),Z7508⟩,⟨(R Z983 u87 87),(R Z2483 u80 80),Z5050,(R Z983 u87 87)⟩,⟨Z1114,(R (R Z2782 u120 120) u126 126),(R Z5745 u126 126),Z1114⟩,⟨Z1599,(R u64 (R u56 Z3279 56) 64),(R (R Z6892 u70 70) u94 94),Z1599⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z2202,(R Z4773 u8 8),(R Z7600 u94 94)⟩,⟨Z1003,(R u113 Z2519 113),Z5377,Z1003⟩,⟨Z1163,(R u56 Z2847 56),(R Z5808 u124 124),Z1163⟩,⟨(R (R (R Z1677 u80 80) u94 94) u128 128),Z3388,(R (R Z6973 u70 70) u94 94),(R (R (R Z1677 u80 80) u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1863,Z3671,(R Z7141 u94 94)⟩,⟨(R u109 (R u78 Z654 78) 109),(R u107 Z2273 107),(R (R Z4876 u8 8) u102 102),Z7750⟩,⟨Z1036,(R u113 Z2603 113),(R (R Z5486 u102 102) u126 126),Z1036⟩,⟨(R (R u90 Z1355 90) u94 94),(R u64 Z3065 64),(R (R Z5872 u124 124) u126 126),(R (R u90 Z1355 90) u94 94)⟩⟩,⟨⟨Z192,Z1996,Z3843,Z7430⟩,⟨(R u113 (R u65 Z875 65) 113),(R u109 Z2356 109),(R Z5000 u126 126),(R Z7791 u94 94)⟩,⟨Z1102,(R u49 Z2694 49),(R Z5580 u87 87),Z1102⟩,⟨Z1431,(R Z3262 u128 128),(R Z6839 u94 94),Z1431⟩⟩,⟨⟨(R Z351 u87 87),(R u56 Z2066 56),(R Z4612 u124 124),(R Z7534 u94 94)⟩,⟨Z989,(R u49 Z2495 49),(R Z5275 u126 126),Z989⟩,⟨Z1134,Z2787,(R (R Z5765 u102 102) u124 124),Z1134⟩,⟨Z1608,(R u64 Z3283 64),(R Z6936 u70 70),Z1608⟩⟩,⟨⟨(R u43 Z522 43),(R u107 Z2228 107),(R (R Z4796 u8 8) u124 124),(R Z7654 u94 94)⟩,⟨Z1009,(R u49 Z2524 49),(R (R Z5394 u102 102) u124 124),Z1009⟩,⟨Z1167,(R u64 (R u56 Z2851 56) 64),(R (R Z5829 u102 102) u124 124),Z1167⟩,⟨Z1754,Z3460,(R Z6996 u70 70),Z1754⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11174 ok11174)
