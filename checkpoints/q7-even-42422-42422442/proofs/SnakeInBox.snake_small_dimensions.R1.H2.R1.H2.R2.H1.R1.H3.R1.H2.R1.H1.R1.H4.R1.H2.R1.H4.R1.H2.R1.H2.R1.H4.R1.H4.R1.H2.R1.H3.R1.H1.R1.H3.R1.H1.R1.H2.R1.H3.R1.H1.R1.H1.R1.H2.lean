import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s15070 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138546787385416) (lf 57349) (lf 57349)) (lf 102266662445202) (lf 13429788193594314408036) (lf 786499)) (node (node (lf 1207006482449645572) (lf 103363489103884) (lf 1207006482449645572) (lf 1207006482449645572)) (lf 1581121) (lf 17114833147) (lf 927828389891653656)) (node (node (lf 3959660571) (lf 129754989854828) (lf 3959660571) (lf 3959660571)) (lf 8117504253868195217548) (lf 3490079) (lf 6443040796)) (node (node (lf 57727112241161) (lf 114356189265968) (lf 57727112241161) (lf 57727112241161)) (lf 16980353229) (lf 3228003) (lf 102266661453876))) (node (node (node (lf 4630585349) (lf 738665108900970504) (lf 4630585349) (lf 4630585349)) (lf 103915996881045) (lf 62129856897103) (lf 138546787385379)) (node (node (lf 87420906365063) (lf 87970863185940) (lf 87420906365063) (lf 87420906365063)) (lf 46734412128261) (lf 16980598973) (lf 16912449560)) (node (node (lf 10551960982613777399822) (lf 90163711967268) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 44535523156041) (lf 3178801) (lf 98966650126366)) (node (node (lf 1400875) (lf 12617318456) (lf 1400875) (lf 1400875)) (lf 1990887) (lf 3178869) (lf 131953878499386))) (node (node (node (lf 1006706695) (lf 7674647250169005228040) (lf 1006706695) (lf 1006706695)) (lf 105016045559979) (lf 62129856913457) (lf 918821195066474526)) (node (node (lf 720655664502898824) (lf 90170691354660) (lf 720655664502898824) (lf 720655664502898824)) (lf 12101424440460528091144) (lf 2072769) (lf 918821190502694940)) (node (node (lf 417827) (lf 855787294299766820) (lf 417827) (lf 417827)) (lf 12544200348022960848916) (lf 3408193) (lf 7527136360068471586846)) (node (node (lf 130304812884133) (lf 1062963873886077008) (lf 130304812884133) (lf 130304812884133)) (lf 15906676933) (lf 286744) (lf 13825114190))) (node (node (node (lf 92368171745412) (lf 8707800026287440527368) (lf 92368171745412) (lf 92368171745412)) (lf 1135012671898730676) (lf 7986896947) (lf 105562780532800)) (node (node (lf 46732801187861) (lf 114359947362352) (lf 46732801187861) (lf 46732801187861)) (lf 100344827939109294114947140) (lf 3195149) (lf 13825064988)) (node (node (lf 1324114368224616482) (lf 103365502369834) (lf 1324114368224616482) (lf 1324114368224616482)) (lf 2056413) (lf 3424597) (lf 11274977320)) (node (lf 130854635782310) (lf 1925227) (lf 10603487262) (lf 8855364999165921312826)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131948912312404) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1482805) (lf 139104127639725) (lf 16913031292)) (node (node (lf 112709673787531) (lf 103363622862862) (lf 112709673787531) (lf 112709673787531)) (lf 1441187619047669808) (lf 17114816755) (lf 11274616856)) (node (node (lf 12550660251) (lf 114359947558992) (lf 12550660251) (lf 12550660251)) (lf 1695823) (lf 3227941) (lf 1135019264605519900)) (node (node (lf 57728185999397) (lf 130849266532400) (lf 57728185999397) (lf 57728185999397)) (lf 1040479) (lf 3228009) (lf 138550545711156))) (node (node (node (lf 2483200005) (lf 738665112659066888) (lf 2483200005) (lf 2483200005)) (lf 35737953542185) (lf 17114734831) (lf 102264245534744)) (node (node (lf 13892722831) (lf 738671706507608084) (lf 13892722831) (lf 13892722831)) (lf 125358017388738) (lf 14093884496544902529118) (lf 1080966172666970136)) (node (node (lf 104464343359642) (lf 801730897383931940) (lf 104464343359642) (lf 104464343359642)) (lf 62128917192783) (lf 3162419) (lf 102265185058846)) (node (node (lf 10994736881380117200906) (lf 1062963868517138488) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 1990851) (lf 3187075) (lf 112163071557696))) (node (node (node (lf 9597689991) (lf 74773770469384) (lf 9597689991) (lf 9597689991)) (lf 9224227824150620029098) (lf 62129722499121) (lf 1134993977180651550)) (node (node (lf 3422724115) (lf 90170691747876) (lf 3422724115) (lf 3422724115)) (lf 5302231115) (lf 3195139) (lf 1134993975837704220)) (node (node (lf 95119098552453) (lf 936838890231824420) (lf 95119098552453) (lf 95119098552453)) (lf 974919) (lf 3547567) (lf 8855364983772758523934)) (node (node (lf 1062944631225090188) (lf 130854501073000) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 7986815079) (lf 102259078152216) (lf 16107044948))) (node (node (node (lf 2885804043) (lf 720657313635139596) (lf 2885804043) (lf 2885804043)) (lf 35738356244511) (lf 68727329300565) (lf 131951059927112)) (node (node (lf 12080816260) (lf 936846589766008882) (lf 12080816260) (lf 12080816260)) (lf 130305886871749) (lf 3211535) (lf 16912449564)) (node (node (lf 15503515783) (lf 12616925232) (lf 15503515783) (lf 15503515783)) (lf 2056347) (lf 3359067) (lf 12081004596)) (node (lf 167130062790696) (lf 8255299691) (lf 1134993975838007326) (lf 1135009369001033786)))) (node (node (node (node (lf 1204359) (lf 7010393326728413020168) (lf 1204359) (lf 1204359)) (lf 29140480991253) (lf 139104396091565) (lf 1080966172666970147)) (node (node (lf 918813498284261508) (lf 1062952875682791438) (lf 918813498284261508) (lf 918813498284261508)) (lf 565315) (lf 16846250171) (lf 864790088797028376)) (node (node (lf 1279038238836817932) (lf 747687701318516772) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 100949364644900102929465358) (lf 3227943) (lf 138546787385372)) (node (node (lf 57727649128457) (lf 855787295239290930) (lf 57727649128457) (lf 57727649128457)) (lf 193520556818524) (lf 3195245) (lf 864790090944610356))) (node (node (node (lf 10000343173) (lf 7674593206973476683784) (lf 10000343173) (lf 10000343173)) (lf 1405158271937314856) (lf 17114718439) (lf 9664266268)) (node (node (lf 79724190736521) (lf 801722105317441556) (lf 79724190736521) (lf 79724190736521)) (lf 1026932878448541828) (lf 17114816751) (lf 1144027563506122776)) (node (node (lf 106113677910161) (lf 801730900605157412) (lf 106113677910161) (lf 106113677910161)) (lf 62128917192777) (lf 3178809) (lf 131951999451166)) (node (node (lf 12550758539) (lf 104466221957182) (lf 12550758539) (lf 12550758539)) (lf 7047258181) (lf 3441021) (lf 138551351017536))) (node (node (node (lf 22541666164743) (lf 103363220668424) (lf 22541666164743) (lf 22541666164743)) (lf 106115557187765) (lf 13577312605488510795824) (lf 12080775220)) (node (node (lf 1220629) (lf 103365234393126) (lf 1220629) (lf 1220629)) (lf 13758980235) (lf 3293443) (lf 1409052)) (node (node (lf 99517413499013) (lf 882808892198256678) (lf 99517413499013) (lf 99517413499013)) (lf 1007709) (lf 3260741) (lf 1144001175227203614)) (node (node (lf 11476983951) (lf 1071961172301643838) (lf 11476983951) (lf 11476983951)) (lf 7449927719) (lf 286748) (lf 16912449632))) (node (node (node (lf 11476770955) (lf 6567779557548658819084) (lf 11476770955) (lf 11476770955)) (lf 1432179870104240158) (lf 8523800691) (lf 86863432089624)) (node (node (lf 1261021641035644936) (lf 114359947362360) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 114912724033677) (lf 3424537) (lf 102261024309276)) (node (node (lf 31338833174565) (lf 7785087024) (lf 31338833174565) (lf 31338833174565)) (lf 8389402717) (lf 3375457) (lf 12483657786)) (node (lf 1369155863667154984) (lf 16846266603) (lf 13087752250) (lf 918839883542921280)))) (node (node (node (node (lf 873778601320824964) (lf 7674512142180183867400) (lf 873778601320824964) (lf 873778601320824964)) (lf 64325255864357) (lf 139104127393965) (lf 113262784528456)) (node (node (lf 1215988393071165446) (lf 801728704534691860) (lf 1215988393071165446) (lf 1215988393071165446)) (lf 1613893) (lf 1711436586065756252) (lf 13825064984)) (node (node (lf 1279072873654419468) (lf 6567806592340562624548) (lf 1279072873654419468) (lf 1279072873654419468)) (lf 1071971074416656526) (lf 3195179) (lf 92369580261406)) (node (node (lf 11342758052) (lf 936846586813218866) (lf 11342758052) (lf 11342758052)) (lf 106994141370981130044981282) (lf 3285391) (lf 112162668904506))) (node (node (node (lf 11074117765) (lf 103363220209672) (lf 11074117765) (lf 11074117765)) (lf 11585104751532957909018) (lf 62129856946281) (lf 131951059927068)) (node (node (lf 88520417976457) (lf 103364026073108) (lf 88520417976457) (lf 88520417976457)) (lf 57729796874309) (lf 2089213) (lf 756691601501437980)) (node (node (lf 12886220944) (lf 103365099323428) (lf 12886220944) (lf 12886220944)) (lf 131955422773452) (lf 3162431) (lf 7600896314765679738910)) (node (node (lf 130303739125925) (lf 107764756840516) (lf 130303739125925) (lf 130303739125925)) (lf 7315693605) (lf 3383707) (lf 16107044936))) (node (node (node (lf 9740205152083657170950) (lf 7674701293364533772296) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 139100906021037) (lf 16175177937) (lf 1179732)) (node (node (lf 29139004497941) (lf 93469226631210) (lf 29139004497941) (lf 29139004497941)) (lf 59928551710733) (lf 3227913) (lf 12482723868)) (node (node (lf 1026915284316102788) (lf 801734195918815274) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 614427) (lf 3359055) (lf 105564391079976)) (node (node (lf 12819161231) (lf 1071986461069115496) (lf 12819161231) (lf 12819161231)) (lf 108807456308923179341512744) (lf 13086916636) (lf 102261024423994))) (node (node (node (lf 1155085) (lf 801717707270930444) (lf 1155085) (lf 1155085)) (lf 12819325087) (lf 8389615731) (lf 6442680344)) (node (node (lf 1269787) (lf 104466222415934) (lf 1269787) (lf 1269787)) (lf 121509793800333) (lf 3473693) (lf 927847081589604380)) (node (node (lf 26940786663433) (lf 129754989428784) (lf 26940786663433) (lf 26940786663433)) (lf 6241820701) (lf 3490145) (lf 16107536496)) (node (lf 11289920812058490978322) (lf 1941613) (lf 688163) (lf 1080969471202066496))))) (node (node (node (node (node (lf 90117) (lf 1135019264605683788) (lf 90117) (lf 90117)) (lf 133053390684339) (lf 13429734148749317144652) (lf 1597536)) (node (node (lf 1207006483456303114) (lf 1062952875548573708) (lf 1207006483456303114) (lf 1207006483456303114)) (lf 35738356228145) (lf 16980599027) (lf 86867861291032)) (node (node (lf 3959676955) (lf 130854501482606) (lf 3959676955) (lf 3959676955)) (lf 8707800064226900869260) (lf 3522847) (lf 927853678659469340)) (node (node (lf 31339370061861) (lf 1062963868517138480) (lf 31339370061861) (lf 31339370061861)) (lf 16913244364) (lf 3309923) (lf 105565196386356))) (node (node (node (lf 1409392645) (lf 6567779555349635563528) (lf 1409392645) (lf 1409392645)) (lf 103366241173668) (lf 69826572574799) (lf 138546787385411)) (node (node (lf 9731956871) (lf 1062937482922655764) (lf 9731956871) (lf 9731956871)) (lf 97926681079912863791333380) (lf 16980484285) (lf 17046683672)) (node (node (lf 88521357615247) (lf 103365099257892) (lf 88521357615247) (lf 88521357615247)) (lf 53331750412365) (lf 3211569) (lf 6862999530218191224862)) (node (node (lf 1342104577679573002) (lf 129754989428792) (lf 1342104577679573002) (lf 1342104577679573002)) (lf 1892547) (lf 3277173) (lf 138550948364346))) (node (node (node (lf 2617319431) (lf 801715508247674888) (lf 2617319431) (lf 2617319431)) (lf 103916399648939) (lf 62129856716849) (lf 927828394321231902)) (node (node (lf 936828446616682632) (lf 103365100175396) (lf 936828446616682632) (lf 936828446616682632)) (lf 12101532530700077023240) (lf 1974465) (lf 927828389891653660)) (node (node (lf 10773348927599102173218) (lf 103365099716644) (lf 10773348927599102173218) (lf 10773348927599102173218)) (lf 12544308438262509879316) (lf 3440961) (lf 864777995511398430)) (node (node (lf 130303739076749) (lf 1071971073140834384) (lf 130303739076749) (lf 130303739076749)) (lf 15906676901) (lf 548888) (lf 13825212494))) (node (node (node (lf 1006739467) (lf 8781587002582412951560) (lf 1006739467) (lf 1006739467)) (lf 1135012671898730668) (lf 16846315699) (lf 927847086018904128)) (node (node (lf 98966046916740) (lf 10738270256) (lf 98966046916740) (lf 98966046916740)) (lf 100344237589254090412032012) (lf 3244301) (lf 688156)) (node (node (lf 10847144904496058220550) (lf 1062952877561839658) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 1810587) (lf 3490133) (lf 11275075624)) (node (lf 130853293572238) (lf 7449976939) (lf 10603749406) (lf 9298086856935755857978)))) (node (node (node (node (lf 1106053) (lf 1135039055815114848) (lf 1106053) (lf 1106053)) (lf 31339638579237) (lf 130307900154029) (lf 17046683683)) (node (node (lf 95117487743109) (lf 801718806782558222) (lf 95117487743109) (lf 95117487743109)) (lf 175926222979120) (lf 17114816747) (lf 864783491727163416)) (node (node (lf 12550627475) (lf 1071971071261786192) (lf 12550627475) (lf 12550627475)) (lf 61028197556239) (lf 3309861) (lf 1144026463994478620)) (node (node (lf 57727112224777) (lf 1071986461069115440) (lf 57727112224777) (lf 57727112224777)) (lf 778271) (lf 3309929) (lf 139650057355316))) (node (node (node (lf 4630683653) (lf 747672308155727880) (lf 4630683653) (lf 4630683653)) (lf 35737953542169) (lf 16175194319) (lf 138548129792024)) (node (node (lf 10671480971) (lf 846766899831537684) (lf 10671480971) (lf 10671480971)) (lf 112163408068740) (lf 14093884496544902398014) (lf 1135009369000722456)) (node (node (lf 855771900802187406) (lf 846774597486788644) (lf 855771900802187406) (lf 855771900802187406)) (lf 53331750395977) (lf 3195187) (lf 105563719991326)) (node (node (lf 12550774955) (lf 129749620686904) (lf 12550774955) (lf 12550774955)) (lf 1089999768121016514) (lf 3219847) (lf 113262583201856))) (node (node (node (lf 11208302727) (lf 855787292420718600) (lf 11208302727) (lf 11208302727)) (lf 9224227824150620029082) (lf 62129454063665) (lf 98967590404148)) (node (node (lf 82814444134824463330082835) (lf 1062939682751217700) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 7181295691) (lf 3219847) (lf 1144001175226662940)) (node (node (lf 125905692598437) (lf 91263223595046) (lf 125905692598437) (lf 125905692598437)) (lf 581655) (lf 3178821) (lf 9298086841542593069086)) (node (node (lf 1062952877763674252) (lf 1071986466303623276) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 7047274567) (lf 131948911812632) (lf 16912449620))) (node (node (node (lf 5033287691) (lf 747685508469276684) (lf 5033287691) (lf 5033287691)) (lf 69823350956091) (lf 68727329169461) (lf 112159850496076)) (node (node (lf 2080579607) (lf 97867273240626) (lf 2080579607) (lf 2080579607)) (lf 112713566560397) (lf 3244303) (lf 17046683676)) (node (node (lf 126455112851590) (lf 114354578456624) (lf 126455112851590) (lf 126455112851590)) (lf 137453719077018) (lf 3391835) (lf 864790096044884020)) (node (lf 1369155863667154984) (lf 7449960491) (lf 1597612) (lf 9372080998813587701818)))) (node (node (node (node (lf 1597575) (lf 7674476113383164837896) (lf 1597575) (lf 1597575)) (lf 64324987412517) (lf 132507057627309) (lf 1080966172667043898)) (node (node (lf 1171471) (lf 738678309751390228) (lf 1171471) (lf 1171471)) (lf 614467) (lf 2072701) (lf 12482723864)) (node (node (lf 10478164980977407000588) (lf 6567788577942053109796) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 100949364644900102929432590) (lf 3309863) (lf 139646433230876)) (node (node (lf 57728185999369) (lf 936852088532107314) (lf 57728185999369) (lf 57728185999369)) (lf 193520556818512) (lf 3244397) (lf 1080962874132299828))) (node (node (node (lf 11074084997) (lf 747672311913824264) (lf 11074084997) (lf 11074084997)) (lf 1405154423310975000) (lf 17114718415) (lf 112159850332188)) (node (node (lf 88520417992845) (lf 103364025581588) (lf 88520417992845) (lf 88520417992845)) (lf 5302198343) (lf 17114816703) (lf 138546787385368)) (node (node (lf 10805821584) (lf 8707664933691781955620) (lf 10805821584) (lf 10805821584)) (lf 114912858316945) (lf 3227961) (lf 138549069316126)) (node (node (lf 1053944578930204810) (lf 1062953978281427006) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 7047258149) (lf 3506557) (lf 139650862661696))) (node (node (node (lf 40133852209159) (lf 1062952875280138248) (lf 40133852209159) (lf 40133852209159)) (lf 106115557187757) (lf 13577312605488242360368) (lf 837768496401563700)) (node (node (lf 15944596496403) (lf 93469226237994) (lf 15944596496403) (lf 15944596496403)) (lf 1679437) (lf 3350935) (lf 12080021532)) (node (node (lf 125906229502117) (lf 103365233934374) (lf 125906229502117) (lf 125906229502117)) (lf 761883) (lf 3408201) (lf 9298239963929923944478)) (node (node (lf 16040419495) (lf 1062963868517335120) (lf 16040419495) (lf 16040419495)) (lf 16040911015) (lf 548892) (lf 17046683744))) (node (node (node (lf 13624254603) (lf 738667312487628812) (lf 13624254603) (lf 13624254603)) (lf 1432213955031851066) (lf 8523800679) (lf 229400)) (node (node (lf 1261038683667218452) (lf 10738270264) (lf 1261038683667218452) (lf 1261038683667218452)) (lf 130306960662733) (lf 3375389) (lf 1080966172666970140)) (node (node (lf 22542605918217) (lf 107764756545584) (lf 22542605918217) (lf 22542605918217)) (lf 6510321693) (lf 3408225) (lf 12886310976)) (node (lf 1369155863667154984) (lf 15906726091) (lf 13087801408) (lf 9371864829330008408128)))) (node (node (node (node (lf 1089541) (lf 103364831543304) (lf 1089541) (lf 1089541)) (lf 64325255864341) (lf 9298240007368016167116) (lf 927853686511222860)) (node (node (lf 1216014781350232070) (lf 87970862792724) (lf 1216014781350232070) (lf 1216014781350232070)) (lf 46734412161093) (lf 1711436586065690716) (lf 688152)) (node (node (lf 1302559) (lf 765702100364902436) (lf 1302559) (lf 1302559)) (lf 130855844044942) (lf 3244331) (lf 7084306415907579953182)) (node (node (lf 92919873962120) (lf 1062947376379822130) (lf 92919873962120) (lf 92919873962120)) (lf 1892581) (lf 3457393) (lf 113262180548666))) (node (node (node (lf 13221601413) (lf 855758700152225800) (lf 13221601413) (lf 13221601413)) (lf 11585104751532957843482) (lf 62129856946257) (lf 10604380190)) (node (node (lf 114908697043081) (lf 765702107344224292) (lf 114908697043081) (lf 114908697043081)) (lf 44535120437257) (lf 2089201) (lf 10603446300)) (node (node (lf 303139) (lf 936838887815708708) (lf 303139) (lf 303139)) (lf 696403) (lf 3244351) (lf 8855274911780210950174)) (node (node (lf 103915460059277) (lf 1062957276816310340) (lf 103915460059277) (lf 103915460059277)) (lf 7852564549) (lf 3506559) (lf 13690896460))) (node (node (node (lf 9740205152083657170948) (lf 8781505937789120135176) (lf 9740205152083657170948) (lf 9740205152083657170948)) (lf 106115557138605) (lf 132507124990160) (lf 1179744)) (node (node (lf 46731190542357) (lf 93469226729514) (lf 46731190542357) (lf 46731190542357)) (lf 44535388872717) (lf 3293449) (lf 12885426204)) (node (node (lf 1026919682362613892) (lf 801734199945347114) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 1007643) (lf 3457359) (lf 11274879016)) (node (lf 16040583335) (lf 13282128667113555558440) (lf 13087014940) (lf 1135009369000837178))) (node (node (node (lf 42333143932939) (lf 76973599031308) (lf 42333143932939) (lf 42333143932939)) (lf 17114325179) (lf 8389615723) (lf 94568603435032)) (node (node (lf 2080612379) (lf 107764757299268) (lf 2080612379) (lf 2080612379)) (lf 130305886822541) (lf 3522845) (lf 105558753935388)) (node (node (lf 57727649128487) (lf 130854501072944) (lf 57727649128487) (lf 57727649128487)) (lf 8389369933) (lf 3514795) (lf 16912842876)) (node (lf 102816485367955) (lf 68727060930667) (lf 688195) (lf 927853678659469384))))) (node (node (node (node (node (lf 90119) (lf 1135020364117311566) (lf 90119) (lf 90119)) (lf 133052988022930) (lf 13429788191944845590604) (lf 16107044899)) (node (node (lf 1207006483456303108) (lf 855760901994168332) (lf 1207006483456303108) (lf 1207006483456303108)) (lf 175926223028280) (lf 16980599019) (lf 1080950779503951896)) (node (node (lf 10671579283) (lf 936853186835775550) (lf 10671579283) (lf 10671579283)) (lf 8707854107422429315212) (lf 3178789) (lf 112155823800348)) (node (node (lf 26940786647049) (lf 1071971067906097200) (lf 26940786647049) (lf 26940786647049)) (lf 794719) (lf 3178857) (lf 12080283700))) (node (node (node (lf 2483134469) (lf 846766899026231304) (lf 2483134469) (lf 2483134469)) (lf 103366241173652) (lf 16175194347) (lf 86871082516504)) (node (node (lf 10671497359) (lf 87970863284244) (lf 10671497359) (lf 10671497359)) (lf 97926681115941660810297348) (lf 16980353213) (lf 102259413696536)) (node (node (lf 105014166282395) (lf 90166933192740) (lf 105014166282395) (lf 105014166282395)) (lf 62127843434573) (lf 3244337) (lf 7084360459103108497438)) (node (node (lf 1342130966965346338) (lf 12617416760) (lf 1342130966965346338) (lf 1342130966965346338)) (lf 1990891) (lf 3252619) (lf 139650460008506))) (node (node (node (lf 1543626759) (lf 103363220275208) (lf 1543626759) (lf 1543626759)) (lf 103916399648923) (lf 62129722695761) (lf 86871083057182)) (node (node (lf 936836693155233932) (lf 855774099891798052) (lf 936836693155233932) (lf 936836693155233932)) (lf 12101532530700077006856) (lf 139654890127552) (lf 86867861291036)) (node (node (lf 10773348921001831055364) (lf 1062952877159186468) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 679959) (lf 3506497) (lf 864777996316704798)) (node (node (lf 846771849111306380) (lf 114361826705488) (lf 846771849111306380) (lf 846771849111306380)) (lf 15369543845) (lf 1597464) (lf 131955220676686))) (node (node (node (lf 2885787659) (lf 936823497069035528) (lf 2885787659) (lf 2885787659)) (lf 1135012671898681516) (lf 16779206834) (lf 105562780729408)) (node (node (lf 10000416900) (lf 10738368560) (lf 10000416900) (lf 10000416900)) (lf 100344827939109294114947084) (lf 3293453) (lf 786460)) (node (node (lf 11342766215) (lf 97860293378096) (lf 11342766215) (lf 11342766215)) (lf 2056395) (lf 3359063) (lf 864783493874843688)) (node (lf 130854635782286) (lf 7315742795) (lf 13087522846) (lf 9371873833230728282170)))) (node (node (node (node (lf 1204357) (lf 1144052852273938528) (lf 1204357) (lf 1204357)) (lf 31339638579221) (lf 132507057823917) (lf 17046683715)) (node (node (lf 112711552868493) (lf 882808890587643918) (lf 112711552868493) (lf 112711552868493)) (lf 12953559201) (lf 17114816699) (lf 1409048)) (node (node (lf 12550627467) (lf 10738368616) (lf 12550627467) (lf 12550627467)) (lf 100949364644900102929465414) (lf 3162407) (lf 113256140750876)) (node (node (lf 31339370061833) (lf 103366038847538) (lf 31339370061833) (lf 31339370061833)) (lf 1585320401457348688) (lf 3342697) (lf 7084387492795500675124))) (node (node (node (lf 4630814725) (lf 747672308692598792) (lf 4630814725) (lf 4630814725)) (lf 31339638497305) (lf 17114718443) (lf 139647641436184)) (node (node (lf 10671480967) (lf 738671710534139924) (lf 10671480967) (lf 10671480967)) (lf 1026932878448541828) (lf 14093884496544365527102) (lf 1144016568389681176)) (node (node (lf 104464343359630) (lf 7010564478907416199204) (lf 104464343359630) (lf 104464343359630)) (lf 62127843418185) (lf 3227955) (lf 10603888670)) (node (node (lf 11611234443) (lf 882809993186279486) (lf 11611234443) (lf 11611234443)) (lf 7315726437) (lf 3391869) (lf 12885590080))) (node (node (node (lf 11208351879) (lf 882808890184990728) (lf 11208351879) (lf 11208351879)) (lf 9224227824150619963546) (lf 13577312605488510992464) (lf 1409168)) (node (node (lf 10403094675) (lf 90170691846180) (lf 10403094675) (lf 10403094675)) (lf 5302214667) (lf 3227907) (lf 11274616860)) (node (node (lf 99517145063557) (lf 91266444820518) (lf 99517145063557) (lf 99517145063557)) (lf 974871) (lf 3195205) (lf 1144001175227105310)) (node (node (lf 1062952877763625100) (lf 129754989494380) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 7047274535) (lf 131948912074776) (lf 17046683732))) (node (node (node (lf 9597722763) (lf 87970325921804) (lf 9597722763) (lf 9597722763)) (lf 69823350956063) (lf 13724936101522781798452) (lf 1080976070419546188)) (node (node (lf 1677910023) (lf 12617777208) (lf 1677910023) (lf 1677910023)) (lf 130305886871693) (lf 3293455) (lf 864793387331960860)) (node (node (lf 1384489) (lf 6979780656) (lf 1384489) (lf 1384489)) (lf 6510321749) (lf 3490139) (lf 918833291573428276)) (node (lf 167133284016168) (lf 7181262891) (lf 12482723875) (lf 105559559307328)))) (node (node (node (node (lf 1597579) (lf 846754804398145544) (lf 1597579) (lf 1597579)) (lf 64324987412501) (lf 139104127590573) (lf 107215269199936)) (node (node (lf 43432789794827) (lf 765699907515662356) (lf 43432789794827) (lf 43432789794827)) (lf 1614019) (lf 14020088513050675347548) (lf 12885426200)) (node (node (lf 1279072873654468628) (lf 747687701855387684) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 130855844045002) (lf 3326247) (lf 1144046255204073500)) (node (node (lf 92919941079177) (lf 103366039339058) (lf 92919941079177) (lf 92919941079177)) (lf 843877) (lf 3309933) (lf 105565599039546))) (node (node (node (lf 13221568645) (lf 7674611221371986198536) (lf 13221568645) (lf 13221568645)) (lf 1531963) (lf 9372026984762366017742) (lf 113259361976348)) (node (node (lf 88520417992841) (lf 81371645542420) (lf 88520417992841) (lf 88520417992841)) (lf 6912860231) (lf 17114718399) (lf 139646433230872)) (node (node (lf 12886220958) (lf 8781451909986754379812) (lf 12886220958) (lf 12886220958)) (lf 132505178595473) (lf 3359035) (lf 139648580960286)) (node (node (lf 103915460059301) (lf 104466222055486) (lf 103915460059301) (lf 103915460059301)) (lf 7852630117) (lf 3539325) (lf 688200))) (node (node (node (lf 40134926082057) (lf 1071960074534895624) (lf 40134926082057) (lf 40134926082057)) (lf 103916399665325) (lf 16175194349) (lf 12483428410)) (node (node (lf 46731190509587) (lf 103365502828586) (lf 46731190509587) (lf 46731190509587)) (lf 59928551710789) (lf 3514795) (lf 864790088797028380)) (node (node (lf 810742502202318980) (lf 1062952877293404198) (lf 810742502202318980) (lf 810742502202318980)) (lf 680011) (lf 3424585) (lf 9372080983420424912926)) (node (node (lf 16040583339) (lf 1071971067906293840) (lf 16040583339) (lf 16040583339)) (lf 62129453998121) (lf 1597468) (lf 138554572243056))) (node (node (node (lf 11476787339) (lf 103363488645132) (lf 11476787339) (lf 11476787339)) (lf 12953575611) (lf 2056315) (lf 102258473926680)) (node (node (lf 1261038683667218440) (lf 129753110380600) (lf 1261038683667218440) (lf 1261038683667218440)) (lf 130306155323533) (lf 3391773) (lf 1135009369000722460)) (node (node (lf 57727112241189) (lf 114361826410544) (lf 57727112241189) (lf 57727112241189)) (lf 6241820749) (lf 3440993) (lf 1409108)) (node (lf 1466419) (lf 15906726059) (lf 13691805772) (lf 927847082797678656)))) (node (node (node (node (lf 872488965) (lf 936836692550746120) (lf 872488965) (lf 872488965)) (lf 64324987297813) (lf 9298240007368016167084) (lf 13087014996)) (node (node (lf 87420906365067) (lf 103364831641620) (lf 87420906365067) (lf 87420906365067)) (lf 42336097181701) (lf 14020088513050675347548) (lf 786456)) (node (node (lf 10551960965571011592206) (lf 765702104391434276) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 130855776895118) (lf 3309867) (lf 756691605259616286)) (node (node (lf 11342758024) (lf 1071954575634579506) (lf 11342758024) (lf 11342758024)) (lf 1990885) (lf 3482023) (lf 12482936890))) (node (node (node (lf 11074183301) (lf 936823494652854280) (lf 11074183301) (lf 11074183301)) (lf 11585104749883086422042) (lf 62129856946225) (lf 837756401773658142)) (node (node (lf 114909770817677) (lf 90170691289124) (lf 114909770817677) (lf 114909770817677)) (lf 57729259970569) (lf 2089153) (lf 837756396002066460)) (node (node (lf 319523) (lf 90166933258276) (lf 319523) (lf 319523)) (lf 679955) (lf 3350935) (lf 9297996769550045495326)) (node (node (lf 130304812884139) (lf 1071964476071067716) (lf 130304812884139) (lf 130304812884139)) (lf 7852564517) (lf 3539327) (lf 13690994764))) (node (node (node (lf 92918464454791) (lf 7674728314962298044424) (lf 92918464454791) (lf 92918464454791)) (lf 139101174472885) (lf 8255348851) (lf 16107307120)) (node (node (lf 46732801155093) (lf 10737877040) (lf 46732801155093) (lf 46732801155093)) (lf 59928820162573) (lf 3326217) (lf 589852)) (node (node (lf 1026919682631049348) (lf 93466273447978) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 104576584825608356753915930) (lf 3490127) (lf 112161460944936)) (node (lf 16040386703) (lf 13282160193960348811304) (lf 138551552344092) (lf 9298077849736501100602))) (node (node (node (lf 1206980094170578948) (lf 855787292689154060) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 140200551866527) (lf 8389615675) (lf 10603446296)) (node (node (lf 1946378259) (lf 114361827065936) (lf 1946378259) (lf 1946378259)) (lf 130306960629901) (lf 3359007) (lf 105559559241756)) (node (node (lf 31338833174537) (lf 882809985133166640) (lf 31338833174537) (lf 31338833174537)) (lf 6241755165) (lf 3539297) (lf 17047060606)) (node (lf 133603213615283) (lf 68727060930661) (lf 1597524) (lf 6443139144))))) (node (node (node (node (node (lf 548875) (lf 9372081009808703979598) (lf 548875) (lf 548875)) (lf 133053390676114) (lf 132507057873069) (lf 16107044931)) (node (node (lf 95117487743115) (lf 6567779558648170446862) (lf 95117487743115) (lf 95117487743115)) (lf 175926223028272) (lf 16980598971) (lf 1134993975837704216)) (node (node (lf 10671579275) (lf 104464343007294) (lf 10671579275) (lf 10671579275)) (lf 8707854109071898083468) (lf 3195173) (lf 112156629106716)) (node (node (lf 57727649128485) (lf 129749620686896) (lf 57727649128485) (lf 57727649128485)) (lf 778319) (lf 3211625) (lf 12080382004))) (node (node (node (lf 4630618117) (lf 7674584199774221926408) (lf 4630618117) (lf 4630618117)) (lf 103366241058964) (lf 16175194343) (lf 1179672)) (node (node (lf 113810124972175) (lf 6567779561946705330196) (lf 113810124972175) (lf 113810124972175)) (lf 97926681115943859833552900) (lf 1139548160517701820) (lf 927843783054671896)) (node (node (lf 105014166282383) (lf 90167738499108) (lf 105014166282383) (lf 105014166282383)) (lf 53331750412361) (lf 3326257) (lf 810734800788160542)) (node (node (lf 1342130965958639626) (lf 114356189265976) (lf 1342130965958639626) (lf 1342130965958639626)) (lf 1925315) (lf 3449251) (lf 12885491776))) (node (node (node (lf 2617368583) (lf 936823494652919816) (lf 2617368583) (lf 2617368583)) (lf 7010609527555859234970) (lf 62129722695729) (lf 1080950781652107294)) (node (node (lf 936836693155233928) (lf 936838893184614436) (lf 936836693155233928) (lf 936836693155233928)) (lf 1663051) (lf 3187075) (lf 1080950779503951900)) (node (node (lf 99517413531813) (lf 103365099814948) (lf 99517413531813) (lf 99517413531813)) (lf 778263) (lf 3522881) (lf 9371810767442782191646)) (node (node (lf 1062952877763674276) (lf 129754989428840) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 7449944167) (lf 102258473984024) (lf 786516))) (node (node (node (lf 1812062219) (lf 846754804666581004) (lf 1812062219) (lf 1812062219)) (lf 1564735) (lf 68727329415253) (lf 112159850332232)) (node (node (lf 12080816274) (lf 97867272749106) (lf 12080816274) (lf 12080816274)) (lf 130306155323595) (lf 3162383) (lf 16107044892)) (node (node (lf 15503532199) (lf 97864319909936) (lf 15503532199) (lf 15503532199)) (lf 1663131) (lf 3424599) (lf 1144006672785145896)) (node (lf 62126769446953) (lf 7315742763) (lf 1134993975837745182) (lf 1135009369000935482)))) (node (node (node (node (lf 1597573) (lf 12617777235) (lf 1597573) (lf 1597573)) (lf 64325255864371) (lf 139104396091597) (lf 17047249022)) (node (node (lf 112711552835717) (lf 103363623321614) (lf 112711552835717) (lf 112711552835717)) (lf 106115624304800) (lf 16846315707) (lf 12080021528)) (node (node (lf 837756402512576650) (lf 129753110446188) (lf 837756402512576650) (lf 837756402512576650)) (lf 100948774286038799349235726) (lf 3211559) (lf 131948912312348)) (node (node (lf 57728186064937) (lf 97864319959090) (lf 57728186064937) (lf 57728186064937)) (lf 1585320401457348688) (lf 3178861) (lf 864790090139303988))) (node (node (node (lf 9463472261) (lf 846767998537875464) (lf 9463472261) (lf 9463472261)) (lf 35737953443865) (lf 16040943823) (lf 1179676)) (node (node (lf 13892837519) (lf 801722101290909716) (lf 13892837519) (lf 13892837519)) (lf 125357547602052) (lf 14093884494345342271550) (lf 105558753935384)) (node (node (lf 104464276209806) (lf 7674647265562168016932) (lf 104464276209806) (lf 104464276209806)) (lf 62128917192781) (lf 3309875) (lf 10603986974)) (node (node (lf 15772000427) (lf 936853188714823742) (lf 15772000427) (lf 15772000427)) (lf 7852597349) (lf 3416479) (lf 12885688384))) (node (node (node (lf 1122313) (lf 936852085713534984) (lf 1122313) (lf 1122313)) (lf 9224227823600260169882) (lf 13577312605488510992432) (lf 102266125287482)) (node (node (lf 12013707411) (lf 91270202916902) (lf 12013707411) (lf 12013707411)) (lf 13893214411) (lf 3252619) (lf 864783491727163420)) (node (node (lf 125906229469349) (lf 91266444886054) (lf 125906229469349) (lf 125906229469349)) (lf 12618104422855913029654) (lf 3227973) (lf 1134993975838244894)) (node (node (lf 12819194023) (lf 882809987549134910) (lf 12819194023) (lf 12819194023)) (lf 7986864231) (lf 139651063988248) (lf 16107044960))) (node (node (node (lf 10403029131) (lf 87970326413324) (lf 10403029131) (lf 10403029131)) (lf 69823216705567) (lf 13724904574675183108148) (lf 1144052853481914492)) (node (node (lf 2080563207) (lf 107762877497400) (lf 2080563207) (lf 2080563207)) (lf 130306155323589) (lf 3391763) (lf 918836583665713180)) (node (node (lf 26940786663461) (lf 129749620293680) (lf 26940786663461) (lf 26940786663461)) (lf 6510321741) (lf 3318163) (lf 1080962878159061044)) (node (lf 167133284139057) (lf 16040960235) (lf 12482797626) (lf 7600977398250670227520)))) (node (node (node (node (lf 1597587) (lf 7674485120582419595272) (lf 1597587) (lf 1597587)) (lf 31339638464533) (lf 130307497500845) (lf 112163272884296)) (node (node (lf 43432789794823) (lf 87970862727188) (lf 43432789794823) (lf 43432789794823)) (lf 1663171) (lf 1711436586065756268) (lf 13690830872)) (node (node (lf 1279072873654468620) (lf 747687705076613156) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 114363102478478) (lf 3162411) (lf 1144052852273938460)) (node (node (lf 92919873962120) (lf 855781793520402482) (lf 92919873962120) (lf 92919873962120)) (lf 876647) (lf 3342701) (lf 12482838586))) (node (node (node (lf 10000375941) (lf 74770549178376) (lf 10000375941) (lf 10000375941)) (lf 34638576115755) (lf 1974385) (lf 9664462876)) (node (node (lf 114909770817679) (lf 936852086518841364) (lf 114909770817679) (lf 114909770817679)) (lf 40136939708425) (lf 140204511707326) (lf 1144052852273938456)) (node (node (lf 105563922088080) (lf 801730901410463780) (lf 105563922088080) (lf 105563922088080)) (lf 132505178579089) (lf 3391803) (lf 7084387480700872769566)) (node (node (lf 95119232770189) (lf 936856487249707076) (lf 95119232770189) (lf 95119232770189)) (lf 7315693637) (lf 3359103) (lf 786504))) (node (node (node (lf 9740205152082650513412) (lf 7231979435594699227144) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 139100906021045) (lf 16175194321) (lf 12886081600)) (node (node (lf 15944596496389) (lf 936842191719497770) (lf 15944596496389) (lf 15944596496389)) (lf 42336231399437) (lf 3178761) (lf 98962489376796)) (node (node (lf 1026919682631073957) (lf 103365501911082) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 1007691) (lf 3391821) (lf 94569274966056)) (node (node (lf 16040419471) (lf 8781713142954398154832) (lf 16040419471) (lf 16040419471)) (lf 13282160193960349040680) (lf 13086818332) (lf 7527136375461634375738))) (node (node (node (lf 7453250302387237781643) (lf 801717703244398604) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12953575583) (lf 8523849851) (lf 105557411463192)) (node (node (lf 1261038683667202056) (lf 10738368568) (lf 1261038683667202056) (lf 1261038683667202056)) (lf 130306960629957) (lf 3440925) (lf 1144016568389681180)) (node (node (lf 31339370061863) (lf 12617318448) (lf 31339370061863) (lf 31339370061863)) (lf 8389369941) (lf 3473761) (lf 1409120)) (node (lf 11289920815357093109794) (lf 16040943787) (lf 13826023502) (lf 8855365002464456196160)))) (node (node (node (node (lf 2483101701) (lf 6125057697579801018376) (lf 2483101701) (lf 2483101701)) (lf 103915996995749) (lf 1957999) (lf 139651063988308)) (node (node (lf 9731956875) (lf 855771900063236116) (lf 9731956875) (lf 9731956875)) (lf 46734143692805) (lf 1711436585663037532) (lf 16107044888)) (node (node (lf 10551960982613777399830) (lf 801730896981262372) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 1712209) (lf 3326251) (lf 11544018974)) (node (node (lf 11342741640) (lf 114361826410552) (lf 11342741640) (lf 11342741640)) (lf 1925351) (lf 3506545) (lf 12483035194))) (node (node (node (lf 13221798021) (lf 74773770403848) (lf 13221798021) (lf 13221798021)) (lf 105016045559987) (lf 62129856913489) (lf 86871082860574)) (node (node (lf 114909770817673) (lf 801730904363253796) (lf 114909770817673) (lf 114909770817673)) (lf 57729796874249) (lf 2072817) (lf 864777994168942620)) (node (node (lf 352291) (lf 90167738564644) (lf 352291) (lf 352291)) (lf 64327135043605) (lf 3375425) (lf 9371783745845017919518)) (node (node (lf 103915460010125) (lf 114361826607184) (lf 103915460010125) (lf 103915460010125)) (lf 6778560549) (lf 1597584) (lf 131955086458956))) (node (node (node (lf 92918464454789) (lf 936823496263729160) (lf 92918464454789) (lf 92918464454789)) (lf 139100905971885) (lf 7852679219) (lf 16912613500)) (node (node (lf 46731190509573) (lf 12617777200) (lf 46731190509573) (lf 46731190509573)) (lf 59928551661581) (lf 3178765) (lf 13690830876)) (node (node (lf 1324080283297005574) (lf 936852087995236394) (lf 1324080283297005574) (lf 1324080283297005574)) (lf 1810635) (lf 3391829) (lf 113260972589096)) (node (lf 104465014505614) (lf 13282160193960214593576) (lf 139651063988252) (lf 9371864826031473524794))) (node (node (node (lf 9887797112474035109892) (lf 936852085981970444) (lf 9887797112474035109892) (lf 9887797112474035109892)) (lf 17114325151) (lf 8523833403) (lf 837756396002066456)) (node (node (lf 1946378251) (lf 12617777256) (lf 1946378251) (lf 1946378251)) (lf 8707854109071898132676) (lf 3408159) (lf 112155286896668)) (node (node (lf 57728185999399) (lf 104460584468528) (lf 57728185999399) (lf 57728185999399)) (lf 8389369885) (lf 3162467) (lf 131952938975316)) (node (lf 133603213598867) (lf 68727060930637) (lf 786467) (lf 131948912312392))))))
set_option maxRecDepth 524288 in
private def p15070 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x15e408f83530721122624584890755119624484648a570ccc16783008a2f15ec2bc450f820204520a1c0fb01d6050c08f450d81d60f42216c42d08620eaa27ac0db05db0cec17644e188fa126217cc389072215c42dc84fd0b6e0be21fac38907e9133e14284cb8af215ec2a244c78ae2123e2dc85b6883b15c44ef4405895616dc2dc853f05090fd61b881450b5a16bc2b9839087bf16bc2d643d1871609a4081811e877b16c41af83428753158c2bd85b309310b16162855f0b5e154a1cbc499051a277a1afc5a70ac10bf619d834307be277a17cc11f069a12aa176c3430ac2169c27b8114851b15742d6424b93d204520b0c5af09e9051623b84988287045427e85b909e500b6016814480eb06bc1d54007849620c414681430a0a16a428b850d108e001c413883d030604ec2cc816102be20d41cb807484970bb442c828d028614142d48517000e209c09d81cf03b60764125883485ef285428342ed907a001c41388470506060c14681430a0e16ac29181e88287211c0038827107a060c00388270276050c1de8864851b211c003882704322192125c863102e08c61f58069034d088617682fd06d5068e067815d806e038a0aac2f906d505361f3840481930a4419f82a4803701a400d403d80c601f200dc13b0345001e427801b000e217c01e8835027e05b441e81c1037e218440983e7088e01940d380718a2e131c5054007829a00f441a800707ce0fac4308863078601c40ae803903ba123a038c84f043e032442040078036053442f8007078e218c423803d106a04fc0b6883d00e2076c0ee8859102e123c14180690072069c0ae85170786131c4308521088e07aa038c14d10be001c1e3886302aa006c423803d106a04fc0b68a07107a0a0c1af81a5046214c428b4007909e01c410f8007108101c6423883d051a2164141884f140e01c43b540c9807a20d409f8a070442206443280c908be133c125428d829a213c4f8884110be281c41e800703b2076c2478863007211040ae89f50edd001e42f803d106a04fc110881910ca117c1d7824b098e145c2bf81a7000e0e62125c85f075e281c2d089fd08dd06ce2d28588821704340858018829b067400d4075800a069a039c5ab09c101c6146881c807b006c0b68a07107a211c50683a9029e01c4141884f10b200f410f881910ca2104064845f028201cc41881f90a56132c28783d102c101ce423883d00e20a0c0e7885880e301d442c82f7141a01c403a8859003605b441e81d50b321434263852103d610dc20e807280eb006c0b68551098e143403a8599106101d603a8a0d0ef2217c41e81d30882218a03aca0d029a01c60388075018619320a6c551098e14341fa826700360ea40a7814d141a05b40d98599106205940b385eb0ee600641d5825103f6092a1fac3f507ee116a20ec01b0752053c50683f50366107412b884e8aa3148400d816d03d220f2247ca070186192a1d4ca0d140e1da2125c3a9091e0064085824a8993132400443d187a215422ccc13d02c2057c1e8804710c6075c40b4597878e0bee22083d685ef073c41842b1852a0bec15842a785220eec19f82a6807b00f4110815c85d30bdc174836a8037006c427455183aa218a2a5c52d0b4a146a294c2950561056e2a885990b4505560ed88588037219441e801b044220644238155037e27dc42e885f067e063c3ab4155902605544fb885d10ca0eec00d822110320cfc503821f1082117c500801b0442206410f88410192219422f8141140e056a267c4c702b714a40fc41558036088440c821f10820324432845f0282281c0da81c1106a21841f38065034e146c267852d03f1006e4328a07107a00fc42e83bb00360f0c42f8861088e0554409830305be1db40da81571069055601c81bf02a9055e1f3813f0b2d006e432803f10ba0eec148815702b606d40df81c1003600f441a881310c2206409f806507ce0b7c19f81a7054e145c2d4854a942b16ac291459780ca0b7c201858f098e145c0d344d389a6165a508c5a90a1900fe01f83c502b5281e50388411422211a509c58f08052826504850c8a23133c2884a11841e2192503ca071032033c01e820901c508060678200941f14342d48520941b06d44274a0b8a4207b2503ca07108d2826263858507ad281e10d8864940b0f9c0d245198b5614621afc23706be2102501c5291403131c2d0846e8a6316a429849ff860e137a4f8c21f13e10ab614a803f078a0ab24fec33f10ba27ee14a803f078a0aba1afc21f109d0c1e2d4851686070c1c1af83028b2b1654272c56f09c927e6271854f8b4a153a4fbc03f078a0562284c5a50a1116062678581073127d61e1845a93e7100c28b85a90b1d27c611f8201040600341ce815c935716e427e482982f605bc414496f92de112c22489aa92df25b4222896e8923124424783aa820f1054097810700310f7e2b983dd8b5e157a1cac3df072a0f724f7c10700ed27b62b085a709ed27ae1b98113071e27a627a855d8b5e15ca171c2c905c5135626a855c868f0d341a384aa93cf121c0d5825904992796415883702fe20fa280c5010af616ea124c1010471091e1248369048d278e1f38400882b04140974409881210541d549e1821204a24efc38506da0e42039c86310c210f441e406f80de01cc1b549dd827605124edc0370121) (q (ReplayFast.packedGroup 6 0xd4424f42b180760f04158442780ba2812212c427084a0eaa458c047116129961b78a0682b300e40ac481d82062072531c3d302d5298616484770b75297e29681f682d30e8c0b480188093012c02481e294bb1cac3d9826f0f29055e1db815694b7012c0b54a5987ce069a52bc44103d52956136826b0e5128c6518807c931f01941f3898e8ef30dfc23e877894a7141c29181ec94a301a40d34a4f87d6069a282c441078e0f620d2c1a50a09292e21b88a69473102c1d5438f808e0e3a4fcc0fb06e6044a26cc4d90a491466034851903d10a8e10b894680ff009c15189f900fd279600f89dc934f01944d349a9804a27724d3c3eb131f07b428cc519034d25ae02383cd116307b45078162915f09dc457430f85660c9c18748af826228e2058c02f0162292a3fdc32f06520cc43fd48a787de106a2ddc329084616ec2548349071a156c18645bb93ca16ea415c373099f133c1c84821935225ac22389a6903f166c2bb4207840e061c0bd8191103d081e103818b02ea20aa103c8a71041004611380cf040d002e005801101c905661e18158914f060448843539436166208cc11906a624dc10d88a686a7086410b88b08233263c457821d125104460888353023129361b7838c949701b404841a5860e0692172c2e50ae50276082809d0259292604f80a30031291e02f805d003128de0988a36948b04240954105820a04a2521c46b05f929060d581ca8b170f6402b84db89b6162a51fc573014128f61648310947706ac1234a39814a04aa51bc277014a04b251ac0fb103928ce1ff847d09350d761ae85b287530ea41a1448b891612da518c50909c515961bb846b0aca2172517c351072128b61b6834285cb155c1724a2b85361dba514c1ab0499289e0d581c4944b07ac28cc5190a45157e080837f022d103e1b9855e81d3040408b40e78702103c17f400d81d200340734a23899a13ca510c477077927f6510877313fa1932510c7750da228543464a1f81b60de41254a1d904e286e4f480a09433036c50bc37913e1285606d837901f61ddc125c24b0141284e14b836a941b0db41c64a0b88d61382503c10304de11fc17c4a0582ca065a500c9f90545158e081856293fb04c438f49f7878214a24fac0fb023d27c62af89ed93d20e424f5c48d096d279628b838c93c30b2426648658566160a056c36d06560a6c2d740ab815602b400c485990b2129a431c39914250f961f284cc863710ac18d455b8ab615da430c3230b05217e247855908ee108c254834906250b1614d8375058a1dba2b1c26f103912562b1849490bb0ddc06e846b068521661b28304908f11dc254484186ae12a241ec1b1049920d6084812e90530acc18745b981520c6208ec0eb01f604722d8c373072203ec2b889ab023916be3b783dd0ae60e3226ac30d089a13542cf45ab88ee12aa24cc5b109310bde4ee82f703e516a61d989dc89a3134427745a786fe13822d2c0b500be041a2c8c3ff089916364d5857103f1160e164830c8aff0dcc1c6457b85c20d5c24d456f8ad60202173c2e706d515b61ac81148ad7002427145698a6202821cbc371072d13f61c284fc82870e2c0a144f586f213d22a9c3850aa515861c289ea85fb0db417e439386fe1582016c3bf0059057e0bc8828827f04fc50241218716048209ec13d02bd07e61c28392828305040fc41f7828207da0d3c13f034d06a609f81a8834b04fc0d242a385220a8a152c29105490c3e1c3830e86870cec1a144ab871212aa08ec38b023912b61c484ac89530e242544313870e0c4a186c38706190c461c3831086bb15ec1ae40098b4a002226cc5a509b114ce2d28532899316ac264454d8b561532283c5ab0a0d159e2d58590869f169c1a744af8b5e12ba065c5af0195155e2d78556899b16e426645358b7214d229ec53d0b1913b62b784ec89b715bc26d43998b520e6229cc5a90a71139e2d484e6873315fc1cc44ef8b060e621aec56d06b913362b4835c895f15ac1ae434f8ace0d3a065c4ef019500262668008871f0f340b1c13d02c5047e1c5811e871b0e141c742a7871212ba015c02b054d08c609f823085530a5415442af852a0aba155c295055503d61c280f50a620e32418c21b043a24e21dec46b0779209e1bf850e85db11ac17643bd86760dfc1de45638ac616ca2afc0fb02290ef624c80e1077902861c2855e813b0274050801885db0dfc1764391870a0e4240ec38b01d6047a40cc37901b6143a242c4f101e9120e2428483075515562d3855486830cec06d850f13da0d0240bc53101ed15262be850f09f7152427d452d8b4a14b2409c37308fe1de6080826f05f11dbe19d83408edb0de42d1476b85660b0a3b4c0e102290bb607082ec89a300242b784d08eaf0dcc07d855187161542079c0eb01e5192e06880790225158e2bd85628ab316e42ac45b786b60d4408a459d81e613c42a1459b8b3a166a2d6c94d032627922d1c0db022910161c484048b3304042b044c7870a0dc423b84c68acb11f41d445378b5e14da265c5b90aca0d3a144c4cb0511151e2a485468ab716742ad458981b603ca263c4ab098e0e422bcc27d13c10c6e19a831a8ac3036408a455f86e60e422aec0a50271154e2a2857b0af20e422a8c39101d615f408f85038a92140a298c57509e3169c27844fd8a7e15142dc857b09fa) (ReplayFast.packedGroup 6 0x11fc21184ac87d715c42478535020209ac11c823b095a12ac03283eb08e2152a0d8c22b036117660078017002a004c2ec41138bfa1a7c06d837902250a2e117828a8227003c00b80150026180c089805a8d3f003c00b80150026016a108c109142505ce08c8173041a084449f465d881a2952000c4e509da02040008098883b0dc44ca8a0a86230ca4211831082e305c44b641b186860fa41dd81b0823f047c20e435d86ba0cf2303c22b01ba03ca302c0fb09e901b603689da8adb253c0c3894a858b015406d82c48ad30de45224163879a011c0b144d189ca020208fc26d023d11761bc80db04d2050a188c31114190fa606d876e814f029c373869f01b61f22053c0a70f9d0a7e1368756814f029c3e441139436143a053c6e70ad21b9c05385750141029e34f835f053e1f1405380f10f721b9c1b9876f05321f5432e896f05761efc2bf838106660b3c2b9830102c201e408989f902021cc445687a0814f1a7c32e80eb0e62029c3dc896f0f7e0ccc1678316879f29c4050429f8f721b9c1b983270afe15cc0b0856d0d3e1b9c193857f0ae605842b8855905660dcc1af876f053e28b41dd899f061e03b40338aad079d019e0318067155d0f3e19d86e706e60e1434f86070c0a002427583cf07d2134422e8ab687d30dcc1c283e9156f133407d8098879f0e141e7809901d60d3a3eac65d0d3e1b9c30386050faa0dfc3e480db0f9e29d42b885730aea15640b083dd07be13c42db840f022a04443b7849b06b203f407f8079004e0a641fc82df0f7e0c0c19987c50f720c3c076800909d60262076c04101da03c255ac131051d2ace0a38a2686870de41a1449986be0d6c24c4ab184b60a3a557c37901b6044a556c0fd0229288e1c483790676040440c847f14450be607d82f89413029450b4551820609a42a849a58206154242cc381083221620b1ca0902c5266e13f80af096e0d9418e4817902e0e424c6c20b133524e615e807e906320c4459492b9272083c10c892a927324e4109898c906320c44d2476986f21da2555c559091e160c1a484a8949b0cbc1c6428d851a293253dc0d91439092e06c824a849311f41244841821209e44f34311862215c22aec323149a21042b84129825215740974a5191f229ec476446f87ce29420adc307027d032619f80c902b611ba554c211042a2332553c41306052a9613a8a769547117c0a04a9d84da050a087c0cd021d1c161b6836f06e61c12401c37d06fe200a172c2c906460ffc172838c91c7238c54e49958b66145c5064947932a251c10589a486231564247831095430ddc5224a9f80c6020249ec921127a05ec48a4a9d917a23040c788c8915322a410a893e91c7238c4f0c187030623ca471c8e3031223722cfc59f0a2e07e2420c38706de2782188c31306220d2442049a7814215f42a3857302c215c4247853506e611fc1358101095a08ec4158287022e08bc4d34a4581b6050a090c10304d2048240ec371071916362c6881c92d729144b542f986e20be254dc371151d1866081848f135611fc30c4a9384da108c08f4a2f84da1f322a2c41f054f09ec4f5411f9356123c25682a706b6047a29fc4ad09fb107c549434784da14fc2a284fd091e145c51783469533059c0ce4a978a6203c2236c3f914810e6623b849a83630e642364077836201da54ac371093529c65388570952702a41998319859e0c62253c419094d2a4623e837114ea2a3e146849a93db0dcc4f689f893e30dcc4f847f7865e1fda41ec10b107a00621a1c0db06852a3606d840e94df097c5374a8b81a2044a2a9c553050d2a260f68a0f941e04f2543c2b303f215c42ac8860950b09b43754a838356077a540ca070dd529161368a4494ff037c2684a7d82a2071253dc28311bd241625a8904863702a418d42c1882607320b5c2b306420b02026c1e5009a05aa3f3c147035609540e347dd810e07121d4c377075115461b885508fb71f6c3f387dc8b4300c407243998732168253cc337060529de12a8a3a90cb0c8443244e186ee138253ac3710721152e0a0854b034d29ce13487a28af70dec2bd428b83ce0a2a3f3c29b0fcd0ea606e83a8883709b43e9439b8736106a538c48f054d29be0a38226802300441114a6d8f3e09bc3e9441b873e106a535c323149929a61fc81ca94cf07d411241e18356078252ac40707551fde19187f68917229c245841a8cd30cac3344a4584d21e924b5ca5512d61cfa519c3ff06a1021e043808b003125ae134896a86eb0cec1ba84ae8bb3176400c405b8baa006202cc0590002016a515c5e50031285e13c8a44940b09ac375496f86ea28aa4b5c26b0e6920860bd896a872f25bc410433d86f628ca151c46b072d04ee10d82a281970cf4065402d827600b22d7c36d0b5d27560fe8464843f07d411e81a10396087c0e449d381c2285a17cc47704da0be24cfc32705660c321a2c9ab071611f41e88103068a133245ac2ed06b60ef2456c109090e0e041b5461b935e0a0c4cf43a988d60ea2103c9d3130210f44ea4173823222d410588ac82bf081c0b9815f122e0614419461984de12ac08fc34d023d039e19b80e68c2f185c191832b0c31185e30d83270c2d039e14a829701cd05ce103883f124a05cc4a649e98afe27a42cc449f828e088a24ac377092a0d0a24bc2550356054c0e24351892e))) (q (ReplayFast.packedGroup 6 0x1cba212c42b00e6109223ac21b119904b6055812c807300dc01c8118886310c4153446181a2299a228c487089b0e0425343e591e2082c47440fd876a218a07bc32f0b21014623d83e509350076088811501ee007407f80fd00a215ba21ac3730a92277a0abc44702ad0ff600682e104450fae1f583fd12ce082c49343fd8432083c48f43eb92e224841098964879f09a426743a78ffe0a6c404437580e211ba0bfc4bd02fd0a36197828d06790d4e1fe8469093905fe0bf878302fe1a540bf87af06a60dd453d83a6877b038406c86ae874f05fc25e848d0f290dd60bf84bd0db50da606e86fa86a712f41a9435d86e628fc0b085990f450d4e0bf84810f610a8e1b9835282ff12340bf87810f0e1b4c34780a1020215cc0b085a30f0905fe1ae836908ea0a8c1bf838d09f616d40bf8374871b04043b485990d350a8e37282a30dc50dd601187c686db08ac34443698902123414082610d2608ac36c869301b20034459435d86ba0a0409a848d09020a0413084b306d229cc47c436989021ccc1aec27f06d20d5e140812886ab04041ae435184d6133a093c127016e04da1a7c17b071d0d2612a877285f70f1c1d7818f05f50c9e0c78a568627036c355430f889607b2185c04100ad0bb610c898c85cb04ec11f8118827720c409d88ab043222e2170c0cf01c90b0e54d81f88583231445e828311810a961bf8398829b0ee40a6421186e6200a0acc1c302b1062604682c082ff0ddc505417d86e2154a0bac3b913b905c60b881750b5a063c0c6883282eb05c4416894b0322253a0b8c17102ea05e40bd884882eb05c441b818112d905c60bb817f02fa20fa0b7c17102de24f40bb817f124905c60b8856d030606244a64171922a24440c7891682df05bc0ba817082e7011c50781e8808b139c26f40238d3602842b889ab0a1a1cb41b9857302c2166408081170a1e034c02287cd09721f2c32c8023146e1eb2089c51714e9008e32c80230f9a09ac23e869b0dc6040405089a70ae215cc29a816107be03d611d833d0dcd008e3ba86e304fe1a6c050857307be12f43d6837302c2040408b80790afa151c0528415056a029419e80230f76044c16881ad13dd014e219899a80470c7c1b9838d020215cc0b081170a1e0f7c4f480d300461f0419987bb067a1f2c108804588fe0faa011c31f06e60e342b981610a1e034c4f48101022e008c18f838d0ae2123c34f87cd0ae60f7c161831f071a15c44d5850d0e5a123c34f87cd04fe02943c280790ab214d42ba85f90bf60b4c0b987b501820b841528053061e018c04084e300120114020883901ea212a029c30b059a205404080530ad50b861598385133e0c4c1ab835500d60b2c00080810a3a14bc27181a7001208f4022814108c20d3a161c7bb067a12e43e542a58d361b8c09887ad0f8e0c7c2bf857302c20dcc28780d30202045c10483df0ae214d43ba825f0f9611f41f5849b0f9a0a9415ac4bb014d0a962d383b508fa040419e86e7047a117c5018aa2842312e43e641738dc602fc504879d0bfa013c19987c10f6a0acc3e3831f0afe15c42ba848f0aaa0b0c1ea876100be0274133827f0a961f32089c5fd018a030c0988a470f5a0a2c3b040e780c6032604b856e812b1cb41de872080fb036c17e40738c06039c039807d02e6183c25c848d0706084203ec1130be2039c2df80730bea17dc0648279014a175404a807d079d0326133832306de02942e285d5071a15cc0b0809506da0d6c1934095883e17aa03ec32306de0d241c6855b0b0501ce07385f5022617c41d380a7086a17dc2ec84bd09720a9c20f860906462a1c30a83ff0646167c22682c906de0e342b9855705c20ec417280270ae2156443082b5147a02541ef816108a22a1c1c381e707b6161c039854d00fa0a9407d837505da16dc1a88479019110d605385f70bb210d4191836f071a15c42f98a930c1d10d630785f7052a175a1d3c00f002e00540098a2b098612ec2f9860f01ce09b430b81f90ae2123c1d3834d0b5612fc30443a783f215c44d5800f002e005400989f500b50e8e43285590c390db61b78aab0ae20e3207ac28301e90a561b78a6081cf039c2df4173822617c2073c11301ce17c208fc3d50ed5039e0078017002a004c02d8173052a17dc1b6860f0c12039c05385d7084617cc08f85fc86db05cc1b682950bee0e9c1d185df086a183c17c80a70be60ca413a838d0ae2217c04985eb83ca06ac2f545df8c1e0be426185f282e705cc2ec429582e6003c00b801500260a5451545dd811a173e12a8ab2852b003c00b80150026016c1b685f709760a541c6857302c203ec2e283278b4617f214ac329014d05ce5048109026205cc13e812882e705cc14b88ad026213120b9c4bb052a0db414b88ad0bee1ee453c83f902e602842b9816107be18241cc849b0b9e0c9c2db417386da17740b985df103a11dc54747b9801e005c00a801300f2171402d80a10ae6058408880db0bf9168e1b985a28f43099c5584731943620621aec47d070e0b241ae461f866e023455345d789821822193c0db0c3d05ce19385d6823305cc08c820f042622a230ec57114d5176e495894686db0db42ed83790c391b9e23e837f0abe209c24d802300ca02044ff8a588d3f09ac2a545d9801e005c00a801314550db61b9836d0bb1044e08985c48a97) (q (ReplayFast.packedGroup 6 0x9f4084824e81e7003414081350cfa036c44d822b0e41015e25d805681df1d7c3ad83a30eb901ee390873301c2290a02bc07b00ae189a03dc05700f5037e55087d080f701ec06f40e9814228642b9816101dd037e32d8a190c7501ee03d881902c215cc050865a80f70a0409c85790ca9015e02b80f3023e029c03d84b900a61a841bc83910ae60f7c0b085710a6a0e1419d88b501ea035406f86930d32040414680e90dce11f4270823d099a119c0a082cd021903d61bc83910ae60f7c1ee81610ae2156417e850f0ede044408a85b708ce11a42e385c90d4e009c1ac80ff09360ffc1fd808109c6160407a86a4823f015c34e80f380f603cc050857302c22064053811f09721e8a08fc07d06f202842b983dd07d20eec14c80db02c220642f685ef07be15c42ac84670b6e168c088849b06b203fc03c802707f20ffc1fd879901020c0c27183330b021e6c3cb80f58842267a079c0a701e612e43e840f386f20cec02980f30f3e0d543e140f3916a0de419d827f014a014c039879f0f0e1ef43e1881902020d0423e838709e613dc27d84cd053214d42aa85b5058e126c3bb83f9011a0c0c182821f063e0d841b184650f6e12dc095842d023e02fc0a9819f0ec501ee13e810906ad019e0fa86e70479015e25c805700ce19f4053807b0d3a274c347407b81f61a7405085710ae614d40b083df0d421a5c079807b0d2503ce2e284310d1a275404ac255096501ee134847d01e9019e03380db01e601ec050857302c216dc04a873281e7036c1bc872f014215cc0b083df10321ca439985b70222126c03c871f07f20954520407b8e9e22d4393406794320a0409a806708ba03ac07d80db06f21e7c3e886031542045413384f713d62754278842d0b1203c4117804f0ec6053c0cf4067801a15a407580fb01b60de408a84f709e21624141889680af12e4033872f00f6019c34e80fb06f2036c02b811501b613dc1af896f1001015e07580db01f60e2c1bc833b1542181408a826708d213cc27b84f913d626ac278835f0b36107c08e80f301e20fa44b780ed045e0a0c010805709ba14f409083a707fe113a090c3db07920f2c265407b80ce01ec34180ef09f616d43998729067a029a077c8190e5101ee34e80fb06f2036c22e811509ee0d7c4b787d880cf01ec16984810aea13c42b983dd02c215c42ac812106460d14077854506f20fa414d80db064628f443080ed0696019a077c2d3090215cc0b086870d0a0ffc077823280cf0de41f480db0b120a84078822f00ae135c273806701310d1616984810ae6058454686a105a612042b98161081e029c077c3df0aae0ffc077412182420cfe19780a681df03bc519412185a612042b98161054e10cc09087490d020cfc3a5412185a612042b98161151a1a6203dc2d3090215cc0b0857106f201ec19182c90242206426883450d41048616984810ae60584090873b0cfe1cf419fc0db07fe08ce2db82c282430b4c240857302c203ec2d182d3090215cc1ef855702c21aac35483ff1466103c077c33f0af501ee16984810afa151c2b981610ae226ac1bc84cf1032040428780e90ed2035406f807b09a209a409083cf07a20a1c077809b09d613a4299823303ce17342e584c889a31a1c1468684899f0b4c240857307ba12761bc86930f2e0a6c1f4449785a602c2243c79d00461f1a230c09f0f590df61978460813f1b8c260809e85a307ec213409f813e145c34d87c7014215cc0b082d10e5a03ec3e583930f090b4626182d10f761f1c04f87cb0a1a1cb41288275014215cc0b0837d01f603ac2d880930bfa1dd40538aa503560a540fe81e503be1f041e9842f0756054c24b80791516089a213c147084e1f72230c32d0ff9027e371879d0d361f1c168809f09821f2a04fc2a30f760a3404f84c30f25027e261837b051a02842b885730efe14d404f4451887e25da1b2c2250c96072a168c2d305a21f1a1adc1a114d10b4604486e2822f12d448140c986c20d9418040898112008c064410d89a214ba044c0890191027e12d816108fa027a044c4bd0111027e41384610202027c11e408981121f34050857307be05842b8853502020dcc23f87750982096c3e58827090e157a04fc1a1022d008e01187ac81131a6c151878480ef0224168810d013e01da12bc25908a104a63e682f90f95045e0b083df022e126c03c8a6881af023c53e40c98f76095c1ad869b099e1e743e580c901a7042413c812881931b8c050857302c21eb41b885f90bf61cb414f80eb01f616c420787cd093a045c03180d701a6123425b843301921f0224ec26704f61272267c79d0d36133c28bc109115e1962286c4bd0f99133e39680eb0dc616c404982750bfa09443ba8aa5035607f40f281df07a60a3c09984b3811a125c51c8a4085e30bc40e6449d8eae1d321adc6e30d36095c1b980a10ae605841ef87cb0f0a1e7424e839301b20d6c088849b00f20fe43ba84a784a6290212bc7bb094e1e7412b84510ee9129e37184c10d361276050857509e215cc0b083730f5a1e1411580d9105603cc08a82670e5a03e409444878936034403c83f9043e0892242c287080a150c1a68484877b09bc2a5411f80aa047a1b4c3bd06d219da062c32b03f100be063802f01891206382839086db0db43ac447b80860f342c54315852e0c54039447994da) (ReplayFast.packedGroup 6 0xd2412884c30f2a014e0898053069a0f22089c47d06e2094421b83c9003a09ac1a883f502fa044c1cc83b5060a08bc53a84c70ae211c4239848f095a0f8c0f685250ba617442c043c9875a1a5436d828b0f59044e08985b2875b130c12843a984721b92161c745003a1b1212dc72f146a1a72128c2510dca094411c825b0eee094612882c304661ba2161c25104b61dea145c0db14390a0608a867a84c7058454642518502098c12d82510ee1022607d83910ae605843b680888503098c12d86d104b6045434642698dd61a8c08ac10106e202842b9816105a20452131c4c500a7014c1d383a880a70ea41a583a9003a014c3748255070e007433985510d75014e1d4828100a609a4131405387520d5412a83a9003a1b641d4801d0dd2029413f8053082a12ec23e8073003a19cc05386e1051a0ca453a82c30dbe15f41fc808d0a8e0a2c3668147039206b4523819e875312f43d786950f6212ec36d83a90ee609543ca43a9814215cc0b083a9075a0a343fc43ad81120ea608085a2874f0074372437786760ddc25743a384b61dda1c6c673071708ac369410382061bb20f4c01d03d10e264b58a5c85b30b643774387803a1b621c0c62f003a195a1bec661003a18c21bcc0fb0e6d0d8655488eb043a22fa096c26f0db10416082812c81d303a42b1435f803a1b721aec01d0da50a5e00e829686b7007454242d987fe0b621abc01d0dbd0d5600e862e869b0074375434b803a1b42182c01d0ce50a5e13686ba832703ac2d8418b860a26fc42782bd136d03ce14b80f2830f061c4bb8969032620e20c2c185124620e40c58976868f04d448042eb817224020aac2eb02a90c1618289b9057e2132182c2b905762142042c0630609020e04180030109061e0c38851031a26820c3c191031e21120c2c185104a06444a14185830e06144284317857a0c5a1a2c0bd12010d0e22180a68683012c0ca8a62864305e409e431780420ec418584db0a090b6e01382db1402021217ec2fd065e19a203fc2b905b60ec403f4305875a0b7c49c42fd8cda0cc433342f98db6281436c42d986f60e6216ac01d0eb10a9615284c104710a96152878685a3036c04f42a58fa21a741528238859b01e41ad42a5853e1f4a150c27715690a7e23b829b8752027a143c01d0f0509f600e8794847300743d74233803a1ec2102c01d0d2906c600e87b2829f051c12f83fd14dd03d624680f482530de41f4405794ee09540d581fb00ae0792074c5010779037e1648128803b03a406f801d09721f1c3968a2f0eae1a6a0a2c7570c4d01360d5804c82530c8441440df81d20074140848701be12ec3e381290e59037e14080df026a029c0a2814f06fa23820a7c0df028a029c14084c5054e04d41be88f1050624120a2c281098a0a9c21982d3067105060578316825712fc053412184561014142834d0b3903f61ae878881e70c5c03940e984d20074140848681bf02243e340cf84aa015a051c0731491021e4e9878080af028c524808702a2289a00ec0cf097e007406f805701d2050417c869c81d30de406d8a9c80af037c00e80570d4611743d240df81fa19f400e80fd0e66015c39a80cf086e03a40a7401d819e12fc07e805701e604ac06f89df0aea13c42b983df07ba05841bc81210e6619f42f085e30e320e6406d83e9045e044416f801c81e7015c07e812b06f2037c4ef857301e60f7c09087330cfa0e641fc87e7046503ce079812185f20a7c35040df80ae03f409580fd02421cbc06f869c824309b43974059872a136c02c40fd819e12fc02b80cf04d2048421b81b1040a05044ef857307be0de40a28467054a11dc0b0857107120cec34985c30b820404135855f095e014426382d901f9081602b80cf04d204840d8814106f2277c2b983dd07d20a640b0881901b60f7c152811105be01e41fc879914f219520d8c057019e09a409082050d661fa431186210361081634e8437029f0814233838906f20cec3cf86010bfe0404135881914460d0427984fb091e16d40a7412184fa1a8a067c0a7019e048402b828706f21a744ef85710ae614d40b086930d460404135847f071a154c11c868f03ce1a340fa868904be127a143c2870cb61cc432a428780ae036c249837904fa0a1c4ef857302c20f7440c85b7022a04441f4835900f20a642dd879b053612743cc429b870214aa143c05704fa1e7c30085ff0363040440c8a2304d611fc27a84f309ee058429a848f06be150411d81b1047109f63e987310f49033e0908057019d08ce50a871e819f08cc067826904fa19f4136869d068e0a1a13ec37901b62a741bc872f13be154c2b9826702c2168c07c89e70e3d033e067827d0c4e0de406d8a9d0c7509f6420864c819f079c1348281026a033c13e867d13a61a7213ec5c50d1a1a2434782590356051c1688222819f0de406d8a9d019e0824006871f04b22272067c7190e3e179439082590356051c44e8223019e109a134c28101a508ce09588410ef903f623980fc843f064c229420586f213d424c83428213042413c8a28825704ac39a41b187da117c1bc84ab050a11cc0d8414f8b560a94028847305aa03f20a0c7d113be15cc0b086a110321e8a090c057024104ae0958a190d4504ae20d85690d69048614084c4823f105c51c404d809a0782086c415040903fe13f81e481eb)))) (q (q (ReplayFast.packedGroup 6 0x1b6203ec001054901ee23e829b0ce501d635d8371150101ce01182a480d70d9c1b1830103860bfa026c2fd0cb5012e0d5804d03c20e6c06b8168808b0bbc1784027865218d2005c0eb152e0e42004c32f01ee207c40e4007839a072c0a980748003001c04f89d3013e001c00089df0ae6098c34740078982000404f802300f50006261800100d60514133802302662ac432640018102027c00084c113be15cc0b08a8d0d4100060408001014e027c25e8209046a001c4ef857509e215cc1ee81610ae226ac07d801d0c16183435180db0eae03ac03e811d155e04a4076827308ce009c031853b0a5a0114004400786e6027c4ef805304ea0a3c24985770b3615c407d833b070a007423b84cd13fa0b1c55281ab03fa07ec0398057019e109c5418a6307a6002c0258095083e089c0a983ab114e10bc3fd833901de001c1cb818d043d01ce55281fb04ea004c007807301ca02a418e82271506051c53140818046020426087328103000404f802306e60e442b88573091e05841ee867d01b601f4094846908ce16dc1488275097a08d400e87350bc2179438f8aa50356015c0fe81fb0492107c52480e5095a211c541822704e211cc1e981530a760eac1f0858080d7008c31d4001898612f400040678432224a022c1f701950006000804500ce021c04f4067808a000404f80230e461cfc51084c10e790116000809f008a204c070878a808b027c01180e10e410006260809f0046019c000806b13be15c42b9857513560f7427880450e7a1aac0be80eb023a04a44f680f1012601e402780c306661f6a022c09f0046000403589df0aea13c42b983dd02c215c44d5806706760dcc1c280450e7e1ab407d80eb023a036c0948aaf01e2024c2db8079009e133406182d706661f7a022c09f000201ac4ef857509e215cc1ee857113560c2419d8373070a11dc34980db0252020407d811d13da13340768063004e0b5c022408180461ca2035c0230102277c2b9816100d6008c40987310d0d020613480231026277c14085710ae614d40b083df01a1000604f80230102022400080970e7a08e43f540978046277c2b981610676025c39f86ad01f6036c2db855c812f0cec011829508ee1cec07d855c8113008c4ef857307ba0e1408a86a70fca1ce43f187e101b604a407d8477065e158416b83768103027c19d8023020203f400089df0aba15cc23f847d02c201ae3aa8a8d0d6d019e011813300ce18a431e87570f42193a033c02300ce18ac324866f04de1d5a033c023051618943bc862c8003027c01183730002020403580668103008c4ef857307ba05842b889ab003a1cfc35680fb0eae04740948aaf004e2a7c26f853904e501ae01189df0ae60f740b085711356082403586a90c26184439d80db00fa04a407d811d01d627e4233802701ce2a7c0658a5f09c501ae23b89df0ae60f7c0b08571091e0dcc2118329062216ec423806b06b20a4c165847308e20d4c50f80230b8e19fc04b84ef09ca03544fc85af004e0202033c73d01121aaa000c02306e6277c2b885730a6a05841ef806701a200043aa80890d6d00064ef857307ba05842b8848f0202008c1b9881308fe1a1c3a985e70bd216ec03e8129155e108c18882cb077612a4000847308e213ba068c05306e607d450e406793be15cc1ef81610ae214d43bd810108fa287406880670449045601189df0ae215cc2ba89ab07ba13c407e86a70e72036c094811d13da018c0768027008b0204022809a81fb277c2b8802301fa0a2c34086190d6103f63a58619100d035606a8a7e81f300743d5402f88722612011c02f003a195c260802f0cbe008c07c80a10ae60f7c0b0802f06e604c406c81110b6e126c03c83f9094e1932011c0f90046045407e4131805e008c328411581f200bc0118131022a194a0d4c3e713e606a2098c2a30ca903e6017862681c3038421a409d814a09e40f2402f813a00bc00e8131054603e43ca87b110821dca098c023050d03e6050857307ba007442e87ac813b0814017c4c1026228240178023115e03e4050857302c20dcc04e859907261e8a04ec781022a1e22017c1311412008c0988277014a00bc18f86a10d261a3c20e809e8047008c04e80d2804708f404e801d04660b343ca805309720404050857307ba05842b88373070a007401181b106762abc094847f099a01e414c82d710b21ea2119c09d003a0b343ca809d04660a2c01142cd813a081211ec01d013a1dca11dc1610a6e0f7c11d41f5847a03440fa8224847b04042af847d09360b3411e426b81a2089a04ec4c101390046029801084cb00741c64261803a0e2a12fc053054909760c8831681af014c06b4255803a2812112c0530449089e02982268447014c111425180a609920c0c05304c1058e02e85a481e7060423d400180c60002055c17b02c50276128809d01e609dc53b81fb0356092441a80af00e602aa124c05302a2089c01b81c481e7092432f81150ca90276124864c805f03cc017809c84a3189c124c2770262094211dc47700a604041248399047607d41fc81a106c90946147805384a2014c12f834a84a3014c12e825f0ee508e640987a280a708e400e80530dd108e602983ad0f6105f618986f480a7014c3728053074608e2089c6cb003a1d1a029c05304aa0d2c089405380a60e1c089c2510986) (q (ReplayFast.packedGroup 6 0x78404a809d00f6014c004800d01d9009e0f0845900f607040138097004e0274004813507ca01ea04ec4a300120206026818080af00240c0404d8012034a013c14101f203c402d809d0012013401380cf0c8205f4323402781f2027406b804d01e2007404e8027013a05f4078801d0c71013604e8057063e06e40048081015e079418c8279009a02540c0408181e2016c04e821101f202020a0c0f1003a027431b40f9813a03c407c801d0c6d03e6004832b06f903c604e80eb8012195a04ec05700a6002407580f103ea027437e8181054e0a9204ec0eb01e207d402b81b90012016c04e40f181d603c400e80f9014e0cb438040f981e2016c07580570372002404a809d8302027416140f181d600243f6832d014e014c25d82a50df903ae0f081b900ae00242518181013a0204191831b01f21be402d86c2810305f400480f100b61ea202bc00903f6015c0a08081037a050c0ee80eb003a008c3eb87f3102603c2075c3310dfd0206040842b01d5084631f83310c8d050602b800903f6020418f8053054a021c37e82cf00b6050416141f58012050c043405783f6015c040842b067d02060fd81f50102081e22a80a6840b007437041dd812a029a040c009040a10dc197832901020772102c08704be0c9438641fd80b61bf20fac1fb02fa050c07040cf83ea016c06783290c8507ee21481e083ef1c7402d876483eb1994194866283c3128c075c0eb00f507763fb83290fdd033e322866500b7007437183a7003a01ec02d867280f7002403d801d019d01ee029878280ef099436d402f805e01dc223807a838f27ec0e3406b80460ea2000c06b0001073651d8000808b011400041cb849200020a7c14f000107262e78000823f047c000410982120002044c0890001071e30f8000838b2164000418983120002094c1290001070e2058000838307040004149829200020dfc1bf000106f612c8000836f06dc00041bb83760002047c08f000106e60de8000836b06e400041b1836a00020d7c1af000106b60d68000828f051c00041ab880e00020bec413000105a60e480008297052c0004163881a00020a9c153000105460e280008117022c0004145889a00020a1c419000102360468000800f001c00040cb90820002007c0cb12322474107891a800f003c0034105801e041208fc00f023d04e6007883c8217003c0854133801e120a098c00f091104b60078490820f003c0834129801e102208ec00f075500660078018822b073400040fd8356000207bc36d045208b434a40f18e820074360406780ce03c410b847481e323dc10e88c081df0d8444c889b0416224a076c2510382060411f80ec81d7003c07080e5001209440e0818105ca03ac0cf80ed0af2058c09c40ed826a019c1b482c1043a085c47b406780ce2292075c009030209440e080e502320914070805302fe0b9425b80e702de077409780e9826a238a073c00905aa1b32072c0530019038600484c481ab035443d821310ed0356105821910f1033e02986d28197032c4ae820b12b5032e10c821312b102a610a88f6814707440604097925e2524107893a812b1044000405b93be14c43034017838e000200ac2570001003e007800980120002009c1cb0001003e0078017002a004c2f9801d00b500063bb86d1003a00043b9407780ee01ea043c7f1003a1c1a040c01d0e0501f638d801d0d7100be0178981130e10ec4c4402f805e111421f898a805f00bc4c1407b840e110c22489d880ef110422589d680cf019c44d407584262302025c0a303c9002626184c100ea012c01186e90012012c01180530da6012c011807b001212f4025802304a61bdc14f86748097012c03ac4bd0012015e12f86e4809700043748009097a094c00080748013021c15080570fa201dc02b804b001212f403e82110fa611e406a4077814e00240408275147607ec0d5808700ae1a7402587bd0c06109c3b1809f00ee1eda040c00900ae025a03bc32d07aa0b1202bc00100131b940258009097a015c37a86c90e2e2994384405780ae29d42b983df0ae201dc30c82d90de501de53a857307be1c2c38a833d0ded015e35e80e50d8d00263748087009601dc13a8a3b03f606ac2ea86df014e015c213841f0d9a00241ea86dc80ef027c4ef857307ba0384339404b810e020403b84bd00961d3c3f4880d0d66158c28185bd0fd2203423f874f04de202c1de84ad09fa2012025c0cb0096020403b84bd06fe11e434e82d101510206000804b8196021c040870f0cf21c44362804b0de211f425e87130ac609bc07485030e1a16f429f4081897a020403bc0cb0097021c04685dd04ea01dc5208a27147605440fe81fb0096028c5418a6307a6004c04a40cb897a033c07380cb013d039e25e80cf00fa0202067c0cf097a0a9400080cf897a021c04680e70dae1c4c33c8711013e11dc23680ce81cf027c4ef857307ba19cc37480e190ba1b4a03ac07501c2039c09686bc81cf01d437b40a981aa1ad40a18750814702a405140e5851a1b0206ac79f047613fc12d40cb81960a9406a86f10aca1b5a070c6e90ce61aec4d286d881af18cc011866a81ab0a9433c40d18ce6008c34e40cf88d6037424a40ad84d602b2065c2a50e21025e25e82a48113116422a83150cb9020635d86eb01020dc437440878cb600043174081940e) (ReplayFast.packedGroup 6 0x10c007809d1122001442980411376270415d8021086e271c22d81910616076c0e9842909ae26cc4b1876709ce01a4054826d01310276002809700b2010c04e80d0812f001403789bb00b2214c4e3845712f2272c12e889100fb02dc480406f800a0164429809700de0ab44a2807d002d01be002834500dd034600280d3002501be0028097055a045202cc00500b202fc480405988b6001402181d305d6004a021c00512aa010c42989c712f205ec1e6843711620162021c005008605e44bc4043886e00140218a8912f1003e002800f138d007e0028900801f0014007811505d600144298005001e251400f897902da10dc52985a8801f00144bc8437001e214c0ca8955138e208402cc891016a2402007c0050296003c4bc816d012e10dc02c81f30a4a06cc06e89c680b300140078097134600140a3806f029605b421b822b138e034402c40dd872a034600282bd0a5226ea054c1f109b20c2a04ec0b31201025e00281c7031101f6002801f138210dc4e3845b057e0ecc079807c81030014004834680fb074c4aa407b800a062a039c00511fd01c6002811480d70014009405b85d227da02bc55b01890096012809c80a70e841ce8133028900a64ba845112f5009e1c4806b05f1006e4bc89c70882272a002c009010204d4072800500fa05b403d8027037e06c400d802900a6025c472405380a6086c47988f5088e21b44c788d280a72434487844700a500a645088971146227c43488951136111c014405391ca243c46d88f710de241c014c0650506289452c401b80e6039403d801b047e015a00dc0a90036229410688ea8037083c10d8898800b00a4040807b00a6006c002402980e6015c07e807100f603bc013807b0052228c10e890e805301cc02b823501a20ee402d8447114223641f3802880b701cc02b823501a201f40b6807b00b603ac1dc83e701f1034603d8897042e237202dc0d1077201cc02b823f046a01f40b6808107ce00a444f813f0a36147c183850909a614844f2840103d60dec00e805b050603b440b8670805301f40b68029034a2772068c0eb00f501c6013807d02da22f446488cb088e03740688235048622ec038813e81bb03bc03d40d383a2030a002c201000901f6029807d007e034a03ec08101d201f2069c07300ae03f4040807d026a009c06981bf11c5034e06e8081026a034a076c1fd0585037607b807a81a7037446e401b804e014c078801b0346034a06ec8f311ea21b4469815711dd025e10d88dc80fb07dc04b80dd00f903ae46d821d1129037602d80ed0d150206039808081a7090c0b440d180ae01ce25c807301a206f4260801d05f20e1c375847f01a619ca039c0d1097203742608053054a01cc07540d1898201ec068836881bb130436d40d180f6007402d810301ba0342081c01d0dc5029605280d48203116c05340a991ce02a444d40d181a219c207ac0f502020de207ac1030d7d01d61db82df08061654041401b80f604d4002c075000a006c46640f180f6019e09a8066801f022c00740058432083c00240eb93e21caa042c83910ea25e44bb8889010a25ca071c3f707de005a06ac35501d5034e090807a800b0014494409f86ba1b52048c09f0f1d023e1ae878280df0d74261878280db0dbc52640078112001a01ec08f001d00e60ea845a801f052408a40058036176c013893307d600142238930800b176c01c80d30376003c1f5801b126e009c49983b5000a08a40c6882303de0f9c2908523060e159c2378403092e221a002c5db0376003c1f58937004e24cc1da80051226009c499803d0b1e134c183852708de07ac443828303b224b2002c02712660f9c01e858f14220c1c0d38005027900f601389330012278c249818103da08d40ad85208073176c013807902d2006c2ed893707d600f401c89351262009c49983e3076a002417d85870a7a159c293840109260c9c141892d0482060201cc3eb003600e201ec5db07d6006c0138933087a24d401cc03902ee074c489403983ae221c0ea81d3125a244c14181728037176c10c820b004e0bb41dc801b01a6009401c806d12b60fac0c1843d13522674285850703ae1394291888b03d200f2036c5db004e06840b440398036034c2ed802705da082c10c8967004a0ee40c189a90a16139417b8039003a00f444540398772060c4d4850b09ca009400482f7003a0a0c04188eb132e0b7409389988037176c01382ed0012082c10c811903760fac007818301aa01bc0c08235007201b400d888b016623aa00dc071003501b60368375111500e62ed8119001206041f580390376082421b843d098a267424684b5049e0334071406f8432082c2ed802705da0fac0dd800f0306035407883e700720ee424984010892266425084a500de024405e88ea81e30ee42c78593060e142423789e5111602c442140d58bb6009c17681bb001e0f9c1f581830772002416980d50302124c078814c81ab176c10c820b0012023406a82d3004e0bb40dd800f07ce0fac0c183b9046a06f407a84c5086e03e620181a90b26000c284817481ab04dc47540d381aa034a078c58f0b260c1c28489dd0006069a076c0fb06e6092c03d40d780121a52069c871041e21ca067c131096d02be15c83b105b5027651889dc812f1ae402d86ce80eb23dc03a88e6812b0bcc1734027804e))) (q (q (ReplayFast.packedGroup 6 0x1161e0802e8027004c1588046804f27ec0138045017a028204cc13b044e023a013c9fb004e026401d80468133026400940a180e20f04154402793f6009c01d803501c9009e4fd8099008a009a04fc9fb00e102661e081248123074c0cd4037806e00a4225844302610136026801e811704d400d4085801e02640ad807587c601d2005c00b018d01d600580748107002c042407f801602ba03bc00b00ed01f6005807e80a3002c041404380161b8a01fc00b037500f60058712806f00a402184410279008e011801e802b074c0b74005802a00dc00281b7007e06a2002c00b000a068404f4037828602340d48071007a0f141574015828602340354005800a00541014027855a0aac0458070804709e40d2401d81fa007a005c00b01ad0036065801e801704e40118135024604e401180a10ae6058400e800b01ea1db4230400b8272008c09a80a10ae6058400580db02320444013800c801700dc0448139004600740e380fb13e2036400540378272008c09a80fd00fa034c07b816d014215cc1ef857106e60e1400e8037038e03ec0c980510a3100de050857302c2008c00e80db151a22d408880270389002e09c80a10ae605840118135003a00dc0e2809101b62abc03c800a806f04e40118135028e089c0a78031006e072c051819680170dcc0c9800b012602c209cc01d038104a601d8138824b0bbc29441238036039a08fc11f014d006e0698073031e006a06ac459014d02b60a380ad037d023604680d482430cdc06a411f866a035205bc0b701a902f605e80d4817f02fc06a40bb8176035202fc05f01a9017602e80d48117022c06a40b98172035205ac0b501a9041e1ab81b281af0c1406b4101869a07ba07fc425014d030e06180d481cb028c0cd40e38246049408340c783d60ca40eb40b1809e0302044c6e9003a06f2033c1690242084c0804003835e000a01cc1b50071012e10281e08023054c0b180128007038c00881870096079407f827b00060c7c1338067044e0532001c0e30096078c06a839f074a004c04480a7008e047c1f985b9016202e452d816d010e000a058c04b01aa031c071818701fe04d2025c187008e035400980b107e2038c25b81d9008e065c07240118026011c00880cd07e20e7c1d282210252012a0a6c35d0299012e06683f107e60e0c1b54011874a038c023803701aa061c025827b002205720c3c013074a0e7c094801303560382001c8e11216242446b8003118d02c60e180b082f7067c0c280e682df06640b7414d83b607540e6858d038904de09b800e810f1fec043832503ba007438641458962038209fc447001d04de09f8137088e04c2068c0d100e60af40a640a9815205140774159833a039a060c0c101a9028e05180d481cb039405c811b830e039a072c0e701a603940ac811a81cb034c073800f031a034405d80210892029c22d8073023605ec1a080e4831b034c073818d0035051615e81508237278408d413f887a10e40774133826604fc15e813081bb03740a282bd030100b614481f8804f01e40e44025805a0efc28380250a4607a2004c009004d023e004808e81eb002407a409f8012027a03bc00900ed021e00480868227002408941f180120e2209ac009026907be00487b283d7002437c41e180121eaa0eec0090fe9076e004878c83af002437e41d580121e420e6c0090d21071e0048742838b002439241c180121eba0cdc15f0336039a03dc07b037d05be0b780e6803f002400f41bf86be00243d341bd80121ec2033c00900cd06ee00486da80070ecc2cb85850b0e0c1c2838a4f000616a20dcc1d3002506ce00487a8836300241d4405392fe20ec15e897c800b00140294029800a00a2042c0050109038e00280e2807b001401e4007800a001a084c005021106a600281c4822f001408b41a5800a0732022c0050089061e0028186830b00140c241a3800a0ff20d0c0050bb504e600281388277001409d418b800a29420c4c0050c35060e0028880830300144a94177800a250a0bac005138905ce00289b082d300144da415b800a22320abc005135905460028972829b001447d414b800a26e20a2c00512a1050600289b6827f00144de413d800a270a09bc00512f504ce0028854826300144e44127800a240a090c0051281046e00288c28233001444e4115800a264a081c005135d0406002899081f3001445b40f7800a203a079c005049903c6002885081df00144bb40ed800a2682075c00512e903a6002887e81cb001446840dd800a20ba069c00511bd0346002881a8167001443a40a9800a20e204ec005111d02660028866812f00141234081800a257a03ec00511a901be002896080d300144ab4059800a21f2017c02f0201011e0028150808700144df4021800a23f200bc00502a20bd400b401f84fa1b6200dc00511d9003e004800f0701004e0028016801f0014009801b001d004e00289c70042255400f81d3002602f44e089790896003e00780a6804300144808005138e010c4298979004222441a78a110a4205ec05f830f1381010e0028979004222441a7851309da011c48080431106018c04c811b0101010e002802111220d3c28a853d02f60f3405e89c108960afc1ec83af13990086002807d000a007c0598013138225e400781d70686272a007c00512f2001402c806f012e) (ReplayFast.packedGroup 5 0x1ea001c003074227ec00581bf000e01ec05e80b700060054035839d003e073c067400793f600aa001c00b000a000c07f801102a60242001c00b000a000c01780bd000e002c00e4003800600ae06a807a8047000c03d401f810604cc06e8159010a20840bc80f0800b00ac09a8023003e118c002402b856a04ac044803f00ee06c41b883510699007654c811a800b029401180050219002e05a80b90056081c01980bf017200ac10381b5003a05bc0e782b50012000c005402b817202fc15a806b003a002403889fb0056002a019c04703c6065402380490066018201ac4b5002500ae01c80a6802300440534007800e029a00fc109003d002611a8008803710dc2454017942e007a00ac457014d004e21b80e0800b09e400f4001800200540098005000204840538017003301cc0698441024d005e00b8089000a000409080a7037e107c03980d3022e0514223800f05de0254068805d00be042c00f8a910316070200bc00102420382009c0e70036001600c8013000206fc09080a7002e0f540738147000a038200cc013000206fc09080a7002e0f5407380bf016e009c0a48147005606d40bf8019012a12d40ef816501c604d2015c0a9027e029a00bc0130002009c05e80b7017e04840df831f05a6029c05480f1030602740a582b700a2018c02084e309be144418384e7002e01ac03783f90462026c0d383ed09a9005e02080a7036a04dc0e983210301004e0008027016e02fc05e8121014e06fc0cd801703a600640548185030602740bb801302950066054844102650056013808d0351002e02c8173020601fc0ab400185a6023400c817d0286029c01b8001003e00544fd81b500f600cc07084b50866002c0a08081020603a411b8051022a138c2a7817500560b8407c400b801600d40778173050603b201ac44b02a202cc034806500f9005601b8015008d000604680fd008e023400c81b513f60004064814302fa03cc13d80e0804b068c04c4019811a027c181401380c60092001c02713f6000c00980350076057a009c027008a0aba001c003004e01140098035055d004e4fd819a800727ec013803b0006073c4fd80128007023c04b8027008a27ec00180e702ce059408e806700b6004c0d68019013203340aa852880b727ec0388047035a03f404c810f00b5023e4fd80e7011e073c009408f804e27ec047803b807600d4050408f82ca023a050c04703a2030a047c10501c60294097406793f6118c0338223011d025e013804504ce025c0738167019e00240968108812f025c0b380e6812f099c013804513f6000c08e80cf01ce05940f880fd012e04b40ff8129008d)) (q (ReplayFast.packedGroup 4 0x3e00780170269003e00284930022003c0108015003100860028011001e06fc1e18027002e026409a80250062034200bc49300160084249827f014a005c20a80990b4205ea00dc01b0009005e1e18016804300840074013802600fa011c433001500860088004800700d400140198032000a00fc037000500060018001010d00760148002803701b400140178006000400d401580060004525401383ce000a008c3ff0005002e0098003856a000c0d840058002041a001c001020e000c002811f0042001e19581be800b012c00580070126000c00280c1009e06fc06285750aaa05ac191876b007e005c12a83b1000606fc062857307be04ac044847d152a0fe416f806b016601640e780ab10d5002e0038093000600140df80c1009e03142ba855502d60a74191876b07620acc16485710ab20c341e3808b01ce0f5c2c285870a7a28442838527071e27740f688bd032a233a002c32306de000c03c8005037e02ec06285730aae0b8c14c800301a1001e0df805701bd001619180208007000c02681348007002c00180050046066c10381b8800b000c05e80d500e1000e0058005028e039c0b880070016035405e8003002a01ac0e78005028e039c4fd8009001e0044408885b00ea215a008c1bf00a6064444289d100ea273a003c00b13f6) (ReplayFast.packedGroup 3 0x362000406b8009003615f42a380050032001c00680170005001e0078014800b001c0738005008500260108100800f000401080090362001c008800b001a044a005c001001a005a004c0210012001c005847f0079002e06b800b0026008401e801f00aa06fa003c0d7000e004c005801c804312e40004005815a001200fc485007d0076016803e80030004044401984c200fa00bc297007d00561a8803e80230d6c01f400f86de0012005c22f007d001e003800480070a1401f4001807e0044249800f003e000c005818908660002008c00f092603ac00e80230001)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15070 : (runProg 6 (evenMask 217) (s15070,get4 s15070 0) p15070).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h22 h27 h30 h64 h78 h81 h87 h88 h91 h92 h108 h122 h124 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u105 := (R u108 (R u107 Z2226 107) 108)
  have u111 := (R u108 (R u107 Z2227 107) 108)
  have u99 := (R u108 (R u107 Z2228 107) 108)
  have u123 := (R u108 (R u107 Z2229 107) 108)
  have u75 := (R u108 (R u107 Z2230 107) 108)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u124 (R u108 (R u107 Z2271 107) 108) 124)
  have u112 := (R u124 (R u108 (R u107 Z2274 107) 108) 124)
  have u100 := (R u124 (R u108 (R u107 Z2276 107) 108) 124)
  have u76 := (R u124 (R u108 (R u107 Z2278 107) 108) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u116 := (R u128 (R u124 (R u108 Z3095 108) 124) 128)
  have good : Claims4 f s15070 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5809 u100 100) u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R Z1301 u81 81) u91 91),(R Z2756 u22 22),(R (R (R Z4495 u27 27) u91 91) u112 112)⟩,⟨⟨(R (R Z270 u8 8) u22 22),(R (R Z7004 u30 30) u116 116),(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,Z1625,(R u109 Z3134 109),(R Z4930 u76 76)⟩,⟨⟨(R u45 Z628 45),(R (R Z7366 u16 16) u30 30),(R u45 Z628 45),(R u45 Z628 45)⟩,Z1991,Z3465,(R (R (R Z5160 u78 78) u100 100) u112 112)⟩,⟨⟨Z999,(R (R Z7673 u88 88) u116 116),Z999,Z999⟩,(R u109 Z2363 109),Z3769,(R (R Z5587 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6781 u88 88),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1350,Z2793,(R Z4701 u112 112)⟩,⟨⟨Z331,(R (R Z7183 u16 16) u116 116),Z331,Z331⟩,Z1749,(R u128 Z3188 128),(R (R (R Z5000 u27 27) u76 76) u91 91)⟩,⟨⟨(R Z748 u16 16),(R (R Z7424 u88 88) u92 92),(R Z748 u16 16),(R Z748 u16 16)⟩,Z2050,Z3545,(R (R Z5235 u27 27) u91 91)⟩,⟨⟨Z1042,(R (R (R Z7736 u30 30) u92 92) u116 116),Z1042,Z1042⟩,(R u113 Z2512 113),Z3842,(R (R Z5659 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6833,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1494,Z2847,(R Z4776 u8 8)⟩,⟨⟨(R Z400 u88 88),(R (R Z7297 u16 16) u92 92),(R Z400 u88 88),(R Z400 u88 88)⟩,(R Z1859 u44 44),(R u128 (R u124 Z3303 124) 128),(R Z5065 u78 78)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z7453 u30 30),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R Z2177 u44 44),Z3615,Z5269⟩,⟨⟨Z1139,(R Z7783 u30 30),Z1139,Z1139⟩,(R u113 Z2554 113),(R (R (R Z4073 u27 27) u76 76) u91 91),(R (R (R Z5687 u27 27) u91 91) u106 106)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z6870,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,(R Z1568 u78 78),(R u49 Z2908 49),(R (R Z4859 u8 8) u100 100)⟩,⟨⟨Z478,(R (R Z7337 u16 16) u88 88),Z478,Z478⟩,Z1964,Z3373,(R (R (R Z5131 u27 27) u78 78) u91 91)⟩,⟨⟨(R (R Z958 u23 23) u27 27),(R (R Z7600 u30 30) u116 116),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,(R u109 Z2316 109),Z3710,(R (R (R Z5357 u27 27) u91 91) u106 106)⟩,⟨(R (R u87 Z1196 87) u88 88),Z2681,(R (R Z4205 u27 27) u91 91),Z5734⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5853 u106 106) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1307,Z2769,(R (R Z4508 u27 27) u91 91)⟩,⟨⟨Z277,(R (R Z7109 u30 30) u88 88),Z277,Z277⟩,(R (R Z1650 u16 16) u64 64),(R u109 Z3143 109),(R (R (R Z4940 u27 27) u76 76) u91 91)⟩,⟨⟨(R u109 Z660 109),(R (R Z7383 u16 16) u116 116),(R u109 Z660 109),(R u109 Z660 109)⟩,Z1996,Z3491,(R Z5170 u78 78)⟩,⟨⟨Z1004,(R (R Z7679 u88 88) u116 116),Z1004,Z1004⟩,(R u45 (R u43 Z2394 43) 45),Z3795,(R (R Z5596 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z6788 u116 116),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1424,(R u87 Z2822 87),(R (R Z4740 u8 8) u76 76)⟩,⟨⟨(R u87 Z336 87),(R Z7192 u92 92),(R u87 Z336 87),(R u87 Z336 87)⟩,(R (R Z1778 u100 100) u106 106),(R Z3232 u64 64),(R Z5008 u76 76)⟩,⟨⟨(R (R Z773 u75 75) u111 111),(R Z7434 u92 92),(R (R Z773 u75 75) u111 111),(R (R Z773 u75 75) u111 111)⟩,Z2057,Z3553,(R (R Z5247 u27 27) u91 91)⟩,⟨⟨(R Z1067 u22 22),(R Z7755 u92 92),(R Z1067 u22 22),(R Z1067 u22 22)⟩,(R u113 Z2518 113),Z3866,(R (R Z5664 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z6843 u92 92) u116 116),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1514,Z2856,(R Z4782 u8 8)⟩,⟨⟨(R u1 Z414 1),(R (R Z7302 u16 16) u116 116),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u45 Z1892 45),Z3319,(R Z5071 u78 78)⟩,⟨⟨Z921,(R Z7477 u122 122),Z921,Z921⟩,(R u43 Z2222 43),Z3620,Z5294⟩,⟨⟨(R Z1144 u88 88),(R (R Z7788 u30 30) u116 116),(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u49 Z2577 49),(R Z4079 u76 76),(R (R (R Z5694 u27 27) u91 91) u106 106)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z6901 u16 16),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1575,Z2963,(R (R Z4872 u8 8) u100 100)⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R Z7347 u16 16),(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,Z1975,Z3384,(R (R (R Z5136 u27 27) u78 78) u91 91)⟩,⟨⟨(R u87 Z981 87),(R (R (R Z7643 u30 30) u88 88) u92 92),(R u87 Z981 87),(R u87 Z981 87)⟩,(R u109 Z2327 109),Z3733,(R (R (R Z5431 u22 22) u27 27) u91 91)⟩,⟨(R (R (R Z1222 u8 8) u22 22) u23 23),(R u49 Z2692 49),Z4247,(R Z5745 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6723,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1315,Z2775,Z4537⟩,⟨⟨(R Z295 u78 78),(R Z7141 u30 30),(R Z295 u78 78),(R Z295 u78 78)⟩,(R u49 (R u1 Z1688 1) 49),(R u109 Z3151 109),(R Z4981 u76 76)⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z7399 u88 88),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,Z2020,Z3501,(R (R Z5185 u78 78) u112 112)⟩,⟨⟨Z1008,(R Z7697 u30 30),Z1008,Z1008⟩,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3811,(R Z5612 u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6800,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z1435 u27 27) u60 60),(R u87 Z2831 87),(R (R (R Z4759 u8 8) u78 78) u100 100)⟩,⟨⟨Z380,(R Z7246 u122 122),Z380,Z380⟩,(R Z1782 u106 106),(R u128 Z3239 128),(R Z5041 u76 76)⟩,⟨⟨Z811,(R Z7439 u116 116),Z811,Z811⟩,Z2066,Z3581,(R (R Z5254 u27 27) u91 91)⟩,⟨⟨(R u87 Z1082 87),(R (R Z7771 u30 30) u116 116),(R u87 Z1082 87),(R u87 Z1082 87)⟩,(R u49 Z2525 49),Z3876,(R (R Z5670 u27 27) u91 91)⟩⟩,⟨⟨⟨Z149,(R (R Z6851 u30 30) u116 116),Z149,Z149⟩,Z1546,(R Z2864 u64 64),(R (R (R Z4826 u8 8) u27 27) u91 91)⟩,⟨⟨Z459,(R (R Z7311 u16 16) u30 30),Z459,Z459⟩,(R u109 Z1925 109),Z3325,(R (R (R (R Z5090 u22 22) u27 27) u78 78) u91 91)⟩,⟨⟨Z926,(R Z7532 u30 30),Z926,Z926⟩,(R u45 Z2300 45),Z3637,(R Z5306 u112 112)⟩,⟨⟨(R u87 Z1186 87),(R Z7809 u116 116),(R u87 Z1186 87),(R u87 Z1186 87)⟩,(R u49 Z2588 49),(R (R (R Z4141 u27 27) u78 78) u91 91),(R (R (R Z5700 u27 27) u91 91) u112 112)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z6935,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1593 u23 23) u27 27),(R u43 Z3011 43),(R (R Z4904 u76 76) u78 78)⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R (R Z7356 u16 16) u92 92),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,Z1982,Z3434,(R (R Z5143 u78 78) u112 112)⟩,⟨⟨Z991,(R (R (R Z7650 u88 88) u92 92) u122 122),Z991,Z991⟩,(R u45 Z2332 45),Z3758,(R (R (R Z5443 u22 22) u27 27) u91 91)⟩,⟨(R (R Z1226 u8 8) u23 23),(R u113 Z2712 113),(R (R Z4472 u27 27) u91 91),(R Z5763 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z6758,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,Z1322,Z2780,(R Z4596 u100 100)⟩,⟨⟨(R (R Z321 u8 8) u23 23),(R Z7177 u16 16),(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,Z1731,(R (R Z3181 u30 30) u64 64),(R (R (R Z4995 u27 27) u76 76) u91 91)⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z7412,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,(R Z2046 u111 111),Z3519,(R (R Z5196 u27 27) u91 91)⟩,⟨⟨(R (R (R Z1037 u88 88) u92 92) u116 116),(R Z7721 u122 122),(R (R (R Z1037 u88 88) u92 92) u116 116),(R (R (R Z1037 u88 88) u92 92) u116 116)⟩,(R u49 Z2505 49),Z3823,(R (R Z5655 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z6820 u30 30) u88 88),(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1489 u30 30),Z2841,(R (R Z4764 u8 8) u78 78)⟩,⟨⟨Z390,(R (R Z7263 u30 30) u122 122),Z390,Z390⟩,Z1849,(R u128 (R u124 Z3291 124) 128),(R Z5057 u78 78)⟩,⟨⟨(R (R (R Z829 u76 76) u78 78) u112 112),(R (R Z7444 u30 30) u92 92),(R (R (R Z829 u76 76) u78 78) u112 112),(R (R (R Z829 u76 76) u78 78) u112 112)⟩,(R (R Z2096 u100 100) u112 112),Z3606,Z5261⟩,⟨⟨Z1128,(R (R Z7777 u30 30) u116 116),Z1128,Z1128⟩,(R u49 Z2529 49),Z3881,(R (R (R Z5676 u27 27) u91 91) u100 100)⟩⟩,⟨⟨⟨(R Z166 u8 8),Z6857,(R Z166 u8 8),(R Z166 u8 8)⟩,Z1554,(R u128 Z2880 128),(R (R (R (R Z4843 u8 8) u27 27) u91 91) u106 106)⟩,⟨⟨Z471,(R (R Z7327 u16 16) u116 116),Z471,Z471⟩,Z1953,Z3353,(R (R (R Z5127 u27 27) u78 78) u91 91)⟩,⟨⟨(R Z932 u81 81),(R Z7578 u92 92),(R Z932 u81 81),(R Z932 u81 81)⟩,(R u45 Z2310 45),Z3680,(R (R Z5353 u27 27) u91 91)⟩,⟨⟨(R u87 Z1191 87),(R Z7843 u116 116),(R u87 Z1191 87),(R u87 Z1191 87)⟩,Z2651,(R (R Z4168 u78 78) u106 106),(R (R Z5720 u100 100) u112 112)⟩⟩,⟨⟨⟨Z247,(R Z6990 u122 122),Z247,Z247⟩,(R u87 Z1612 87),(R u45 Z3111 45),(R (R (R Z4916 u76 76) u78 78) u112 112)⟩,⟨⟨Z618,(R (R Z7362 u16 16) u30 30),Z618,Z618⟩,Z1987,Z3455,(R Z5150 u78 78)⟩,⟨⟨Z995,(R (R Z7656 u30 30) u88 88),Z995,Z995⟩,(R u45 Z2336 45),Z3762,(R (R (R Z5450 u22 22) u27 27) u91 91)⟩,⟨(R Z1278 u27 27),Z2734,(R (R (R Z4489 u27 27) u91 91) u106 106),(R Z5775 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5830 u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,(R (R Z1302 u81 81) u91 91),(R Z2757 u22 22),(R (R (R Z4496 u27 27) u91 91) u112 112)⟩,⟨⟨(R (R Z271 u8 8) u22 22),(R Z7005 u30 30),(R (R Z271 u8 8) u22 22),(R (R Z271 u8 8) u22 22)⟩,Z1630,(R u109 Z3137 109),(R (R Z4932 u76 76) u112 112)⟩,⟨⟨(R u45 Z634 45),(R (R Z7367 u16 16) u30 30),(R u45 Z634 45),(R u45 Z634 45)⟩,Z1992,Z3467,(R Z5165 u78 78)⟩,⟨⟨Z1000,(R Z7674 u88 88),Z1000,Z1000⟩,(R (R (R Z2381 u78 78) u106 106) u112 112),Z3773,(R (R Z5588 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6782,(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R Z1355 u92 92) u122 122),Z2795,(R Z4703 u112 112)⟩,⟨⟨(R u87 Z332 87),(R Z7184 u16 16),(R u87 Z332 87),(R u87 Z332 87)⟩,Z1754,(R u128 Z3199 128),(R (R (R Z5001 u27 27) u76 76) u91 91)⟩,⟨⟨Z752,(R (R Z7425 u30 30) u88 88),Z752,Z752⟩,Z2051,Z3546,Z5236⟩,⟨⟨(R (R Z1063 u22 22) u23 23),(R (R Z7737 u30 30) u92 92),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,(R u113 Z2513 113),Z3847,(R (R Z5661 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z6837 u122 122),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1497,Z2850,(R Z4777 u8 8)⟩,⟨⟨(R Z402 u88 88),(R (R Z7298 u16 16) u30 30),(R Z402 u88 88),(R Z402 u88 88)⟩,(R Z1862 u44 44),(R u128 (R u124 Z3308 124) 128),(R Z5066 u78 78)⟩,⟨⟨(R Z905 u22 22),(R (R Z7456 u30 30) u116 116),(R Z905 u22 22),(R Z905 u22 22)⟩,(R Z2178 u44 44),Z3616,(R Z5271 u106 106)⟩,⟨⟨Z1140,(R Z7784 u30 30),Z1140,Z1140⟩,(R u113 Z2555 113),(R (R (R Z4075 u27 27) u76 76) u91 91),(R (R (R Z5688 u27 27) u91 91) u112 112)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z6871,(R u1 Z195 1),(R u1 Z195 1)⟩,(R Z1569 u78 78),(R u113 Z2937 113),(R Z4861 u8 8)⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R (R Z7338 u16 16) u88 88) u116 116),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,Z1965,Z3375,(R (R (R (R Z5132 u27 27) u78 78) u91 91) u106 106)⟩,⟨⟨(R Z960 u27 27),(R Z7601 u30 30),(R Z960 u27 27),(R Z960 u27 27)⟩,(R u109 Z2317 109),Z3713,(R (R (R Z5358 u27 27) u91 91) u112 112)⟩,⟨(R (R u87 Z1197 87) u88 88),(R u49 Z2682 49),(R (R Z4207 u27 27) u91 91),Z5736⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5864 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1309,Z2770,(R (R Z4509 u27 27) u91 91)⟩,⟨⟨Z285,(R Z7126 u122 122),Z285,Z285⟩,(R (R (R Z1651 u16 16) u30 30) u64 64),(R u109 Z3145 109),(R Z4942 u76 76)⟩,⟨⟨(R u109 Z663 109),(R Z7385 u16 16),(R u109 Z663 109),(R u109 Z663 109)⟩,Z2012,Z3495,(R Z5171 u78 78)⟩,⟨⟨Z1005,(R Z7682 u88 88),Z1005,Z1005⟩,(R u45 (R u43 Z2395 43) 45),Z3799,(R (R Z5597 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6794 u88 88),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1425,(R u87 Z2823 87),(R (R Z4749 u8 8) u76 76)⟩,⟨⟨(R u87 Z340 87),(R Z7193 u30 30),(R u87 Z340 87),(R u87 Z340 87)⟩,(R (R Z1779 u100 100) u106 106),(R Z3234 u64 64),(R Z5010 u76 76)⟩,⟨⟨(R Z774 u111 111),(R Z7435 u30 30),(R Z774 u111 111),(R Z774 u111 111)⟩,Z2060,Z3555,(R (R Z5248 u27 27) u91 91)⟩,⟨⟨(R u87 Z1070 87),(R (R Z7759 u92 92) u116 116),(R u87 Z1070 87),(R u87 Z1070 87)⟩,(R u113 (R Z2521 u81 81) 113),Z3868,(R (R Z5665 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6848 u30 30),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1515,Z2859,(R (R Z4800 u8 8) u22 22)⟩,⟨⟨Z429,(R Z7303 u16 16),Z429,Z429⟩,(R u45 Z1904 45),Z3320,(R Z5072 u78 78)⟩,⟨⟨Z922,(R (R Z7502 u88 88) u92 92),Z922,Z922⟩,(R u43 Z2223 43),Z3632,Z5296⟩,⟨⟨(R Z1145 u88 88),(R Z7791 u30 30),(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u49 Z2578 49),(R Z4105 u76 76),(R (R (R Z5696 u27 27) u91 91) u106 106)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z6918 u16 16),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1576,Z2965,(R (R Z4878 u8 8) u112 112)⟩,⟨⟨(R u43 Z519 43),(R (R Z7351 u16 16) u122 122),(R u43 Z519 43),(R u43 Z519 43)⟩,Z1976,Z3385,(R (R (R Z5137 u27 27) u78 78) u91 91)⟩,⟨⟨(R (R Z986 u81 81) u91 91),(R (R Z7646 u88 88) u92 92),(R (R Z986 u81 81) u91 91),(R (R Z986 u81 81) u91 91)⟩,(R (R u109 (R Z2328 u105 105) 109) u111 111),Z3735,(R Z5433 u22 22)⟩,⟨(R (R Z1223 u22 22) u23 23),(R u49 Z2694 49),(R (R (R Z4324 u22 22) u27 27) u91 91),Z5752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6725,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1316,Z2776,Z4539⟩,⟨⟨Z300,(R Z7173 u16 16),Z300,Z300⟩,(R u49 (R u1 Z1697 1) 49),Z3158,(R (R (R Z4991 u27 27) u76 76) u91 91)⟩,⟨⟨(R Z693 u16 16),Z7400,(R Z693 u16 16),(R Z693 u16 16)⟩,Z2021,Z3505,(R (R Z5186 u78 78) u112 112)⟩,⟨⟨Z1009,(R Z7699 u30 30),Z1009,Z1009⟩,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3813,(R Z5639 u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6801 u116 116),(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z1437 u27 27) u60 60),(R u87 Z2833 87),(R (R Z4760 u8 8) u78 78)⟩,⟨⟨Z381,(R (R Z7248 u30 30) u92 92),Z381,Z381⟩,(R u43 Z1789 43),(R u128 Z3241 128),(R (R Z5049 u76 76) u112 112)⟩,⟨⟨(R (R (R Z825 u76 76) u78 78) u112 112),Z7440,(R (R (R Z825 u76 76) u78 78) u112 112),(R (R (R Z825 u76 76) u78 78) u112 112)⟩,Z2079,Z3583,(R (R Z5256 u27 27) u91 91)⟩,⟨⟨(R Z1093 u81 81),(R Z7772 u30 30),(R Z1093 u81 81),(R Z1093 u81 81)⟩,(R u49 Z2526 49),Z3878,(R (R Z5671 u27 27) u91 91)⟩⟩,⟨⟨⟨Z150,(R Z6852 u30 30),Z150,Z150⟩,Z1547,(R Z2865 u64 64),(R Z4827 u8 8)⟩,⟨⟨Z460,(R (R Z7322 u16 16) u92 92),Z460,Z460⟩,Z1943,Z3328,(R (R (R Z5115 u27 27) u78 78) u91 91)⟩,⟨⟨Z927,(R (R Z7534 u30 30) u116 116),Z927,Z927⟩,(R u45 Z2301 45),Z3653,Z5308⟩,⟨⟨(R u87 Z1187 87),(R Z7833 u116 116),(R u87 Z1187 87),(R u87 Z1187 87)⟩,(R u113 Z2614 113),(R (R (R Z4143 u27 27) u78 78) u91 91),(R (R (R Z5701 u27 27) u91 91) u112 112)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z6944 u122 122),(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1594 u23 23) u27 27),(R u43 Z3016 43),(R (R (R (R Z4909 u27 27) u76 76) u78 78) u91 91)⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R (R Z7357 u16 16) u92 92) u116 116),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,Z1983,Z3451,(R Z5144 u78 78)⟩,⟨⟨Z992,(R (R Z7653 u30 30) u88 88),Z992,Z992⟩,(R u45 Z2333 45),Z3759,(R (R (R Z5444 u22 22) u27 27) u91 91)⟩,⟨(R (R Z1227 u8 8) u22 22),(R u113 Z2713 113),(R (R Z4476 u27 27) u91 91),Z5767⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z6770 u16 16) u30 30),Z35,Z35⟩,Z1323,Z2781,Z4624⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R (R Z7178 u16 16) u92 92),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,Z1742,(R (R Z3182 u30 30) u64 64),(R (R (R (R Z4996 u27 27) u76 76) u91 91) u106 106)⟩,⟨⟨Z724,(R Z7413 u92 92),Z724,Z724⟩,(R (R Z2047 u99 99) u111 111),Z3521,Z5198⟩,⟨⟨(R (R Z1038 u88 88) u116 116),(R Z7728 u122 122),(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,(R u113 Z2506 113),Z3829,(R (R Z5656 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6821 u88 88),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1490 u30 30),Z2843,(R (R (R Z4772 u8 8) u27 27) u91 91)⟩,⟨⟨Z392,(R Z7294 u16 16),Z392,Z392⟩,Z1850,(R u128 (R u124 Z3295 124) 128),(R (R (R Z5061 u27 27) u78 78) u91 91)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z7447 u92 92),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u45 (R u43 Z2103 43) 45),Z3609,Z5264⟩,⟨⟨Z1129,(R Z7778 u30 30),Z1129,Z1129⟩,(R u49 Z2530 49),Z3885,(R (R (R Z5681 u27 27) u91 91) u106 106)⟩⟩,⟨⟨⟨(R Z167 u8 8),Z6860,(R Z167 u8 8),(R Z167 u8 8)⟩,Z1556,(R (R Z2889 u88 88) u116 116),(R (R (R (R Z4844 u8 8) u27 27) u91 91) u112 112)⟩,⟨⟨Z472,(R (R Z7330 u16 16) u122 122),Z472,Z472⟩,Z1956,Z3357,(R (R (R Z5128 u27 27) u78 78) u91 91)⟩,⟨⟨(R Z933 u81 81),(R Z7586 u122 122),(R Z933 u81 81),(R Z933 u81 81)⟩,(R u45 Z2311 45),Z3684,(R (R (R Z5354 u27 27) u91 91) u100 100)⟩,⟨(R u87 Z1192 87),(R Z2652 u60 60),(R (R Z4172 u78 78) u112 112),(R Z5723 u100 100)⟩⟩,⟨⟨⟨Z256,(R (R Z6999 u92 92) u122 122),Z256,Z256⟩,(R u87 Z1613 87),(R u45 Z3113 45),(R (R Z4922 u22 22) u76 76)⟩,⟨⟨(R u45 Z622 45),(R (R Z7363 u16 16) u30 30),(R u45 Z622 45),(R u45 Z622 45)⟩,Z1988,Z3458,(R (R Z5151 u78 78) u106 106)⟩,⟨⟨Z996,(R (R Z7657 u30 30) u88 88),Z996,Z996⟩,(R u45 Z2337 45),Z3763,(R (R (R Z5452 u22 22) u27 27) u91 91)⟩,⟨Z1286,Z2736,(R (R (R Z4491 u27 27) u91 91) u106 106),(R Z5789 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5845 u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,(R (R Z1304 u81 81) u91 91),(R Z2759 u22 22),(R (R Z4497 u27 27) u91 91)⟩,⟨⟨(R (R Z273 u8 8) u22 22),(R Z7011 u116 116),(R (R Z273 u8 8) u22 22),(R (R Z273 u8 8) u22 22)⟩,(R (R (R Z1648 u16 16) u30 30) u64 64),(R u109 Z3139 109),(R Z4933 u76 76)⟩,⟨⟨(R u109 Z657 109),(R Z7371 u16 16),(R u109 Z657 109),(R u109 Z657 109)⟩,Z1994,Z3488,(R (R Z5166 u78 78) u106 106)⟩,⟨⟨Z1001,(R Z7675 u88 88),Z1001,Z1001⟩,(R u45 (R u43 Z2383 43) 45),Z3793,(R (R (R Z5592 u27 27) u91 91) u106 106)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6784 u30 30),(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R Z1356 u92 92) u122 122),(R u87 Z2817 87),(R (R Z4734 u8 8) u76 76)⟩,⟨⟨(R u87 Z334 87),(R (R Z7186 u16 16) u122 122),(R u87 Z334 87),(R u87 Z334 87)⟩,Z1755,(R u128 Z3200 128),(R (R Z5003 u76 76) u100 100)⟩,⟨⟨Z753,(R (R Z7429 u88 88) u116 116),Z753,Z753⟩,Z2052,Z3547,Z5237⟩,⟨⟨(R (R Z1064 u22 22) u23 23),(R (R (R Z7739 u30 30) u92 92) u122 122),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,(R u113 Z2515 113),Z3854,(R (R Z5662 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z6839 u30 30) u92 92),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1498,Z2852,(R (R Z4779 u8 8) u112 112)⟩,⟨⟨(R Z403 u88 88),(R Z7299 u16 16),(R Z403 u88 88),(R Z403 u88 88)⟩,(R Z1863 u44 44),(R u128 (R Z3314 u112 112) 128),(R (R Z5068 u78 78) u112 112)⟩,⟨⟨(R Z906 u22 22),(R Z7457 u30 30),(R Z906 u22 22),(R Z906 u22 22)⟩,(R u43 Z2218 43),Z3618,(R Z5272 u112 112)⟩,⟨⟨(R Z1142 u88 88),(R (R Z7785 u30 30) u122 122),(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u113 Z2558 113),(R (R (R Z4076 u27 27) u76 76) u91 91),(R (R Z5689 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z6872 u122 122),(R u1 Z200 1),(R u1 Z200 1)⟩,(R Z1571 u78 78),(R (R (R Z2942 u105 105) u122 122) u123 123),(R (R Z4863 u8 8) u112 112)⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z7341 u16 16) u88 88) u122 122),(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,Z1967,Z3378,(R (R (R (R Z5133 u27 27) u78 78) u91 91) u112 112)⟩,⟨⟨(R u87 Z968 87),(R (R Z7633 u88 88) u92 92),(R u87 Z968 87),(R u87 Z968 87)⟩,(R u109 Z2325 109),Z3716,(R Z5377 u112 112)⟩,⟨(R (R u87 Z1198 87) u88 88),(R u49 Z2687 49),(R (R Z4208 u27 27) u91 91),Z5737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5868 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1310,Z2773,(R (R Z4511 u27 27) u91 91)⟩,⟨⟨Z289,(R Z7138 u30 30),Z289,Z289⟩,(R u128 Z1667 128),(R u109 Z3147 109),(R (R (R (R Z4954 u22 22) u27 27) u76 76) u91 91)⟩,⟨⟨(R u109 Z664 109),(R (R (R Z7390 u16 16) u116 116) u122 122),(R u109 Z664 109),(R u109 Z664 109)⟩,Z2017,Z3498,(R (R Z5173 u78 78) u112 112)⟩,⟨⟨Z1006,(R (R Z7688 u30 30) u92 92),Z1006,Z1006⟩,(R (R Z2456 u44 44) u64 64),Z3800,Z5598⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z6796 u92 92),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1427,(R u87 Z2828 87),(R (R Z4750 u8 8) u76 76)⟩,⟨⟨(R u87 Z343 87),(R Z7200 u122 122),(R u87 Z343 87),(R u87 Z343 87)⟩,(R Z1780 u100 100),(R Z3235 u64 64),(R Z5011 u76 76)⟩,⟨⟨(R (R Z775 u75 75) u111 111),Z7436,(R (R Z775 u75 75) u111 111),(R (R Z775 u75 75) u111 111)⟩,Z2061,Z3557,(R (R (R Z5252 u27 27) u91 91) u106 106)⟩,⟨⟨(R u87 Z1071 87),(R Z7769 u30 30),(R u87 Z1071 87),(R u87 Z1071 87)⟩,(R u49 Z2523 49),Z3874,(R (R (R Z5666 u27 27) u91 91) u106 106)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6849 u30 30),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1516,(R Z2861 u64 64),(R (R (R (R Z4801 u8 8) u22 22) u27 27) u91 91)⟩,⟨⟨(R u65 Z437 65),(R (R Z7305 u16 16) u122 122),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u45 Z1905 45),Z3321,(R (R (R Z5076 u27 27) u78 78) u91 91)⟩,⟨⟨Z923,(R (R Z7507 u88 88) u116 116),Z923,Z923⟩,(R u43 Z2224 43),Z3633,(R Z5302 u106 106)⟩,⟨⟨(R Z1147 u88 88),(R (R Z7792 u30 30) u122 122),(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u49 Z2579 49),(R Z4107 u76 76),(R (R (R Z5697 u27 27) u91 91) u106 106)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z6922 u16 16) u92 92),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1582,(R Z2968 u60 60),(R Z4879 u8 8)⟩,⟨⟨(R u43 Z521 43),(R (R (R Z7353 u16 16) u30 30) u92 92),(R u43 Z521 43),(R u43 Z521 43)⟩,Z1979,Z3388,(R Z5138 u78 78)⟩,⟨⟨Z989,(R (R (R Z7647 u88 88) u92 92) u116 116),Z989,Z989⟩,(R u45 Z2330 45),Z3739,(R Z5435 u22 22)⟩,⟨(R (R (R Z1224 u8 8) u22 22) u23 23),(R u49 Z2700 49),(R (R Z4469 u27 27) u91 91),(R (R Z5756 u100 100) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z6739 u30 30),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1317,Z2778,(R Z4556 u100 100)⟩,⟨⟨Z315,(R Z7175 u16 16),Z315,Z315⟩,(R u113 (R u65 Z1714 65) 113),(R Z3179 u64 64),(R (R (R Z4992 u27 27) u76 76) u91 91)⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z7401 u92 92),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,(R (R Z2043 u99 99) u111 111),Z3506,(R Z5189 u78 78)⟩,⟨⟨Z1018,(R (R Z7703 u30 30) u122 122),Z1018,Z1018⟩,(R u49 Z2490 49),Z3816,(R (R Z5653 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6812,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1466,Z2834,(R (R Z4761 u8 8) u78 78)⟩,⟨⟨Z384,(R (R Z7255 u92 92) u122 122),Z384,Z384⟩,(R u43 Z1801 43),(R u128 Z3246 128),(R (R Z5050 u76 76) u112 112)⟩,⟨⟨(R (R (R Z826 u76 76) u78 78) u112 112),Z7441,(R (R (R Z826 u76 76) u78 78) u112 112),(R (R (R Z826 u76 76) u78 78) u112 112)⟩,Z2085,Z3589,(R (R Z5257 u27 27) u91 91)⟩,⟨⟨Z1126,(R (R Z7774 u30 30) u122 122),Z1126,Z1126⟩,(R u49 Z2527 49),Z3879,(R (R (R (R Z5674 u27 27) u91 91) u100 100) u106 106)⟩⟩,⟨⟨⟨Z161,(R Z6853 u30 30),Z161,Z161⟩,Z1550,(R u128 Z2868 128),(R (R (R Z4838 u8 8) u27 27) u91 91)⟩,⟨⟨Z466,(R (R Z7323 u16 16) u30 30),Z466,Z466⟩,Z1949,Z3337,(R Z5117 u78 78)⟩,⟨⟨(R Z930 u81 81),(R Z7535 u30 30),(R Z930 u81 81),(R Z930 u81 81)⟩,(R u45 Z2306 45),Z3654,Z5312⟩,⟨⟨(R u87 Z1189 87),(R Z7834 u116 116),(R u87 Z1189 87),(R u87 Z1189 87)⟩,Z2647,(R (R (R Z4144 u27 27) u78 78) u91 91),(R (R Z5703 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z6973 u30 30) u88 88),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u87 Z1600 87),Z3105,(R (R Z4910 u76 76) u78 78)⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R Z7358 u16 16) u92 92),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,Z1985,Z3452,(R Z5146 u78 78)⟩,⟨⟨Z993,(R (R Z7654 u30 30) u88 88),Z993,Z993⟩,(R u45 Z2334 45),Z3760,(R (R (R (R Z5448 u22 22) u27 27) u91 91) u106 106)⟩,⟨Z1254,(R u113 Z2714 113),(R (R Z4484 u27 27) u91 91),(R Z5769 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6773 u16 16),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1327,Z2782,(R (R Z4676 u106 106) u112 112)⟩,⟨⟨Z328,(R (R Z7179 u16 16) u30 30),Z328,Z328⟩,Z1744,(R Z3183 u30 30),(R (R (R (R Z4997 u27 27) u76 76) u91 91) u112 112)⟩,⟨⟨(R Z746 u16 16),(R Z7421 u122 122),(R Z746 u16 16),(R Z746 u16 16)⟩,(R (R Z2048 u99 99) u111 111),Z3524,(R Z5203 u112 112)⟩,⟨⟨(R (R (R Z1040 u88 88) u92 92) u116 116),(R Z7730 u122 122),(R (R (R Z1040 u88 88) u92 92) u116 116),(R (R (R Z1040 u88 88) u92 92) u116 116)⟩,(R u113 Z2508 113),Z3830,(R (R (R Z5657 u27 27) u91 91) u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6823 u88 88),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1491 u30 30),Z2844,(R Z4773 u8 8)⟩,⟨⟨Z394,(R (R Z7295 u16 16) u88 88),Z394,Z394⟩,Z1853,(R u128 (R u124 Z3297 124) 128),(R Z5062 u78 78)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z7448 u92 92) u116 116),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u45 (R u43 Z2115 43) 45),Z3613,Z5266⟩,⟨⟨Z1130,(R Z7779 u30 30),Z1130,Z1130⟩,(R u49 Z2531 49),Z3886,(R (R (R Z5682 u27 27) u91 91) u112 112)⟩⟩,⟨⟨⟨Z173,Z6863,Z173,Z173⟩,Z1558,(R u49 Z2898 49),(R (R (R Z4845 u8 8) u27 27) u91 91)⟩,⟨⟨Z475,(R (R (R Z7333 u16 16) u88 88) u92 92),Z475,Z475⟩,Z1959,Z3359,(R (R (R (R Z5129 u27 27) u78 78) u91 91) u100 100)⟩,⟨⟨(R Z934 u81 81),(R (R Z7595 u92 92) u122 122),(R Z934 u81 81),(R Z934 u81 81)⟩,(R u45 Z2312 45),Z3686,(R (R Z5355 u27 27) u91 91)⟩,⟨(R u87 Z1193 87),(R Z2653 u60 60),(R Z4184 u78 78),Z5730⟩⟩,⟨⟨⟨(R (R Z268 u8 8) u22 22),(R Z7001 u30 30),(R (R Z268 u8 8) u22 22),(R (R Z268 u8 8) u22 22)⟩,Z1614,(R u45 Z3115 45),(R (R (R Z4925 u27 27) u76 76) u91 91)⟩,⟨⟨(R u45 Z625 45),(R (R Z7364 u16 16) u30 30),(R u45 Z625 45),(R u45 Z625 45)⟩,Z1989,Z3460,(R (R Z5152 u78 78) u112 112)⟩,⟨⟨Z997,(R Z7660 u88 88),Z997,Z997⟩,(R u45 Z2338 45),Z3764,(R (R (R Z5453 u22 22) u27 27) u91 91)⟩,⟨Z1287,Z2745,(R (R (R Z4492 u27 27) u91 91) u106 106),(R (R (R Z5802 u100 100) u106 106) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z5852,(R u1 Z14 1),(R u1 Z14 1)⟩,(R (R Z1306 u81 81) u91 91),Z2764,(R (R Z4499 u27 27) u91 91)⟩,⟨⟨Z276,Z7071,Z276,Z276⟩,(R (R (R Z1649 u16 16) u30 30) u64 64),(R u109 Z3141 109),(R Z4935 u76 76)⟩,⟨⟨(R u109 Z659 109),(R (R Z7375 u16 16) u122 122),(R u109 Z659 109),(R u109 Z659 109)⟩,Z1995,Z3489,(R (R Z5167 u78 78) u112 112)⟩,⟨⟨Z1002,(R (R Z7678 u88 88) u116 116),Z1002,Z1002⟩,(R u45 (R u43 Z2393 43) 45),Z3794,(R (R (R Z5593 u27 27) u91 91) u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6787,(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z1359 u92 92) u122 122),(R u87 Z2820 87),(R (R (R (R Z4739 u8 8) u27 27) u76 76) u91 91)⟩,⟨⟨Z335,Z7191,Z335,Z335⟩,Z1756,(R Z3209 u122 122),(R Z5005 u76 76)⟩,⟨⟨Z758,(R (R Z7432 u88 88) u122 122),Z758,Z758⟩,Z2054,Z3551,(R Z5242 u112 112)⟩,⟨⟨(R (R Z1065 u22 22) u23 23),(R (R Z7754 u92 92) u116 116),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,(R u113 Z2516 113),Z3861,(R (R (R Z5663 u27 27) u91 91) u100 100)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z6842 u92 92),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1513,Z2853,(R Z4780 u8 8)⟩,⟨⟨(R Z404 u88 88),(R Z7301 u16 16),(R Z404 u88 88),(R Z404 u88 88)⟩,Z1890,Z3318,(R Z5069 u78 78)⟩,⟨⟨Z920,(R (R Z7459 u30 30) u122 122),Z920,Z920⟩,(R u43 Z2221 43),Z3619,Z5276⟩,⟨⟨(R Z1143 u88 88),(R (R Z7787 u30 30) u116 116),(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u49 Z2576 49),(R Z4077 u76 76),(R (R (R (R Z5693 u27 27) u91 91) u106 106) u112 112)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z6892 u30 30),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1572,Z2952,(R (R Z4868 u8 8) u100 100)⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),(R (R Z7343 u16 16) u92 92),(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,Z1972,Z3382,(R (R (R Z5134 u27 27) u78 78) u91 91)⟩,⟨⟨(R u87 Z969 87),(R (R Z7641 u88 88) u122 122),(R u87 Z969 87),(R u87 Z969 87)⟩,(R u109 Z2326 109),Z3719,(R Z5389 u100 100)⟩,⟨Z1219,(R u49 Z2688 49),Z4245,(R Z5741 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z6257 u16 16) u30 30),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1311,Z2774,(R (R Z4512 u27 27) u91 91)⟩,⟨⟨Z292,(R (R Z7140 u30 30) u116 116),Z292,Z292⟩,(R (R Z1672 u88 88) u92 92),(R u109 Z3150 109),(R (R (R Z4979 u27 27) u76 76) u91 91)⟩,⟨⟨(R Z665 u78 78),(R (R Z7393 u16 16) u122 122),(R Z665 u78 78),(R Z665 u78 78)⟩,Z2018,Z3500,(R (R Z5183 u78 78) u112 112)⟩,⟨⟨Z1007,(R (R Z7695 u92 92) u122 122),Z1007,Z1007⟩,(R (R Z2457 u16 16) u44 44),Z3810,(R Z5611 u106 106)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6797 u30 30),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1430,(R u87 Z2829 87),(R (R (R (R Z4756 u8 8) u27 27) u78 78) u91 91)⟩,⟨⟨(R u87 Z346 87),(R Z7238 u92 92),(R u87 Z346 87),(R u87 Z346 87)⟩,(R (R Z1781 u100 100) u106 106),(R Z3236 u64 64),(R (R Z5015 u76 76) u106 106)⟩,⟨⟨(R (R Z776 u75 75) u111 111),Z7438,(R (R Z776 u75 75) u111 111),(R (R Z776 u75 75) u111 111)⟩,Z2063,Z3560,(R (R (R Z5253 u27 27) u91 91) u112 112)⟩,⟨⟨(R u87 Z1072 87),(R Z7770 u30 30),(R u87 Z1072 87),(R u87 Z1072 87)⟩,(R u49 Z2524 49),Z3875,(R (R (R Z5667 u27 27) u91 91) u112 112)⟩⟩,⟨⟨⟨Z141,(R Z6850 u30 30),Z141,Z141⟩,Z1518,(R Z2862 u64 64),(R (R Z4802 u8 8) u22 22)⟩,⟨⟨(R u65 Z440 65),(R (R Z7308 u16 16) u88 88),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u109 Z1918 109),Z3322,(R Z5078 u78 78)⟩,⟨⟨Z924,(R (R Z7526 u92 92) u116 116),Z924,Z924⟩,(R (R u43 Z2225 43) u44 44),Z3635,(R Z5305 u112 112)⟩,⟨⟨(R u87 Z1185 87),(R Z7798 u116 116),(R u87 Z1185 87),(R u87 Z1185 87)⟩,(R u49 Z2586 49),(R Z4120 u76 76),(R (R (R Z5698 u27 27) u91 91) u112 112)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z6930 u16 16) u122 122),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1588,(R Z2970 u60 60),(R Z4903 u8 8)⟩,⟨⟨(R u43 Z530 43),(R (R Z7355 u16 16) u92 92),(R u43 Z530 43),(R u43 Z530 43)⟩,Z1981,Z3403,(R Z5140 u78 78)⟩,⟨⟨Z990,(R (R Z7648 u88 88) u92 92),Z990,Z990⟩,(R u45 Z2331 45),Z3756,(R Z5439 u22 22)⟩,⟨(R (R (R Z1225 u8 8) u22 22) u23 23),(R u113 Z2708 113),(R (R Z4471 u27 27) u91 91),Z5761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6742,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1321,Z2779,(R Z4592 u100 100)⟩,⟨⟨Z318,(R (R Z7176 u16 16) u88 88),Z318,Z318⟩,(R u113 (R u65 Z1723 65) 113),(R (R Z3180 u30 30) u64 64),(R (R (R Z4994 u27 27) u76 76) u91 91)⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z7406 u116 116),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,(R (R Z2044 u99 99) u111 111),Z3517,(R Z5192 u78 78)⟩,⟨⟨(R (R Z1036 u88 88) u92 92),(R Z7710 u122 122),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,(R u49 Z2495 49),Z3817,(R (R (R Z5654 u27 27) u91 91) u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z6819 u88 88) u92 92),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1477,Z2840,(R (R (R Z4763 u8 8) u78 78) u112 112)⟩,⟨⟨Z388,(R Z7259 u30 30),Z388,Z388⟩,Z1841,(R (R Z3263 u111 111) u123 123),(R Z5056 u76 76)⟩,⟨⟨(R (R Z827 u78 78) u112 112),(R Z7442 u122 122),(R (R Z827 u78 78) u112 112),(R (R Z827 u78 78) u112 112)⟩,Z2091,Z3591,Z5258⟩,⟨⟨Z1127,(R Z7776 u30 30),Z1127,Z1127⟩,(R u49 Z2528 49),Z3880,(R (R (R (R Z5675 u27 27) u91 91) u100 100) u112 112)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z6856,(R Z164 u8 8),(R Z164 u8 8)⟩,Z1552,(R u128 Z2874 128),(R (R (R Z4839 u8 8) u27 27) u91 91)⟩,⟨⟨Z470,(R Z7326 u16 16),Z470,Z470⟩,Z1950,Z3351,(R (R Z5122 u78 78) u112 112)⟩,⟨⟨(R Z931 u81 81),(R (R Z7569 u30 30) u88 88),(R Z931 u81 81),(R Z931 u81 81)⟩,(R u45 Z2309 45),Z3672,(R (R Z5321 u22 22) u106 106)⟩,⟨⟨(R u87 Z1190 87),Z7837,(R u87 Z1190 87),(R u87 Z1190 87)⟩,(R Z2650 u60 60),(R (R Z4156 u78 78) u100 100),Z5709⟩⟩,⟨⟨⟨Z244,(R Z6982 u92 92),Z244,Z244⟩,(R u87 Z1606 87),(R u45 Z3108 45),(R (R Z4911 u76 76) u78 78)⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R (R (R Z7360 u16 16) u92 92) u122 122),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,Z1986,Z3454,(R Z5147 u78 78)⟩,⟨⟨Z994,(R (R (R Z7655 u30 30) u88 88) u116 116),Z994,Z994⟩,(R u45 Z2335 45),Z3761,(R (R (R (R Z5449 u22 22) u27 27) u91 91) u112 112)⟩,⟨(R Z1276 u27 27),(R u113 Z2720 113),(R (R Z4488 u27 27) u91 91),Z5770⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6779,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1338,Z2787,(R Z4692 u106 106)⟩,⟨⟨(R u87 Z329 87),(R Z7180 u16 16),(R u87 Z329 87),(R u87 Z329 87)⟩,Z1746,(R (R Z3184 u30 30) u64 64),(R (R (R Z4998 u27 27) u76 76) u91 91)⟩,⟨⟨(R Z747 u16 16),(R Z7423 u88 88),(R Z747 u16 16),(R Z747 u16 16)⟩,Z2049,Z3525,(R (R (R Z5210 u22 22) u27 27) u91 91)⟩,⟨⟨(R (R (R Z1041 u88 88) u92 92) u116 116),(R (R Z7735 u30 30) u92 92),(R (R (R Z1041 u88 88) u92 92) u116 116),(R (R (R Z1041 u88 88) u92 92) u116 116)⟩,(R u113 Z2511 113),Z3831,(R (R (R Z5658 u27 27) u91 91) u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z6824 u88 88) u116 116),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1493,Z2846,(R (R Z4775 u8 8) u100 100)⟩,⟨⟨Z397,(R Z7296 u16 16),Z397,Z397⟩,Z1856,(R u128 (R u124 Z3301 124) 128),(R Z5063 u78 78)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z7451 u92 92) u122 122),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z2175,Z3614,Z5267⟩,⟨⟨Z1138,(R (R Z7782 u30 30) u116 116),Z1138,Z1138⟩,(R u49 Z2532 49),(R (R (R Z4004 u8 8) u27 27) u91 91),(R (R Z5683 u27 27) u91 91)⟩⟩,⟨⟨⟨Z179,(R Z6869 u116 116),Z179,Z179⟩,Z1563,(R u49 Z2902 49),(R (R (R Z4847 u8 8) u27 27) u91 91)⟩,⟨⟨Z477,(R (R (R Z7334 u16 16) u30 30) u88 88),Z477,Z477⟩,Z1962,Z3372,(R (R (R Z5130 u27 27) u78 78) u91 91)⟩,⟨⟨(R (R Z957 u23 23) u27 27),(R Z7599 u30 30),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,(R u109 Z2315 109),Z3708,(R (R Z5356 u27 27) u91 91)⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z2654 u60 60),(R Z4188 u78 78),Z5731⟩⟩,⟨⟨⟨(R Z269 u8 8),(R Z7003 u30 30),(R Z269 u8 8),(R Z269 u8 8)⟩,(R u87 Z1618 87),(R u45 Z3121 45),(R Z4926 u76 76)⟩,⟨⟨(R u45 Z627 45),(R (R (R Z7365 u16 16) u30 30) u116 116),(R u45 Z627 45),(R u45 Z627 45)⟩,Z1990,Z3462,(R (R Z5157 u78 78) u100 100)⟩,⟨⟨Z998,(R (R Z7662 u88 88) u116 116),Z998,Z998⟩,(R u45 Z2339 45),Z3765,(R (R Z5495 u22 22) u106 106)⟩,⟨Z1299,Z2748,(R (R (R Z4493 u27 27) u91 91) u112 112),(R (R Z5807 u100 100) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15070 ok15070)
