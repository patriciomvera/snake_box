import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s29835 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359007) (lf 90117) (lf 90117)) (node (lf 10551960982613777367054) (lf 954846689523630104) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 105015911309471) (lf 1144013269855305780) (lf 105015911309471) (lf 105015911309471)) (node (lf 1728715) (lf 936836692550746120) (lf 1728715) (lf 1728715))) (node (node (lf 110510650499207) (lf 3514795) (lf 110510650499207) (lf 110510650499207)) (node (lf 7046733833) (lf 954857684640038940) (lf 7046733833) (lf 7046733833)) (node (lf 128106595147973) (lf 950349690455752712) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906709733) (lf 7674611223571009454092) (lf 15906709733) (lf 15906709733))) (node (node (lf 711647915559436422) (lf 100060054863900) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 11879678096) (lf 10604183582) (lf 11879678096) (lf 11879678096)) (node (lf 114912858300559) (lf 950357387842568212) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203773452495) (lf 855777398426681386) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 99516071190675) (lf 954870336271843392) (lf 99516071190675) (lf 99516071190675)) (node (lf 8120705079) (lf 112162400469046) (lf 8120705079) (lf 8120705079)) (node (lf 119311307415701) (lf 1062972119015325738) (lf 119311307415701) (lf 119311307415701)) (node (lf 13946306040905086091322) (lf 7010555475006696325162) (lf 13946306040905086091322) (lf 13946306040905086091322)))) (node (node (node (lf 1335443) (lf 3326251) (lf 1335443) (lf 1335443)) (node (lf 123708011454623) (lf 774702706844860440) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953460897) (lf 9371900852629469298742) (lf 12953460897) (lf 12953460897)) (node (lf 1843421) (lf 7231889363602151653384) (lf 1843421) (lf 1843421))) (node (node (lf 10403029131) (lf 3178869) (lf 10403029131) (lf 10403029131)) (node (lf 1053936882281627786) (lf 837768490630152220) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8560262142083443769480) (lf 1004417075240370184) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040911047) (lf 8781587004781436207116) (lf 16040911047) (lf 16040911047))) (node (node (lf 44533509398537) (lf 12080930868) (lf 44533509398537) (lf 44533509398537)) (node (lf 8929061901273753084066) (lf 9371846796239801221150) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 5436465229) (lf 116010423418930) (lf 5436465229) (lf 5436465229)) (node (lf 1657385143260479536) (lf 936846589766008882) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 1677910023) (lf 83572547584016) (lf 1677910023) (lf 1677910023)) (node (lf 8254906427) (lf 113262583201856) (lf 8254906427) (lf 8254906427)) (node (lf 1827033) (lf 1098994319367241776) (lf 1827033) (lf 1827033)) (node (lf 14093884496544902529118) (lf 7674728336952530599984) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 10000375941) (lf 3293509) (lf 10000375941) (lf 10000375941)) (node (lf 1466531) (lf 810731503863889944) (lf 1466531) (lf 1466531)) (node (lf 125908377215173) (lf 7600977398250670227520) (lf 125908377215173) (lf 125908377215173)) (node (lf 1585320401457348688) (lf 9002947931467330224136) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 42334217805837) (lf 3383707) (lf 42334217805837) (lf 42334217805837)) (node (lf 7315234853) (lf 927843783054671900) (lf 7315234853) (lf 7315234853)) (node (lf 42336231399437) (lf 1004399483322499084) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449976939) (lf 936836693356052500) (lf 7449976939) (lf 7449976939))) (node (node (lf 114908697043081) (lf 13826023502) (lf 114908697043081) (lf 114908697043081)) (node (lf 7852171285) (lf 8264952087519248678956) (lf 7852171285) (lf 7852171285)) (node (lf 5436416017) (lf 1004400584444756004) (lf 5436416017) (lf 5436416017)) (node (lf 13724918087124272316468) (lf 1071984265401319528) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 88520954929301) (lf 98965710602256) (lf 88520954929301) (lf 88520954929301)) (node (lf 4362559541) (lf 123159127523406) (lf 4362559541) (lf 4362559541)) (node (lf 5973385289) (lf 1044951125180874820) (lf 5973385289) (lf 5973385289)) (lf 3227907))) (node (node (node (lf 10134610055) (lf 3391829) (lf 10134610055) (lf 10134610055)) (node (lf 1035927981061849222) (lf 9371873814539030609944) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13490512007) (lf 954873080219074632) (lf 13490512007) (lf 13490512007)) (node (lf 1892515) (lf 936836692819181580) (lf 1892515) (lf 1892515))) (node (node (lf 918828891447050372) (lf 1144021517400522768) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1062944631225090188) (lf 1008919572671741980) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912724033677) (lf 1004393985898496014) (lf 114912724033677) (lf 114912724033677)) (node (lf 9224444023324234301610) (lf 792723705108496420) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 82814444134824463330082835) (lf 1144021519816441908) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 105015642841239) (lf 954857687056285740) (lf 105015642841239) (lf 105015642841239)) (node (lf 1728595) (lf 1044951123167608870) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 8560081973902582349860) (lf 8121147447) (lf 8121147447))) (node (node (lf 3959660571) (lf 7600923328666862616592) (lf 3959660571) (lf 3959660571)) (node (lf 35738356244535) (lf 8264979113515059462196) (lf 35738356244535) (lf 35738356244535)) (node (lf 1007709) (lf 6051162634893771505672) (lf 1007709) (lf 1007709)) (lf 3293455)))) (node (node (node (node (lf 1106053) (lf 3490079) (lf 1106053) (lf 1106053)) (node (lf 105014166282383) (lf 6346391613663047041048) (lf 105014166282383) (lf 105014166282383)) (node (lf 864796144299327646) (lf 837769594302578742) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1663131) (lf 6125057697579801018376) (lf 1663131) (lf 1663131))) (node (node (lf 110511187435657) (lf 3309923) (lf 110511187435657) (lf 110511187435657)) (node (lf 860169) (lf 12080021532) (lf 860169) (lf 860169)) (node (lf 119311039013061) (lf 950352988990685192) (lf 119311039013061) (lf 119311039013061)) (node (lf 16443613413) (lf 7010555458514021908492) (lf 16443613413) (lf 16443613413))) (node (node (lf 927828394321764486) (lf 107215269134364) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 92487031319406406334308386) (lf 6863008537417445982238) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 131405532717255) (lf 1044951121959649300) (lf 131405532717255) (lf 131405532717255)) (node (lf 139654017663182) (lf 1062942981286101034) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 117108257235077) (lf 1144021520621748288) (lf 117108257235077) (lf 117108257235077)) (node (lf 4362510361) (lf 12214796342) (lf 4362510361) (lf 4362510361)) (node (lf 9003002018649834406036) (lf 950357389721616432) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056379) (lf 8707655929791062081578) (lf 2056379) (lf 2056379)))) (node (node (node (lf 872488965) (lf 3309875) (lf 872488965) (lf 872488965)) (node (lf 864779649745617040) (lf 102264782405656) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 614467) (lf 7822284280641524072506) (lf 614467) (lf 614467)) (node (lf 794719) (lf 7231916385199915925512) (lf 794719) (lf 794719))) (node (node (lf 11476787339) (lf 3309941) (lf 11476787339) (lf 11476787339)) (node (lf 3288703019) (lf 927840484519739420) (lf 3288703019) (lf 3288703019)) (node (lf 7181279307) (lf 1062972116733624328) (lf 7181279307) (lf 7181279307)) (node (lf 1908841) (lf 792721504877281294) (lf 1908841) (lf 1908841))) (node (node (lf 79724190736521) (lf 12215148598) (lf 79724190736521) (lf 79724190736521)) (node (lf 1482805) (lf 100067101294636) (lf 1482805) (lf 1482805)) (node (lf 44535523123217) (lf 127558315409512) (lf 44535523123217) (lf 44535523123217)) (node (lf 1990771) (lf 1098976176351641650) (lf 1990771) (lf 1990771))) (node (node (lf 10268893331) (lf 9663905808) (lf 10268893331) (lf 10268893331)) (node (lf 105015911276699) (lf 139650862661696) (lf 105015911276699) (lf 105015911276699)) (node (lf 1728711) (lf 1044951123972915250) (lf 1728711) (lf 1728711)) (node (lf 115457101795695841518534718) (lf 8707800048277673082928) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13221666949) (lf 3424585) (lf 13221666949) (lf 13221666949)) (node (lf 99517413499013) (lf 819738703118647320) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412670172896167502018) (lf 9371864829330008408128) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15101206689) (lf 7674485122781442850828) (lf 15101206689) (lf 15101206689))) (node (node (lf 81000834017453136196747268) (lf 3506559) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 97318390292621) (lf 918839882200645660) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928820162573) (lf 950367282910494732) (lf 59928820162573) (lf 59928820162573)) (node (lf 8255299691) (lf 1098966279941685268) (lf 8255299691) (lf 8255299691))) (node (node (lf 97317584773257) (lf 15033172035) (lf 97317584773257) (lf 97317584773257)) (node (lf 134702322458773) (lf 7822257251347178405932) (lf 134702322458773) (lf 134702322458773)) (node (lf 114912858316945) (lf 1044951123033391140) (lf 114912858316945) (lf 114912858316945)) (node (lf 16443662549) (lf 6272640672762163413028) (lf 16443662549) (lf 16443662549))) (node (node (lf 119307280490633) (lf 112159850332176) (lf 119307280490633) (lf 119307280490633)) (node (lf 3959857181) (lf 14228062292) (lf 3959857181) (lf 3959857181)) (node (lf 8120967257) (lf 1062965524495695952) (lf 8120967257) (lf 8120967257)) (lf 3318163))) (node (node (node (lf 13356032135) (lf 3359063) (lf 13356032135) (lf 13356032135)) (node (lf 7046750245) (lf 810734797835190300) (lf 7046750245) (lf 7046750245)) (node (lf 8486430125394151096454) (lf 954875279242330188) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990851) (lf 1098966279404814348) (lf 1990851) (lf 1990851))) (node (node (lf 17043571204103) (lf 878307490654584856) (lf 17043571204103) (lf 17043571204103)) (node (lf 3288702993) (lf 6641602572536254922782) (lf 3288702993) (lf 3288702993)) (node (lf 130306960629901) (lf 1004399483456716814) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906726093) (lf 1044925284241702948) (lf 15906726093) (lf 15906726093))) (node (node (lf 12013756563) (lf 954870335600754742) (lf 12013756563) (lf 12013756563)) (node (lf 855784546461073558) (lf 102266661453876) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1728707) (lf 1071979318001647654) (lf 1728707) (lf 1728707)) (node (lf 16577880247) (lf 9002812838871671652388) (lf 16577880247) (lf 16577880247))) (node (node (lf 12550660251) (lf 9371900831738748370960) (lf 12550660251) (lf 12550660251)) (node (lf 69823350956087) (lf 7600923348458071916596) (lf 69823350956087) (lf 69823350956087)) (node (lf 1007691) (lf 7674476113383164837896) (lf 1007691) (lf 1007691)) (lf 3522833)))) (node (node (node (node (lf 1597573) (lf 3260709) (lf 1597573) (lf 1597573)) (node (lf 8191210140627843104910) (lf 8264852997332330070040) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1581121) (lf 7600923349557583544374) (lf 1581121) (lf 1581121)) (node (lf 6510321749) (lf 7674584199774221926408) (lf 6510321749) (lf 6510321749))) (node (node (lf 900803498022609030) (lf 3309933) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 10994736873683535806474) (lf 13422362652) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 119310502109321) (lf 950357387037261832) (lf 119310502109321) (lf 119310502109321)) (node (lf 16443547813) (lf 8707655913298387664908) (lf 16443547813) (lf 16443547813))) (node (node (lf 26939175854093) (lf 10939727900) (lf 26939175854093) (lf 26939175854093)) (node (lf 100617462112403) (lf 7527109338470707314718) (lf 100617462112403) (lf 100617462112403)) (node (lf 8781650092566125297862) (lf 1098994317488193556) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449976881) (lf 855780696961564720) (lf 7449976881) (lf 7449976881))) (node (node (lf 954846693886673028) (lf 927853686511222860) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8120606745) (lf 112162668904506) (lf 8120606745) (lf 8120606745)) (node (lf 974937) (lf 1004410480854859824) (lf 974937) (lf 974937)) (node (lf 16846250171) (lf 7674728333653995716650) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 2483134469) (lf 3277117) (lf 2483134469) (lf 2483134469)) (node (lf 1008911880453030032) (lf 113259898847256) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1613893) (lf 7600977394952135344186) (lf 1613893) (lf 1613893)) (node (lf 1843423) (lf 7674647250169005228040) (lf 1843423) (lf 1843423))) (node (node (lf 7453250302387237781643) (lf 3424633) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3020251149) (lf 837769590141796380) (lf 3020251149) (lf 3020251149)) (node (lf 15772262603) (lf 116009215295500) (lf 15772262603) (lf 15772262603)) (node (lf 860233) (lf 8560027918612425900046) (lf 860233) (lf 860233))) (node (node (lf 88520417992841) (lf 13087752250) (lf 88520417992841) (lf 88520417992841)) (node (lf 3557187605) (lf 113261241024556) (lf 3557187605) (lf 3557187605)) (node (lf 53331750395977) (lf 134154579869812) (lf 53331750395977) (lf 53331750395977)) (node (lf 16443662515) (lf 936856485370658884) (lf 16443662515) (lf 16443662515))) (node (node (lf 10671546515) (lf 900799095143366672) (lf 10671546515) (lf 10671546515)) (node (lf 102816351084699) (lf 13422755912) (lf 102816351084699) (lf 102816351084699)) (node (lf 2023647) (lf 950367286265937982) (lf 2023647) (lf 2023647)) (node (lf 9408965512754617893054) (lf 8707800059272789360708) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1006706695) (lf 3391821) (lf 1006706695) (lf 1006706695)) (node (lf 1026915284114751620) (lf 837753101628162072) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8412670172895966150788) (lf 8265096213702441074752) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892581) (lf 6493920523659648335884) (lf 1892581) (lf 1892581))) (node (node (lf 95117487743109) (lf 107212047613968) (lf 95117487743109) (lf 95117487743109)) (node (lf 130303739125901) (lf 105561169854492) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344237589254090412032012) (lf 1062972117002059788) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846266603) (lf 6494019607249497178132) (lf 16846266603) (lf 16846266603))) (node (node (lf 6493974569610265067656) (lf 983107) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1098977826827436180) (lf 7600959372857044434988) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123709085556937) (lf 1071979317867429924) (lf 123709085556937) (lf 123709085556937)) (node (lf 16443547829) (lf 8707610890496253411364) (lf 16443547829) (lf 16443547829))) (node (node (lf 972865490711134356) (lf 139647641436176) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 4362444829) (lf 17046683768) (lf 4362444829) (lf 4362444829)) (node (lf 15101272277) (lf 1062977070374420584) (lf 15101272277) (lf 15101272277)) (lf 3178761))) (node (node (node (lf 13745036271621) (lf 3440987) (lf 13745036271621) (lf 13745036271621)) (node (lf 319497) (lf 918821190502694940) (lf 319497) (lf 319497)) (node (lf 57729796874309) (lf 1144030862041350228) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258181) (lf 7674584201973245181964) (lf 7047258181) (lf 7047258181))) (node (node (lf 9961593089371192508422) (lf 1144021517937393688) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 3288702993) (lf 100066161770526) (lf 3288702993) (lf 3288702993)) (node (lf 8707854107422429315212) (lf 1044957718626762766) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906480301) (lf 765703206855852070) (lf 15906480301) (lf 15906480301))) (node (node (lf 46731190509587) (lf 900827140340645946) (lf 46731190509587) (lf 46731190509587)) (node (lf 1107989974220062870) (lf 113261777895476) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 64327403610181) (lf 950357389318963242) (lf 64327403610181) (lf 64327403610181)) (node (lf 1144050111280365750) (lf 8707800041680603316260) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1946378261) (lf 10200776728) (lf 1946378261) (lf 1946378261)) (node (lf 69823216705567) (lf 9371810779537410097204) (lf 69823216705567) (lf 69823216705567)) (node (lf 1827037) (lf 6493893499862860808200) (lf 1827037) (lf 1827037)) (lf 3277077)))) (node (node (node (node (lf 1597575) (lf 3162411) (lf 1597575) (lf 1597575)) (node (lf 106113677910169) (lf 6641602569237720039448) (lf 106113677910169) (lf 106113677910169)) (node (lf 532529) (lf 9371846809433940754486) (lf 532529) (lf 532529)) (node (lf 6241820701) (lf 7674593206973476683784) (lf 6241820701) (lf 6241820701))) (node (node (lf 2885787659) (lf 3408241) (lf 2885787659) (lf 2885787659)) (node (lf 129205167038635) (lf 15033171996) (lf 129205167038635) (lf 129205167038635)) (node (lf 8560262142083443769540) (lf 950367282642059272) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040927463) (lf 7674728317161321299980) (lf 16040927463) (lf 16040927463))) (node (node (lf 44533509398543) (lf 878300893987373086) (lf 44533509398543) (lf 44533509398543)) (node (lf 133602810945683) (lf 7822284265248361283614) (lf 133602810945683) (lf 133602810945683)) (node (lf 8781650092016033906830) (lf 122606687879206) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7315726385) (lf 1062946279820984368) (lf 7315726385) (lf 7315726385))) (node (node (lf 954862087250813060) (lf 1144030864524427348) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 991257) (lf 12483231802) (lf 991257) (lf 991257)) (node (lf 581655) (lf 1062965522348212272) (lf 581655) (lf 581655)) (node (lf 2007261) (lf 8707908131370195288106) (lf 2007261) (lf 2007261)))) (node (node (node (lf 9463472261) (lf 3547567) (lf 9463472261) (lf 9463472261)) (node (lf 417827) (lf 139648178307096) (lf 417827) (lf 417827)) (node (lf 97926681115941660810297348) (lf 1144016568390189114) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1843297) (lf 8707745983091911983112) (lf 1843297) (lf 1843297))) (node (node (lf 24740957921293) (lf 3219847) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941055082509) (lf 1144014369366392860) (lf 26941055082509) (lf 26941055082509)) (node (lf 15772246155) (lf 950350790235832332) (lf 15772246155) (lf 15772246155)) (node (lf 128108541542600) (lf 738678309751390228) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 114909770817679) (lf 13087801408) (lf 114909770817679) (lf 114909770817679)) (node (lf 434197) (lf 139649520484396) (lf 434197) (lf 434197)) (node (lf 53331750395921) (lf 1004396186398179364) (lf 53331750395921) (lf 53331750395921)) (node (lf 2007157) (lf 1062963872007028816) (lf 2007157) (lf 2007157))) (node (node (lf 12282159239) (lf 1143993478645252112) (lf 12282159239) (lf 12282159239)) (node (lf 1126004372998078618) (lf 123158993305676) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 2023575) (lf 1071972722542493758) (lf 2023575) (lf 2023575)) (lf 17047486656))) (node (node (node (lf 9597689991) (lf 3457359) (lf 9597689991) (lf 9597689991)) (node (lf 127005875298439) (lf 864774699392434200) (lf 127005875298439) (lf 127005875298439)) (node (lf 4899528711) (lf 918844283200045128) (lf 4899528711) (lf 4899528711)) (node (lf 1876131) (lf 747685508469276684) (lf 1876131) (lf 1876131))) (node (node (lf 774698310208405636) (lf 837759150552727568) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130303739076749) (lf 109959216431132) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323595) (lf 950340894765252622) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040943819) (lf 8707800032884510294036) (lf 16040943819) (lf 16040943819))) (node (node (lf 7674638256168252850312) (lf 17047249022) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 3691405351) (lf 8265060173910305767468) (lf 3691405351) (lf 3691405351)) (node (lf 1008921229322191048) (lf 950357389050527782) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2023543) (lf 8707628904894762926116) (lf 2023543) (lf 2023543))) (node (node (lf 1269787) (lf 7084387473004291375120) (lf 1269787) (lf 1269787)) (node (lf 1423172670513905692) (lf 9371765743541136310324) (lf 1423172670513905692) (lf 1423172670513905692)) (node (lf 15101272217) (lf 1071986467847127148) (lf 15101272217) (lf 15101272217)) (lf 3260685))) (node (node (node (lf 4899086345) (lf 3408225) (lf 4899086345) (lf 4899086345)) (node (lf 3288637449) (lf 11543085084) (lf 3288637449) (lf 3288637449)) (node (lf 99135754527527676485877828) (lf 1004380791356112904) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315693605) (lf 8560036924712169029644) (lf 7315693605) (lf 7315693605))) (node (node (lf 113809185431687) (lf 548892) (lf 113809185431687) (lf 113809185431687)) (node (lf 4362477585) (lf 112160789856286) (lf 4362477585) (lf 4362477585)) (node (lf 100948774286038799349235726) (lf 950350790772703252) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8523735143) (lf 1062940782262845478) (lf 8523735143) (lf 8523735143))) (node (node (lf 46732801187861) (lf 1144021520219095098) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691421721) (lf 139650057355316) (lf 3691421721) (lf 3691421721)) (node (lf 102762974726248130400632900) (lf 950373881993625642) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8523833459) (lf 8560081975002093977638) (lf 8523833459) (lf 8523833459))) (node (node (lf 1302559) (lf 864774695634042904) (lf 1302559) (lf 1302559)) (node (lf 106115691405471) (lf 9371846808334429126708) (lf 106115691405471) (lf 106115691405471)) (node (lf 1810587) (lf 747685508200841224) (lf 1810587) (lf 1810587)) (lf 3375389))))) (node (node (node (node (node (lf 155653) (lf 3408159) (lf 155653) (lf 155653)) (node (lf 88521357615247) (lf 1008889885857382424) (lf 88521357615247) (lf 88521357615247)) (node (lf 140200551866551) (lf 7379535399074901999670) (lf 140200551866551) (lf 140200551866551)) (node (lf 2056403) (lf 1044923083607834632) (lf 2056403) (lf 2056403))) (node (node (lf 110511187370119) (lf 3539297) (lf 110511187370119) (lf 110511187370119)) (node (lf 401417) (lf 1008900880973791260) (lf 401417) (lf 401417)) (node (lf 110514274869385) (lf 1004392885984198664) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443580645) (lf 8560054939110678544396) (lf 16443580645) (lf 16443580645))) (node (node (lf 7600770206283894702214) (lf 107214597963804) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12886352016) (lf 139648580960286) (lf 12886352016) (lf 12886352016)) (node (lf 131405666967751) (lf 950363984912433172) (lf 131405666967751) (lf 131405666967751)) (node (lf 1144045712696983758) (lf 882798996190953514) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 117108257235091) (lf 1008911880586788928) (lf 117108257235091) (lf 117108257235091)) (node (lf 450585) (lf 113261912113206) (lf 450585) (lf 450585)) (node (lf 134704470204565) (lf 1071972721200316458) (lf 134704470204565) (lf 134704470204565)) (node (lf 2089211) (lf 7231916403891613597738) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1597587) (lf 3162419) (lf 1597587) (lf 1597587)) (node (lf 106113677861009) (lf 9371720692151699734552) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115624206496) (lf 1144014369366933558) (lf 106115624206496) (lf 106115624206496)) (node (lf 14832804045) (lf 7674611221371986198536) (lf 14832804045) (lf 14832804045))) (node (node (lf 11476770955) (lf 3195253) (lf 11476770955) (lf 11476770955)) (node (lf 8633913990596238000266) (lf 864790088797028380) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8560262142083443753096) (lf 1044951121154342920) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040911015) (lf 9002947933666353479692) (lf 16040911015) (lf 16040911015))) (node (node (lf 10035389090457605750796) (lf 12080144436) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 8929043885775664726162) (lf 918821193455861790) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 44535523155985) (lf 122608298491966) (lf 44535523155985) (lf 44535523155985)) (node (lf 1657385143260282928) (lf 1044932980823097394) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 2080563219) (lf 6715299469142098378768) (lf 2080563219) (lf 2080563219)) (node (lf 3959840811) (lf 116561118134336) (lf 3959840811) (lf 3959840811)) (node (lf 1777863) (lf 950363986925699122) (lf 1777863) (lf 1777863)) (node (lf 14093884496544902398014) (lf 8560172052492199690288) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 11074117765) (lf 3342661) (lf 11074117765) (lf 11074117765)) (node (lf 1351717) (lf 9371756720948718764056) (lf 1351717) (lf 1351717)) (node (lf 117111478853765) (lf 7822338327135587500096) (lf 117111478853765) (lf 117111478853765)) (node (lf 1585320401457315920) (lf 8707908112678497615880) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 80999653353768227677749252) (lf 3408255) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 59926403915789) (lf 954865381221548060) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551710733) (lf 950357387305697292) (lf 59928551710733) (lf 59928551710733)) (node (lf 8255283307) (lf 1044923084413141012) (lf 8255283307) (lf 8255283307))) (node (node (lf 97317584773261) (lf 14228676692) (lf 97317584773261) (lf 97317584773261)) (node (lf 99517816152213) (lf 810742498980167724) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510223377) (lf 950363985986175012) (lf 6510223377) (lf 6510223377)) (node (lf 112434528969722038816768052) (lf 1099005863165591656) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 84122774184073) (lf 100065222246416) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362559533) (lf 13825409102) (lf 4362559533) (lf 4362559533)) (node (lf 8120901717) (lf 1062965523690389572) (lf 8120901717) (lf 8120901717)) (lf 3252619))) (node (node (node (lf 11208351879) (lf 3424597) (lf 11208351879) (lf 11208351879)) (node (lf 3288653861) (lf 1143997876692516888) (lf 3288653861) (lf 3288653861)) (node (lf 15503843527) (lf 9371900862525073948744) (lf 15503843527) (lf 15503843527)) (node (lf 1990891) (lf 1044923083876270092) (lf 1990891) (lf 1990891))) (node (node (lf 918828891648401540) (lf 107212584484888) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1062946280693858444) (lf 1008922871206674460) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 130306155323533) (lf 950352989393338382) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941613) (lf 801730904363253796) (lf 1941613) (lf 1941613))) (node (node (lf 10134659219) (lf 878307492667850806) (lf 10134659219) (lf 10134659219)) (node (lf 135802505322675) (lf 9371900847131911159852) (lf 135802505322675) (lf 135802505322675)) (node (lf 696403) (lf 1044957720237375526) (lf 696403) (lf 696403)) (node (lf 8523800691) (lf 8707655926492527198244) (lf 8523800691) (lf 8523800691))) (node (node (lf 3959676955) (lf 8265006115321614434320) (lf 3959676955) (lf 3959676955)) (node (lf 35738356244511) (lf 837768494790950964) (lf 35738356244511) (lf 35738356244511)) (node (lf 761883) (lf 6124949611188743929864) (lf 761883) (lf 761883)) (lf 3375377)))) (node (node (node (node (lf 1138821) (lf 3522847) (lf 1138821) (lf 1138821)) (node (lf 105014032031887) (lf 86871619387416) (lf 105014032031887) (lf 105014032031887)) (node (lf 1144019871287689374) (lf 9371783759039157452854) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 2056347) (lf 6272631650169745866760) (lf 2056347) (lf 2056347))) (node (node (lf 684626317392527492) (lf 3342691) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1400875) (lf 12214255644) (lf 1400875) (lf 1400875)) (node (lf 128107132035269) (lf 1004396184519131144) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906676933) (lf 7231916387398939181068) (lf 15906676933) (lf 15906676933))) (node (node (lf 927828394254614662) (lf 109964249595932) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 92487031301390908245950482) (lf 819742001653530654) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 113813078204559) (lf 1044957719029415956) (lf 113813078204559) (lf 113813078204559)) (node (lf 139654017630414) (lf 1071950180540858410) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 117110136316053) (lf 918844288233209928) (lf 117110136316053) (lf 117110136316053)) (node (lf 8120705077) (lf 139650191573046) (lf 8120705077) (lf 8120705077)) (node (lf 9002984002601856041108) (lf 1004400585250062384) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17114816755) (lf 8781442906086034505770) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 1409359877) (lf 3391803) (lf 1409359877) (lf 1409359877)) (node (lf 1008894837821472912) (lf 105563317338136) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1614019) (lf 864793391090106426) (lf 1614019) (lf 1614019)) (node (lf 778319) (lf 7674638242969750470664) (lf 778319) (lf 778319))) (node (node (lf 13624270987) (lf 3252619) (lf 13624270987) (lf 13624270987)) (node (lf 26941055131661) (lf 1008905279020367900) (lf 26941055131661) (lf 26941055131661)) (node (lf 5167996939) (lf 1071979315988381704) (lf 5167996939) (lf 5167996939)) (node (lf 8121032807) (lf 936836692953399310) (lf 8121032807) (lf 8121032807))) (node (node (lf 88520417992845) (lf 12214362166) (lf 88520417992845) (lf 88520417992845)) (node (lf 434227) (lf 102266124582956) (lf 434227) (lf 434227)) (node (lf 6510223439) (lf 129756533358700) (lf 6510223439) (lf 6510223439)) (node (lf 8255348851) (lf 936853186835775550) (lf 8255348851) (lf 8255348851))) (node (node (lf 10671562903) (lf 810727101253779472) (lf 10671562903) (lf 10671562903)) (node (lf 138001528610995) (lf 113263120072776) (lf 138001528610995) (lf 138001528610995)) (node (lf 2023635) (lf 1044957721042681906) (lf 2023635) (lf 2023635)) (node (lf 17114816751) (lf 8707908134668730171440) (lf 17114816751) (lf 17114816751)))) (node (node (node (lf 13221798021) (lf 3457353) (lf 13221798021) (lf 13221798021)) (node (lf 125906229502117) (lf 9371765728147973521432) (lf 125906229502117) (lf 125906229502117)) (node (lf 7822338331541218279556) (lf 7822347334334842257472) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8302034753247350751392) (lf 720657313635139596) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 95117487743115) (lf 3539327) (lf 95117487743115) (lf 95117487743115)) (node (lf 130304007577771) (lf 927847081589604380) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928551661581) (lf 1044951121422778380) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449960491) (lf 6493992585651732906004) (lf 7449960491) (lf 7449960491))) (node (node (lf 114909770817673) (lf 15033983072) (lf 114909770817673) (lf 114909770817673)) (node (lf 99517749035156) (lf 8264979109117012951084) (lf 99517749035156) (lf 99517749035156)) (node (lf 123709085573321) (lf 1044957720103157796) (lf 123709085573321) (lf 123709085573321)) (node (lf 16443662517) (lf 6494001601647080685604) (lf 16443662517) (lf 16443662517))) (node (node (lf 119307817394313) (lf 116557896908816) (lf 119307817394313) (lf 119307817394313)) (node (lf 3959791645) (lf 139652204838996) (lf 3959791645) (lf 3959791645)) (node (lf 6510288921) (lf 1071972723750453328) (lf 6510288921) (lf 6510288921)) (lf 3326211))) (node (node (node (lf 7305658333200028598407) (lf 3424599) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 401447) (lf 819741997224149020) (lf 401447) (lf 401447)) (node (lf 1646665) (lf 1144026463994839116) (lf 1646665) (lf 1646665)) (node (lf 8929278100447367282850) (lf 6125057699778824273932) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 43431850270727) (lf 900827138058944536) (lf 43431850270727) (lf 43431850270727)) (node (lf 401453) (lf 774706005379743774) (lf 401453) (lf 401453)) (node (lf 8707854109071898132676) (lf 950357387439915022) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726061) (lf 1062939682751217700) (lf 15906726061) (lf 15906726061))) (node (node (lf 7748434236364146507923) (lf 1144021519950659638) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107989974220161190) (lf 105565196386356) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1990867) (lf 1098994318696153126) (lf 1990867) (lf 1990867)) (node (lf 17114783975) (lf 8560145024297365651492) (lf 17114783975) (lf 17114783975))) (node (node (lf 12550627475) (lf 1008885489422041104) (lf 12550627475) (lf 12550627475)) (node (lf 69823350956063) (lf 7822284277342989189172) (lf 69823350956063) (lf 69823350956063)) (node (lf 614427) (lf 8559919828922833928200) (lf 614427) (lf 614427)) (lf 3358995)))) (node (node (node (node (lf 1138823) (lf 3309861) (lf 1138823) (lf 1138823)) (node (lf 8191210140627843072142) (lf 711652312061558808) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 532543) (lf 7822284278442500816950) (lf 532543) (lf 532543)) (node (lf 6510321741) (lf 8560027915313891016712) (lf 6510321741) (lf 6510321741))) (node (node (lf 900803498022609028) (lf 3342701) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 90068884532266470469812234) (lf 13690830876) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 128106595131529) (lf 1004400582565707784) (lf 128106595131529) (lf 128106595131529)) (node (lf 15369543845) (lf 8781442889593360089100) (lf 15369543845) (lf 15369543845))) (node (node (lf 44531361898509) (lf 139651063988252) (lf 44531361898509) (lf 44531361898509)) (node (lf 133602945179827) (lf 837756400163045406) (lf 133602945179827) (lf 133602945179827)) (node (lf 8191291231262545068174) (lf 116009483894820) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449944145) (lf 882802294725836848) (lf 7449944145) (lf 7449944145))) (node (node (lf 954862087250813074) (lf 954875284275494988) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 532505) (lf 113262180548666) (lf 532505) (lf 532505)) (node (lf 729111) (lf 950373882396278832) (lf 729111) (lf 729111)) (node (lf 2056437) (lf 8560172049193664806954) (lf 2056437) (lf 2056437)))) (node (node (node (lf 4630618117) (lf 3309885) (lf 4630618117) (lf 4630618117)) (node (lf 303139) (lf 116558433779736) (lf 303139) (lf 303139)) (node (lf 46734412161093) (lf 918836586618650682) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827023) (lf 7674701293364533772296) (lf 1827023) (lf 1827023))) (node (node (lf 1155085) (lf 3449251) (lf 1155085) (lf 1155085)) (node (lf 7315234859) (lf 864791188308672540) (lf 7315234859) (lf 7315234859)) (node (lf 13758980235) (lf 122606285062156) (lf 13758980235) (lf 13758980235)) (node (lf 8121032777) (lf 7674638246268285353998) (lf 8121032777) (lf 8121032777))) (node (node (lf 97316511015049) (lf 12885426211) (lf 97316511015049) (lf 97316511015049)) (node (lf 7852171315) (lf 116559775957036) (lf 7852171315) (lf 7852171315)) (node (lf 5436448841) (lf 950350791846445092) (lf 5436448841) (lf 5436448841)) (node (lf 16577880243) (lf 1044942876427747396) (lf 16577880243) (lf 16577880243))) (node (node (lf 12282159251) (lf 918813493921284112) (lf 12282159251) (lf 12282159251)) (node (lf 138001260109995) (lf 139651399532616) (lf 138001260109995) (lf 138001260109995)) (node (lf 1826967) (lf 1044951124778221630) (lf 1826967) (lf 1826967)) (node (lf 2089185) (lf 8781695128555888640080) (lf 2089185) (lf 2089185)))) (node (node (node (lf 1543626759) (lf 3457357) (lf 1543626759) (lf 1543626759)) (node (lf 1026919682161262724) (lf 9371783742546483036184) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1630279) (lf 9371900858127027437632) (lf 1630279) (lf 1630279)) (node (lf 1925349) (lf 7674512144379207122956) (lf 1925349) (lf 1925349))) (node (node (lf 112709673787525) (lf 13087408144) (lf 112709673787525) (lf 112709673787525)) (node (lf 97318390243469) (lf 918844280247222300) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827885064449117683724) (lf 1071972719187050508) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906726091) (lf 8707655917696434176020) (lf 15906726091) (lf 15906726091))) (node (node (lf 7674566190327676371080) (lf 1597560) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 134152566636692) (lf 8265042159511796252716) (lf 134152566636692) (lf 134152566636692)) (node (lf 114912724066449) (lf 950352991003951142) (lf 114912724066449) (lf 114912724066449)) (node (lf 16443416757) (lf 6494019616045590200356) (lf 16443416757) (lf 16443416757))) (node (node (lf 972861642219094152) (lf 6862999522521609830416) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 3557138461) (lf 7084369478396991160372) (lf 3557138461) (lf 3557138461)) (node (lf 14564368585) (lf 1071984262045827155) (lf 14564368585) (lf 14564368585)) (lf 3211529))) (node (node (node (lf 4899020805) (lf 3490139) (lf 4899020805) (lf 4899020805)) (node (lf 860199) (lf 927828389891653660) (lf 860199) (lf 860199)) (node (lf 44535120437257) (lf 116010288668720) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047258149) (lf 8560027917512914272268) (lf 7047258149) (lf 7047258149))) (node (node (lf 87420906365067) (lf 94568939094044) (lf 87420906365067) (lf 87420906365067)) (node (lf 4362477585) (lf 102265185058846) (lf 4362477585) (lf 4362477585)) (node (lf 8707854109071898083468) (lf 1071979316391034894) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1067481769849749676) (lf 792724804620124198) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 46731190542357) (lf 918841538850160698) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653868811560468630) (lf 116560312827956) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48933972254741) (lf 950363986388828202) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121131113) (lf 8707908128071660404772) (lf 8121131113) (lf 8121131113))) (node (node (lf 1946329101) (lf 810731499300290584) (lf 1946329101) (lf 1946329101)) (node (lf 69823216672799) (lf 7600959377255090946100) (lf 69823216672799) (lf 69823216672799)) (node (lf 1810643) (lf 7674485120582419595272) (lf 1810643) (lf 1810643)) (lf 3293461)))) (node (node (node (node (lf 1204363) (lf 3244331) (lf 1204363) (lf 1204363)) (node (lf 123705863954585) (lf 6862963498122637312024) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115691323553) (lf 8265060179407863906358) (lf 106115691323553) (lf 106115691323553)) (node (lf 6241755165) (lf 8560036922513145774088) (lf 6241755165) (lf 6241755165))) (node (node (lf 5033271307) (lf 3457393) (lf 5033271307) (lf 5033271307)) (node (lf 129204227498123) (lf 983068) (lf 129204227498123) (lf 129204227498123)) (node (lf 7969930299079227113608) (lf 936823494854443016) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577798375) (lf 8707745985290935238668) (lf 16577798375) (lf 16577798375))) (node (node (lf 26939175837705) (lf 94566053412899) (lf 26939175837705) (lf 26939175837705)) (node (lf 102816619585683) (lf 7527172388865490616350) (lf 102816619585683) (lf 102816619585683)) (node (lf 1712209) (lf 116009886548010) (lf 1712209) (lf 1712209)) (node (lf 7315529777) (lf 1071953479075741744) (lf 7315529777) (lf 7315529777))) (node (node (lf 1237015) (lf 1144030866671910996) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 139650460008506) (lf 1531963) (lf 1531963)) (node (lf 974871) (lf 1062972119417978928) (lf 974871) (lf 974871)) (node (lf 1941725) (lf 9003074050948594499626) (lf 1941725) (lf 1941725)))) (node (node (node (lf 10000343173) (lf 3178821) (lf 10000343173) (lf 10000343173)) (node (lf 1351843) (lf 6862999526919656341528) (lf 1351843) (lf 1351843)) (node (lf 97926681115943859833552900) (lf 7527172407557188288576) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 12986944728738600517712) (lf 8560226073697495678984) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 42333143965709) (lf 3244411) (lf 42333143965709) (lf 42333143965709)) (node (lf 3288702989) (lf 864793387331960860) (lf 3288702989) (lf 3288702989)) (node (lf 8634004080183119200394) (lf 950352989259120652) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15638249672) (lf 765699907515662356) (lf 15638249672) (lf 15638249672))) (node (node (lf 114910844559503) (lf 13423108168) (lf 114910844559503) (lf 114910844559503)) (node (lf 958517) (lf 6862999537914772619308) (lf 958517) (lf 958517)) (node (lf 5436448785) (lf 950356289404665892) (lf 5436448785) (lf 5436448785)) (node (lf 66528306159701) (lf 1071971071261786192) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1253401) (lf 86871082516496) (lf 1253401) (lf 1253401)) (node (lf 1126004372998013082) (lf 13691191372) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9076798002143725928598) (lf 1071979319612260414) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3162371))) (node (node (node (lf 10134560903) (lf 3490127) (lf 10134560903) (lf 10134560903)) (node (lf 100066766635142) (lf 7600959361861928157208) (lf 100066766635142) (lf 100066766635142)) (node (lf 98531217785703672605851654) (lf 7822347338732888768584) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925351) (lf 765699906978791436) (lf 1925351) (lf 1925351))) (node (node (lf 918813498284261508) (lf 878304191582781456) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 792728653582860428) (lf 927853678659469340) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 130305886871749) (lf 116009215311886) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943787) (lf 8781587009179482718228) (lf 16040943787) (lf 16040943787))) (node (node (lf 7674638256168252833928) (lf 878307492533633076) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7986405427) (lf 918828890037256236) (lf 7986405427) (lf 7986405427)) (node (lf 1008921229322190992) (lf 1004407181648838694) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8121147507) (lf 8781415881189735350308) (lf 8121147507) (lf 8121147507))) (node (node (lf 2080612379) (lf 837748703581650960) (lf 2080612379) (lf 2080612379)) (node (lf 1423169371576303644) (lf 7084387492795500675124) (lf 1423169371576303644) (lf 1423169371576303644)) (node (lf 14564270233) (lf 1071986468652433516) (lf 14564270233) (lf 14564270233)) (lf 3293453))) (node (node (node (lf 4899151881) (lf 3440993) (lf 4899151881) (lf 4899151881)) (node (lf 7046832165) (lf 810742494416699420) (lf 7046832165) (lf 7046832165)) (node (lf 99135754527527676485877768) (lf 950340894362599432) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7852564549) (lf 6494019602851450667020) (lf 7852564549) (lf 7852564549))) (node (node (lf 113810124972175) (lf 1597468) (lf 113810124972175) (lf 113810124972175)) (node (lf 106114751766673) (lf 113260301500446) (lf 106114751766673) (lf 106114751766673)) (node (lf 100949364644900102929465358) (lf 950352989795991572) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449927759) (lf 1071947981517602854) (lf 7449927759) (lf 7449927759))) (node (node (lf 83417800140907063963435012) (lf 900827140743299136) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8120623157) (lf 102266795671606) (lf 8120623157) (lf 8120623157)) (node (lf 102762089264516544363790356) (lf 1044951123436044330) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8523833451) (lf 8707655927592038826022) (lf 8523833451) (lf 8523833451))) (node (node (lf 10551960965571011592206) (lf 900803493189877784) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 140200686117051) (lf 8265069185507607035956) (lf 140200686117051) (lf 140200686117051)) (node (lf 1827019) (lf 765699906710355976) (lf 1827019) (lf 1827019)) (lf 3391773))))) (node (node (node (node (node (lf 155659) (lf 3440927) (lf 155659) (lf 155659)) (node (lf 105014166282395) (lf 83570937004056) (lf 105014166282395) (lf 105014166282395)) (node (lf 140200551866527) (lf 7527109351664846848054) (lf 140200551866527) (lf 140200551866527)) (node (lf 1728667) (lf 1062937482117349384) (lf 1728667) (lf 1728667))) (node (node (lf 84122371432581) (lf 3228003) (lf 84122371432581) (lf 84122371432581)) (node (lf 860209) (lf 94566053412892) (lf 860209) (lf 860209)) (node (lf 114912455614601) (lf 950350789967396872) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638241477) (lf 8707628891700623392780) (lf 15638241477) (lf 15638241477))) (node (node (lf 927820697673220230) (lf 107214866432028) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1466419) (lf 810734802398773278) (lf 1466419) (lf 1466419)) (node (lf 114912858267791) (lf 950367283447365652) (lf 114912858267791) (lf 114912858267791)) (node (lf 139654017663206) (lf 936842191719497770) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 117110136283283) (lf 1008913531800387648) (lf 117110136283283) (lf 117110136283283)) (node (lf 991287) (lf 116560447045686) (lf 991287) (lf 991287)) (node (lf 9003002018649834406084) (lf 1071979318270083114) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056435) (lf 7674638261661448142890) (lf 2056435) (lf 2056435)))) (node (node (node (lf 7158066364012550996100) (lf 3227955) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 123705863905425) (lf 98966247473176) (lf 123705863905425) (lf 123705863905425)) (node (lf 565315) (lf 7527136375461634375738) (lf 565315) (lf 565315)) (node (lf 1810645) (lf 8560054936911655288840) (lf 1810645) (lf 1810645))) (node (node (lf 13624254603) (lf 3228021) (lf 13624254603) (lf 13624254603)) (node (lf 1053944578863022218) (lf 900818886352863260) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1663051) (lf 1044957718224109576) (lf 1663051) (lf 1663051)) (node (lf 16577781927) (lf 8707908114877520871436) (lf 16577781927) (lf 16577781927))) (node (node (lf 10035389090457605750792) (lf 13087703092) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 8929061900174174208146) (lf 1144001175227400222) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 53331750412361) (lf 116011631378500) (lf 53331750412361) (lf 53331750412361)) (node (lf 1657385142991847472) (lf 1062947379332612146) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 2080563207) (lf 711647907975233552) (lf 2080563207) (lf 2080563207)) (node (lf 94905178124557991190806554) (lf 123158187999296) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 2023641) (lf 950367285460631602) (lf 2023641) (lf 2023641)) (node (lf 14093884496544365527102) (lf 8707746005082144538672) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 13221601413) (lf 3211591) (lf 13221601413) (lf 13221601413)) (node (lf 3557138469) (lf 6863008534118911098904) (lf 3557138469) (lf 3557138469)) (node (lf 125908377247941) (lf 8265060184905422045248) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101305041) (lf 720654015100207116) (lf 15101305041) (lf 15101305041))) (node (node (lf 81000833945388945089052676) (lf 3441023) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7315234829) (lf 1008908577555300380) (lf 7315234829) (lf 7315234829)) (node (lf 59928820162629) (lf 950363984375562252) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315742795) (lf 1062937482922655764) (lf 7315742795) (lf 7315742795))) (node (node (lf 114909770817677) (lf 15033172003) (lf 114909770817677) (lf 114909770817677)) (node (lf 134702322573477) (lf 9371756731943835041836) (lf 134702322573477) (lf 134702322573477)) (node (lf 114912858317001) (lf 1004407181514620964) (lf 114912858317001) (lf 114912858317001)) (node (lf 13724904574675183108148) (lf 1071986464424575084) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 88520954929289) (lf 102264245534736) (lf 88520954929289) (lf 88520954929289)) (node (lf 4362559517) (lf 139651802185806) (lf 4362559517) (lf 4362559517)) (node (lf 5973385241) (lf 1044951125986181200) (lf 5973385241) (lf 5973385241)) (lf 3285391))) (node (node (node (lf 13355835527) (lf 3473749) (lf 13355835527) (lf 13355835527)) (node (lf 319525) (lf 774706000279355420) (lf 319525) (lf 319525)) (node (lf 13893165191) (lf 1008916275747618888) (lf 13893165191) (lf 13893165191)) (node (lf 1925315) (lf 1062937482385784844) (lf 1925315) (lf 1925315))) (node (node (lf 1171471) (lf 13087473688) (lf 1171471) (lf 1171471)) (node (lf 1450033) (lf 139646433427484) (lf 1450033) (lf 1450033)) (node (lf 130306960629957) (lf 1004396184921784334) (lf 130306960629957) (lf 130306960629957)) (node (lf 7315497005) (lf 882795697656070180) (lf 7315497005) (lf 7315497005))) (node (node (lf 10403094675) (lf 900827140072210486) (lf 10403094675) (lf 10403094675)) (node (lf 100617327796375) (lf 1144008871808794668) (lf 100617327796375) (lf 100617327796375)) (node (lf 679955) (lf 1062965521677123622) (lf 679955) (lf 679955)) (node (lf 8523800631) (lf 8781442902787499622436) (lf 8523800631) (lf 8523800631))) (node (node (lf 10671579283) (lf 900799098364952592) (lf 10671579283) (lf 10671579283)) (node (lf 69823350956091) (lf 7379562419573154644020) (lf 69823350956091) (lf 69823350956091)) (node (lf 680011) (lf 6272523563778688778248) (lf 680011) (lf 680011)) (lf 3440913)))) (node (node (node (node (lf 1204357) (lf 3178789) (lf 1204357) (lf 1204357)) (node (lf 8191075032088930599054) (lf 6862900447727854010392) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1144019871287656606) (lf 7379562420672666271798) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 9224371956932425629850) (lf 6493992579054663139336) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 900799099506311300) (lf 3178861) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 10994520700901422022666) (lf 12482723868) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 114912455598217) (lf 950356287525617672) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906676901) (lf 7674638245168773726220) (lf 15906676901) (lf 15906676901))) (node (node (lf 1187857) (lf 112163272884252) (lf 1187857) (lf 1187857)) (node (lf 92487031319405306755432466) (lf 9371765731446508404766) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 131405532717199) (lf 1062965520469164052) (lf 131405532717199) (lf 131405532717199)) (node (lf 7449976937) (lf 1098971778305130538) (lf 7449976937) (lf 7449976937))) (node (node (lf 117110136283269) (lf 927851487487967304) (lf 117110136283269) (lf 117110136283269)) (node (lf 434201) (lf 105565599039546) (lf 434201) (lf 434201)) (node (lf 9003002017000365523092) (lf 1004407182319927344) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114816699) (lf 9002803834970951778346) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 4630585349) (lf 3178813) (lf 4630585349) (lf 4630585349)) (node (lf 1008911880453079192) (lf 109961363914776) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1630403) (lf 7600959380553625829434) (lf 1630403) (lf 1630403)) (node (lf 1040479) (lf 8560081958509419560968) (lf 1040479) (lf 1040479))) (node (node (lf 11476885643) (lf 3375481) (lf 11476885643) (lf 11476885643)) (node (lf 59926672416811) (lf 98964099989532) (lf 59926672416811) (lf 59926672416811)) (node (lf 99740291179273090748661770) (lf 1004380791624548364) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121032777) (lf 1044923084010487822) (lf 8121032777) (lf 8121032777))) (node (node (lf 97316511015053) (lf 13087719478) (lf 97316511015053) (lf 97316511015053)) (node (lf 3557187605) (lf 105564659515436) (lf 3557187605) (lf 3557187605)) (node (lf 53331750412305) (lf 129757338665068) (lf 53331750412305) (lf 53331750412305)) (node (lf 7852679219) (lf 1044939577892864062) (lf 7852679219) (lf 7852679219))) (node (node (lf 10268893319) (lf 837748699420655632) (lf 10268893319) (lf 10268893319)) (node (lf 105015911211163) (lf 116561655005256) (lf 105015911211163) (lf 105015911211163)) (node (lf 1728663) (lf 1062965522482430002) (lf 1728663) (lf 1728663)) (node (lf 17114783935) (lf 9003074054247129382960) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 7231862348606289805445) (lf 3342667) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 810742502000967812) (lf 7084387477402337886232) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8412634141899923931268) (lf 8265069192104676802624) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 942187) (lf 6051198665889813790732) (lf 942187) (lf 942187))) (node (node (lf 112709673787531) (lf 878285499884830736) (lf 112709673787531) (lf 112709673787531)) (node (lf 95119232770189) (lf 954868679756480540) (lf 95119232770189) (lf 95119232770189)) (node (lf 59929625468941) (lf 1044957718492545036) (lf 59929625468941) (lf 59929625468941)) (node (lf 7181262891) (lf 6567779561946705330196) (lf 7181262891) (lf 7181262891))) (node (node (lf 114910844559497) (lf 983075) (lf 114910844559497) (lf 114910844559497)) (node (lf 134152566751396) (lf 837764096744439852) (lf 134152566751396) (lf 134152566751396)) (node (lf 114912858284177) (lf 1062965521542905892) (lf 114912858284177) (lf 114912858284177)) (node (lf 134706483601589) (lf 7674593222366639472676) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 720660063086346376) (lf 123154966773776) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 4362510381) (lf 15033368672) (lf 4362510381) (lf 4362510381)) (node (lf 8120901705) (lf 1098994321514725456) (lf 8120901705) (lf 8120901705)) (lf 3350935))) (node (node (node (lf 1122313) (lf 3359067) (lf 1122313) (lf 1122313)) (node (lf 3288653833) (lf 837756396002066460) (lf 3288653833) (lf 3288653833)) (node (lf 44535120453701) (lf 8265096221399022469198) (lf 44535120453701) (lf 44535120453701)) (node (lf 1876069) (lf 6272631652368769122316) (lf 1876069) (lf 1876069))) (node (node (lf 43432789811215) (lf 918841536568459288) (lf 43432789811215) (lf 43432789811215)) (node (lf 35737416605713) (lf 9371720695450234617886) (lf 35737416605713) (lf 35737416605713)) (node (lf 8117504253868195217548) (lf 1004407180038225934) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906676941) (lf 1071946882005975076) (lf 15906676941) (lf 15906676941))) (node (node (lf 1220629) (lf 864793393975787578) (lf 1220629) (lf 1220629)) (node (lf 1107989974220161174) (lf 109963242962996) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1728659) (lf 950356289807319082) (lf 1728659) (lf 1728659)) (node (lf 17114783927) (lf 8707745998485074772004) (lf 17114783927) (lf 17114783927))) (node (node (lf 12550627467) (lf 711652306021744664) (lf 12550627467) (lf 12550627467)) (node (lf 34638576148511) (lf 8265006135112823734324) (lf 34638576148511) (lf 34638576148511)) (node (lf 1007643) (lf 8707493781512778776584) (lf 1007643) (lf 1007643)) (lf 3178773)))) (node (node (node (node (lf 1204359) (lf 3326245) (lf 1204359) (lf 1204359)) (node (lf 8191210140077751713934) (lf 9371657641756916432920) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592305) (lf 864791192066850870) (lf 4362592305) (lf 4362592305)) (node (lf 6510321693) (lf 8707601867903835865096) (lf 6510321693) (lf 6510321693))) (node (node (lf 1138699) (lf 3285391) (lf 1138699) (lf 1138699)) (node (lf 10994736881380117200906) (lf 13825064988) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 128107132035209) (lf 950363984107126792) (lf 128107132035209) (lf 128107132035209)) (node (lf 1892455) (lf 9002803818478277361676) (lf 1892455) (lf 1892455))) (node (node (lf 26939175854089) (lf 13087522846) (lf 26939175854089) (lf 26939175854089)) (node (lf 102816485367955) (lf 7379562407478526738462) (lf 102816485367955) (lf 102816485367955)) (node (lf 8781650092566125297806) (lf 122606553661476) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449944113) (lf 936845490254381104) (lf 7449944113) (lf 7449944113))) (node (node (lf 7822230218758660702340) (lf 1144026463994478627) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 991297) (lf 116560715481146) (lf 991297) (lf 991297)) (node (lf 679959) (lf 1044951123838697520) (lf 679959) (lf 679959)) (node (lf 2056429) (lf 8560226092389193351210) (lf 2056429) (lf 2056429)))) (node (node (node (lf 4630683653) (lf 3244351) (lf 4630683653) (lf 4630683653)) (node (lf 319523) (lf 123155503644696) (lf 319523) (lf 319523)) (node (lf 55531042086981) (lf 8265069188806141919290) (lf 55531042086981) (lf 55531042086981)) (node (lf 2089183) (lf 8560145008904202862600) (lf 2089183) (lf 2089183))) (node (node (lf 42333143932939) (lf 3506553) (lf 42333143932939) (lf 42333143932939)) (node (lf 59926403964941) (lf 954863182198259740) (lf 59926403964941) (lf 59926403964941)) (node (lf 15772278987) (lf 950349690724188172) (lf 15772278987) (lf 15772278987)) (node (lf 128108541542600) (lf 8707655914397899292686) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 114908697059465) (lf 12886237248) (lf 114908697059465) (lf 114908697059465)) (node (lf 64324987412501) (lf 123156845821996) (lf 64324987412501) (lf 64324987412501)) (node (lf 44535388905489) (lf 1004393987374891044) (lf 44535388905489) (lf 44535388905489)) (node (lf 16846315699) (lf 1062957274937262148) (lf 16846315699) (lf 16846315699))) (node (node (lf 10671546503) (lf 927820693310242832) (lf 10671546503) (lf 10671546503)) (node (lf 855786745484361882) (lf 113263388508236) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 2023623) (lf 1044957721847988286) (lf 2023623) (lf 2023623)) (node (lf 2089153) (lf 9003056057440805912656) (lf 2089153) (lf 2089153)))) (node (node (node (lf 2617368583) (lf 3359055) (lf 2617368583) (lf 2617368583)) (node (lf 8412526040113556504708) (lf 7527136356769936703512) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5302198343) (lf 7600977402648716738632) (lf 5302198343) (lf 5302198343)) (node (lf 1990885) (lf 8707529812508821061644) (lf 1990885) (lf 1990885))) (node (node (lf 112711552868493) (lf 810737552788455440) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304007577765) (lf 927851479636181020) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114947084) (lf 1071979316256817164) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726059) (lf 9002812830075578630164) (lf 15906726059) (lf 15906726059))) (node (node (lf 7674638247921714299016) (lf 17046683683) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1499191) (lf 900814491527741484) (lf 1499191) (lf 1499191)) (node (lf 123709085556881) (lf 950356289538883622) (lf 123709085556881) (lf 123709085556881)) (node (lf 134705544077493) (lf 7674611236765148987428) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 972865490711134344) (lf 7084369458605781860368) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 11658630516849915559964) (lf 8264961099116549947444) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 14564368537) (lf 1071984268823871592) (lf 14564368537) (lf 14564368537)) (lf 3178765))) (node (node (node (lf 1677860873) (lf 3318163) (lf 1677860873) (lf 1677860873)) (node (lf 7046750217) (lf 954849988058529820) (lf 7046750217) (lf 7046750217)) (node (lf 57729259970569) (lf 950336496316022792) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852630117) (lf 8707601870102859120652) (lf 7852630117) (lf 7852630117))) (node (node (lf 113809185431691) (lf 94562496643100) (lf 113809185431691) (lf 113809185431691)) (node (lf 532529) (lf 105563719991326) (lf 532529) (lf 532529)) (node (lf 61028331806735) (lf 116009215361044) (lf 61028331806735) (lf 61028331806735)) (node (lf 1957999) (lf 936839992696242214) (lf 1957999) (lf 1957999))) (node (node (lf 46732801155093) (lf 954870335869190202) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362526773) (lf 123157382692916) (lf 4362526773) (lf 4362526773)) (node (lf 51132995510293) (lf 1004407181917274154) (lf 51132995510293) (lf 51132995510293)) (node (lf 13872496543863466164312) (lf 8781695104366632828964) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 6241361933) (lf 819738698689249304) (lf 6241361933) (lf 6241361933)) (node (lf 11732417495893935570974) (lf 8265042163909842763828) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1810635) (lf 7674512142180183867400) (lf 1810635) (lf 1810635)) (lf 3408153)))) (node (node (node (node (lf 1335435) (lf 3260715) (lf 1335435) (lf 1335435)) (node (lf 106113677910161) (lf 7822194189957278826520) (lf 106113677910161) (lf 106113677910161)) (node (lf 12953575601) (lf 9371864823832450269238) (lf 12953575601) (lf 12953575601)) (node (lf 15101305045) (lf 8707610875103090622472) (lf 15101305045) (lf 15101305045))) (node (node (lf 2885804043) (lf 3482023) (lf 2885804043) (lf 2885804043)) (node (lf 837764100167843978) (lf 17046683676) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8560226109437932765320) (lf 950373879711924232) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257863) (lf 8560226075896518934540) (lf 15638257863) (lf 15638257863))) (node (node (lf 44531361882121) (lf 1144008871808172067) (lf 44531361882121) (lf 44531361882121)) (node (lf 133603213631667) (lf 7600959365160463040542) (lf 133603213631667) (lf 133603213631667)) (node (lf 44535523156041) (lf 116010289201200) (lf 44535523156041) (lf 44535523156041)) (node (lf 7047094321) (lf 1098975076840013872) (lf 7047094321) (lf 7047094321))) (node (node (lf 1677910035) (lf 1144037463741677664) (lf 1677910035) (lf 1677910035)) (node (lf 4228341811) (lf 109964048269376) (lf 4228341811) (lf 4228341811)) (node (lf 103367511432038938879508502) (lf 1071972721602969648) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 137455329968348) (lf 8707664940288851722288) (lf 137455329968348) (lf 137455329968348)))) (node (node (node (lf 11074084997) (lf 3227973) (lf 11074084997) (lf 11074084997)) (node (lf 1368227) (lf 7084360455804573614104) (lf 1368227) (lf 1368227)) (node (lf 117111747322053) (lf 7600959383852160712768) (lf 117111747322053) (lf 117111747322053)) (node (lf 12986944728738600517712) (lf 8707800026287440527368) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 42334217707533) (lf 3416479) (lf 42334217707533) (lf 42334217707533)) (node (lf 7315267629) (lf 900822184887795740) (lf 7315267629) (lf 7315267629)) (node (lf 1679437) (lf 1004396184787566604) (lf 1679437) (lf 1679437)) (node (lf 15638233288) (lf 792721505279934484) (lf 15638233288) (lf 15638233288))) (node (node (lf 88520417976457) (lf 13423370312) (lf 88520417976457) (lf 88520417976457)) (node (lf 3557072917) (lf 7527082324569524437036) (lf 3557072917) (lf 3557072917)) (node (lf 6510223433) (lf 1004399484933111844) (lf 6510223433) (lf 6510223433)) (node (lf 66528306045013) (lf 1098992669026058320) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1677893641) (lf 9371657637358869921808) (lf 1677893641) (lf 1677893641)) (node (lf 1126002723126591642) (lf 139651667968076) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1777753) (lf 1098994320306765886) (lf 1777753) (lf 1777753)) (lf 3187075))) (node (node (node (lf 11208302727) (lf 3539279) (lf 11208302727) (lf 11208302727)) (node (lf 126456052375714) (lf 918817894920978456) (lf 126456052375714) (lf 126456052375714)) (node (lf 13893181639) (lf 8265069196502723313736) (lf 13893181639) (lf 13893181639)) (node (lf 1990887) (lf 792721504743063564) (lf 1990887) (lf 1990887))) (node (node (lf 7527046280383705464964) (lf 878307490117713936) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1062946280693907620) (lf 954875276826345500) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 130305886871693) (lf 122606285078542) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846250155) (lf 747687708834709540) (lf 16846250155) (lf 16846250155))) (node (node (lf 1204243) (lf 900827139937992756) (lf 1204243) (lf 1204243)) (node (lf 4228309031) (lf 8265069181109560524844) (lf 4228309031) (lf 4228309031)) (node (lf 1008921229322158224) (lf 950367284655325222) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8523817079) (lf 7231916400593078714404) (lf 8523817079) (lf 8523817079))) (node (node (lf 1946378259) (lf 7379562399781945344016) (lf 1946378259) (lf 1946378259)) (node (lf 1423172670111186972) (lf 7379535397975390371892) (lf 1423172670111186972) (lf 1423172670111186972)) (node (lf 1008925627771322520) (lf 5239505895649074839560) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3326221))) (node (node (node (lf 79791760533807327459983364) (lf 3473761) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 303113) (lf 837764092583575580) (lf 303113) (lf 303113)) (node (lf 99135754527527676485861384) (lf 116009215262728) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7852564517) (lf 7010528436916257636364) (lf 7852564517) (lf 7852564517))) (node (node (lf 113810124955787) (lf 107214463729692) (lf 113810124955787) (lf 113810124955787)) (node (lf 105564995944592) (lf 116558836432926) (lf 105564995944592) (lf 105564995944592)) (node (lf 100949364644900102929432590) (lf 950356288330924052) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8523735119) (lf 792727003643379754) (lf 8523735119) (lf 8523735119))) (node (node (lf 83418980840616371454885892) (lf 918841539252813888) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 532535) (lf 105565330604086) (lf 532535) (lf 532535)) (node (lf 102762974726248130400632852) (lf 1044957720505810986) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8523833403) (lf 8560226090190170095654) (lf 8523833403) (lf 8523833403))) (node (node (lf 10551960982613777399830) (lf 918817891967795224) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115691372703) (lf 954862085102796852) (lf 106115691372703) (lf 106115691372703)) (node (lf 2056415) (lf 792721504474628104) (lf 2056415) (lf 2056415)) (lf 3440925))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473695) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88521357582479) (lf 1143997876691763224) (lf 88521357582479) (lf 88521357582479)) (node (lf 140200551833759) (lf 7822257256844736544822) (lf 140200551833759) (lf 140200551833759)) (node (lf 2056395) (lf 1071944681372106760) (lf 2056395) (lf 2056395))) (node (node (lf 110511187370117) (lf 3260771) (lf 110511187370117) (lf 110511187370117)) (node (lf 7046832137) (lf 1144008871808172060) (lf 7046832137) (lf 7046832137)) (node (lf 128106595147913) (lf 1004393985495842824) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241445) (lf 9002776796880513089548) (lf 15638241445) (lf 15638241445))) (node (node (lf 927828394321764490) (lf 105564055535644) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 92484965266054652776169490) (lf 9371756724247253647390) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 131405666967695) (lf 950373880517230612) (lf 131405666967695) (lf 131405666967695)) (node (lf 131407344877774) (lf 1044928582776586282) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 99516071190661) (lf 105564055994432) (lf 99516071190661) (lf 99516071190661)) (node (lf 8120623129) (lf 123157516910646) (lf 8120623129) (lf 8120623129)) (node (lf 8117540287063797563540) (lf 1098994318964588586) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2056427) (lf 8560081977201117233194) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1089541) (lf 3277107) (lf 1089541) (lf 1089541)) (node (lf 123708011454617) (lf 100065759117336) (lf 123708011454617) (lf 123708011454617)) (node (lf 581699) (lf 7600923351756606799930) (lf 581699) (lf 581699)) (node (lf 1810637) (lf 8707628889501600137224) (lf 1810637) (lf 1810637))) (node (node (lf 10403045515) (lf 3277173) (lf 10403045515) (lf 10403045515)) (node (lf 1417261) (lf 918833285130780700) (lf 1417261) (lf 1417261)) (node (lf 5302231115) (lf 1062965519663857672) (lf 5302231115) (lf 5302231115)) (node (lf 15503777959) (lf 9003074034455920082956) (lf 15503777959) (lf 15503777959))) (node (node (lf 10035389090457605734408) (lf 12214255651) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 8929061901273685835922) (lf 98967589650476) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5436465225) (lf 127557510103144) (lf 5436465225) (lf 5436465225)) (node (lf 1657384043480219696) (lf 1071954578587369522) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 3691241495) (lf 774698303697944592) (lf 3691241495) (lf 3691241495)) (node (lf 105015911276715) (lf 12885884992) (lf 105015911276715) (lf 105015911276715)) (node (lf 1777815) (lf 950373882530496562) (lf 1777815) (lf 1777815)) (node (lf 14093884494345342271550) (lf 8560226095687728234544) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 11074183301) (lf 3408201) (lf 11074183301) (lf 11074183301)) (node (lf 88255274414894044026257412) (lf 7084369463003828371480) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 125908377182341) (lf 918839885153534016) (lf 125908377182341) (lf 125908377182341)) (node (lf 15101272225) (lf 6493893502061884063756) (lf 15101272225) (lf 15101272225))) (node (node (lf 81000834017446539126980612) (lf 3473791) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390292645) (lf 102262634922012) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388872717) (lf 1004407179904008204) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742763) (lf 1071944682177413140) (lf 7315742763) (lf 7315742763))) (node (node (lf 114910844559501) (lf 15033720928) (lf 114910844559501) (lf 114910844559501)) (node (lf 134702322573461) (lf 9371765739143089799212) (lf 134702322573461) (lf 134702322573461)) (node (lf 123709085573325) (lf 950373881590972452) (lf 123709085573325) (lf 123709085573325)) (node (lf 13724918087123332661300) (lf 1099008062188847212) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 88520954912905) (lf 105562780467216) (lf 88520954912905) (lf 88520954912905)) (node (lf 3959857197) (lf 123159530176596) (lf 3959857197) (lf 3959857197)) (node (lf 6510288969) (lf 1044957723055947856) (lf 6510288969) (lf 6510288969)) (lf 3293443))) (node (node (node (lf 11208417415) (lf 3539285) (lf 11208417415) (lf 11208417415)) (node (lf 2617548809) (lf 10603446300) (lf 2617548809) (lf 2617548809)) (node (lf 15503777927) (lf 8265069198701746569292) (lf 15503777927) (lf 15503777927)) (node (lf 1925283) (lf 1071944681640542220) (lf 1925283) (lf 1925283))) (node (node (lf 17043571204107) (lf 878304192119652376) (lf 17043571204107) (lf 17043571204107)) (node (lf 4362477613) (lf 94568603549726) (lf 4362477613) (lf 4362477613)) (node (lf 130305886822541) (lf 950356287928270862) (lf 130305886822541) (lf 130305886822541)) (node (lf 13429720636300764741676) (lf 936838893184614436) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 12013707411) (lf 918841538581725238) (lf 12013707411) (lf 12013707411)) (node (lf 135801968418983) (lf 100067638165556) (lf 135801968418983) (lf 135801968418983)) (node (lf 1745107) (lf 1071972720931880998) (lf 1745107) (lf 1745107)) (node (lf 17114783987) (lf 9002803831672416895012) (lf 17114783987) (lf 17114783987))) (node (node (lf 10671579275) (lf 8265069165716397735952) (lf 10671579275) (lf 10671579275)) (node (lf 35738356211743) (lf 7527136372163099492404) (lf 35738356211743) (lf 35738356211743)) (node (lf 1007699) (lf 6493884492663606050824) (lf 1007699) (lf 1007699)) (lf 3457297)))) (node (node (node (node (lf 1335429) (lf 3227941) (lf 1335429) (lf 1335429)) (node (lf 8191210140627843104918) (lf 7084261376612771282968) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1144019321196298398) (lf 7527136373262611120182) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1810525) (lf 7010501413119470108680) (lf 1810525) (lf 1810525))) (node (node (lf 900803497552822404) (lf 3244397) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 10994736881380184383522) (lf 12885426204) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 128107668906181) (lf 1004399483054063624) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443547845) (lf 8560081960708442816524) (lf 16443547845) (lf 16443547845))) (node (node (lf 9346855575561) (lf 123156241842204) (lf 9346855575561) (lf 9346855575561)) (node (lf 102816619602099) (lf 7084387480700872769566) (lf 102816619602099) (lf 102816619602099)) (node (lf 131405532684431) (lf 1071972719723921428) (lf 131405532684431) (lf 131405532684431)) (node (lf 7449976913) (lf 801737501433020464) (lf 7449976913) (lf 7449976913))) (node (node (lf 810731505810817156) (lf 1144024269602144328) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 991285) (lf 109963645616186) (lf 991285) (lf 991285)) (node (lf 729159) (lf 950367285326413872) (lf 729159) (lf 729159)) (node (lf 16846315707) (lf 8707718980185845383210) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1409392645) (lf 3244349) (lf 1409392645) (lf 1409392645)) (node (lf 1008911880453079184) (lf 112160387203096) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1663171) (lf 8265042167208377647162) (lf 1663171) (lf 1663171)) (node (lf 778271) (lf 8707655911099364409352) (lf 778271) (lf 778271))) (node (node (lf 13624500363) (lf 3408249) (lf 13624500363) (lf 13624500363)) (node (lf 3020251173) (lf 1144013269854748700) (lf 3020251173) (lf 3020251173)) (node (lf 13893214411) (lf 950340894631034892) (lf 13893214411) (lf 13893214411)) (node (lf 991337) (lf 1071944681774759950) (lf 991337) (lf 991337))) (node (node (lf 114908697059469) (lf 12483584058) (lf 114908697059469) (lf 114908697059469)) (node (lf 3557187621) (lf 112161729380396) (lf 3557187621) (lf 3557187621)) (node (lf 5436465169) (lf 130856850292846) (lf 5436465169) (lf 5436465169)) (node (lf 8255332403) (lf 1062953976402378814) (lf 8255332403) (lf 8255332403))) (node (node (lf 12282175639) (lf 864770297587531792) (lf 12282175639) (lf 12282175639)) (node (lf 138001528610987) (lf 123158724870216) (lf 138001528610987) (lf 138001528610987)) (node (lf 1827015) (lf 1071972721737187378) (lf 1827015) (lf 1827015)) (node (lf 17114718399) (lf 8560226106682844512324) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 1105927) (lf 3375437) (lf 1105927) (lf 1105927)) (node (lf 1026919682631049378) (lf 8264979098121896673304) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8412670170696942895236) (lf 9371873836529263165504) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 106994141370981130044981282) (lf 6272559594774731063308) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 112711552835723) (lf 89619861569552) (lf 112711552835723) (lf 112711552835723)) (node (lf 130303739125925) (lf 1008911876090232860) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939109294114947140) (lf 1062965519932293132) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040960235) (lf 9002749779680795328532) (lf 16040960235) (lf 16040960235))) (node (node (lf 114910844690577) (lf 1335416) (lf 114910844690577) (lf 114910844690577)) (node (lf 134152566751380) (lf 7527172396562072010796) (lf 134152566751380) (lf 134152566751380)) (node (lf 123709085573265) (lf 1062972118612672548) (lf 123709085573265) (lf 123709085573265)) (node (lf 16443547861) (lf 8560036937906308562980) (lf 16443547861) (lf 16443547861))) (node (node (lf 7969714099905612644488) (lf 9664659472) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4362510365) (lf 139653010145376) (lf 4362510365) (lf 4362510365)) (node (lf 5973286937) (lf 1062977069569114216) (lf 5973286937) (lf 5973286937)) (lf 3514795))) (node (node (node (lf 4899020807) (lf 3391835) (lf 4899020807) (lf 4899020807)) (node (lf 7046832167) (lf 900806791724777500) (lf 7046832167) (lf 7046832167)) (node (lf 57729259987013) (lf 9371954912317672259668) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852597349) (lf 6493992581253686394892) (lf 7852597349) (lf 7852597349))) (node (node (lf 43432789794823) (lf 954870333587488792) (lf 43432789794823) (lf 43432789794823)) (node (lf 4362477613) (lf 98966650126366) (lf 4362477613) (lf 4362477613)) (node (lf 8707854109071898132620) (lf 1044951121556996110) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906676909) (lf 1098968479770247204) (lf 15906676909) (lf 15906676909))) (node (node (lf 46730922074131) (lf 878307492936286266) (lf 46730922074131) (lf 46730922074131)) (node (lf 1107986125593821334) (lf 112162266251316) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1744981) (lf 1004399485335765034) (lf 1744981) (lf 1744981)) (node (lf 16577781943) (lf 8560226089090658467876) (lf 16577781943) (lf 16577781943))) (node (node (lf 837756402512576650) (lf 774702701744455704) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 69823216705591) (lf 864790092555223092) (lf 69823216705591) (lf 69823216705591)) (node (lf 104576584825608356753915930) (lf 720654014831771656) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3227925)))) (node (node (node (node (lf 1335431) (lf 3227943) (lf 1335431) (lf 1335431)) (node (lf 88521357598865) (lf 94568200896536) (lf 88521357598865) (lf 88521357598865)) (node (lf 4362592305) (lf 9371810780636921724982) (lf 4362592305) (lf 4362592305)) (node (lf 6241820749) (lf 6494001586253917896712) (lf 6241820749) (lf 6241820749))) (node (node (lf 1006739467) (lf 3375473) (lf 1006739467) (lf 1006739467)) (node (lf 102815948431499) (lf 14227767324) (lf 102815948431499) (lf 102815948431499)) (node (lf 128107668906121) (lf 1004407179635572744) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449927719) (lf 8707718963693170966540) (lf 7449927719) (lf 7449927719))) (node (node (lf 44531361898505) (lf 810737553727979550) (lf 44531361898505) (lf 44531361898505)) (node (lf 133603213615283) (lf 7527136360068471586846) (lf 133603213615283) (lf 133603213615283)) (node (lf 8781650092566125265038) (lf 116009618112550) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7449747505) (lf 1044931881311469616) (lf 7449747505) (lf 7449747505))) (node (node (lf 954862087049461892) (lf 1144026468625399884) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8120705049) (lf 123157785346106) (lf 8120705049) (lf 8120705049)) (node (lf 974919) (lf 1044957720908464176) (lf 974919) (lf 974919)) (node (lf 2007277) (lf 8707800044979138199594) (lf 2007277) (lf 2007277)))) (node (node (node (lf 4630814725) (lf 3350935) (lf 4630814725) (lf 4630814725)) (node (lf 352291) (lf 10201530392) (lf 352291) (lf 352291)) (node (lf 97926681079912863791333380) (lf 1008908579166224442) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1826975) (lf 7674728314962298044424) (lf 1826975) (lf 1826975))) (node (node (lf 15944059559941) (lf 3187075) (lf 15944059559941) (lf 15944059559941)) (node (lf 3288703013) (lf 100063611633692) (lf 3288703013) (lf 3288703013)) (node (lf 13893197963) (lf 1004392886252634124) (lf 13893197963) (lf 13893197963)) (node (lf 15638249700) (lf 8560226076996030562318) (lf 15638249700) (lf 15638249700))) (node (node (lf 97317584773263) (lf 12885450816) (lf 97317584773263) (lf 97317584773263)) (node (lf 434213) (lf 11543707692) (lf 434213) (lf 434213)) (node (lf 6510223437) (lf 950352990869733412) (lf 6510223437) (lf 6510223437)) (node (lf 9224480056519836713138) (lf 1044949473497514064) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12282224791) (lf 79172890492944) (lf 12282224791) (lf 12282224791)) (node (lf 1126004372998078634) (lf 116561923440716) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1630359) (lf 1062972120357503038) (lf 1630359) (lf 1630359)) (node (lf 1843393) (lf 9003074071839315427408) (lf 1843393) (lf 1843393)))) (node (node (node (lf 4764852231) (lf 3440975) (lf 4764852231) (lf 4764852231)) (node (lf 10847144912192639614982) (lf 7822284261949826400280) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 6912811079) (lf 8265060189303468556360) (lf 6912811079) (lf 6912811079)) (node (lf 1876163) (lf 738678309214519308) (lf 1876163) (lf 1876163))) (node (node (lf 112711552835717) (lf 878301992559493136) (lf 112711552835717) (lf 112711552835717)) (node (lf 130304007577741) (lf 1008916274136809500) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939109294114897932) (lf 1098994316951322636) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846282987) (lf 8560226080294565445652) (lf 16846282987) (lf 16846282987))) (node (node (lf 7674638256168252850316) (lf 17046683715) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4228309043) (lf 7600977387255553949740) (lf 4228309043) (lf 4228309043)) (node (lf 123709085524113) (lf 1004399485067329574) (lf 123709085524113) (lf 123709085524113)) (node (lf 1103514964915290292) (lf 8560054952304818077732) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 972865490711117960) (lf 9371765723749927010320) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1423172670513905708) (lf 819754096281436212) (lf 1423172670513905708) (lf 1423172670513905708)) (node (lf 15101272265) (lf 1071984269629177960) (lf 15101272265) (lf 15101272265)) (lf 3244301))) (node (node (node (lf 40133852274697) (lf 3375457) (lf 40133852274697) (lf 40133852274697)) (node (lf 401445) (lf 86869471903772) (lf 401445) (lf 401445)) (node (lf 57729796874249) (lf 1004379691844468744) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315693637) (lf 6494001588452941152268) (lf 7315693637) (lf 7315693637))) (node (node (lf 87420906365063) (lf 1335324) (lf 87420906365063) (lf 87420906365063)) (node (lf 401425) (lf 109961766567966) (lf 401425) (lf 401425)) (node (lf 100949364644900102929465414) (lf 950349691261059092) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8523735147) (lf 1044926383753330726) (lf 8523735147) (lf 8523735147))) (node (node (lf 46731190509573) (lf 1008913531397734458) (lf 46731190509573) (lf 46731190509573)) (node (lf 450613) (lf 12080578612) (lf 450613) (lf 450613)) (node (lf 64327135043605) (lf 950367284923760682) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056315) (lf 8560054953404329705510) (lf 2056315) (lf 2056315))) (node (node (lf 10478164980977407000588) (lf 837753097467166744) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115691405495) (lf 900818889574252596) (lf 106115691405495) (lf 106115691405495)) (node (lf 2056413) (lf 738678308946083848) (lf 2056413) (lf 2056413)) (lf 3424537)))) (node (node (node (node (lf 1597579) (lf 3309867) (lf 1597579) (lf 1597579)) (node (lf 123705863954577) (lf 8264916047727113371672) (lf 123705863954577) (lf 123705863954577)) (node (lf 12953575585) (lf 954863184614424630) (lf 12953575585) (lf 12953575585)) (node (lf 15101305037) (lf 6494019600652427411464) (lf 15101305037) (lf 15101305037))) (node (node (lf 9597722763) (lf 3506545) (lf 9597722763) (lf 9597722763)) (node (lf 1053944578930204834) (lf 819754091852234780) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8560262138234951729288) (lf 936823495659749384) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257831) (lf 8707800028486463782924) (lf 15638257831) (lf 15638257831))) (node (node (lf 44533509398541) (lf 12080021539) (lf 44533509398541) (lf 44533509398541)) (node (lf 6863008549520194945170) (lf 900806794946347038) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53331750412365) (lf 122607358967856) (lf 53331750412365) (lf 53331750412365)) (node (lf 1657385143260479568) (lf 855781796473192498) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 2080579607) (lf 684626310076760080) (lf 2080579607) (lf 2080579607)) (node (lf 4228341803) (lf 112163071557696) (lf 4228341803) (lf 4228341803)) (node (lf 1777875) (lf 1071979318672736304) (lf 1777875) (lf 1777875)) (node (lf 2089087) (lf 8707718983484380266544) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13221568645) (lf 3260741) (lf 13221568645) (lf 13221568645)) (node (lf 1400995) (lf 8264952076524132401176) (lf 1400995) (lf 1400995)) (node (lf 112713432342661) (lf 8265042170506912530496) (lf 112713432342661) (lf 112713432342661)) (node (lf 1585320401457348696) (lf 8781587002582412951560) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 42333143932933) (lf 3359103) (lf 42333143932933) (lf 42333143932933)) (node (lf 3020201997) (lf 918836583665713180) (lf 3020201997) (lf 3020201997)) (node (lf 59928551710789) (lf 950356287794053132) (lf 59928551710789) (lf 59928551710789)) (node (lf 1925227) (lf 801728704534691860) (lf 1925227) (lf 1925227))) (node (node (lf 97316510998665) (lf 13691805772) (lf 97316510998665) (lf 97316510998665)) (node (lf 7852171301) (lf 7822230229749414133804) (lf 7852171301) (lf 7852171301)) (node (lf 53331750363153) (lf 950357388916310052) (lf 53331750363153) (lf 53331750363153)) (node (lf 66528305913909) (lf 1062977066146562152) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10330573011789929414664) (lf 774698308798349328) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9224227823600260169882) (lf 116562057658446) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510288981) (lf 950373883738456132) (lf 6510288981) (lf 6510288981)) (lf 3195139))) (node (node (node (lf 13355786375) (lf 3375445) (lf 13355786375) (lf 13355786375)) (node (lf 126455045701766) (lf 9371864807339775852568) (lf 126455045701766) (lf 126455045701766)) (node (lf 15503794375) (lf 8265096218100487585864) (lf 15503794375) (lf 15503794375)) (node (lf 1892547) (lf 882793497290637324) (lf 1892547) (lf 1892547))) (node (node (lf 918828891648401546) (lf 900827137522073616) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1062946280693907596) (lf 1008918473160097820) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 130306155323589) (lf 1004392886386851854) (lf 130306155323589) (lf 130306155323589)) (node (lf 15772246187) (lf 765702107344224292) (lf 15772246187) (lf 15772246187))) (node (node (lf 3422724115) (lf 918841538447507508) (lf 3422724115) (lf 3422724115)) (node (lf 105015642841255) (lf 8265096202707324796972) (lf 105015642841255) (lf 105015642841255)) (node (lf 1008921229187940496) (lf 950373881725190182) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8121147495) (lf 7674638258362913259556) (lf 8121147495) (lf 8121147495))) (node (node (lf 1946378251) (lf 7527136352371890192400) (lf 1946378251) (lf 1946378251)) (node (lf 1564735) (lf 7600896326860307644468) (lf 1564735) (lf 1564735)) (node (lf 761931) (lf 720652915320127496) (lf 761931) (lf 761931)) (lf 3244303))) (node (node (node (lf 84122371432583) (lf 3490145) (lf 84122371432583) (lf 84122371432583)) (node (lf 860197) (lf 918828887084204060) (lf 860197) (lf 860197)) (node (lf 114912455614661) (lf 122606285029384) (lf 114912455614661) (lf 114912455614661)) (node (lf 6778560549) (lf 7231889365801174908940) (lf 6778560549) (lf 6778560549))) (node (node (lf 113810124955783) (lf 100066497314844) (lf 113810124955783) (lf 113810124955783)) (node (lf 12886352044) (lf 123155906297886) (lf 12886352044) (lf 12886352044)) (node (lf 100949364644899552838074382) (lf 1004399483859370004) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 140203773485263) (lf 801734202898137130) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 83418980840616371656237060) (lf 927847087293972544) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 4362526745) (lf 109963377180726) (lf 4362526745) (lf 4362526745)) (node (lf 134704738771141) (lf 1062965521945559082) (lf 134704738771141) (lf 134704738771141)) (node (lf 8255266875) (lf 8707908129171172032550) (lf 8255266875) (lf 8255266875))) (node (node (lf 10551960982613777399822) (lf 927825091356753944) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 140200686117023) (lf 1008905280631341108) (lf 140200686117023) (lf 140200686117023)) (node (lf 1826971) (lf 801728703729385480) (lf 1826971) (lf 1826971)) (lf 3522845))))))
set_option maxRecDepth 524288 in
private def p29835 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x388c1ea8e33047619b4128800904be1a8c71f86cb04b60d7c71880431bd202641aa824d0cea37d481388250f860ac440d829287ab1fcc12683d907a919b633a8df50d22390401387f320061a1c24e90131c761dcc3368651200a388c1268e37006a109411d825d04be013c0318df3013a402c1cf8e3306be38c40af872d000e1d0c45287baa0170d5433a8df50d22390401387f320061a1c24e90131c761dcc336824d07aa38cc1af900aa00b08ec3e282510ca2194c806424d849a009c11d82370472388c71887c504a21944329825d061e0a7a3e2c0090016097c32d82a087b3009c11d839b073e388c14f829d0ca64092126c027200638dc11d824f200a09321eac0270fe608ec1ea800b00260944328825e87ab19d401390031c6e0f54720823b07b2010c12886871c761dcc3e2500b9c621cb481387431046229645b88a08f8b37d42bb867b006a10943a388a70f8a20fc21d8e01097a050c06d43d99bd219d46fa80270fe6400c71b83d51c8215dc33d8413201607cc34683d9105e1f0c45287470ee638ec3dec69f0d6d0f5633a8df5004e08ec3488251049e002c02183451bd238c40f9815f073a0d5c209830710461ef441683d5058a0ac471e8e2320531b54150502782be0c1a812c00b04a1209e3e28826a04308ec810502383e6026415883d5051a407e40c882c965f08ec12847f38fe6390480f8691004e08ec1288e3d0086012c6f48e3709e6132c1628b2ea043010c128501f8fe61e5c72047f39c32009c3f9835d1c66407620e82fea03710ac02586930899405e3d787b8a02715bc2bb8e37167b10ac0258693089d1fce70c8b3d04e638ea3e4c7c90fe52cf633a8027200608ec343825100862cf4805cde91bea07cc8098e36967b009c8018e370cea37d42bb8687167a38c411d824f04a2010c6f481f3001619ec39c8c9d202e388c04c82b1201612f437990198cb61ada40cc8b71031405e36a82a30f360c3c2c68ab4a02b1b5437950139c7a13cc26582c514fd2cf611a86751bea009c0af872d06b20c2c41187bd107622848018e37084a19ec01a85770e8610e43b9846b0d7638ea33ac0270476011c33a8e3d0d1a094233ac047004e08ec59e8de920260ca41a183491c62390411c872d0cea094432886530d0e38ec3b9874111421ef441182731c324054184839b0746388c05182a2a02b0d5412e5013808e009c807c23b04992cf659e8e23008e009c11d8251004e08ec32886530d0e38ec1398e19201b097c7fec01305412cf604c82b5201a02cc02380270476095434986911c6e390426586e306762cf4279c62709e5009e11d82d505a60b1c71e8de91c46009c7fe8e370d26403c1295011896613ba807cffd1c6e1a4c16a8e3d05a637a41638e23004e026436382a7065240346fa900f1c620d1472086751bea00bc0f980990d8e0a9c64e90110dce032444887db90ea1f6a808c42b097a113422885d30c4a1622807c02f03e610ac04c82370746057c14988190f7a1f543f680c902fa12f42b78450a01b0ca4363823706860d247188e41074619d439682931032206c3de87c3105a228441283d70e820e041844ffd85a637a41638e2301320b5471e86c7046e0a9c33b84cb1ffa402c71883a3052620643de888d0dcd402e019842506860d146fa8e4103e615dc064843b20131f5c41ec8ab10793ff61698de900660b5471e84cb0cee10941638e23004e02643638237054e08ec12986550d223904373888d111e1ef43e18819107a0a4c21d839b074615dc7188ffd1be9009e04c86c7046e0a9c11d800d004e012c12480471c6e37d42128677099607cc06487d50fae1ef43e18819107a0a4c21d839b074615dc7188e41200f1cc41925005808e37d40218de9004e002c212823b0ca619b434686911c7a39042658577087620f43e187d70542388c04c82b503e60322801c23b00961a4c12850019156203a7ffc6df015e0a8a7fec167064922163e188850c9d3fee36d82a09ff318742e8864a9fef1f8c084c8c11001041e083801302113fd639883450ead291e1c28399148d2d563588b549fe702bc3064b1f8d621abc58f484b913a212a35ec6310bae155c32546bb8d7a194435d4ff184de098c7094fef8c62151c25785129fab18cc7ea448f891e12042dd4fed8db61c1a6c8cd911b1e16ea662ccc5198e16ea7f5c6dd05413fa67e682150947079c012449d8946168c24e46d98856160c34784508daf1b6436b860c896b12d430686d70a313f9e2ed81d29fcb176c0ea4fe390f23f8645e886090c7079c05847fd90c622cc3fe4fdf8c2a07dc31e8fdd8ff622f443c4fdb894e134242dc4b70a311f3e3e7885a9fb318cc22e84af0a8a144a7ebc6310a963f5622e85169fa71e243ce4fd19c2e09cc716470b8db60a92384c70b0cb61c227e7c62f03c61df40ff83b78f46075e4048881119107360eb85a703990ed61db860b07693f360d881e504292b1637486ed0cd52a0e7e68ac507862a0a7e6c3c507a22d2a7e5c2f90a763f2605d812297af18bc0ed8bd69f8f1bac377866a9f8b07a41074bd787ce3f0a520c6290b7e184431f437586ea2f5c60a837917dd0dd652c8a4906ea29025ebc38906fe2f5a7e1c1a703f93f0671f8e3d0e2238aa7dfc6290a86172c32140a5814202943064fbd846e0e7c1474fbb82ce0c8a7dcc04101b5) (ReplayFast.packedGroup 6 0x38ce2e5863e9c3311742504df588fa21864308847917a211a6f9c5630b7e15f46f4cfe314811fd643088bd0fe9327e0fe859b0f45326e0d781d09013220440448a787be07f23fdc8bd0ff5226643f8881116921060d7876d06d920c60d58fc4901f18c47fc47ad83ce083a353c623087a161a352c6a70d4a16ea399c6db0e091b0e331866702d20c9235fc6670cb6017412f44cd80820382261c0a301b1120634186b686cb1a141b244518daa028c16882a286c31a7c35a40e3804e384407182771c550656056860c81c7038c0138e1104ca09fc70c81f51c75038e1b080271c220abc711836120aa37a40ca8241004e384405182c12069037e06f800b01c50d861b08e33032a104c59644098d461b6c7fe826086c71b5414f4361884238020fac24106be1a7c12e4195832a0a9c12080271c2208cc64e8ca1066e114471182cb059238f46f486790062091c40788ab111e20bc0fa8e3f0d821c343738e3b097a132c71b842b0d0a13341cd836107ba07cc7008df502ce01240e084810d7e062c2614361993a328420884131c660d8c35f81ab06c2102235fc6850856123c224844d0baa01240e943638d361ccc1b187ad0ee113360138e1108a2388c1658e3d0cf207d471f8233054e0cdc1648de90062091c40788ab111e1c3471d86c10dce132c71b8685085612f4417819504823274650905907ae37d42098167009238cc7008481089a0e9c0e0818b091e130e3998324849b090435f41f588a2388c15382cb1c7a0b246f482e503ea009c7088233066e19e40188247101e22ac417888f0dce133426186f5004e384419b8c9f193632844188e3308260f741eb81e1074217bc43788bd113209fc39241f588a2388c36d86f5004e384411982a7066e0b2c71e8679059237a4018824710222254453880f115620bc1728c9f1936328432686c30d8a20c47198413049a39041ee83d70e8207840fa87730bde21bc45e88990e49093615384511c460b2c71e82c91bd2009c7088233066e19e40188247101e22ac417824c90631b6c12083a70f5e0a943828709015202bc3508512849b1cc40138e11066e0a9c12083dd07ae07cc1cd8df5054a0d1c126445188a2210470c4451804e384419b82a7048208cc13f8e3b0d3e40b42288df31c66027441848938d9616020cac8411c3206540318892a05b1a7c45248938482009c708827f1126097a0cacdf3032a388c04e80271c220cdc4208e19032a388c153823304fe38ec34f84511c6620c6209839f11160a323f9c89510611afe0b38347200d160604e82908aff1074181445184820d7c12e429b8c3a16220cac2a70482009c708823305960b2471e8de9066e19e40188247101e20444558895111e1fc482e81951bea07cc228829b064e006c006802302ba0a940be86530d7e15bc3738481897a132c816445183e6009c70882330cf200c419b824710222254453880f11561f5c12086550cc619a43948731054a390400580950e8a1fcc064429b859237a46fa81f3004e384411982a7059638f433c8031066e091c40788ab0fae0904240800b003e025414d824d01920d4c25e84cb1c6e1a3c228844d0cd615fc22f84a10d3e1602240c2c91bd237d40f982a7059638f412082a50e16194c32d86bf090238fa420c02704ca38422c0c2651c3112060138e11046619e40188337048e203c455882f111e327465083dd0dce1c3420984cb1c7638cc71b836106c60d9624786b4832b009c7088233054e0b2c71e8679059237a40188337048e417440788ab111e09040ca83471c82417c0b380271c2208cc33c8031066e091c40988751082204444a88a7101e22ac4478241193a32840c8856f08761d1c3a28e370ee61ca4326842b0b0238ec19386e70d0a12f4226848104ca38641b283670b75417e0138e110cf2002c0248e3709961b9c35f82a4832b059c15382cb1c7a0b246f4905d004e3844119867900620cdc1238811112a229c1208325200e198c3948e410e8a15bc0ca800b054941760138e11046619e40188337048e203c455882f07360e9c719841307ad416e05482a0a0b30b246f481f307b510ee21284cb0875415e43a8840a0ab009c15f8e10a0a70384828c4dd09d21832827c2691c3141360b3904b8082063a824c6c70dcd411e2308024a08b197432a86b6a08710942bb84389f7b1b2c7de50418ba616ea81fc6810d6d40f60248583032d1b6602486d8a07707b40f58024882b08dc1cf8415204540e602780248f771eec003503783e629e281ad0291c7940ce0f583b8a06308d41ac83088f7f1efc003502f8856139c22844e589ca136c3064823916e208a7e0c60709dd1f263a2817d0f9222a23f9c4bd205d009e0138e2b050a38ec3f9868d04d63f02817c56f0aee40b62288e36a05701942dd502588561142809c0690b75403641f900b912a229a445d01f07ad1fce44587f29f831ef470c47f39c7a009c3f948a580c6097a449c69f1c751f363e68892911738f40138e2b0d0e1c6471d48178476012c34982528fe738ac38c8fc11c761f0e34c86b68e871f0c40b46d1904219d632787cd111519b621680650a1e1a8423443d98da21b4c30643d58cd6009412c866b004a1dbc0dc8370849b006c14b8324804f19d46fa8339004e08ec3f990051c460f54719866d04a2002412d835f1c620e8c01387f3200a)) (q (ReplayFast.packedGroup 6 0x7fa21cc6290c850c2e11c830a861308e4184430d84720c32183c239060d095e11a8256852308dc148428d846e0a32149c23705250a3e11b828e852b08dc14a4437884a10da123c425087108ce119824689f318ac27c457d8ac615f22bcc5630af1190631486408f4718b43d141fb8c5e07ea100c62f04011e9631687a48f4318b43d047a98c5a1ea227fc62b09fd13f631584fc89ef18ac27b44fb8c5613ea422c88110891f0645587c08fdf22ac3f747bf91721efa435c8b91145214e44e88528fcf22743f3459d91661672428c8b311611f2e45e87ca906f22f442847eb91821faa0b0c8c102c112b641b84ac908720dc42147e190ea1f823f8c8950fe11eee45b87ba8f0322ec3c0464f910e193a426c8890c9d17be43885ee908b21cc2f747eb90da17ba3e5c86f0bdd1676435859c895b2134256445b908a116a0b0c7eb02c1001e3e580068f831f0400351198eba42b63be81e3215918ee314863aa22f069c0fec62f03f918f6314863ca22b0e9c14f8663053a006c19250638ba6188c83151138356083a3d3c62d0f4d42d631290b4a0bb18c482e47ad8c6e1eb2049c241012520c631b8830912708dc449505b847e416a452c23d11493fd63488ff4a00f090480351118d463fb27f5c23f1fd5216e319885a8e1708fc385425584760952129c23b04a511262158448889f10ac22747378ad61cda0b5c56d02d5093e11d824e84c308f4130429d847e0a72325c6310c95097e11e825e84bb08f412e425b847a096a2c6c5670b19161e2b385868b17159c2c544bb885e12ea225c42b08953ee60508fb8889b10ac22645138c66144a234c42d08d10a9611f82a4853f08fc14f42a3847e0a8a150c23f0541145631985148a2318cc28845178c66145a28cc6330a311ec631a87b09c23009c7084e3181c638c2192c24106490c9e120832686470904191432184820c827ddc2411f75084e31b8212841b18dc106420f8c6e083a108c637042143fe2eb90fea1531004854478b8ece1e2a228c23f08a140b611e902c9fff08fc7ff5005858e40127e6c6371f99443e0d481cea1bf14d486f42158c6e0852886c45f0b75442e25784eea21300e40455107880e4152882c553093542d62b3874f2169440e0e881d50306423281ac637206944062bb8da0a1ff18c430f85510c9543f617b8724908f211c42846b98d0e1ae2430c86108f138ce3148e32a1f703cc07b8024a1f3127424d86830d3a1ada87bc1ab1f8918fe314863ea1eb16dc25050f3895e187c2a384eaa1e3086c71b50ef861e0d2a876c18b213543ae317819f03f941ee11d907a8f0f1e1c3c2866a909317e4305879c907322cc42447ff90721ffa874c3c516992d6628e8b58917f230431688bf0f4520964558824a1cf1df431683ef0eca1e8a872c6150efa07841f88c9f993e164c2c883b6a1c7051427550b980f242e2870c5c90efa0fc464f50698c6e11742a69068a1bf1acc03c90dd886611f2841c5d52105436e06980248af7158c2bd4585894e1352220c58520c6110437950d980f2049a85cd0b921af04943f2c84911661f9286ac45508f5428630d90a0a1a7089435e50d184760d32867c43308f14336023819084a30d34128834e8f8f001c43a87c6a16f100c85b50cb8c2a076c837c62f20dd420e3a990829ff708fc7fd50c98d0219aa2c4c5670c4a1622453c62f0eb2166c453836c9f8718bc1f98fc2a18f158c0b6857c84a3011c12850c58b6e073a3f4c8390fd121564608854a1871a6438150c18f12417a85fc03901b140a611f9028a17b158c2e181790e7e18642be50638ace418a85dc0bb0a46048a353c5670d4d42e635985cd00f21154294847a9137227444d50b7861e210285ac4410b0942c68588b36a107159c3129082a16706ac31b8217041a07540e880f321653f467bc82891fa142ce0c0908ca1630e5459650af8ace420a856c3f1076f18b41db50ab831a061401250a98c6e06dc0f48214a14f1ab423d50a58b6e16d41b650a38c4a1e72850c0bb03ed427e257860ca13b060c012436b8602108a1b4c3690b720daa83ed07d0ee90ede1db81fca13706bc84cc5d503a1425e2fb85f9077138de31b8e36a12b141c08350558bf217c482a509388063902848c0891fc9423e7f088aea11b021403f8024905722f44154869918221a42ce508b8ece1dac3354e3d8bda38f22c4c5d50b1142264638859913a2162843c5c90c2a18fa842c6290ec21df41f787a31ffa18fa7e2c637080a3f12841c18b0b114206187834e8c77171c29e863aa0ff0294012507d8b2e11ea03bc077037d41ee343824ea0e718dc83950798c6e0ff483b8059042541de31b83fd20b21eb40f28024a0eb171c29f863ca0e70fe47e24e338c2a38ca838c18100490a6e2b3829aa0df38cc0cf888303fa202e41c880aa0bb187c2aa864a8fef22cc3fb4801a0ba2002836c041031e006c070478b8ad61e2c39b506b8c6a1e3420287b0a0d303ec289506788a616ea832c5670b11418e21e85849e231064788487f8ace161218fc88110fd024e0b3831e812302440048092a0c30c3c1da505f861e0ee264fc62d193d41764608876a0b318dc1fe9055836e083a64fc63f10ee230440088bf193d40d60f380f304193ff643b8ff9918222fa720c30f06d938fe08781f69c7b18b43b283f30f4538de20081b71f89) (ReplayFast.packedGroup 6 0x45ba919c5e909ed48be43f922f20c948c6832887f02ce48be024818e9f8717dc2fc83ba83af0fcc0eb8fc2a45b1a94130522b9f9a48ac10a889d0c121194289522b8b6e06d42899229896e0092913c60904291a9e2e986a6a44b174c25052238cb61ad2910c041008a161a87dd21121f6128e9088213042206d425151e9808647a290fc2f11e3148763be87f4a4373c3c1d18efca433181c275521783d2084290ac5a70b6e127a07cc46501f2144a909c6630ead48460f281b1041d214e3088852a10b0794842520f836241ca906c5070ab5482e25384faa4131e241dc52078dfa1e9a88fc7350645409e0da911e899f14cc2539027099d48160ed90eaa407198c3795201a0021f5a8ffd1ff056e0abc15f8e7aa3ff47fc73782b11ea547fe15482bb1cd947f674a82b11f1947ee02391f98d2209528fbd1f715e20fc45bd51f787de0fcc57951f597122e641f68b00a3e7012481251f18bc218fa8f7c69d0d3616ea8f6c6110af947ae2998df48feb1fd431e51e98d1a0b6412a51e78c6e18d420751e5886615ea8f1c3b91fd60ed28ecc00b0541461e04e828c9c7f0b448144b658bc617841db491b9c8a37bc08d8ea8917f150c3204889a3b21262433c3f7061e425a3ffc3f316511fd645f88768e03222450d41999fc642f20c9c199001a064a366c5390176225204dcb2d0f6e026a0cec19f03b617140b986190fea15f442f886702121ffc71f81fa81372ccc50b8b35073229e40b987010c32290443c8fe10afa2cb48c387b50d9a08745b289bf01360cec5a1409b923618640b98a4110f23f842bd887b0fee1fec43b8629165a1e445a68075037e166c0ce81a101352bae02180d88d9b29e48c38701166a05cc59687b50c32290443c8fe10afa0e64575409b884a3fe430c856303c21df40fb87eb0f4200cc04d84c10d992bae39c8aeb16ca432c8e383df06762d348668b42a30f461c50b51e1815200928c3cb29070e2cda366c6fd0dee461a1d2c3a50d9a0a423c8c3fd0f21477e3438b2ea3bb028c15051db9c7a21da8ecc03f2049475e217860ca3ab01e409251d391061fa409251d18c2218f20ebc1d70f4d473e2dc8214a39b1a64341866aa3971b7c05782a09c83169c2d283f71c8147260f490c0a19b0c3c860834f069a059486651c783c60fc43be8c9ea38b010c12a51c38d124706367866a909b213482b8436a37f1e341dc517581da45d427d516383f208aa5afc0ed03f5287e0f19162943b2cbc004825e8e031c0450e85cb16bd1c062e285bf143d1bfe38086ff0cd546f6345844ca377079c07e820ca3731ab42e6875d0c5a129c22a86fd09ee215c42c91b1118e179c3d04fc383b63f0a8dbc1db03f946d623485baa1bf069c86f51b38af2423e8478774a293215c4629148a36320e42ce847b033646928bed17d03f542ee85d871109a946be2bb847ca35b12cc2784fdd9fba18fa8d5c1ad011946a604f80d8a34f1e343d851a580da07528d1c1af03a946862a6919f88ba14428cec5e909a9466e18f8640a333011422551978b7207428cac6110b7e14c4219912290a7214c2be5193889e1a2c2775191a2ba1e72254c4ab095241d283ec07920f9463e3718726a31b200431e518b863a1cda8c4c5a30b6e074a8c3c4ad000d46163499024a30716e40ea518190b221f28bfc1ab03a945f62cc84f8a2f7147c7e7517987da078c88b51778dfa13f427d859922eb17ac0fd517388ba156a8b8c6cf0de545be3fd81f6a2db101c107516b89d6181c3ce516990b2231c3d34df58866185c6fa857aa2cf03b443951658dea1e828b1c3f121d54586022844ca2bf13dc84487a08feb1fd42be515d8c0e13c28adc649046145663b684070f61437e0f190dea2a71d748a9515790b2201a8aac7870c19431e39c90c6a2a71bf43d05151807e00e4279514f89d60114227514d808203628a5c76906261cda8a4c4f7228f17a43d04e3d82123fe471e8fc28f2307a418790a907720ed43c8905aa28b1d743d0446f88de1dd28a1c1e90429450600d818ea23706cc88d513f81523fea89ec77d22771d743d1513988ba144a89bc7830f7144d625984eca26700fc225507d8d5a41f2898c5a7042922de0dc88b6a25f067c0ed81faa25b3f8c2bc512b8c2a18fc0ed8877225304240fd51279ffa18fa892c57b10a73f8443c863e899f10cc2bd84cf10a62192843c6110e7e421a891c57b22433f8443c863c90c3185c21988610af51f3e27b871f0f9e227a423c479108e133a88ed11d0f61447e0d88024a23b1bd427e511b862205aa881c68f089943862578510a1bf1df41f683b6a17317ac27c50878c7a3f8c2be5085836205aa83cc6a304c141de2c6901b06a541d63e3884ca04f1c3427b47f58fea06fa811c0a301c13f7e7ef87749fe31ab423e4fe980961a4c12a4fdf8b2e11e27e7c4a709ed37ce1878368948f012422648c1895e144a45ec45d093122ee01d803f0b0d22e602f85ba916f06cc01248b38baa440a220c567088114a629490b8916306dc83b48ab836e41e2451c2372045227631b8fe8912b18a47ef488983c64382443c5c121bd22063088df290eb172484244b58c6612d2439c3f11f9d21c6314907490df18a48434363847e0d8a2c0c2350b0110ee33b843a881308fc204486d872a291a3e2c26d1fe108e611c90268c8708fc3e241ff8c5e))) (q (q (ReplayFast.packedGroup 6 0x17fc2fd863505f61c241ae87cd03ea354412482d318f202c46eb82891956017412d825f0116197c0128181223507d696680550f9a0ca41ae82fb102a1a7c12e92ab18f234e412b92f3256a35141d181f51a8131e634f824b0d6d205696680550f9a0ca41ae82fb08220a9c40a82d318f2339465686cb19b931e617d863325721bf45e184210d5e34a240ac6330c6218dc69c881504ad1f36194835d05f6090c12b87cd04fe09f46be92e525564bcc95a8db507464bac6d5481591264ae440e86fd0fe62bec5e083dd21ca0f5a3e6c69f04ba097c955805d04fa0bec64592f3256a325c1d181f519250d7631986350e120bec15382c705960b241ae8d5104fe09f46eb8581a5be32aa1aec35d084234521aec6330c6209fc13e835d00ba097c34f8ccd1ba200c43608679046620543e686e7097a13242ad8dc686bb18cc3188c77195200c43608679046620543e686e7097a13242ad8ca084af337c13f827d19e24b7c63c4055a59a18cc31a805505f61c242c082c704ae33cc1ae8ce08b030ca431986350e120bec153858119e633943658cdd19c2099465682d319bd33762088099052220743f983d7073e337420d8cec99e718cc2d886310b6618dc95c86fd15f62f045e18b65170610741b8458188220a9c6798d691b0a095c16a8ddb0d8e160440e87f307ae34bc1cf841b1b750d761328cde84af35a41328d5080ab01549538d9e80ab4b346748d5700aa38d420882a7065218cc31a869704ae224c6b792a9059e0d7467f81f30e872a7437e8a9486bb17f42f883490f39095e40d881d0e861fcc12b83d706aa0d741cd91e71b194b36319863701ca041c17d8ca51aae09c49664d19883e09ac68c52fb8b6216cc1b852f980c6096a97bc5fd0b6218d431b914b0e6e0c5c2074ca58c6618dc6528ce9020e229434f8d9705124b3664781311a3d3296643828519e21a7c12f805d050631e2643c6330c6e041c452869f07d204c41428d2887d30a0c1428ca487c70f8c1f44c839906355c64782671a79320e643826304da320a643cc8704f234d21f4c6350c6e2ea4966905f07d14bd62108d2287d34bd457a83e915e14bd61f583f316f90f8e31a863707c62e6c1f58af287c718d431b83e307ca2c0a979c6330c6a18dc17d92b525721c241f88afb0dfa0e7c6c252bf87e2299a95bc6350c6e4adc58192bf1715356e6c6826b05060a149728d5aa5e3299c54e91c71519417e2ff85fd20bd4bbe977828904fa352a977cca504fe320a976c03b01194b4601781f325a14bae1af92e4a5d31a7c96a4c7f98fe4b7c6944e359c6a09dc132827d25d138d671a8d3d04d60a0c69a92df19054ba671a8d5725be323a973c05d04bd4b9612e825b0d3e017465252e380ba096a970c3bd081d4b7e02e92dd8d3e097a86fc76521bd4b6e2d885b306da0c4418983d4a5b318d431b83a70815480690080c2a5af0b3c3ce52d584be006433552d38bfa17c43ce52d18fb6030a967c25906dd4b3631a8637171a2bd41f88ba8a5970174351825ea593027414852c78d960a42962c4110f714aee31a863725761032961c05d00494b0620f8d1ea57f0fb45cd52bd8c6a18c43dc52bba556102a95cc6330c6a18dc5818bc501da274295bc63723ed4ad6319863715e62e4c07689c4a567018c1b852b181521c2a957c1db0c2a07da956c1d304594aae2ff85fd255547462df91d0a5570c3c1de52a9a55235bc1698cbca5530b1c1668cc0a54f18cc31a87089ed71a8c4524e359c6a365c13f8d3c9c6b09dc1428d4a9c1f383c13f827d1c69383e7b582891c1d4a961a685830695031601984372012031282ec5d9044a4172951c4550a4a13e2950c52b09f54a7e398832298ab14dc62a4c578a42149c62b4c558a5614f462a529d8a22146409a855ea2ab189c8aa529b89261a1401f844e8ffb15f43fe90a0a53305940538024a52f163c2cc863d100207f294ac1b707fa08741095293918e232442c831f09ee163c31e52918baa02140c481cea51f171c29e87f4a51b0a7c15280a305c540c63969030a51700fc342849308994a2636a868d059e1bca943cf451e361c647a05285859a010c07052838d5a242a940d27f1e9e09c4709527f84ca09f470d452981da14a291ac5c9246a10e293ec89b10f948d691a887ca4f718943139024a4ab11ac35a4e17801e007406c426984d209ec13782871c1109a692a828104d2385a92ad2551c1949e693c82a9056e3d5a93ccf61055e3e1a93bd2771d1e0adc7395277857e0aec7b04b558d5e2d5293ac2b1055e39c2740ce81057e3d52939c35302ce0c9a938d27105620afc7ac52719d0a0abc73a526f825a051c289526d8016006c0c8526b801200540c84f8f8406029c0804e97a4d63e3c1588e96a4d70acc1628e7ca4d3071c04552678d1a2cba932c7e91105498e10c820ea4c302ec093525f8d22093a92ece5b055e395a92dc043201d4966052914ca4af1b6c14f525584ea3d2a122c2eb048a3b82929c01b032d4946052922101b1493e927838706f62892927ca2707222d9a926c87f032d492e346824ea49301040cb52478d361dc2922c5c90c7d490e309863ca483184c29b863ca47f028c06d523d808e163291dc0470096161a91cc65f0cca1c1a91bc6530e0d2d960d387610b920fcc5b291dba3b618fa91ac89b0e4545be40180bb0c36) (ReplayFast.packedGroup 6 0x47aa6fac5c9210d33562e08df490c317044304c578daa33522b2c52b18ad12b634187c288b700ec93441618aca0582214c4290959109e213845aa2db1a6481f51238356498a85ac0a32509424e01e900ea0df06dc8b650418802472221dc033087540be2df86112245376e0d58dda998f1744663501d869247ea7cbc5d321691e2e18b878a9e23145c28a846524513a0631d853d1c7f21f444d87269bb708648394dd78ace410227bc52508aa13da6e8c76d2125017e02f848308d1371e0f486370f12189c3064dbb83d208326dbc2170356075481a908c9b6b129c9514dab88263c426cfcf9705523ea26cdc65f0cae1ada6c6c765251d18762e8861d10fd36062178665085a197c2a78d809b1710ac216865f0cae175c2ab86b7093136162a98d2e9b031c142884d7d8b6607526bac7050a3135a603681509a3f1bf44ac47c58c221fd2134c2691a3e1f147a782791c35358e215842d1aa3176c24f4d4fa42a3f926a5d2751d011e8e1f887a31a8b166c0fe4d3d84860b0493843ad875a183269cc6350ad210b4678c76d19e126463c4860c931b264428f8531131926464c88525131534be215842d1a5b0224691c5db0935347e1348e2d1ec2099c7bc4cf1835e16ea670c1b706e1335616586f281eb03d425b8512899f115430d85cf086605cc2bd886110be21542674cc78c3a161a659c63116690fb61f690ca991f38cc7fe90e6991717842f6906e98ff31fc15482b71a7131fe69e82af1add1ffe1898e348be317c415b82c11b3517c669e82bd1a9d16c6022868b205d0fa6189805507d22cb42d88ca10be234f415782c11ade355c6cd45f1862601541f48b2d0b6232842f882a9057a34e46ab8d4e8be301541f482b7165916c602a83e9165a0c4c6788b2f0086011c01e8c7f0817347c15d8cb28627331c2ff85fd08160f7c1dd92b725f608f42d885b306da0c4c3ff85f119aa34e413e8d4b04fe322c6be86bf191d33562ff85fd07be0eec95382af0c6618d46a8839f17361bf45c945f1998e17fc2fe840b07be0eec02a92b725f616c42d9836d0ffe17c450e834519aa2cbc346879c99ab010c01e8cd519c20a241588c7699c30ac46664cd599160a246be4cc7a54e335469186fd198e102c1f480550bfe17f42d785b10c6a16cc2d08ba9083a0eec6ba82b119c23312691c3e90c662e8420e92f499ab102c6dd92bb083634ba663c3e900aa2cb420e8cc6943b1a7c3438a1c998f015466a440b80aa358c69186d50542002c05192670816351466382bf19ab4a9c6dd86330c6a2cc437e8b38881b335415f8d50881710346918d630ffe015436a82a10016499c05184210815348e20684211ac601546918d2d0ffe34541628cb30146010c66fccdf05411ffe02a86350c6e2b9c59c87ff07e2417c5954cd186860ee265bc29d053e002c66f45818b0232dc1608cd09ac7015480e4d159a5a0b0468a4d5b85420ef26abc0a31c7d352e15782c11b013506370866a9a6b347c15b8d149a330a841dd4d0b80ba022a67fc65b054133ce00780e099e31a3434892d299db33b46a582651ac533b6139827f1a6933a63488b2e99c333846db84511aea0abc6a28ce58086499a670c2b3058235d46a280a30546010c66fc653165d3376051829c995b1a1c8104cab827a08ba205c40b196532a634f825c994b1cb41864ca1992e330415b8cb6992f0afc15d8d3c9927004c1504c8f8d3e1a0496a4c878d0e31e263fc6310b6618dc2d092ac98f300f45974581857e1602419c4c914fd205632d86f28b030b146a7440d80aa0bfa205c2bf1a290fa620892bc87c707cc2bb8a8086bb1a7c81f4261a40208ca12cc2591a7a09946ab425984d609dc69a42578d3e057602e826080ab057412b86370c6a103402a82591a31095e02a825702ba0b942ff85fd0be2356c95b83b907760d1496b425984ba096c34f805d07d1057612b85fd0b6216cc2f8815d08160964167841f06da0d143ce425980aa05741f1825908164a9c1ae82e5194a321c2088257049609241538329102a0a0c2c04815847617fc2fd805d0d7e097c045865f027a02c420f92da8b03322c365809d052220743f983d7073e0e8c64b835f19250d761ae82830b01102e02a83e3050a0a0c63f43e380aa057468c92fa84b3057412b85b10b66168412c92fb06de0d0c20f81d084b301542d985a104b20754036828518fd0d761428dd684b3057412b85b10b6620540ae822300aa0b9465282570b6616840e9805d04be1a7c12c82cd25564ad41428d7d073e107c6da4259850a3334685811103e626a20aec05508320d741aa82570496092411d8055054e0ca431a863707c6102c95d92d907360a5c14c83d7105e20940ae825925aa1d2c97b415d84be197c34f802502ba0c1c1428daa87c716c42d9905f06da0f8c1898285050636d464b86bf25d10d762d885b306e20dbc96c92ba84af01541728e3480ab015495e41f58d46097202ad2cd08220a9c194805503ea33a471a92a71b3e0d746cb8289191e017412d82571ade0b3c3868d9a902b0d0c20f836c86bb07d49538d9f1c6a4b34674805508220a9c19485b10b661a7c12e825f00ba323c12b92a9012e00a408787cd03e633fc1a1835d06d91f361ee80c30fb620ca1aec1f52581095e449881d0fe60f5c1cf83a31b1a0d7c6c541f580aa08f496683290c66)) (q (ReplayFast.packedGroup 6 0x460a236d3c9070a490c30a93c50b9a18fc43d8839277a420c1ca846d1826303c8ca84330a6205b4799c6b308fa01b40e6446da48618549e285cd0c7e21ec41c863508d64ef484183950c5e06bc3b68f3300da1aec9e68c430d5e30ec23d847d1a4e114c2cc85970b7611b40e485771d854f362e685310d5a11f42198ba29e670e545cf86150b9a18fc43c87fb277a07340b692af210611ac0c3844b0d5a11ac35d8e031e660a0c2658e80a4874f149de839521064f340e6806d0b9a11ac61d86ad1592490c43d883908fa10cc56653cd82da2b248ca8acca78b4efc1c293bd0112176c8d193c4a7970f2c59653c9872a2e929e3c1a90302073a9e2c39516f94f0e0b9857ca7830e1460953bf872a2e729dec395073228aa9ddc0a501c14ee6832858d0ba6406a61dc53d0a6e30ea9dbc68b20494ed6175932ea7670e641c78a3ca7630e5454753af82ce4eb60238196a75701b423d53a981aa05428f8c53d087122b645691f111694e9e5b289f4a74b18e43dc53a38b0e440c83253718c4e03543789370a743011c807539fa2964e76562879ca6c30e2c9b0539b8a7a3cda953c181254d042e0a8815b0a9a042a9ccc385151501362ed818900994e5e1c78a88a3e33fe418f91f0a72b06bc3b6840306e6469c31a87890ace18942ea8d390b7640ec35084690a1218321b9c241047a0dca9c9c19b21214e469c883c507822a929c8cbdd079e2af214dc7530535462e3a4918aa71f1ebc795538d8d5e0bd4392538b848208fc1da50a38ea6428a83bc62520ed4e26036816d03994e1e04485db234546ce82e8ba488db170c2b18775236622b445a8869063e11b431e538581f240ea559c38515651a26345868910fd2f4e1c28bd2a70701040c8485d90ba202c0fd48c18a922302616c53d0a5630b262dc53d0a56316a9c0c8c510a21dd2981c1af039a465c981537f8aa610f4276474d8e9a452a9bec2fb08454dee02c8024a3e347c489d52a783d64a9a8c9d19309d93d0e35d8f431d8607cc2bb8e631e6613848cc53798aaa203a66fc04301460b3466f5377819a054a7fbcff703fd4dd603f80cb02ad4dce32b8024a6e312bc2a484eea6df19cc119536d852e0ef2221c67f0465013622188bb244248ec026536b904608e29adc87726b60eda9b4c0d509e54d9e21e85d3208e020424d53658df641d29b1c55321f147ee30f854723f643829b0c39714494d7e2ec864aa6bb40ec306535b8bc618fa9acc66d0b75185e299861690970e1460646178c2e10cc356884a9baf06b46eb5357a6ae1832886c76f2219037616680dca69f22ec0e9534d8eda100c8d344498d161122425c5cd1095222639c86e31fa5152e22e854b0bae222424c868f269a1e728d9c5c323654ab63ae83f10efa44ec4628851219f0cec3ba4fdf85de4ab2457c533219d219680d934f0899212e2bc88651fc2212c4578fdea6af1e347f983bb26ab1b7c25d53538a463f6a3ddc0e90f754d4641c84788537174414d5047885a411a9a7c68b05b922262a5845d0bae222470c534d8d161a0424c534b8d763cda9a4c6e509a93fde7fb8122a68f1a0435a53458e9e419295dc1091ff24aea7eac54d1fa94d0e36c879ca6832164432533f80864bf299ec65f0cd21dc495a533b8cae197c35a4d758cbe10b4332842f1ae94ce632c86610d6d4cde909879ca66b027c02c8100a6670dc41b487690649461602591848bdf16742f750198ca64062998c04704a54cbe3728726a65b1cec327532b892a1aea994c04704a949ce939834ca64f027c080532582ce0c92991c6590cce1bca990d1ef207d019e12f806706d94c7e05782a49baf11846eb52038caa480a98ec6d505454c6e11d823f05b5135e120831b07a9134e26985df09ad4c667fc913aa0ef1d4c83b49e985ee27a298bc16707711406280860c94330e6450c53158d1a094a989c5a50b4e0db2988c0ed09f14c3e348930d85a64082985cec5037a3812984c35f064d4c1e2d0860ca60b1a24345858c98bf170c2e68c5ea60749d484653018a3e490a12ac68d04a9037605180dca5ff0a5c1dd52fd8d22094a97dcbcf07e22e5a97bc4650a313ede3ae8fb6a5eb18cc22e8dd6a5e71724309873f22594bae12482e29f373e6c7cc52e987e244f28b9c49f22e61272972c1fb01ca146296dc45d01e94b6601c842306e204fc96bc05d011944b62988433225a18f296ac5150a3211742af4ff38c6a1e347f983baa0ef41942e99076a427194c90952d384760d2a220c5d308814b36348879ca5831b8c39c879ca33b22ec0e74fb7833e42b27d8c6ad236138662eb854b1c313b667db8ed90aee3ec22f0c5e123394aee89d85ed21d54ae67b182af1f1137666cc8dcf0e2a37627cdc7731f354ade151865304a94ad621685690b754ab63728722a55718d42b386250f060292065c0cb01a20092887c5d50306443a954d03f0d022052953c31502d54a8e74a85771ca105ae0d4816a9ebb3d741608fa4a50b167c2d681d0a32f16948cb5275848208f41b750c58b464312934c46100d5358e0448d9b1ac5499e250849b0d0a40924f3c53b0a6e14844f348ff920623fc012526386a60d2c3988326a45306b404181cea273153489c52018bae152c32551fb8b46192a8f5c54f0c96168c2d385130c1208328f2c61723c9479e11e92d4a39318548ed50878b82) (ReplayFast.packedGroup 6 0x42ce85981e51b6d2cc659887090dfa3c6a82dc6d520b549465b287b5167148a630a8874a42b4b9c0ea48ab843206bc7f28087115547b630a863e80cf0da432e876900cd47ae0dc836ca3cb066c2db92e492df2154084896ea34b0bcc8ea50b98c8210e42ef91a48b1f42e443b858ea3af087c8f551b98b7e47b20b5c1eb02d515e62df857898bf172462f51b38b8247928d8c6df263d45962e691b0a2af14848dc47fd8c321ff283ec56724a11eee2e6907c899f148426747a785ee1ac4092847b01ca114c2cb91650a311e8e07387ba83c7078c7fc81090efa1e8a2f1c6a30e65163e076852d0f4e10e42f185df0b1e07fc8ab9310a34b164c42e519b8bc6190242ec0ed10ba13ea86bd0d708f535160b688808f4f14b432090b910ed1e960848ff90f4a1e9c2f68d44900320043204eb3a03a4ca43ce44d7863a135a724ce4902363aca740c4751d0145f639c8880a2ef12bc97b4c178a7a305a645c5cb033e0fcc3b291db1916178c1db5175a33623227d8c5bf1f6141d633b9074a173215408480ed040207fc2cc90b8915b172445651499916067c2e4875d25764d6a88dc19b03a543562a692daa13f14dc0e74ff188663fc206ec04301b9423e2ed921503a5421e9cf874b0cd61d449cf50678ad2475a7eec54308713ec639c91ec93bb14f42a189dc9efb1ab438f4f3389e213cc257855c82d70c6c0b54d8584824b4a674c0831fcd314e2a48c4f895e145261ec6f10f3915e63088578982318cc84f4bed90aa04242f685e922f92f4e076917692df03b44b74ab385e24cba4b7d1750b3213f2430c2f10e4d15f62578545233d11b625380ed22f9073e35793b483934ef4236905d279207241ca8bd3072a073c356846b0d7607242e6846d277a41740d7857d0a364ec430a863d0f7234a4693887b0eda21845d1819916d521862e685d520ce46922bec1cf0d5a11ac35d939a89b338ec7b782671ef907269de846d20ba0e545d2857d00da072423681cf0b9a11ac1ca84d90d761ab430a863f10f620e429e8f3721aa15245f6457da77a11b482e93c903924ef484181cf0b9a11b482e839509b2185431f88790ff607340b692af0c2a173431f88791fc2189c3dc8783278215f439c879d0dc61bc462182bb165913660e48395156507269de846d20ba0e545d293bd09b2021403681af2106073c2e6846b08da189c82e83951822185431f887b10721ee43b690b724ea21840e4851b0a921ab486a8ba0839302148c9842f0c1212cc0e4486181aa30f459683cb12dd0726430908d0392446a61ec0b301aa03345f3816d26060c441a58ce9069d30469de84d9010a01b42369083039e17342358627072a2b3430886b30a7a18ec43d883921aa11ec56584530a92304226cd3bd08da0e548d993b103b64ef40e68187030205b48d185a10b3e304c0d7846d2106073c2e6846b0c4e41741ca81f90c2a2f9c31f80b310ee21e40848fe1187a2e8c2be873909b1310e3568e8089b3189c3dc8783216e1e7437886ed09b22cb4597860d05620afc0f780ad1dbd30f693a81532326039421784b303fe00941ef92b297cf18547ee92ae8c2f423c2be41cf839e11b49df8553277a185c5f341cf839e0e549de91b308d9073e61e81db277a4efc044846d0aa6172430a863f10ee21e408487fb039e05b495780b302a603949c981fa839f02242ed93c70aa6361491481cf218a066c250849b03f64ce421f80e526ee009261ed3bd277e0e5404485db23462aca60bc52b1879304625791930252144a5f3c5db0112073484885b70352126c21f819690c3468c64d808500fe060401284b3019a464a30bd3bd08da17549df808920c610f49b1446da77a0e543178f3317ce4bcc2e6846d188a310c31085d90f66192c2b18c490a36153c3ae8c4108aa1bf47d8914888db4ef423685d925e61ecc310864b0a36153c1ca861710c246e45f6c385182121861c28c168c2f4bcc5f393bd072a11b431085d90f66192c28d854f0c2e1ab48dc8c4b2346326c036816d210d185e6298c4f19361acc22a816d10c111b69798be71e660e542368bed18a21cfc30b52f3872a4d0c31092f2a0ff16b40d6907e97cf0e549de8f33071e2f9a9e6c4630b754bce35e8b9c97cf1754312908317da2f9c3d986bd101e2fc45f2851b0a9e46e45f44f33a79a18e49a1846d277a0e5479992f318862b240ccc19914814bce1ca93bd0c7211b49a193cd1e664bcc5d14f338b922f9c5f585310c264654219863d02da21ec41c8f32a79b4f3431c846d072a2f4e1c78bd2a79b0e549de863926861ee42ea81af0ace172431a876d0b76114c35693cd1592185431f887b0a7a46929e6c5c90a62184c31e887b234b20e42ea91a508f545a637e91691f9d4f168f786b6a6871ee49e48395277a4d0c0448b9ca6874d0c1ca8b9ea68711b430985c90f064ef41ca93cd039a304c9a193c52122066c0d48ab303b6065c31f8041009221dc43e92150a6e042444d86a903fa07ec1ef80e50f62054437a82e50e494d0e9de93cd039a05b460986130b921e0c1ca86250baa07540cd884b1566076c31f887710f221f408487fb113607f40fd92af07be039405987b102a2054c37a82e50a361c9439186a90dc64d0c90a53cd88da4ef41ca81af21224f161c78be4a4872dac8c1c3c9171946068c0863c88db11b43dc4c138b4a)))) (q (q (q (ReplayFast.packedGroup 6 0xaf419d8b2f201e3c1c77e86510ee650d475d83431dfe1cb43a088a11152208c82b82731de24f4c21b8003005a4f246fd835502b94f4e37194391e060a9ca1082bd1dfa12f426293d31e0950d66568f07006a50d2a1dc2a70d222cbc0219420a08700d48215439a8663b7ca1bc2a720053b56a198edf0dc60a9c76a8f07195a508276aced5051237eaa1ad0031e0619dc021930f201e3c341948577208620fc80587730e8d3b5676a82bd1df93b56a198edf054e00f43719421027e3b52a19c6e3285950c600980d89dab3b5406c4ca582be3292a10d4211cb60acc732542f9dbe0acc7754f358aee3cd2a16c2c1055e3c22a15c03f237950a615882bf1dbd509e56e80bd139550961588f06a8473d1c3b98f3ea8430b141588f089197202c46582bb0552396a465c80b1dfa0ac472e480b854e037a3e4c577006a057c39683350f91201e11281c88fcf202c465880710b203b437e87e6a47b012c91e541fa0de182c8ac53dd846208bc0d59142a04f409c2dd5265a7ba47428d2c7652439452e93291a48bbf17243ae85e90bbe1fd26aacd8906b235526eac7110e32375227cc4a709f11e163c2914aa28f451c27b41bf82e615ea0d0c051034206faa0ec19f03b60fac1db541b85f6506610e8422a78718649e147fd82e617143fe537f85ca108a41ac61902e607da1fac7c1106a0fd29a9c61b01764d4a9b3c6250c1943660368fe685d30ba486c5319a5e61902236c46d0ff1217e98c885ea157156c933443f887e18242fc85530d4e4dfc89a816512de03349b390aaa82f16d424d443f8c1217e42a9843f01a613b28c8c6270de24642a0ac5070e1138663d98e190e114b4e0d592d2a78b1a1c9e252db8d224b6a243c5bb090e075295dc241047a0da27c8c67125753d360f4878d080a0eea121c2431e9a09d426c424384860a0426c4e239f2211d4711443d8c4610f42755413a3fe0b6c5965411861e0fdc6f983b5069a503e8028422a81b3ffc36a8195054543f635790fca817043c0df54098142036aa03c241047e0efaa02c56b06494bb602e92eca8070be44e7540185ee277a9ffc2f505d62cb29fec0ab020941fe72e810f1bf9402680480c899e318d467849e58d622792130c2c30cf20982280c1a920fd082e1058500966b2cd4598d3fd142e2cc411390b0a7fb0e6459b4b318c422cdc3d987b716614fee07d9294a7f33edc5cb53f783ce08329c0c75d27024ba29fac3a706c54fce5cb83cb15314fc60b38fbb07ee0c929f7c083010e4bfe012903b25fd43de10b90f6a7db189c3788fd29b7706ac10d8dbaa7d721547fc8fcf0b2e1e829f4c75d11314f9e0d7836ca7cb16949c953e38ca61ada9efc19703a54b4e10d85d927be4b4a9f0c06904bd4f7e9c9820ea7bb4ca443b53db835a020c7f251cfa39e1ec29e5c0cf01ae0092426c42510994c161e293caa0cb4c142c6906509ce174c8b053d98f5e1c229ebc4b90dc2182c0584d418ad215ac30086031a813b2619c833b1d91403633d900ca5931b1c96453d5854e1bca806c577208640343a353d3828e037a9e8c5db22193c061ce83a31e013da636382929dab004c005808c86630cc419e833f065e3b52198d3d106620d047b453d19d9a0ccc76753cf82263972938d271058a0acc73653c98e5a0c2a3f0c0f10fc2207a9a0c5db208e0094041849a89f346cc9a084f8a78f012427652e183ca0832236c8550212076c23647a98a9e1ea28d5c1ad042e03dc10651358112176c311843d0d4e154c026849b0306411c0669134a2d307448d581cc82f7057c0bd50b9868e3eea641c52122d119660b281ee82170bec11180891fca06a432c81ad1ac6032c0a881af21720734641810b0016029c054819708460b6c16f83430f6a1e5497053c18c22184c30a8adca77f1ed45724c839906196604482fb047608f4330865927631adc1344c839ac6088c044910f1906032c11181ad21214c8630a92af0ff621e43204c838112088c17d81510bb63e5c312804d2106443c2b3825305c60b6c0548025035a018c641932104d14e6e111808903991af610f86bca1134224979d2650245469e3c68c11095e16ac2778507234d475e8eb92f297b31d743b08bd891331724356863b11321dd29c9c1d503a2016401d9298a6e708ec9b98252a6ef00f43438252a33b17540c4919ca6c7034c0ad535b835640d4106815903ca423296dc349266139d696d8e74a6af10140f4878d0c6a4d5a23dc5930b3211ea900c1e90f1a41ac89f83baa15f17548574b31965a0bfc17a86af16623c5c90086ba82fb07cc0be5251966a2ca459b925115cd1b7636e82a2a6870cac19b8f68a65f172421c532990aa3fe43f3531f8a2214542328100a623004c12f5303805e07cc06152f7812e031a979cee1050a3ba2972c38d071e288296dc2b705820afc7484e759cea0af41628e6e9ceb3d8c15d8e74a3af09dc13f8f169dcb3bbc75c85771dc9466e35291b4a1771b7414f50b9835608647f248bd8a8a22f2844c6130a7219024b7c165031d21763b687b08fcf13f427d8597228d1ea607d91d7043e17d42fc85130b6e083227fc52d12de21dc8cd90b8840308040ff85990b3617ac2f684ff21121ea20fdc4a70a4603b430d80bb03b607ec42e8803100e20dc3f390baa5a706ac10d8212a57711d421b52b3859e0952598cb311671) (ReplayFast.packedGroup 6 0x238a47ed041071623f2833c94310de21e47f090bd20ce410449250678c6e4cf40d5946911c923a62e4863712fa24244c0930110f23f8485e895b20824cf40d5946911d1264e21785691b8d26369ee921689fb254c2e484fd131a46024b3c8770c79257e20281e9003e00640d590f7285d24363c6906712a610bc2b48dc70c4a473c486899310de21e47f090bd12be41041c28966a39f1e3420281e90cca197ca328707239d51a61c3839712c5519e4b2838711d551964a089530b924c0444187e910ee215428f878d085e15a46e3863901ca36d490586f520d645642d285b91f8a51944bd890b12ca0e1c7e588eb21ee237aa32c42b085a519409c8131093551962ad9459046113f64a0898d241613f422a898a932318c421785690c422642a31c0031e3125ce48280bb12e551860448fe6a7d70a1413f8e0ca527184c253929327d61e8443b85910c7949c60c89270a28f1bf48a3545fa85a24c29e1c94311ca16fc9e187390676420449252718dfa3b1c93888e4900324e447d892d17ae14ac4004f418dfa1ac47a0545d8ab6394aa2dc01f00320414854542da85a254aa2ac31f248150b647d9455285a18544a085c90a5618f443b8ff928ae1ed44ac54598bb610ac2168d9b0931515e3be9152a8ab51544a54edb8c923b6aa2ac7b72859514e1c38966a897174c7c5c62508560044011944b0b0d3d6e7c582b71eb53d567c282b71ea9514610b944f83564242a26c99d28662ef2a25d44b10fd3ade0768eb6998f10ac0088023198e1874a25c753031d3ab67a08ead0dfa03b4470544792a6072448a542da85a24e2a21c569085a17546785379843e4de2a1cc639045950ce2158011085e007c30f855109da13ac37880d8a85f041410a527182e6250a896c5bf22593c7e7808f1e8a4b149446f4d3d9a7a49c29a1c33b268545d68ba90e6a31b46348db523d81da48f2267c9131336133c4c7542d878a23ea91cc78920cf18dc0f49066a45348e49a6458b8baa162a8d2c65f0032097a8b7d42d285d43d631b81b725692eae0ed916f236d251e312887e9253051406f485f8eda1ee21ffcfe50bb643d21bbd4430f6e251c1bb83f907fa0ffc1ef89292106217ca198b9690bf2eac42f8b7a97572eac91486150b92150c31e88771ff244f4a1c4bab95160dec5444929a88e24a45d58a2892530f7c7fe892923493ff61c38b7a925344f47fe8928a88f2e1c1c38a34928f510c3db837707f20ff41ff8b99179a273c5c48bd121ce232418f8fbf146e420c4a3544387fa0ffca218db79b6e2e2aa21d443288e0ddc1fc83fd289a512c5c4544d8a86273aa25d44b21ce2e62a25c8c9063e47445e4544987962ca2a23d443288b1edc5e64ffd9ffa3efaa21c7b7288a0fe41fe9443070a2deaa22c5c90b862f1aa21c3df227a232418f87b706ee510c5e38fdd1395510e1bb83fd28860e144e1544387be44f4464831f0f6e0ff4a2291d12886186454c54458a865102a21c3df227a232418f87b707fa18f4a20c385170d50fe1e48b76a87b04446ef543b9bf60e8c6ff4a2d80ea01e45165099831642629adc77d26b550e63e28a9ca6b744ec7fe9244a4530f244e04bab944e2eac51c51a597160e1c5e84bab93e248a451b4929938626a491489ce8f5339dc1328e6e86ef0ddc3d483fd0f6e2e1c1c38bcc86ef1ea41bb87b714691fd65cd87c587922de23d4c3f90f520ddc1ff8385146e2e645e88c8f1535094686882508f530ff45c4837707fa289c1ff8b8b07f22dec3be83df2276232418f8e3315150dde1fc83fd07fe0f7c1bb87f50f5224a45d58b7b17162e24496877d0eba170c85985d90f8a2e1a5d5c7a906ee0fe41ef8bab0c2216fc9ad91a5286b0e145cc535b87fe36de1c28bd097571edc1c28bcc92530ff44948385129d1fd61fc83fd0fea2dec5cc885f86f62da23fac37707fa0ffc1ef87f517162e245b3877d1516217c85e47f58fea251e5bb83c915351fd61bd87f512771edc5ba47f586ee0dec544861907fe21d45bc4377928e08740d5903507f20ff41ff83df0f5224ec2e38377170a2f2c5ca87650efa1fd430a8a9686ef08740d5903507f20ff42ea81d103162eac459892906ee24825d5c93111f60f24492493ba12224ec49e88b31759251e10e81ab206a1edc4a3894b11662f1a34bc3c916e919d611a86970ce91ea63d48db7035608745d54db78a3606ac10e83ff01f6083430481e50a2614542d1842d08c636dc33387048f53146c10e94350f5203ec4a3894b083a4d6aa1ac1ab043a42443db8baf0a4e2f025d5d0910a5614f45d5543396ea0f2454c51e3a3c60a843318322a7a7189c60852658a561bf4932523388aa149c37e923322891e163a58784a7931ab47a052159ed60dc23f3c769063a0db22c5c18b0b15173e1878df306da1dbc90a42018a5e0fac37e87e701da0802236c1db08da428203bc5cf00ed48f605d8e44a33748ec8fc50b98412041a809d01323351cc639890b89f233bdc13f8edc9de319743b7832506d93b560168f9099ab154c2774b5984f23b725a9c4df23792d3e12e92f904b6197c00484a29153007c01181ef20cd01ee03d817319a91f8692f923d201d13d627a852516b113d65a9851f169d0a5604e84f50fc20a52450c5d510fd000e15986e328663b7c76a846b28723c0c33b943b1e1a0a9ca108043195a)) (q (ReplayFast.packedGroup 6 0x36c49e801f12a61ad435685450432376c79682a512620e7c783454587322392091c2f102450e5e008801f0032040417cc7b51249036e46982f712a600444a588d30a864cbc44187e911f61ed401186650cbe1c14492857d01ca3f2449f4011929624e44a988fb0c2a036c49e8011072e239206dc94b11a6150c49c8953265e21f444d82f9004610bc21686ad0e4a1bd428c80e511b5004647d895305f2234c0118011003e51642a2893f01b6366c18180bb0d5e3a3a4afd38d12a50be649c82f911a5257623a824692b700d480642618062098247fc405240105f6017817c90a714cc47f458f8552163a3e4c5bf10a5171633d87c8837f17140df49438c2644b2156c2ad25910cd619a8ca4825304a499a49418cf6410a3b4c78f0ed124966ba802292273604011490d85a632b2485c2d919c924260579354920b189c84349038c4e4e7a1ead2bb07a9152e310854a91ff170c7f848ef8a5e2f4a30bc5c30c2d23b629d8ab291d707b47f948e98b8e47c23b4c7692315239e9b093b291c318548c648df8a72422246dd14b10e1234636386e7a0ae224437348cd808a16c427392252379215e3d79414901320247e882850506386a404c26b04e609c47164807900e099413582731ec1201e403827704fe3de2403cf4b050a3d3a251c23f0016007c05484a29003093c807865300160a8a381cf3909963cc2334d2870cd21c4438a8f3e8cd33c643868f168c5706dc999458f8d960e8c14744ff9f8a16e483544fd87f203ec90b44cf832e00940d688b2816f186405b817703ed0f9e72882b71c99008ea2f80230f6a18ac27e84cf12a625040e483e7130a242446e85c909fe03b489586f5034e4d344b143e7a8be008c3da862b099e13f44a986650392250432f88d30a5e1c1c9a6894b0b1e0f9c49640239282254c26784fd0c56199432f870311f625644a586fd0022008c2e491ed09fe21dc42a8ff92466234c49e8d63289649c2315c4fd0cca197c3d987030c56133c0fc89531282007c00c87b713121bf40e4810311ba03b4757462b899e254c4a0862b0822244c0e4820111a118ae26784110cca197c381863903f2254c4a08011003e00640e481030c5650cc06d866911c248f4a2646698402234a315c41103924cec75686ad131e080446f44fd8c5613f43d9894a89fb199432f870310ae18ac27e945f099e254c4a086690dfa2674324894112a6133ca2f84fd0c56215c332865f0e0619a437e899d122607e4008802310024cec4c785270d5a20244038cc711e206444cd81731dad202626781f91282007c00c81031d6e2382334c1f91012267432486691002263a404c75d07d6080490388c910121d740fc87b90c92264433481d903fa43ac2cc8c83100223ac46f905d1315215e31584fd099e07e44a989410cca197c4c287b313121c0c37e86490cd225ec400cd8b28b208a2334c46b0a4e1ab499d8fb28c5713f4a2f84cf03f2254c4a086390b9250e43dc852b087221e47f0862b121219a43c0c38512c51dc644287808cd342dca21895b217a2602315c95328be13f431c87b90022008c00f8019070218ac91488fe8c57133c27e863912821ee430a88012452517a091c0b9024513f63db894b0cca197ca2f87b50e06133c4a989410b9213f447282230a5610e443b810910aa18ac4708d1f09fd18ae2958bd311a513f62e487b50376067c27e8f8b289618ac8f6839110ee21547fc866912c239041c3896a8cd32d9491989651c822572315d33b0c564a0c489890b0dfa1d7422a85251ba6167227ec1bb0022008c0c888fb037617248f688791fc24f0c4968b6512b1133e27e942d0cd2239c48284cf12ee331c4ba81730022008c0c88941122a1ecc4bc86650cbe1c0c37e8ec7043e3b6c29788da8cd31dc448a81e9132113f648a8637035613f433487710bb243c499e4771899e252a334c91512be13f648a84cf285a25dc3d98621128250b44bc86fd0cca197c3818953035618dc2ec92b50cd21dc410d864b10ae13f464d48578356176410d801f00320834082813522fd13f627e897126764f22292c857118a48ca27ec6bd21fe236c7dc89731ccd133e48a88e9285a133c6ed8930899f50b449888cd12a617244a0842f0ad2007c00c83f909fa087447e8525087221dc08290a92286519c0cd88ed1b8e1ed44cb84cf11c923b622a85c90c561d74434856312851496296852491c721fc1a4858691af0d0c1a2858c89fb23341fc921701ca23f44a0842f0ad2371c3da93c11a3e13f2466d45f119a0fe410e921720e6169c6cd842b085a126409a849e919b517c47e89410a56517c46688d728b60e0c48148d7a8be516c46689530022008c0c888e3070e235a471c63928b6254c21785691b8e514c008801f01b6254c05d855b1ca605cc4b448cd921a517c31c8941002210bc2b48023003e233429688fd11de474443c8dc7106e23b406d819111c64d4c05d857728b92436a2f88fd28be254c4728925043a2434a2d8968921b254c2e4885328b62432492ce37124a25a61c38968924b38dc2e48853121b0e1c481485382e6214a474c91528be23a447ec625247123a621785691b8e23a449f89530b922504980887710aa23f449690a901ca36d4820890d11ca0e44492490d8bb624f247ec38512a523a64c9890d12a6250431b88e920ce23f499e81ab072e) (ReplayFast.packedGroup 6 0xa3614682f304d6359a179c28d05e60d1415580990516159c963881f0fb61c541358cf91ad6358401781f308760ebc0644305855640da179c2ab05160b9405982db04ee40dc67b428d88320a32148c67d04650a36113828d0d3e0a441798d0e85230ca420a83050736191414887151b5119162b5856d0c890c1619488a2851b089c194828d060a0e6c45146459b5e4c246dc4305855602641488daf258e207c3ed930302364b9c648429183e60ca420a802f05560264145856b0ace15b4193835f1b724b1c40f87db04ee4c0c06487151a86046c25e8db3068a32548c28dbd052236c2146c2270ad615b46808305064e0a341af839f1a050c161138d01061e0972146cd0f044e340414583290ace09dc38a8cf71a120d14688864508764a6c68242278556026419483a3051a10641138d0f11164b1a113c3a30c0a02cc301828b060a0ef414684191b0a0d3c15582e519ea089c34c8953850a3422113c7390ace20844a982df1692026c44082271695254e2b58569165a504c12591c105bd0bce38a8d08851b0ca41558099051a228c40f82f325a120862b5856923851b46104822c8ceb1fbc0bd43af875e3572322c4190506228c63d443b85221a1c141826b0f7a3212148c2910aee159c0f98a96852308ec21d894b190e0b54153867b084a08d404c82370522131c3228d9d19fa364c3658343092a36249a383a30e5a1a5436882928c8b191464382a70cea0d0c9958d068ceb08d404c92df258e206c41086cb046e19d4396826b1ab119d644286750d2a357c24a93468c8b08ec4a5932b1b950a4611d843b1296321c16a82a7007a19ec0198431046a026405983290c0217cc14883430c8a13b424a93470d3e254c3eb87d5104a20649638daf1ace0e8c8184953818e0434048808d038e016468e893d8222336a148c0330132343c67e86cb0522206c40f883d0fb610dc063846b021a0444046805919b1191611d843b1296321c153867b006608d404c86050c060d0c1de8645074636bc36582911036207c41e87db086e031c235810d0122071c6904645854e19ec01980990c0216a435d846b092a10dc288883b108630c440c87dd0526031c365852f1b9510ee64382a7007a02cc11a82df0876191426582a70cf600cc4688901886e1f3623586ba8c8b02cc2f984310c0213c411a86050c06159c2d585ad1a1a0d0c1de92df1b5a0dbc6b283a306b2301c6028433098e300c24a8dc8887717cc05984310c0213c42b3859f02da15dc21d81f315ba131c6e4814d092a02443229168887715dc33d84cb11a210ea1d7c4bd230908d63e682351ada0ebc13592df1aa51f3611a8d6d050632222bfc5670ada16b42cf93de875f08d46b682851af50d862b3856d275908d649e8d37075e0b544808d87067608d464482d3197600a4153823b0c0216ac2d682710512354c6bd902d0d3e1a1c6718d41021e025c1b08ca904be0024129857f1ae60db420983430f9a07cc67d457f8afe1ebc89c8708920308d4644893d1a6e0ebc1698cbb00520a9c2d6859f25b633ec0e9833903e606f44f9834504e20a246b88d531af605ec81687f119c61f640878952875f08d4644893d1a6e09c41448d53143a35ea11ac93d1a6e08ec30085670be608d449c8cbb120233ec1d78c79190e400c34686911af635dc2788d7f1b0e1dcc2bb84cb18d10ebe11a8059127a34dc01e81330116240494283af1ae633ec11d89391976181430185ab0b5a0eec0f9895f25fa0d146b8836d06ae0e74558495f927a257c69b4901846a0164099845b1a3508d649e8d3712c224f469b823525b6257a11acce3127a34dc01e823b0c0a18042b485670ada16ac2d68cfb12c60a9c16982d5197602c46bf8097005e07cc012804f00ba354c11a896525fa0d141b78d7106b2057c48087c104e61f5c6bd80c92536132c6bb49658c0617cc3ce4963927a34dc4b0cc79190e19446bd827325ce354a4afc6030be60b543ce4959807e4eda4a9c0972605252e34c894a927b24f413b8d6c929715ac2b48681238124fe3678706927b09946a9893d1b064b2c49f493d84ca354c49e8d7b0d3e4b9c49fc27d191124f649e8d1b0606053c3898d78927b108468d4939807215a42b6809f26f524c667e81bd191924b62cf9306922b245416282b31cf5245674882b11f110bf615382fc9227406c96d887e91f7092c1a648e58ca2194c38248db8992370a469c019003e040232bc6330b52142c30646458c92157a2a2c339066e0cec76743af883604dc18143ad875e0eb220bc16703210e5e9518e8a81b707a48df401181b61ecc00840db8022036c3db893881b700444898023085a10bc332865f0e0a144400c801f124a040447d864524720e5a008c94b0022008c32b80e501f624542a280230022195c07d891501ca252c06d8939085e10b447d81db12a6511c437813910ee21f428894590212226c37a893d03fe14f435684170e49195e00880db1272252c2178023085a144c28d85190dea44e449e88e910fa226c4af4397878a24c206dc0111296008c21780db122a0e5c2a691391a5e03942a2c8e50b96067c89588fa872f036c48a80110cbe19944a58023085e10b449e85c70f6a1c1449289590a2204ec09c8549127e184c8ed91c7125a24c417cc3f70845036e008802301f60be2008c011072e0ddc32f86570cca))) (q (q (ReplayFast.packedGroup 6 0x47645974b51857e3b2a27ac4f516ba2d5c2988b50852b1b2c14a43dd87ba006c0058625245e16342e991bc99c741b4832401d803a33ca660d2fb15fd32f68fe82bb05523a1a5a2cb4519820ac46b74b4585520aec65e4915922a0aa415e82bb1d092d0600d800d01c12cee01c80e095d3159c9b34a7b96822d1453d8b3b21ca2ba266cc29d053e004c00d865b0cc6097c1928368998f4aec9fd8cbb804643ea652c5d51929134e299843309a5328e0018f08993b02b41064c958c4a3fa48cd89468b1b18942c64c8982d207ba641c00d02d2414a640c6a518f747bc4034c698036003406c4c3d8016494a618c6912389301e2d685ab06d930163da8a9c98070b9409081151c91287634f92e714392f4e7c8827304ca3ba25a5c06d24c12d2635890dc95bb150c8e98fbe9567150c9798fbe94ff0f5c80f8f68949339042e7c1af0b9d28760d78fe50d7525ce6f9934d061e1a8c4b949a78eda06dc1b8899da83e3dac10949978a861c9a4c9c18b0399264635292e6931f07a41dd473193161cc44c48ec9001a4a7a398c98b27e21cc432a933112f125c64c5897112f209344c0497192e2262e195898b066e0cec77192db1e51262e19c8ebe93133b2497e898090b703f442d4985876a447c1dd4981866e0ce475c497986760cdc77749778c4e30f24bac60903d640f4278497384ba097c3b691ea92e325c47649007001a1c0a4b8c047264a1954129496b9e3e3c041cf8efe92d348440db82130c563bc44524963844602140e64961835a33a24afc6f10c4e3cca49ec27d05063d82480c623235923d61e78b7691e70f245b848eb8c1217e4069854901f613b401f815285d302e417448db8e160b72467c1d3039a06ac11748a382da446a429d38910a51b9e33b86e70cfd0f0645183cf07822b1a451caad078a2f8a445c70f0e2e3c6220bc193082e0d3242bc2a123960a7c0f6860c903b0e5440e4833814a1332410c29f11d60a8240ec39306fa292240ac6ed09e11f6631293448eb31d642cb911c81b7101406d4703868a4bf233fc677006610da33ec0a9020919163228119024237ba322cdfd022e3aa22b4cf151c02046c73044c98ca22052224c62709dd10ee34386b6882b189c27644098e0639821f1c545264a4d0a1eec00b22810ebe342868310fd0c16111938685e715b4a0242b98a8e12bc8a7910a851b0cec19c8880844f082409c822e82df1e5c1a940c7891a44ca061c26b0576031c0618d6502de1c446b340c3844e031c67c80c3046a159c16790031aba1e5c1f18d6a844f031c2b38d33057209ec13c8d61190a4a6c6ae8227098e4cac6af4227865234cc67c802f0cfe08cc40990571201031e06382270d3e09dc1428d48844f031c973827705063202063c0c3046a089c14680c7047e02cc30085f303e60a0c98882f3194e0a1465182ab09e232642658a9285e715a42b6803d25850aae30085670be6461459e848b09dd0a3611f856b0ad21b54346866a844f0a0c34f8227050a328a113c69f0ca205bc061823505ca00f459782cf1bb21a7c0b78dd4818f05bc06182350652343c06382270ca21a7c684828718f600f459782cf0e1a3432113d2e7050631ea063c23f0ad615a42b382f319ee0ae413d82791a1231ec816869f253633646828097022219fc11988130fb6031c15586d5219105be11380c3046a1b6c11f856b0ad205bc351866b04961a440fa908124ad05be11380c3046a1b6c11f856b0ad20a34335868702dd0a3634c816e844f030c11a86db047e0b94059828d06a60b8c11388210d46201a155cd0d09963412146c0c3046a1b6c11f82e506960d4c92b830f0812201c113c56b0ad24732061c22704820a3406182ab068a25944a58952855709dc67b40c381860b94059828b05b60c12061c0b3044e0904146828b05ca15ac2b480c304960b7c367894b0cd61a8c0b7c285075d030e113834501860a3419482ab0482026414582370ace10540f9841915022cb40b78dbd0aee400c6d8416f8ace07cc54088f5005e0b9405986050c0215a42b6841f10ae24f494280b12606269c4f787d702a205bc01e90390f810bce018802f19ed09862b385a90b3e0bca061c22704820a340618d0704c2252c38e8d0885e74edc224803f09410986683871b1a19030e0f982ab016617cc14582e501860b7c30084ef14fe089c1948567050a09841a2918505e637146e6843b1b7d0bce26388da84c302642b38261098e13246a68dc31b9e4a6c13c8ca684c3159c6e28dc91a8e0984265811b1b7e4a6c64e40c3844e0904146894b01860a146e240c383e60264017811f0556030c3ec87f306520bca1d7c26b1ac1089e146822705560a2c17280b31a0207cc1d78da707ba19f416d823b0c8919f6479864592961c746d443dd9b4e02cc30085f31b5a0b7c2778832875f089c1948d01051a10546d181f3005e0aac04c80b3075e4c0c3eb87d510320f746d682ad10ae33aa1eec83d051619141ee8553097a137c6d2867d1b523b54648814b1a4119f634c934687bb0a2c17283dd1b52252c11d82db26450f76800832907ba4dbc69f43dd8d9e15ac2b4823b0d1a0f7433546458d9e0b942b58569134e233c16d824b129619ac6d483dd8d4609bc6ac43af821a04446758d2104124252146c22705560264194828d1b5e340496381f3103a1fcc179c41907b9) (ReplayFast.packedGroup 6 0xc0c2088c710b62327417f8c63036e101c3b6837319c2269c35188a50286053c12f800900260064385922b127e0b82617c7390f9116c66388c630ade16c46168d4706db318c0db84071f9a08542fc860b03ce1e140db84070eda33841b686a31fea097c3ce800900321b3c34683d4985b32741e04c1f804643d483485dc8b6310446388c63036e101c3b68c9d18c218d42b78c2d046241bc1098c1f0c0a34cc6178d6b05b61bc42d894090072483424e4d6b882235aa616cc7118c630b46a3cf6b19c130b62088c7118c606dc2038c9d18c2084c10a81e70e1630b41e890b105b604f41344c2d993a31c43b68c6303ce1c2c3048605036e15bc31a86a304be01a42dd85dd20d21c1c3678c2c9a6717749ac4c7198e232760f484050f1a104440e8e37046242a407d934d19c244441dd4c6f8d3210ea630c41118de31846318c7109fe30d409b823098c331bc2088c9d18e2101c0db86bb0606318407d922720d1327634c84110d760c0c8b68c61090241a42fa8fd298df10446378231193a318c27f8c70993b1044637823122da1f0c3438c9d18e206dc60f8c2e99c31db42038ce0993b104411884051b5531be63786870f861adc631876b20d631c61e28c0907062942637c6bb18de03ec7ea916d20d217d434c84811fa646c46174c6f98c22074631c76d080e316a61acc3520d5318634c92370f85316e3c187b098a70f145cc4c35880a16e48a14c2f9e9a30b21dfc40503d20efa616cce505ba43a2610c3c507a22d3260fc70b256232725fec015035246d25e5c2dd267e0b7a5b9c65d16e52f1e0b6917c977f05342794bad985a30bc616852718692dce331870696c703ec62948c181f623025b0c413219525ce2018972967f46ec07f8024931326245e44afd8c42192a519c0f700d52636202898c93130e541f7cba303cb2a5c51983ef1ada07945e5898914660fbc5db89cb0a7202ec57e932106722dca4c4cbcb0f6a26245198223179607941f78afd0f6a2edc30d83f7060a108c29b82fb0c8221f444d8b3f07a6073c5fe4b3f967e2d845b14afd9bb62bf45db8bad0f6a26225d6c1af07ee22fc82f90c11c8237cc111860513961a9405d8539264205b497381d2972b48fc16e4b85802243ea333c18712c50fbe5ca8a33175a07945db83ef13962e143db8667178d2e163da87b70a7602ec0f0821918de173c43c88830ff61fa4850816d039a01b409382e511550fbe5198d47175a07945db8bcb0a6e2e1463083ef11921724a2a4b858efa1e7c5db93fb170a4a4c5df4bcb8f6e2f1a5d6cb9515fa1edc6a390e5178d2e165e586fd177d2cce05d88de94934b542ad49e98c0e18241dc499b87f625ca4ccc0c1269123ae10e82fb116122fe1fb8a4891630ff421141e58f6e0792455c3770845079625e8bc703ca2a5a2c8c1e310ee3f742c985912159173e30a88be83cb173c0f28d3290eb17dc30384ec83cb1ed45db85cf146635cc0d5821903ca272c333899b133231c42a1886f11061fa447583fd1156084c63180e513d24752333c66717920f2c3be886f10ee3fe48a9861507fa4aec0d58219042600445998bbf115603fc5d688b127d20f2439c8b73030e09241a946678c2a199c43a8b848ccf35d460f41e58cce0794475cc21070a31c2333c21907fa35dc94a813b0845079610c81ab0c2a0fbc2e48c6111920c7c31e851b03ca514462d41e5a06a12bc07d80f9124a08342898c4f03ca23ac35087050cce0092630d0e717090fbe3be82190c2a307c1f78765251e513c6304d79a75607326bbc22307fa416466390550c12258c06993c69ae735cc57e4d758a8645d26b9d0e51795359e03693a89a670f145d145cf952e2e542e78d331acd35c617893189adf035c9754d679ade359c8208afc9adf2e8c5c28381179135ae1e890b09a67173c5198d33174618e46b590b70f7134ce5d18b8517ae042443b886f179126265c28bc916ca2f2a1fac3f52275173e5db8a331bb62bf469983f7035e262485b830f1c8237cc8528c070b9e417c352822313960fdc18783b521821ccc3048d6f0a322f2c5e4886f10ee042442a88ef177d35be0318f8e931334cc4c48d478f6a2f2a4c4c6151312272c2a1864110f621445e48b730b921d7435790ce93132dcc1fb822308460bec3c4862713160c6c4c48eb3187a49244bc8797242625d468c49898446258c4c44b6190f621445b08b550b92351a6b6cddb15f935ae1e78b729acf2dcc1e78ba29acb14ac9944d6390f247b2519ca3307322f226a9c73927d9351e3ae90ce9a87033486d4d33970a0e145e444fd843a13f22f3c6fd25410ba644187e905d117962f385e4922734cc4894d3f9a7e0b041628e729a7f3a9415f8f729a6f337473a4d33a036238a2f2c5e522bd34be1bb90fa92d338dc4b44913a476244c97e93b89a3f0624267406580ca16a4306865727f9239e07c84af1a110dd6473837486833b2c1a08f6691c32ab45fb8bff160a171c4704d1b8ace48849dd4cf99eaa0abc67c4d0fa5f24b8c0a84d098012004c0704d07855e0adc19e8ed09a071e241de4cfb9d160ac47c14cf99eaa0aa47af4cf399e633de15782b71df933ce77082a91dbd33a6216842f0a22008a672cce519d20aa415e8f5899d33d8c1598f5299cb0adc16092b8862b0c548194b5d8f1242ea59dc0a316750a8e05182a296af)) (q (ReplayFast.packedGroup 6 0x132c6d741cb839607142dd4dc98026002c0474dbf8c6e409a685c03d1a1536f645b836e8207010c02584f080c3040c81580610205040608681009b7706f40bd4db986c61e2442b4db58db636ce16491dc98cf016463346b9892a1ae26d8c68d05aa31e26d7c033201210da633c13501191ae634c86b898bb1a2c8b045078a0e3fb21f0ca8f151a0f8454543e5951e2a341f28a9c8acb159462e853318cd36066c08bce9b5707245024da3a1be2ada6cdc6d5236206541524d8b8f6e2a626c3c2e50d5e1c9a6c1ce4b1cbe15dc734496f831e25bc98b4d818dfa2f026bfd093201e011c0e64d7787fa50626b5ce3516c11a26153868899c71e5c6714d698baa3fa48cd88a09acb15242579385182131c63d58e7498a7059c9244c2d803202e406089de8d1339d48ff8689202922ce06688b3035206b46a14bc9a726084a429c85323652ec69998ef104bd2eae11182fb05f12d3e00c8ba0959b00645ce49db831240ea4d3c5250d5a4d424aec6fd1741254600c8b8c929f0ddca0d494d87f2506a2f2c75d0dfa253422a85e4929b1d7431686ad0a4a11548b2491b80322daa47ac019174d213e51283c9145120c600c8a2a8e171c2c16f4815a42a42a20dac7390ea61f244c440f9895e152407c81b4900b1964306420184021c1a401c02301f62492188c181062242123d5c0df0c4641f23c7d1bd05c51e2e0e38bd2875f0ebc35b47798dfa35923b4c385144d1d961c28b0c8ec74dd40ac474da312126a36bc64909351ad68418aee80330e5400c446d8a4611b233fd403174d17a66748f108bcf189c40a45d18ce225721dfc78d077d16ce265867e837f18640df454b83ca2b32286c56f1e8514069c593ee890f176c24344ff8b661402105c63304150f4611e8b4e848701b412143cf923641fc08a943c878b1e3c3a6429b835e074a00cc37d00322e220dcc3af0d6906d66a1815482d7060c0b5401980322f240da81b907a22cc41e283cf17322ddc3a993ec837306d42e884ff1f16159c318894f07a22cc41e283cf17322ddc3c487690ea60a6c0c6830f214618740dc8c71237913fe84188f4882318cc3b793cc86db19ac3a78445114106d647a80191312420c0da836c876f1d3c7e941b588221ee4208801913120edc11881b50d8628dc5e68411003226241db8231036a0dfc5c481b718c6101c10987ab01ca1d4c71988830fd20f144ed83d11f962d344bb8c32836b18dc2b381e9131a1e3427f8fc5036a189430680ab0a1a04121dbc3b7146e1b0c0f48bcd0bd218dc00c89890ace38cc2a588772152215407280fb0c4a1e2430684a50bce2f422f4c3b70bd21b0ea1f8b988bd300644c486250bd228dc2a5c3b70a962e222f4c1e90c6e159c8548c6301f61b5c38385e18d4633822a5c37916ed0ede20883b70f710fae7e390a2876f00644c48c530c6e159c0f484050f1a501c31288fd0ea61e2c3068fd31e9a30b48e593570dde03ec37f8c34857302cc6b44201a0761b5a0ebc6c30dad0676025849c80ef144c011401991ea314c0ce830f00ee35dc00c8d6b134e23ec3c4876307d6076c2b7820103ae2f0c15c80bb0a763fdc23e80e517623f5c3e1854a857335ac00c8d7700ee269c0ce82010ade2eec0ebc30f11f607e415c8bc2833b2e2403b8d77003235ac4d383eb03b61d940eb8e3d034e1f8c3fc884f076e02dc3bc877b0bd21bd41f58d770c3215bc10086f9178625344a8819d177602ec29d8fcb175613442f080e901ce05c483a407780ee314a15cd3ed0de212bc2a3819d057211242568fd90252386203bcb011aee00643b180770bb2043431884110356086c4188dbb03d218843c4864b06063474306820b0156041402c81d48ec70434a01419da7da1bc42be8751057101de1948d7f146e35ac1f581db003218640b9819d033e48145d58803100a1fec7f087f7016e06fc03b867b086e20fc80587410e561d8ca0e4d7f98a635fc5c49041160100664e78d771ad600646c082250bb21884869864b0d76153c3848bb11e822f0a6c0c393146d35fe1bf8a369af74cf40124d7780324b12610cc21069935d6187906106d24c4c60382990d4a479a6b9c299052e19ac012876f259d23ee3a888fa9adb076c0f08b128bcf179c5e14d6b80322f426a3c18704920d2a28ecb6106e113e622a851d09f134e606089c8969714e45a54d338022009265dd1db16f5075e3b281d6993b2d841b74c71a21a3f1a630c0d5232130b69f691cb1b8d1f960d6807f03a90ae630f82b888fb14ec2e080790d6210cc93087e508f93086863834a97af151c8704b618b761a949f04b5b8aaa4da20dcc1b9116e40ec9b64019879e00645bb48ff8bb234e40d7876d24ea101c9694019803223fc1e28b5a933b06bc2038ce1042e26725add0b7173123fe3d988fe937f1ac423e49a787a22cc23c5c74b0f1523fe47f8619179a16fc31f887702122e245eb8b0091ff314c47f8bcd003206ac87b840522860394a0185bf0c3218fc44187e910f23f844e785431f964c645dd81f31f624fb247fc0190c322f342df8c210c7e220c3f481ab21ee10148a180e507a23d3447f89bf239616ac6e38fcb16b500663d980188b63187c2a3910a803300641b6ca3716022d845e64019882215bc63885b1003230b418181b7080e1db41b982ff06da092409b893f81f632ea00cc5b10822) (q (ReplayFast.packedGroup 6 0xdcc038839916ed0dd603a82f715b90dce3da837300e2493c51b437394720dd41b981e92152039451b838310de21e47f090bd03ca18943c485670c2a0fac6088a2f08b30bdc5994375934204de22c807106ea04dc3c181b7080e1db48ac88150952116400c84fb07920e4461544fb88b220c2254c07108b2246a251c52b0a7a296a22cc7b5026d10be038891a870701c45124137885e0e0c09b807100322dac1bcc37916f910be09b83831c6621dc42a8019085e42a471b80e5027203ec384895d169e14ac905877909f6372c62484a51b8d10be03881370032490a1c1c019145604de22c8071085e04dc3fa838307920de45bd445980e210bc1b98137843a07a41fc920f130a128ca0d8136885f08740388e37252a4fec072842f0fea38cc43b877911e62e4a217d29501ca4fec30a8a3907d728c451b852b0ef217244b3438396ce323c5b4437380e2213a09bd1e3130901c65fe8383026e2ff48208071181504de5fe8373070e01c409b8c0b17f90dce5fe813700e2006476a413780e2254460a8407036e1db41b987830f6207843c28ab300e218dc31c8bfd1c6606d443c887d12ee1fec7f0889b07d6262409b8173037e08c4218910720de084c3d6879d0c0a4834377842f1f8e1bfc34c86a1020a16ec02c85dc885f00644be90a111b90fae559878312ee101c3b687b10dea06dc1b9878500e2006485186e3174e10bc2f083ea885f0064a258c3b1efa25ea09bcbfd1c6621e43fd8c15036a101c0db876d06e61e0c3d881e10f0a2acc31c8989106a02cc21785e11f8e212409b442f885e307a107d01b0f1d04de10782150f6203cc09b870a88af18548ca84330a62250c22b845902e2134439d873d0951305603893a495672acc0388bfd20820e0c605c019073230525fec07110612ace00c8071165a0f2c5c648d7a006235a457c53924c101c63da80708b8317044574a7580ee48aa516c21d198d28761c98eda91cf239c72844478e9e111a4bac1e514e925c68418ca491d7139c62e48d1847e35ca267c4cf031d1cc619487308f93006c64147a18bf225d223ec2f708f91da62b68bfc85e7287465442b5856a23420ebc2f303ad01962d780648dcf132c37345ed865225c227ec7390ea61f220efc1df18710fd617b86af0eea3e44393407180e21da20efc385181501c603881df0732273c6db81b70a860ddc71988830fd20bdc03a8add24c203945dd82150de2182c8518849185e07920efc8eb09f901c63d0807116722f447a98b9b208207761c38b8a80e30ddc71988830fd221ec3fb88790ff621dc7fc85cb0c6e07e400c8a2d1b6e3d047fe81e90f120eec8e58ae903ca0e1c0b98b29138624ac49380b905e2150c41a8ab3024e17b40ee81df034201c41fa4f41991e51226dbc383171128b6820839917320f2c59b47a1945a13f66db8e3310ee3d046479435043a0ddc27e921701ca1e82516ce3310ee410494a93fb01ca1e845cd8a1787962ce23d0c77907322f0a3b4ca370ed23e2450b8f8f1ecd1da651c8a371f161da451b875d1f1e26842e788771ff20ddc82081b714521df4a2b87a114621bd42e7887d1136220c3f4887b10a2150c2e48a2d0d5e03943ba8727042a3e4639c86e310913e3e47587689f1728dc50b8f898ed241047bcc3cb14513d9e17b89a09e830e645c44a2d96660494517857d1459035e06b8f408f931f240f24f638c4e3ffc1b1829f053a337405684f10ca6002c574844e98d7176c6354447888e16327acc0031e5d166e35685bf0c2a166a23cc52b0b7e1ab422a84788b3746dc94b859b08f311e42bb88989eab449c8734bc983562f24889452d8a5a31027a1d0e7227a3d0a7a5c023020a018c7a54f5387962a727a5d2bb27ca0dc2663c3fd0cce331a7a1cb0b21ca2ada4b6ced31f4a15dc7d643bf848208fc1df896c9e8308fc8f0889c9e6714f45ce49fba0c627ea796c28504d63bda6ddc0fb118216dc1094c6b835e061c04381d2986731d40618c8c964700ac6dd4a1f98d629745918a1f1865271e00c89c69e531abc9564f1fa4ea4b0c6de4f1180322a32784c01915112c661c289d494eb2c6400c8a749e03276400c89ac962b2c5400c8a6e9dff17348534eef9e3a1dcc78b4ee38bb2468a76dc1bb10da3b561c18c148e431bf43904a0f941e072452c41bd837a37f2767c653244525764ae8ba89d9737f478b82811dc12ac61f883f315613b262aa93629d8f00645494ddd8232047c6ee4e47823a391a75fc01915350b0e7028df70586377a75cc0031c093ade00c8a909d6714dc4ef4eaf8596324c62b8ead8c4e36e2743c6d5059e1a345ab4983840a08b22e8c02d0ba1243e2918539189910b6216890e8acb31542b2442d8032260a0d8c1b125c101de216842f00ed36e636a8db89d0b00646264e698daa2d5a733c3f7053d385e70b8ac501bd397e34387bc8bbb12742ee4c938ca2194c649825e9ca30024a184e4d854e0a82725c0a3059a2baa5ffcbff070e28fa283c6990a0d319e4e38019135122e602d88b88d7300f497e40d9854e03622aec03d0d7212542ae808d18ce45da70dc24f201e194c8ec4e198bee3f026f7c5f722b937660d582149bab2e9400c8a98864349cc1904dd3883645ba6d7c0991b5d373e12e825b0ca2002459745a58b4a505a67fc25b04ba004c67f49c9976a27242968bb89b9b) (ReplayFast.packedGroup 6 0x282a038c02307922bba032caf3004701c401185d5085e021c298863907d643dc4c680e5035603ec00c83bf0c2a019459680b901af150c6b840658f1a07a431b8ae90c4a159c0328f4d0b761b7c3b58767076d008e0118019010e10bc2a189890b7e185431e88791fc203f45d340238032021c298863900e20fac87b898d01ca06ac2178543131216fc30a863d11061fa40918b2d254e42dc7a680ff0046035c06d84590ab1036e21780870a6218e403883eb21ee263407280190cfe2ccc62340238bb6036c7a6878d254e43dc20280230cfa14040048461024e4fb48554127868e258207fc53107d60064043863900e243dc4c680e5035610bc2a189890b7e185431e88830fd2048c5968f4d254e21ec41c8457024e13ec06bc0ff080a07a431386f12472035c8d3445787d6006404385310c7201c487b898d01ca10bc2a185bf0c2a18f444187e902462cb43c6887b107221dc42a8405174e2d3c3ac8acd08f222646a98456885f01c429883eb21ee10ba27dc08700322e8c5d38887173d13e632f86650e0a33a2243c079137d115e5d08b9d09f22e7a1f5c019010e03ec5c641e78a6e14ac4bf9135188103f600c80fc8317115c2e040fb8032021c07d83ea824f00640438b9c81fb42f45b540fb80e203f40b684fb210626240c580fb08d6021c09385c903c200641e585cf0a861b344408895205e2cb443e8739016610c444d919128021abc2f04127831610ba07ec4fb0d5e006404384fb031601c40d580fb01fa21bc58c83cb165a21f444d88830fd221e47f08fe700da420c4c4846b274a1e0c093873912ee21bc44187e900320e1417b88af181d049e2a1857921fa0bdc243812681fb13ec357801900e2021c27d80fb03160c4463589611b0a03f4437887d11360e6c31c81e70f71185e17b88ae885f021c4e340fd8a36150c295842f28b2278401280fd1fb1178624390fc885f150c759418b80e2514407dc0fb09f601c40c589890c2a0064043842f073618e43dc87830d5e05b42e489dd0c7a21e47f091b90e7221f444d81e70bc2212c8ca8559870a303a217c07100321854043839b09f603ec0b6818b13121abc3158181030e4c1421787392372185c7f0876110f218ec606442f8c721ee43c189770f0206ac10b903506f242cc84680250b4610bc07b91ab03ea097430485190cba1564939876305a6054a315c071010e18e44ce87b881f7185427d85c90032021c07d89dd0c7a21f444d887b10722144298839b00e218e435d86af21061e0c4c481e70c561ce43ba876110961eec4ea462b8bc2157c76b8fb50aee07cc7d791991d39178631389770f3a4ffc8c741e78356101c3b68c6310820dc47b582150bf2079c37a87830e4a1c7c17293ff0dc61e741a288da81f714c427d85c9010e01c40d586150032085c4ce86bb0d5e420c4c480fb0c7a21ec79b88511072143439c85e081f7146c60b80fb042608343d786090a2917863ba85971af2212a2eed0171b7514c604393a489f7021c47a44cf80f246ba243c7270d821b9a1f5c3c916d50de612090d085d32e5417140878f6a021a0ecc2190356084c333893e8277185429f82e910e1049635d85db2789021e1bb837900e208640d586372246484410987ad0c0a021c092805902760f445e9803d26e504ee24386ba824b021c0388219035648441bc81d5039a3f942ea86bb032e011c1e88bd2810f01c410c81ab042603940439099084607941728a4111061fa409d806d0a86049209dc071043206ac1098423010e42640f28a4110fa226c43c8fe10ff616fc072912303b218540e68fe502da22040fb857b0e7202e442486e305ca2ccc2a1813b0e4e2d5423a86f11b0e316209dc5cf0a86220c3f4937f0249021e27d841d099e01c46ed8379027614c41f58219035618dc90882130f5a01642ee80870bb635ea2eec4cf00e208640d5821306f214c41e880590d76023401e8bd2890f41149238486899f13ec0388379027614c410c81ab03aa3f940e685d50d76133c20e921107a2065c93f80471dd1133e35789e4802b002400a84ce8a6301c410c81ab09f614c4099841d042514c609d853116f20e3c5e8453180e208640d581d50baa079409d83770426039407d926516e20e3c5e1413b82760de44e18385139d13ee0388219115504ee0388667100606ac10c909903ca0de430a84fb027608ec697413ba8a21aec03f825b100604ec20e880689f706ac10c909903ca08640e6818128a2199c40181ab206a1aec27d823b069243ec2178025083a343c8d5890b109113ee10c81cd0302200c6ed813b083a09a42df92f904ba056432e851b064e18f47f18c208277514433385bf043206ac84c91230426108c87d85f90c1203ec09d812d0482464c6108c55224112a696d8817008e4932217d0b30b4606ac81a81cd146641c21f5c8d5079223621bcc07106f20ff46ed8219242218ac0d58ef1114a084a1bcc63900e204dc1bc8373843206ac1fe87ad04264164458818706e50de609b821920b206ac1fe87ad0426484495d8f4b00222cfa1b9c60903a2465c0e685a30bb60dc496c805925963d2c0468301253a00fc4af413784320ff4516896880e30064038837307d60de431c813700e208c471b83730032460a1f5c07110610dce217807186e60e3403843b791fa18947e383b70cd50e0e1e58b6880e3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21e47f081bf03b601544408be70af61b3439c80b3017210c40da80b31722464459541b5a1ca1ed45de9191167101560f28065037e01543da81b5173616fc30a863f10ee2154084879f11de14345cc8b93035e150c0b685bf0c2a18fc43e889b11061fa443d883910a20bdc87e84870dea2e3c2be8fe716962e42243c5bf0a7e1eec35984ce80ab06fc0da806503ca16fc30a863f10ee04248bc88790ff60f2c87281db016e1ed402a41ab80da185a02ac16d03ca16fc30a80650c7e21f444d88830fd221ec41c885110f23f845c581af00aa2ef417b847d115e43645d9405596722f442df81ab097a25542a185bf05ee43f435789970d8201542bc87bb0eea19dc3af875b109901560d78055002205b439c857706a625dc243824b0c061e1c9e88bb2837f008c57987b50342008c0df862b1605062e356818a8c5701940f081e50b7e185431f88771ff204342b180230c7218a43be945715f21fac8a28afb0176129437a92d501ca0bdc46f41bf8f6a068403281e103ca16fc30a856300462c0c2a1863f11061fa443d883910ee3fe4314877d28ae1fac8a28afb094a1bd42be855915ed06d603281e50b7e18543da863f10ee21e408487fb1fc218ac0b981b5013606fc218864f0046185433281e103ee1b3405991910732287a327c1e50b7e1854032863f0c56026c327467da6b62bb2332c3991625193e0118ae707962bca315c7b50c5518f65108701144518ae011819f1415178e5b490e516f1178637a90fc8b371aac213455980f21e9a298c2f723a9143665d8b9a89fb185487291db1489067e51c90e51451026e43d87f710f21fec43b810903b605cc0cf912f281620d2032c1e500ca026c0cc89ce89f7189c9ce409b80ca026c4e0447b85762d42032c1e5051a11ec04d8065085f0e145b3406583ca0a3403281e5085e026c2df84fb04462eac1828d7f09fa2f9c35d8b770d5e3ba415f8b2689fb0fdc1118305035e07940b681cd12c607448cb92d926260dc418e92e70ca2113c3ab81f31b0513ee04d8a25073211ee04d8b7688f32de422cd1c916cd10be04d807103ca05e401188810e7e2c020cdcbd102c347245c4409b885e0e14032809b02c207940cd89c2885f026c4e7419b833616fc30a8de9085d066e0cd89cf08b21ed44eb4459870e26820cdc639004608ac2df861503363f846b143bf833610bc1154161813601940f285bf0c2a058452091c910f23f841df842f1385115e0c3803b039910be18783f71c8237cc82f886720c206bc6038c210d4a0fae74392e71fa60d2414d43bf948221e47f085bf2392008c30a86390456273c0cd83991345066e18783f71be64184a078c208137066c03280fd070a026c1dbc7b5171503f63da8bd0813703f415c83f71be641840f285bf148221e47f08615061e3084802842313d2219c95d887d113621ec42888770212076c00c899b0bc6433486084fd11e21ce43cb81ed14c61abc2bc87750862229c8f288b714c20924021852b013613c49da8a5e81fb03f41df41ff83420e1457840fd8572008c4b980fc833701941cd81e5076e0fac21792a7148221dc2df91c900222e2430a88791fc206ac111866710fa226c43d88391ff22154357819b05ca0bec59481ff27364f6c0b6802517ce43541628721170507fe5c486af16fe1aec29e923310a63cdc5c185491701066e52088770b7e47245c4875d10f6214435787750e7a1cec39c892b124e185443c8fe10356088c333810903b60ca421183df193e1e940fe81ff0ef61bd437c86fd0336068c072864f1706424441385e90d760c1c28691d706863c8a217c3b7085e079201dc03d00760d4a217c5bf23922e24202c399144d0fae03283b7077f008c578838516010ede0f285bf07ee0ae4520887b10a2433439c84fd146e0d1e3ae86af0ee90ae611188be8357090411d8c2081ff4b6c35c81cc80cb1ed4032407180462bba032c071173601c40328b9901fe06ac0f285bf239227141828b7a83570794520887710f620e443c8fe1138a1d747fc885504462e3c356853d228e214c1118b93172215249a540ff80e22e6407dc39914510196032807183ca03ec03890e50f8901c60388023034203fc58389bd02f20dec6fa8b0d0a7a0c1459040ff834201c407f80231376008c18291f71e86230c7f090bd15dd03fe0d080230c2a2bdc9f4873f15dd01c603890e50792290c1cc8c0081f703ec07f81ab21ca27420d5c1e5148221dc084917910f620e443c8fe121ca078411181ab18460f2c5a382fb0216108c60c83df0d5a14f442981ff236e11ec60e80e51acd06ae0f281ab0446290443d883910ee042487281e10b7e0d1c17d842307be07fc8db80e5076e1ab429e859b08f60ae45f343b7860a2eca1a3d0e5142d06ae8728bd081ff03fc0118b0281ff03ec0f280ff02c3008c4dd40ff8b7e008c1118161081e4df407f41a180462c020b0c2230efa008c30a830501fe0bec21183df16021d7490e928f0a5614dc58e9371163503fe01183cb15cd03ee07d90e513a203ec0f280ff148221ec3fb88791fc21fec43b810921ca07842df85630c2a18a40b990cb033e44bc41a81bf09fa0e841ce8161079606840198097084a10c43f584c125ee1f5c3e0899518c22472093c4350e7a15e2091c795281903fe8728a3881fb2c941cc8a1481f7008c58080db8732) (ReplayFast.packedGroup 6 0x1ed40df9083033d06fe02a861704f5067e3da87b70dbe0fcc21786df071e0fca032c065033e5112032c7b700ca067c1cc8a3480cb01943db837307fa4aec4b48011037d0dce3db819f288101960cf806506171edc57f41bf836e0ff43d6821324220e9482c419f837e021c54d819f061606fc04384a907fa06dc10980e512d20dd41b981e5210627c21b9c3fd036e084c072837512d2484495d80870c72499400889f106e62a52254c1bf010e4e621d2cf4b06e70dcc59f430b837e021c60241bf80ca2c040328a6700aa0e64505838f0d69067e3db89cd00ca26ec04389a880cb067ca22819f0f6a0c2c0df834717a2019443b85ce868f2b1c2c88ae4837f0c2c0cf87b503f2143413783f70f122a6c02a85670c4a06145e88b770b9e0e344c58877146e0c6c0848855035e426c2ea88ef233a468c2548bc3037e140402e8bd3082206e2185c9cf033f178c1a3819f0a1a1ed431f87b725f62f3c5cb92e9118620ac3ae887301ce44640d281a30b2a164c0f187f91f6e28d43be89451292076c1aa862f054e1abc2f6938116ea420c0f28619016e1cec3e587c7103e20a418583a48c7f067c6c545e38a1a1edc0cf8399146a22fc1fac38f16e90d1e0cf87b71399067e3da850d068e0fd42f18591151a0e6402a819f210617b45b445e38f6a0fd454e80550f6a0e642f68a3921062de21fac5e30eba0fdc17c85c90a863f74357887b10fa0e3c428889b0eea361c1fa87390dc643047e98a890c4a01522f1c3f7071e0e645bc88bf030a015450343478f6a1be44e885c903f21bfc43b91ed248223a499792450c7e26cc4d8851b068e183c37885e28dff078c4e245e38bc6442a37cc50d0dfe1c0439c94110df11c063ae85c90d5e1dd445a831f23da26a237fc3f70f6a26e402a81850df30e3c4e0450d8f6e14322cec1a7153616748db450d8df21ed428683f397122a6c37f83f317a11bfe0ed91170b3b042443b85cf179914369cc86ff070a2e1c35785430b92015430a886f0b3a1894286887b10fa1e24428889b1b0e1b8c7e990a30e721dd41c78bd88dff1abc17b8f17070a32a435d8ef304e209946fe8ee1092a31bc78a8f1b0a8614ec6c0857d18351be63db87b50dbf270c4e689cf16ca2742366c24301c5024e9a180930a891b0e4f98a9f070e2ab2355c35302ce0d3233fc5911519193e10c8a348c7f26b4267c9b9099e26da1f8caa125d229a20c5c3f11519019e1fb8067030a0c3c0c58c2103c918ae5e783f315fd14c62a085308c2f2a2c5b28a9c8bc74f6c9938fd88b8f09cc779459d8b222e2a06bca4f14a228342e480d68b3730e45898a511916302228cd0e50732292a27ec4fd19160e1c53b44fd870a2b9227cc3751409133e4cf8fb713490a1e6d18ae484f33b2c13c8df7050e3ba2243c5130a2a118c39944798f1225dc31288a10b123f4c475820f8092083a213c05517990f1617b89cc877f239433443b78b8e14dc62c401f803e004c005801b037d09ee02a8a9a84f33b2c13d82791c050d1e2958543136906ae30a886f0356190218ed231206648ba137c8d31249019e18e806684971abc3588bf683ff3cdc77a826f1e2906fe9c592fe836b472c7fd8518835714dc52e41a1924a04e427c4185861e0da48d2906105320a5c18783c503160d2c1a6818d030a1d541ea418ba0c20a5c82f938b0492092c45b8d74824f13ac6ab84ec81db008c8fb40d789fa294a05dd0e51731026e0f18b6880e318fc43b807103c638f4604407196263d54585406583c62e6202ac7b503ca16fc30a863f10f23f8402a8127217a2de403281e50b7e185431f88790ff60154093807103b602dc7f090bd10ee11e404d80ed0f12220c3f4887b107220dc42a81090eba23bc48f8a2512462dc40d780d716de02ec366818b02da2db40d58fe681af16fc30a863f10f23f8485e887b10a2035c59389770e7222643ba857916da1aa421885db1179035e31385430c2a18fc43e889b10f6214405c80d7037e03943568fd916d901c62df86150c7e21e47f090bd00e1049e0f2806500aa03b43c485bf0342076c5bb817907a622043668739177625dc59b40ed8b7e185431f88791fc2008c36190bd0bc62bba02ac0ed03ca16fc03286150c7e07fc31c8023021a01543da88791fc20efc1cd819b036a0e145c580650a8607942df86150c7e21e443e889b10f621447f0832900321d7449589271702049c1eb87f321fa1abc37c86f7265a1dd20dac1e50b7e18e430a802300ca043402a87b50c7e21e47f083bf03fe21dc0cd80ed03b604240da91db034e1d8459c912b16be4fb40728bc50e723f6444c8bb2836b07942df86390c2a008c032810d00aa1ed431f88791fc20efc0ff819b01da21ec4288b2927da1ce41a383b681db01940f285bf0c2a18fc43c81ff0c72008c08680550f6a3f841df85bf01722f9c0b8861501ae039c07480ed01ca18fc2a181db10f21fec05b887d113620dc43d85630c52066c0da842723b6069c3b0895512ae2ef42ce87bf11da1b94269859a884f073c5c041b585e2150c31f887d113621ec42887890c52189c0da91db034e1d844aa89570b3a06fc3df86ab0d5a109a0dac62717162e0c0da8fd916fd07fe011805503ca16fc30a80650c7e18e408688791fc20efc0ff41bf8eea4b0443041b5988622249f4405580ca07942df86150c7e)) (q (ReplayFast.packedGroup 6 0x22944c8801300d20d9c0e989e9076a0ee46dc8733036a3f4c2c187a122e6292427a8b55127a38ea033c5d500cd08860fc8055000e0fdc0d787e706020626312800712e24aec2ea81af0ace08840e98189034a1e5c450842b04f213243b784e706e232845b042798c4a385c5628688844318944b885d5038e22ec2c48797034907e61fb80d083c7062c46b931283bf03fc54e41dd8ace188c069935c83573fac4b740b9817234e20d2ce75098633920d0cd3d028633748b7419b9a6e33920c5d00311c5058693b8cdd24f1042e71981aa81fb4b9450c8b4281231aec048827881f718e4115836a81af001c18040d1800e0daa05dd42924b901c6976836e80cf06249a7401f94f2001e3db8067179a1ed405d800705f6035c6bb87b700ce01c400f83991421007e00f87b700ce0344038c00705f6035c6bb87b5003e01c43db80670446420c085842303ca0f7c5e68bcf15fe1abc8418c5f172e44f49c088c3118a1ce47f0883901f62ee44298bae81f703543789191167a0b8a068d3f91469007e038800705f61ed43c480d70f0a0fdc17c830f003e0c5483081a111f60a641ea80d104920b8c076c7970699035e3db8067179a1edc033944081771edc0338bce80e31edc0338bcd00ce1edc1fa406781ae001c17d80711aee2c0403380d701da02ec07e40ed81ae2a6a038c0d700ce09ec07680550046185407d90830f6a0584038859b238e172c509416180aa1ed48418023164a308c53183ed187103ee01180fb17c6439458240fb8f6a3002076c0ed01ae001c4a78a7681db03b414b80fb0f3e035c03381f9050e166a07dc0d700ce001c17d82232106108c0f283df158e042c55b86110efa363456c40eda77e035e00382fb01ae35dc0b080db01da062c033816121ca03ea0c5c7b502c20e6451c416181da0154312800705f6088c08590830baa0dcc48986bb23ad03b6076800705f6035c6bb8161030b0e644f6416182c2301407680070b92019c8a489f725d2078c463887710b249044fe937113fe1abc29586fd2702177c8e8873909ee27ec0f24161980a001c17d80d71aee019c07fc18b257e29b2076c00705f6035c6bb87b500ce088c085842307be0a5c84181e5153a1d7430885c901da29b41d28a6e81db420c2e480ff01aa1bc454686af05c64e0459e873918c1035e03381610f6a06140cd80ed0c2a008c31c935b01ae0e1c8658b088337008c3b281df070a14620c2c7b502c2019c003894f030a066c55891490615066e53584fd13d9061650383871571058600382fb0446108c1bb80070f6a0bec111842300ce103a07fc6110b9203fc43b887910f63fe47f0883925d22af44298abe81ff18ec9208ad280cf09ec0338055034a03fc1fb818516ed03fe110806701fe06943da819b146e172c0b08b0083372c9453185cb033506960338055034a0fdc0c2827b01fe0e6451241a580ce069411080ff03ba282c1c38af083bb17248e48404834b1ed407f81dd1471019e54d8067034a0fdc0c2829680cf17243da800705f6079430881a505f2290443c8fe1052e0684033429784f62a220d2cc05044203fc0d24221929a001a07fc7b504f618e400382fb0446376c5d5842307be042c1f880550c2a189484185d508f21f9439c87970e9203fc11093a303064fc414b8427085211642c985c9076e2382214c91712320092213cc0117f22f6444c43f19536001c5d5939884f70e3c13d838d146d09ee003827b044617b21d2c53d24390a5e0f682971a050dce00382fb0c4a0354378809b05c503fe00382fb044603fa195c6250f12107c18e430ba74e27b213dc00704460bec17c8731084503fe06a86f127da03fc171426f97fe2f520dfc623114101ee29986b100f506964f88a6719162a2a0cfc33706720cac76640658cee3732003c7b7000e12a41cc8007033e193c032419f800e019410c80e787320dca05bc48108760d4a04dc5d5102e48ec97e88a0810f17247ee88771ff20e3c1f8404d934a26b48e389b8800f01340438007179a1ed45e880bb1601001e043804d00ca08ac04d819f139a01941158aff0eba18b40ed8949128a2e5c0f192e922321df443991670ff2225c46485950346069407280e717821a5c84181e50c3202dc4228007094a06fc5dc92d50a7617820dfcbc1097a3f64214827b175d067e3da804d00ca08ac0438bcf0137015484187b5033e026c57783c915e5026e437887721060e3c04d419f80aa420c3fa4087809a1ed454c8a9d135219fc533404d810e019411587b504de067c54d8427084201320cfc065010e08ac3da83f704de06fc185819f07e90c2e2108055009b05ac2ea862507ee067c0d787e70f12007c02687970e9e08841ea82991795088691d922105c501360b58625035e1f9c3c4801f08f23f4c7cb804d0dd60f520dfc0650456021c1fb87b504de4e5c0cfc1af0fce0c3c83092a711f6351c4684087837e0e94043806504422bc2043c3a5033e2e1c0438a8a833f067c18543a58f6e067c032822b074a12a65e6842f810e2a6a1f9c9b7004627aa1d2c38700ca067c1158a3506e7021c4f841bf833e06fa185c22b00c906fe03287b722c5067e0cf81bf00ca0864185427b8d8a1bdc2a08f7c837f067c3db8b8700ca1edc0cf87b5043218ac4e683850b39067e0328219033e2c045338af100aa420c1bd8aee833f) (ReplayFast.packedGroup 6 0xb8c16e80a3004a05ac9464175a106189404d413b8046375209bc6f1000e019c0d785d50c4a159c09b82d10f2e22840918864826f1e5c3788007035e175431285670b1222841078123a57a443207fc5d50ace06bc20889090ede198432f910d0b7618349d18467015a427207dc65b05c20a949a687b881eb090c26c904f1c21019e31281af00cd039e2b3885f16c20bfc13440db81b60b0415f8e6481b7395c1628eea81a30aa472785771cfd021e15d82b11da215dc7c1404d9cda09fc741401f809a10bc00f404d803e039c1fe8007026e08641b5401f8f6a007c068804d01ea021c54d85c90eba1abc54680ff25e244f445686130c2223241cc877513fa079418f873911d227ea043c0d11809013606d80d10f6a007c07d812302762a7402685c90efa021c84181e50c2229048e3887710f6220c43e85431ff220e43f4889b21fa073ca2b86f514e229cc2be84af0ab229ba026c5c9009a26e44d286110d5e07949569083135504ee09d89b6824703ec06887b5003e048c267813b868e29da091c0fb01a21ed454e80d1030a3edc4f840fb81a2007c54640f581a2007c54d8a8d01a2299c06887b5153a034435785c9003e03fc956938125d21ce4464831f0efa0c14548875d0a7a4a3c8e8860f151242bc0f240db800e0344532801f14fa1ed45438639238e18445408a850b923edc4f790831e5229ea068c0d10f6a007c00380db07be03d47bc90cb0796199207ac615036a2cdc0c590cb0cf9036e06886150f6a007c003827b01f6034402a8625003e001c06d842101ea05d43a981e30d56042c09d81231ce905d61e98174824718942b3879508a206aa085c6250ace47fc6728c7f019a1e5c3ca84dd100a419207ac625021621e443e87fb113603d43f08123168204ec6718ce482773ffc051845103de1b742f88ae8824739d48ff879707ba4c7207ac6250ace078c83b87ff02da03d40598e75024647fa07ac615255e07dc0f08d6d213e2c4206dc0fb01a2015431287b5003e001c211813b0ea6078c1a9816d01ea042c06d887901821fec1e592af0cca283207ac62503c61d4c1a9818d02da1aac18987852576418c35d8189034250a43ca86e90dda22a448183d5019a03d458f8e6281eb2f9c99085cb0a36128c23180f4831342ec7b140db821621dc0848a1f0b92036c5f382c5057e50a41b18eea827717b431287e119b245bc122813b0f2e174c918896a81f7034431c80550c2a1ed400f8007031203ec20e81f904f72cdc1cc81b483f31d4c115862503f232dc46b88cb04a21bb413cd4630552328a0fcc7530c4a159c3ff8353031a06943ca8d9b24b247fa0dac63d1411062e50d8399169903ee068800701f5062631c822b0bda001c53d8175879604ee51d839917c5034602a86250f6a007c00390831ad20344111830502ea107435d86390bda29ec125816081a3015431281af00ce175484180071ad2159c3da801f0c72034420f841d0bda29ec69a81a50f2a366c3d591fe81a3015431281af00ce420c0038d690f6a007c31c80d10842062c53d8189034a198c3a483cb0882274c09d8bdc8317007c1e4818a83573284a06418b800e0f4c1c78b4c82eb06bc84d85d503061f945d8407780aa2a2200fc3f7003e001c03b8175057239048308df310ce062c86687510c862cba0bac07707ee001c92f924b1fa6386c7e1407780ee0c3c1a5834d02da1ce43a9888103c903f607e82b705823c6207ecee1057a3baa03bc07701fa01540f2819303f2151439c888102ea0e3c50240fd80ee001c07e86250ace01dc3c4801f07ee001c13c8421036a472c13d828703561e5c6dc85a1065506ae8e586250f1239d42f880a315d20ec498992210356067a143c6bb049638d4403893d10ae1afc71682b71c2509ee21086250f12001c2e9832b0f2e39d42f88145087a346a13cc00704f22a243c4898b12f21e5c8b78d1523960ec4574427987ee108c312856700ee4e2c3c4801f000e0f4c122944b0ba60c743cb916f1a2a472c42b8ae90cb60ec421f848106d2346c35f8d3f05120b0a122c6bb04963ba413e82bf1c0604fc73141b58c4a0ed48ff8ce506361e5c825906480ef01dc0f28055003e088c5448981178e25e203bc3f7003e088c2118305035e4e2c3c480070ace175431292910fca468c099814d027e01dc81d83bb2396183435d81b516aa34a20dac5810f2e1aec4bc8069849634a200fc7b507ee001c31c801f0f220c3c8308df300d208aca0884230e721d4c80281e51a8a0d2a034c3f7061e301c433905f1be641847209083035e079435285bf0c22290443c8fe107d6308200fc069003e18e40da822b2152039412289ab06ea27ca122c639003e06d411590a901ca01a431c8245071e13e2122c3f30732267a0dac01f00d2001c0da89ef07322a120dac007060201a400f81f9000e09147f4925f201e093c92593a10086111c0f281b51b060b1490f41f9955a0e644f9401f83f201a400f41f9800e0c040fc83f7035e1f9c034818915120a340f241b5936e0e3c4d5409185623e02034c0690122001c07e409180d20fdc0038301000e015431287e1004618e411581b50ba6008c31c822b0121088672e82b71cad06d63128789192a0c7469a879718e101a602a86390442035c00383f7035e18944b887890baa159c71a87ab19020ebc403825f1ad6))) (q (q (ReplayFast.packedGroup 6 0x442dd8dbf040e218a121c27d1c49083e6c7910119f908067b882bf1d3d07e61628e6083cf001c66e41e393ce27220eecf8705763a0a0ebc0031e71074e00c8910831b06340e7c01911ed06360c68934837308fc11d931b23fe019a0dac2dd19ca019a0c6c18d124206ae20e800700ce08fc11d8ce5047609040d0418d831a08fc12083b5125d06360c6892083431e5c9a141618bee486203bc011047e4782034c91b1511005e925900f008604da00ac25b1a1e373c0318d0919ca138c0ac4013800e019c03480130446058403b8789002e00520b0c0892126092c35d9278802f073400380671afe339463f91ff0f361e5c020857f1066139c54488a100a9004e00880770f1201a400a8223083a4e2c1dd81ed03d642345448013039a276c02a4013802e01fc00981cc80ef2a24003838300cd01a600a800700ce088c8e58e1b02c22d740d0808900fe021409f8069053a0d8c03b40698022001c5ae91cb047e40ec544805515d21aec03441a18022005411f822303422a2402a910f1a3e07320d0c223000e019c00a81a116ba386c8e580a300ef02b42c08ae900ed068600391cb20520d8c0568789039a30f42ea8d7d15d1058600380151c36019c1118161034239d482d81508343001c00f8cff1c36028c15086530cb64ec20b0c011000e019c11f8e1b2396022403f86bb049649dc0b080a31aae2cec3c482a10be2189c0ee93368247093499287350f3900565ba86210f6e176411287b320ba192c869851b0a9e048c00c8aaf155a2a945549157154d004e00880130029063600383c700cd03ee9318b2f0caa1d4407d418b8ee63eb20c2cce5084245ba0c1c3f9131d04de48a82df00cd03ee193834e81cf0b4481140ab85c234f4033ca7900ce29e40558b3101cd03d6841805481cf00649288b2c815729e400c8b2d003e2cd2033c0231669017e24184910b7500963da802500be24441ca890680bf006449a40258f6a03ec84186250ace1754678876d0c6a06bc3d9802525ea039c201840700ce02ac32c85870d4e123c02f847f01362d840e6822f030a03d2055c06701ce1ebc3b681af004a4bd4a2180fb0f661ed495580a7015a062c83181830ace175467880250c4a510c07d8067015a039c3d780a72556062c450847f0eda06bc97a805f0c6a123c64e90830c4a0d7c0c6406781ce1ebc20384030eda06bc01292f51f2e1754a2180fb0f661e0c3da8067210618942b38cf10c6a2ba48d88137208e4aac25980ab0972062c33588a10e6e123c02f847f06be468c1178185031b026c3664185830a06242908e8515c10626622801915bd061629581e70a6e006456d41839baa05d62958537176904de07d8625035e17540c1858700be074a073c76d0c6a00946eb81af25ea510c07d878300ce18942b3885d04021db401281af25ea1e0c42e80fb2106189431a870703ae2102012c5d528861ecc3c187b500ce420c312856719e218d40d7813708ca4e540c280250dea1ebc28185090c1a2104073816902e9039e31a85670f06189430690830306196495580ad200e4c944508655148e420c31284ef088a1b8c0c6897101ce0bd41e08a83272214f491a40e7965a352c7998ba4804b04dc0d794430ace1754678806701f611940c281890f06189431a80e7030600942f492ab096e1834056818b11422d4c312944301f604dc0d785670baa33c40338465030a06240738183004a4aac31a8783096e1834056879d03171d3c3a4879727ae19aa073c137035e510c2b385d519e2019c3da80fb0f6611940c281890c4a06e484186350b12161c9d187970136313c2a484e1011a0c0c17180e68313019c2b385d519e211949ca878301f61894a21850f0a0a142c32b9299014e4c7c2c487d927461d243cb93710cd60a74370418598c6101c336889c826f159c2ea876d0c6a06bc8098ce1026d05d68038588826f04dc2b385d519e203ec23480130c6a1db43b494430f0618940f78ae902ea12ec1b685670baa33c407d8469002618d43c1876d0ed207bc574862502ea12ec3a488a109ca1e720bac6350eda17542b380fb035e404c3b490830cc60c941b741378eda06bc31a85d50ace100c28e412397ca2fc45f485e517dd03ee038813701f60c1406b40fb8ace17540d7812300e301c407d8303026d05ae0118a8880e303ec09b876f0cba019c0d785d5210605d420d816b234601c48b44175a106189404d80fb0baa159c0d7876f00ce0dc4352869f25ae4bba0b5c41b27e245a207dc1af026e17542b384110ede19748418625013603ec00387b50f6e088c00f91a3213604fc0b5836f27e20dc20b5c7090d4a32cc6c0840c81f7420c312809b0cc2197c09b85d50ace019c07d8589274606243cb818b08ce05d40c28449004a05ac17f91b105c1062e82e8cf10f7106260a1813f039903fe1e983c7079a2aea07dc1832106189404d876f0ca2019c0d785d50ace062c0c680ff20ba035495e85bb03121a842c1890101f503fe0338651031a420c312809b0ede198432f81af0baa159c22688a10f264af407f85bb05c2119c065418d8c4a1e5c378844d1141062e17f8136831344dc3ce4185819a12cc2244175829a053c8624137835e17542b3813712e205d463d81af0ace175412c81758ede35aa09bc007257a019c2b385d5035e1dbc2dd8467026e198432f865b02ea) (ReplayFast.packedGroup 6 0x242c03381e5015e108418d40af800e00343468e68801b08ec00388490f6e02bc8108cad0ca2194c32a800d0842107406f878905c242d41dd40df800e019c1518ca300063d6479f9423073e30dc14482731d723be400f815c801b001c03380af2042194c328865503fe0a8c13c8cad0086003406f801f01f6373c40440fb827a3944634845b01f5037e15086070bfa180c2fb800700ce02bc81086530ca219540ff82a304f2107c65680430f6e1ed40069003061604f406f8e5118d2116c2759109011a0d3c07d8219090a072c1b383c5198206ac1598f808617001c0338809049e07e424e81451ca2097a127c24f06163eaa150c00700ce02bc81086530ca219540ff82a304f232b402187b7001a400c11d90a305c207945a080e101be24a4009813d093a49b407d801f03f2093c185896c849f0aa415e8f9883ff08ec00380670f123f4c17090b504f2107c7e140af90920034003900300ce0c74057841f03fe1e248518cd101a207920ffc007063a32dc09b40af863a04dc3db87b5000e400c1278047165e194c3438c93054202a405783150bce239496a8a4903c607fa18ec849001a001c8018421083a093c1a19209000e019c65b9420849f001c033858d03ca360c1628f471e6a3b12006c00700ce492c92d800d100250842108136801b001c807800d0016093c32a8653249621243c4831d06460fdc68c40d181a20aec15e8e9b1d4e15dc72a431d8f12001c6ad431b9b060ac47818ebb0aee3c32043c087197903464b682c5072d021e04380d1072d013602682b31f1a1dcc7c341838f12060a18ac01b002605440c88f971b910c2e1598f86860b034c5c242f9800e03f403342f38db603d2008c01127950b8600884fa857300445e442a580223c7a14fc0111ac90a660088dbc81f3004407c42958022350a12ec0112681096e0088904849b004426b40cb8022032a111c01122a907b6008903a83bf00443c341d98022422a0c5c0111f8d03d6008866a80e30aa47cd404d83163eaa024ce0b04e23d2200ac2c104fa099470e401380e20054111800700260c4c3338993039a060402486bb26720bcc2ed909127b616b42db80f523be001c03381d904fa09c473582c505623d440268f4883b3001c03381d9057e0b141588e15009a382a0eccde104ca378a07ac011028e350c933404d9d5a4aa2024c04d009201c4111828904fe37da026c049044601c40098993000e400c6a787b705490126009866700e20054003806700924a0459786530d1a01341388e43058a0acc6f58db31c4901367bf82c5056639e46d98f768093005420e822300e2004c0e68c130626001c033810d047a07640248e0f03da097467f92f904b607d4328865b03be013c3f286f30bb21ed431380f505c20e6c02681470487090c7ab8eb11eea0a547b74243855e090a0f6c0710026001c00a82231826073420e80491c1e08f40ec8ee305721ed407a41df83be3dcc1578f9883bf0b041598f5680930d0c9f38dce802701240ef80710446001c03381ed0586088c03881cd1a9e0ffc84885530db2004a0f6c00700ce400c9d090c51aa20b0a024c24d0d760c1480c9045002a001c83d80710446019c20e81cd21223eec0248d3d053e0a840f68b5d07710126003907b0f2e004e0248012849b1aec18285db2032411400a800720f601c41118147053236cc12681cd21223eec2db81a9076a126c81e83e30025077e03880150446077c038800700ce0be415782c104fa390c17dcd571c490be611180071afe3ba20efc00700ce35fc9778d3f009a0ac415f8f571c26352475782711e9d01c600a8223000e077c6d8830b00e2132417c40718446005409f814d011202140ef830b00e236c482e81f917a6007c97140719b6201c417d430b81121aea038cdb1000e019c0268bd325c64b9c3138071232617ec170404d9ce6332c66682af04ca01347578e7885f7001c264879b207e4b9c67682e11ce6099473c42e1800e019c15882bf1eae35246dc41df8f6e077a152c2a500aa07e635886af18c9077e0038067002a04fc0ef822301b5077e0088015000e31e434890032126162c09f82e104461074042823b21f604cc044807f029a077c65b903b000e32dc8e581e52006019c3da8b5d090e33442b281f91db1077e00380671d2e1ed407a8fc31fa503d666080f503bd0be69738bd28403080416082c51ce10b8609f8bbe85bf1a140b042dd85ba0adc1608faa85bb3dcc15e8f608587092c1e982a58d5e1ac456c4299a07e4aa435d845f09ce138c69641ab83563eaa14bcfab058a3a3a134c7af11c900560038067002a088c6bf8667165e1a341348278851b0acc7c142879b3e0acc15e8f8484d3005400382231afe199c59786870d1a194c211829f07f60efa0d5c2731ef500561118423000e019c00a81b51cea028c15086530cb61adc403825d07ee066a00ac2230f361e5c3ca8423000e06ac0098667069a0de49fa80110446108c003806723fe13fc84886bb100e0d7c97180148357004411187970846001c0338329268615140d5911527e247fc90188b318a5066e003819b00cd07062db85a7220901262a2832904d2169c02489470382064a134c3290a8a4d0c0b38269031d09ee7fd80aa84d307042a24259962e0064538424d836a001c6e98066838307044bc4245982e30fc2938c4c840f)) (q (ReplayFast.packedGroup 6 0x108400680d70f6e1ed405d813f002a14740038cc1003e47d4357850503070d74024409388420034003879722dd005606b80bb025a04fc210841d001a001c94a83d101261e5c00a409381ae02ec096841d0842084430482130b6e49bc30585f9252a060c0a387b7001a001c1bc879d01260c141c19273064214aa05dc421000e003405d842101ae001c006801301b61e5c3cd8795073a10a400d80ad062649b40b7898100d10c4e496922f06262ba2231c4af189e1b3c289851508c61c12295c55912d62f842958bde87970f2c5d642c19a560b04689457f8a8a01a22bec34d00d115e634883c089f71b945dc4485873a13ec242416b9a4a33d42bb8d30809305ac13e80488acb11a41e985650a4e14f45fd456597ea14ac5f945599e0a0abc77345499dce0b0479c45238b46169c03540499dba09c46fb4015802a148c024827105663d42291ce0b0566385228ed16f000d146628c82af1dda1c4c77345199e161c4c782450f855e344a06cc80b01b213a4286c7950149142e3468509808e0c6a282d4251e0e398c157890b1dd10eb61ce83ad0a01140e1548e8e8a030e741d28195053913fe7848aa289fb09e427e82bb056e0aa476f91e91cb513f677e82b1055e39748f48ee089f710a400592b282d737ec1578df6802f005c16d406980d224ec27d816b15dd13ee5bb87b516f22d9400f8b668447194c11140938652024a221d28d03690cb61968b22847b00dc2214063847a018a179c23f05e51106220800689f3393400342dba3fe0b6a1bcc37903190fc62b683f085c739d417144f7846a13d615482b31b3113960c8835087ef02941fb44b3896634ec15e8d4c89670adc1608d9880ef20744368a1d14b1016602c8076822304442598e45023e3aa2259c119279d045e3228f151d5604547004113822e009c25981131be1133e6d589ec894b133c7d44117822e129226cd2810512005494082731c11135e26b82bd0582383226bce2f056e3852267c2c11ebd088626782bb0441133e11082bf1dc1098e6fc8dfd04c637da266ce9f057a3a32264c2a309e50c1e40c8823060e0c24002864d0525018e04f80631a6507b60f683bc896712cc601802689870e7430644bb98ea31dc30644b99b2a365c30644b398063772179c69905e50e2e2e487731c7e490207fc0ff07b60f2c1e18aa2871300641c58389140912c673082bf1dcd023e235808e8953071c1184479976e272c29c852318d9044e08c81131bcd045e08b8478894b39240908e4682233c5473081111d55128e29b853b13c5123e122801908d112161df84f087b72a8400c8bda87af0f6c00c83d688f3300c724810f1d1903de33b904880cf003407b804b007a1ee410f806705fe3b22234c43915c2149c56b44398a7a14ac56a43fb8e4e49f421c40f78c4e03dc35e87b881ef11a43dc806701ee0836346831a81ef019c10f85550c4e192c2d3823b09e613ac0b081ab0c120fec1b38345041a421407b829480cf0a8c0334469967a4de43dc42238cb612c411144678c4e50dc18d8161259911961df84ea854f37a42bc42a1854e0a8213dc2a704f5116e1538b5c802f0a9c00b4459854e496a0d2c2a70349019e5ad806680230044033444d9ade019a174c2e900cd001e0038066888f0a9c85f4445854e36e2220c2a71ccd10fe1539020887b0a9c67f442f854e25c2215c2a7229910a61539028884f0a9c5ab441b854e4eea208c2a716810076153801c881f0a9c473440d854e3422203c2a709911016153883287ff0a9c92c43fb854e30c21fbc2a715d50fd6153885687e70a9c63443f1854e1f221f6c2a710410fae153940c87c70a9c66e43dd854e4ffa1eac2a726390f1e153905a878b0a9c8b843c1854e31e21dfc2a71fd10ee68c88066876f0a9c83d43af854e497a1d2c2a721750e7615391ca872f0a9c8fc4255854e09521b1c2a706c50e0e15392028197032c0334377854e4ada1bac2a725510dce1538c8686e30a9c656436d854e44fa1b5c2a71ff50da615391a886cf0a9c80e4251854e09421abc2a720d90d3e15384cc868f0a9c7ff432b854e3faa0c5c18b00cd0c76375806685b30b6403342d585aa019a124c24900cd0b36166806685a70b4c03342d785ae019a168c2d100cd0b3e1678066858f0b1c03342cb8596019a164c2c900cd033e067806686370a9c59742ff854e0bfa180c2a706010a76153829c81c30a9c07042e385c6019a18ac6ef00cd0b6e16d8066861725dc03342a38de2019a06ac0d500cd0a8630285ff0c16028492c90bf039907fe9fb8d32839708d415482af1a7506ae310879c81f70aec15e8ea481bf001c03382bf001a0aec69d80b323fe39d464b879b1b710036003800d203a1a4492f87531fea31e4194879701f606ac003806705760b1478c8f9d1c5e3b4c20f81f31f3e037c59141ab801a1e5c0038691204203ec63c800700ce06ac6f3828904e20a5c72f8e768357001c03382bd050637b20aece5d057a399207dc00d0f2e001c348902118f2497c3a98ff5203a019c210841d284240141b480fb1bbe09c472c40fb81f607341628ec526163cbc1ab81f313e903ee1628f24815f02bc15d82a91bc9037e1ab839d26d61fb2057cde70562387a006c0af000e400c006868d165e011c2c6800b1216019c0f29029010d02be0039003001a1a3459780470b1a) (ReplayFast.packedGroup 6 0x18c035c2830975018e0b58235055209240038005068a16b47f3823b0ada16ac035809f00c60a6403b406b82d600142cf85a9093e126c2d68fe7068a08d4154806b01960aa4003915a819708d415480070c0618141de8cdb18fa348408a83a31e0101ae11d856d0b5216b4065812f1cbe01aa002c135000a000c2d4859f121a0b4c24f813f101504d6002817d026a242c27b417f847615b42d4859f093612641b9807482fb000c85a41358c0617cc16c879c80eb0204065400582d6000c235823b0ad615b42d485ab0b5a167c156849f026a083c61982f5000a32bc6648cbf12ca25044a592891076334c11a88190d9609b42c7802b051e32e46618fbd07360c9c1af8cc4800b0bd41948567018600a467e8d8f128207cc41f88430a960c3c3f887dd158605f40bf83c3000a01d498142f599ae030c6d0420f8b3e16a4156849f000625941ba82d4826b167c2d482ad093e1a1c0b5800306c204d4001816b0b3e16a4156849f0d0e0bd419d820e86c30bd41078cd70677259419acc5705aa0ac411a42f585ca0cd2156c16b08d625946d882f5055a083c19ac33b0186335a156cdb10652159c2a582ad1b4233f46c7839512b50c3e1cd85670a960ca465f8da119fa363c4a0802f107620fc41187f1066a05fc6c4830f06fe2ad212bc0c3050a09ac665825719710bd60b589651b620bd419d856713110cee10780c302690ce666781f31a1904d66578577199102c630286010ada020409a80b11a6505ae0b586b902d600f498a896485eb34440f98cd682d70cec003859f0b52127c343856b0ace1d5c1b082f50ace0ce4784816b17d50bd619d800705e90cee2cf85a9076e127a17ac59f0b52127c343856b0ace1d5c1b082f509fe0ce619d83391a210bd61b0859f0b52126c2d68fe7064a180c2f9879d06c216b47f382cf046a0bd430286030ad615b41dd83bd08020c8a192c22d0aae08a217ac0190ad6159c2b6832505ea0d8c5f583db02e60e8c68042f580320f241c68a4c855b0bd42a5419188d601966588d2b1a4a33d404c81f300c903de00383028007000c1c185530c0217cc0c884f101ee1a3401582350daa109a0c8c38309c6000c2a980f719be13da07bc00d05f900b611a802b85620aa465f40038c0217cc00182a309e1000e25e846b047615b42d680110006020c7f382cd046a0b4c16c85670ada16a42d585ad0b3e49241a1802d005636441418c98805719dc015402d9b320a0c653402b8d8e03dc446888f103220f421b8001005a0a4c1d18c9080070b3411a82d9000e0e0c2a88553097a11ac2b3856d04624e0c0018d2b1a4a33d463e8677005610dc82b889101ed000e1188d25097a08ec2b3856d007a15740c88d2719ea19c401a84371076206400183ab05b2392c16989391a5608d468e82ad19b50eae69284bd0c0217cc2788cb1059e08d40f98dae8007000c16043838c0216a42f9859f09d613b424d849906e60b621bcc1e514ae006450043639e1228f21a6ccb119ea07cc19c84fe858332c415d82fd1a39000e1608e4b000608d434682a9261a3472160c2c10a1e0d32160c2c10007392c0018d2a869b355c11a431386c6001a0eec2b103b90c1629b8543136507e615d8cfa812307e404842c399f60aa473f42af8a063a0a085c00d0215092e0fc8e888217092c085801505b5095665f82b71969092e36a810b000e4a249ea8681002a001c93b800701be0bac13f8e6e82cf02ec3558167268601a2093c0150442001a085c90b1aae001c40580130822005463f81cb0f361e543cb8049024e1014832821d008a042a121c33100d108ae11a82a91b25084e12a846483f30aec1548e7c81270a249f5404980921e5c04941698e3a1c4c0b44093802a001c0e582db18fe012404981f901b2005400382db1016138c2738039008246241a985450426348c35d4213802a001c93c908f049507e600a800700920b6c3cd8093039631fc10981f90f2a0ffa109c0930f6e08aa108c79b07b2035c9ea41f986a613f20c1c35300d105a67ad82af1ec9042e16d800703ca4e0c08540bb86a615fa049c09301760d4a085ccf71dc902ee04980bb069a005416d8041000e072c63f8049024e042c1d583a920a1042e009801505b6010420b8007009231fc0e5810b024d02ee00a80bb0845035e3ca90508177004c00a82db0082105c04986ab06f2001c0a28cf9025604f43db81cb18fe012405d80d7024f1e6c3ca841a81af418c07c83cb08d102ee0038049002a0b6c3cd80130082105c04986ab069a0de40a28cf9025604f40b687b70166072c63f83170f2a101414f84e720c60a54170887f0b7a148c34f9279163e07e45f38438812701a4009801505b6013e1949343209a1512024c1b5002b1ed406b87b70026003400380bb027e051c0968015047e0e7422d8db507c636cc6ab84870ca6196c33190190092013c313812705c2136421e801f1b02024c93590ef0ead024e85185830d4e15941618fb2809f10340034049a032196c003825f09b1005606b80bb027e108400680070a3a0054203840d04be012200ac0d7002a1ed4210841d001a02ec09f8147025a024c28e879507760ed40b4839b06f204340038463052a1c2402781830a32090a0c1c0bb09ce035c096813f06ba1aec0e09268802b035c05d841d001a00540038421027e14740c18e0e802b)))) (q (q (q (ReplayFast.packedGroup 6 0x159c1fa403b8176042c00f86230ace005400388ab00921b5401d887f0b42108c08a83a70e6a0faa01dc4e70441007e06b87b70176005400f803b0846013c6ab804907fa048c02a831927060d4a01dc127003f035c3db80bb0216090400a8007025e355c00f835324da105c1ea803b07660c5c07582e10d3e037c17587a8803f005400381e50326151402a801f155628fc0b9847b07cd015613780550d8504d61e38214825f035c00a800700920b6c10e804f07e64e0c0c1412387f20ff4190411588460e9c220832081af02ec3cd8015000e035c16d811502330ecc1d241158176035c00a82db0daa001c650803507e903ae003809324ed035e05d8d57021603ac00a800718fe072c06b40eb8026005400385f901d2012416d8219054103a630585ff0c0a17e41d883ea817700540da80e907620ecc17180a3000e12cc2f880bb008210ac1a78013082e188c26140e9802a066a06ece9f1d3a1c3475040cf8e1a3a4a065cba500462a3a010c38915a20e444fc400f8482003c01084e481873f4c09140b1847608fc0da409f894a0af415b8f70813b1e5c171409583f20b0a03ec03d03390196616806480eb067c1a5806880d7243c0c44065935e02f456440638086119a02bc147101500d612a82bb057e34ea015c39300f900160a182fc800700ac02b80050006159c94d91850d2608ec2b585ab0b5a001c01a82a30eae3fd41a48fe7095a350434f836f00ed015e01580030096159c8c2823b0c0215b42d485ab0b5a167c02b84a1000a001c15184490022033c0418703054a01da02bc02b0ace000c8c285510aa612342d6805706923f9c0318007046231f41448d2680c7000c2b3918509c215442a9800d04620b0202bc0030ada40f400183bf000e159c8c285510aa6123427085ad1fce08c41a64035859a0b3c155402b8ace000c8c2860306160016a1b8003805605ac00283490c0617cc3ce82cf046a08dc11d856b03161a5401a83430652000c6d08d8f1b121cb4212867b07460f5c417882d110a0c1c36583551aaa07d46ce40038c0618140b58005068600ac1a485f30f3a0b3c1de823505b2001c0018063050a0a0c1358c85197235646ae8d61092a106402b40638c0605ac002802b069217cc3ce82cf05b208ec2b5818b008e16a42cf869f093e12640588d0b038e0a1469340579abe0e8c2638c24806b05ac01580050692180c2f982d50f3900ae0b5800506860d242d4859f0056014c24f8db10069014e3438250806b05ac002834912c900ae01580050a1600be0178ccf057a32fa017c2bb058a3662015c0030b52167c015802f09ee03740bf814106e2127a017c0030b52167c486849f09320504405402b8a1600160028691006a10fc01a8063000600bc65f802b058a08d49448d98805f00d4002802f0b3e16a424d86910006014c17e814f19620b1419a8d2a80a7167c2d4802f093600d400183010216053c69582c5196100d60b58007000a16b40178fe700c60d1419486050c0600d40be930f046a0ef467e8d89191a24c41d18a4d00320df403a832c806b16b40178fe700c6000c01a82c7059e33f46c78d99197e24c426581f313f900d6302816b000e00142d6802f1fce167c2d4849b00c60d143018235077a00d416a8191029e456a01accfd1b1232fc49883a303e627da017c06302d600141a283290c0a180c0178db119fa363c6c4803500a60b3c16c8235077a32fc1d181f3013d014e2bc8004805f001434883c100c605ac00283450652000c235800700a608d4163817d19fa363c6c48d99197e07cc01784cb0b662b2441f83930fe205ea029c46b02d60014031803d068a1ce41948003047618143018561046e0a2c1de8065261e24e467e8c731b1e36246cc8ce702be00d421283a30cee02747b4881b104a20f43e08239061a091c21b805700a60d6c39785750ae612fc2f781f1013d0196301860505160ef4003832908d604dc0358cc3195e332466783a3006a027c00c81f1184a019404a81491e0102562b38007003230a42b687fd149a020c699809514fd027e003809e80d71814301828b077a001c194809900d634146e18da503e600bc36383a305262aec40d83930ce901ae302860305160ef40038329006601ac19c8d0d1b5a0e8c04fcabb07260df40bd8075860e1fb2035c67709960ad42d9406382d600141a2832904761814301856d05ca018c0358235077a027c49c80c309ea01d4065849502d608d417284f5000e0d1400180e9074636946d68ceb1b4e131408c841913bd03a60b5823505ca13d400386030c0a0d141de84191719032e17280c309ea254c11d8939019603ac0748da881d703ac1428cee81d70e8c8c3881b104a08e414283591ac1032e003823b127200f42b685a900ba342c69981bb050a37046d48cef084a00d420c83a301962762074c7191b59032e0af8095000e08dc8c3881b104a1fbc3e0823902f603a4075835500322c3c613907910b5030e15482d8813f180c302816b000a0d1403583bd046a018c06182e50006159c2d585ad198632bc09b83a30832042c6148abb02e6095c1428a4d06de332c04192dc80d7018c0b580c3000a1a440be806b199e0f04167406b8ad616a42cf806b09320bcc3888cd280d7125438c8cca80c705ac06186050c0618042f9806302fa01aa031c6030c0a05ac06186010be6) (ReplayFast.packedGroup 6 0x1112114c45d01f1042e3ba86e30215078e2eb80f883bb08a40f1854303b9092601e92e7132219441028252839327f400c81c8848f3b1c0d2413b84364d7a003c0070275057e003815e827f001c09f4245800e233a121c007130508e6003832480cb001c0324237800e13fa03bc00700ed08c600384a8845f001c26740ff800e03fa116c00704b108a600384a28313001c0c44227800e4ef2111c007141d0886003895c843b001c3684219800e0f9210ac007202d08460038226841f001c42f4205800e0fa20fcc007257907d6003822e83e3001c49b41ef800e24ca0f5c0071269079e003822c83cb001c11441e3800e31120eec00713bd07560038aca83a7001c62841c9800e29520dfc007159d06f60038ac8834b001c5cf41a1800e2e920cfc0071455066e0038af4832b001c5d44193815e11d404a418b800e2e820c2c08901f105fe0038ac10032309a0bdcebf02b905be3a9861c82cb05940b4c3951d7d05963d980ca82bb001c5d34135800e3c445c64127800e319a085c739035503e675b8007173903de00382308197001c06540ed807200f417140cf800e32aa035c00700d614e4296409da36204da03ac00716f901060038ac90046062201dc007187614dc29e818a8043001c3dc401f803e1e5c09b401f813a50dc3138797073a13c200ac007045e0152009c297019e3a42007c007151d003675382bd1d29001e0068015001e00ec02080ed05c6051400384b3036a01d405180210ffe01040098007003e425c4f4834b069e13ac9528135270503b600f879702e501d6007802100d200ec0208013000e007c84b89e903424d0c0cf82e30326160c87183568083003400f8007002a01d40b9879705c601040d240df921609e2050c55b014101c606f80711c5d037e15982bd1c3d034e08c8e2e8143078c048c091058a1332048cfa905763a7a040c2c505763e7a010c00d002a066c08580070c4e00543ca800d000a11441ea8347006a32840ca400f883e00ea002c0050042003c04880ec801f0614002c0050dda008407b81270f2e1e54050816509c6139c06980cd02ba037c831849d011202040078d3281bf03dc01080050dda1e5c3ca816502ba03e409384e30c4e037c0b4855902de0a54207848e82bb1ffc2b6815d042105be0de842d039214f458a41698f72138c7a6855902de17745b140df8f72033406984e30ffe050c09581cb19f208440ae8169042e3d3410280df02df2eb41e1824481bf138c06f800f14e905a60f7848f053e313c80b938a81f3049c0b2800509ce137427180a10f2a1e5c37680210ffe03dc313905d0f661874007816f028604ac09e81cb19f249e40b4821102ba03e4384416f8c9624b40ae81bf02dd059607b82ff05b5028607b82ff000a1e5409380210ffe03dc16d81cb03ba028482886bb0f2e034c99c879502ba139c831817b270605ba0aec7ff02ca05720bdc7ff04ba06040aec3f106a1049e07b8127000a1e5401080f70c4e0bf40bf816e800b06d405580f7000a05ea010c1d300d2075407b815d20ba0f4c01041d380d2075407b862703ca1e5c3ca81d303ce0f74683834083cf05fc16d41e5836a074e0ea81d283bb0b6c27181b482bb07540ae87b883ab01a40c2879701224d0a0c2c18501ed05ee8b780f682bb1ed43c1818d01ee189c0ea82db036a02840e586e90dda07640ee81e502f61e5c03480d309ce18d4828818d03ce07bc0ae829f06620ea41918b730f61079e1f88165066105ee0ee81d502f507960ee81d503ca05ee07b87b302f507960ea82db01ee06d43c180a101a6077437486ed039618d482881e5080609341da41e5836a196464487970485077607b8f4d01fd075617f80f683a70bf407b41bf901e4d7c9c140f7854602ac06a80f7036906f60e989868377124c35d413b82760f820cec39d233d064600a8302831f0dc4166418b80322b4a0c1cbc10a422ee20bfcc7f03960ffa050c0a3014231fc0e5905082fb06f475e417b845e33ca0b9d3430af905ae00a82fe82bf3144625851f176d05760c781bf032d040e1a383bf020613c40518376827f08b40338230826b006c1ce8501065607ac306412f8bb20752093c2fd05b5033e16280ce82470aec6f64119857a0b146f3411585663e12038c2a91c4d013602682bd00e103ae7c282b11d1903a60ee82ae81bf18dc27484e70ace419443f83ff0b46230206cc04301b100ee07480df002a001c01d80e901be001c05184f90ca610fa074c015000e09e406f890b19e5037e00a800701be015602a82bb05623bf206fc007002a035c20580bb000e1e6c22240d799620aec68e40bb81763c6415d8e6481770b140ae409386864eba048c00d003d015672d82a91cb90126048824a803f005400f809d003e1e5c00a82f9000e012400a810b036a028c4058055009f40647264049848200540038049036a17c425980a3009e0ec41118e4c80ab001c00a82dd027a024a027c0150092079c0da40498f2e007a01dcd5701f9007e05d810b002a001c00f85670c4600ec20f80490c6e087402782db09ce419402083ff10fe0da43059130809f00ec024841f0176042c00f8623000e03a402a887f0b4e04d2024c01f017601240278055800e03a408586230ace005427384db194218341d98312809f01240038119003e02ec085862310fe168400380490daa)) (q (ReplayFast.packedGroup 6 0x306049816b04f102f6049816b009e027c0a080628127027c04980c1017a0012062c22f0032088a060c0c1013e05ac070804319e5030604f816b0016033407380bd9216027e0b580bb02d6003404f805501ae1112011c0230432012205cc68d25124f5476780e8813f05ac205409789be4eda049c0a3085101f603e831a810305940334051868a0e5a015c00d08b61e72014d4370829004e11d823f000900360b5879b0c4a189c0149185001a004c040802b01f200ec2388056807703ec14b402b8c4e00340148625230a1e6c009802b007617d43108081017604c402840818f36189c00680290c4a4614009802b007642d409e82788057146c24e80f900d642d4147824e8027189c00686210056004a035c05708e6019606981190245015e10a82bb058a3e92015c02906e61a1c01d879b0c4a189c8c2800d0a3618841b8831b026e05540238799033a0344015815f176e085417384c51d2100ee3cd86250c4e00a48c2800d0a361884093880b007603e418080f70f32176c02b83730d0e126c22e84790a12034202bc127007603e4405851b230a0c0407b85db093211740b4806a807714fc29a818880531e6c00686210c4e00a409381dd0a7600641828188805300ec00686210c4e17d401482e3016206d4208840d025604f40518d3309ae0114148847301f2014689c8174807700ec3cd80fc80771e6c00686210c4e17d418080298a3605d4009919f22724354096827a802703e401d85330311003600680b300261e6c01482e304420c02014c013005201440a7830080a31e64006801300520144162879b05761884312862700ae1aa434383b70636011c393889f063e115c9858379039247440608a0280af1e6c00682c5284605ea028c14d060100a63128627230a00343cd80130c4200a43cc8057029602cc05d4029801a02cc3cd87990c4a189c8c2802b005202ea015c2bb058a3eb47d280b3026e034476981f30b8a152c7ce83c315860e9c20980808053189c3128621001a1e6c05982c50576034c01480c103122edc2df828907f500a600680b30c421e6c3cc82bb058a3eb431280931f3a004c2fb85f90c4e019409c8eb5012e034c028810d230a3e9433d860f00562b8c2a58e81005100ae086867b001a0b1415d86210c4e15c404f8433005206fc1c5817a80531cb41998029078600ac3e887d3104621ac18483810e81027e0c480c508ea0fea032c0b30576034c1629185024e02e40329427017a043c1e683c301a22a9c55f8f191d6a08446684057816602e4a1380d1046202ea009c79b001a02cc0b58090801b1e6c313800d1016015c009814303ad015e3cd86271016051402b827900ae014e85a804e808342d407e4013813e42d4143400d801a0c0400682e50026188431286270c1e17d4020854b037a06fc8e886e510f221f441b889b09aa134c39184a701f21bd48d081d48083003417280530c42189431384fb0dca2edc31286270c1e16fc11b879b0f3205b406e8d83230a036a006c0130c421894313879b05c61e648c2800d042a061c74884fb0dca010411681bd176e15dc9904187830e1e6c31286270122004c310860f057a074c2a581bd037e08048e880f910f2153441b858503a9074e3cd81870496074c05d424b8f36189c312862100260b8c8c282150f32003430785710aee068411bc02323a22f9c44a8879045a17ac41b8998842b3a2c15e8e9a830f049c31086250c4e1e6c3cc82e3012203dc00691850abe08dc15e8187092a08520c3c5db22e60edc343831b030e091211bc79b05e23a4210ac17b0ee63a3a009c6270026202c3108237024e0bb43cd80f71d22183c2fc85f5014213ec98c8e5d01ca07d496a82151bb108de0098300828f127412540138c4e004c11b8143028e1e6c0ebc549216a075a11bc0130f36013c1778627216a08dc08ac1151b3d08de0a28278840346544a1816d0e720a82009c6210c4e0bbc00984fb00a7014c3cd8e91029e3a7a009c6250c4e004c5db81d30dca014e3cd8e64802716fc00982ef003218943138e611cba1e6c3cc83cd029a036ca1082371bbe46148028d831cb20d0c13a80531cc5004e00c862700262a4a0e9c6210c4a03740b681d30c4a2a5a0e9c01903a6008c99089748027183c320887d11361b941778fdf00260fea06ec2010549004e37a86a90f3603740a78012854b18944c442018f320a840a78ea31ca61e6c2bb8201286e3a62150c6250c4e1e6c171918501a10896112812683b3076402f429f8bb603e214cc69d0d32145a14acf391e761c4478a404f82f606d417180a30d5e013c16e429398b61e641d642919eba0af47ae82b71ed90a3e23b84711c720acc710428d8c224492145cfa108ea3e9a0c5ca950032062a129c6af02f508860a780da843b1d0c00c82208307127c07c417582ea060a109cd57000907062fd8205042506761b6819c827f001c024412585b62d14016815502b60704092843b05b5049643a86990d361a740928253027e08743d8426f8f3600d212ec6810aa64f5212cc62706561e7212bc203002909563c1879c81ef03dc05d4157875a0fb2088c1570222049a0a8c151079e049a129c6470dad037e06f8cf283971acc0bd40e781ce03843cd8c7f03961432128c2bd261507fe1468fa4836306c40ff424d867e0a42125c47501f100d616d8ca1006a) (ReplayFast.packedGroup 6 0x1f3c42887770215006e1c3817a802f1ce400186270546095200ac6850f8500362a880f8800f00fc003800d0d26461493d908301350036003803f001a440c3cb800301120ba40448190801b001c006908312b22594003800d002e420c06380150c424d7c0e38352802f070c1a94015800e00fc00690830896124404182052516017c102820f245a1e2c1a9400d800e000c0c6800d063a0c544ac942b0ace162424681c70386203c0fc81d9004100360c68007007e0054006808302ce34ca006c007226618940068588802b00fc00d857f032e1894006c0c302e5001e113817a800700540b58003000e0b8c076831b000605ac00382e30d22000c0b5802b000f00340518015000e111a006c1f902f60054001816b036a0dcc27b8007001a01343c980a5088d000e001868d07820052001c16b04de355c00a8039000e05ac0068017000a138c27384dd038203641b98003046a03e415486050c06363c6c984710971005600e80071016007c00e80150425007e00a804e803b00540b5800d006a0b8a00ac03b000e049c0b582f1004604dc0578795002a007400f811300a203ac01482090a5e04741dd804902fe0e7c73d401f807605ac011801f0086015200ec015007605ac01181370f2a00740168007024e007c17893d30052151c01040298226080c0284015804605ac01d801d000e00540178547095e00a2017c0150082049c08381128047007401d8007024e05ac006802f004616c4025879d008e02ec08984ef09e642e41a389e9068a0efa011c02f000e049c01d816b00a619240114053878e044a028cdfd0ad2047472e404b803a00ec0b58e19065619240548150805f008400fc01d0076001c0b5800d0f061ecc00f879d02ca00540fa8023878e054200ec03b000e049c0b5800d003a1a3494493d5168a00b41ec80230f6600bc0898257119500be01187b3003a00ec0b59289168a00b4006868d27aa0f643698795078a001c2ad8a49009607a48ac820b027d008e017801d007605ac9448b45005a003434693d507b21b4c3ca83c5000e012c0f480510ab629249f9820b0045014600e803b02d64a24020802e8097007401d816b2512001c00a80418c920152017c01d007605ac9448b45005a003434693d507b21b4c1e28007024e044c05388cb040600540f28647085e01048c285a5233e018200ec03b000e049c0b5813700ca00bc1b6801d012204740908e910e1e3a4a00ec03b02d60074023c64901750076010803b02d604dc01780a90f660072017c03b000e05ac0938113079e192409b802f0c1202b41b58a48805f00ec003812702d6044c1e786490abe028422e8633005e04dc00684b502ae00ec003812702d6044c1e780438c92008201dc0071016001c093816b00761164102804309c60364001822b0a8203e2021c459040a00ec003816b001a13dc021879307ed010e003812705e200343ce8783008603e4a1b81610aa20082021c03b02d6001c093804309c2150408a4043807605ac03881ff08ea0dc4127404180c602e201dc0071c9500760b582e3001a04dc22d879d06ce0e74003829d01ee073412281f503d224b200bc80b000f05ac00b801d05b650dc003837300761aec80c837504ba049200ec00d0076005c0b580570069005e01d890b002e084c01d401780760dd4003c03b0082001c0a2813d002e23ac27380450d16233413085af08be007400681df0835005e0208007027a05ac0a280170552127407c803b0086011c02584731aae3e52025cd571f25011e09e82a905f5010e09e82a9028a127407c804308e211dc6ab8e20808704f40a28d571c45005e24e80f9002e010c1458e2a808711c423b8e28802f127402180f8800f05ac003800d006a00ea003c03b0d1a0f0401d879700a601440b580670aa64a240578007012a03a465e866f041a011c04385d1107e402c357801706521d1a003c03b02d6154c9448b450006003434693d507b21b4c0dc80410096025c23f8489077e420c11c8243040e07a4024820f000d019e01d80510d1a01f2029c05100761a34029405181f2072c028406381f2406c944819280873e9c0218e2c80a305ac074800d00a212140b580e90076003410280630576332c2224063807605ac0068d950889015e743803a80a300ec0b5928901d1010e2398fa2807705ac021805104a600ea029c55700f90146031816b0086014c171804106e601442ab8647286e43e2028c06302d6010c17183af02d6010c171837300c60034029879306ce014409b802f008208143a9918500ae05540ce89090c1a080c0f385db0e99015e0b58043026e0b8c03186910e960bcc102800d00a60d9c01780410272008402b8293186a16e4a30823880af0814280405382d6010c1718051026e00bc02080f92036015c029803b06e601ac048800d0c9207e40108ecf02ad018e0b58043005700ac09b405388e211d4048814b00c901460b58043026e0b8c020800d00a21e747e986070f0637bc70c810319aa019c2aa8b3d2106079a028c16b003d010e0218041028a018c027c16b009d010e0b58053001a05ac0da804309ee103402880ff040a106c3c9817b06e20132020c16b0126010413c405182d606d4058800d0f123f4c02881ec8083024c04f808102d60102040c093013e05ac066804f017a0204060825906ce0734062825102f9))) (q (q (ReplayFast.packedGroup 6 0x1dc2005c3a10efe07f494b81a326ca3f3a003c1f3003200cc1728007001300941f740078c2a190443e889b10f23f842df857b0996094c3934005873205ea000c001101a20640028007007a15647738f0504fe099479b8ef5259640b479d88931d55000601e8ee700023cc40038559066e08f2002c03d1dce00047988037000e15647828e010076099c0288ef51d561a7c81f84811e723cf4126880d10324b22000c007007a00140008685007a3b9c9458e010f7a0122000c033007a3b9c79b8673000e156478281cb000202ac730868b013200c4022805904662034408881310321fcc3ed83d7073e00d481291f312b200240058ec11c024c0c0208eab015e08a402781e300424e3c9638f3a806b001c01e8559015639847738f370ce600c411988110fe60f5c01c8241201600d42b7803d1dce3cdc33980630f2e013479e802d0e8a1ca407a4045807a001c0024001800e00f40028007007a156416b8f391e6e1c3479d8055008a072c812803500b2000479593d904520132000c007007a15647738f05073e000202cc03d1dce0cfc19e8f3d0db23b02000c3d7105e20b4800881900024dba02ac007007a15647738f050d1e3cf419f82691e560e7c1eb882f105a400440c824d000300047b4403d800600cc16982d5007a015479b81bb09e610241234055806600f416a8f3904e63bd4965870d1e7500f601982d31cc238040208eab007a0a2479b403da05a09c477a403b9e6e38040a38f30800f00ec01e84b1000e0b2c0194007807a3b9c01d80071c0239840208eab00a3099c1408ef5205a3cda024c2671de90106072810f0145001e01e803b05c63ce47308ee7006212c405480811d56010440987db000e4bda020c03d1dce19e401d8e61006212c419b8232800f12f40038408807b000c1638032807700cc6da8f3b0592355c79c8549121a1c3479b40399e0a0e8c790403380660a0c019805f04e23bca019c03d006606d4024805d18de4cac14a888b1e361c6c7a240338066242c020403380ba012402887cd007a3bf472e809900ba0b6c02a803b00723c4c78a84c700664b1c8b68f1a806700cc01e8efd0132015440d881f107a1f6c21b80c90cf607cc78e92db1d79014602e916d00be0174024932b04d63bec38b8ef48093017c6fe826b1bf100f602f805d007a01640c78151009237f46ef82bb059e381402885070e22381a028cddf1bfa029408f8e00809300f402e805f00b2063c0a880491de6396415d811b059e029477c85070e223bea024c26d000600f402e805f00b2063c0a880510a0e3c6c72e82cf1e321b043e680490dce3c4a028c05101490166131805904ce09b4770405980be2d64779403d807a010602f80411de609dc76e404184d60994770403d80be010401e8d1704d63472020c05d0f9a010201ec05d031e00f49bb8687040a01dc02d80a100b24cac088405b80ba023c02d808a80ef01749bb8205031e00f401c811100b201dc0b193c480ef01749bb803d031e00e40888059014202ec0d98076817701749bb8205016f47bc05b40a1830206a40e8408ba3de495202fc05d1cbe017434f805f1dc209f49738dfc80bf017402f835d0369017e02e869f205a017c0a88111017600e202fc05f00060b4402e869f27c6110a02fc05d205a1a7c65492e700be0bdc045934d22221f34023408b80ba000c3de868305a21e240d5802080bf045c050405da3ae022c02e8f17051237f401e805f018a242c34693151cba0f0419482cf25c63bf404c803d06aa02f438192db1e1e486c75e83070faa4c0a05eceef02f5017604591d70476030c4858419050a0a0c7318e03057600f402e82cf262a003c0f98ec30686030405e408b9e5a171c78b405f85ee475c01e805d0116017c14f8d1d25c606bc12440c581863c5c1448dfd04e6031477940c381861c64141826b1c063bdc062c05d04be1a8c33440c3850a3cfa060c78903d902f609a921b017a0e8c14282831e0e4b7ca1d40bd9e1e02f497382831bfd02f6351869f1e4e1c5479140bb85c61a0492a404d809a001c02740b183c60034325406b895e02c2029c003013601aa01fc03f00a502e60f180b8810f005c4404043917216ec02f8042810b115429385cd134d0196001809b00c901fe0f98e9880e306bc03f8083010a0c440d880871a6500be01785ba80cf220403887390862019a05cc01f0c9502c6114851280bf043402f408b821a022a057c10d020902b608681f4815304340c840a7821a0792052c15b024d028e0a98126814305640934047808e049a04fc185024d026e06a8126812f155409340958a9e049a049c14f024d02460a48126811b052c0934089843e049a043c0f3024d01fe03f8126810b085c0934083810a049a040c133024d01f6009825a80e316fc146405581be0152035c0030991019e00183b880cb0184224406380060c72030c0030545017e235808c80af11ac227405388d6112a027c4a101f1013624c80f88097126c07c4049891603e2023c54d01f1010e24180f88083125c07c403b892603e201cc49501f100d62e980f8805f118407c402d88be03e2015c1cf03d500a60f8801911f10096012801900ea00a4034837b02f500a600c802500ea420c00d819e804b009431c8020804b00640128023844e057200fc0f90aae049a00ec75d08aa1ab42e6852522be) (ReplayFast.packedGroup 5 0x2400f817b0b9a1ab404a80970a361b8c00c81a50316186c2538455108e10c4219816f07dd002600280090032188409d801a80430014044880f1311006e0cf801b00e9002e0bd800b001200640cf838700e9002e002821b0015005e35b82df00f900260bd801900120e640cf4009836e001400c85d9043623fc878812f21da074409a83ef02da078401581950ac6186415c80710c5a1df41ef815d15fa170c89d851b1186231c7f087cb11360bdc2bd90fd0d5e1bd410e872723f612fc0d24007835a00ba002c0190342002400c8007034a068430a8005033e290443d8839004e01b4012829f0042057400b853d1132165c77f402580320684065819b03b6001c0d280270ade00140cf8061006205b4014803500ea326c056808d0122027c0418053004a0b8a01ac019070a0572014c0190342032c0cd81db000e0694018817102ee05b40018035004e290443b81090b7e00140cf81ef0052033c04d8c9b00ea069c8bc912b07ae1e8c4164031948221e43fd8615006100d652088790ff618540bc803183ee02cc03340278032032c002819f004e02b4018817b0032468c1c280748063006401381a1148221ec41c8851000e0694002819f053e008429f815d002e1eea013c01901960684520887b10a221dc2df8563000e06943148005033e066c01385a7053e05740cc80690042005c1538431006a01d40188003013500d60d3876108de21a2018c08702da37440e680610c4e014c27880930139009e00c81a1000a067c00381a50006026c0188066804b1a4c02b40078032068429b8027000e01b400c81a10c2a032c32088791fc21fec0cd81db000a067c0f78029004a0fbc2df8035053e00dc0fb857b099600e201dc069071e05ea01cc019004a0fbc0bd85bf0d5e0a0c1fd4037803200c60b6829b006201d201ac5bf0c2a190443d883910f220dc039806f232a10cc0f981711fb6134425587c10fbe03c4358912b0b321702013c019019602b4005c0a90065001e00c81a10c2a032c32088830fd2001c05688af05ca00ca003c0190342185432088791fc2001c01283ef0b7e002c71880e3004e38441978c2100d1002e00c81a1019600140cf802507de000425e809f019e00fc8ca843300fd001e00c81a10c2a032c320887b107221e43fd8005033e066c012800707de4abc2df816d006201d40058b49053d00c61c2817a80170a6c0468c9a800f02d405f86150c8221f444d88791fc221dc42a810903b618a400c81ef005207cc003808d004a0fbc2b185bf110215ec8ca843508621304265829f008e1fac0c5872b17da03bc00580310e3e45ec3548453030500c636486fd0df6)) (q (ReplayFast.packedGroup 4 0x5c8f7801f9b2636643878d9c802f018400b4019800a006c005800d02f601840008009003a0bdc3578fa70a5e062c00681e3045201ac2d88129009d002e00e80050066192400c8001000a18c400d81e3003a0bdc019800b0042071c0e2817b0d5e007c6c980b71f4d008600580050036078c01080050036078c114804f00961a1435b80050036078c114804f0016000400486310d361a6414c85110c0212dc0038100804300040048019033606940c5846d114607ea00fc53b0349006e000801b001200740199083014d007605480008037002400c819b0016006c0bd80050d5a00042a080610bb217340ed863100f21f3400e80e5003e151c7f790f31c7637148a885b70b6a010a00fc00105ee14a40c5401d85ee01e42a0853121ae1f8c2cc912880370004123847d131100060028001044a002e00c802280030014000801f0016025428d801a801700140008097048d000600c800b034a001431080b90a660002005c0050c3e02c40008527031612bc0324009800a006400580890006002400e80210c3e026c05884f30f6616c42188195031602140bd402180320694005801d000a188401080050112006409d80b900f6067a00ec00b000a146c04b801f012a001400c81a500371ecc0c584a7000a00640ca821d003a05ea004c00b000a) (q (ReplayFast.packedGroup 2 0x2c30f80b1014e01842268019002e004c03080050f66003430f81e30c62406482282f7248e0054861801f000e00840d48011202234ca010c06123de0d94240916a802b08a45eb801521e5005e00c800b000a1ecc00d800d0002002430f80b1014e00740f18631035e406400b82f7005a1a6487080612186) (ReplayFast.packedGroup 0 0x17b072a003c01d800300020024002801b003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29835 : (runProg 6 (evenMask 217) (s29835,get4 s29835 0) p29835).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H4 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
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
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h16 h20 h23 h28 h30 h56 h64 h78 h84 h87 h120 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u92 := (R u28 Z1413 28)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s29835 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3460,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z749 u16 16),(R Z4915 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1610,(R Z5651 u124 124),Z1610,Z1610⟩,⟨(R u109 Z2322 109),(R Z6773 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z174,Z3763,Z174,Z174⟩,⟨(R u20 Z1005 20),(R Z5096 u78 78),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1866,Z5970,Z1866,Z1866⟩,⟨(R u113 Z2549 113),Z6965,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z347 u87 87),(R Z4143 u78 78),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R (R (R Z1250 u84 84) u87 87) u120 120),(R (R (R Z5232 u23 23) u87 87) u124 124),(R (R (R Z1250 u84 84) u87 87) u120 120),(R (R (R Z1250 u84 84) u87 87) u120 120)⟩,⟨Z2026,Z6190,Z2026,Z2026⟩,⟨Z2830,(R Z7324 u16 16),Z2830,Z2830⟩⟩,⟨⟨Z488,Z4568,Z488,Z488⟩,⟨(R u28 Z1420 28),(R (R Z5524 u23 23) u87 87),(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨Z2196,Z6436,Z2196,Z2196⟩,⟨(R Z3127 u62 62),Z7570,(R Z3127 u62 62),(R Z3127 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3525,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z813,(R Z4963 u124 124),Z813,Z813⟩,⟨(R u128 Z1671 128),Z5697,(R u128 Z1671 128),(R u128 Z1671 128)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6811,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨(R u65 Z225 65),Z3842,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1091 u87 87),(R Z5116 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1888,Z6008,Z1888,Z1888⟩,⟨(R u113 Z2613 113),Z7024,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z372,(R (R Z4370 u23 23) u87 87),Z372,Z372⟩,⟨Z1302,Z5284,Z1302,Z1302⟩,⟨(R u56 Z2052 56),(R Z6250 u16 16),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R (R u56 Z2862 56) u64 64),(R Z7347 u16 16),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z4737 u23 23) u87 87),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u30 Z1470 30),(R (R Z5544 u23 23) u87 87),(R u30 Z1470 30),(R u30 Z1470 30)⟩,⟨(R u107 Z2227 107),Z6486,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z3232 u64 64),Z7667,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3639,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4988 u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1771,Z5761,Z1771,Z1771⟩,⟨(R (R Z2459 u16 16) u64 64),Z6872,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z267,Z3881,Z267,Z267⟩,⟨(R u30 Z1113 30),(R Z5141 u78 78),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z1950,Z6056,Z1950,Z1950⟩,⟨(R u49 Z2682 49),(R Z7182 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z392,(R (R Z4396 u23 23) u87 87),Z392,Z392⟩,⟨(R u30 Z1326 30),Z5438,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u56 Z2068 56),Z6308,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R Z2968 u62 62),(R Z7389 u16 16),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨Z592,(R (R Z4813 u23 23) u87 87),Z592,Z592⟩,⟨(R u30 Z1520 30),(R (R Z5567 u23 23) u87 87),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u43 Z2244 43),Z6634,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3708,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z988 u87 87),Z5041,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u107 Z1819 107),(R Z5804 u124 124),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2514 113),(R Z6926 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z298 u78 78),Z4048,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1146 u94 94),(R Z5173 u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1982,Z6116,Z1982,Z1982⟩,⟨Z2731,(R Z7295 u16 16),Z2731,Z2731⟩⟩,⟨⟨Z429,Z4468,Z429,Z429⟩,⟨Z1398,(R Z5496 u124 124),Z1398,Z1398⟩,⟨Z2102,Z6382,Z2102,Z2102⟩,⟨(R u43 Z3009 43),Z7429,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u45 Z628 45),Z4861,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1573,Z5603,Z1573,Z1573⟩,⟨(R u45 Z2300 45),Z6716,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3465,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z758,Z4922,Z758,Z758⟩,⟨(R Z1619 u87 87),(R Z5660 u124 124),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u109 Z2326 109),Z6779,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z185,Z3773,Z185,Z185⟩,⟨(R u28 (R u20 Z1009 20) 28),(R (R (R Z5102 u23 23) u78 78) u87 87),(R u28 (R u20 Z1009 20) 28),(R u28 (R u20 Z1009 20) 28)⟩,⟨Z1874,Z5978,Z1874,Z1874⟩,⟨(R u113 Z2553 113),Z6974,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z351 u87 87),(R Z4152 u78 78),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1276,Z5247,Z1276,Z1276⟩,⟨Z2034,Z6214,Z2034,Z2034⟩,⟨(R (R Z2837 u87 87) u120 120),(R Z7328 u16 16),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨Z500,Z4588,Z500,Z500⟩,⟨(R u28 Z1425 28),(R (R (R Z5529 u23 23) u87 87) u124 124),(R u28 Z1425 28),(R u28 Z1425 28)⟩,⟨Z2204,Z6450,Z2204,Z2204⟩,⟨(R u126 (R u109 Z3141 109) 126),Z7574,(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3560,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z824 u78 78),(R (R Z4968 u23 23) u87 87),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5711,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6822,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3848,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u30 Z1097 30),(R Z5120 u78 78),(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨(R u45 Z1898 45),Z6016,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2628,(R Z7056 u16 16),Z2628,Z2628⟩⟩,⟨⟨Z380,(R (R Z4374 u23 23) u87 87),Z380,Z380⟩,⟨Z1307,(R (R Z5419 u23 23) u87 87),Z1307,Z1307⟩,⟨Z2056,(R Z6276 u16 16),Z2056,Z2056⟩,⟨Z2893,(R Z7351 u16 16),Z2893,Z2893⟩⟩,⟨⟨(R u107 Z542 107),(R (R (R Z4754 u23 23) u78 78) u87 87),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1504,(R (R Z5550 u23 23) u87 87),Z1504,Z1504⟩,⟨(R u107 Z2232 107),Z6514,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3237,Z7674,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3654,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z926,(R Z4999 u124 124),Z926,Z926⟩,⟨Z1778,Z5767,Z1778,Z1778⟩,⟨(R u128 Z2481 128),Z6895,(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨Z272,Z3885,Z272,Z272⟩,⟨Z1124,(R Z5149 u78 78),Z1124,Z1124⟩,⟨Z1959,Z6074,Z1959,Z1959⟩,⟨(R u49 Z2692 49),(R Z7186 u16 16),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z396,(R (R Z4403 u23 23) u87 87),Z396,Z396⟩,⟨Z1353,Z5458,Z1353,Z1353⟩,⟨Z2079,Z6330,Z2079,Z2079⟩,⟨(R u126 Z2978 126),Z7398,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z606,(R (R Z4818 u23 23) u87 87),Z606,Z606⟩,⟨(R u30 Z1525 30),(R (R (R Z5574 u23 23) u87 87) u124 124),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u43 Z2248 43),Z6658,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3716,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u20 Z993 20),(R Z5060 u78 78),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1833,(R Z5825 u124 124),Z1833,Z1833⟩,⟨(R u113 Z2518 113),(R Z6930 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z305,Z4084,Z305,Z305⟩,⟨(R u20 Z1213 20),Z5209,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z1989,Z6124,Z1989,Z1989⟩,⟨(R u126 Z2768 126),(R Z7302 u16 16),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u65 Z449 65),Z4492,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1407 u92 92),(R (R Z5510 u23 23) u87 87),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6392,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u107 Z3041 107),Z7442,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u109 Z660 109),Z4893,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1579,Z5610,Z1579,Z1579⟩,⟨(R u45 Z2309 45),Z6725,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3493,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z774,Z4932,Z774,Z774⟩,⟨Z1625,Z5665,Z1625,Z1625⟩,⟨(R u45 Z2330 45),Z6787,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z192 u84 84),Z3816,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z1065 u23 23),(R (R (R Z5106 u23 23) u78 78) u87 87),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1878,Z5986,Z1878,Z1878⟩,⟨(R u113 Z2557 113),Z6978,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z356,(R (R Z4178 u78 78) u124 124),Z356,Z356⟩,⟨Z1283,Z5260,Z1283,Z1283⟩,⟨Z2043,Z6226,Z2043,Z2043⟩,⟨(R u56 Z2844 56),(R Z7335 u16 16),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R Z507 u78 78),Z4624,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u28 Z1429 28),(R (R Z5534 u23 23) u87 87),(R u28 Z1429 28),(R u28 Z1429 28)⟩,⟨(R u43 Z2213 43),Z6468,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u109 Z3151 109),Z7612,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3602,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z829 u78 78),(R (R Z4972 u23 23) u87 87),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1731,Z5725,Z1731,Z1731⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6833,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z244,Z3860,Z244,Z244⟩,⟨(R u30 Z1103 30),(R Z5127 u78 78),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨(R u109 Z1924 109),(R Z6038 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u56 (R u20 Z2647 20) 56),Z7077,(R u56 (R u20 Z2647 20) 56),(R u56 (R u20 Z2647 20) 56)⟩⟩,⟨⟨Z384,(R (R Z4380 u23 23) u87 87),Z384,Z384⟩,⟨(R u30 Z1313 30),(R (R Z5424 u23 23) u87 87),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2060,(R Z6286 u16 16),Z2060,Z2060⟩,⟨(R u113 Z2928 113),(R Z7377 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4759 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1509,(R (R (R Z5556 u23 23) u87 87) u124 124),Z1509,Z1509⟩,⟨(R u107 Z2236 107),Z6602,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3263,Z7819,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3672,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z932 u84 84),(R Z5009 u124 124),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1782,Z5774,Z1782,Z1782⟩,⟨(R u113 Z2506 113),Z6905,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z285,(R Z3980 u78 78),Z285,Z285⟩,⟨Z1131,(R (R Z5154 u78 78) u124 124),Z1131,Z1131⟩,⟨Z1965,Z6088,Z1965,Z1965⟩,⟨(R u113 Z2712 113),Z7215,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z400,(R (R (R Z4411 u23 23) u87 87) u124 124),Z400,Z400⟩,⟨(R Z1358 u94 94),Z5474,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2086,Z6340,Z2086,Z2086⟩,⟨(R u126 Z2990 126),Z7407,(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨(R Z614 u92 92),(R (R Z4825 u23 23) u87 87),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u30 Z1533 30),(R (R (R Z5585 u23 23) u87 87) u124 124),(R u30 Z1533 30),(R u30 Z1533 30)⟩,⟨(R u107 Z2269 107),Z6676,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3351⟩⟩,⟨⟨⟨Z152,Z3737,Z152,Z152⟩,⟨(R u28 (R u20 Z997 20) 28),(R Z5065 u78 78),(R u28 (R u20 Z997 20) 28),(R u28 (R u20 Z997 20) 28)⟩,⟨Z1849,(R Z5861 u124 124),Z1849,Z1849⟩,⟨(R u49 Z2525 49),Z6940,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z323 u23 23),Z4120,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u56 Z1217 56),(R (R Z5223 u23 23) u87 87),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1994,Z6152,Z1994,Z1994⟩,⟨(R u126 Z2780 126),(R Z7307 u16 16),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z466,Z4520,Z466,Z466⟩,⟨(R Z1411 u92 92),(R (R Z5514 u23 23) u87 87),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2169,Z6406,Z2169,Z2169⟩,⟨(R Z3047 u124 124),Z7475,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u30 Z677 30),(R (R (R Z4907 u23 23) u78 78) u87 87),(R u30 Z677 30),(R u30 Z677 30)⟩,⟨Z1588,Z5616,Z1588,Z1588⟩,⟨(R u109 Z2313 109),Z6736,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3517,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z809,Z4953,Z809,Z809⟩,⟨(R u30 (R u28 Z1636 28) 30),Z5679,(R u30 (R u28 Z1636 28) 30),(R u30 (R u28 Z1636 28) 30)⟩,⟨(R u45 Z2336 45),Z6800,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3827,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1077,(R (R (R Z5110 u23 23) u78 78) u87 87),Z1077,Z1077⟩,⟨Z1884,Z6002,Z1884,Z1884⟩,⟨(R u113 Z2602 113),Z7016,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z363,Z4204,Z363,Z363⟩,⟨Z1290,Z5271,Z1290,Z1290⟩,⟨Z2048,(R Z6240 u16 16),Z2048,Z2048⟩,⟨(R u56 Z2853 56),(R Z7339 u16 16),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R Z511 u78 78),Z4690,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u28 (R u20 Z1433 20) 28),(R (R (R Z5539 u23 23) u87 87) u124 124),(R u28 (R u20 Z1433 20) 28),(R u28 (R u20 Z1433 20) 28)⟩,⟨(R u43 Z2223 43),Z6478,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u128 (R u126 Z3196 126) 128),Z7623,(R u128 (R u126 Z3196 126) 128),(R u128 (R u126 Z3196 126) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3620,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4978 u23 23) u87 87),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1755,(R Z5751 u124 124),Z1755,Z1755⟩,⟨Z2435,Z6865,Z2435,Z2435⟩⟩,⟨⟨Z261,Z3868,Z261,Z261⟩,⟨Z1107,(R Z5137 u78 78),Z1107,Z1107⟩,⟨(R u109 Z1936 109),Z6046,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z7173 u16 16),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z388,(R (R Z4384 u23 23) u87 87),Z388,Z388⟩,⟨(R u30 (R u28 Z1319 28) 30),(R (R Z5430 u23 23) u87 87),(R u30 (R u28 Z1319 28) 30),(R u30 (R u28 Z1319 28) 30)⟩,⟨Z2064,Z6300,Z2064,Z2064⟩,⟨Z2946,(R Z7384 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R u107 Z558 107),(R Z4767 u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1515 u94 94),(R (R Z5561 u23 23) u87 87),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2240 107),Z6618,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3684,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z982,(R Z5018 u124 124),Z982,Z982⟩,⟨(R u43 Z1793 43),(R Z5793 u124 124),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2510 113),(R Z6918 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z294 u78 78),Z4006,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1140,(R (R Z5162 u78 78) u124 124),Z1140,Z1140⟩,⟨Z1972,Z6102,Z1972,Z1972⟩,⟨(R u113 Z2719 113),Z7279,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z404,(R (R Z4420 u23 23) u87 87),Z404,Z404⟩,⟨(R u28 Z1362 28),Z5483,(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨(R Z2096 u120 120),Z6358,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z2999,Z7419,Z2999,Z2999⟩⟩,⟨⟨Z618,Z4849,Z618,Z618⟩,⟨(R (R u30 Z1542 30) u62 62),Z5597,(R (R u30 Z1542 30) u62 62),(R (R u30 Z1542 30) u62 62)⟩,⟨(R u107 Z2275 107),Z6690,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3376⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3759,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u20 Z1001 20),(R (R (R Z5088 u23 23) u78 78) u87 87),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1858,Z5960,Z1858,Z1858⟩,⟨(R u49 Z2529 49),Z6954,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z333,(R (R (R Z4135 u23 23) u78 78) u87 87),Z333,Z333⟩,⟨(R u56 Z1221 56),(R (R Z5227 u23 23) u87 87),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2018,Z6178,Z2018,Z2018⟩,⟨(R u56 Z2792 56),(R Z7316 u16 16),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z478,Z4552,Z478,Z478⟩,⟨(R u28 Z1416 28),(R (R Z5520 u23 23) u87 87),(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨Z2176,Z6426,Z2176,Z2176⟩,⟨(R u45 Z3117 45),Z7507,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z724,(R Z4911 u78 78),Z724,Z724⟩,⟨Z1601,Z5624,Z1601,Z1601⟩,⟨(R u109 Z2317 109),(R Z6765 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3462,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z752,(R Z4916 u78 78),Z752,Z752⟩,⟨Z1611,Z5654,Z1611,Z1611⟩,⟨(R u109 Z2323 109),(R Z6774 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z176,Z3764,Z176,Z176⟩,⟨(R u28 (R u20 Z1006 20) 28),(R Z5097 u78 78),(R u28 (R u20 Z1006 20) 28),(R u28 (R u20 Z1006 20) 28)⟩,⟨Z1867,Z5972,Z1867,Z1867⟩,⟨(R u113 Z2550 113),Z6966,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z348,(R Z4144 u78 78),Z348,Z348⟩,⟨(R (R (R Z1252 u84 84) u87 87) u120 120),(R (R Z5234 u23 23) u87 87),(R (R (R Z1252 u84 84) u87 87) u120 120),(R (R (R Z1252 u84 84) u87 87) u120 120)⟩,⟨Z2028,Z6202,Z2028,Z2028⟩,⟨(R Z2834 u120 120),(R Z7325 u16 16),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z489,Z4570,Z489,Z489⟩,⟨(R u28 (R u20 Z1421 20) 28),(R (R Z5525 u23 23) u87 87),(R u28 (R u20 Z1421 20) 28),(R u28 (R u20 Z1421 20) 28)⟩,⟨Z2201,Z6438,Z2201,Z2201⟩,⟨(R u126 (R u109 Z3134 109) 126),Z7571,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3553,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z820,Z4965,Z820,Z820⟩,⟨(R (R Z1672 u92 92) u94 94),(R Z5706 u124 124),(R (R Z1672 u92 92) u94 94),(R (R Z1672 u92 92) u94 94)⟩,⟨(R u109 Z2360 109),Z6812,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3843,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1093,(R Z5117 u78 78),Z1093,Z1093⟩,⟨Z1889,Z6010,Z1889,Z1889⟩,⟨(R u113 Z2614 113),Z7025,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4371 u23 23) u87 87),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1304,(R Z5289 u124 124),Z1304,Z1304⟩,⟨Z2053,(R Z6264 u16 16),Z2053,Z2053⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z7348 u16 16),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u43 Z525 43),Z4739,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u30 Z1471 30),(R (R Z5545 u23 23) u87 87),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u107 Z2228 107),Z6502,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z3234 u64 64),Z7668,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3641,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z883,Z4990,Z883,Z883⟩,⟨Z1772,Z5762,Z1772,Z1772⟩,⟨(R (R Z2460 u16 16) u64 64),Z6874,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z268,Z3882,Z268,Z268⟩,⟨Z1114,(R Z5142 u78 78),Z1114,Z1114⟩,⟨Z1953,Z6058,Z1953,Z1953⟩,⟨(R u49 Z2686 49),(R Z7183 u16 16),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z393,(R (R Z4400 u23 23) u87 87),Z393,Z393⟩,⟨Z1341,(R Z5440 u124 124),Z1341,Z1341⟩,⟨(R u56 Z2069 56),Z6318,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨Z2970,(R Z7390 u16 16),Z2970,Z2970⟩⟩,⟨⟨Z593,(R (R Z4814 u23 23) u87 87),Z593,Z593⟩,⟨(R u30 Z1521 30),(R (R (R Z5569 u23 23) u87 87) u124 124),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u43 Z2245 43),Z6638,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3710,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z990 20),(R Z5055 u124 124),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u107 Z1827 107),Z5806,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2515 113),(R Z6927 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z299 u78 78),(R Z4052 u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R Z1147 u94 94),(R Z5178 u78 78),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1985,Z6118,Z1985,Z1985⟩,⟨Z2734,(R Z7296 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z434 65),Z4476,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1399,Z5498,Z1399,Z1399⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6384,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u43 Z3011 43),Z7430,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u45 Z634 45),Z4863,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1575,(R Z5605 u124 124),Z1575,Z1575⟩,⟨(R u45 Z2301 45),Z6717,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3467,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z764,(R (R Z4923 u23 23) u87 87),Z764,Z764⟩,⟨(R Z1622 u87 87),Z5662,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u109 Z2327 109),Z6780,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R Z188 u84 84),Z3774,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1042,(R (R (R Z5103 u23 23) u78 78) u87 87),Z1042,Z1042⟩,⟨Z1875,Z5980,Z1875,Z1875⟩,⟨(R u113 Z2554 113),Z6975,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z352 u87 87),(R Z4156 u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1278,(R Z5255 u124 124),Z1278,Z1278⟩,⟨Z2035,Z6216,Z2035,Z2035⟩,⟨(R (R Z2838 u87 87) u120 120),(R Z7329 u16 16),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨Z501,Z4592,Z501,Z501⟩,⟨(R u28 Z1426 28),(R (R Z5531 u23 23) u87 87),(R u28 Z1426 28),(R u28 Z1426 28)⟩,⟨Z2205,Z6452,Z2205,Z2205⟩,⟨(R u109 Z3143 109),Z7575,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3591,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z825 u78 78),(R (R Z4969 u23 23) u87 87),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5714 u124 124),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6823,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3854,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1098,(R Z5122 u78 78),Z1098,Z1098⟩,⟨(R u45 Z1899 45),Z6020,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u56 Z2633 56),(R Z7062 u16 16),(R u56 Z2633 56),(R u56 Z2633 56)⟩⟩,⟨⟨Z381,(R (R Z4375 u23 23) u87 87),Z381,Z381⟩,⟨(R u30 (R u28 Z1308 28) 30),(R (R Z5420 u23 23) u87 87),(R u30 (R u28 Z1308 28) 30),(R u30 (R u28 Z1308 28) 30)⟩,⟨(R u56 Z2057 56),(R Z6278 u16 16),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u49 Z2898 49),(R Z7371 u16 16),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4755 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1505,(R (R Z5552 u23 23) u87 87),Z1505,Z1505⟩,⟨(R u107 Z2233 107),Z6516,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u128 Z3239 128),Z7678,(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3656,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z927,Z5001,Z927,Z927⟩,⟨Z1779,Z5768,Z1779,Z1779⟩,⟨Z2483,(R Z6901 u16 16),Z2483,Z2483⟩⟩,⟨⟨Z276,Z3886,Z276,Z276⟩,⟨Z1125,(R Z5150 u78 78),Z1125,Z1125⟩,⟨Z1962,Z6082,Z1962,Z1962⟩,⟨(R u49 Z2694 49),Z7190,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z397,(R (R Z4404 u23 23) u87 87),Z397,Z397⟩,⟨(R (R Z1354 u92 92) u94 94),Z5459,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨Z2080,Z6332,Z2080,Z2080⟩,⟨(R u126 Z2979 126),Z7399,(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z609,(R (R Z4820 u23 23) u87 87),Z609,Z609⟩,⟨(R u30 Z1527 30),(R (R Z5576 u23 23) u87 87),(R u30 Z1527 30),(R u30 Z1527 30)⟩,⟨(R u43 Z2249 43),Z6662,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3327⟩⟩,⟨⟨⟨Z139,Z3719,Z139,Z139⟩,⟨(R u28 (R u20 Z994 20) 28),(R Z5061 u78 78),(R u28 (R u20 Z994 20) 28),(R u28 (R u20 Z994 20) 28)⟩,⟨Z1837,(R Z5836 u124 124),Z1837,Z1837⟩,⟨(R u113 Z2521 113),Z6932,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z307,Z4088,Z307,Z307⟩,⟨(R u56 (R u20 Z1214 20) 56),(R Z5219 u124 124),(R u56 (R u20 Z1214 20) 56),(R u56 (R u20 Z1214 20) 56)⟩,⟨Z1990,Z6126,Z1990,Z1990⟩,⟨(R u126 Z2769 126),(R Z7303 u16 16),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z455,Z4512,Z455,Z455⟩,⟨(R Z1408 u92 92),(R (R Z5511 u23 23) u87 87),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6394,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u107 Z3042 107),Z7463,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4895 u124 124),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1582,Z5611,Z1582,Z1582⟩,⟨(R u45 Z2310 45),Z6726,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3401⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3495,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z775,(R Z4934 u124 124),Z775,Z775⟩,⟨(R u30 (R u28 Z1626 28) 30),Z5666,(R u30 (R u28 Z1626 28) 30),(R u30 (R u28 Z1626 28) 30)⟩,⟨(R u45 Z2331 45),Z6788,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z193 u84 84),Z3817,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1067,(R (R (R Z5107 u23 23) u78 78) u87 87),Z1067,Z1067⟩,⟨Z1879,Z5988,Z1879,Z1879⟩,⟨(R u113 Z2558 113),Z6979,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z357,(R Z4188 u78 78),Z357,Z357⟩,⟨Z1284,(R Z5265 u124 124),Z1284,Z1284⟩,⟨Z2044,(R Z6234 u16 16),Z2044,Z2044⟩,⟨(R u56 Z2846 56),(R Z7336 u16 16),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R Z508 u78 78),Z4628,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u28 (R u20 Z1430 20) 28),(R (R Z5535 u23 23) u87 87),(R u28 (R u20 Z1430 20) 28),(R u28 (R u20 Z1430 20) 28)⟩,⟨(R u43 Z2214 43),Z6470,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u128 (R u126 Z3185 126) 128),Z7613,(R u128 (R u126 Z3185 126) 128),(R u128 (R u126 Z3185 126) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3603,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4973 u23 23) u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1742,(R Z5729 u124 124),Z1742,Z1742⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6857,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z247,Z3861,Z247,Z247⟩,⟨(R u30 Z1104 30),(R Z5128 u78 78),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨(R u109 Z1925 109),(R Z6040 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u20 Z2648 20),Z7112,(R u20 Z2648 20),(R u20 Z2648 20)⟩⟩,⟨⟨Z385,(R (R Z4381 u23 23) u87 87),Z385,Z385⟩,⟨(R u30 Z1314 30),(R (R Z5425 u23 23) u87 87),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R u56 Z2061 56),Z6294,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u113 Z2934 113),(R Z7378 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4760 u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1510,(R (R Z5558 u23 23) u87 87),Z1510,Z1510⟩,⟨(R u107 Z2237 107),Z6610,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u128 (R u126 Z3293 126) 128),Z7834,(R u128 (R u126 Z3293 126) 128),(R u128 (R u126 Z3293 126) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3675,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z933 u84 84),Z5011,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1784,Z5778,Z1784,Z1784⟩,⟨(R u113 Z2507 113),Z6911,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z286,(R (R Z3996 u23 23) u87 87),Z286,Z286⟩,⟨Z1133,(R Z5157 u78 78),Z1133,Z1133⟩,⟨Z1966,Z6090,Z1966,Z1966⟩,⟨(R u113 Z2713 113),Z7234,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z401,(R (R (R Z4412 u23 23) u87 87) u124 124),Z401,Z401⟩,⟨(R (R Z1359 u92 92) u94 94),Z5476,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨Z2088,Z6350,Z2088,Z2088⟩,⟨(R u126 Z2991 126),Z7411,(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨(R Z615 u92 92),Z4827,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u30 Z1536 30),Z5588,(R u30 Z1536 30),(R u30 Z1536 30)⟩,⟨(R u107 Z2270 107),Z6677,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3352⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3739,(R u20 Z157 20),(R u20 Z157 20)⟩,⟨(R u28 (R u20 Z998 20) 28),(R Z5066 u78 78),(R u28 (R u20 Z998 20) 28),(R u28 (R u20 Z998 20) 28)⟩,⟨Z1850,Z5907,Z1850,Z1850⟩,⟨(R u49 Z2526 49),Z6941,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z328,(R Z4130 u78 78),Z328,Z328⟩,⟨(R u20 Z1218 20),(R (R Z5224 u23 23) u87 87),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z1995,Z6160,Z1995,Z1995⟩,⟨(R Z2783 u120 120),(R Z7308 u16 16),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z472,Z4524,Z472,Z472⟩,⟨Z1412,(R (R Z5515 u23 23) u87 87),Z1412,Z1412⟩,⟨Z2170,Z6418,Z2170,Z2170⟩,⟨(R u28 Z3067 28),Z7479,(R u28 Z3067 28),(R u28 Z3067 28)⟩⟩,⟨⟨(R u30 Z688 30),(R Z4908 u78 78),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1591,Z5618,Z1591,Z1591⟩,⟨(R u109 Z2314 109),Z6742,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3521,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z810,Z4955,Z810,Z810⟩,⟨Z1659,Z5682,Z1659,Z1659⟩,⟨(R u45 Z2338 45),Z6801,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u1 Z201 1),Z3829,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1078,(R (R (R (R Z5112 u23 23) u78 78) u87 87) u124 124),Z1078,Z1078⟩,⟨Z1885,Z6005,Z1885,Z1885⟩,⟨(R u113 Z2603 113),Z7018,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z365,(R Z4357 u124 124),Z365,Z365⟩,⟨Z1292,Z5277,Z1292,Z1292⟩,⟨Z2049,(R Z6242 u16 16),Z2049,Z2049⟩,⟨(R u56 Z2856 56),(R Z7340 u16 16),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z512,Z4692,Z512,Z512⟩,⟨Z1466,(R (R Z5541 u23 23) u87 87),Z1466,Z1466⟩,⟨(R u43 Z2224 43),Z6480,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u128 (R u126 Z3198 126) 128),Z7628,(R u128 (R u126 Z3198 126) 128),(R u128 (R u126 Z3198 126) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3632,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4980,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1756,Z5753,Z1756,Z1756⟩,⟨(R Z2456 u64 64),Z6869,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z262,Z3869,Z262,Z262⟩,⟨(R u30 Z1109 30),(R Z5138 u78 78),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z1939,Z6050,Z1939,Z1939⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R Z7175 u16 16),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z389,(R (R Z4386 u23 23) u87 87),Z389,Z389⟩,⟨(R u30 (R u28 Z1320 28) 30),Z5432,(R u30 (R u28 Z1320 28) 30),(R u30 (R u28 Z1320 28) 30)⟩,⟨(R u56 Z2065 56),Z6302,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨Z2949,(R Z7385 u16 16),Z2949,Z2949⟩⟩,⟨⟨Z565,(R (R Z4770 u23 23) u87 87),Z565,Z565⟩,⟨(R Z1516 u94 94),(R (R (R Z5563 u23 23) u87 87) u124 124),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2241 107),Z6620,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3686,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z983 u84 84) u87 87),Z5022,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1807,Z5796,Z1807,Z1807⟩,⟨(R u113 Z2511 113),(R Z6919 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z295 u78 78),Z4008,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1142 u94 94),(R Z5165 u78 78),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1975,(R Z6106 u16 16),Z1975,Z1975⟩,⟨(R u113 Z2720 113),Z7280,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z405,Z4432,Z405,Z405⟩,⟨(R u28 Z1364 28),(R Z5485 u124 124),(R u28 Z1364 28),(R u28 Z1364 28)⟩,⟨(R Z2099 u120 120),Z6372,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u43 Z3002 43),Z7420,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4856 u124 124),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R u30 Z1544 30) u62 62),Z5598,(R (R u30 Z1544 30) u62 62),(R (R u30 Z1544 30) u62 62)⟩,⟨(R u107 Z2277 107),Z6692,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3378⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3760,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u20 Z1002 20),(R Z5089 u78 78),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1862,Z5962,Z1862,Z1862⟩,⟨(R u49 Z2530 49),Z6959,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z335,(R (R (R Z4136 u23 23) u78 78) u87 87),Z335,Z335⟩,⟨Z1241,(R (R Z5228 u23 23) u87 87),Z1241,Z1241⟩,⟨Z2020,Z6182,Z2020,Z2020⟩,⟨(R u56 Z2793 56),(R Z7317 u16 16),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨Z480,Z4556,Z480,Z480⟩,⟨(R u28 Z1417 28),(R (R Z5521 u23 23) u87 87),(R u28 Z1417 28),(R u28 Z1417 28)⟩,⟨Z2177,Z6430,Z2177,Z2177⟩,⟨(R u45 Z3119 45),Z7508,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4912 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1602,Z5633,Z1602,Z1602⟩,⟨(R u109 Z2319 109),(R Z6766 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3463,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z753,(R (R Z4918 u78 78) u124 124),Z753,Z753⟩,⟨Z1614,Z5655,Z1614,Z1614⟩,⟨(R u109 Z2324 109),(R Z6775 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z178,Z3769,Z178,Z178⟩,⟨(R u28 (R u20 Z1007 20) 28),(R (R Z5099 u78 78) u124 124),(R u28 (R u20 Z1007 20) 28),(R u28 (R u20 Z1007 20) 28)⟩,⟨Z1870,Z5974,Z1870,Z1870⟩,⟨(R u113 Z2551 113),Z6967,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z349 u87 87),(R Z4148 u78 78),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1254,(R Z5244 u124 124),Z1254,Z1254⟩,⟨Z2029,Z6206,Z2029,Z2029⟩,⟨(R (R Z2835 u87 87) u120 120),(R Z7326 u16 16),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨Z495,Z4572,Z495,Z495⟩,⟨(R u28 (R u20 Z1422 20) 28),(R (R Z5526 u23 23) u87 87),(R u28 (R u20 Z1422 20) 28),(R u28 (R u20 Z1422 20) 28)⟩,⟨Z2202,Z6440,Z2202,Z2202⟩,⟨(R u126 (R u109 Z3137 109) 126),Z7572,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3557,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z821,(R (R Z4966 u23 23) u87 87),Z821,Z821⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5709,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6813,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨(R u65 Z227 65),Z3845,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1094 u87 87),(R Z5118 u78 78),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1890,Z6012,Z1890,Z1890⟩,⟨(R u113 Z2616 113),Z7027,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4372 u23 23) u87 87),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1305,(R Z5311 u124 124),Z1305,Z1305⟩,⟨Z2054,(R Z6266 u16 16),Z2054,Z2054⟩,⟨(R (R u56 Z2865 56) u64 64),(R Z7349 u16 16),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4751 u78 78),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1492,(R (R Z5546 u23 23) u87 87),Z1492,Z1492⟩,⟨(R u107 Z2229 107),Z6506,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z3235 u64 64),Z7669,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3644,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z894 20),Z4991,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1774,Z5763,Z1774,Z1774⟩,⟨(R u128 Z2475 128),(R Z6885 u16 16),(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨Z269,Z3883,Z269,Z269⟩,⟨(R u30 Z1115 30),(R Z5143 u78 78),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z1955,Z6070,Z1955,Z1955⟩,⟨(R u49 Z2687 49),(R Z7184 u16 16),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z394,(R (R Z4401 u23 23) u87 87),Z394,Z394⟩,⟨Z1342,Z5442,Z1342,Z1342⟩,⟨Z2076,Z6320,Z2076,Z2076⟩,⟨(R Z2971 u62 62),(R Z7392 u16 16),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z596,(R (R Z4815 u23 23) u87 87),Z596,Z596⟩,⟨(R u30 Z1522 30),(R (R Z5571 u23 23) u87 87),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u43 Z2246 43),Z6654,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3324⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3712,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u28 (R u20 Z991 20) 28),(R Z5058 u78 78),(R u28 (R u20 Z991 20) 28),(R u28 (R u20 Z991 20) 28)⟩,⟨(R u107 Z1828 107),(R Z5808 u124 124),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2516 113),(R Z6928 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z300,(R (R Z4068 u23 23) u87 87),Z300,Z300⟩,⟨Z1201,(R (R Z5191 u78 78) u124 124),Z1201,Z1201⟩,⟨Z1986,Z6120,Z1986,Z1986⟩,⟨(R u56 Z2750 56),(R Z7300 u16 16),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u65 Z437 65),Z4480,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1400,(R Z5507 u124 124),Z1400,Z1400⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6386,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u43 Z3018 43),Z7431,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4873 u124 124),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1576,Z5608,Z1576,Z1576⟩,⟨(R u45 Z2306 45),Z6718,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3394⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3488,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z772,Z4926,Z772,Z772⟩,⟨(R Z1623 u87 87),Z5663,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u109 Z2328 109),Z6781,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R Z190 u84 84),Z3810,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1063 u23 23),(R (R (R Z5104 u23 23) u78 78) u87 87),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1876,Z5982,Z1876,Z1876⟩,⟨(R u113 Z2555 113),Z6976,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z353,(R Z4160 u78 78),Z353,Z353⟩,⟨Z1279,Z5257,Z1279,Z1279⟩,⟨Z2038,Z6218,Z2038,Z2038⟩,⟨(R u56 Z2841 56),(R Z7330 u16 16),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z505,Z4596,Z505,Z505⟩,⟨(R u28 (R u20 Z1427 20) 28),(R (R Z5532 u23 23) u87 87),(R u28 (R u20 Z1427 20) 28),(R u28 (R u20 Z1427 20) 28)⟩,⟨Z2206,Z6464,Z2206,Z2206⟩,⟨(R u109 Z3147 109),Z7576,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3598,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z826 u78 78),(R (R Z4970 u23 23) u87 87),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5718,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6824,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u65 Z237 65),Z3858,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1099,(R (R Z5124 u78 78) u124 124),Z1099,Z1099⟩,⟨Z1913,Z6032,Z1913,Z1913⟩,⟨(R u56 Z2645 56),(R Z7063 u16 16),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z382,(R (R Z4376 u23 23) u87 87),Z382,Z382⟩,⟨(R u28 Z1310 28),(R (R Z5421 u23 23) u87 87),(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨Z2058,(R Z6280 u16 16),Z2058,Z2058⟩,⟨(R u49 Z2902 49),(R Z7372 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4757 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1506,(R (R Z5553 u23 23) u87 87),Z1506,Z1506⟩,⟨(R u107 Z2234 107),Z6518,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u128 Z3244 128),Z7683,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨Z87,Z3670,Z87,Z87⟩,⟨(R Z930 u84 84),Z5002,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1780,Z5769,Z1780,Z1780⟩,⟨(R u49 Z2499 49),Z6902,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z277,Z3976,Z277,Z277⟩,⟨Z1127,(R Z5151 u78 78),Z1127,Z1127⟩,⟨Z1963,Z6084,Z1963,Z1963⟩,⟨(R u49 Z2700 49),Z7191,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z398,(R (R (R Z4409 u23 23) u87 87) u124 124),Z398,Z398⟩,⟨(R (R Z1355 u92 92) u94 94),(R Z5461 u124 124),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨Z2082,Z6334,Z2082,Z2082⟩,⟨Z2982,Z7405,Z2982,Z2982⟩⟩,⟨⟨(R Z612 u92 92),(R (R Z4821 u23 23) u87 87),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u30 Z1530 30),(R (R (R Z5578 u23 23) u87 87) u124 124),(R u30 Z1530 30),(R u30 Z1530 30)⟩,⟨(R u43 Z2250 43),Z6666,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3328⟩⟩,⟨⟨⟨Z141,Z3733,Z141,Z141⟩,⟨(R u20 Z995 20),(R Z5062 u78 78),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1838,Z5838,Z1838,Z1838⟩,⟨Z2522,Z6933,Z2522,Z2522⟩⟩,⟨⟨Z309,Z4092,Z309,Z309⟩,⟨Z1215,Z5221,Z1215,Z1215⟩,⟨Z1991,Z6140,Z1991,Z1991⟩,⟨(R u126 Z2777 126),(R Z7304 u16 16),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z459,Z4514,Z459,Z459⟩,⟨(R Z1409 u92 92),(R (R Z5512 u23 23) u87 87),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6402,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u107 Z3044 107),Z7470,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4904 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1584,Z5612,Z1584,Z1584⟩,⟨(R u45 Z2311 45),Z6727,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3496,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z776,Z4936,Z776,Z776⟩,⟨(R u30 Z1627 30),(R Z5669 u124 124),(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u45 Z2333 45),Z6789,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z194,Z3823,Z194,Z194⟩,⟨(R Z1068 u23 23),(R (R (R Z5108 u23 23) u78 78) u87 87),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1882,Z5998,Z1882,Z1882⟩,⟨Z2575,Z6980,Z2575,Z2575⟩⟩,⟨⟨Z359,(R (R Z4200 u23 23) u87 87),Z359,Z359⟩,⟨Z1286,Z5268,Z1286,Z1286⟩,⟨Z2046,(R Z6236 u16 16),Z2046,Z2046⟩,⟨(R u56 Z2847 56),(R Z7337 u16 16),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z509,Z4645,Z509,Z509⟩,⟨(R u28 (R u20 Z1431 20) 28),(R (R Z5536 u23 23) u87 87),(R u28 (R u20 Z1431 20) 28),(R u28 (R u20 Z1431 20) 28)⟩,⟨(R u43 Z2218 43),Z6474,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u128 (R u126 Z3186 126) 128),Z7618,(R u128 (R u126 Z3186 126) 128),(R u128 (R u126 Z3186 126) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3609,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4974 u23 23) u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1748,Z5733,Z1748,Z1748⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6858,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z256,Z3863,Z256,Z256⟩,⟨Z1105,(R Z5132 u78 78),Z1105,Z1105⟩,⟨(R u109 Z1930 109),Z6042,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R (R Z2675 u120 120) u124 124),Z7114,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z386,(R (R Z4382 u23 23) u87 87),Z386,Z386⟩,⟨Z1317,(R (R Z5426 u23 23) u87 87),Z1317,Z1317⟩,⟨Z2062,Z6296,Z2062,Z2062⟩,⟨(R u113 Z2937 113),(R Z7379 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4761 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1513 u94 94),(R (R Z5559 u23 23) u87 87),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2238 107),Z6612,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u128 (R u126 Z3294 126) 128),Z7835,(R u128 (R u126 Z3294 126) 128),(R u128 (R u126 Z3294 126) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3680,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z934,Z5013,Z934,Z934⟩,⟨(R u43 Z1789 43),Z5789,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2508 113),Z6913,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z289,Z3998,Z289,Z289⟩,⟨Z1134,(R Z5158 u78 78),Z1134,Z1134⟩,⟨Z1967,Z6092,Z1967,Z1967⟩,⟨(R u113 Z2714 113),Z7246,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z402,(R (R Z4417 u23 23) u87 87),Z402,Z402⟩,⟨Z1360,(R Z5478 u124 124),Z1360,Z1360⟩,⟨Z2090,Z6354,Z2090,Z2090⟩,⟨Z2992,Z7417,Z2992,Z2992⟩⟩,⟨⟨(R Z616 u92 92),Z4839,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u30 Z1540 30),Z5593,(R u30 Z1540 30),(R u30 Z1540 30)⟩,⟨(R u107 Z2272 107),Z6678,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3372⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3756,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u20 Z999 20),(R Z5067 u78 78),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1853,Z5954,Z1853,Z1853⟩,⟨(R u49 Z2527 49),Z6942,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z330,(R Z4131 u78 78),Z330,Z330⟩,⟨(R u56 (R u20 Z1219 20) 56),(R (R Z5225 u23 23) u87 87),(R u56 (R u20 Z1219 20) 56),(R u56 (R u20 Z1219 20) 56)⟩,⟨Z2006,(R Z6170 u16 16),Z2006,Z2006⟩,⟨Z2787,(R Z7314 u16 16),Z2787,Z2787⟩⟩,⟨⟨Z475,Z4532,Z475,Z475⟩,⟨(R u28 Z1414 28),(R (R Z5516 u23 23) u87 87),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2173,Z6420,Z2173,Z2173⟩,⟨(R Z3073 u64 64),Z7480,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u30 Z691 30),(R Z4909 u78 78),(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R Z1593 u23 23),Z5620,(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R u109 Z2315 109),Z6758,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3522,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z811,Z4960,Z811,Z811⟩,⟨(R u128 Z1660 128),Z5686,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u109 Z2356 109),Z6802,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3830,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1089 u87 87),(R (R (R Z5114 u23 23) u78 78) u87 87),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1886,Z6006,Z1886,Z1886⟩,⟨(R u113 Z2604 113),Z7022,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z366,Z4365,Z366,Z366⟩,⟨Z1293,Z5278,Z1293,Z1293⟩,⟨Z2050,(R Z6246 u16 16),Z2050,Z2050⟩,⟨(R u56 Z2859 56),(R Z7341 u16 16),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u43 Z516 43),Z4708,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u30 Z1467 30),(R (R Z5542 u23 23) u87 87),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u43 Z2225 43),Z6482,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u126 (R Z3209 u94 94) 126),Z7639,(R u126 (R Z3209 u94 94) 126),(R u126 (R Z3209 u94 94) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3635,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4981,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1768,Z5754,Z1768,Z1768⟩,⟨(R Z2457 u16 16),Z6870,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z263,Z3875,Z263,Z263⟩,⟨(R u30 Z1110 30),(R Z5139 u78 78),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z1943,Z6052,Z1943,Z1943⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),(R Z7176 u16 16),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z390,(R (R Z4388 u23 23) u87 87),Z390,Z390⟩,⟨(R u30 Z1324 30),Z5435,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u56 Z2066 56),Z6304,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨Z2960,(R Z7386 u16 16),Z2960,Z2960⟩⟩,⟨⟨(R u28 Z579 28),Z4783,(R u28 Z579 28),(R u28 Z579 28)⟩,⟨(R Z1517 u94 94),(R (R Z5565 u23 23) u87 87),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨Z2242,Z6622,Z2242,Z2242⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3688,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z984 u84 84) u87 87),(R Z5033 u124 124),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨(R u107 Z1815 107),Z5797,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2512 113),(R Z6920 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z296,Z4012,Z296,Z296⟩,⟨(R Z1143 u94 94),(R Z5166 u78 78),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1979,(R Z6108 u16 16),Z1979,Z1979⟩,⟨(R u113 Z2725 113),(R Z7293 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z406,Z4436,Z406,Z406⟩,⟨(R u28 Z1365 28),Z5489,(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨(R Z2100 u120 120),Z6374,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u43 Z3005 43),Z7427,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u45 Z625 45),Z4859,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R (R u30 Z1545 30) u62 62),Z5599,(R (R u30 Z1545 30) u62 62),(R (R u30 Z1545 30) u62 62)⟩,⟨(R Z2294 u124 124),Z6713,(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3380⟩⟩,⟨⟨⟨Z163,Z3761,Z163,Z163⟩,⟨(R u28 (R u20 Z1003 20) 28),(R Z5091 u78 78),(R u28 (R u20 Z1003 20) 28),(R u28 (R u20 Z1003 20) 28)⟩,⟨Z1863,(R Z5966 u16 16),Z1863,Z1863⟩,⟨(R u49 Z2531 49),Z6963,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z341,(R Z4140 u78 78),Z341,Z341⟩,⟨(R (R Z1248 u84 84) u87 87),(R (R Z5229 u23 23) u87 87),(R (R Z1248 u84 84) u87 87),(R (R Z1248 u84 84) u87 87)⟩,⟨Z2021,Z6186,Z2021,Z2021⟩,⟨(R u56 Z2795 56),(R Z7320 u16 16),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z484,Z4560,Z484,Z484⟩,⟨(R u28 (R u20 Z1418 20) 28),(R (R Z5522 u23 23) u87 87),(R u28 (R u20 Z1418 20) 28),(R u28 (R u20 Z1418 20) 28)⟩,⟨Z2178,Z6432,Z2178,Z2178⟩,⟨(R u45 Z3121 45),Z7552,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4913 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1604,(R Z5640 u124 124),Z1604,Z1604⟩,⟨(R u109 Z2320 109),(R Z6767 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3464,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z755,(R Z4920 u78 78),Z755,Z755⟩,⟨Z1617,Z5657,Z1617,Z1617⟩,⟨(R u109 Z2325 109),(R Z6776 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z182,Z3771,Z182,Z182⟩,⟨(R u20 Z1008 20),(R Z5101 u78 78),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1873,Z5976,Z1873,Z1873⟩,⟨(R u113 Z2552 113),Z6969,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z350 u87 87),(R Z4150 u78 78),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1275,Z5246,Z1275,Z1275⟩,⟨Z2032,Z6210,Z2032,Z2032⟩,⟨(R (R Z2836 u87 87) u120 120),(R Z7327 u16 16),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨Z499,(R Z4578 u124 124),Z499,Z499⟩,⟨(R u28 Z1423 28),(R (R Z5527 u23 23) u87 87),(R u28 Z1423 28),(R u28 Z1423 28)⟩,⟨Z2203,Z6442,Z2203,Z2203⟩,⟨(R u126 (R u109 Z3139 109) 126),Z7573,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩⟩,⟨⟨⟨Z35,Z3559,Z35,Z35⟩,⟨Z822,(R (R Z4967 u23 23) u87 87),Z822,Z822⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5710,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6814,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨(R u65 Z231 65),Z3847,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1095,(R Z5119 u78 78),Z1095,Z1095⟩,⟨(R u45 Z1892 45),Z6014,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2617 113),Z7032,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4373 u23 23) u87 87),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1306,(R (R Z5418 u23 23) u87 87),Z1306,Z1306⟩,⟨(R u56 Z2055 56),(R Z6274 u16 16),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R (R u56 Z2866 56) u64 64),(R Z7350 u16 16),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4753 u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1503,(R (R (R Z5548 u23 23) u87 87) u124 124),Z1503,Z1503⟩,⟨(R u107 Z2230 107),Z6510,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3236 u64 64),Z7673,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3653,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z908,Z4992,Z908,Z908⟩,⟨Z1777,(R Z5765 u124 124),Z1777,Z1777⟩,⟨(R u128 Z2480 128),Z6889,(R u128 Z2480 128),(R u128 Z2480 128)⟩⟩,⟨⟨Z270,Z3884,Z270,Z270⟩,⟨Z1122,(R (R Z5145 u78 78) u124 124),Z1122,Z1122⟩,⟨Z1956,Z6072,Z1956,Z1956⟩,⟨(R u49 Z2688 49),(R Z7185 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z395,(R (R Z4402 u23 23) u87 87),Z395,Z395⟩,⟨Z1343,Z5453,Z1343,Z1343⟩,⟨Z2077,Z6326,Z2077,Z2077⟩,⟨(R Z2972 u62 62),(R Z7393 u16 16),(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩,⟨⟨Z602,(R (R Z4816 u23 23) u87 87),Z602,Z602⟩,⟨(R u30 Z1524 30),(R (R Z5572 u23 23) u87 87),(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R u43 Z2247 43),Z6656,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3715,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u20 Z992 20),(R (R (R Z5059 u23 23) u78 78) u87 87),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u107 Z1830 107),Z5818,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2517 113),(R Z6929 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z302,Z4080,Z302,Z302⟩,⟨(R u20 Z1212 20),(R (R Z5208 u23 23) u87 87),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1988,Z6122,Z1988,Z1988⟩,⟨(R Z2759 u62 62),(R Z7301 u16 16),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u65 Z440 65),Z4484,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1401,(R (R Z5509 u23 23) u87 87),Z1401,Z1401⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6390,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u107 Z3037 107),Z7432,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u109 Z659 109),Z4884,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1578,Z5609,Z1578,Z1578⟩,⟨(R u45 Z2307 45),Z6719,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3491,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z773,Z4927,Z773,Z773⟩,⟨(R Z1624 u87 87),Z5664,(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨Z2329,Z6785,Z2329,Z2329⟩⟩,⟨⟨(R Z191 u84 84),Z3813,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1064 u23 23),(R (R (R Z5105 u23 23) u78 78) u87 87),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1877,Z5984,Z1877,Z1877⟩,⟨(R u113 Z2556 113),Z6977,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z354,(R Z4170 u78 78),Z354,Z354⟩,⟨Z1281,Z5258,Z1281,Z1281⟩,⟨Z2041,Z6222,Z2041,Z2041⟩,⟨(R u56 Z2843 56),(R Z7332 u16 16),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R Z506 u78 78),Z4620,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u28 (R u20 Z1428 20) 28),(R (R Z5533 u23 23) u87 87),(R u28 (R u20 Z1428 20) 28),(R u28 (R u20 Z1428 20) 28)⟩,⟨(R u43 Z2212 43),Z6466,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u109 Z3150 109),Z7608,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3601,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z827 u78 78),(R (R Z4971 u23 23) u87 87),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5720,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6825,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3859,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u30 Z1100 30),(R Z5126 u78 78),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨(R u109 Z1918 109),Z6034,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u56 (R u20 Z2646 20) 56),(R Z7065 u16 16),(R u56 (R u20 Z2646 20) 56),(R u56 (R u20 Z2646 20) 56)⟩⟩,⟨⟨Z383,(R (R Z4378 u23 23) u87 87),Z383,Z383⟩,⟨(R u30 Z1312 30),(R (R Z5423 u23 23) u87 87),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u56 Z2059 56),(R Z6284 u16 16),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u49 Z2911 49),(R Z7373 u16 16),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4758 u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1507,(R (R Z5554 u23 23) u87 87),Z1507,Z1507⟩,⟨(R u107 Z2235 107),Z6522,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u128 Z3246 128),Z7818,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨Z88,Z3671,Z88,Z88⟩,⟨(R Z931 u84 84),Z5007,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1781,Z5773,Z1781,Z1781⟩,⟨(R u49 Z2505 49),Z6904,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z283,(R Z3978 u78 78),Z283,Z283⟩,⟨Z1128,(R Z5152 u78 78),Z1128,Z1128⟩,⟨Z1964,Z6086,Z1964,Z1964⟩,⟨(R u113 Z2708 113),Z7200,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z399,(R (R (R Z4410 u23 23) u87 87) u124 124),Z399,Z399⟩,⟨(R (R Z1356 u92 92) u94 94),Z5473,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨Z2084,Z6336,Z2084,Z2084⟩,⟨(R u126 Z2989 126),Z7406,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z613,(R (R (R Z4823 u23 23) u87 87) u124 124),Z613,Z613⟩,⟨(R u30 Z1531 30),(R (R Z5580 u23 23) u87 87),(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u43 Z2251 43),Z6674,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3337⟩⟩,⟨⟨⟨(R u20 Z151 20),Z3735,(R u20 Z151 20),(R u20 Z151 20)⟩,⟨(R u20 Z996 20),(R Z5064 u78 78),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1840,Z5856,Z1840,Z1840⟩,⟨(R u49 Z2524 49),Z6934,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z318,Z4100,Z318,Z318⟩,⟨(R u56 Z1216 56),(R (R Z5222 u23 23) u87 87),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1993,Z6150,Z1993,Z1993⟩,⟨(R u126 Z2778 126),(R Z7305 u16 16),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z463,Z4516,Z463,Z463⟩,⟨(R Z1410 u92 92),(R (R Z5513 u23 23) u87 87),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2155,Z6404,Z2155,Z2155⟩,⟨(R u107 Z3045 107),Z7474,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z665 u78 78),(R Z4906 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1585,(R Z5614 u124 124),Z1585,Z1585⟩,⟨(R u45 Z2312 45),(R Z6732 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3501,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z808,(R (R Z4952 u23 23) u87 87),Z808,Z808⟩,⟨(R u28 Z1630 28),Z5671,(R u28 Z1630 28),(R u28 Z1630 28)⟩,⟨(R u45 Z2334 45),Z6794,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3826,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1076,(R (R (R Z5109 u23 23) u78 78) u87 87),Z1076,Z1076⟩,⟨Z1883,Z6000,Z1883,Z1883⟩,⟨(R u49 Z2588 49),Z7012,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z360,Z4202,Z360,Z360⟩,⟨Z1287,Z5269,Z1287,Z1287⟩,⟨Z2047,(R Z6238 u16 16),Z2047,Z2047⟩,⟨(R u56 Z2850 56),(R Z7338 u16 16),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R Z510 u78 78),Z4648,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u28 Z1432 28),(R (R Z5537 u23 23) u87 87),(R u28 Z1432 28),(R u28 Z1432 28)⟩,⟨(R u43 Z2222 43),Z6476,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u128 (R u126 Z3195 126) 128),Z7619,(R u128 (R u126 Z3195 126) 128),(R u128 (R u126 Z3195 126) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3613,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4976 u23 23) u87 87) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1754,(R Z5744 u124 124),Z1754,Z1754⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6863,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z258,Z3866,Z258,Z258⟩,⟨(R u30 Z1106 30),(R (R Z5135 u78 78) u124 124),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u109 Z1931 109),Z6044,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z7158,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z387,(R (R Z4383 u23 23) u87 87),Z387,Z387⟩,⟨(R u30 (R u28 Z1318 28) 30),(R (R (R Z5428 u23 23) u87 87) u124 124),(R u30 (R u28 Z1318 28) 30),(R u30 (R u28 Z1318 28) 30)⟩,⟨(R u56 Z2063 56),Z6298,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨Z2942,(R Z7383 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4765 u78 78) u124 124),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1514 u94 94),(R (R Z5560 u23 23) u87 87),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2239 107),Z6616,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u128 (R u126 Z3306 126) 128),Z7838,(R u128 (R u126 Z3306 126) 128),(R u128 (R u126 Z3306 126) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3683,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z962 u23 23),Z5015,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u43 Z1792 43),Z5791,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2509 113),(R Z6917 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z292,Z4004,Z292,Z292⟩,⟨Z1137,(R Z5160 u78 78),Z1137,Z1137⟩,⟨Z1969,Z6094,Z1969,Z1969⟩,⟨(R u113 Z2718 113),Z7278,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z403,(R (R Z4419 u23 23) u87 87),Z403,Z403⟩,⟨(R u28 Z1361 28),Z5481,(R u28 Z1361 28),(R u28 Z1361 28)⟩,⟨Z2093,Z6356,Z2093,Z2093⟩,⟨(R Z2996 u124 124),Z7418,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z617 u92 92),Z4848,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R (R u30 Z1541 30) u62 62),(R Z5595 u124 124),(R (R u30 Z1541 30) u62 62),(R (R u30 Z1541 30) u62 62)⟩,⟨(R u107 Z2273 107),Z6680,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3375⟩⟩,⟨⟨⟨Z159,Z3758,Z159,Z159⟩,⟨(R u28 (R u20 Z1000 20) 28),(R (R Z5070 u78 78) u124 124),(R u28 (R u20 Z1000 20) 28),(R u28 (R u20 Z1000 20) 28)⟩,⟨Z1856,Z5956,Z1856,Z1856⟩,⟨(R u49 Z2528 49),Z6947,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z331,(R (R (R Z4134 u23 23) u78 78) u87 87),Z331,Z331⟩,⟨(R u56 (R u20 Z1220 20) 56),(R (R Z5226 u23 23) u87 87),(R u56 (R u20 Z1220 20) 56),(R u56 (R u20 Z1220 20) 56)⟩,⟨Z2017,Z6174,Z2017,Z2017⟩,⟨(R u56 Z2789 56),(R Z7315 u16 16),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z477,Z4536,Z477,Z477⟩,⟨(R u28 (R u20 Z1415 20) 28),(R (R (R Z5518 u23 23) u87 87) u124 124),(R u28 (R u20 Z1415 20) 28),(R u28 (R u20 Z1415 20) 28)⟩,⟨Z2175,Z6422,Z2175,Z2175⟩,⟨Z3105,Z7496,Z3105,Z3105⟩⟩,⟨⟨(R Z693 u16 16),(R Z4910 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1599,(R Z5622 u124 124),Z1599,Z1599⟩,⟨(R u109 Z2316 109),(R Z6764 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3524,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z812,Z4961,Z812,Z812⟩,⟨(R u128 Z1661 128),(R Z5695 u124 124),(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u109 Z2357 109),Z6806,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3831,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1090 u87 87),(R Z5115 u78 78),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1887,Z6007,Z1887,Z1887⟩,⟨(R u113 Z2605 113),Z7023,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z369,(R (R Z4369 u23 23) u87 87),Z369,Z369⟩,⟨Z1301,(R Z5282 u124 124),Z1301,Z1301⟩,⟨Z2051,(R Z6248 u16 16),Z2051,Z2051⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z7345 u16 16),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4733 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u30 Z1468 30),(R (R Z5543 u23 23) u87 87),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u107 Z2226 107),Z6484,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3211,Z7663,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3637,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4986,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1770,Z5756,Z1770,Z1770⟩,⟨(R (R Z2458 u16 16) u64 64),Z6871,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z265,Z3880,Z265,Z265⟩,⟨(R u30 Z1112 30),(R Z5140 u78 78),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z1949,Z6054,Z1949,Z1949⟩,⟨Z2681,(R Z7177 u16 16),Z2681,Z2681⟩⟩,⟨⟨Z391,(R (R Z4392 u23 23) u87 87),Z391,Z391⟩,⟨(R u30 Z1325 30),Z5437,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2067,Z6306,Z2067,Z2067⟩,⟨Z2962,(R Z7388 u16 16),Z2962,Z2962⟩⟩,⟨⟨(R Z587 u16 16),(R Z4810 u124 124),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1518,(R (R Z5566 u23 23) u87 87),Z1518,Z1518⟩,⟨(R u43 Z2243 43),Z6630,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3707,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z985 u84 84) u87 87),Z5035,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R u107 Z1818 107),Z5802,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2513 113),(R Z6925 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z297 u78 78),Z4016,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1145 u94 94),(R Z5167 u78 78),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1981,Z6112,Z1981,Z1981⟩,⟨(R u113 Z2726 113),(R Z7294 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4440,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1397,Z5494,Z1397,Z1397⟩,⟨(R Z2101 u120 120),Z6378,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u43 Z3007 43),Z7428,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u45 Z627 45),Z4860,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1572,Z5601,Z1572,Z1572⟩,⟨(R u45 Z2299 45),(R Z6715 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3385⟩⟩,⟨⟨⟨Z172,Z3762,Z172,Z172⟩,⟨(R u28 (R u20 Z1004 20) 28),(R Z5094 u78 78),(R u28 (R u20 Z1004 20) 28),(R u28 (R u20 Z1004 20) 28)⟩,⟨Z1864,(R Z5968 u16 16),Z1864,Z1864⟩,⟨(R u49 Z2532 49),Z6964,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z344,(R Z4142 u78 78),Z344,Z344⟩,⟨(R (R (R Z1249 u84 84) u87 87) u120 120),(R (R Z5230 u23 23) u87 87),(R (R (R Z1249 u84 84) u87 87) u120 120),(R (R (R Z1249 u84 84) u87 87) u120 120)⟩,⟨Z2022,Z6188,Z2022,Z2022⟩,⟨Z2827,(R Z7321 u16 16),Z2827,Z2827⟩⟩,⟨⟨Z485,Z4562,Z485,Z485⟩,⟨(R u28 Z1419 28),(R (R Z5523 u23 23) u87 87),(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨Z2195,Z6434,Z2195,Z2195⟩,⟨(R u45 Z3125 45),Z7557,(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4914 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1608,(R Z5644 u124 124),Z1608,Z1608⟩,⟨(R u109 Z2321 109),(R Z6768 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3458⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29835 ok29835)
