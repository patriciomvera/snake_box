import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s13496 : Store4 := (node (node (node (node (node (lf 57349) (lf 1712209) (lf 3522847) (lf 1004384090159480844)) (node (lf 1677910023) (lf 5973286937) (lf 3506545) (lf 12617777188)) (node (lf 57727649128457) (lf 7852564517) (lf 9297996766251510611992) (lf 57727649128457)) (node (lf 12953575583) (lf 135256306680024) (lf 138550545711156) (lf 12953575583))) (node (node (lf 13490135177) (lf 14027432137) (lf 3309875) (lf 14965620772)) (node (lf 1269787) (lf 104576584825608356753915930) (lf 3473791) (lf 3758489636)) (node (lf 1949838) (lf 1941613) (lf 8264952079822667284510) (lf 1949838)) (node (lf 13691846853) (lf 9335178535360133824700) (lf 112163071557696) (lf 13691846853))) (node (node (lf 1302671) (lf 9003002018649834406084) (lf 3162443) (lf 122609505796138)) (node (lf 8191075032088930599054) (lf 761933) (lf 139650057355316) (lf 8191075032088930599054)) (node (lf 16376103093) (lf 139654084813006) (lf 9371810767442782191646) (lf 16376103093)) (node (lf 128106595131529) (lf 2072769) (lf 139651802185806) (lf 128106595131529))) (node (node (lf 1677893651) (lf 1827033) (lf 3408225) (lf 1062977070374420584)) (node (lf 1324114368224616454) (lf 12986944728738600517712) (lf 9297870665461944008728) (lf 1324114368224616454)) (node (lf 137451571470490) (lf 2007157) (lf 139649252048936) (lf 137451571470490)) (node (lf 130305886871749) (lf 3162383) (lf 9371954898024021098554) (lf 130305886871749)))) (node (node (node (lf 2483101701) (lf 62127843434569) (lf 3162407) (lf 1004410478438940684)) (node (lf 10604445847) (lf 14564368537) (lf 3449251) (lf 12617777200)) (node (lf 163831125205002) (lf 1908841) (lf 9298077831044803428376) (lf 163831125205002)) (node (lf 17114325151) (lf 8389615675) (lf 9371873829932193398836) (lf 17114325151))) (node (node (lf 5033271307) (lf 16174948553) (lf 3309881) (lf 14966816804)) (node (lf 3959676955) (lf 2056395) (lf 138548666662936) (lf 127550328537126)) (node (lf 167133284016168) (lf 68727060930637) (lf 112160789856286) (lf 167133284016168)) (node (lf 6912860231) (lf 14093884496544365527102) (lf 138551351017536) (lf 6912860231))) (node (node (lf 9597722761) (lf 729171) (lf 3359055) (lf 116011630624816)) (node (lf 8191210140077751713934) (lf 14832804045) (lf 1835104) (lf 8191210140077751713934)) (node (lf 35737953542185) (lf 62129856946225) (lf 9371873817837565493278) (lf 35737953542185)) (node (lf 5302231115) (lf 1144052859925168320) (lf 139653010145376) (lf 5302231115))) (node (node (lf 5704458261) (lf 1827015) (lf 3514795) (lf 74770012209160)) (node (lf 57727112241189) (lf 1585320401457315920) (lf 105563317338136) (lf 57727112241189)) (node (lf 139100906021045) (lf 13724936101522781798452) (lf 9298023796645367906344) (lf 139100906021045)) (node (lf 8707800064226900869260) (lf 3293461) (lf 9371954901322555981888) (lf 8707800064226900869260)))) (node (node (node (lf 2483200005) (lf 62128917192781) (lf 3244331) (lf 122605076348942)) (node (lf 10330573028832560988180) (lf 14564270233) (lf 3391869) (lf 12617777208)) (node (lf 1540236) (lf 132506789159081) (lf 9371954879332323426328) (lf 1540236)) (node (lf 175926223028280) (lf 16980598971) (lf 109963645616186) (lf 175926223028280))) (node (node (lf 1155085) (lf 679955) (lf 3162431) (lf 130856849883172)) (node (lf 156136825372692) (lf 6510321749) (lf 131951999451166) (lf 104466221613104)) (node (lf 31339638579237) (lf 1957999) (lf 138549069316126) (lf 31339638579237)) (node (lf 44535120437257) (lf 9408965512754617893054) (lf 138551887888456) (lf 44535120437257))) (node (node (lf 14027071625) (lf 680007) (lf 3424597) (lf 130856849883184)) (node (lf 15100813471) (lf 778319) (lf 139650460008506) (lf 15100813471)) (node (lf 1531963) (lf 62129454063665) (lf 98967321215016) (lf 1531963)) (node (lf 13893214411) (lf 3293443) (lf 9298077849736501100602) (lf 13893214411))) (node (node (lf 83418980840614172431630340) (lf 1630359) (lf 3260771) (lf 1044909887320358920)) (node (lf 57728185999399) (lf 876645) (lf 116558433779736) (lf 57728185999399)) (node (lf 1135012671898730676) (lf 16443416757) (lf 8265042157312772997160) (lf 1135012671898730676)) (node (lf 100949364644900102929465414) (lf 3391773) (lf 9372081019704308629600) (lf 100949364644900102929465414)))) (node (node (node (lf 1122313) (lf 123709085573321) (lf 3211569) (lf 1062972117538930708)) (node (lf 972865490711134356) (lf 761883) (lf 3539325) (lf 936856485370658884)) (node (lf 15839232140) (lf 7315742795) (lf 92369580261406) (lf 15839232140)) (node (lf 1613893) (lf 1711436586065756252) (lf 123157785346106) (lf 1613893))) (node (node (lf 43432789794823) (lf 102762974726248130400632900) (lf 3506497) (lf 122608297689126)) (node (lf 10551960965571011592206) (lf 6241820749) (lf 109962437656616) (lf 936853188714823742)) (node (lf 64324987412501) (lf 69826572574799) (lf 7600896314765679738910) (lf 64324987412501)) (node (lf 99135164195684672269221896) (lf 2089153) (lf 138552156323916) (lf 99135164195684672269221896))) (node (node (lf 114359947853960) (lf 974919) (lf 3391835) (lf 127558315638888)) (node (lf 1315079681179164676) (lf 1827023) (lf 6862900447727854010392) (lf 1315079681179164676)) (node (lf 11585104749883086422042) (lf 13577312604388730732592) (lf 113260972589096) (lf 11585104749883086422042)) (node (lf 59928551710733) (lf 3178765) (lf 9298086856935755857978) (lf 59928551710733))) (node (node (lf 14228553877) (lf 5973385289) (lf 3285391) (lf 103364025532436)) (node (lf 57727649128485) (lf 7047258149) (lf 7379535382582227583000) (lf 57727649128485)) (node (lf 69823350956063) (lf 8523800679) (lf 112162266251316) (lf 69823350956063)) (node (lf 8191291231262545068174) (lf 3522845) (lf 122604673695752) (lf 8191291231262545068174))))) (node (node (node (node (lf 155653) (lf 53331750412365) (lf 3178789) (lf 122604942032908)) (node (lf 2080563219) (lf 15101272277) (lf 3178869) (lf 127554087092260)) (node (lf 1384584) (lf 6778560549) (lf 9371783742546483036184) (lf 1384584)) (node (lf 12819325087) (lf 2056315) (lf 139650057355316) (lf 12819325087))) (node (node (lf 13490266249) (lf 15101206733) (lf 3178809) (lf 14965669924)) (node (lf 253979) (lf 1810635) (lf 3506559) (lf 127550328537124)) (node (lf 15973466254) (lf 68727060930667) (lf 102265185058846) (lf 15973466254)) (node (lf 14228717765) (lf 2089087) (lf 113262583201856) (lf 14228717765))) (node (node (lf 13892837519) (lf 8117540287063797563540) (lf 3375437) (lf 14965686320)) (node (lf 8191210140627843104918) (lf 1024093) (lf 1523770) (lf 8191210140627843104918)) (node (lf 134153036538004) (lf 1974385) (lf 9371846796239801221150) (lf 134153036538004)) (node (lf 8560262142083443769540) (lf 1974497) (lf 138552693194836) (lf 8560262142083443769540))) (node (node (lf 5704425491) (lf 1777863) (lf 3440993) (lf 1099005867393450088)) (node (lf 26940786663461) (lf 12986944728738600517712) (lf 98966247473176) (lf 26940786663461)) (node (lf 137451705688218) (lf 68727329415253) (lf 7084387486198430908456) (lf 137451705688218)) (node (lf 130306960629957) (lf 3244303) (lf 9372026955618059157562) (lf 130306960629957)))) (node (node (node (lf 1409392645) (lf 62128917192783) (lf 3211559) (lf 1044957718492545036)) (node (lf 1253401) (lf 1843417) (lf 3187075) (lf 127554087092272)) (node (lf 163834346553387) (lf 62129453998121) (lf 9298086838244058185752) (lf 163834346553387)) (node (lf 1144019871287689374) (lf 8523833459) (lf 9298167918430513791028) (lf 1144019871287689374))) (node (node (lf 2885804043) (lf 8855446076609906966728) (lf 3359035) (lf 122608297689124)) (node (lf 12550660251) (lf 1663131) (lf 92369580261406) (lf 127550328602662)) (node (lf 1378164162030895155) (lf 13429734148749317144652) (lf 113260301500446) (lf 1378164162030895155)) (node (lf 13893181639) (lf 14093884494345342271550) (lf 139650862661696) (lf 13893181639))) (node (node (lf 10805682313) (lf 729159) (lf 3408207) (lf 122608700391472)) (node (lf 10805829785) (lf 16980353237) (lf 1966192) (lf 10805829785)) (node (lf 35737953542169) (lf 62129856913457) (lf 9298167906335885885470) (lf 35737953542169)) (node (lf 7181295691) (lf 3187075) (lf 139654889193596) (lf 7181295691))) (node (node (lf 46732801155093) (lf 2023647) (lf 3539297) (lf 1044909887320260616)) (node (lf 31339370061863) (lf 15101206689) (lf 109961363914776) (lf 31339370061863)) (node (lf 16980091067) (lf 13724904574675183108148) (lf 9371810772940340330536) (lf 16980091067)) (node (lf 8707854107422429315212) (lf 3408153) (lf 9298167931624653324364) (lf 8707854107422429315212)))) (node (node (node (lf 4630814725) (lf 62128917192777) (lf 3309867) (lf 1004417075643023374)) (node (lf 10330573028832560988168) (lf 1777817) (lf 3416479) (lf 127554087092280)) (node (lf 1933500) (lf 15638012073) (lf 9298239960631389061144) (lf 1933500)) (node (lf 175926223028272) (lf 17114816699) (lf 112162668904506) (lf 175926223028272))) (node (node (lf 1207006482449645572) (lf 1745107) (lf 3375425) (lf 134155384815652)) (node (lf 156136825372684) (lf 6510321741) (lf 139648580960286) (lf 134153036005424)) (node (lf 31339638579221) (lf 69826572574827) (lf 139648580960286) (lf 31339638579221)) (node (lf 57729259970569) (lf 2089213) (lf 139651399532616) (lf 57729259970569))) (node (node (lf 87970460827784) (lf 974931) (lf 3490133) (lf 134155384815664)) (node (lf 12953329817) (lf 1040479) (lf 139651399532616) (lf 12953329817)) (node (lf 34638576115755) (lf 13577312605488510992464) (lf 102265856147496) (lf 34638576115755)) (node (lf 1679437) (lf 3318163) (lf 9371864826031473524794) (lf 1679437))) (node (node (lf 117110136316053) (lf 2023575) (lf 3309923) (lf 103363622862862)) (node (lf 57727112241161) (lf 876647) (lf 123155503644696) (lf 57727112241161)) (node (lf 1564735) (lf 139104664330421) (lf 102266661453876) (lf 1564735)) (node (lf 100948774286038799349235726) (lf 3440925) (lf 1004379691844468744) (lf 100948774286038799349235726)))) (node (node (node (lf 40134926082057) (lf 14027448521) (lf 3309873) (lf 14966587428)) (node (lf 972861642219094152) (lf 1007691) (lf 3359103) (lf 3221536804)) (node (lf 16040583311) (lf 7315742763) (lf 7084306415907579953182) (lf 16040583311)) (node (lf 46734412161093) (lf 1711436586065690716) (lf 138550948364346) (lf 46734412161093))) (node (node (lf 1215988393071165446) (lf 102762089264516544363790356) (lf 3522881) (lf 122609505796134)) (node (lf 10551960982613777399830) (lf 8389369941) (lf 112161460944936) (lf 1044939579771912254)) (node (lf 64325255864341) (lf 69826438291535) (lf 8855274911780210950174) (lf 64325255864341)) (node (lf 99135754527527676485877768) (lf 17114734817) (lf 139651667968076) (lf 99135754527527676485877768))) (node (node (lf 3422724115) (lf 581655) (lf 3490139) (lf 130856850522222)) (node (lf 1315106070263562277) (lf 2089183) (lf 7526983234382605828120) (lf 1315106070263562277)) (node (lf 104466222637210) (lf 132507192107241) (lf 116559507521576) (lf 104466222637210)) (node (lf 44535388872717) (lf 3195149) (lf 9371873833230728282170) (lf 44535388872717))) (node (node (lf 116560313385109) (lf 5973385241) (lf 3375473) (lf 103364025581588)) (node (lf 57728185999397) (lf 7852630117) (lf 7527109335172172431384) (lf 57728185999397)) (node (lf 69823216705567) (lf 1684415537856004198) (lf 113261777895476) (lf 69823216705567)) (node (lf 8781650092566125297806) (lf 3359007) (lf 122608164077576) (lf 8781650092566125297806))))) (node (node (node (node (lf 90119) (lf 62127843434573) (lf 3195173) (lf 122604942131212)) (node (lf 2080563207) (lf 14564368585) (lf 3252619) (lf 10737827882)) (node (lf 1900713) (lf 7986864231) (lf 9371810764144247308312) (lf 1900713)) (node (lf 17114325179) (lf 8523849851) (lf 9371783757939645825076) (lf 17114325179))) (node (node (lf 1006739467) (lf 16174948557) (lf 3211577) (lf 14965686308)) (node (lf 221195) (lf 2056413) (lf 1245208) (lf 127550328602660)) (node (lf 62126769446953) (lf 68726792478797) (lf 105563719991326) (lf 62126769446953)) (node (lf 14228750533) (lf 14093884496544902529118) (lf 116561118134336) (lf 14228750533))) (node (node (lf 1695887) (lf 9003002018649834406036) (lf 3391821) (lf 14966816816)) (node (lf 8191210140627843104910) (lf 15101305045) (lf 1572928) (lf 8191210140627843104910)) (node (lf 16376045716) (lf 62129856946281) (lf 9371864810638310735902) (lf 16376045716)) (node (lf 8560262138234951729288) (lf 1974465) (lf 139652204838996) (lf 8560262138234951729288))) (node (node (lf 1677893637) (lf 2023641) (lf 3473761) (lf 1099008066416705644)) (node (lf 31338833174565) (lf 1585320401457348696) (lf 9371756720948718764056) (lf 31338833174565)) (node (lf 12953559227) (lf 68727329300565) (lf 7379562412976084877352) (lf 12953559227)) (node (lf 130305886822541) (lf 3293455) (lf 9372080998813587701818) (lf 130305886822541)))) (node (node (node (lf 2483134469) (lf 53331750395977) (lf 3162411) (lf 1099000914021089292)) (node (lf 10330428896601853558792) (lf 15101272217) (lf 3219847) (lf 10737877042)) (node (lf 163834346430474) (lf 16175145161) (lf 9371873814539030609944) (lf 163834346430474)) (node (lf 1581121) (lf 8523833403) (lf 9372080995515052818484) (lf 1581121))) (node (node (lf 5033287691) (lf 696403) (lf 3391803) (lf 122609505796132)) (node (lf 156132396138508) (lf 2056347) (lf 1294366) (lf 12616859690)) (node (lf 1378164161628233746) (lf 16980484301) (lf 116558836432926) (lf 1378164161628233746)) (node (lf 13826064583) (lf 17114816751) (lf 113263120072776) (lf 13826064583))) (node (node (lf 14026907785) (lf 974937) (lf 3457359) (lf 122609505796144)) (node (lf 123705863954585) (lf 16980353229) (lf 2064508) (lf 123705863954585)) (node (lf 35737953443865) (lf 62129856716849) (lf 9298239963929923944478) (lf 35737953443865)) (node (lf 5302214667) (lf 3227907) (lf 8265006138411358617658) (lf 5302214667))) (node (node (lf 5704425477) (lf 1826967) (lf 3162467) (lf 74770012225544)) (node (lf 26940786663433) (lf 8302034753247350751392) (lf 112160387203096) (lf 26940786663433)) (node (lf 12953559221) (lf 16980549845) (lf 7527172394363048755240) (lf 12953559221)) (node (lf 8707854109071898083468) (lf 3424537) (lf 9372081008709192351820) (lf 8707854109071898083468)))) (node (node (node (lf 1006706695) (lf 114912858317001) (lf 3326251) (lf 122605478903828)) (node (lf 10330573028832560971784) (lf 761931) (lf 3441021) (lf 134151156957240)) (node (lf 1933452) (lf 131957033337000) (lf 9372026936926361485336) (lf 1933452)) (node (lf 175926222979120) (lf 2072701) (lf 113262180548666) (lf 175926222979120))) (node (node (lf 1679501) (lf 1744981) (lf 3408193) (lf 14965669926)) (node (lf 156136825323532) (lf 8389402717) (lf 1376296) (lf 104466221613106)) (node (lf 64325255864371) (lf 69826572574823) (lf 7379535385880762466334) (lf 64325255864371)) (node (lf 57729796874249) (lf 2089201) (lf 113263388508236) (lf 57729796874249))) (node (node (lf 114358739894408) (lf 679959) (lf 3359063) (lf 14966816824)) (node (lf 15100813465) (lf 778271) (lf 6198817661073102192664) (lf 15100813465)) (node (lf 11585104751532957909018) (lf 13577312605488510795824) (lf 105564391079976) (lf 11585104751532957909018)) (node (lf 59928551710789) (lf 3350935) (lf 8265069188806141919290) (lf 59928551710789))) (node (node (lf 12080840853) (lf 9076798002143725928598) (lf 3342691) (lf 87970862792724)) (node (lf 31339370061861) (lf 942187) (lf 138548666662936) (lf 31339370061861)) (node (lf 35738356244511) (lf 2023543) (lf 105565196386356) (lf 35738356244511)) (node (lf 100949364644900102929465358) (lf 3473693) (lf 1004384089891045384) (lf 100949364644900102929465358)))) (node (node (node (lf 9740061028098481635332) (lf 15101206735) (lf 3162419) (lf 14966587440)) (node (lf 972865490711134344) (lf 614427) (lf 3383707) (lf 3758407716)) (node (lf 1556622) (lf 7449960491) (lf 98966650126366) (lf 1556622)) (node (lf 117111747322053) (lf 14020088513050675347548) (lf 139650460008506) (lf 117111747322053))) (node (node (lf 1216014781350232070) (lf 102762974726248130400632852) (lf 3547567) (lf 14965669930)) (node (lf 10551960982613777399822) (lf 761941) (lf 123156577386536) (lf 1071961177536184382)) (node (lf 134702859460757) (lf 16175194319) (lf 9297996769550045495326) (lf 134702859460757)) (node (lf 128106595147973) (lf 2072817) (lf 123159127523406) (lf 128106595147973))) (node (node (lf 82814444134824463330082835) (lf 974871) (lf 3318163) (lf 1062972120760156228)) (node (lf 1315106069458231300) (lf 1826975) (lf 7600770210677578252312) (lf 1315106069458231300)) (node (lf 137451705696443) (lf 16175194345) (lf 123156577386536) (lf 137451705696443)) (node (lf 59928551661581) (lf 3244301) (lf 9298113878533520130106) (lf 59928551661581))) (node (node (lf 1237015) (lf 6510288969) (lf 3457393) (lf 10737811492)) (node (lf 57727112224777) (lf 7315693605) (lf 7600896311467144855576) (lf 57727112224777)) (node (lf 1432213955031851066) (lf 2089207) (lf 116560312827956) (lf 1432213955031851066)) (node (lf 8781650092566125265038) (lf 3408159) (lf 1062972116733624328) (lf 8781650092566125265038))))) (node (node (node (node (lf 1161938600137375748) (lf 53331750412361) (lf 3309861) (lf 122608164110348)) (node (lf 10671562903) (lf 1777877) (lf 3277175) (lf 10737877040)) (node (lf 15570641032) (lf 7449927719) (lf 9371846792941266337816) (lf 15570641032)) (node (lf 140200551866527) (lf 8389615723) (lf 9371864822732938641460) (lf 140200551866527))) (node (node (lf 2885787659) (lf 15101206729) (lf 3227961) (lf 14965735460)) (node (lf 483355) (lf 1810587) (lf 102264782405656) (lf 3758489638)) (node (lf 167130062790696) (lf 68727060930661) (lf 109961766567966) (lf 167130062790696)) (node (lf 5302198343) (lf 14093884496544902398014) (lf 123158187999296) (lf 5302198343))) (node (node (lf 13892837519) (lf 9002984002601856041108) (lf 3457357) (lf 122608297689136)) (node (lf 8191210140627843072142) (lf 15101305037) (lf 1736788) (lf 8191210140627843072142)) (node (lf 134153036538004) (lf 62129856946257) (lf 9298086841542593069086) (lf 134153036538004)) (node (lf 8560262142083443769480) (lf 1843393) (lf 138553498501216) (lf 8560262142083443769480))) (node (node (lf 3556974613) (lf 1777815) (lf 3490145) (lf 74769341120520)) (node (lf 22542605918217) (lf 1585320401457348688) (lf 102264782405656) (lf 22542605918217)) (node (lf 12685107381) (lf 68727329169461) (lf 8265006128515753967656) (lf 12685107381)) (node (lf 8117504253868195217548) (lf 3391763) (lf 7822320312737077985344) (lf 8117504253868195217548)))) (node (node (node (lf 4630618117) (lf 62127843418185) (lf 3195179) (lf 122605076250638)) (node (lf 10330573011789929414664) (lf 1777865) (lf 3375485) (lf 12617777202)) (node (lf 15906349197) (lf 16175145129) (lf 9298167903037351002136) (lf 15906349197)) (node (lf 35738356228145) (lf 17114833147) (lf 105565599039546) (lf 35738356228145))) (node (node (lf 5033517067) (lf 942163) (lf 3506491) (lf 127558314950692)) (node (lf 1279072873453092876) (lf 9224371956932425629850) (lf 112160789856286) (lf 127550328602672)) (node (lf 1482805) (lf 138554573168844) (lf 123155906297886) (lf 1482805)) (node (lf 40136939708425) (lf 17114816703) (lf 123158724870216) (lf 40136939708425))) (node (node (lf 14027071629) (lf 729111) (lf 3391829) (lf 129757338239024)) (node (lf 12953329823) (lf 794719) (lf 2080894) (lf 12953329823)) (node (lf 1405154423310975000) (lf 62129722499121) (lf 9372080983420424912926) (lf 1405154423310975000)) (node (lf 12175328513094859710474) (lf 3252619) (lf 9298059835337991585850) (lf 12175328513094859710474))) (node (node (lf 5704687637) (lf 2023623) (lf 3228003) (lf 1044909887320277000)) (node (lf 57727649128487) (lf 843877) (lf 113259898847256) (lf 57727649128487)) (node (lf 16980091061) (lf 16980549813) (lf 7600959370658021179432) (lf 16980091061)) (node (lf 1695823) (lf 3375389) (lf 9372081009808703979598) (lf 1695823)))) (node (node (node (lf 2617368583) (lf 14027448525) (lf 3178801) (lf 1044957719029415956)) (node (lf 720660063086346376) (lf 1007709) (lf 3506557) (lf 104466222415934)) (node (lf 15839232140) (lf 7449976939) (lf 9372080980121890029592) (lf 15839232140)) (node (lf 106115624304800) (lf 1711436586065756268) (lf 116560715481146) (lf 106115624304800))) (node (node (lf 1171471) (lf 64327135043605) (lf 3440961) (lf 14966816806)) (node (lf 1302559) (lf 794717) (lf 102265856147496) (lf 104466221613112)) (node (lf 64324987412517) (lf 62129856897103) (lf 7527109338470707314718) (lf 64324987412517)) (node (lf 99135754527527676485877828) (lf 2089185) (lf 123158993305676) (lf 99135754527527676485877828))) (node (node (lf 114359947870344) (lf 778263) (lf 3359067) (lf 122608701374532)) (node (lf 1008911880453079192) (lf 1843423) (lf 86871619387416) (lf 1008911880453079192)) (node (lf 11585104751532957843482) (lf 13577312605488242360368) (lf 109962437656616) (lf 11585104751532957843482)) (node (lf 42336231399437) (lf 3293449) (lf 8855364999165921312826) (lf 42336231399437))) (node (node (lf 14228324501) (lf 6510288981) (lf 3178861) (lf 103364025466900)) (node (lf 26940786647049) (lf 1594336947366314084) (lf 139648178307096) (lf 26940786647049)) (node (lf 69823350956091) (lf 8523800691) (lf 109963242962996) (lf 69823350956091)) (node (lf 100949364644900102929432590) (lf 3490077) (lf 122604673597448) (lf 100949364644900102929432590)))) (node (node (node (lf 11342651529) (lf 16174948559) (lf 3227955) (lf 12617777235)) (node (lf 972865490711117960) (lf 1007643) (lf 3408255) (lf 127550328455204)) (node (lf 1949886) (lf 7181262891) (lf 6862999530218191224862) (lf 1949886)) (node (lf 116561924391109) (lf 1711436585663037532) (lf 109964048269376) (lf 116561924391109))) (node (node (lf 1216014782356905994) (lf 134704470204565) (lf 3424585) (lf 14966816810)) (node (lf 10551960982613777367054) (lf 8389369933) (lf 1474612) (lf 1098982775300456510)) (node (lf 12617949332) (lf 17114718415) (lf 9371783745845017919518) (lf 12617949332)) (node (lf 128107668906181) (lf 2072801) (lf 138552290541646) (lf 128107668906181))) (node (node (lf 1220629) (lf 103367511432038938879508502) (lf 3375457) (lf 1062963868517163088)) (node (lf 1324114368224616454) (lf 1843297) (lf 8855148807692109463576) (lf 1324114368224616454)) (node (lf 1126004373065261210) (lf 7852679219) (lf 138549740404776) (lf 1126004373065261210)) (node (lf 100344827939109294114947140) (lf 3293453) (lf 9298167921729048674362) (lf 100344827939109294114947140))) (node (node (lf 2080579607) (lf 6510288921) (lf 3482023) (lf 10737877028)) (node (lf 57728186064937) (lf 7852564549) (lf 8855274908481676066840) (lf 57728186064937)) (node (lf 12953575611) (lf 2007273) (lf 123157382692916) (lf 12953575611)) (node (lf 8781650092016033906830) (lf 3490079) (lf 1099000913752653832) (lf 8781650092016033906830))))))
set_option maxRecDepth 524288 in
private def p13496 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xa6c1cd447f88fe00ca1bdc33903e10bde1bd82f688ff001c1ee447980be091a221c2050652077c0f88095088511ce167871e88e30b3c38d42ef85aa0bba236c2bd0e050fee16783fa88d30b3c369445d85621b5a22dc2c30e09116616c872280270c0c00940ed81da192a05ec2d501790ba616782e883e70b440f9423d845a08f211cc22d04710b9e16782e6874f0b4c1d340b985aa02e205fc2d5017d0ea616983a8874b0b4c1d241f785a207da0f8c2d103e107d616881f4854311a415043f788d20fda003c485000d109e2428426880b1234202444788fe111a1e6c49307990176249805c888b124c22243e7893a0f9a215c49d08550f9622e83e487af11741eb437b88f20dea22bc48b08ad073e24581ce8863122c21843e189160f821bdc48706f50bde23882f688af11b417b444188e60bda150c45b05410f9e22b82a0879b116415041cf8882073a02ec3e700b9001e1e6800685c30b3c17040bb85aa02ea171c2cf05c5090614282c904810eae16983aa858f0b5c16342ed85ae0bb2123c233048d07e616c81f883f70b640fd41fd85b207f20ffc2d903fd0ec616d83b0818f0b7406340c185ba0302061c2dd0185031616e80c481930b7406446c18356086c0e3409384fe0b3c049871d0d811d3e1b083808dcf0d9c373474d85861c32200c36708011b9e11682c30dcd112622484968e9708dc0db4749814602c21a9c33106a51d1e1c282c307311b2e16786ca8dcf0e6403786e688cf0b3c233440185861002172c2cf05c91d1616a807f01751d0e15e80690e1906ee10381ba8913017c38b443f891210fa11dc22d00d21c3436a823a811b1c7404643f18926017c1f8870c887b11ac38683f9887a0fe224dc49d05a6126c1d3441f890a107a3a0c2b70e7f0e3439ec0a702f61b7e36f824f049a1b1a122c28904891cee116823a8e73102c21a4737857a1cba0ddc1a703751bbe14386ee8d9f01bc058440180de1b3a1e8c00708ba0f421b9c2b701460b54200424586e60912048c07f0121114e02f8031015d08660228218889311a42294095893a1122046c095049e023239ac29f052e02c209cc13901611cce04883ed086d1bbe11986ee848308cc120410b8466042a23ec47f08f91cc602f80a101611bbe1b686ee8e4b09ec392424584660b2c122472f80d202c2179c2d505e51cb611982448e571bac21a43eb8586019c38283eb01211b1e16986c68ddb0b4c3764729814e1c1237ac2cf056a0e1437a46c78d8e02ea393c28901311b6602f80b088ab008436c442d892610b212fc49d08aa097a21dc43d0875113623f844c8e4b01a404846f5874e1bd4172424580e60912170c27d04260b82391c21f03f91c1603380b08ddf0b2c1224215808a0852233c2b70ddd0fee2198439093a11a41fd84670e0a02ea390c17702ad1b7611986dc88031bbc03f846b017610f420042c7858e088c176471f856e09fc37780910e3b118c1f6c48907d91246249849107351c6e2198439093a11a41fd846701760a6417242f385e602ea362c2dd03061b12387c2d3056e1c3a37ec6fd07f51c6611982c904891c5e1198244848306741204715842e07440f3434f856a0b3c219845f091e064c173834f07351c4e11982408e2311a4233470f84fe1be4172470d814e02c21f5c40b07d50bbe051807f05de02ea385c07f0dd11c261fd849d0e0f10cc0c94705849e0b92381c0690d9f08b4367470187120e6237fc29301311b7e16986de8dfb127422f46df85ca117c24e83fb09361b7a371c2d30dc51b8616186e08df71b0c37cc1910def119c23484388deb117c379c49d09351bc622f86c28dc305e437046ef84fe0b92376c3a70936127421981908dc70ad417886e309220934249846105c91bae24984908dd30b540ba80a901751b9e24a845104791b962298469092e0e62228c48908a11b5e1168277047a1b5c36146e385a60e1417883a70922124c24f46e185a60e14178849109260ff424f86df817609741d346cf847a114424483f301611b2e1cc82e5082f1b3c24843ff88d20ffa207c6d10161102e24983f085e706441fd849d08650bc61c2839885df02c4121c3fb093a0fba06ec2d70d95004e00980dc82170b240ce824281bf054c0854017802e0bc406f82ef05e6102606d84170dbd0bc6204840b09161234201840f01b60bc436fc02b02191b7616282448db70a3c1898380882f07b42014109805604221edc1750a390f2e24683da855f0d7c09541e386be0f2a0f0c1e303c20aba1e5c3cb082d1076245841c87970f2c20e812c88eb122c204441588ee0caa1eac10b0636105417b83d508e9042e18d810a88df009c084440d891a103a1f4c41d0916108a1e9c1ed07b101c603883d307d107b6245840c83d307b415181e887bf11741ef43cf879e11bc17b46cb858a0a0c176466b893a0fea325c0ef01c619aa0dfc2d90d9506f60df81bd04e91926325864904e9069611f81a485230a4404d46d98522027236bc461089f124c22746d588a212241f946d3856e02bc17186d187e21b3e249846084af097412b83a6842b0b640d581d1042a07e2366c39102d6057a365c1ab03f908660d582d7043207e2364c29301391b1e1d3815d87fe11a4251409f814e055204bc09f04ce025a0adc15d055a056a362c0ab01851b0e167827705620b92360c27f05c1) (ReplayFast.packedGroup 6 0x7f20dac339040a0d520d2c21d05da098c13381f9055603020c5c2b90efd04f615f878680bb08c402e412981461b82093c27705621b5a08dc06f0edd044e1c281790dbd037e0aa842f085a0ffc24f80de821f081c0d381f0820b19ac16a83890dd202a412a83e681ef072415f844281e7100414f86e681db007c18a40e786ce1b92070c283058a1c4a028c0f300a203b434f80f70cdd037e05480db82f60e9c06cc25d0175014607986710d46039c354404f853202ea026c1670225012e13d846c803b0e5c14b839e80230c3c1e4400983920e142504003801200440014013883e04aa008c6450caa03ac31b400982da059c008800905b60b7429285ab02f6163a008c16702da0b6c16e818b0c56000c32380e30c71001618d810c8007000c00280310221003613e85e680130b74004817902ee148a004c2db05ba16740ba85328007000c004816d000a188c006862b023618c43cf8620801b0024311801102da059c0b780090c460014018801d0c4204543cf8631036a0412001c0050012059c0b6812f0c460034001800b0c2a004c09e81270c66078c312401d85b60b5c16e85690a3615ac2b38563002f0b0c1c4873c801b0034004816702da001416b82dd0c1e188c2fb80250026049c20c83cb0c36035c0288021003e18b42b28567041a00ca009c2db05ba062c3158011831e189a006c00902de05b416d82d7002200341eb841b009a188a008c0090c1d003600c816d000a00c416b82dd002a007404580d700a50026004812f000a1e74202841902de05b400b8019025e1e74201841d03da11d416b826d05ba098431e801300221e8430e4009800a002431e8027025e1e7420383df001a05b4134826b05ae09b416e82610bf200cc0e9861d01ae0084028864d03b606843244011825e04f4329864302a60aba004c12f000a1e74202841902510016097804b000a05b40b78009009e043c00840138c7a0d6c3234011825e00442028419002e037a008c01301b2036c00882f90602038206fc5f90c9e18f402482fd06361024308404f809e101420c80170c0900260d28605034a04bc025800901b2100c0f68475000a043c327863d06b6191c097800901b2100c0f680df0c850696097804b001203642028419000a04a60b7816d002d01363cc8128802f1e6c0944005809604bc3228005002e002406c84050832196c16c82db02520d0c1a04017800a1914025812f0226044432d8017036a196200bc5fb009a012417c80db080a106409483510c82184c00b863a81c30bf411f40058096181c08981a5080611d40f6863f063a043400280e10c6d069609780d901b60c0417c83030012004432b81e5034207040d28663020217fa0e0c5f50382185a11fc23f0cc1013e06c80db0602183417c860b0606182400480110be6013c300435b86b6194408d8635002e18421adc31d021a00140708634847f17f430c86650cba013e11f87528097012c0278631036a044c0b6816f06ba0b6c16b83c8836b0b6416d835b0681013e02781b5060f0cc408f41b585b60b7431481670315038618380e08097180c025861a809f05b4314404b809e012c083404f8c5e0b6413482d704c2186c01a804f009618b40e385f7036a15c42b782030ad91e8e05182b7015d1e8604d80d68edb09dc3b6479f82de1e6c206479d801a03623cdc2db05ae1e661a183c8881b009c18e8129081a0432146c28d01aa0b1a3cbc0d3032d1e5614382cb06da1c4a3a9c1c103451bf613e820705c519b613e82e88943082c19c844d074a093412c82e30ea607c2226c4a10946113438881f104960b8a334c2b70df20b92333c381013604060e081a081fb11f423240f381e603e407781010ccd03ce07980fd01d219b2079c0f30cd10a6613b86fc81e703cc34d40b58ee61ca2056c0ad053202d23c9c2b305c51e46159821105c50a1603a871682bf0a94153815e82170a14085478f84fe0b923c4c0cf0f11031605580c48f1b0d9c22e43a185620e823c5c46108cd0dee10781c9034e0dea3c4c181018f0104063478786520e241cd47858542125a372c6e504791e0e14b82e48f030d04090477f83361cea224c44905e1103620684188efb029c16180b28e930adc3a4447380ce11ca3bdc0a701651c961f6872487ef0fdc21746fd8dfa1db23b7c2bd0ede1b0a3bcc3e707dd1dde1c286e6881f01a415e840e8eeb1d343b9c6d108cd1dc603482bd08ce1dbe230840b0e91103e20784668edb0ac4171476b814602ea3b4c6d105c91d9e38882e48ecb0e4c1d8476388c2192e20586eb0c951d8624b871105cd1d7e0e483e6813309cc04c4703856209dc106819b0dad0e86381823c83d707ac1d0475d872205a41d0441588ae10523adc31907cd1d6600f80968eaf098c138809a8eab0a4c04d4753889a119204ec087013908e61018492838b071414841b9887e06e20e2c28f04e209cc0e28239070107ae15481ea8ea30c4c0d04723870a0e9238fc29b07491c6e14f83a689130d84244423986c2066411c4057808a015a05cc07f014602e2382c2b705ca028c22f866b01711b06011828f06261b02381c44f08c20b9236bc73b089e118417146d3870a0e9a325c7350731122e14783130916071224ac49507310f461e88440893b0b0c3804493839207c2246c40b08b5122e1378380890f0684389448583be)) (q (ReplayFast.packedGroup 6 0x72615981c9089a09641d2845f049a0b8a004c2b3001104460b3811082d700d4196816a891b12342304635856e1cba319c05f06c20ac2063c0cb010e031a30ec0cb08ab021c22a45718ee61d0a158c2c30e9a0fe424c8700818f062406342018196031a0efc20b0eda118c21f8461088a0ac413e81a70392066c0ef820087a70e242b842a187120b440e4861c804f0344163400587120b0c3be874d0736002c013803307a6001212ac2550541185606586148c4f05dc3124571840615c422f85688c4b0e3419c83a88803052c3134195829a0652035c27b00d50a261b882890c4906ee13c8400807709f40dd400187be0f940198001007503de0d3819b01ed18c623380670ec518be38885688c5b01cc393462b85b2093436946298082060408e4615810e18520fac20b067207d2062c0d10189039607286ae8c4f106c306836985fe0da21e8c14b07a11896039824687570eac378462380e61812310c08701961b12247c20506520e1423a833904b2123a30ec7850279186e043804101811866051804a8487028c3a482430175185e228818a81f31aac07c86a68ad70af42b543eb814601fc1f54615803e1b22309c14b08e518461ef8032875705e41d54257893e0ff41c682570dd10bbe15e806902ea0bba0fac1f50ed9183e05182fd0326097421984350de6102c39a83a68c1b01a439d460b80fa05cc2f4408182f20dca00ac0150102023a304c07f014605e4363449580be0512188c3110c09106e15e841a853f114414f84948c0f029c058805f0c0b0dc422140af857a01a4057460386fa1b6a24dc2d3057a08b40538743071a1de2089c0a30225109e1f7840b0de611841d3824d05c910462088427029d0a6e051817901660fbc33586f30ed60974369423787de0dd424d41ff86e217720dbc29b036e08dc1cc409b803e026a062c041018907ae166832d03d5032614781c6808f062402383b105520ab40ff827101910fa609a83e8802300441c0408d811a0b921a2c6f908cd077e0ef8345036d18060bc80a3070a1bb4179c25d05e5068e14381a280a30c34028435b814610042ff824f06b60fba2ffc2bd0d9d0fa60a783e90921096604a86f3092609641d24417882e1e4a2fec0670ee911ee161847a8bf70e2404f45f5815617d20f9c1f3032517e612687668637052c18d836a8bef127402f8361028917d60c186cc88e305240ca41f583ea117a1fdc43308e20fec379824d0e3517ce0bc83ab0e0d06e613e81a7037117ae10187930ae2117a2f4c04101910e5e34b83970d2112461af812c88270f94209444b82f20bba1bdc32905860e141bd84910895069610e81a4852b05fc14a45cd85820b0c2f54481890217322f3c6d10e99178604387888bbb0a243964485870a05e405182fd0326097424241f5812a1bcc0fa415d82f20e141d4815d0e89174615d856a8b9f009401940ef8d421a94077869c8b9b19f433f80ff0d05120624080f901ea1a4a240c68b01f61a1a23dc06705dd05ae0b58116852b05940cb424b88f6120404a871105ce0ba414a824b03e115c616882b30ebd07d60fb81f504b21c7a206c46708d610ec230840b08be1bcc21582b704fe0e340bb80a70752055c33481930166053420641a58086069406882a3054e07e42b7c2710181074619e81d08adb0adc172456b80d20bba05fc1790de619ac05f4569856a0b9a0d2c0d10349008e1148022831709e40c54113856a044a25ec01f097909a615a826905b1159e1b68240840f0ad410340db81521bcc335838d01b515960bc83390755158e0bc85c4817f02f405f829f04ad146e0c28764890b126c21943ab8cd61bcc1d483ab053e0362238c179086610e423886f30e221e0c12b4475870a0e6a236c33f03a10da618d836888870a1c38c426384fe098a0e0c21b03810d4e1848352885f0ad417841d1808a085c0e881fa840f105c1cd41b9840e06e437e441f856e1da43d1413b827602c220dc06904791066034874880a700c40294119865a00d40b78118881305bc0a344078dda100e2018190880b0fec0c9423984260ba2100c1a70cda117c04a823883e71d9c21c40598db21c5a029c05300b200dc10081f2880710d4205873484c305e413043d787f606421e8c0a305e50e7e03683d0872f063c344435b8cd61ba21aac12506ad07060d581c085d70884175435188c2102c3a4431180be1d22132c19b041e1a62011c26f04ca0c4401141e78ee61df2035c2bb00d50676110819d03cd098e15a8262868301fc27a42998b9e0a642e8431d81621ce40c9431b88ae120a06fc0a901bd089611281e880e3016c038415f82ce057a181c185060101c603884208603059c0ad42fd8e1202ea17cc2bb0e010bae01a805885b7089c06e41b98372118a16cc2b505c90b5e0ba859a85730afc2424195824a0652157c1750ae508fe0ba823e85070a0c36e429983361772073c21d01b901ae03580e683a707240e9429782f217220dfc21b037d008e01181c684a3072404a83e704a2124a0bdc17b0b9a05e42f0417b82ea05ec2f440578436015a136c321022d09ae10f81fa84d3105c38040938032024a131c0910e3a1e3a130c1750b3908fe15f878704631cac0c941fd8d2e0bac35c41e58652007204cc2650131078e10f805683b710b40aa41d3845a0ae41e640c5830603120e0c045067e) (q (ReplayFast.packedGroup 6 0x108c212876b017a1d2405983e1079601f4042802500be01b40198259007a026c0ef8556828b049404585c70aba1664158810700be0dfc0a241b78912069e09280c7057a148c29785310a3200bc13b82e50a521184231810708da102c375843f06120c4c295870d05f2149c10581a70e9503de07b81a7041210dc0fb415986fa146c19f83b3024a031c18181e902b2157408d855082b306ec198815905260e0436d8309036d06ee2e3811b0b0106de05181b7023606ec2d741b7857a15fc2bd857704ee0b9410581a708be1184231809508161bac21f81f1036e02c20f4c52f039b1474096853082b30dfc083412d80de1e3208bc5d10b8d043e233877108c2102c17640a5876e045c193832d0996061c1be83b3008e13d413b82bd05ca1184375840b08be10ac167822d01e60294031806d09ce13bc053802f0ef600141c482f902b20f9c1b1812d039a0a52052c277057a0b9423086eb089e102c22f809508ba1c3439d80ad01621cd41b1836509fa0664018800f053a02941cd832106520c8c27d803303d20f7411083cf021e13e2196c11709e60c9e0c384c908ce1184205874309960c6c1d9859a8637067415e846708c2113c07c82ff033201a420587430dd6117c04a83630e6a18d4056839b053a0294018800f06420ca41918593006607a41ee821704420f3c2ca8591021f0cdc08741878726061c0558162822f0ecc08b84a4862f0e2423f42b182ea028c05882b107ee0fbc205866b086a1ba40c88193010604941f44117876e0c5c034827b046a045c18d846708c2102c39a83a10a61045e03482bd0a5e119c230840b0dd61d0c29185310e6a02b41cd80310642059c08b431b8a9603cc29043178ee20edc26442f586c20792176c7430a450bae01784de83370af42738591033603e2168c5f70e99002e216800a855b05fc3cb40578042015a0a1c14308a6045a155c02105d507ee0bb81fa85531b4417040ed804203b214ac611084109d622f84610856102c005c6eb001509b61cd803104d909ae069829484cf18bc24b421f88c215b209cc27304ce0c3c1c0400b814e17ec161849d0e9a1df409c800a83f70e1415a827f0dc60b6437a845f08c211ac1bb83790de61bac21d83a908ea064417d8317063504fe25a8149097d010e19e8043043e07ec22c82ab0add01de03b813e83a70b440e941f9843e07e2118c04304d504c6348868f02621a020edc0170abd04ce14582ec81cb0bec20a409f82f21b4c1bb837904a60e1416982c3014604a404f829b07fa1bac1e680fb06320bec0ec8414813f028c20d4017802e1462017c2b5027a08443b04017805e15742a9801707721582017c09f0aba154c2aa82c301460e240ba873f0ac202a41b983b509960d3c335842b020a02ec2fd8157005e020c099409f8aba154c161873f0ac20ad41da84cb0aa615541c485fd02ea02a41a780e50856093c041809f07d209a20dec3870eb60e6a0d1c2b7087a1b0a09bc68d0cfe04dc34a40a9815205d41eb418b8586192a066c0cd010e1bfa09ac06f0bfe1b540c54133829e108c0f6841d025a0bd408640e9837a068c13a40e5814e1dac12183fd0266076a05ac3b90069016e1088417027900d61da83b701d204d414980b501ca029c02d83830b4e0cb42d284cb05860aa41cc846105ce0b84108859f006a16820fec32706ca0e7209ac05b0aea016c274805b076e169c05a85fd01c903be1cc878a81d3016c2ba40e580b60ee41c9858e816b0ee405a40c3856e1e2c20587290b3502d602d838f0b5101d605382c101de0fbc3944035806a03a2038c2b70169016e1c780750b02016c03882ad075e030a02dc39300ea016c1d7839300ea0e3c0c68171075a1af409a851d07260e0c2b9857f01ca11341a7834d069219ac103824f0ed504d61c9838f031a05c41d686bd07060eec0fe82c309960d1c1a68231073501c61db839300ea0ab42b9857f09c6119c053845f08c219ac205870b0c6a14742be81890bd2099c1cc405b87b60abc28f400b80b6002c038849080eb0e3c1c9818d02e201d41d683af076a17e435e86b5026a1afc1bf834b0d750fde3a683f70bf5054e05385ff0e5213c203ac38f072606340b885970c7a1834252807500ce19e40a986768c1b05cc10084ac8b2f18f40b9838f072606340b885230c7e139c0a58597050e139c033807b0cf5165e1c9860d02e618f4291863f09ce0e0c318806b0b2d18c61c9860d0c7e139c161864106c20edc31885988c830a94142863f855a030e04380cb018518f61c9848982ea130a1ccc2c307060a9420586eb016212241cc434b89960d2c358460d871e13322fcc3af0d6d041e00f81068b9b029c150441b82f2036606c86d2880b03543ac43fb869203ea174c38d02ee0ace0c886ed0bf210e2128c0690a01081e10382e8847305e41fd419d84ee0aca07dc2c308e903e613d860c81eb09ec20d40f1856e1732077c2d104a103ae13e823881d30b240ce40e581520ad420240e381ca038c07780eb01e21a8a072c0e501f203d407d86a881cb1a7434d80ff0d3d038e07180e901c918ee1f083d8808f0cfc0234639803e1d5231bc42b08161bac23fc157027a0012226c3b5099510de012803908fd0e86296851d065b09dc37342b380d20e82100c087040102f605180bc804f0a2c01342918e4a10da12cc0210521) (ReplayFast.packedGroup 6 0x53c01e83e50851011615e86c308c2102c05286c308c2102c1b782bd008a1c34291404f807e1b0c230840b08be19ac13b82bd009e1d2402f829304c207cc3b5812500fa026c2b0404f807e1b0c230840b057a0294299403f831a0af401f817b06de17242cc825708161c34022c05f081100fe297808705260804065804102e6027437f80c1097a017c0508125063900ae00280f50c4200ac1498395006a0af401f801f014605e402282770756046c0f986df06660cd41a6812507160244027855100be054a022c0a30afe037c2ff812507de15742b2816b0b7a16dc36081350b5d007e15e852f04ee1b0c230846b0816113c21d851d00de17fc238845d0e6a02b439d829d0a320d8401881990942007c245852b0a4e04443818528807f14cc2c1811b0b9100ae00280f50c4200d4086836f02d205440998045099200ac1d58331024100ae02281ef019a146409286ad0ce600ac0848413007d054e03e809a826705a40a882bd026609dc361845f08ca025423e816b019a054c0bc856503e604942ac41538a561464294820b067204940e48493036a1ab4359838b03520bec1ea4133819a14bc2de855d067204942f9410d8b921b0c230840b06de05a4299874900be051a07ac005077e03d4002813302a600141ca810f021904ce07a80050266054e15e823509e61b0c230840b09ce054c271836f02de0502099c041006a01a41ca82bd02060434361846108ca102c227847d0e861cd405880ad01f20a7401881990942165408885930422066c0ee828f043606fc0d58353038504461668714821b00d408181550b31040e2e485710b3903d60028035077e03d42fa84a5057a01a422584ac81eb17d402440e586f20392076c38507de0fe40cf40df82f201bc307404b857a012c14f80f4816f05dc2b940918d861184227827708ba0da439d4049838a14ca002c035000a06ec04880d50092172c066853101da132a03cc08700f21bfa024c1a501aa0a340248780812302dc01a8111000a06ec2618091099605dc0458159024a037c28c80cd803e040a05bc035022200140dd80910b3a132c146808b006a0af429985bb056208fc02f8125080a1582048c09109960af405b81770c2a0a340ac80cd014a049430e805f07e612ec30b84b8816f132c05b829303d102460d2828d057a08b426880a7099616ec15085c0800b024416980050516044415e822d026606bc2898501014e05dc1c681d309c2036c12b843307de10b41e6819303221dec2ff8157024a00a418f84110219074e1c681a501a2142c163862703a614220d7c111000a024409981af02ab029c3a18177071a126c02583ef07e6102c21586f308a210d40ab8155063e0d7c13d82bd074e06441bc8400835f044400280910b3604ce09984e7035e132a0e9c1d3093d06be0bb82bd02b2049406f81af09ad037e0bb8385057a04a430082b101be018c1f441af8516069406882c709da123c277413385a60af4116806904f604cc1b181ed014e1d0c0bb849b035e075611d83ef07f21bcc24c86d301f606f41bc81d501c907b626582bd00d2112c14581e98a4606940688595058e123c2c94091806a172c0888005099600d427b828b006a0af411680910a66069406882c70b7616740c5c5cd0b810016088818b000a06ce2e386c308c2102c27a87430b35001600284ca83630e14053817708fd06be1c281ae800b0e140d884f30d86117c230842b08161bac07d84e706520014053872083630e1418d8599035f1d0c0bb83ef07f205640cfc6f309320fec1d4418b806a044426585cb09ee0c6c2e441158af2123c2bd404985260274024832f022904ce224823c8223044426640ed8abe04940bc80a301da183a088c1bb006a0314088806f06ce03cc0c5824d04f210d424f8133070a04a41d284cb0a4e0ce4238852b0d821462099c36701e609ec27b828d0a66028c2ff84cb0b7604ae1fc849903c904460dd8151057a063c088808b01aa04cc0948601090a0a6c2658363024a053c21181ed083a11bc09586848267132c08880d5051a031415e82350a52123c295821d02660a8c10c8527033e0992088c2bd035e05e414d856b0062044427141af818a12b20c7c035099d024605182d5006a0af4116806904f618642b5807f01620d841b1836507de0fcc1fa83f907da114423e84990122023c07c81bd031e053400c81990ac2122c2d981af036206cc12f8357060a0bda0ddc0350375077e03e8612838b07143b884f6838b0a5c2b58510837706341e441b78156060c2f440f7881603da0a2c1490a3101ee11a807b031a035c26b80690cea052c28e4035876a0edc01a40f78dd60b42076c2fd00be01f437f4035806a132a052c0cb0c2a021c14986ff013a017c07684810e1a12da01ac3b3028a02941be818d057a132413b82e508be11842358465012a102c227843b08fa064c0b981b701461d240ba80b300be018c03681df006a0ec4198833f023609dc15e81bb0af6082c07b83570aee0c2401081c483bf0c0c26141b7818e12b20d3c17502b30e240538193086618dc21a403b807600f20a2c0a502b20ecc06382bd036e05140f480a30376069c13b82e50236117c23085730856102c3758316834f15fc1ad8598828b02941d98159036e0494149808b057a04bc0d380a3028a09dc17286fb08be11840a7866b0816)))) (q (q (ReplayFast.packedGroup 6 0x10d402f825307ce102c37586050ef603ec0ec85b680870e8c0c6801106ea1b4c07b849e80230dc41438010807f001400d84c90116131c1438043008a010c263846708c21bac222840b04fe022c1438041030606dc03e82730c2616042178361050a0b242bc80b5007e132a021c043098e0e8c1b88287031a060c0db82730702013c1e4406d80be057c38b404d86e204e41e440478806009a022c2cb06da0a12014c0670296009e376819104ba0934399401b831a009c00d83c3077e069406883b70b76031401481710c3e172c160859d0316132a014c027003600a406882c505b60a2c1b884868053006c00283b70b89006e0028029003617242e286ef00be011406582b70c360284058840b08c20b9413e845509a5011602286ef00be01b427b404586da0b2c143828500870e44055816902c1006e0148027031a0134041801b02e201142e480cb0c3e186c0508043026216142c6858707a61622022c0830109006e0148005004e013404184c7008e03c406085bb06e2031c27b828700da017c38b824705460a9c0cc801b0bd205cc02283448037010403e827103f2006c2e08561061a08a4101814d0126071a063c0c106e20a1c078830f0702008c01a84610816032402f80c6819301b43868502818f0684123403f807e0e02026c0270052001426385c901e216ec143804d017d01d6108807505cd02fe27b85cb0996119c108807588c2102c22286eb017d011e2e4802987660ed40c38027009200a41be80c70312011c03a84f3099612a406380c389da00bc2534075850e032403a846704fe118420584450dd6132c05a80c30b0102d617a80a480eb0df405a83b10996171c198857f0b7a1664102838900e903262db857900e2164a060c087019618b2014c0c706e200a427984cb01e213b4143821105ce118420584450dd6027427a402986fa011c06084cb0192119c235843b08c21bac222840b04fe01041b8828701e202942cd877b0e1a0654018805f0abe091c1c086db020200a2064c0f108ce118420583710b26125438640c18b6e132c2e38371050e03c41be8329018210d40ca85990b7a1574053820505421b6c197822b0cbd030620584450dd6027409e82050ba902fe0f28361013b0ca404e839a817b03f417340a584220ca4103809d85721cd40cc8478809705342ae402984560152013c027000a00a41de83b50096131a048c10b0c660902025c083031a074402580cb0c4613040b881308097012c042c5c909ee16740388582809718141b8805f0482172415b804b056e140c28685070e1a1b4437e401b89ee16cc2e08561003606e2041c04103060472014c0050052013406384c70ace032c377805f0c3602842e482b70162102c23082e500f709f4269404d831a031c1e44029800a00a402683b3098e1bbc2b3805f00f6144428185150a0e0adc154870c80f7017c2e4806d856e012e23384610816012a026c2cd05ba02ac1c884c704660db43ca828703c21d741424035856e119c172827d0a0d00a601a84f7005200d400284c70b920adc23384610816012c02f80670c0a160a025c70d0b39012600284c68077090418a40358312010408e4029831a061c1e4401f823615ca003c02104520322002c0050786063c002801f006a12b40bc80a3077a0d0c15e8029009209dc36186fb03e6117c23084630cd602fc205843f0ed61d24059807d010a020c02f806d004a18e43aa8259000e157c00c85b107c603fc01d4049877a171a014c17901460b4c15e822d02520e141b2829b013e127c251840b0dd60f341ff80b108ea00a418c80bd00da018c0ec832b086e073c23b4035800a0ef40028049009600d402683c30366044c279404d857a01a422540358096012401a84f705de1672025c01f09ae012400f8531006a14cc0028343021e0f0c0254049800a0ef401a8005003e012415e80910d86118403d86eb013614c423a8321009901ee16f807b0137044c04084f4812300d4002801f0092001400f83c3012214bc08b84f2812305e429740498786012203cc55d029215fa035c1770b31007e00283c3003e1324361846108160af404380cb0082030439886fe803f00141e18005077a00d4002801f00d60d0c03c809103661b0c23086eb057a0bc41b180fb070a102c22f827705a608b427380a702ee1df41e681bd0dea07640724091806a001400f806b00f206cc15e86c308c2113c07c819908161d0c03486eb01f602b40ee8031064208942c94079806a001400f806b00f2143c0aa85de80f313cc1a1804b80960d8c13d82d3057a08b42cc80a702ee1d0c0ea849a80d7040c27b401f800a00d4015807900d613d405585c70b02007c0a5860b08e501ae03584f3025a138a035c079070a0af4034827b00d615fc16c84610816113c37580ad01f203ec018819903ba0c84112857880f3172c03c84e5025a144203cc27b01e6160a027c35d023d01160a68560807f0d74091402b83060c0200fc14b00d2101c0c8825d052100162658005077e03d4002802b007e00d402780450d861184205801f0b3a029c2ff8582803f022c00f811b0121013e02282bd0b32172400f80db0afe0fbc037870c808b08d40658078807f001407a812f0056022c01a803f009e0114048c6c308c2102c22f866b04ee0af405181790aca02fc05981f30df61dac0128125010a) (q (ReplayFast.packedGroup 6 0x1212005c21d044e088c0054011803612b2005c5270a560dec294400580060efc001801b000a002c29683b70ac6028c2e184cb0b8a0b0c24280ed0162049402f84050ab5002e001800500160edc2b180a30b86132c27885c50e8a12140ae83fd06921bac07d400b80360014296400380060ef400d8003000a002c2638011095a1bbc02f802302f20102011c2b707661bbc02f84cb0b061d24205843508c211c417380eb0ac2082c010c5b30d821702008c3b30dde017c29782970b92004401080cd00f1008605182f3080d00462e4829700be13cc023814b0afd002e26483b3098e063412280d7095a002c1b982450949002e0b9826102d20e5a003c29306e201cc3118289012e026401f4003800e0084001801b001600440118179004e0adc08982390b0206440a4855e804f008c03c86010b8d008600183b5099d001e00d800b0092000c00883b50a5e00a40118531056e0a1c013851902e6013c00380210a4e09f417284610dd61d3c3a34029803614ca010c02100a1009e15b851d070a05141594007870a0adc1378375000e149c13e82e508be1bcc18383a480470c3c0834011876a004403280428023063406b852f0a620adc28e84d704fe019c0a584670c26023422f846104b6006404a840b03c6116c056852b053a014a005c04906e2006c00183b5000a00440398623051203c40cc8023004e051c00580290b961cfc0b3859a8053028c08985b30b7609f410682d908be118420584450dd602cc15c81d902ce04142ce400b8a62022c299800b02ce148a013c021061a1d5c0034023876a188c29780f10686171c14b80a305aa17242db8385013e0a6c24f84a30dd60ffc07d876b03b20952008c0490036000c1da8027095a06340148011008a0dc414381130ac213dc0a6837304c605cc03682608023008c0084029808a028c15b8371050e044c01a8461081602c427b805f06e61c5c0b9815f04c1009e00d804900060ed4297802900760a5c05182f3004d00ee02584f2805306340088375004f171c2e484f3070a1822001c18d0792132c1be8005003601240018027099200a415b807d007616042af814908e202a421d859b08d6146c173833f041616fa01dc2b7050e01ac01d81c1097e12d423884350872102c388874905ce017c105810b0b6900ee15b808b009a076c02c814908e202a401d8590809b0df415b851b067e0134040846b087611c425a408185ce03ac10585ac809b0df428d833f066215dc2a8857b04260c2c026407d819a009a02cc2af0ae601642bb4029831a00a41e44075842a149a035c2b700e900a626580290a6100ee37b80ea805303341be802906fe038c2554029850e00a41c0803b095d0196032806b0136145a035c08100fe184c2c64065822613dc089807f0c26160a021c4f300fe010c2f8858b00c305e41e840438afe0a5c23d40278006006c26484ad004e1292014c2b700c1009e03f8613097d005e0a5828107d5000e024801b031a132400183c906e2177431182b706fa009c03e80290146005c02182d7017619ac22f82e7099608442dc401780520a24143837106fa0e0418485dd0c460adc0218751002e132c09281a70b260ca410880bd06b1018610882e708c2102c22286eb013900a629884cb06e2188c2ee80430a4600bc29440038992012400d8003095a00a4022c4f50102172a014c11309ee044c15b828708ce118405f840b062216ea001c01b09920124002800300520df41b88287008a0b5c1b984f4808b011426580610482030a030c4e709d605d402cc27501d5011605182b704fe01fc233837301de1c14230817302ea132c20584450dd60ec419f80a50e9202cc2ca806500c210da014c4a506e20a1c233846108161d2402f80430e2d000e001853109ae0dc4143827f08ce118420584450dd600a405284ca8053119c230840b056e148c303852880070df428d833f06620614143800306e20e4c1c08309008a132c01484dd09aa082c026c24b06a900a615b828708ce1184205802902c50116143837d06e20e0428d833f0466180c0218713011206b40744043854e0a940c2816280831d24121840b049e087a013c28706e201cc0138288807f04041c040278c46199a00dc01b004e0f0c1d181a500821e02013c01b000a131c013803f00861bbc02f804d008a130a026c04d06da13cc30a80cb027e04dc2bf404d8dde017c01f824509e6139c022c177056e0e34213870c808700fc02180450c2a013415b80590b3604fc17440598016130a026c18d02e2032c098857e808b13d4279803f0016139a021c4c7007e030427984e709ea002e1c282b702ee09d4213862b0016127a01fc6210949009e002801b007e131c013804308ce118420582b70dde017c38684c28087009c021846708c2102c15b804d00ce052c058870f01420112026c57303f61602022c173016e077c2f44043898e0a1c01382b708ce118420583710052117c379827f031a010c022840d09850116233846b08761184375840b08be10ac0ca855f0362154a021c3a3009a00442f4837502e60e9c37a838d0b3500a615380a100b1009e263802700521bbc3ca805f050e0db403580470096166408c838d0b6e1d441608381046e1c32013c027005301ac2cc857f071a00a2013c4c70b8e01ac16982c3070a166405380430096064401386ed0866) (ReplayFast.packedGroup 6 0x6600882eb09b500161dc83c5000900562b9801509cd0016002859d00220014259800f0002024400c805f08860d8403d8268803301ec0264005803200140138741070a034c1558001050e0adc2c8827d008e0d8438c805f09960d4417040058032009c00c801f01461d042b980150009007e00083710091006600884ac802b1234233400f8e82172a002c74109cd000600784c70236000413584c7001e0014361846100a6138a009c0110a39003e1e08005098e00440e6400d802214c2002c001001a0ab40254001878a0ee40008005001e007c263400f800a000426382770022147c29f8777078214f2002c001098e00143a080210b050016263801100421472000c4c70002003c1e0800d0b3a008c05186c308be1bcc335859b000a0362007c3c1001e131c361846108161bac01f85ca801f000426386c308be1bcc007801308c2102c375874100220adc021853080271d04263801109620adc13b82e30e8200443c8821300ea14a2007c4cb0e820034008852b0c4a00160b9879680030f0426382770022000400986c308be1184231866b089e0fb4007853d0a02094403f80b9000a107c04780370062006402a821704360a62007c4c70022000400986c308c60fb4230844f0816117c3358277045a0adc167800f0a7e140c051807f017201a400280af011e00dc39a803100320f9c02a81d7042e174a007c4c70002004c361846307da1184227845f0cd607bc13b822d056e0b3c1c284e700d2001401180a30172107c1f38015004a003c0eb80348047004429140138022008c36184610816004c00887410ae21382011c6c308c2102c375803e8003131c0088023005a0004017853d004e1792017c0110d8611842058277045a00bc29f8503014601a439a85ea805f09dc116801100120e1429d80a30bd500b600886c308c2113c13b82cf007a13f42ed85390bb2175c034800501460e14108846903ae0112011c4c704ee08b400880a7005e000436185eb08c20e341c4840b0027153c20c85168003131c0088013000213ec3b8853680031b0c230840b0dd600fc00085ec8027131c00882b70082008c009804e804700443618461089e102c22f866b000614fc28180a306e602e400280af001e173c1ec843102f9004e00886c308c2113c205845f0cd604bc01184ff0a7601a40ce8005014602e403f87a306c6003c21b85cf00ba004c1ee4023870a1b0c23086eb0816117c37982b70672082c0fa84a10e4600b414e81cb06f20ddc0fe840f0022136401c844107be008c3d18127001e00ca027c53d00a21402020c011056e1b0c230840b0dd600fc000854f00a2145a000c6c308c2113c205845f0de6029c00882b70e820e34270854d0942067400280af067207d40e582ff074a00041bc8377088100fe00682b7009d00f613b80110d86117c23084630cd6113c1f6802f09fa14e403480050172107c0128015001e00d6019863b007900be361845f002200bc02c84dd01b61432017c54701b617ba011c063073d004601185e1002100ae1338034804301bc0d140178082092402d40118c5200440418003005e005c038858e802300ac01f8003004201842c7800d06de0ecc00886ef056e119c1f884608023029c2338461089e102c22f82b7059e000c2638011045a02bc002838d07ce00c40cc81d703d61682010c03f000601842c7846708c21bac01f800d056e00841c4826d03cd018601f8016809f1df41c4826c8097003403b4049801a0502000c025000100fe0c080cf007d010e00680a705e211d41b08321028500fe0cb800d82de0032013c7410b350036001800d00c216a2006c0430006059c01383c50b1e000c02480610b56000c00680610095003601f8061010e032c30e80070dfe0034027403f8006012403380610a0a00fc032854080cf000c030804b007f000c01f8061009216aa01fc00300c20e2415a82cf004e04bc274827f04d20b641b0845f08c21bcc375847505f601640f3804d0b4a017c14386050e2e1684151832503b200fc129822f074a0dac19884830462115c19d85a280cb09fc16c845f0cd61c2c2d54061878a009a02cc27700b1010e0b6804280b301a4026405388161062028c0a30f1e118420587370e92017c30284c6804f05b4013404f80be01362f382d880971d042924027804e0f24024c00307721312006c2770019011e15a86ca808b08b415d83cc8087000c01385a680830afc150403f8712029c1f3403b8332111437582b8806b0ca415f8474805f000c2ba40298992009e1e3802380061312010c0030b51006e0bf816502b5005e00184e88023000c2d5400b805e132a002c2bd01f1000e00183c30006001400d80110016132c00b83bf0999005e1db82c3058a07fc14680170042133c16180a302521804011813a804304542c1400b8996002c1df853080170edc29980d50016037200bc0d501cd004600180050022009c1df84cb076e005c1a085cb0b02018427a40178146005c01083610252160c27b85bb0256116a010c28301c2017c0cc8020802f005c1b08129099d005e16180a30506090402f80b10046160c27b80170b65009e2658005000600441df83b7004d008605182c301620fd420583f90046111c21a849909ee16ec0ca83290ac20ae4102820f0041009e26683710506017c05182c30162133c011c17901da))) (q (ReplayFast.packedGroup 2 0x164c00584ca801f008c0518014801b017c01d8246801708440154007800e003c0068007878a00140038741001616ea003c005078a001c00980710996006406980a7002200842a2801700b6152413e80570a85008600885290012016c295827d00ae149a003c00106e2008400c80d3000d008613f84950099) (q (ReplayFast.packedGroup 1 0x4415b800b0a6e14fc29d8385065200241cd853901a6125c388805705c214d2005c00b0ba6178c10883290ad2118420586eb0e9200741b0800c8017) (ReplayFast.packedGroup 0 0xc26283c1003600a41dc80070b360014003801f001e000414383c50002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13496 : (runProg 5 (evenMask 217) (s13496,get4 s13496 0) p13496).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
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
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  intro h8 h16 h22 h27 h30 h64 h78 h81 h87 h88 h91 h92 h124 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u17 := (R u81 Z830 81)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u113 (R u81 Z2510 81) 113)
  have u115 := (R u113 (R u81 Z2514 81) 113)
  have u117 := (R u113 (R u81 Z2517 81) 113)
  have u97 := (R u113 (R u81 Z2520 81) 113)
  have u60 := (R u124 Z3052 124)
  have u33 := (R (R u81 (R Z3927 u27 27) 81) u91 91)
  have u72 := (R (R u81 (R (R Z4002 u8 8) u27 27) 81) u91 91)
  have u14 := (R (R u81 (R (R Z4142 u27 27) u78 78) 81) u91 91)
  have u86 := (R (R u81 (R (R Z4322 u22 22) u27 27) 81) u91 91)
  have u82 := (R u113 (R u81 (R u65 Z866 65) 81) 113)
  have u83 := (R u113 (R u81 (R u65 Z872 65) 81) 113)
  have u85 := (R u113 (R u81 (R u65 Z875 65) 81) 113)
  have u89 := (R u113 (R u81 (R u65 Z876 65) 81) 113)
  have good : Claims4 f s13496 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z2049,Z3467,Z6036⟩,⟨(R u43 Z521 43),(R u43 Z2251 43),Z3831,(R (R (R Z7298 u16 16) u30 30) u82 82)⟩,⟨Z1008,(R u49 Z2531 49),Z5010,Z1008⟩,⟨(R u87 Z1606 87),(R u124 (R Z3102 u92 92) 124),(R (R Z5596 u27 27) u91 91),(R u87 Z1606 87)⟩⟩,⟨⟨(R u72 Z185 72),(R u72 Z2088 72),Z3560,(R (R Z6300 u82 82) u85 85)⟩,⟨Z618,(R u45 Z2312 45),Z3884,(R (R (R Z7424 u82 82) u88 88) u92 92)⟩,⟨(R (R u87 (R (R Z1197 u83 83) u85 85) 87) u88 88),Z2734,Z5242,(R (R u87 (R (R Z1197 u83 83) u85 85) 87) u88 88)⟩,⟨(R (R (R Z1780 u66 66) u97 97) u114 114),Z3209,(R (R Z5664 u27 27) u91 91),(R (R (R Z1780 u66 66) u97 97) u114 114)⟩⟩,⟨⟨(R u87 (R u72 Z334 72) 87),Z2202,Z3661,(R Z6428 u85 85)⟩,⟨Z772,(R u45 (R u14 Z2338 14) 45),(R u81 Z4466 81),Z772⟩,⟨(R (R (R Z1355 u82 82) u89 89) u92 92),(R (R Z2834 u115 115) u117 117),Z5276,(R (R (R Z1355 u82 82) u89 89) u92 92)⟩,⟨Z1879,(R u128 (R u124 Z3303 124) 128),(R (R Z5692 u27 27) u91 91),Z1879⟩⟩,⟨⟨(R u14 Z460 14),(R u107 Z2227 107),Z3759,Z6676⟩,⟨(R (R Z960 u17 17) u27 27),(R Z2456 u64 64),Z4935,(R (R Z960 u17 17) u27 27)⟩,⟨(R (R Z1517 u85 85) u89 89),Z2946,(R (R Z5362 u27 27) u91 91),(R (R Z1517 u85 85) u89 89)⟩,⟨Z1975,Z3382,Z5746,Z1975⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z2055,Z3498,Z6076⟩,⟨(R (R (R Z559 u67 67) u73 73) u91 91),(R u107 Z2272 107),Z3861,(R (R (R Z7334 u16 16) u30 30) u88 88)⟩,⟨(R (R (R Z1063 u17 17) u22 22) u23 23),Z2628,Z5034,(R (R (R Z1063 u17 17) u22 22) u23 23)⟩,⟨(R u87 Z1618 87),(R u45 Z3115 45),Z5637,(R u87 Z1618 87)⟩⟩,⟨⟨(R u1 Z201 1),(R u72 Z2094 72),Z3586,(R (R Z6316 u30 30) u82 82)⟩,⟨(R u45 Z634 45),(R u109 Z2325 109),(R u81 Z4114 81),(R (R Z7507 u83 83) u88 88)⟩,⟨(R (R (R Z1224 u8 8) u22 22) u23 23),Z2748,(R (R Z5250 u27 27) u91 91),(R (R (R Z1224 u8 8) u22 22) u23 23)⟩,⟨(R u43 Z1801 43),(R Z3235 u64 64),(R (R Z5670 u27 27) u91 91),(R u43 Z1801 43)⟩⟩,⟨⟨(R u72 Z380 72),(R u43 Z2210 43),Z3680,(R Z6466 u88 88)⟩,⟨Z776,(R u109 Z2360 109),(R (R u81 (R Z4494 u27 27) 81) u91 91),Z776⟩,⟨Z1424,Z2844,Z5297,Z1424⟩,⟨(R u45 Z1892 45),(R u128 Z3314 128),(R (R Z5701 u27 27) u91 91),(R u45 Z1892 45)⟩⟩,⟨⟨(R u14 Z472 14),(R u107 Z2235 107),Z3763,(R (R Z6781 u82 82) u88 88)⟩,⟨Z993,(R (R Z2460 u16 16) u64 64),(R (R Z4992 u27 27) u91 91),Z993⟩,⟨Z1552,(R Z2968 u60 60),Z5380,Z1552⟩,⟨Z1992,Z3418,Z5782,Z1992⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z2063,Z3521,(R Z6124 u88 88)⟩,⟨(R Z588 u16 16),(R u107 Z2277 107),Z3874,(R (R (R Z7353 u16 16) u30 30) u92 92)⟩,⟨(R (R u86 (R (R Z1142 u82 82) u85 85) 86) u88 88),Z2673,Z5050,(R (R u86 (R (R Z1142 u82 82) u85 85) 86) u88 88)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R u109 Z3141 109),(R (R Z5654 u27 27) u91 91),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩⟩,⟨⟨Z247,(R u45 (R u43 Z2115 43) 45),Z3606,(R Z6340 u82 82)⟩,⟨(R (R (R u14 Z694 14) u16 16) u30 30),(R u45 Z2330 45),(R u81 Z4238 81),(R (R Z7652 u30 30) u88 88)⟩,⟨Z1309,Z2787,(R (R Z5256 u27 27) u91 91),Z1309⟩,⟨Z1850,Z3263,(R (R Z5678 u27 27) u91 91),Z1850⟩⟩,⟨⟨(R u72 Z397 72),(R u43 Z2216 43),Z3710,(R Z6484 u88 88)⟩,⟨(R u72 Z812 72),(R u45 (R u43 Z2393 43) 45),(R u81 Z4550 81),(R u72 Z812 72)⟩,⟨Z1466,Z2859,(R (R Z5340 u27 27) u91 91),Z1466⟩,⟨(R u109 Z1918 109),Z3325,Z5730,(R u109 Z1918 109)⟩⟩,⟨⟨Z483,(R u107 Z2239 107),Z3771,(R Z6824 u88 88)⟩,⟨Z998,(R u49 Z2491 49),(R (R Z4996 u27 27) u91 91),Z998⟩,⟨(R Z1568 u78 78),(R u124 Z2988 124),Z5385,(R Z1568 u78 78)⟩,⟨Z2017,Z3452,Z5868,Z2017⟩⟩⟩,⟨⟨⟨Z141,Z2080,Z3546,Z6220⟩,⟨(R Z614 u92 92),(R u45 Z2301 45),Z3879,(R Z7377 u16 16)⟩,⟨(R (R u86 (R Z1147 u82 82) 86) u88 88),(R u49 Z2687 49),(R (R Z5196 u27 27) u91 91),(R (R u86 (R Z1147 u82 82) 86) u88 88)⟩,⟨Z1731,(R (R Z3181 u30 30) u64 64),(R (R Z5658 u27 27) u91 91),Z1731⟩⟩,⟨⟨Z318,Z2176,Z3618,(R Z6372 u83 83)⟩,⟨(R Z746 u16 16),(R u45 Z2334 45),(R u81 Z4278 81),(R Z7770 u30 30)⟩,⟨Z1317,Z2795,Z5261,Z1317⟩,⟨Z1859,(R u128 (R u124 Z3297 124) 128),(R (R Z5685 u27 27) u91 91),Z1859⟩⟩,⟨⟨(R (R u72 Z405 72) u88 88),(R u43 Z2222 43),Z3735,(R Z6584 u30 30)⟩,⟨(R (R Z904 u17 17) u22 22),(R u109 (R u107 Z2419 107) 109),Z4926,(R (R Z904 u17 17) u22 22)⟩,⟨(R Z1491 u30 30),(R Z2866 u64 64),(R (R Z5356 u27 27) u91 91),(R Z1491 u30 30)⟩,⟨Z1953,Z3372,Z5736,Z1953⟩⟩,⟨⟨(R (R (R Z510 u66 66) u73 73) u78 78),(R u43 Z2244 43),Z3823,(R (R Z7239 u30 30) u89 89)⟩,⟨Z1002,(R u49 Z2526 49),Z5003,Z1002⟩,⟨Z1582,(R u43 Z3016 43),(R (R Z5590 u27 27) u91 91),Z1582⟩,⟨Z2044,Z3458,(R Z5984 u88 88),Z2044⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z2051,Z3488,(R Z6044 u82 82)⟩,⟨(R u43 Z525 43),(R u107 Z2269 107),Z3842,(R (R Z7302 u16 16) u82 82)⟩,⟨(R (R (R (R Z1036 u82 82) u83 83) u88 88) u92 92),(R u49 Z2532 49),Z5011,(R (R (R (R Z1036 u82 82) u83 83) u88 88) u92 92)⟩,⟨(R u87 Z1612 87),Z3105,(R (R Z5597 u27 27) u91 91),(R u87 Z1612 87)⟩⟩,⟨⟨(R u72 Z186 72),(R u72 Z2090 72),Z3581,(R (R Z6304 u82 82) u88 88)⟩,⟨(R u45 (R u14 Z622 14) 45),(R u109 Z2315 109),Z3885,(R (R Z7429 u82 82) u88 88)⟩,⟨(R (R u87 (R Z1199 u83 83) 87) u88 88),Z2736,(R (R Z5247 u27 27) u91 91),(R (R u87 (R Z1199 u83 83) 87) u88 88)⟩,⟨(R (R (R Z1781 u66 66) u97 97) u114 114),Z3211,(R (R Z5665 u27 27) u91 91),(R (R (R Z1781 u66 66) u97 97) u114 114)⟩⟩,⟨⟨(R u72 Z335 72),Z2203,Z3671,(R (R Z6452 u88 88) u89 89)⟩,⟨Z773,(R u45 (R u14 Z2339 14) 45),(R (R u81 (R Z4470 u27 27) 81) u91 91),Z773⟩,⟨(R (R Z1356 u89 89) u92 92),Z2840,Z5284,(R (R Z1356 u89 89) u92 92)⟩,⟨Z1884,(R u128 (R u124 Z3307 124) 128),(R (R Z5696 u27 27) u91 91),Z1884⟩⟩,⟨⟨(R u14 Z466 14),(R u107 Z2228 107),Z3760,Z6684⟩,⟨Z990,(R Z2457 u16 16),(R (R Z4979 u27 27) u91 91),Z990⟩,⟨(R (R Z1518 u85 85) u89 89),Z2952,Z5363,(R (R Z1518 u85 85) u89 89)⟩,⟨Z1986,Z3385,Z5749,Z1986⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z2057,Z3500,Z6084⟩,⟨Z565,(R u124 (R u107 Z2274 107) 124),Z3866,(R (R Z7338 u16 16) u88 88)⟩,⟨(R (R (R Z1064 u17 17) u22 22) u23 23),Z2647,Z5040,(R (R (R Z1064 u17 17) u22 22) u23 23)⟩,⟨(R Z1621 u91 91),(R u45 Z3117 45),Z5645,(R Z1621 u91 91)⟩⟩,⟨⟨(R u1 Z206 1),Z2096,Z3589,(R Z6320 u82 82)⟩,⟨(R u109 Z660 109),(R u109 Z2326 109),(R u81 Z4190 81),(R (R Z7526 u83 83) u92 92)⟩,⟨(R (R Z1276 u17 17) u27 27),(R Z2757 u22 22),(R (R Z5251 u27 27) u91 91),(R (R Z1276 u17 17) u27 27)⟩,⟨(R u107 Z1815 107),(R Z3236 u64 64),(R (R Z5671 u27 27) u91 91),(R u107 Z1815 107)⟩⟩,⟨⟨(R u72 Z390 72),(R u43 Z2212 43),Z3682,(R Z6468 u88 88)⟩,⟨(R u72 Z808 72),(R u109 Z2361 109),(R (R u81 (R Z4498 u27 27) 81) u91 91),(R u72 Z808 72)⟩,⟨Z1425,Z2847,Z5305,Z1425⟩,⟨(R u45 Z1904 45),Z3318,(R (R Z5707 u27 27) u91 91),(R u45 Z1904 45)⟩⟩,⟨⟨Z475,(R u107 Z2236 107),Z3764,(R Z6788 u82 82)⟩,⟨Z994,(R u128 Z2481 128),(R (R Z4993 u27 27) u91 91),Z994⟩,⟨(R u86 Z1554 86),(R Z2970 u60 60),Z5381,(R u86 Z1554 86)⟩,⟨Z1994,Z3433,Z5830,Z1994⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2066,Z3524,Z6148⟩,⟨(R Z590 u16 16),(R u124 (R u107 Z2278 107) 124),Z3875,(R (R Z7357 u16 16) u92 92)⟩,⟨(R (R u86 (R (R Z1143 u82 82) u85 85) 86) u88 88),(R u124 Z2674 124),Z5052,(R (R u86 (R (R Z1143 u82 82) u85 85) 86) u88 88)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R u109 Z3147 109),(R (R Z5655 u27 27) u91 91),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),(R u109 (R u107 Z2129 107) 109),Z3614,(R Z6344 u82 82)⟩,⟨(R (R (R u14 Z695 14) u16 16) u30 30),(R u45 Z2331 45),(R u81 Z4250 81),(R (R Z7658 u30 30) u88 88)⟩,⟨Z1310,Z2789,(R (R Z5257 u27 27) u91 91),Z1310⟩,⟨Z1853,(R u128 (R u124 Z3291 124) 128),(R (R Z5679 u27 27) u91 91),Z1853⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),(R u43 Z2217 43),Z3713,(R Z6488 u88 88)⟩,⟨(R u72 Z820 72),(R u45 (R u43 Z2394 43) 45),(R u81 Z4618 81),(R u72 Z820 72)⟩,⟨Z1477,(R Z2861 u64 64),(R (R Z5352 u27 27) u91 91),Z1477⟩,⟨Z1943,Z3326,Z5731,Z1943⟩⟩,⟨⟨Z501,(R u107 Z2240 107),Z3773,(R (R Z7109 u30 30) u88 88)⟩,⟨Z999,(R u49 Z2495 49),(R (R Z4997 u27 27) u91 91),Z999⟩,⟨Z1572,Z2991,(R (R Z5587 u27 27) u91 91),Z1572⟩,⟨Z2018,Z3454,Z5956,Z2018⟩⟩⟩,⟨⟨⟨Z161,(R u72 Z2082 72),Z3550,(R (R Z6236 u16 16) u82 82)⟩,⟨(R Z615 u92 92),(R u45 Z2309 45),Z3880,(R (R (R Z7399 u82 82) u83 83) u88 88)⟩,⟨(R u87 Z1194 87),(R u49 Z2688 49),Z5198,(R u87 Z1194 87)⟩,⟨Z1742,(R (R Z3182 u30 30) u64 64),(R (R Z5661 u27 27) u91 91),Z1742⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z2177,Z3619,(R Z6380 u83 83)⟩,⟨(R Z747 u16 16),(R u45 Z2335 45),(R u81 Z4282 81),(R Z7771 u30 30)⟩,⟨Z1323,Z2804,Z5264,Z1323⟩,⟨Z1862,(R u128 Z3298 128),(R (R Z5686 u27 27) u91 91),Z1862⟩⟩,⟨⟨(R u1 Z414 1),(R u43 Z2223 43),Z3739,(R Z6592 u30 30)⟩,⟨(R (R Z905 u17 17) u22 22),(R u109 (R u107 Z2420 107) 109),Z4929,(R (R Z905 u17 17) u22 22)⟩,⟨(R (R Z1513 u85 85) u89 89),Z2867,(R (R Z5357 u27 27) u91 91),(R (R Z1513 u85 85) u89 89)⟩,⟨Z1956,Z3373,Z5737,Z1956⟩⟩,⟨⟨(R (R Z511 u66 66) u78 78),(R u43 Z2246 43),Z3826,(R (R Z7248 u30 30) u92 92)⟩,⟨Z1004,(R u49 Z2527 49),Z5004,Z1004⟩,⟨Z1588,(R (R Z3021 u27 27) u60 60),(R (R Z5591 u27 27) u91 91),Z1588⟩,⟨Z2046,Z3460,(R Z5996 u30 30),Z2046⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z2052,Z3489,(R Z6056 u88 88)⟩,⟨(R u43 Z530 43),(R u107 Z2270 107),Z3854,(R (R (R Z7321 u16 16) u85 85) u89 89)⟩,⟨(R (R (R (R Z1037 u82 82) u83 83) u88 88) u92 92),(R u49 Z2586 49),Z5020,(R (R (R (R Z1037 u82 82) u83 83) u88 88) u92 92)⟩,⟨(R u87 Z1613 87),(R u45 Z3108 45),Z5607,(R u87 Z1613 87)⟩⟩,⟨⟨(R u1 Z195 1),(R u72 Z2091 72),Z3582,(R (R Z6308 u82 82) u89 89)⟩,⟨(R u45 (R u14 Z627 14) 45),(R u109 Z2316 109),(R (R u81 (R Z4074 u27 27) 81) u91 91),(R (R Z7448 u82 82) u92 92)⟩,⟨Z1219,Z2742,(R (R Z5248 u27 27) u91 91),Z1219⟩,⟨(R (R (R Z1782 u66 66) u97 97) u114 114),(R Z3232 u64 64),(R (R Z5666 u27 27) u91 91),(R (R (R Z1782 u66 66) u97 97) u114 114)⟩⟩,⟨⟨(R u87 (R u72 Z336 72) 87),Z2204,Z3672,(R (R Z6460 u30 30) u88 88)⟩,⟨Z774,(R u109 Z2356 109),(R (R u81 (R Z4474 u27 27) 81) u91 91),Z774⟩,⟨(R (R (R Z1357 u82 82) u89 89) u92 92),Z2841,Z5291,(R (R (R Z1357 u82 82) u89 89) u92 92)⟩,⟨Z1887,(R u128 (R u124 Z3308 124) 128),(R (R Z5697 u27 27) u91 91),Z1887⟩⟩,⟨⟨(R u14 Z470 14),(R u107 Z2229 107),Z3761,Z6696⟩,⟨Z991,(R (R Z2458 u16 16) u64 64),Z4990,Z991⟩,⟨(R u86 Z1547 86),Z2963,Z5373,(R u86 Z1547 86)⟩,⟨Z1988,Z3388,Z5752,Z1988⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z2060,Z3517,Z6096⟩,⟨(R Z586 u16 16),(R u107 Z2275 107),Z3868,(R (R (R Z7343 u16 16) u89 89) u92 92)⟩,⟨(R (R (R Z1065 u17 17) u22 22) u23 23),(R u124 Z2671 124),Z5041,(R (R (R Z1065 u17 17) u22 22) u23 23)⟩,⟨Z1625,(R u45 Z3121 45),Z5652,Z1625⟩⟩,⟨⟨(R u1 Z207 1),(R u45 (R u43 Z2103 43) 45),Z3591,(R Z6328 u82 82)⟩,⟨(R (R (R u14 Z692 14) u16 16) u30 30),(R u109 Z2327 109),(R (R u81 (R Z4206 u27 27) 81) u91 91),(R (R (R Z7569 u30 30) u85 85) u88 88)⟩,⟨(R (R Z1278 u17 17) u27 27),(R u86 Z2780 86),(R (R Z5252 u27 27) u91 91),(R (R Z1278 u17 17) u27 27)⟩,⟨(R (R (R Z1833 u67 67) u97 97) u115 115),(R u128 Z3239 128),(R (R Z5673 u27 27) u91 91),(R (R (R Z1833 u67 67) u97 97) u115 115)⟩⟩,⟨⟨(R u72 Z392 72),(R u43 Z2213 43),Z3684,(R Z6472 u88 88)⟩,⟨Z810,(R u109 Z2363 109),(R (R u81 (R Z4506 u27 27) 81) u91 91),Z810⟩,⟨Z1430,Z2850,Z5308,Z1430⟩,⟨(R u45 Z1905 45),Z3321,Z5712,(R u45 Z1905 45)⟩⟩,⟨⟨(R u14 Z477 14),(R u107 Z2237 107),Z3765,(R (R Z6794 u83 83) u88 88)⟩,⟨Z995,Z2483,(R (R Z4994 u27 27) u91 91),Z995⟩,⟨(R u86 Z1556 86),(R u124 Z2984 124),Z5382,(R u86 Z1556 86)⟩,⟨Z1995,Z3434,Z5837,Z1995⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z2076,Z3525,(R Z6176 u82 82)⟩,⟨(R Z591 u16 16),(R u45 Z2299 45),Z3876,(R (R Z7360 u16 16) u92 92)⟩,⟨(R (R u86 (R (R Z1144 u82 82) u85 85) 86) u88 88),(R (R Z2677 u114 114) u115 115),Z5053,(R (R u86 (R (R Z1144 u82 82) u85 85) 86) u88 88)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z3158,(R (R Z5656 u27 27) u91 91),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩⟩,⟨⟨(R u86 (R u72 Z289 72) 86),Z2155,Z3615,(R (R Z6356 u83 83) u88 88)⟩,⟨(R (R (R u14 Z697 14) u16 16) u30 30),(R u45 Z2332 45),(R (R u81 (R Z4266 u27 27) 81) u91 91),(R (R Z7697 u30 30) u89 89)⟩,⟨Z1311,Z2792,Z5259,Z1311⟩,⟨Z1856,(R u128 (R u124 Z3295 124) 128),(R (R Z5680 u27 27) u91 91),Z1856⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R u43 Z2218 43),Z3716,(R (R Z6536 u30 30) u92 92)⟩,⟨(R u72 Z821 72),(R u45 (R u43 Z2395 43) 45),Z4921,(R u72 Z821 72)⟩,⟨(R Z1489 u30 30),(R Z2864 u64 64),(R (R Z5353 u27 27) u91 91),(R Z1489 u30 30)⟩,⟨Z1949,Z3328,Z5733,Z1949⟩⟩,⟨⟨(R (R (R Z506 u66 66) u73 73) u78 78),(R u107 Z2241 107),Z3774,(R (R Z7178 u16 16) u92 92)⟩,⟨Z1000,(R u49 Z2499 49),(R (R Z5000 u27 27) u91 91),Z1000⟩,⟨Z1575,Z2999,(R (R Z5588 u27 27) u91 91),Z1575⟩,⟨Z2020,Z3455,Z5964,Z2020⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(R u72 Z2084 72),Z3553,(R (R Z6248 u16 16) u88 88)⟩,⟨(R Z616 u92 92),(R u45 Z2310 45),Z3881,(R (R (R Z7401 u82 82) u83 83) u92 92)⟩,⟨(R (R u87 (R (R Z1195 u83 83) u85 85) 87) u88 88),(R u49 Z2694 49),(R (R Z5235 u27 27) u91 91),(R (R u87 (R (R Z1195 u83 83) u85 85) 87) u88 88)⟩,⟨Z1768,(R Z3183 u30 30),(R (R Z5662 u27 27) u91 91),Z1768⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z2178,Z3620,(R (R Z6404 u85 85) u88 88)⟩,⟨(R Z748 u16 16),(R u45 (R u14 Z2336 14) 45),(R u81 Z4294 81),(R Z7773 u30 30)⟩,⟨Z1352,(R u87 Z2823 87),Z5266,Z1352⟩,⟨Z1866,(R u128 (R u124 Z3301 124) 128),(R (R Z5688 u27 27) u91 91),Z1866⟩⟩,⟨⟨Z429,(R u43 Z2224 43),Z3756,Z6640⟩,⟨(R (R Z906 u17 17) u22 22),(R u109 (R u107 Z2421 107) 109),Z4930,(R (R Z906 u17 17) u22 22)⟩,⟨(R (R Z1514 u85 85) u89 89),(R u128 Z2871 128),(R (R Z5358 u27 27) u91 91),(R (R Z1514 u85 85) u89 89)⟩,⟨Z1962,Z3375,Z5741,Z1962⟩⟩,⟨⟨Z512,(R u43 Z2247 43),Z3829,(R (R (R Z7295 u16 16) u82 82) u88 88)⟩,⟨Z1005,(R u49 Z2529 49),Z5005,Z1005⟩,⟨(R (R Z1594 u23 23) u27 27),(R u124 (R u107 Z3031 107) 124),(R (R Z5592 u27 27) u91 91),(R (R Z1594 u23 23) u27 27)⟩,⟨Z2047,Z3462,Z6016,Z2047⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z2054,Z3495,(R Z6068 u30 30)⟩,⟨(R u107 Z545 107),(R u124 (R u107 Z2271 107) 124),Z3855,(R (R (R Z7333 u16 16) u88 88) u92 92)⟩,⟨(R (R (R Z1041 u82 82) u88 88) u92 92),(R u49 Z2588 49),Z5028,(R (R (R Z1041 u82 82) u88 88) u92 92)⟩,⟨Z1614,(R u45 Z3113 45),Z5631,Z1614⟩⟩,⟨⟨(R u1 Z200 1),(R u72 Z2093 72),Z3583,(R (R Z6312 u82 82) u92 92)⟩,⟨(R u45 (R u14 Z628 14) 45),(R u109 Z2317 109),(R u81 Z4078 81),(R (R (R Z7502 u83 83) u88 88) u92 92)⟩,⟨(R (R (R Z1222 u8 8) u22 22) u23 23),Z2745,(R (R Z5249 u27 27) u91 91),(R (R (R Z1222 u8 8) u22 22) u23 23)⟩,⟨(R u43 Z1789 43),(R Z3234 u64 64),(R (R Z5667 u27 27) u91 91),(R u43 Z1789 43)⟩⟩,⟨⟨(R u87 Z346 87),Z2205,Z3675,(R Z6464 u88 88)⟩,⟨Z775,(R u109 Z2357 109),(R (R u81 (R Z4490 u27 27) 81) u91 91),Z775⟩,⟨(R (R Z1359 u82 82) u92 92),Z2843,Z5296,(R (R Z1359 u82 82) u92 92)⟩,⟨Z1888,(R u128 (R u124 Z3309 124) 128),(R (R Z5700 u27 27) u91 91),Z1888⟩⟩,⟨⟨(R u14 Z471 14),(R u107 Z2230 107),Z3762,(R (R Z6779 u82 82) u83 83)⟩,⟨Z992,(R (R Z2459 u16 16) u64 64),(R (R Z4991 u27 27) u91 91),Z992⟩,⟨(R u86 Z1550 86),Z2965,Z5377,(R u86 Z1550 86)⟩,⟨Z1991,Z3403,Z5755,Z1991⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z2061,Z3519,(R Z6112 u82 82)⟩,⟨(R Z587 u16 16),(R u124 (R u107 Z2276 107) 124),Z3873,(R (R (R Z7344 u16 16) u30 30) u89 89)⟩,⟨(R u86 Z1141 86),(R u124 Z2672 124),Z5049,(R u86 Z1141 86)⟩,⟨Z1630,(R u109 Z3134 109),(R (R Z5653 u27 27) u91 91),Z1630⟩⟩,⟨⟨(R u1 Z213 1),(R u45 (R u43 Z2114 43) 45),Z3595,(R Z6332 u82 82)⟩,⟨(R (R u14 Z693 14) u16 16),(R u109 Z2328 109),(R u81 Z4222 81),(R (R Z7647 u88 88) u92 92)⟩,⟨Z1307,(R (R Z2781 u114 114) u117 117),(R (R Z5253 u27 27) u91 91),Z1307⟩,⟨Z1841,(R u128 Z3241 128),(R (R Z5675 u27 27) u91 91),Z1841⟩⟩,⟨⟨(R u72 Z394 72),(R u43 Z2214 43),Z3708,(R Z6480 u88 88)⟩,⟨(R u72 Z811 72),(R u45 (R u43 Z2383 43) 45),(R (R u81 (R Z4510 u27 27) 81) u91 91),(R u72 Z811 72)⟩,⟨(R (R Z1437 u27 27) u60 60),Z2856,Z5312,(R (R Z1437 u27 27) u60 60)⟩,⟨(R Z1913 u33 33),Z3322,Z5723,(R Z1913 u33 33)⟩⟩,⟨⟨(R u14 Z478 14),(R u107 Z2238 107),Z3769,(R Z6801 u83 83)⟩,⟨Z996,(R u49 Z2490 49),(R (R Z4995 u27 27) u91 91),Z996⟩,⟨(R u86 Z1563 86),(R u124 Z2985 124),Z5383,(R u86 Z1563 86)⟩,⟨Z1996,Z3451,Z5852,Z1996⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u72 Z2079 72),Z3545,Z6216⟩,⟨(R Z612 u92 92),(R u45 Z2300 45),Z3878,(R (R Z7362 u16 16) u30 30)⟩,⟨(R (R u86 (R Z1145 u85 85) 86) u88 88),(R u49 Z2682 49),Z5056,(R (R u86 (R Z1145 u85 85) 86) u88 88)⟩,⟨(R (R Z1672 u88 88) u92 92),(R (R Z3180 u30 30) u64 64),(R (R Z5657 u27 27) u91 91),(R (R Z1672 u88 88) u92 92)⟩⟩,⟨⟨Z300,Z2175,Z3616,(R (R Z6368 u30 30) u83 83)⟩,⟨Z724,(R u45 (R u14 Z2333 14) 45),(R u81 Z4270 81),(R (R Z7733 u30 30) u92 92)⟩,⟨Z1316,Z2793,Z5260,Z1316⟩,⟨Z1858,(R u128 (R u124 Z3296 124) 128),(R (R Z5682 u27 27) u91 91),Z1858⟩⟩,⟨⟨(R (R u72 Z404 72) u88 88),(R u43 Z2221 43),Z3733,(R Z6576 u30 30)⟩,⟨(R Z826 u78 78),(R u109 (R u107 Z2409 107) 109),(R (R Z4925 u27 27) u91 91),(R Z826 u78 78)⟩,⟨(R Z1490 u30 30),(R Z2865 u64 64),(R (R Z5354 u27 27) u91 91),(R Z1490 u30 30)⟩,⟨Z1950,Z3357,Z5734,Z1950⟩⟩,⟨⟨(R (R (R Z507 u66 66) u73 73) u78 78),(R u43 Z2243 43),Z3810,(R (R Z7218 u30 30) u85 85)⟩,⟨Z1001,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z5001 u27 27) u91 91),Z1001⟩,⟨Z1576,(R u43 Z3011 43),(R (R Z5589 u27 27) u91 91),Z1576⟩,⟨Z2021,Z3456,(R Z5972 u82 82),Z2021⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),(R u72 Z2085 72),Z3557,(R (R Z6257 u16 16) u30 30)⟩,⟨(R Z617 u92 92),(R u45 Z2311 45),Z3882,(R (R Z7406 u82 82) u83 83)⟩,⟨(R (R u87 (R (R Z1196 u83 83) u85 85) 87) u88 88),(R u49 Z2700 49),Z5236,(R (R u87 (R (R Z1196 u83 83) u85 85) 87) u88 88)⟩,⟨(R (R Z1779 u66 66) u97 97),(R (R Z3184 u30 30) u64 64),(R (R Z5663 u27 27) u91 91),(R (R Z1779 u66 66) u97 97)⟩⟩,⟨⟨(R (R Z324 u8 8) u23 23),Z2201,Z3654,(R (R Z6416 u30 30) u85 85)⟩,⟨(R Z749 u16 16),(R u45 Z2337 45),(R (R u81 (R Z4422 u27 27) 81) u91 91),(R Z7774 u30 30)⟩,⟨(R (R (R Z1354 u82 82) u89 89) u92 92),(R u87 Z2833 87),Z5267,(R (R (R Z1354 u82 82) u89 89) u92 92)⟩,⟨Z1877,(R u128 (R u124 Z3302 124) 128),(R (R Z5691 u27 27) u91 91),Z1877⟩⟩,⟨⟨Z459,(R u43 Z2225 43),Z3758,Z6657⟩,⟨(R (R Z959 u17 17) u23 23),Z2435,Z4933,(R (R Z959 u17 17) u23 23)⟩,⟨(R Z1516 u85 85),(R u49 Z2902 49),(R (R Z5361 u27 27) u91 91),(R Z1516 u85 85)⟩,⟨Z1964,Z3378,Z5745,Z1964⟩⟩,⟨⟨(R u43 Z519 43),(R u43 Z2249 43),Z3830,(R (R (R Z7297 u16 16) u82 82) u92 92)⟩,⟨Z1007,(R u49 Z2530 49),Z5008,Z1007⟩,⟨(R u87 Z1600 87),(R u128 (R u124 Z3089 124) 128),(R (R Z5593 u27 27) u91 91),(R u87 Z1600 87)⟩,⟨Z2048,Z3465,Z6024,Z2048⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p13496 ok13496)
