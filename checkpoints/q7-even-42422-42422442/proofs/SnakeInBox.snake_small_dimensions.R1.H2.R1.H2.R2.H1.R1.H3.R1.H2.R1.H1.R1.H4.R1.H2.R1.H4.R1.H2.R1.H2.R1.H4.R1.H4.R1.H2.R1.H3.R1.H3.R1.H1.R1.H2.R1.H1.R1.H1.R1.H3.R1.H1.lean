import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s30763 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244331) (lf 9445777908613570691140) (lf 57349)) (node (lf 2080579601) (lf 1116976278524887064) (lf 2080579601) (lf 2080579601)) (node (lf 55530505183301) (lf 109962706288712) (lf 55530505183301) (lf 55530505183301)) (node (lf 7852564549) (lf 116011227922488) (lf 7852564549) (lf 7852564549))) (node (node (lf 79791760605869319544422404) (lf 3195235) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 31339370061833) (lf 819747494782369820) (lf 31339370061833) (lf 31339370061833)) (node (lf 12249052440094493458500) (lf 138551351017568) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 138554170441932) (lf 1044909887320358920) (lf 138554170441932) (lf 138554170441932))) (node (node (lf 96216999387275) (lf 116561319460892) (lf 96216999387275) (lf 96216999387275)) (node (lf 16308920467) (lf 112158642372636) (lf 16308920467) (lf 16308920467)) (node (lf 1728707) (lf 1098994316951322636) (lf 1728707) (lf 1728707)) (node (lf 134705544077493) (lf 6936714443421567451156) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 83418980840614172431630340) (lf 94567663894544) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11511308765289750364200) (lf 105563720253470) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 104576584825608356753915930) (lf 950352991003951142) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 115457138711701987074490430) (lf 1153012772662345766) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 1204363) (lf 3178809) (lf 1204363) (lf 1204363)) (node (lf 10773348927598900822020) (lf 6641584554839210524696) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1630279) (lf 116561118871636) (lf 1630279) (lf 1630279)) (node (lf 7986864231) (lf 1071972722408276028) (lf 7986864231) (lf 7986864231))) (node (node (lf 110512261243017) (lf 3449251) (lf 110512261243017) (lf 110512261243017)) (node (lf 1342130965958639626) (lf 113261241024540) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 14832738445) (lf 136347898544224) (lf 14832738445) (lf 14832738445)) (node (lf 131407076245678) (lf 9002947931467330224136) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 7600770206283894702214) (lf 954870333990141982) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 31339638464533) (lf 864783498035396638) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704470204565) (lf 1004417075643023374) (lf 134704470204565) (lf 134704470204565)) (node (lf 70926621122665) (lf 9445669795834234535956) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1237015) (lf 9297870661063897497616) (lf 1237015) (lf 1237015)) (node (lf 855787295240175770) (lf 9298113863140357341214) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1810525) (lf 1153037514224697382) (lf 1810525) (lf 1810525)) (node (lf 17249009856) (lf 1153019369732063280) (lf 17249009856) (lf 17249009856)))) (node (node (node (lf 11074084997) (lf 3342661) (lf 11074084997) (lf 11074084997)) (node (lf 88859811120682653817520134) (lf 864790094702608408) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729796874249) (lf 1116998272784728116) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500509225) (lf 1153049062921994344) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 11476787339) (lf 3506559) (lf 11476787339) (lf 11476787339)) (node (lf 12684992677) (lf 105565196288028) (lf 12684992677) (lf 12684992677)) (node (lf 8781650092566125265038) (lf 116007603994632) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577896691) (lf 7010501415318493364236) (lf 16577896691) (lf 16577896691))) (node (node (lf 26939175837705) (lf 107214464090164) (lf 26939175837705) (lf 26939175837705)) (node (lf 134702322458773) (lf 810743601041932318) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777815) (lf 950367283447365652) (lf 1777815) (lf 1777815)) (node (lf 1153058410315284696) (lf 1153011673150652452) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 3825410057) (lf 864791193677381648) (lf 3825410057) (lf 3825410057)) (node (lf 16980091061) (lf 927837192024866856) (lf 16980091061) (lf 16980091061)) (node (lf 778319) (lf 1098994318964588586) (lf 778319) (lf 778319)) (node (lf 3260685) (lf 1098976173398360114) (lf 3260685) (lf 3260685)))) (node (node (node (lf 11208302727) (lf 3473749) (lf 11208302727) (lf 11208302727)) (node (lf 26940786663461) (lf 1134990677303361560) (lf 26940786663461) (lf 26940786663461)) (node (lf 8560262138234951729288) (lf 100064014630966) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449960491) (lf 738665108900970504) (lf 7449960491) (lf 7449960491))) (node (node (lf 112711552835723) (lf 107212585041944) (lf 112711552835723) (lf 112711552835723)) (node (lf 1071952929991475342) (lf 112163071557660) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 6510223433) (lf 950350790235832332) (lf 6510223433) (lf 6510223433)) (node (lf 112434676543674628493180980) (lf 9445777877827245113356) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 114358941221000) (lf 1117009268907638868) (lf 114358941221000) (lf 114358941221000)) (node (lf 855784546461073558) (lf 9150395795362336374814) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8120967257) (lf 122606552809508) (lf 8120967257) (lf 8120967257)) (node (lf 68727329235005) (lf 9002866882067200196644) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1946329101) (lf 954842292282884112) (lf 1946329101) (lf 1946329101)) (node (lf 12819292319) (lf 900812290893873192) (lf 12819292319) (lf 12819292319)) (node (lf 106994141370981130044981282) (lf 134154579509296) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473695) (lf 1153049056546455608) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 155655) (lf 3178801) (lf 9445777915210640457808) (lf 155655)) (node (lf 6509797401) (lf 774706007527112728) (lf 6509797401) (lf 6509797401)) (node (lf 97926681115943859833552900) (lf 116559776055380) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443580645) (lf 122609505796152) (lf 16443580645) (lf 16443580645))) (node (node (lf 92918464454791) (lf 3285391) (lf 92918464454791) (lf 92918464454791)) (node (lf 92919941079177) (lf 927833887449874460) (lf 92919941079177) (lf 92919941079177)) (node (lf 12249052440094493409292) (lf 138551351033980) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1135035764260307116) (lf 936823494652919816) (lf 1135035764260307116) (lf 1135035764260307116))) (node (node (lf 113809185431687) (lf 13087260700) (lf 113809185431687) (lf 113809185431687)) (node (lf 31339638579237) (lf 1135020364117164060) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327403610181) (lf 950340894765252622) (lf 64327403610181) (lf 64327403610181)) (node (lf 9150688575524852891828) (lf 6936723450620822208532) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 117108257235091) (lf 918813493921284112) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819341483) (lf 900806793335734302) (lf 12819341483) (lf 12819341483)) (node (lf 2056413) (lf 950357389050527782) (lf 2056413) (lf 2056413)) (node (lf 70927023841377) (lf 8560226090190170095654) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1089541) (lf 3244349) (lf 1089541) (lf 1089541)) (node (lf 99517145063557) (lf 9150341748868272947224) (lf 99517145063557) (lf 99517145063557)) (node (lf 13893181639) (lf 109962840506440) (lf 13893181639) (lf 13893181639)) (node (lf 16577798375) (lf 1004417078864248894) (lf 16577798375) (lf 16577798375))) (node (node (lf 7379454317793297612932) (lf 3219847) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 129204361732267) (lf 138550008840220) (lf 129204361732267) (lf 129204361732267)) (node (lf 100949364644900102929465414) (lf 14160748592) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449944113) (lf 9445831918823750402056) (lf 7449944113) (lf 7449944113))) (node (node (lf 7600842271574514024582) (lf 107212987940894) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 64325524299813) (lf 756691607272882206) (lf 64325524299813) (lf 64325524299813)) (node (lf 9002984002601856041108) (lf 950349691261059092) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 113643749955258445950943320) (lf 9445831925420820168724) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10268893319) (lf 7600815242275805528080) (lf 10268893319) (lf 10268893319)) (node (lf 1126003272882405530) (lf 9298275992726942973982) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 6510321693) (lf 950357389318963242) (lf 6510321693) (lf 6510321693)) (node (lf 3227907) (lf 134148203675696) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221601413) (lf 3457353) (lf 13221601413) (lf 13221601413)) (node (lf 100616656707719) (lf 9150395792063801491480) (lf 100616656707719) (lf 100616656707719)) (node (lf 128106595147973) (lf 918833286473154612) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108608430249) (lf 1153055659991761012) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 7453250302387237781643) (lf 878288798419763216) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015105904807) (lf 1135006070465789980) (lf 105015105904807) (lf 105015105904807)) (node (lf 53331750412365) (lf 950373879711924232) (lf 53331750412365) (lf 53331750412365)) (node (lf 16846315699) (lf 855760899175481356) (lf 16846315699) (lf 16846315699))) (node (node (lf 3288473609) (lf 12885688355) (lf 3288473609) (lf 3288473609)) (node (lf 1098977826827436180) (lf 918829992099020830) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1827015) (lf 1044957719029415956) (lf 1827015) (lf 1827015)) (node (lf 2056315) (lf 9445534696641506197540) (lf 2056315) (lf 2056315))) (node (node (lf 972861642219094152) (lf 918839886764146704) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 139101174472877) (lf 7822230227550390878248) (lf 139101174472877) (lf 139101174472877)) (node (lf 1826975) (lf 116010422517808) (lf 1826975) (lf 1826975)) (node (lf 3244303) (lf 9445777898717966041138) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13355835527) (lf 3424599) (lf 13355835527) (lf 13355835527)) (node (lf 31339370061863) (lf 95668115062812) (lf 31339370061863) (lf 31339370061863)) (node (lf 5302231115) (lf 1117002671636545608) (lf 5302231115) (lf 5302231115)) (node (lf 1925323) (lf 8560027915313891016712) (lf 1925323) (lf 1925323))) (node (node (lf 112711552835717) (lf 107213658325020) (lf 112711552835717) (lf 112711552835717)) (node (lf 1466419) (lf 136352327729180) (lf 1466419) (lf 1466419)) (node (lf 114912858317001) (lf 116007872364556) (lf 114912858317001) (lf 114912858317001)) (node (lf 136905641320629) (lf 78069084061710) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10134659219) (lf 13087260768) (lf 10134659219) (lf 10134659219)) (node (lf 1107989974220062870) (lf 7379517371482252951582) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16711885013) (lf 1004407181514620964) (lf 16711885013) (lf 16711885013)) (node (lf 14020102025499227422780) (lf 9445777891021384646692) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 85837127663780156267462668) (lf 1134986279391297552) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953567420) (lf 98967724851252) (lf 12953567420) (lf 12953567420)) (node (lf 1876163) (lf 116010422566962) (lf 1876163) (lf 1876163)) (node (lf 3195173) (lf 8560172059089269456956) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162419) (lf 9445831971600308535400) (lf 77978150488493595035746308)) (node (lf 319523) (lf 864778000074522648) (lf 319523) (lf 319523)) (node (lf 117111478853765) (lf 11543756896) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876165) (lf 134154579509304) (lf 1876165) (lf 1876165))) (node (node (lf 84122371432581) (lf 3178869) (lf 84122371432581) (lf 84122371432581)) (node (lf 92919873962120) (lf 1134999473395925020) (lf 92919873962120) (lf 92919873962120)) (node (lf 13758980237) (lf 954873078608461896) (lf 13758980237) (lf 13758980237)) (node (lf 8523735143) (lf 7231970428395444469768) (lf 8523735143) (lf 8523735143))) (node (node (lf 96217938911371) (lf 878300893987373086) (lf 96217938911371) (lf 96217938911371)) (node (lf 33538661834773) (lf 136347495694364) (lf 33538661834773) (lf 33538661834773)) (node (lf 102762974726248130400632852) (lf 1004393985898496014) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121147447) (lf 9002812830075578630164) (lf 8121147447) (lf 8121147447))) (node (node (lf 117110136316053) (lf 774706006990241808) (lf 117110136316053) (lf 117110136316053)) (node (lf 16845873331) (lf 9150503881753393463326) (lf 16845873331) (lf 16845873331)) (node (lf 1826971) (lf 1004406082137194534) (lf 1826971) (lf 1826971)) (node (lf 8658067577) (lf 1153014971685535786) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1409392645) (lf 3162431) (lf 1409392645) (lf 1409392645)) (node (lf 1026919682631073957) (lf 105564660236312) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 13893165191) (lf 138550143058016) (lf 13893165191) (lf 13893165191)) (node (lf 16040911015) (lf 1044951125986181200) (lf 16040911015) (lf 16040911015))) (node (node (lf 1006739467) (lf 3441021) (lf 1006739467) (lf 1006739467)) (node (lf 15772016811) (lf 12886327324) (lf 15772016811) (lf 15772016811)) (node (lf 114912858300559) (lf 1004392885984198664) (lf 114912858300559) (lf 114912858300559)) (node (lf 8657903697) (lf 7010402336126691033100) (lf 8657903697) (lf 8657903697))) (node (node (lf 26939175854093) (lf 107214464729140) (lf 26939175854093) (lf 26939175854093)) (node (lf 103915996995733) (lf 105564660285470) (lf 103915996995733) (lf 103915996995733)) (node (lf 974937) (lf 1004396185324437524) (lf 974937) (lf 974937)) (node (lf 113643749955257345633878072) (lf 7674593222366639472676) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10671546503) (lf 810742500590780432) (lf 10671546503) (lf 10671546503)) (node (lf 173726931255324) (lf 105564660367400) (lf 173726931255324) (lf 173726931255324)) (node (lf 8389369933) (lf 950367284923760682) (lf 8389369933) (lf 8389369933)) (node (lf 3350935) (lf 1071960072789655600) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7231862348606289805445) (lf 3457357) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 127005338427527) (lf 954868684320047128) (lf 127005338427527) (lf 127005338427527)) (node (lf 114912455598217) (lf 105565330866230) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835670185) (lf 7010393326728413020168) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 9887580933094851559428) (lf 107212584484888) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 131404458746027) (lf 918834384642424860) (lf 131404458746027) (lf 131404458746027)) (node (lf 44535523123217) (lf 1071972718918615048) (lf 44535523123217) (lf 44535523123217)) (node (lf 68727597867109) (lf 1044912086343680012) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 114908697059469) (lf 13087801470) (lf 114908697059469) (lf 114908697059469)) (node (lf 34638441930803) (lf 1116988375703683102) (lf 34638441930803) (lf 34638441930803)) (node (lf 1630359) (lf 1153044110086504468) (lf 1630359) (lf 1630359)) (node (lf 16980599027) (lf 1044925280483213348) (lf 16980599027) (lf 16980599027))) (node (node (lf 118757524668552) (lf 1116998270368808976) (lf 118757524668552) (lf 118757524668552)) (node (lf 69823216672799) (lf 819747497601056808) (lf 69823216672799) (lf 69823216672799)) (node (lf 876645) (lf 122608163455024) (lf 876645) (lf 876645)) (node (lf 3227925) (lf 1098981670956531768) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1122313) (lf 3318163) (lf 1122313) (lf 1122313)) (node (lf 57728185999399) (lf 954849988058529820) (lf 57728185999399) (lf 57728185999399)) (node (lf 13758980235) (lf 954876383585796174) (lf 13758980235) (lf 13758980235)) (node (lf 16040943787) (lf 7674593206973476683784) (lf 16040943787) (lf 16040943787))) (node (node (lf 918828891648401546) (lf 107214463729692) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11289920812058490978322) (lf 927851479636181020) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 114912791199944) (lf 1004406080392364044) (lf 114912791199944) (lf 114912791199944)) (node (lf 139104933028069) (lf 936826793187803150) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 7748434236364146507923) (lf 5829855753602429288464) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772715033) (lf 819742000042917918) (lf 31339772715033) (lf 31339772715033)) (node (lf 16711884953) (lf 1004417077119418404) (lf 16711884953) (lf 16711884953)) (node (lf 17249050869) (lf 846767993437683750) (lf 17249050869) (lf 17249050869))) (node (node (lf 999886538786652302) (lf 95667712393240) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 17181450430) (lf 136351120195704) (lf 17181450430) (lf 17181450430)) (node (lf 1990891) (lf 950373882530496562) (lf 1990891) (lf 1990891)) (node (lf 3326245) (lf 9445669817824467091516) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1597573) (lf 3309875) (lf 1597573) (lf 1597573)) (node (lf 10773132748219717271556) (lf 9297870665461944008728) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 7822338331541218279556) (lf 98967724228660) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369543845) (lf 950367286131720252) (lf 15369543845) (lf 15369543845))) (node (node (lf 110511187370117) (lf 3252619) (lf 110511187370117) (lf 110511187370117)) (node (lf 127554691563656) (lf 100067101294620) (lf 127554691563656) (lf 127554691563656)) (node (lf 14832771277) (lf 1135019264605683788) (lf 14832771277) (lf 14832771277)) (node (lf 131407344877774) (lf 7674701293364533772296) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 113810124955783) (lf 107215269904414) (lf 113810124955783) (lf 113810124955783)) (node (lf 64324987412501) (lf 136347898544156) (lf 64324987412501) (lf 64324987412501)) (node (lf 134704738771093) (lf 950357387439915022) (lf 134704738771093) (lf 134704738771093)) (node (lf 16712130743) (lf 1153002877057695764) (lf 16712130743) (lf 16712130743))) (node (node (lf 954862087250813074) (lf 864777999537651728) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12819194011) (lf 9298086841542593069086) (lf 12819194011) (lf 12819194011)) (node (lf 2056395) (lf 1044951123167608870) (lf 2056395) (lf 2056395)) (node (lf 141304224751809) (lf 9445579735936314867754) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 4630683653) (lf 3195205) (lf 4630683653) (lf 4630683653)) (node (lf 1368103) (lf 1135001674298916888) (lf 1368103) (lf 1368103)) (node (lf 44535120453701) (lf 819754094670823476) (lf 44535120453701) (lf 44535120453701)) (node (lf 1908841) (lf 1071984268823871592) (lf 1908841) (lf 1908841))) (node (node (lf 10403029131) (lf 3383707) (lf 10403029131) (lf 10403029131)) (node (lf 11611234469) (lf 136351119769628) (lf 11611234469) (lf 11611234469)) (node (lf 131405532717199) (lf 1004396184519131144) (lf 131405532717199) (lf 131405532717199)) (node (lf 1657395038999347280) (lf 666609713886167052) (lf 1657395038999347280) (lf 1657395038999347280))) (node (node (lf 44531361898505) (lf 13087653984) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702322573461) (lf 94568603975710) (lf 134702322573461) (lf 134702322573461)) (node (lf 1777875) (lf 116008409301012) (lf 1777875) (lf 1777875)) (node (lf 136905641238745) (lf 90163711967268) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1253401) (lf 105564794388496) (lf 1253401) (lf 1253401)) (node (lf 12953559221) (lf 810743601713020968) (lf 12953559221) (lf 12953559221)) (node (lf 16980353237) (lf 1044951123436044330) (lf 16980353237) (lf 16980353237)) (node (lf 3293449) (lf 1153049056546455600) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2617368583) (lf 3457359) (lf 2617368583) (lf 2617368583)) (node (lf 1035923583082487942) (lf 9150539907251877609496) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 128107132035209) (lf 900819987475267638) (lf 128107132035209) (lf 128107132035209)) (node (lf 1117020816129196200) (lf 7010402333927667777544) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 9887797112474035109892) (lf 107215269855256) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 131403384938639) (lf 1116992771199516700) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750395977) (lf 1153044109281198088) (lf 53331750395977) (lf 53331750395977)) (node (lf 66528305913909) (lf 9002857861673805905932) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 936828446616682632) (lf 927853686511222860) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 93696104730989123407855638) (lf 864790095105261598) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973385289) (lf 1004396186398179364) (lf 5973385289) (lf 5973385289)) (node (lf 2056427) (lf 8560136017098110894116) (lf 2056427) (lf 2056427))) (node (node (lf 1302683) (lf 900799096754339856) (lf 1302683) (lf 1302683)) (node (lf 12953575583) (lf 105564391342120) (lf 12953575583) (lf 12953575583)) (node (lf 942183) (lf 116012436029488) (lf 942183) (lf 942183)) (node (lf 3391773) (lf 1044949469739221048) (lf 3391773) (lf 3391773)))) (node (node (node (lf 40134926082057) (lf 3473761) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727649128485) (lf 86869874556956) (lf 57727649128485) (lf 57727649128485)) (node (lf 1679437) (lf 1117009268706312276) (lf 1679437) (lf 1679437)) (node (lf 16980418765) (lf 74770549178376) (lf 16980418765) (lf 16980418765))) (node (node (lf 9961593089371192508422) (lf 13087801372) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16308936883) (lf 109959619084316) (lf 16308936883) (lf 16308936883)) (node (lf 114912656949392) (lf 1044951121422778380) (lf 114912656949392) (lf 114912656949392)) (node (lf 136905641205941) (lf 9445669792535699652622) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 46731190542357) (lf 7822104113566684741648) (lf 46731190542357) (lf 46731190542357)) (node (lf 66524279119913) (lf 900825489194156062) (lf 66524279119913) (lf 66524279119913)) (node (lf 679963) (lf 1071979317867429924) (lf 679963) (lf 679963)) (node (lf 9445872513900345000124) (lf 846767993437749286) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8191210140077751713934) (lf 900803493189877784) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1630403) (lf 100067101638710) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 1153037515030003762) (lf 1876069) (lf 1876069)) (node (lf 3260711) (lf 9445804925813288452156) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 90117) (lf 3260715) (lf 9445804930211334963268) (lf 90117)) (node (lf 6509813785) (lf 1134990677302804504) (lf 6509813785) (lf 6509813785)) (node (lf 97926090784102505085681668) (lf 1117002670294368328) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852564517) (lf 116011630624824) (lf 7852564517) (lf 7852564517))) (node (node (lf 79791760605869320014209030) (lf 3228003) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57728186064937) (lf 105564390883356) (lf 57728186064937) (lf 57728186064937)) (node (lf 100344237589254090412032012) (lf 12885934176) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 138554170441900) (lf 1152996279987863560) (lf 138554170441900) (lf 138554170441900))) (node (node (lf 113809185431691) (lf 13087014940) (lf 113809185431691) (lf 113809185431691)) (node (lf 1089971177462849682) (lf 954876376337989660) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1990867) (lf 1099000914021089292) (lf 1990867) (lf 1990867)) (node (lf 9298276040563618513108) (lf 8560027921910960783380) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 83418980840616371454885892) (lf 95667175522320) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11511308765289750265880) (lf 1116998271308333086) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1827037) (lf 1004396186532397094) (lf 1827037) (lf 1827037)) (node (lf 2105473) (lf 7674692302657953431590) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1597579) (lf 3211577) (lf 1597579) (lf 1597579)) (node (lf 99517413531813) (lf 864783497632743448) (lf 99517413531813) (lf 99517413531813)) (node (lf 5302198343) (lf 12886327392) (lf 5302198343) (lf 5302198343)) (node (lf 7449927751) (lf 1098994320172548156) (lf 7449927751) (lf 7449927751))) (node (node (lf 6198790635083801870468) (lf 3473785) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1342130965958639626) (lf 116559775957020) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 8117504253868195217548) (lf 138546921832544) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1076488969238724782) (lf 9445669789237164769288) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 7600842263877932630150) (lf 107212987695134) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 64325255864357) (lf 7822176178857304195102) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002018649834406084) (lf 1044957718626762766) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 70926621122617) (lf 9003056024455457079316) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 3691241495) (lf 711647914417700880) (lf 3691241495) (lf 3691241495)) (node (lf 1126004373065187498) (lf 1116979577060327454) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 6510321749) (lf 1153044111294464038) (lf 6510321749) (lf 6510321749)) (node (lf 141304157634752) (lf 103358120001584) (lf 141304157634752) (lf 141304157634752)))) (node (node (node (lf 13221568645) (lf 3375433) (lf 13221568645) (lf 13221568645)) (node (lf 100617059377319) (lf 7379508360984463310872) (lf 100617059377319) (lf 100617059377319)) (node (lf 99135754527527676485877828) (lf 1135012671294242868) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 108807751456828358694338600) (lf 1099009165123027054) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 13624270987) (lf 3539327) (lf 13624270987) (lf 13624270987)) (node (lf 11611185293) (lf 900818886352863260) (lf 11611185293) (lf 11611185293)) (node (lf 8781650092016033906830) (lf 122604673761288) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846332147) (lf 6936723446222775697420) (lf 16846332147) (lf 16846332147))) (node (node (lf 44531361882121) (lf 1135014320561684532) (lf 44531361882121) (lf 44531361882121)) (node (lf 846776247694688404) (lf 819750800296689694) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1728711) (lf 1004410478975811604) (lf 1728711) (lf 1728711)) (node (lf 1121531563521933528) (lf 801730897383931940) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 84122774184073) (lf 819734303461523472) (lf 84122774184073) (lf 84122774184073)) (node (lf 16980091053) (lf 95668786692136) (lf 16980091053) (lf 16980091053)) (node (lf 1040479) (lf 1099000916034355242) (lf 1040479) (lf 1040479)) (node (lf 3293453) (lf 1153019369732112434) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13355786375) (lf 3490133) (lf 13355786375) (lf 13355786375)) (node (lf 31338833174565) (lf 83571340214296) (lf 31338833174565) (lf 31338833174565)) (node (lf 8560262142083443769480) (lf 927851487286640712) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7181262891) (lf 738665109437841416) (lf 7181262891) (lf 7181262891))) (node (node (lf 95117487743109) (lf 1116999920173121560) (lf 95117487743109) (lf 95117487743109)) (node (lf 1071961176664260750) (lf 113262583201820) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53331750363153) (lf 1004393985764278284) (lf 53331750363153) (lf 53331750363153)) (node (lf 112434676557187076642734132) (lf 9445804899425009385484) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 3422724115) (lf 1135023667417153620) (lf 3422724115) (lf 3422724115)) (node (lf 1107989974220161190) (lf 9297969747952281223198) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510288921) (lf 950362886474530852) (lf 6510288921) (lf 6510288921)) (node (lf 14020102025499227619420) (lf 9002947946860493013028) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 4093878293) (lf 1116971880478933008) (lf 4093878293) (lf 4093878293)) (node (lf 12819226783) (lf 9150539916047970631720) (lf 12819226783) (lf 12819226783)) (node (lf 1892581) (lf 134155384815664) (lf 1892581) (lf 1892581)) (node (lf 3490079) (lf 1153052355081388088) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 548871) (lf 3211569) (lf 9445804936808404729936) (lf 548871)) (node (lf 6509797393) (lf 783713206781853720) (lf 6509797393) (lf 6509797393)) (node (lf 117111747322053) (lf 1117009267364134996) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241477) (lf 127557509644344) (lf 15638241477) (lf 15638241477))) (node (node (lf 110510650499207) (lf 3375473) (lf 110510650499207) (lf 110510650499207)) (node (lf 128104447402149) (lf 954855485616750620) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912724082885) (lf 7600977402648716738632) (lf 114912724082885) (lf 114912724082885)) (node (lf 138553767592108) (lf 1044909887320424456) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 96217938927759) (lf 878294296917508126) (lf 96217938927759) (lf 96217938927759)) (node (lf 31339638579221) (lf 116554675683356) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327135043605) (lf 950349690858405902) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298262528114529304756) (lf 846758097833033748) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 117110136283283) (lf 954842291477118992) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819341467) (lf 9298059819944828796958) (lf 12819341467) (lf 12819341467)) (node (lf 1810587) (lf 116009617260582) (lf 1810587) (lf 1810587)) (node (lf 8658083961) (lf 9445669805729839185958) (lf 8658083961) (lf 8658083961)))) (node (node (node (lf 872488965) (lf 3277117) (lf 872488965) (lf 872488965)) (node (lf 125906229469349) (lf 95669055586328) (lf 125906229469349) (lf 125906229469349)) (node (lf 15503794375) (lf 112161863761996) (lf 15503794375) (lf 15503794375)) (node (lf 15638257863) (lf 1044951125180874820) (lf 15638257863) (lf 15638257863))) (node (node (lf 7379454317793767399558) (lf 3375485) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11611234443) (lf 11543756828) (lf 11611234443) (lf 11611234443)) (node (lf 100948774286038799349235726) (lf 1004380791356112904) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8657952849) (lf 639588116121894924) (lf 8657952849) (lf 8657952849))) (node (node (lf 1187857) (lf 107213658783784) (lf 1187857) (lf 1187857)) (node (lf 64325524299797) (lf 95669055635486) (lf 64325524299797) (lf 64325524299797)) (node (lf 9003002017000365523092) (lf 950350790772703252) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 113643749955258445950943288) (lf 747687701318516772) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12282175639) (lf 756683908678221840) (lf 12282175639) (lf 12282175639)) (node (lf 1126004372394033306) (lf 1116979577463177246) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 6241820749) (lf 116009885696042) (lf 6241820749) (lf 6241820749)) (node (lf 3252619) (lf 140746078748720) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074183301) (lf 3375437) (lf 11074183301) (lf 11074183301)) (node (lf 127005875314855) (lf 864791194214252568) (lf 127005875314855) (lf 127005875314855)) (node (lf 110514274869385) (lf 9150539922645040398388) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835899593) (lf 5239505895649074839560) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1155085) (lf 107214061830160) (lf 1155085) (lf 1155085)) (node (lf 96218744414351) (lf 98964502642716) (lf 96218744414351) (lf 96218744414351)) (node (lf 5436465229) (lf 1004417075240370184) (lf 5436465229) (lf 5436465229)) (node (lf 9224480056519836713138) (lf 936825693676109836) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 44533509398537) (lf 12885688387) (lf 44533509398537) (lf 44533509398537)) (node (lf 9002857884217955877012) (lf 927837191353778206) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2023647) (lf 1071972719723921428) (lf 2023647) (lf 2023647)) (node (lf 8523849851) (lf 846766893926121508) (lf 8523849851) (lf 8523849851))) (node (node (lf 118757524684948) (lf 927847086018904080) (lf 118757524684948) (lf 118757524684948)) (node (lf 139100905971885) (lf 810740298346299432) (lf 139100905971885) (lf 139100905971885)) (node (lf 6510288977) (lf 14160429104) (lf 6510288977) (lf 6510288977)) (node (lf 3293455) (lf 9445804920315730313266) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11208417415) (lf 3490135) (lf 11208417415) (lf 11208417415)) (node (lf 26940786663433) (lf 819741997224149020) (lf 26940786663433) (lf 26940786663433)) (node (lf 5167996939) (lf 927853686309896268) (lf 5167996939) (lf 5167996939)) (node (lf 1925291) (lf 9445471630853560107016) (lf 1925291) (lf 1925291))) (node (node (lf 774698310208405636) (lf 11543273500) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11289650596080848748562) (lf 138551351017500) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 114912858316945) (lf 122604942131212) (lf 114912858316945) (lf 114912858316945)) (node (lf 139104664576213) (lf 846754799298150414) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10403094675) (lf 136352529105016) (lf 10403094675) (lf 10403094675)) (node (lf 31339772813353) (lf 7527091324072197799966) (lf 31339772813353) (lf 31339772813353)) (node (lf 14564368537) (lf 950367284521107492) (lf 14564368537) (lf 14564368537)) (node (lf 14020102025498824769596) (lf 9445804912619148918820) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1302559) (lf 711652306021744664) (lf 1302559) (lf 1302559)) (node (lf 140750441922748) (lf 100067236479030) (lf 140750441922748) (lf 140750441922748)) (node (lf 1925351) (lf 950362887414054962) (lf 1925351) (lf 1925351)) (node (lf 3227941) (lf 9445615774628938547260) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1106053) (lf 3195187) (lf 1106053) (lf 1106053)) (node (lf 352291) (lf 7822131139562495524888) (lf 352291) (lf 352291)) (node (lf 125908377247941) (lf 138550008856700) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876133) (lf 140751649374264) (lf 1876133) (lf 1876133))) (node (node (lf 92918464454789) (lf 3228021) (lf 92918464454789) (lf 92918464454789)) (node (lf 127554691580068) (lf 92367432777756) (lf 127554691580068) (lf 127554691580068)) (node (lf 121510062301381) (lf 1135017065582428232) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523735119) (lf 7674692286165279014920) (lf 8523735119) (lf 8523735119))) (node (node (lf 113810124955787) (lf 878301993499017246) (lf 113810124955787) (lf 113810124955787)) (node (lf 64325524299827) (lf 138546787385372) (lf 64325524299827) (lf 64325524299827)) (node (lf 102762974726246480931749908) (lf 950352989393338382) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8523800631) (lf 9445534687845413175316) (lf 8523800631) (lf 8523800631))) (node (node (lf 117110136283269) (lf 783713206244982800) (lf 117110136283269) (lf 117110136283269)) (node (lf 12819259563) (lf 9298077834343338311710) (lf 12819259563) (lf 12819259563)) (node (lf 1728715) (lf 950367284655325222) (lf 1728715) (lf 1728715)) (node (lf 70926889590881) (lf 9445534699940041080874) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 2483134469) (lf 3350935) (lf 2483134469) (lf 2483134469)) (node (lf 1026915284316102788) (lf 954857689203769368) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 15503777927) (lf 11677974624) (lf 15503777927) (lf 15503777927)) (node (lf 16577781927) (lf 1071979320820219984) (lf 16577781927) (lf 16577781927))) (node (node (lf 2885787659) (lf 3473789) (lf 2885787659) (lf 2885787659)) (node (lf 1053937981860438154) (lf 109962840309788) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 131405666967695) (lf 950350789967396872) (lf 131405666967695) (lf 131405666967695)) (node (lf 8657903665) (lf 7674485122781442850828) (lf 8657903665) (lf 8657903665))) (node (node (lf 44531361898509) (lf 107214598946870) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702859460787) (lf 900814494077878302) (lf 134702859460787) (lf 134702859460787)) (node (lf 680007) (lf 116008409235476) (lf 680007) (lf 680007)) (node (lf 136905775554793) (lf 8560036937906308562980) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12282224791) (lf 900814493138354192) (lf 12282224791) (lf 12282224791)) (node (lf 173731159187508) (lf 954857690277511208) (lf 173731159187508) (lf 173731159187508)) (node (lf 6241755165) (lf 1004410480452206634) (lf 6241755165) (lf 6241755165)) (node (lf 3178761) (lf 1153024867290284080) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1105927) (lf 3490125) (lf 1105927) (lf 1105927)) (node (lf 127005875298439) (lf 105563317600280) (lf 127005875298439) (lf 127005875298439)) (node (lf 128107668906181) (lf 1116998272918945846) (lf 128107668906181) (lf 128107668906181)) (node (lf 1117020816129425608) (lf 7674476113383164837896) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 81000833945388945089052676) (lf 878288798956634136) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 131403384971407) (lf 927841584031383580) (lf 131403384971407) (lf 131403384971407)) (node (lf 6510223439) (lf 1071979315988381704) (lf 6510223439) (lf 6510223439)) (node (lf 68727597867093) (lf 1152998479011184652) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 114908697059465) (lf 918844288233209928) (lf 114908697059465) (lf 114908697059465)) (node (lf 31339772796967) (lf 1135002774213197854) (lf 31339772796967) (lf 31339772796967)) (node (lf 2023575) (lf 950350791846445092) (lf 2023575) (lf 2023575)) (node (lf 16980599019) (lf 1098968476816965668) (lf 16980599019) (lf 16980599019))) (node (node (lf 2080612379) (lf 1135012668878323728) (lf 2080612379) (lf 2080612379)) (node (lf 174826577117214) (lf 9150404808059149271080) (lf 174826577117214) (lf 174826577117214)) (node (lf 942181) (lf 122608297689136) (lf 942181) (lf 942181)) (node (lf 3277077) (lf 1153024867290284088) (lf 3277077) (lf 3277077)))) (node (node (node (lf 22541666164743) (lf 3375457) (lf 22541666164743) (lf 22541666164743)) (node (lf 57727112241161) (lf 86867861291036) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893197963) (lf 113262583349326) (lf 13893197963) (lf 13893197963)) (node (lf 15772246187) (lf 8560036922513145774088) (lf 15772246187) (lf 15772246187))) (node (node (lf 918828891447050372) (lf 107214597963804) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12282405043) (lf 954873077803057180) (lf 12282405043) (lf 12282405043)) (node (lf 941365585509941392) (lf 950367282910494732) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 139104933028053) (lf 1152999578522812430) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1220629) (lf 774702708455309328) (lf 1220629) (lf 1220629)) (node (lf 66524279136297) (lf 9150404802561591132190) (lf 66524279136297) (lf 66524279136297)) (node (lf 761931) (lf 1044951123033391140) (lf 761931) (lf 761931)) (node (lf 141304224719037) (lf 936839987327270950) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 999903581552459926) (lf 810731499300290584) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17181450428) (lf 819754099771097140) (lf 17181450428) (lf 17181450428)) (node (lf 1925315) (lf 1044951123972915250) (lf 1925315) (lf 1925315)) (node (lf 3162407) (lf 8781695117560772362300) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138823) (lf 3359031) (lf 1138823) (lf 1138823)) (node (lf 10773348927599102173218) (lf 711652312464211992) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 8412634141899923931268) (lf 105565331505206) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 950373883201585212) (lf 1892455) (lf 1892455))) (node (node (lf 92919001391241) (lf 3375481) (lf 92919001391241) (lf 92919001391241)) (node (lf 1400875) (lf 12886310940) (lf 1400875) (lf 1400875)) (node (lf 14027432077) (lf 1135020364117311566) (lf 14027432077) (lf 14027432077)) (node (lf 131407344877742) (lf 7674728314962298044424) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 113811198697607) (lf 900827138461597726) (lf 113811198697607) (lf 113811198697607)) (node (lf 33538930286629) (lf 774711505487986718) (lf 33538930286629) (lf 33538930286629)) (node (lf 134705007206597) (lf 116008006647822) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577880247) (lf 8560136008302017871892) (lf 16577880247) (lf 16577880247))) (node (node (lf 7822230218758660702340) (lf 7822131135164449013776) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16845889707) (lf 927828393113272350) (lf 16845889707) (lf 16845889707)) (node (lf 1663131) (lf 1044957720237375526) (lf 1663131) (lf 1663131)) (node (lf 17249042680) (lf 9445669807928862441514) (lf 17249042680) (lf 17249042680)))) (node (node (node (lf 4630814725) (lf 3227973) (lf 4630814725) (lf 4630814725)) (node (lf 10846928731713944436742) (lf 105564794454040) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 57729796874309) (lf 918839889180065844) (lf 57729796874309) (lf 57729796874309)) (node (lf 8121032777) (lf 1071984269629177960) (lf 8121032777) (lf 8121032777))) (node (node (lf 11476770955) (lf 3408255) (lf 11476770955) (lf 11476770955)) (node (lf 12684992683) (lf 138550143057948) (lf 12684992683) (lf 12684992683)) (node (lf 8781650092566125297862) (lf 116007603929096) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1657395038596497456) (lf 6936642381429482881036) (lf 1657395038596497456) (lf 1657395038596497456))) (node (node (lf 3288473615) (lf 136352529498232) (lf 3288473615) (lf 3288473615)) (node (lf 103915996881045) (lf 1116987276192055326) (lf 103915996881045) (lf 103915996881045)) (node (lf 1827033) (lf 122605479067668) (lf 1827033) (lf 1827033)) (node (lf 141303956185305) (lf 846766893926055972) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1677893641) (lf 95667176079376) (lf 1677893641) (lf 1677893641)) (node (lf 12953559213) (lf 819750800967778344) (lf 12953559213) (lf 12953559213)) (node (lf 16980353229) (lf 1044957720505810986) (lf 16980353229) (lf 16980353229)) (node (lf 3178765) (lf 1153052355081388080) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4765048839) (lf 3375445) (lf 4765048839) (lf 4765048839)) (node (lf 1035927981128999046) (lf 9298113859841822457880) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8560262142083443769540) (lf 918834385984782390) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1117020815994978472) (lf 7674485120582419595272) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 9887797112474236461060) (lf 918841536568459288) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 131404458745999) (lf 1135007169977434140) (lf 131404458745999) (lf 131404458745999)) (node (lf 5436448841) (lf 1004380791624548364) (lf 5436448841) (lf 5436448841)) (node (lf 68727329169461) (lf 9445579719443640451084) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 936828446616682632) (lf 112163273048140) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 93696104730989123407757334) (lf 7379508364282998194206) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120901717) (lf 122606552743972) (lf 8120901717) (lf 8120901717)) (node (lf 2072701) (lf 9002857874867945439268) (lf 2072701) (lf 2072701))) (node (node (lf 1269907) (lf 7600977371862391160848) (lf 1269907) (lf 1269907)) (node (lf 106115691372719) (lf 1116998271979421736) (lf 106115691372719) (lf 106115691372719)) (node (lf 843843) (lf 127558314950704) (lf 843843) (lf 843843)) (node (lf 3359007) (lf 1071971067906097208) (lf 3359007) (lf 3359007)))) (node (node (node (lf 79790579942186610048679940) (lf 3490145) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 31338833158153) (lf 94569274605596) (lf 31338833158153) (lf 31338833158153)) (node (lf 42336231399437) (lf 1135023667215827028) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980418733) (lf 846751500763267080) (lf 16980418733) (lf 16980418733))) (node (node (lf 9961593097067841052682) (lf 109964249595932) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 133602810945683) (lf 954875276826345500) (lf 133602810945683) (lf 133602810945683)) (node (lf 1728595) (lf 1044957718492545036) (lf 1728595) (lf 1728595)) (node (lf 136905641074869) (lf 9445804900524521013262) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 46732801155093) (lf 684626314640162832) (lf 46732801155093) (lf 46732801155093)) (node (lf 66524279119897) (lf 918839887703670814) (lf 66524279119897) (lf 66524279119897)) (node (lf 1007691) (lf 1098994318561935396) (lf 1007691) (lf 1007691)) (node (lf 115457138711704186634747998) (lf 936839987327336486) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 2080612377) (lf 918817891967795224) (lf 2080612377) (lf 2080612377)) (node (lf 1663171) (lf 1116992774689718326) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 1153044112099770418) (lf 7852597349) (lf 7852597349)) (node (lf 3309863) (lf 9445831947411052724284) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 155653) (lf 3309867) (lf 9445831951809099235396) (lf 155653)) (node (lf 6509813777) (lf 83571339657240) (lf 6509813777) (lf 6509813777)) (node (lf 97926681079912863791333380) (lf 112161729544268) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778560549) (lf 122608700391480) (lf 6778560549) (lf 6778560549))) (node (node (lf 79791760605869320014209028) (lf 3342691) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 57727649128457) (lf 900812289282998300) (lf 57727649128457) (lf 57727649128457)) (node (lf 12248998395249496195084) (lf 1135043458425127032) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 128658162942124) (lf 7674647250169005228040) (lf 128658162942124) (lf 128658162942124))) (node (node (lf 87420906365063) (lf 136352529055772) (lf 87420906365063) (lf 87420906365063)) (node (lf 1482805) (lf 113256140750876) (lf 1482805) (lf 1482805)) (node (lf 1728659) (lf 1153037512479866892) (lf 1728659) (lf 1728659)) (node (lf 9298276040563618513076) (lf 9002749779680795328532) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 83418980840616371656237060) (lf 105562780172304) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11511308765289616048152) (lf 1135012669817847838) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1810643) (lf 116009617195046) (lf 1810643) (lf 1810643)) (node (lf 70927023841401) (lf 8560136018197622521894) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1597587) (lf 3277113) (lf 1597587) (lf 1597587)) (node (lf 95119098552453) (lf 7822176175558769311768) (lf 95119098552453) (lf 95119098552453)) (node (lf 6912811079) (lf 138551351427196) (lf 6912811079) (lf 6912811079)) (node (lf 7449927719) (lf 1153037515701092412) (lf 7449927719) (lf 7449927719))) (node (node (lf 7379382255801213173892) (lf 3506553) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11745468587) (lf 11543511068) (lf 11745468587) (lf 11745468587)) (node (lf 1695823) (lf 1135043453995942008) (lf 1695823) (lf 1695823)) (node (lf 8657952873) (lf 9445777875628221857800) (lf 8657952873) (lf 8657952873))) (node (node (lf 7600842271574581174410) (lf 1116999920575774750) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 64325255864341) (lf 756691605259616286) (lf 64325255864341) (lf 64325255864341)) (node (lf 8117540287063797563540) (lf 1071979316391034894) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 66528306077753) (lf 9445777882225291624468) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10268893331) (lf 783718703803203600) (lf 10268893331) (lf 10268893331)) (node (lf 1126004373065187482) (lf 1134993975838244894) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 6510321741) (lf 116009885630506) (lf 6510321741) (lf 6510321741)) (node (lf 3187075) (lf 114354578456624) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000375941) (lf 3408201) (lf 10000375941) (lf 10000375941)) (node (lf 96218610196615) (lf 7822230218754297856024) (lf 96218610196615) (lf 96218610196615)) (node (lf 99135754527527676485877768) (lf 105565196894260) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136904835915977) (lf 1153052361456877678) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11476885643) (lf 878285499884830736) (lf 11476885643) (lf 11476885643)) (node (lf 12684992653) (lf 98962489376796) (lf 12684992653) (lf 12684992653)) (node (lf 1712209) (lf 950362884595482632) (lf 1712209) (lf 1712209)) (node (lf 16443662515) (lf 76969572433932) (lf 16443662515) (lf 16443662515))) (node (node (lf 3288473613) (lf 107214598307894) (lf 3288473613) (lf 3288473613)) (node (lf 1098981675319574692) (lf 105564794503198) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 2023635) (lf 950373880517230612) (lf 2023635) (lf 2023635)) (node (lf 1153058410315186392) (lf 6936777502612443775012) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 119307280490633) (lf 9150404794865009737744) (lf 119307280490633) (lf 119307280490633)) (node (lf 106115557138605) (lf 95668786937896) (lf 106115557138605) (lf 106115557138605)) (node (lf 778271) (lf 1153037514493132842) (lf 778271) (lf 778271)) (node (lf 3326221) (lf 9002857882564526833714) (lf 3326221) (lf 3326221)))) (node (node (node (lf 10134610055) (lf 3359063) (lf 10134610055) (lf 10134610055)) (node (lf 22542605918217) (lf 756691601501437980) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560262142083443753096) (lf 954873085050912840) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1958123) (lf 6936714436824497684488) (lf 1958123) (lf 1958123))) (node (node (lf 112709673787525) (lf 107212585287704) (lf 112709673787525) (lf 112709673787525)) (node (lf 3288670225) (lf 116561118134300) (lf 3288670225) (lf 3288670225)) (node (lf 5436416017) (lf 950352989259120652) (lf 5436416017) (lf 5436416017)) (node (lf 139104933028083) (lf 9445831921022773657612) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3422740499) (lf 136352529055840) (lf 3422740499) (lf 3422740499)) (node (lf 1107989974220161174) (lf 810734802801426462) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8120901705) (lf 1004406082002976804) (lf 8120901705) (lf 8120901705)) (node (lf 14020102025499227619388) (lf 9445669804630327558180) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 4093878285) (lf 1134986279256850448) (lf 4093878285) (lf 4093878285)) (node (lf 864796144030826654) (lf 1116985074618466344) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1925349) (lf 140751649374256) (lf 1925349) (lf 1925349)) (node (lf 3522847) (lf 1153055653616320568) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 548875) (lf 3244337) (lf 9445831958406169002064) (lf 548875)) (node (lf 6509764625) (lf 6641539518842936737816) (lf 6509764625) (lf 6509764625)) (node (lf 112713432342661) (lf 136350985551968) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241445) (lf 127558314950712) (lf 15638241445) (lf 15638241445))) (node (node (lf 92919001325703) (lf 3457393) (lf 92919001325703) (lf 92919001325703)) (node (lf 128104447402121) (lf 92365419511836) (lf 128104447402121) (lf 128104447402121)) (node (lf 14027432139) (lf 918844281589432392) (lf 14027432139) (lf 14027432139)) (node (lf 1957999) (lf 1098953083654176776) (lf 1957999) (lf 1957999))) (node (node (lf 113810124972175) (lf 107213927727134) (lf 113810124972175) (lf 113810124972175)) (node (lf 64325255864371) (lf 1135023662652096540) (lf 64325255864371) (lf 64325255864371)) (node (lf 102762974726248130400632900) (lf 1004392886386851854) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9298276040562678857908) (lf 801722101290909716) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 99516071190661) (lf 79171279880208) (lf 99516071190661) (lf 99516071190661)) (node (lf 12685041835) (lf 900806795349000222) (lf 12685041835) (lf 12685041835)) (node (lf 1827019) (lf 122606687027238) (lf 1827019) (lf 1827019)) (node (lf 70927023808609) (lf 9445804913718660546598) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 2483101701) (lf 3309885) (lf 2483101701) (lf 2483101701)) (node (lf 99517413499013) (lf 810742501127651352) (lf 99517413499013) (lf 99517413499013)) (node (lf 13490512007) (lf 116559910273108) (lf 13490512007) (lf 13490512007)) (node (lf 15638257831) (lf 1099000917779185732) (lf 15638257831) (lf 15638257831))) (node (node (lf 7379454317793767399556) (lf 3391869) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 15772000427) (lf 98967723868188) (lf 15772000427) (lf 15772000427)) (node (lf 100949364644900102929465358) (lf 950340894362599432) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8657952817) (lf 639588116658765836) (lf 8657952817) (lf 8657952817))) (node (node (lf 9346855575561) (lf 13087801516) (lf 9346855575561) (lf 9346855575561)) (node (lf 64324987297813) (lf 810742501530304542) (lf 64324987297813) (lf 64324987297813)) (node (lf 729171) (lf 1004393986301149204) (lf 729171) (lf 729171)) (node (lf 113643749955258445950812216) (lf 747687701855387684) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10671546515) (lf 756683910691487760) (lf 10671546515) (lf 10671546515)) (node (lf 1548349) (lf 1134993975972691998) (lf 1548349) (lf 1548349)) (node (lf 8389369941) (lf 950362886877184042) (lf 8389369941) (lf 8389369941)) (node (lf 3285391) (lf 936852081955274800) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221666949) (lf 3391821) (lf 13221666949) (lf 13221666949)) (node (lf 100617059360903) (lf 7822239225953552613400) (lf 100617059360903) (lf 100617059360903)) (node (lf 128106595147913) (lf 1116991671688233012) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835899561) (lf 630578717843881992) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 15944059559941) (lf 107215269789712) (lf 15944059559941) (lf 15944059559941)) (node (lf 131403384971431) (lf 105565330522140) (lf 131403384971431) (lf 131403384971431)) (node (lf 53331750412361) (lf 1044951121154342920) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007157) (lf 1152998479011119116) (lf 2007157) (lf 2007157))) (node (node (lf 5436219409) (lf 13087801440) (lf 5436219409) (lf 5436219409)) (node (lf 1098981675319459988) (lf 954858789118050334) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1826967) (lf 1098994317488193556) (lf 1826967) (lf 1826967)) (node (lf 8523833459) (lf 855774093315080228) (lf 8523833459) (lf 8523833459))) (node (node (lf 972861642219094152) (lf 954868683783176208) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1135012671898681516) (lf 9150395800859894513704) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 106390194929471084095537232) (lf 14965735472) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3178773) (lf 9445831941913494585394) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13356032135) (lf 3391835) (lf 13356032135) (lf 13356032135)) (node (lf 57727649128487) (lf 105563719712796) (lf 57727649128487) (lf 57727649128487)) (node (lf 13893214411) (lf 112163071721548) (lf 13893214411) (lf 13893214411)) (node (lf 16846282987) (lf 747672308155727880) (lf 16846282987) (lf 16846282987))) (node (node (lf 918813498284261508) (lf 13087637532) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11289920813158069854242) (lf 12885934108) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 114912858284177) (lf 116007872430092) (lf 114912858284177) (lf 114912858284177)) (node (lf 139104664576181) (lf 855761998687109134) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12013707411) (lf 138551552360572) (lf 12013707411) (lf 12013707411)) (node (lf 31339772813337) (lf 7600878300367170224158) (lf 31339772813337) (lf 31339772813337)) (node (lf 16711885001) (lf 1004410480049553444) (lf 16711885001) (lf 16711885001)) (node (lf 17249050875) (lf 9445831934216913190948) (lf 17249050875) (lf 17249050875))) (node (node (lf 4228112399) (lf 756688302966538264) (lf 4228112399) (lf 4228112399)) (node (lf 140750441922748) (lf 12886327468) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990887) (lf 950367285460631602) (lf 1990887) (lf 1990887)) (node (lf 3260709) (lf 8560226102284798001212) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1138821) (lf 3227955) (lf 1138821) (lf 1138821)) (node (lf 417827) (lf 711652310450946072) (lf 417827) (lf 417827)) (node (lf 117111747289221) (lf 819754099905314868) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547845) (lf 140752454680632) (lf 16443547845) (lf 16443547845))) (node (node (lf 110510650499205) (lf 3277173) (lf 110510650499205) (lf 110510650499205)) (node (lf 1044928033423917192) (lf 11678351388) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14027432133) (lf 109959619280968) (lf 14027432133) (lf 14027432133)) (node (lf 131407411798191) (lf 8560136001704948105224) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 113811198697611) (lf 105563719753758) (lf 113811198697611) (lf 113811198697611)) (node (lf 29140480991253) (lf 8456503324) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704738771141) (lf 1004396184921784334) (lf 134704738771141) (lf 134704738771141)) (node (lf 16712130803) (lf 846758097833099284) (lf 16712130803) (lf 16712130803))) (node (node (lf 810731505810817156) (lf 6641539514444890226704) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12819259547) (lf 918821193858514974) (lf 12819259547) (lf 12819259547)) (node (lf 2056403) (lf 950373881725190182) (lf 2056403) (lf 2056403)) (node (lf 8658067553) (lf 1153014971685601322) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 4630618117) (lf 3547567) (lf 4630618117) (lf 4630618117)) (node (lf 1026919682362613892) (lf 94568201322520) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 8486430125394151096454) (lf 138550143074428) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15503777959) (lf 1098994321514725456) (lf 15503777959) (lf 15503777959))) (node (node (lf 2885804043) (lf 3506557) (lf 2885804043) (lf 2885804043)) (node (lf 103915460059301) (lf 116559910174748) (lf 103915460059301) (lf 103915460059301)) (node (lf 131405532717255) (lf 1004393985495842824) (lf 131405532717255) (lf 131405532717255)) (node (lf 7047094321) (lf 6051198665889813790732) (lf 7047094321) (lf 7047094321))) (node (node (lf 1140973577) (lf 13087801518) (lf 1140973577) (lf 1140973577)) (node (lf 99517816152213) (lf 918828892587393054) (lf 99517816152213) (lf 99517816152213)) (node (lf 974919) (lf 122605479002132) (lf 974919) (lf 974919)) (node (lf 141303956300009) (lf 9445480653445977653284) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 12282159239) (lf 927836090902626320) (lf 12282159239) (lf 12282159239)) (node (lf 173731159187484) (lf 94569275064360) (lf 173731159187484) (lf 173731159187484)) (node (lf 8389369885) (lf 950373881993625642) (lf 8389369885) (lf 8389369885)) (node (lf 3211529) (lf 1044949469739221040) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1006706695) (lf 3359055) (lf 1006706695) (lf 1006706695)) (node (lf 819750800968704134) (lf 1116998270905679896) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 119310502109321) (lf 1135012671428460598) (lf 119310502109321) (lf 119310502109321)) (node (lf 1117020816129425576) (lf 639585917098639368) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 9887797105876965343236) (lf 107214061895704) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 105015105872015) (lf 954863182198259740) (lf 105015105872015) (lf 105015105872015)) (node (lf 53331750412305) (lf 1099000913752653832) (lf 53331750412305) (lf 53331750412305)) (node (lf 68727597867061) (lf 7231970430594467725324) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 114908697043081) (lf 927851487487967304) (lf 114908697043081) (lf 114908697043081)) (node (lf 34638441930791) (lf 95668115849246) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076798002143725928598) (lf 1004393987374891044) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2072827) (lf 1153011673150717988) (lf 2072827) (lf 2072827))) (node (node (lf 10671579283) (lf 105562780975120) (lf 10671579283) (lf 10671579283)) (node (lf 12953575607) (lf 927847087629516840) (lf 12953575607) (lf 12953575607)) (node (lf 827427) (lf 116011630624816) (lf 827427) (lf 827427)) (node (lf 3326229) (lf 1098982770468175928) (lf 3326229) (lf 3326229)))) (node (node (node (lf 40134925950981) (lf 3408225) (lf 40134925950981) (lf 40134925950981)) (node (lf 31339370061861) (lf 1116979577059786780) (lf 31339370061861) (lf 31339370061861)) (node (lf 15772246155) (lf 1117005970171428942) (lf 15772246155) (lf 15772246155)) (node (lf 16980467885) (lf 9445480638052814864392) (lf 16980467885) (lf 16980467885))) (node (node (lf 918828891648401540) (lf 12885188636) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 133602945179827) (lf 109957605818396) (lf 133602945179827) (lf 133602945179827)) (node (lf 114912791199888) (lf 1004410478438940684) (lf 114912791199888) (lf 114912791199888)) (node (lf 139104933028021) (lf 7674692289463813898254) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 46730922074131) (lf 783709907710050320) (lf 46730922074131) (lf 46730922074131)) (node (lf 66524279136281) (lf 9297978755151535980574) (lf 66524279136281) (lf 66524279136281)) (node (lf 1007709) (lf 1044957720103157796) (lf 1007709) (lf 1007709)) (node (lf 17249050813) (lf 1044926379994775590) (lf 17249050813) (lf 17249050813))) (node (node (lf 999903581552459918) (lf 819738698689249304) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 565315) (lf 105565197271092) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 1071972721737187378) (lf 1990851) (lf 1990851)) (node (lf 3211559) (lf 9003056046445689634876) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204359) (lf 3424567) (lf 1204359) (lf 1204359)) (node (lf 10773348921001831055364) (lf 774711505085333528) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8412670170696942895236) (lf 100067235856438) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449944167) (lf 1044951124644003900) (lf 7449944167) (lf 7449944167))) (node (node (lf 110511187435657) (lf 3408249) (lf 110511187435657) (lf 110511187435657)) (node (lf 163830118498314) (lf 109962706092060) (lf 163830118498314) (lf 163830118498314)) (node (lf 14832738501) (lf 113258154164302) (lf 14832738501) (lf 14832738501)) (node (lf 1076488969238724782) (lf 8560226073697495678984) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 113811198828687) (lf 918841536971112478) (lf 113811198828687) (lf 113811198828687)) (node (lf 33538930286613) (lf 783718704742727710) (lf 33538930286613) (lf 33538930286613)) (node (lf 121510330671253) (lf 950362884998135822) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577781943) (lf 9002857866071852417044) (lf 16577781943) (lf 16577781943))) (node (node (lf 954862087049461892) (lf 711647912404434960) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12013887643) (lf 954849988864278558) (lf 12013887643) (lf 12013887643)) (node (lf 2056347) (lf 1071979318001647654) (lf 2056347) (lf 2056347)) (node (lf 141304157634752) (lf 9445804915917683802154) (lf 141304157634752) (lf 141304157634752)))) (node (node (node (lf 9463472261) (lf 3260741) (lf 9463472261) (lf 9463472261)) (node (lf 10847144912192706764834) (lf 954858788715397144) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 44535120437257) (lf 954868686199095348) (lf 44535120437257) (lf 44535120437257)) (node (lf 8121032745) (lf 1099005866588143720) (lf 8121032745) (lf 8121032745))) (node (node (lf 13624254603) (lf 3441023) (lf 13624254603) (lf 13624254603)) (node (lf 11611234445) (lf 11677974556) (lf 11611234445) (lf 11611234445)) (node (lf 8191291231262545068174) (lf 122604673695752) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1990771) (lf 9445399575458545303564) (lf 1990771) (lf 1990771))) (node (node (lf 44533509398543) (lf 13087654014) (lf 44533509398543) (lf 44533509398543)) (node (lf 134702859460773) (lf 1135001674701570078) (lf 134702859460773) (lf 134702859460773)) (node (lf 1777863) (lf 950362885400789012) (lf 1777863) (lf 1777863)) (node (lf 9445854497302812360920) (lf 936838887815643172) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 3825410069) (lf 864790094165737488) (lf 3825410069) (lf 3825410069)) (node (lf 16980123837) (lf 105564794585128) (lf 16980123837) (lf 16980123837)) (node (lf 138553297895628) (lf 1071972721200316458) (lf 138553297895628) (lf 138553297895628)) (node (lf 3195149) (lf 1153055653616320560) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9597689991) (lf 3391829) (lf 9597689991) (lf 9597689991)) (node (lf 1035927981531652230) (lf 954846692342661144) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7969930299079227113608) (lf 1116992771199860790) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1925227) (lf 7674512142180183867400) (lf 1925227) (lf 1925227))) (node (node (lf 95117487743115) (lf 927848735823216664) (lf 95117487743115) (lf 95117487743115)) (node (lf 855780147877691534) (lf 100064014286876) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6510223437) (lf 950340894631034892) (lf 6510223437) (lf 6510223437)) (node (lf 112434676557187077582389300) (lf 9445669791436188024844) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 114358941237388) (lf 113262784675918) (lf 114358941237388) (lf 114358941237388)) (node (lf 105015642841255) (lf 7822230222052832739358) (lf 105015642841255) (lf 105015642841255)) (node (lf 5973385241) (lf 950357388916310052) (lf 5973385241) (lf 5973385241)) (node (lf 68727732084797) (lf 9445579732637779984420) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1269899) (lf 918813495263854608) (lf 1269899) (lf 1269899)) (node (lf 106115691307167) (lf 1135012670488936488) (lf 106115691307167) (lf 106115691307167)) (node (lf 942187) (lf 130856044576816) (lf 942187) (lf 942187)) (node (lf 3408159) (lf 1153035862406725688) (lf 3408159) (lf 3408159)))) (node (node (node (lf 79791760533807327459983364) (lf 3514795) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57728185999397) (lf 95668786233372) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535388872717) (lf 116561118478420) (lf 44535388872717) (lf 44535388872717)) (node (lf 15369609389) (lf 855758700152225800) (lf 15369609389) (lf 15369609389))) (node (node (lf 9961593097067841052678) (lf 112163272884252) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 12282388627) (lf 1117004865827602460) (lf 12282388627) (lf 12282388627)) (node (lf 696403) (lf 1071972719187050508) (lf 696403) (lf 696403)) (node (lf 139104664461525) (lf 6567779561946705330196) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 46732801187861) (lf 711647907975233552) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524279021593) (lf 927847086958428190) (lf 66524279021593) (lf 66524279021593)) (node (lf 614427) (lf 1153037514090479652) (lf 614427) (lf 614427)) (node (lf 115457138711704186634616894) (lf 1044926379994841126) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 2080612369) (lf 954846689523630104) (lf 2080612369) (lf 2080612369)) (node (lf 1613893) (lf 12886311008) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 116011093688376) (lf 7047258181) (lf 7047258181)) (node (lf 3162411) (lf 9445669818923978719294) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 90119) (lf 3326251) (lf 9003056057440805912656) (lf 90119)) (node (lf 1946361873) (lf 6198817661073102192664) (lf 1946361873) (lf 1946361873)) (node (lf 97926681115941660810297348) (lf 113261241172046) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1908965) (lf 116012436029496) (lf 1908965) (lf 1908965))) (node (node (lf 84122371432583) (lf 3178857) (lf 84122371432583) (lf 84122371432583)) (node (lf 57728185999369) (lf 918826688060915740) (lf 57728185999369) (lf 57728185999369)) (node (lf 12249052440094493458444) (lf 136352327778424) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 138554170245292) (lf 846751500763332616) (lf 138554170245292) (lf 138554170245292))) (node (node (lf 96216999387271) (lf 138551552344092) (lf 96216999387271) (lf 96216999387271)) (node (lf 33538930286643) (lf 1117005965339246620) (lf 33538930286643) (lf 33538930286643)) (node (lf 1744981) (lf 1153044109549633548) (lf 1744981) (lf 1744981)) (node (lf 9298276040563618382004) (lf 9445471637450629873684) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 99516071190675) (lf 900799095143366672) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819341491) (lf 105563720499230) (lf 12819341491) (lf 12819341491)) (node (lf 1810635) (lf 122606686961702) (lf 1810635) (lf 1810635)) (node (lf 8658083965) (lf 9445579733737291612198) (lf 8658083965) (lf 8658083965)))) (node (node (node (lf 873778601320824964) (lf 3178813) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 125905692598437) (lf 756688306724732952) (lf 125905692598437) (lf 125905692598437)) (node (lf 4899528711) (lf 12886327422) (lf 4899528711) (lf 4899528711)) (node (lf 16040927463) (lf 1153044112770859068) (lf 16040927463) (lf 16040927463))) (node (node (lf 7379454313395251101828) (lf 3187075) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 96218878664843) (lf 136350985551900) (lf 96218878664843) (lf 96218878664843)) (node (lf 61028331806735) (lf 116007604314120) (lf 61028331806735) (lf 61028331806735)) (node (lf 7449944145) (lf 9445804897225986129928) (lf 7449944145) (lf 7449944145))) (node (node (lf 7600842271574581174406) (lf 1135014319085289502) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 33538661720085) (lf 9150341752166807830558) (lf 33538661720085) (lf 33538661720085)) (node (lf 9003002018649834406036) (lf 1153044109683851278) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 70926621024313) (lf 9445804903823055896596) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 10671562903) (lf 864783497095872528) (lf 10671562903) (lf 10671562903)) (node (lf 1126004373065121946) (lf 86869875097630) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 8389402717) (lf 122606955397162) (lf 8389402717) (lf 8389402717)) (node (lf 3219847) (lf 127550328602672) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074117765) (lf 3424585) (lf 11074117765) (lf 11074117765)) (node (lf 127005338443943) (lf 810731502253277208) (lf 127005338443943) (lf 127005338443943)) (node (lf 99135754527527676485861384) (lf 900818887963639860) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136904835915945) (lf 1153055659186454644) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 13624500363) (lf 107212047613968) (lf 13624500363) (lf 13624500363)) (node (lf 846771849111306380) (lf 1116991671687872540) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 44535523156041) (lf 1004406080123928584) (lf 44535523156041) (lf 44535523156041)) (node (lf 16577880243) (lf 846753699786522636) (lf 16577880243) (lf 16577880243))) (node (node (lf 44533509398541) (lf 113262785462350) (lf 44533509398541) (lf 44533509398541)) (node (lf 1098981675319574676) (lf 900815593589506078) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1728663) (lf 1044951121959649300) (lf 1728663) (lf 1728663)) (node (lf 1153058410180968664) (lf 9002812838871671652388) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 84122707067016) (lf 900825488254631952) (lf 84122707067016) (lf 84122707067016)) (node (lf 139101174472885) (lf 864790095776350248) (lf 139101174472885) (lf 139101174472885)) (node (lf 1827023) (lf 1153044111562899498) (lf 1827023) (lf 1827023)) (node (lf 3162383) (lf 9445579740334361378866) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11208351879) (lf 3408215) (lf 11208351879) (lf 11208351879)) (node (lf 57727112241189) (lf 94568603435036) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663051) (lf 109964048465992) (lf 1663051) (lf 1663051)) (node (lf 2056427) (lf 7674584199774221926408) (lf 2056427) (lf 2056427))) (node (node (lf 112711552868493) (lf 107212987154460) (lf 112711552868493) (lf 112711552868493)) (node (lf 167129056083984) (lf 12885688348) (lf 167129056083984) (lf 167129056083984)) (node (lf 6510223377) (lf 1004396184787566604) (lf 6510223377) (lf 6510223377)) (node (lf 136905641320661) (lf 8560054940210190172174) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 3422773267) (lf 138551552344160) (lf 3422773267) (lf 3422773267)) (node (lf 1107986125593821334) (lf 864791194616905758) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14564368585) (lf 950363985986175012) (lf 14564368585) (lf 14564368585)) (node (lf 114852675792889672658288700) (lf 9003056033251550101540) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 33537050976269) (lf 79173293703184) (lf 33537050976269) (lf 33537050976269)) (node (lf 141300197744829) (lf 92367433236520) (lf 141300197744829) (lf 141300197744829)) (node (lf 1990885) (lf 140752454680624) (lf 1990885) (lf 1990885)) (node (lf 3178789) (lf 7674728343549600366652) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 548883) (lf 3309873) (lf 9445804950002544263272) (lf 548883)) (node (lf 303139) (lf 6715326495137909162008) (lf 303139) (lf 303139)) (node (lf 125908377215173) (lf 138550008840288) (lf 125908377215173) (lf 125908377215173)) (node (lf 2007269) (lf 130856044576824) (lf 2007269) (lf 2007269))) (node (node (lf 110511187370119) (lf 3482023) (lf 110511187370119) (lf 110511187370119)) (node (lf 128104447385737) (lf 1116985074618007580) (lf 128104447385737) (lf 128104447385737)) (node (lf 13758980293) (lf 927851480844189768) (lf 13758980293) (lf 13758980293)) (node (lf 8523735147) (lf 1152996279987929096) (lf 8523735147) (lf 8523735147))) (node (node (lf 113811198713999) (lf 107214061944862) (lf 113811198713999) (lf 113811198713999)) (node (lf 33538661834789) (lf 116556688949276) (lf 33538661834789) (lf 33538661834789)) (node (lf 102762089264516544363790356) (lf 950350790370050062) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8523817079) (lf 6936777493816350752788) (lf 8523817079) (lf 8523817079))) (node (node (lf 117108257235077) (lf 6198817656675055681552) (lf 117108257235077) (lf 117108257235077)) (node (lf 12685041819) (lf 918821191845249054) (lf 12685041819) (lf 12685041819)) (node (lf 2056415) (lf 950362886608748582) (lf 2056415) (lf 2056415)) (node (lf 8658083937) (lf 9445831935316424818726) (lf 8658083937) (lf 8658083937)))) (node (node (node (lf 4630585349) (lf 3326269) (lf 4630585349) (lf 4630585349)) (node (lf 125906229502117) (lf 819749700382408728) (lf 125906229502117) (lf 125906229502117)) (node (lf 15503843527) (lf 136351119769696) (lf 15503843527) (lf 15503843527)) (node (lf 16577847527) (lf 1153044113307729988) (lf 16577847527) (lf 16577847527))) (node (node (lf 1138699) (lf 3416479) (lf 1138699) (lf 1138699)) (node (lf 11745452171) (lf 100067235512348) (lf 11745452171) (lf 11745452171)) (node (lf 100949364644900102929432590) (lf 1004384089891045384) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449747505) (lf 6936615359831718608908) (lf 7449747505) (lf 7449747505))) (node (node (lf 1140973581) (lf 13087637600) (lf 1140973581) (lf 1140973581)) (node (lf 103915996995749) (lf 819749700785061918) (lf 103915996995749) (lf 103915996995749)) (node (lf 729159) (lf 950352989795991572) (lf 729159) (lf 729159)) (node (lf 113643749955258445145505848) (lf 6936723459416915230756) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12282159251) (lf 95669055520784) (lf 12282159251) (lf 12282159251)) (node (lf 68723570810909) (lf 95669055717416) (lf 68723570810909) (lf 68723570810909)) (node (lf 6241820701) (lf 950363986388828202) (lf 6241820701) (lf 6241820701)) (node (lf 3293443) (lf 1044938474622779440) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221798021) (lf 3440973) (lf 13221798021) (lf 13221798021)) (node (lf 127005875364007) (lf 819738701508034584) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107132035269) (lf 98964503003188) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108474212521) (lf 6936606350433440595976) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 42333143965709) (lf 107212048171024) (lf 42333143965709) (lf 42333143965709)) (node (lf 105015105904783) (lf 900819985864507420) (lf 105015105904783) (lf 105015105904783)) (node (lf 5436465225) (lf 1044957718224109576) (lf 5436465225) (lf 5436465225)) (node (lf 68727597867123) (lf 936825693676175372) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 79724190736521) (lf 136352529645688) (lf 79724190736521) (lf 79724190736521)) (node (lf 1499191) (lf 95668115603486) (lf 1499191) (lf 1499191)) (node (lf 2023623) (lf 1153037513016737812) (lf 2023623) (lf 2023623)) (node (lf 8523833451) (lf 936838887815708708) (lf 8523833451) (lf 8523833451))) (node (node (lf 118757524684936) (lf 105562780729360) (lf 118757524684936) (lf 118757524684936)) (node (lf 1564735) (lf 864791195287994408) (lf 1564735) (lf 1564735)) (node (lf 843877) (lf 116011093688368) (lf 843877) (lf 843877)) (node (lf 3195157) (lf 1044938474622779448) (lf 3195157) (lf 3195157)))) (node (node (node (lf 7305658333200028598407) (lf 3440987) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31338833174537) (lf 900806791724777500) (lf 31338833174537) (lf 31338833174537)) (node (lf 15772262603) (lf 112163071967308) (lf 15772262603) (lf 15772262603)) (node (lf 16040943819) (lf 6936723444023752441864) (lf 16040943819) (lf 16040943819))) (node (node (lf 7527046280383705464964) (lf 13087653916) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 92487031301390908245950482) (lf 918844280247222300) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 114912724066449) (lf 950362884863918092) (lf 114912724066449) (lf 114912724066449)) (node (lf 134706483601589) (lf 936826793187737614) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12013723795) (lf 684626310076760080) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136309) (lf 7822239229252087496734) (lf 66524279136309) (lf 66524279136309)) (node (lf 14564270233) (lf 950373881590972452) (lf 14564270233) (lf 14564270233)) (node (lf 16980599029) (lf 91263223595046) (lf 16980599029) (lf 16980599029))) (node (node (lf 86441664369572064459407374) (lf 94568200765464) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 140750441922748) (lf 11678351456) (lf 140750441922748) (lf 140750441922748)) (node (lf 1892547) (lf 1004410480989077554) (lf 1892547) (lf 1892547)) (node (lf 3309861) (lf 8781587031169715273788) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204357) (lf 3277107) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 9150296712871999160344) (lf 1351717) (lf 1351717)) (node (lf 8412670172896167502018) (lf 105565197287476) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443547813) (lf 950363987596787772) (lf 16443547813) (lf 16443547813))) (node (node (lf 92919001325701) (lf 3342709) (lf 92919001325701) (lf 92919001325701)) (node (lf 127554691580040) (lf 98967589650460) (lf 127554691580040) (lf 127554691580040)) (node (lf 114912724033677) (lf 927853679867445324) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407143362735) (lf 9445579717244617195528) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 96217938911367) (lf 105563720015902) (lf 96217938911367) (lf 96217938911367)) (node (lf 64324987412517) (lf 1135043453861691420) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311307415701) (lf 122605076348942) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712130791) (lf 1098959680723943444) (lf 16712130791) (lf 16712130791))) (node (node (lf 954846693886673028) (lf 6715326490739862650896) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 16845889715) (lf 9150512888952648220702) (lf 16845889715) (lf 16845889715)) (node (lf 1728667) (lf 1004417077253636134) (lf 1728667) (lf 1728667)) (node (lf 8658034785) (lf 9002857878166480322602) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 2483200005) (lf 3178821) (lf 2483200005) (lf 2483200005)) (node (lf 1026919682631049348) (lf 1116987275789402136) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1646665) (lf 864791196093300788) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266164902) (lf 1153044114113036368) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9597722763) (lf 3359103) (lf 9597722763) (lf 9597722763)) (node (lf 95119232770189) (lf 11677728796) (lf 95119232770189) (lf 95119232770189)) (node (lf 113813078204559) (lf 950352988990685192) (lf 113813078204559) (lf 113813078204559)) (node (lf 8657707057) (lf 6124985642184786214924) (lf 8657707057) (lf 8657707057))) (node (node (lf 26939175854089) (lf 112163273687116) (lf 26939175854089) (lf 26939175854089)) (node (lf 134702322573477) (lf 954857689606422558) (lf 134702322573477) (lf 134702322573477)) (node (lf 103367511432038938879508502) (lf 950357387842568212) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 141303956283625) (lf 9445498667844487168036) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 6715326495144419672198) (lf 94567664451600) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1423205656064065564) (lf 1116987276863143976) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 14832804045) (lf 1004417077522071594) (lf 14832804045) (lf 14832804045)) (node (lf 3227913) (lf 1153035862406725680) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2617319431) (lf 3440975) (lf 2617319431) (lf 2617319431)) (node (lf 1035927981531660455) (lf 954846690329395224) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 128106595131529) (lf 105565331111990) (lf 128106595131529) (lf 128106595131529)) (node (lf 1049465172316979368) (lf 6936615357632695353352) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9887797112474236461066) (lf 878300893584719896) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 131404458746023) (lf 100062001020956) (lf 131404458746023) (lf 131404458746023)) (node (lf 5436465169) (lf 1153037512211431432) (lf 5436465169) (lf 5436465169)) (node (lf 66528306044981) (lf 7674692288364302270476) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 79724123619464) (lf 109964249792584) (lf 79724123619464) (lf 79724123619464)) (node (lf 34638307680295) (lf 6715425577628246376478) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510288981) (lf 950352990869733412) (lf 6510288981) (lf 6510288981)) (node (lf 2056435) (lf 7674692301558441803812) (lf 2056435) (lf 2056435))) (node (node (lf 10671579275) (lf 7527172381168909221904) (lf 10671579275) (lf 10671579275)) (node (lf 12953575599) (lf 954868685393788968) (lf 12953575599) (lf 12953575599)) (node (lf 876647) (lf 122608700391472) (lf 876647) (lf 876647)) (node (lf 3375389) (lf 1153029265336860728) (lf 3375389) (lf 3375389)))) (node (node (node (lf 40134926016521) (lf 3440993) (lf 40134926016521) (lf 40134926016521)) (node (lf 26940786647049) (lf 1134993975837704220) (lf 26940786647049) (lf 26940786647049)) (node (lf 8634004080183119200394) (lf 116561118232660) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15772262573) (lf 7674611221371986198536) (lf 15772262573) (lf 15772262573))) (node (node (lf 1171471) (lf 12885450780) (lf 1171471) (lf 1171471)) (node (lf 12148170899) (lf 1135017065582231580) (lf 12148170899) (lf 12148170899)) (node (lf 114912791167120) (lf 1004417075508805644) (lf 114912791167120) (lf 114912791167120)) (node (lf 136905641205973) (lf 9445579720543152078862) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 29139004497941) (lf 864774701002719248) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339638497305) (lf 819742002056183838) (lf 31339638497305) (lf 31339638497305)) (node (lf 1007699) (lf 1071972720797663268) (lf 1007699) (lf 1007699)) (node (lf 16980549821) (lf 1153012772662280230) (lf 16980549821) (lf 16980549821))) (node (node (lf 999903581552427150) (lf 105563317043224) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1614019) (lf 98967590010932) (lf 1614019) (lf 1614019)) (node (lf 1089999768121016514) (lf 1098994319501459506) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3227943) (lf 9445777904215524180028) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1597575) (lf 3506487) (lf 1597575) (lf 1597575)) (node (lf 88255274414891845003001860) (lf 783718704340074520) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412670172895966150788) (lf 113262583988302) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274535) (lf 1044957721713770556) (lf 7047274535) (lf 7047274535))) (node (node (lf 110512261177481) (lf 3424633) (lf 110512261177481) (lf 110512261177481)) (node (lf 163834346430498) (lf 112161729380380) (lf 163834346430498) (lf 163834346430498)) (node (lf 13758931085) (lf 1135043453861691488) (lf 13758931085) (lf 13758931085)) (node (lf 131407344681134) (lf 8781587002582412951560) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 6420178585566483398790) (lf 927848736225869854) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 64325524332597) (lf 6641584558137745408030) (lf 64325524332597) (lf 64325524332597)) (node (lf 134705007206549) (lf 950363984509779982) (lf 134705007206549) (lf 134705007206549)) (node (lf 2039929) (lf 9445579723841686962196) (lf 2039929) (lf 2039929))) (node (node (lf 954862087250813060) (lf 9150296708473952649232) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 16845791403) (lf 9150539910550412492830) (lf 16845791403) (lf 16845791403)) (node (lf 9224371956932425629850) (lf 1098994318696153126) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17249042624) (lf 9445831937515448074282) (lf 17249042624) (lf 17249042624)))) (node (node (node (lf 10000343173) (lf 3293509) (lf 10000343173) (lf 10000343173)) (node (lf 10847144904496058220550) (lf 95667712950296) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 57729259970569) (lf 105565196648500) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047028777) (lf 1099005867393450088) (lf 7047028777) (lf 7047028777))) (node (node (lf 10403045515) (lf 3473791) (lf 10403045515) (lf 10403045515)) (node (lf 103915460010125) (lf 819754091852234780) (lf 103915460010125) (lf 103915460010125)) (node (lf 8781650092566125297806) (lf 950357387037261832) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7852679219) (lf 6936714439023520940044) (lf 7852679219) (lf 7852679219))) (node (node (lf 1140957193) (lf 954870335466537012) (lf 1140957193) (lf 1140957193)) (node (lf 134702859460757) (lf 94568604221470) (lf 134702859460757) (lf 134702859460757)) (node (lf 2023641) (lf 950363984912433172) (lf 2023641) (lf 2023641)) (node (lf 1153058410315284712) (lf 1044925280483147812) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 31337759285257) (lf 810727104206766096) (lf 31337759285257) (lf 31337759285257)) (node (lf 12685058221) (lf 900815594260594728) (lf 12685058221) (lf 12685058221)) (node (lf 794719) (lf 1071979318270083114) (lf 794719) (lf 794719)) (node (lf 3244301) (lf 846774590507515954) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10134560903) (lf 3424597) (lf 10134560903) (lf 10134560903)) (node (lf 1384489) (lf 1116976278525444120) (lf 1384489) (lf 1384489)) (node (lf 8560226109437932765320) (lf 1135007169977778230) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8255299691) (lf 6125057697579801018376) (lf 8255299691) (lf 8255299691))) (node (node (lf 112709673787531) (lf 954870333587488792) (lf 112709673787531) (lf 112709673787531)) (node (lf 1071961176664260774) (lf 109964048269340) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5436448785) (lf 1004392886252634124) (lf 5436448785) (lf 5436448785)) (node (lf 112434528969722038816768052) (lf 9003056020057410568204) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 114358941237384) (lf 116561319559252) (lf 114358941237384) (lf 114358941237384)) (node (lf 135801968418983) (lf 810734800788160542) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510288969) (lf 116009483042852) (lf 6510288969) (lf 6510288969)) (node (lf 70926889558077) (lf 8560145024297365651492) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 33537051025421) (lf 927820694518611984) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819292335) (lf 105564391587880) (lf 12819292335) (lf 12819292335)) (node (lf 942147) (lf 130856849883184) (lf 942147) (lf 942147)) (node (lf 3440927) (lf 1099005860212703288) (lf 3440927) (lf 3440927)))) (node (node (node (lf 79791760605864921497911300) (lf 3162467) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727112224777) (lf 810740295393411100) (lf 57727112224777) (lf 57727112224777)) (node (lf 51132458639373) (lf 136352327729248) (lf 51132458639373) (lf 51132458639373)) (node (lf 16980222125) (lf 936823494652854280) (lf 16980222125) (lf 16980222125))) (node (node (lf 87420906365067) (lf 113262784528412) (lf 87420906365067) (lf 87420906365067)) (node (lf 16308953267) (lf 1135019264605519900) (lf 16308953267) (lf 16308953267)) (node (lf 1745107) (lf 1071979316256817164) (lf 1745107) (lf 1745107)) (node (lf 139104664330421) (lf 738671706507608084) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 83417800140907063963435012) (lf 756683904920027152) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11511025036863824265240) (lf 954868684722700318) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1007643) (lf 1153044111160246308) (lf 1007643) (lf 1007643)) (node (lf 115457138711704186097745982) (lf 1098969576328593446) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 6509813789) (lf 83569326391320) (lf 6509813789) (lf 6509813789)) (node (lf 46734412161093) (lf 927851485944463432) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258149) (lf 122608163455032) (lf 7047258149) (lf 7047258149)) (node (lf 3195179) (lf 9445669822222513602628) (lf 3195179) (lf 3195179)))))))
set_option maxRecDepth 524288 in
private def p30763 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xedc3ad8613176609a4738862d0cae10dc203883b0f5620a41d84bb38096013c5d9822d14fd2ece5d986870b6e14aa0c1c04b009e0a0c3928bc9045a060a5e4cbc920ea2f32859c1811d26416c72980cd0f9a0ae473b821321261ff43d28827215f07941d847c18c5a096c32a806b00da1cec39a85548f5b051406843b78c26416c72981811d262ebc75080cd176e42bc3e6823505720cd473b8e5d042602cc0f38031076e209c414882b0f4a1eac3d687fd11261f0415080d90bba11e437085070a163a6c858c3f7083d42be82d8e5303023a4c5d78ea1019a00a4027804b1d3639741fa81e70a160edc41487ab1076224c20386e3086e1c7c39286591d392ede3098181175e3a145db87cd0462012c1a34bb7842a060474980cd05722edc73b508180da155244ac6270ca920f641e88891129416e02382c30f992ede849908107651f36309823283032ebc7508e7f1992416c19d8e5d1d12060402382bf0466418c3068e9b1d3a142c141872503072ecc83a8bb68303416c744832f1d0a0cec72e8baf1d42033472980310582418c74d83f50c02142c857840908f20604309866b07821a220c0ce530582418c74d8baf1d42180482d833b1cba00c41fa850b019a0cbc7428e89215e10240b186bf1cfe39dc85887a50f9a2024448818103061b7c067837d05cd42c682d832f1d0a08543fe9088a15f058c35f8215106e20f43d287ad10221f4c44a82ef0dbe0dd40c0505b8c260b041184baf8c2e416c5d78e93067a0ad41184bafa0b60ae45d750ad80ce0962855c7bd215322a44054baf8c2e0334118823306820cdc01480471cba3a247428e5303ce08540b183b1104e20a43d287ab10221f44175817f06a20dc474c8baf07ae2ec282dc617019a39dc109905b046208cc1a0833d008e397474990831ca5416e1618e5305823a4c73b8213019a42a41a0905aa1530b0c72982c11d2639dc1098617019a08d4025905ba1063972066d05b0199429e2f087f51152220284cc8a70fe5416e1828213042a39dc74290a71d12416c11382b51d260c7418f8e5d1d421b1415582ad07260e7c1ce9098a0b73a2410a8e85042639dc182905b1cba012c11b86171d420e3418f8e92a14f084c73b8305211f184c15c8230819b0c140668613046208d4160804b1d26423c72e50a5809e186411a47f78f561fda84dc807110b17843d88884819b033474283051d120c1c185830d1d263974750804b0c2e415e1608236a09f012c1c1c617046d033618290571cba012c82c8e8920ae397418280cd202e1b14750831f2119033684d8e77044e415c72e816d0096097c1828e7f069e0bfc84987fd0f4a20244108827106e0b041618e931ca60c7c75082e7019a1c7c1c181b90329100e34083b58cce19a42cf40cd9cfe412c38285070a421dc41da8e9b1d46033c06683f50d661ab42018e9d1d3e10dc82750a3880e3a6a850c6a91d3e4276332869aa137415c72e82b51d26089c1c9839f073a0aac156909d0d8a426a84fc7f3114e202284ece93060a426484dcea1063e3a2284cd01702da012c6648ccb212e0fec2cf851f0339425e2fb802704a617dc013871d036a0da282bd05720b639da847c31d1d11415e1829057069e423c84a8ea1064a3a2284ac6170d8a08dc00b8302876b1d6c1da5057a0ae423e8478e88a1274224848c2c31ca5423e18e908d85823a4a845c7730e6e1c1282bce89063a0c9474990571d414226059829ca0af097c18286170d8a08dc00b80190052011c02783031ca63a6c05983f5053a1ff43ff87a50f4e1fd48448e710516090c74e85fd17da415c1de84790d0d422611e861b0c4a17dc3328e9ea10f1fd4842c8a90ffd0bae0b182ea902f1eb440b508383ce02cc1d8829d210341cc413507f914e208283ed0730f7541ee1fb804f0c32106a83cc5070a163a6c83bc3f7009e186420e50758ad214a2839c8a70ff941c63fa88a9102541be10a800900a60bbc1a7825aa0db0024177506b80360aca834c54106d11f0e43887c2a0cf1efc832c8991075418e0278619046541862858a32a0bf0d4c744505d91321faa82dce89063a0c2c749838d1d0941663098236a0af1eec41b80d902fa102282ac7ab11061782829ce5b1d3e030433882b28d170b14343c6870bca1a2a828c21300b208fa3edc8b90fb5413e3139022a09b182c32941278a6e1f7c4508868824b049400d8126a0971b1419b87089e370dcc1be8a4a9e073c6c781832b1eb13c6e194832d1e35412602b861f047d300e5db863f1805411e14b82910c1a194a822c0c30b3d212631886650d45196e44788488cb3196c2f186588d3f171c34f5043859a4102229c45308921552820c6710d39375e6eb8dd50aa940fe1d4903d8eb21d5c2fb503b83ae009a232c42b085a097222fc4650a7a117a337c3f70a42185420f466d8cde19b42cf50398ade073281bc56f039d40d643a9033915e2172818c8af10e940be23984c2a05b06440e6502b8b8e10a423684e9097940a615282e28d431d5415283c3074d1a7e21484c087471a842f5869e83a315c40e741c783a215040e343a1874616741d05027835a07540fc502585b20972811c6090ca5408633a867b0bed407e0ec81f2a03b2954629836d1881406e72e81bd1d1102f605c80bd0b3d4066109829ea02f05b41815015841e0872809c04501d9) (ReplayFast.packedGroup 6 0x1b8645487bc8d7b060414b86270446176c00589af1ce239dc12f80cd1cfe1ff43ff87a50f4e20243fa90511cb60b9c09587aa8bb71b8435e87fd0f4a20247448e710bb60d5474c83531d0a0d3c0c086e10446189474f861b0016097c0668e7f05ce04ac5db87ab85b6305c862801d07b2047a2edc1810dc239c44d78e770426097c2ed8007219608ea2edc1810dc2088c1128e710c36176c2eb85cf1d12002c4d78e770426097c06687ab05423a143fe87ff0f4a1e9c41088370fea08ec000805317d60e041bf8e5d0e3e06e40b6819b208e009c283843707ee428a5f5c173135e39dc109818104be175c15087fd0f4a208474480cd219d1b8673886251d3e186c2ed85d70b9e060414b860d1d1226bc73b821304be03343708029008e013c02582291ca626c474d8e5d17d202cc16d87ab05423a6474287fd06aa1e94410883707021c7c8238437080e141c285904b1d411b862eb89af1cee084c370829e976708041bf46e19d121b840c082970c1a08dc73889af1cee084c12f80cd0ffa1ffc3d287a710421fd41bf823b000e1eac742833520351b860c082970c1a08dc73886251d3e17642eb85cf1d120d4c8598e851cba0cbc19b8e930dc23a82441c5bb0ef11b864d78e7704260334841829f1ca61ff43d288910dc1002e5f585d911063a1400580151ce2060412f8e7f052e183411b8335065e0cdc72e8e931d4241b43fe87a51012209c44882e717d6173c3128e9f219a396c0988e530dc303343328bb317921b82866c0cd016e394c846c1e707612fae4418e85002a002c0c082970c1a08dc19789af04be41b43fe87a50f760cd472e8beb1ce239dc8288e5b016e0eda836c0af135e39dc82fc21305392fae4418e85001602bc00a89af1cee084c06687f30fea1e943d387bb11221ffc15085d10bba19743098237066a0cbc19b8e5d1d422f241db8bb30dc1220e05789af1cee084c44187f50f4e1ffc14e4883815e1eac4d788828f5726bc7388e770426060412f80cd0bae176415087ff10021e9c3d58e890fea205482f400b935e39c473b82130302097c066800b1d0a1af43ff88010f4e1eac3fa881517d61764744905f86a641b411d4beb935e002c74286bd0ffe1e9c3fa88839ce239dc109818104be417c11e46bd935e39dc1099092883f20043fb90508017423416081810446089c5f580af0046008400a89af1ce239dc109825f1992332c866823d047e41441a7800b1cb60c0c06180bf0eae0e9c2f886bd0d8a167c14e82db1d42200474f87ab0cc2220c2f086011d361d7c20f85b90d0143364d78e770426432e3fa87a70ffe424a846cbeb015e26bc7388e770426060412f8e7f0bae186c31282a11d3e1ff43d2880905ce0b0c3328e530262396c08a8698982b05141734beb9d1206045f58223135e39c406690cb1d0a0d4c60a908d075a305c1ea83a0a19706045f58223019a43341608c171d2606041118227015e008400a89af1ce239dc109825f019a332466581dd053a1ff43ff87a50f4e209c3fa90cb047a41441a78e5b060602dc06185f10eae394c2cf90830d0239742db819ca19b06045f58223044e39c4066861b0c4a3a7c8668e930776305a867d01b06fd43364d780cd075a305c011802103ba40f41d383d5218b0c0c85cc5f10d352fae0578023135e39c473b8213030203345f4822b053a20043d5881517d6176430d86251d3e3a2485f8e8505f2414e33285f697d702bc4d78e7704260a743ff87a70fea03345f48e710302097c11e90511cb602dc8598e5d17d63a4c1979052a1670cd4829d05f1d092fae72989af1cee084c0669082935f0ae473f90531d322fac73882c9216602ec0608e5302b6396c09889aea1672fac8668e7097d7414c74c8e8917d60d4c1c98e8497d708448298e991d12060412f8beb059e396c85987f30f4a42e25f5d0531d320ae45f683d517d5414e15c8e890302097c85c87a50fe64314738821106aa41d411e823b0c4a016482950c5a19a02ec06090c4a19b06041458e9d057239fc3548e9f219319ac16682b2a18b394c0c0828b1d3a0ae473f8e5b02b604c486289aea173209c0c090b904560ae4066866b0d061d6c1e090c8a18f04c417350b985723a240c0825f019a42e4863828b0c1a39c411b804713620b3c74c907517ea1fcc3d2866b104e1a0c865c75b019a0ef4864c3b31d2526c672980cd1cfe396c0ad81311361431e85c81811cfe3a7414b90c5859a2f3285cc2b92172430e33582b2a1730ae485c50c18c4e1a6a85fc21106a60bb2859d07500b23a64859823ea17b1fcc45390bb90120b9a85cc01520b142de3098682a16b084411e823f06ae016474c82cf1cb542ce31282d11d3d41d61088355047a08ec31280591d3e0b4c72d4bcd8d523a7a5e4c75b0d052ede09d8e5a9767141c2858e9b175f0fdc41dc49f083d10261fa86010a161022408c04b067608da3e0c5670a4d1d7e24e848f0b3d17563d2881105dd060e453881083033a240c08e93175e3a840668cc91996416c7298613030617442e985d50bf6180474e8e9b20c6429415c8e7701660a843fe88010f4a1eac3dd8815076e397419a8e85176e1d7c1768ea3069e0d4c3e08e70876f394c0598e931cfe079c01887ac8307332473f80cd175e3a84859804b1cba013c74d850b03063a7482d8e5303023a4c0f383f50052)) (q (ReplayFast.packedGroup 6 0x20fc41187e7114e1fcc1cf839d1992332c74f86a90cd63a7430386810d0611e45db875f054a394c74d803302620fd430284051cb610dc14f8e710c5a0a74329834f0e3e0e0214fc3550c4a2fd214ec62d20f100367448e7f0016399c13a820f001a0cc474983970fce229c3fe8813053a0a7c73880b50cba18c472d82d90d350cc673f800b1cce3a2413a820f1992332c1c8838f10760cc43f387e9114e22a43fe880b21120b9c729812b176e0b14078483b9cfe002c7338e8904ea083c6648ccb060a0c841918e5d1d42221c41d821d0fce229c3fe9089053e394c32e8bb7058a1ddc30786889077002c7338cc91996420a006ce7f0016399c744820f1d3e198414f880111321fac35486ad1d3a3a8c30383971d260cc41828323001a3a8417f908a86630e5c7498e890016399c73f8275066241fa1cbce890016399c73f8275063620ea07ace890016399c73f8275041e0e4c1c38397072a39dc749831b10761f9c45387fd01ea3a7c330829e81eb3a240058e671cfe09d4749831b1cee20ec3f388a7041e03d416b88131ce103d6744800b1cce3a4c18d8e7f04ea20ec3f5889910520ecc3ad87e7114e1ff46648ccb179a19745f480f5176e0b1a5e6c00b1cce39dc107829e81eb19745e6868281e303c400a80f4801b3a24005800d1ccd424e2b68554a12315c40e650838c0a3a6c026875f0cdd41fe0058e67041e086c10c8603110e3a82006c321064639740068ea0a0d718c4338906b04b90cc60058e67041e0ccc1988ea11cba180c01b821ea0f3019c12e506d8fd6226441490ae8f7b19843de50598cc20a8241dc00b1cce083c41d504b80b2083c825823f0b9e175c10d8bf10541412e10787f30fea229c45487e70ffe086c2e882a0907720bc10c883b1d412ee65dd82f317714096032855490572224415501b841627da150c0b505411ef631287bc982f15b4328874297eb083c131823c97e711e406a4bf1a0e61f9a5f5c871107d2fa63ad8681179b178c34d4bc9a1321f9a5dbc4910942167a4d8c16d008a06524d7c42d004d24b61fa850b080d1ec605a87b0912f198480c48878016399c014803b006e3a6c72e852102da067241dc60f0016399c014803b006e00cc74d8e5d1ca60fdc290883a905f083c30183290435209e058813101a1204e3fe87f3053e0a742eb8007047d1ec6107829c8f57159c2aa47a59cfe09d474447478c12195a35ec04d0a42067230ec00b1cce17561848e88830301b412d40cd809a19ba006c6c5202d002e73f818104be26bc73b821300160a2c74e800d21261ff43d2880905ce1aa474f86310586394c0988e5b05b24282006c00b135e39dc066800d0cc23a7c30985d5046e011c4d882d917d1175600589af1cee00343308e9f0c6219742eb8e890c3a3a4c1978e850baa0d4474c864385ae1a6a30ec00d0c2619742ee85d10302002c1458e9d1d12033473f86b30d063a8c3ad877107663a8441787250dba1ec444b400d801a1af4749400d8302002c1458e9d001a187474f80cd0c862fa416c89b1008e4162321c18100163a241458e9d067a3a84392832f1d0a003430e8e9f0c863a6416b8bf10e7e0f9c5f6473f8e7e14fc3a3464383023a244d78e770426097c0668351053e0e0483f87fc801b1af47498643065e003474246438302002c7448e7f0f563a644d78e7705163a74109825f019a2fa41218bf306a23a1484a8ea1053e2a5c39287fd0f4a202441082e7040e0e122eac9af1cee084c066833b067a397475081630d7e175432147ab80161af474983871d0a06041458e9d019a39fc0068be905ae2f32006c18100160a2c74e89af1cee084c19d833d1cba3a8435f85fb0c861e943fe887f054200342f046438302002c744828b1d3a1c942fd825f019a221c44886430dbe10dc83c47a783ba076c01346bd9cfe0604005828b1d3a26bc73b8213019a0a7c3fe87a5104e0ecc3548e9f0c2619945e445db8c62019c81243b78426420a075c053004d002e4d78e711cee084c0c0825f019a3a242ed800b1d0a0d4c11e87f50f4e1ffc40990bf0bba0a7a005c5db1d1226bc7388e770426060412f800b1d320d5411e87f50f4e1ffc849818104be26bc73b82131ce2176c744800b1d320d5411e87f50f4e1ffc3f987a5104e0a5c30680cd01d60cbc749829f076619745e440eb8302097c7448e7100163a641aa89af1cee084c2ed823d0fea1e9c3ff82970c1a08dc02390891ca5002e35e80cd01d60cdc00540eb8f562fd2005cccb03020a5c306800b0c4e199435e8683125a1a142dd838701d60edc3bc492d8b321d442fb869b0d320fe416d84bc876f0a5c31390c10f321a6416d902b208d03ae35e8181052e002c3068665019a189c5fa892d05f217da005c6bd0bb6060400589af1ce239dc12f80cd1cfe3a7c33083870f7a1e943dd880905ce04ac1db80eb17e90ede74f8e7f135e060435e825f1cee39c42ed86610f7a1e9440482e702561eec066838700161eac075c229066a397407583b68f7b084c3f987fd047e001c15047ab87ae2fa235ec5db135e39c473b82130302097c35e8e9f0cc21eac11f800705421ff43d288090302097c73f82e70586051472947ab935e39dc74f866104261fd43d387ff054202cc84846bd8302176c4d78e711cee084c12f86bd069e432c11e46bd935e39dc10986bd2125) (ReplayFast.packedGroup 6 0x14de450853690d3228444f484d915e21a2420c8af109920ce41988408f9721c43e547b990e21ee2412c88910491f4e44487d28bc3229c2f047c7914e1f1a2f0c87f0bc121ae44085e08b0321bc2c0486990da160229bc8690a6d219e43585368f53219c29b40118f52004289fc61f0483084412050a18b7e4282845c60921152fb62b385b717d944f60d381f28f03170c3c050f38b7243ca89dc5712215444e2b79112881300e4204505984264162821c631208540be2e3902e882f0fdc20b441d87ee1072365c5030d9505c628281708a5713fc295452589fe1492294c4ff0a5111de1fd847688330fdc20c441b87ee106a25ec5c7097910d61fc8434897f171c25f44bb8b8e12ea260c5c70981130e2e384c2a27306ac0e841f78b9207da0f8c5c903e107ce2e481f2a1cf0f8487350278b92409a89bc1a5039107e62e481f8a26b10ac2aa5133885213b4231513188d21202897ca1d004d44b6085912b83b20f8c0fac5c903e9434e869872ca25300f405151278bda1952879c4ff0dfa43ca892c5530395448e2e384290aa94486192832d1e95447e0e581cf0312435a50ec5c9143944761fe845c976711342aa48b58a163782431c6db1765217e04e8853834e40da287c55909fa16d41ff88530a1e218c42f887d114222d4427876903ca1222429c5b503c607843b48489116a21f44294bb389fa16d41d78bb2a1ef43dc45a511b8c1a195a5d9c76702fa2eca88cc70f0f0a1d2c2da83af0daa22b43b350e38322438a88bc4cd21fd1d4e3a987510bed211e4508846a22b17dc37887150e79444e0d3809d039122e6397889b116f22e42e188b70ef9205644c8814a2231fac397510f8e32443637a8740a2171c643a251098dea1cfa883c3730e221cba862c56b218944160658486a2070394013452389fa143a207c52317da103c34251018c7a3ee2800c3ff200143fe21184449d4315a475050fd8e8a18ac2aa47af802221c43d750c58dfe431287dc6070bed149e27f85b90a4d2ff60ee84710b3d28c65fe81ff146143e62a881c8a1ef21f4431485591722152598c75507821bd43bc4a3194622cc2750c4ff1d4139fe27e855b02fa1b642d7851097db13fc73f439789fe0e5a446c88f111928c65fe8bed0c3a28c287ac5410aa61d025f6c3e317d943ce20785228f8313fc2dc86ff0f813a863798ea08c3b172430e501f8b92407a862c4ff0b724312878c1a70b9207c40e781cb01fe061c86b4a31841228c2877c29b075143b627f90c4915b1cb41b1c363115943ae86c872ca1d3064c0c58026a1cf17240d981d903f14396236859ea1b7062401350a98b5a42a21b1c8af11390d861b0855306c542a63a584fd0ab61b4c86d507fa0fe1ca23ffc7ff21520b9a871c1ab21c315ac0e550df89fa1b4c28850dd813a40da86dc51110c621f445a8762a1b340cc44e50d78122021c01348878b92221a86ac74b17d1206e45c881aa1a7332444d48659172219429b45278ad6149a868c8bf10b3223c42c50cf878e0fca866c55b0b6a13f4369876703c61442865c1a7206143160c88526a16b1594859c63b0e5d428e1798346a143157c27085cca12b140c2cf50898c5a195a841c0bd004d41fe29a8444a0f31c643a04e99877a3a6283ac60d046140c62e483d9203d3a862dc85269d3f043c81548358d1a0b8a3f2c8350fc93a762ce8778903b228440e4e9b8e2e1c542fb4e998eaa1de2449c89911253a2627f85b70a4d3a1627f85269cff102c2914e7789d611b42514e718196055a733c4ff0a4521ee43e887a815b19942ea40ab8156004c0564e5d8c4e396e30386568dd31ba437c85f6976b0bcc1d04b1b85e60e9253dc57103951fce2b887f2943b075c07f81f090bb287453d483b9076217250ecbb5143a2c6a729c873199322e445b4bf585e60d925d8c1d90b92407c1d281ad03660c0a50ecbb5143a0f645d84a1d8b92187450e820914f52fa62e1871307a21df25e6c6450c6d2ee645788ac976722c45d98510976f111c422c85d115e211258dc1ff163520c62b888309767228442f488787c206cc80f483f915a20ee45788ba9063069c0e54813a06222b23f9c1ab03951bc637286f10bed1f8e43e87e28fb322bc3ec47eb90f621f445247bd8e961d9a30ec1a7203d0f4e2b48740843b00ec10e43978b6e102c29243318c6a18cc2aa41818c6a060207ac06104b1003630e80f51cfe0e5c74c800d1d0a002c7338e8906a209d419887e70fd2229c454883110462ecc1e9461d801a187474240f581ea3a223d2c6070ca903d673f800d1d0a002c733830904ea0b9c07a83308cdf182432a45d58c0e1a121cbc39700161e947334397801a3a140058e67041e175473882c905ae0b5473b8e9f1cb6416440088990fd60e5a2eac00d1d0a002c73385d50cde39dc0058e670662412c3f38e5b114e0b6c3de8e9e8cdf003474282d11d3e189485a87f3114e1f9c0068e850016399c1cbc5d50663002c733820f0432086c014803b006e00cc3018e9b1cba394c750849f0cdd03d685487e8801b002c7338e7f001a39dc1c68e93072e1f9c45387f31d120c6c07a8e9904ea0cc4738829106aa41d45dc4331801a39dc19887fd8ce218c4166869a8663002c7338e7f001a39dc1c68e93072e1fa4454880b1d1203d474c827505ce0c6c3f5889910520ecc3ad87ef10e2))) (q (q (ReplayFast.packedGroup 6 0x2c42500ca0114ea082450b52779ce63d44799826f1cd139ce93b826304f639ca93bce8b04ca3df2931c5b90b7642c2736c4370ca5397e736827904da0a1472f4e6da4c609fc1338e6ca4c7498c7304c0390ba18f46015275807e02a2939c50b17c549a62b084dd24d149c6133826d1e7549be011801901e549b64b2863b12ad1f3602087cca4d7096c00f9020a4d31e5c8fa5267859a095a118c617046149962dc86fd0c22399a8f9d1f30e5d498e1398f2a940307fc1018a00a4c300840ce4a2b952a0824515525f9cce0672788d25f1e223d1c1928efc9e230c8c1908f10a4bf3f04786832d1e8549760ff8b3aa4b7184c1185259808a067292bd217202949560268026a4a716942e641198b4a13742e641138232044c0135251816e03b2927c04b0a5549365b0871116ad492e025804f0a49492610488f0a48f15ec25452458d8a490e3078704a47f399c91f8e84a4833a14733816d247f01340ca523d8b12162c1d3523b88e6009a1cbc567072d48e602280490a4940ee91781f703ea06c481d52378202041c0134089812602240135201808e480221cc439158548d61de83d907dd48ce0ec81f4a46315042a8846092df08144b7522f83aa06b40f9522d86260d62915c7f1080945160ea91448e5b06b481843638e5a0d8c3b54a5f83f6297a914c1d50b3d489e25984f4a44b11a4256522384122782910c2a50741487e0ed8302a43b1b24181515583624552457c4db08d2108c457521b821607d2287c4db0a1d48662f886848fc31f840f75217a0ba1efa90ac169036d484e02690b0a423043c0af520f8f02394c2e6520d8c5618a42aa5207a40e12f2905c5a30a21482626d8bb6a40f0b6c25d52058b56121c8ac8510a407084c10e419f833e1732900c613058608da8ffc10d03e147f62d190eaa3f71b642d590eaa3f30ffc29151f7a1ee1ef2869c6d50e96434c3be51f58e5a47ce3f585cc98c31c3c3888c60a3e302d482f50c3857a430a8f7c3d723db0a941d351eba10a202a8f4c0a1116f06ac81b419f916e21ca0ccc19f002e06628f3c62d04b947961ed83eaa3c712cc27b51e18e96218a8ecc3d50772476285bc66b216d476638c91d905e61d0c1b08347068a012c306828b04651f863f084aea3bf0fec2cf51dd8c2e1c0a8edc6270c1217da8ecc5410a7e0f545fa51d7808e08da327c6490c9e17da8eac60f20a51a7616c869ca3a71d2c3b151d1a0ce10128e7c6510e89473615883a6a39709dc7d547f190661fc28e4ce851cce063c8dcc6110835215e31d85650e1e170c23484230d2612a442b8859237222fc2bb877aa38f10d42aa487f90fe121a8e2c50d21b3436439451b9908e14dc22281a12371470e36d817d075e3c72433c72910ce22928e0c1a321aa1c4c29b88bca37f17b438251bd8d861c128ddc36f0e5946e603881cea36f10a425d51b58356073a8d9ca1d10f946c62db8e890a4a1b341fe911ea0830b4c82051af811a06a484851ad813a071a8d5c049083146a62119048a34f168c2ab84d907fe455a8d2c16102be037c8d1c109004d07e6308841c822f07e4088c111022e009a8d0c641220d467e0d38a1d004e04148a7519d8136071a8cdd07f233305cc8cbc071038d465604d81cea3270bfc36550f98a7a43e28c8c71322a1193632685f6a0ff211c434907ea31f1864858518d8aa6073a8c5c85910f146260d381cea30f11741fe8522a30b332442a874b0d261dec29a84aea3071994342518187fa1b34733517f90b222fc3c04bb787fe16ac5db8522a1d743ac288517d8d1a1dea8bdc049083545e625490d10ef545de125871d0c6d45d6328864d083545be3c8874b0e1e45ba8b9c01d03291f8642c87e0a2e31d2c3bd516f8d261dea8b6c71b05ea1b2a8b5c57b0ef545a615783a6a2cf1d2c387877aa2cb0e7c2cf47a989fa118c22f842107fa1ea4819850c908b00840ca466d888e211428644b98cda12e423b5163885212f28b0c7530ef1457e23884a2a2bb108c255515b8086106283fc6d30c7641fa237c46f0b3d220605b80f2836b06d44405035a06a14328acc85110c1451e2d186d9228d455e291903310ea17328aac1ad004d454e38791518e961df28a7c1d903e145360648026a297185420d470d88da12ea383c70d0bce1c1a8a4c5a30f261b4c8a3c5cd206a14428a2c1ad02e142ce3cb90b2a287182c20d511fa23e1ca28a0c63b088d44860278619046d447e29a8442a15318ec3cb8730a09311a42544a9b85e60d82518c04d083522be34984a891531fbc3e180da914f1c643a148a18852116a44fca311535226601f80430a49223e0da888980c61552209c4131ccd22060d7802690ff2154425487d8ad6447a207c4ff081d21c63c590a890df0cac890421d8c0a0872150c21105410bae10a82ea90db09cc824423b842208ea177c21505dd0bb610a82ec85e30854178423f842208fa11ec21104790a8e10982a2880b0fd4202440787ea101a10dc20f04350886107822089571704255451189fa1442286c4fd0a19144e27e85128b9b16fc2e6477d8b861df20f7c5c503dd1dfe2e1877e8ef7170c3bd44af8b8212ba254c5c1095112b62e084ac843f083c10f4219841e0862433c87d10cd004644c80108fa322643e847b791321eda435c8a910d520e645488388f9f22a43e747e991521fa2428c88f10a1) (ReplayFast.packedGroup 6 0x412c66a8d9a99bf41cc3d84cdb8bfe086c3f3907319b632e466f87b11955337e2e386b50746003424d8151244d336e2e385c919aa337c66d8ce3816e33da66fc5c70936055427a4cdb8d6a36dc690904b1b2d335633285c70c621a62665c005024a0c1415e8cff1ae233ec2ff821b0fce42645f5cbeb19c61a8e16686a297d7171c2e4861f047e014c02c8cdb01820b4c0944a1f8b8e172402e81288bf3116427b400599be0af41828125105e337c67a80050fce1fbc84c907317d61ee467585f90c0a00ec50f8ccb1a6210f46a1849b19a9350e44b8db69a63171c2e4840508f23354698812b026e052c69080b70242014c03392c91b2d34c603f86af000e36dc681c661054533562e384f0999701c42e385490a76117424d92cf09e9287e50f86a919a9287e3578d030936039c2e385c91b6e332c3309059054634840578a1e9a07171c2e486af09e236dc665866120b20a8c69080af19ef053c50f4cd5912e32e46dd845919a933ae00286a919d500161828219000a086a675c6110092127c20d8ceb0cc21f9c83982a3015e4b3c0764ceb9b76113c66ac6af1b6d32be09580ec8bf3225c6d940058c0617fc30285d30ba217e4182802900060014016803719d60a8c4008815195e350c716833905e237ba657c49f083632bc0668e3f24f23352657ccaf08ae352267ac20f101a202482e9073043a086410d8003006e17e42e88603057a0a8c675cdb31a62370c24f85212425337e4178125060a337c10d87ef0fd22fac40585c705ce1abc0958cf709ee13d424a843708f233d401d840499bf17fc3018cfb1a061ab468387370ee21e6a417cd79024a0c142e385c919d637446e98cdf1b4e20bc3f3909920e64b2c5df8ddf20b2345c05b812900ce014c84f52cba596377c16b82db1b0e412c68b52cb8cc241641518d17000e0b5484fd2c91b0d003e178800f1109378e1018ab69af316442c783cf074e337e15e8cea964b1a8c149482f841e15242a5854d0a76087410c882f1bae00dc6f1849f019a34d2279d05d043504964c78cdf164a13cc0928d791ae3189c2e38d598cca1a62092c1251ab2171c3308d5b25a635a484f8d0d016a47ac0958d70a13f19842e385c9016e0b546aa8625259647ac1738007213d4b4e34685c70b920f3c44b82e305be41cc05b806710124b4609092cf82560b9a966c1c100f54b2e095812100ba052465841259ab2171c2e48d5b177e35e433092cb024a343405a91eb1ae304f46b8849b09e94b2e33085c70b9204ac06e91eb05ce001c05a880d1a1a1fdc09480671aaa4b26312823e977f171c1d14a07990626960ff8aec89e7263c6ba8b2519be13cc5038bbf1ab217242e381251a1a02d44d282931ab6212409d8d79258f19848f549a58b92171c0928d0d1ab604ec4d24bbf8a9a14ec07390dd039e072c04d8155032235c48d58d6d08762efa503cd750b8e281c1498d5b10921aa46bc44f3931e337c27982c5257133c633b85f689e7263c66f8b251ab2356c6ba92bf05260a6412284f319e204ac0a782e71a1a47c440452c5a0e6417a678c5c90b8e339c09d8d0d016e0482673c977133207ec4c244f39ab6153429d809b0142072c0c884f309361ad46b844f3807a171c92884f3083234346b88d6d027610ec4e34b25931e0af466f43b38eb60eca351c5c70ce218c435149a98b8e26a426989aa944f16442c782f30751287e02e8120931f088c5038a1f0a9a14ec0e5898f0572339a50fc2230a9a14ec50f8b250396281e5038a27258a2a32503c5c9140e2992592c33b19e2263e9648223131e281c513c1fb144d281e2e48b250412281a4c7c2230a9a172429d81cf030e4b2c4858b2504164b1c4c752cb83fe07f449592c713554b26111854d0b9214ec5468a6511d2080c10289ed12fe073c0c392c781ba435a513c1ff144d287e14d82230b22163c2a685c90a760eb41d492bf066a47bc0e58b1d14fa07ec50f52c5840627b2961c1bd13d947c683991f0a58302d48f5d1eb05cd4afe2e492bd97b22c8495dc1ff15054ae62c8858f23dd4ade31890aca56b00cc10c52b38b8e1724060806702514ab69568e0d1b9a09e46b052b18ae21d12957c31d06423d6a956d2ad1bb609f46ad52ad84ea0a0c6ba4e7984f209fc73c52ab8ada15c405452a983864852953c0c105960aca069c035080a419c06952a5805a405234ec6650c6212cc34e52a380664052950c45120f547ae8f582a2a19318c41fb90c90ea6005406280c724c6167a94fc2d30565427e84f823ea43702cc1514f0da4363c341938f42a4370c441878efe87bb0f7490d529d8f324432255c423099a12aa94dc4d309594a66387878b0ef54a5e3628302a4a300f40a7925094732aa41048a389917137464552958996133c6464c8b89a6138464552938cca1a02948c15309f13c867908f6506423f72947c05f038649d2946c5690b721bcc73351538f0a454a945c4570c16010c20e52898abe13342e6528782d602fc01352858abe4a0e2d385cca503134c349927f0ef614c429a85cd231612a293fc8bf1182216443d84a90a5e1732457c693115e1c4c8bf527d8ad602440c781c8a4f7157c270819ea17f1afc85f52798086182c22b841a97c319ac30982b90d092e8e31e863b17c12c4615b804701e5297e31d88fa943729e450bc209143528065008ba314be)) (q (ReplayFast.packedGroup 6 0x80c0ff88d0a5ab0f241f952d38732167a4acc7550b3d25564ac84c909b225524acc959099a254a968c85110f14b3e1fb83f9013a15bc22e5277929e1e344a848e58f0617dc93b87950f1e23944b690cf12a14b2e0ff890491cb49dc2fb926b11c94afe2b4852492d715c428083f90e3206ac2aa48e58f1e1e544b6878f07ee0064012896b12124a340ce81ff041224a441888e4a573088c14c52b38ada473a93bc5f724ee253294fc8e103f6240a93bc5f70f060fcc1de89670f0e25a2935c7970f1625a290bc4c312b909261b0824904961e9c81e83a4a29b088c1a25149820611cc25e50c38aae173272fce5f24ed427e12183df06d11dae290841c8c9b191c32647658eca15d43b54bff8ac245224d9c0c10ce24a7a26ac5c71366135460384d11801135626a84e317fd26ce2e389b7136a13344d9504b83fe264271fc78307e538ee59c8e33946a07ec5524e2d84122ce2706c20313dd2ebe0248611175d3816002889e9bdf08144bb458d8b1a160c22c84570945378e0098015025127ae0de89ee92e325c410589ea92df07fc101896e9bbf02ec8614ddb848a01ba6ebc0610145374e37487429ba3183402382329b9b18b412b4dc38d7e0bc26b0c27910b92f265e4823a9a87183414780410465333e1468d429987333c6618d609b7f1fbc3dc807a9987330c13f8e0c9b771ee43f74db78bd61a126d9c7c701f1369e0f3850b154536762c8858f23d9366e1028ae69b2f057c0764d918c5a1e926adc63104b5331e0fd8a60800b163c2c883bf198e47bc0024cbd88b2195a658cd911962356c13d8cbc99630a0413a8cb09b2337346b082771985363622c80a69aeb06f44fb4d31923234460ff88f8800b0efc66385910b1e0a941d48005066a153429d81cb1aea32e65138ae7040627da513c1fb03fe294a002c58f077e164466382a507520be4513800504be0c142a5853b255a0b1c6a486071b1a18b4935825b0026007c2fb865d0f3e19543a086fb175e34c46888605007608843f390732032369c13b8cb89b1b338c6c64d119a2235fa128c5ef04a2009a6c6cd711b060b846c3c62d04b5360e030805d05c135e60ff8c829aeb17246b6cb8114da08245084d6596fe0ffc5bc4d318a92152c2a6853b1ada375c13a8e049a2334446984d558fce41cc82c4d499a9237346ad82631b0d35266a48d5504ea36326a4c26904c235826a1c62d1a77018412d4cc7877e331a69acc23168b07fc5a24d318b9232045c28d2d83fe2baa692c3d507d1348e31882569a2b019c12a4cb5996a361c65e82651ab532d665a826104d632c265accb504ee3552688c7871a21331e66385910b1e34541d34b1b8b22163c58d4d179aca37441308d909a2b001415c8cf4999f333c143827b1ae9333e667827d196134463ca8c82998f331c6ff800519ea344419a8d229a2315342e4853b1a76072c0f189f11bc629a2663c0051a2e09a46888cc71b2134460028d1705060a041348cf504be153429d8d23066a072c6888d151a5934461ae8d109a4716442c78d229a2f001467a85910b1e374468b83351a470ae41d44d178a9a14ec0e58d351a2b06f40f189f099eb4ab467a8d171a2a373267ad2ad04be356c6b082690502355467a8cb09a2f097c130827504ee363467a8cc29a2b098c13d825f255a361c67a8cbc9a23095c12a862d00c2333a686c06104a933fe19b83a8998f097c6e88dff05020a0c6638e1f19eb018466ac62d04b132ae6558cd51aaa09e46cd4cd584da09846ba4cab9ab6376c1338d86800b33540028a7d0b922c740ff8bc2982b0cd41d44bc1877e0fca592cbc50b8e1a4c5e04849a56a17e63f4880b1829001666a83bf000a032c1828223058e2c944248cf5256a1fa44058cff1a4a345c3548d2305ce171c0958141028e32ac2fc8d2099ff02c467a92b50fd2202c3f787c30066431c6e881e5025e034267accf51a19212642480c1143e0a4267acd5b218e202c37081311aca079467a898299ab0efc95c8cd492ff23a486b897e99f70d4c5404cf788f213c267ac0b10262209c06b8029005600d423c8cb11ada027c8dc4ceb8e6e1c0a66fc43709e1336e15282c6964b35c45924c658abe319266ac54d0a764afc66a8cdb15ce080c10289f7232a261266dc54d0a7607fc0fe81fb139e46545294cd58a9a172429d8a6d170208241058a11232a2662669d21701a1332e12c801f0bed2fae3e180d0935307fc590498f849a4532424c2cb256520be02b92c88f630d4417644f386aa08f2002c3bf000904961058b80800b04944c78305105e0014279802d04321f9c3f4909920e6202c3d8884919fe35c45f58cfa90db015c1204849905e00142798305024a00b410c87e721321fa4405898f20e60af43d8c20f058e21243d889a91ae2332c17381371a4621b46884ccb85ce04ac0a585c90b8e02dc09080530cca1a6430d823f1b2e126c91349a99b3a015c11f85d720311ec62e385c90f6202dc03392d08f6333543d88d249093171c6df8d711b7621b46c1884905b2345409b82e689e700144178125131e0c1466582c719b636fc6698ce31a4a02d44d4812b05ce47ac40685d109e526a66718d252096367401e89a91c7617fc10d8cdf0fcd26a6030828d014e1164719813d1351338e2e385c919c5336e2e385c91ae2336c6dd8ccf19d6338c6914ceb9ae2) (ReplayFast.packedGroup 6 0x4d5e2f78258a4db17bc1fc85f307f649b29aac373187143ae2ad90ea823f02dc08f44838af6120a08fc05d023d463e027918ea00318ec80053538832105c83d80430c160a622c0c5370b014d463088416a69f012c11a521188b219622b9c4ed2421122638e871b204110b621687aa890b12142b98488a69b3324967534b820e091417053498c7640229a3c79b07e5450e2279142a68b05b41d253438ab6437a9a0c6110cd21a0299fc61304694cf63358680a67717ac34053398a7e15041b25337a65e490a99ac05d01454cce16186869fc73eac7f186a91fc114ee29d859ea62f1b1498b53318c1e1844295532f8bce17c43404c918ab61594648527fa4fe1e02996c4c924a5468e81990de817702ec07741038206468a995c2ab074d4ca630b8234a1a71c3c8695327821e12fa992c2a505bd4c8e08d8026a643166c25e531f8ac2169436c9034a0d314fc834531d8da640d298dc74b033d484e3089212a63310a48a451bb8e2246ea81ac4d907fe40d42e653178c2e1c1298ac4bf098610a427c440f8ace103a989d0172433179c90c531191320722987c6d50ec94c361ef8a9a98f71c443878c569887310c36a86d31879310e62186d918f54c2e1fc85010aa94c262d290a0a60f03740718026a26f15ac0c49136a60b10c4278530385ee4bfa980c5390a8e072297fc1a502e14b8e29c85470395449629f912484a3094412d406f835201ba6edc107085a376a7c4c09d1f124b8a97ec46308ba182c85852fb80ba00f405349df89be137426589dea5f3240401352f791e6009a042c1912339020e04180010109100626d840109011cae39585310e614346349878121a2489297ac1ab232940be08a902e9227244c01352f3924e009a978c1a9011e072280fc3e3203d4bbe087916389da458a976c5c3199221942bb92cea3f316ac8fc52818f1e4a02904c559241146163c39184a167157c85951478ac2451a5dbc559176d42a62af90a8a52b134c94a4e7984fa39e285fc30d217d06b60d681f0a5d709dc95252af864a4aba8f7c3bb23dd430e2d190c28ed718543b552a98c4e1e92933c63124cd2c4602f92a8843b02ec588420f841e0872835c2cd20d5413e1a0904ea1e7159c87952e78d26491c3bf52cf8e1e1df291dc4c1097e10c491d46bba142138443c888d0d750926179822b045209223d5c4ff0f5512a62668423095112e62cf80c3097122b638788ad0f7910d6031844b0869401e1a683430d8a1c0a7dac1d90b921d542dd859e92c7069c0e78a1d21ad250e23484aa927f258c49f86d312853e262f785e90ca9258e36c86d512c5297e04d865692c322ec5dc876292af22ec5dc87bc925725842f485f311461a0c34080190bea17bc94f92db01ce3b7c52f81ff03a6259c47285b512ae026c495865712d224e43a58f890ed222ac66490d5128a25ac002823525593e261d692e892af3b7c4ab8571227205840ab81cf128a131427580f70342257421189690fc31a4c1e887e094bf228c2f985e90d024a7c96d8edf0d06039c4b085ef003e240c47d855f14be18e431f892b01360a6414b913902ae0b0412e82d507d13b7e27792ce94bf240c45189070f2a169c2f485f30d064b6c34080e712c20fdc1fd8a5f0946131427585cd11fe21e444686b90d26242252fc90325b64a7c2f785e9003e160c24c896b259e058447d809b09c224ac32b825b1fb23ed41348f8892c317a42f988a30d061a042fa85ef253e4b6c07389610b6e126438192cf0ca6297c76f8907120a23ec480890309c21b4c8034961a5b64a7c1fb83fb094613142778a5f21ee3b7c483890511f624044818795250a2ffc43b8173232e258276fc5e90bde194c2f985f503fe25944ab88e50aca3b7a87bc3f70bea17a42b585251cce06443824edf92ce16d44b285f50bd21c0c4af86d31dbe07840f2907f8a2243dc3b2496191f6240483f85590aca25820e1c1c30aa94b767888f1706123c12936c69b0985485e349893c91474b7c1fd83f9253e4b6c936809d013624ac96e878314be228c481896512ae25a40e985650e1e24e497389450346441c1e8889b0fb633240f7878101ee1a343499216a5cf0f6c937c3bd07d1228e96f92db253e49b404e92dd14be1e0c04d892b00e207fc48288fb1212228c1bc837311e223cc1e38d2491471c3c270856103fe42d444d88a3114a332432d887b21fe173447f85750b4a1df447e81ed11de13ac0878ef0a4db4b74976926d253e4b9c96d919d25be008c2f785e9003e07ac329856f259e13b4277926f02ae04a497583f7003200942f48237033a0a442dc8e6705aa1dcc1f452eda4da4a7c97392db233a4b7c1fb8019004a17bc2f4801f07920fa4329856f23d24b3c27783d704ba0a44111819d0b72399c366893903fe241447988f111fa4ae6388836f24d31694934526da53e4b9c96d919d003200942f7801f052e49b41e492b907d206742b581cf03560f5c12e526d925e07fc4764a5fa4da07fc52f8904a5cf007c2f7929f25be4b94973825b0bd2195449580191cbe08d4975c3c725d30f5c1f4492b925607fc47452e7803200940d583db038e073c1f4856b078e0672972c8ef03fe24e2739ce731ea14b8e1fb83f90ade1182970d231206d4b7e3cc92dd877a0fca96dd2db03fe07f446752db9206081446352d983fe231a94fd29f25af)))) (q (q (q (ReplayFast.packedGroup 6 0x4bb41ad87810e9e1d3436b805b25921894853488ba1be07fc2d28561275921c68c585cc8b8b17144388c6d197210448628c7707fe2b9c2b284370e3e1e8426d888b233a025c0b9841923f2218442883c11fd640060f28484911718ec38f87a1086e196480084192356063477081e11e4921c62e288b11972104443881ff0aca169426c85cd10ee211c04d8071218a2b941ff888b088d21c665c8411218a071c0ff887091171904541487182e62b848d38ae48b8b32e420890c50b8a074c438809d0ade46d463d93a518da31dc6418c510b66156c1e881a32752226c42d888b220e2f648ce809721ba05cc97e852318e60ff42658693246218e435c53a98fb633240f7878101ee1a34349869f18e54e960ff85c4a2d31e9c8b48026a20f18f48835367834a061c0e44871a76e171665c8411218a17149b384fd0ab62b845738adf0b56137404e856f24a646d4439887510ee2b34664903310d2068c3888865084221c48838a8315da025c1e8878125fa4e063498ae290e315bc04e855b0c7221c4230919d07fa05cc2915367a18a2b92079c0bd01e54d3604f8764a6073a14295856720f5488630890b0978f2f1c511837914812f1e1bd837d178d47161e19220a31b4c1c0ab476b809a1daa29fc53f231946f6292914b1d0922e638788b8a347009c3d380bd0b3e030c0ac519b913615d49a6511d830e4c0a6edc15702c213b409448b7813a22da696c2a505b901462b7818f00a122de0d48dda915b0bcc9c0486784d620ba3d4c0f720551d96277937a8cb7196c43c4411882234b464044118b8a104445684fd0da6156c65c88b72336447462881a30e221d9427584ef18e6319c211863b10cd1d962ad86d30b5a1ea4633863b0ec91ea62ad86d30b5a02742b787a8a23b32e48cd88ad0da622dc98e8c670c76156c88e889d0e521c3c641519b83fe22da88ed0331772320c3a590cc8f531ea431c8729038e22740b991a2a1bf4c7465c48b7882232e4456855b0b5a2b9c45b8adf09c242845ff919b10ed22de2ad86d30b5a1714277809d0ade22dc56681a30e221ea431c90dd238a154488e47658e5222748198bb921be078c3b248ad997222b463b91b183fe2b92456c4110e3e46f48d885b5115a4edc2b2936703fe30fc62886d5075e0dbc3888362a6cf1c7c3d193a5010a19640ff93a917463f82456d1b10b6a1c7c20891bd0ad6438c97a93b70aca07fc61f8bd90daa0ebc1bc88ad190546c638f8411237a15ac57385610b4e4ee443b8869108e4d9c566871115be18ec27090b323620dbc0c88ac0a37b13bc8de53678ad6438c97a8ac115061b549b353b98b9a42842628adf237b0e5c0c7819123794ede0ff8c66a37b15ac2db84ff072e102c04e91bd031211742a489af017a11c48b6511984464e42438c63d15051cae1bc911888234e94208872b14a631b463b86d3223e319c04e81c702e621c464153b198ce4c760d590dca61f437463348ab819607a2395c8b1274a104439581ff15ca22ac04e84dd17fe05cc0e348b183fe2b82455c5a70ac22b9498e8ade8e57289c4fb4411a74a10449d88a5315ce30fc2b583af0daa4c3c45588b1199221a49b38bd925ea1cac62853b585c64ece033825aa76310442b081ff0b4e2b8456086d509ba173443a8bb923a62bb29d7d137004d10469d78a2703fe438c628841111363324395d0d5190514b62658c7288234ebc513819103fe31b49d290e3275202145ec8c51260618f44a6856b0b6a074c2e291a1220e1cac633852d0d9a0274978852921f210440138c830e96435445d884d08d231cc2769148a75f4e9457389f715c215842d3808521c64eb626e8a83159a1734888c63d0e220dcc88853ab8c22183c73353a994a63144042837317b14e9e26790fea74b080c0fd8ae6a7474c1c16353a183fe2b029cfc64125754e760ff8adea737068c0f7537f86f24dfa9a1d15310764d0a8b6c4ef0816128a812c06920491bbe377916ca733017401353978122071a8d0c56523414e56016821e95ff2c3457b83ff15fd4c0e0ed9302a727009c983810102ad07e60fc84a2a723026c0e7938f85320a440d491e6812f025c9c6c18d038d4e2e24b91aaa713021c983815ca70f17a401353858bfe08824f6c9ef044627b29c0c3df27014e0e05e8476a7030efc91040518822226491c924b00a146a6065815c898f131c8d453438b5a4d0a9bfc6410e554df62058567135e022c22e537b81ce05829bcc0b702c146f65f6860f237947d62b091f4a16b1ae4459c88d1165110e31d856510d2110c29a90b4a23f136c88f5377a31e11829b3c37926cd447e2d583ff0c76447a9bac1a90859120e42d886119922144241877ca6e71c7489a511f8aca447a97ec42909da4bf29b8c1ab18a147162ad91c4a6df1fdc3df5105a20a0b1a88fc50d10c240cc32d889d223d4d9e31e872a8ce719cc23b49af87f226ba61bc37b06ea30da986c243261946063a993668e631b843da444390d2211c398918108854db612182908a6714cc426448188d2132c240536b8c0e194a803c34d0c1e401a9b4c6d30ecd1a7e276869ea6cf1de43759020a6cb18e431d8c6709da159c2149363813e118a9b0c1610966055a8dfc5e3237d4d7e7e883271ea53c367868f4b1f7e0c5478a535d8bd217d4382533b8bc64cea9add20d0ca54d66148829d0531) (ReplayFast.packedGroup 6 0x446256aca75013a24c40e3903703520694429856f25ea055c56e8b1f15aa0a4416a879b07e12c7e04e856f163d2b7604e8157206e06a40d28853038e15bc97a83c907d22b7458fd1191bb600540ce4add85aa0a4456ac22315a308940ce4a898d2612b253ac931013a1d947c490dd034e06940d481ab260e055c0b080f7098a13b457d8a89278a0f2453a81ff17222e5c5cf85571c7e17344398855244a1a4c5d54a7594ea2c62544c7970ac202743b289311f1243740d481a5260e2bec0b084ed098a055c0d581a70b9a21cc43a887710aa40cc4348ad5151207fc73f80f715a2441c5b68b6b244a1a4c5bb4ad1963e46b458e818d246d2a262b08a8914ca441c5354a8981ee2a245698ad1244a1a4c56e4a898ac21c448838a8895ab158459181ff1516441c56a4b239646441c5b74afb8b4616942d48afa960f060412d862d08c12bf6060932294eb1e3c56c8afd160e29d41e887130b4a11a426e8c7b8d2649fa4acc09d0caa4b82498c09d0eca15bc4ac8f89010a4bd449893c4927736ec107493187ee0f242dc83e91cce1b341eb8939126224f449d8933126e0dbc387926892b3027489b895918f64c1a64cc5b30b6a32628f9c56123e54f0e9e18a8ea78f429411a860d08c125664ac93c587764d1a4acc09d02c213b40ab913709fe16e40289237206e071c429854d035204a494380c312b14f0e0ff8be495132a240ff8a9295131e341e881ff1512434454353c185320a4c030825c90db42640c1886d0bb20bba9c3d05f210e08f20f9d38703e51fae2b0863b21421fac3945387839e072c02e803f250d4d3e9c38234a6230104905c60d046943b628284ff03391a9e8768fb90d4e3eda876c6af0d5240227e8c56b031e4c427e2c341269d3f062b590ec84930f5412444f384d213ca7adcbef24162caa7a3cf5b1e8e3f1418d8fc09eb74f047ad83091fa14f06183830f1ea54efe08590e6895b215466484aca77b15c43a053bb8062079c06852a384f24a8a02cc059047d4ee679c8f5104da3cb277fceff06323d4a8e3c331238d0d6e389835aa76f0eec1f448a189d22282794cf291fca0c847b6477d82d606522bcc4ff0a061c2a29bc1a7229d12b625784ad0a6a45aa093c1270efa22f446085370fc615e40f741278afe15dc09381eea763069c0fb5341958230fc0ff8b58a5f710fc2024f17825642542728c669e2b3c5478b83291dfd3a662dc86f31d3143c687881d512c5482e0ff8a94a16742cc1a344138dee15a420951938aae482a841c1db2105318e2ab8c628e371c6c8c94c918ac23242978c48f268147e62ac91f8a3a7053c97d51c98ade4bc20d6c1d503591f863c291d2842b068c3f0400f842a003a864c5b923911a8e35190c8a4f71e3c93d51fd8ab647f28e0c5c3238119b62ac866ca75b191439e53a9866e4e96362870aa7431e3c4ea539f8c8a10ac22d53718d2e130a9b2c6170e154c8e99f82c6a6331c5c3a252ed804a00640cd52e78d262f5295dc6450e8948c61c38368a3f7183c38551df8eae1d64326903d0e2e1d0a8eec763063e1da2777c74b0ed13ace75981411ddd46c62828503060546ae3c0853525cd469615780c8a3471e3c64351878f1e1e5464450a9990e1e246424ca58f2a1e3c652442589c21092598c79916613a262b48e88986f155c8544a4b986e29041b78a4aa2ff184c1118684a28313b498c511f87fe4502872c4710191436628091dea16747741a150a98d9a482a853d05d2545425627084e7138d1ef62d387bca1070bf497f4ffd821e13ac25fc46d097d318e2d1850c8a4b171c8724415882a149208ac1152645269616e82e3049e1a542fb494b88da13a48db49498bee40f484a486b89d6469242bc3790db2430c3f590a8882348dc0ab405b8822016c33f889e8b8b43642884481a066461a212c4d318c5016e2408c6d00b6109424085c5187e31dc427c6d9223d1b5e2a381a9210510962408c6d0902016c2b2843710ae104465c86d70ad616e438f894912962b9c62885b30c76136c0d1871106de1cbc221889b117a213c40d8c830f420f4445c92ed0f020d6c2bd874f0e9a109c212840110d61fd4964825f0cb23f8242bc48118da104465c856b00b64bd424084370e3e19640d5856b0b7213fc4a68bd919061e8432084db10ae390463988b10eaa1de444f86eb0912408445bc42f0aa922c61e1889e8daf431461f448191621b5c240805b263e46c2445c64106f21cba240c8b10ac2169402d84d90b9a1b5c240887703fe21a4566871106de42ca36bc5c52741120645885a51972016c2b592f50b8a4e844d2870f09b212041bc92ba890315842e6887710d24e7c397405b8b8a32e402d8c6d18ce320c61f8ae7013a15bc387848118ee156c0be91fb06de4dc40e7448180b631b457385b303a6320c3878cb918ce15bc04e85c5187e2534208871f03d613fc2dc913721e6014436b8c5103460dbc1e887550f424ea444d884b090214bc44590a721be31cc2e384ed23463ff445b83e4a1bf1a4c8bf9048a14f02744a684c5099631cc2e391a318f706a486e488b97b208d474791cb1ea912061b785b9220e46ec3978bd90d9a4d947338c7307fa120236bccb92762016e9ce88b121be1714445825f03fe169463d856109ba17344398877103633244348aed159a2b0447b88f503460f441b78be92376)) (q (ReplayFast.packedGroup 6 0x4a3448348ff8eaa23fa4a3c5690e324c2a48fc6fb25b9237646e894691ff17240ec90d891bb23fc4ae81ff0412247c86588dca5bb15aca0c43159e224b7418583151ea54c461479310a84316542c78554a22f157c88b541f8cd64a9a6bccd79170d322664490a919412f9e3cb8be6a83b16e47334c8999121e4c641539586464e529d4c6172751506e73d94118276395a8c9c33d2651434e3c290d2a1c3064487048858db6464a108c2110c4a22127bbc2751eed479e14891e70531411e12e9046a81f44b454a45358d2614d2256c4d30d2612b294cc61f270d491ea0781fd2821303e21184cf0d26491c94c4aa984c63e9a51ccc0f155228e2a0cc1910a512cf699882fd13352aa6a068b3d1552303a8fec6d90e220dbc8fe541783224f728bcc3db17dd14ce3a5870f099611a48b7869322f214cc45d5415834e407aa09c11d2255504610089eea497492c1c1540f930207ec4b951c7a102471a914c5052451501622c84f89827227c60983bd28095036865889ea817432c59c540983fa26daa03c3b907e550163c18f7b87e6227a7b9c3d707e10ce636283389827304c607878718213d3e0d481ce9e7b0f6c07a4f319e623e947bd82611e9d3cc67b98f3d04d23cc27b9c26304ea3dca609c7950f1e304a9fec3d907e138fe1de8e3e91071d4444192189c674ff47195403840a260292ac09d21ba3b0c0e381a524a941460179050973f4ff45cf4f7d8ad21d127b7cf7d04f23dbaa00c5590a214ffe9af8e6e9a470b5c69153fd83fe3832554c1ff15514fee82e820ea7f3181c34153f7892e450a9fac60b22f501f60dc807ca7e715ac733492d807224b2436c16310d94fc684c88909b87058c6e153ef808646e29f6c71506054fae19e8382a7d3026c0e8509f8356427a9f3c68d0f01473e2b68719239d1fc630284070fe2083a927c04f249d4f968aa8554a7c71c642b8913b0e8e1d028b5c09b02ad12b625690c29b0b372c6e483531b0912a68b584a8a7c305e429153df89fe3a84946804d0ebe46e28b2c1d90b3d0e761ce9164a7bb1bec74453db87c607da9ecc03d014a006c07653d78b72167a9eac57121e14f4e38b871520414df62b88962a5f70e841d3916d83b64a5a6edd20d0cad10360d38a1d1bb6435a0b5c56d22450396072859b0b1613bc1cb916d1b7605ac3be80df26fa43a2072c59b0b1613bc20680e509453f1625983a2935b185c7e249ab935a1e3c4d550518bfa4bea801c13f25990a8684c907320a2175c1504ea79d4e403c21f9002a7a3181c34050eb8db243aa9e7c0a1206d4f360d2818714f54f2e163889e9c5b1b641bd90ea973f28247168a6696bb2e7c5ae4ba9973e2d825aecb5d16c52e860618122973f2e845d486db173d2e8636a86d91741419e83380d8a79304d40978e4c96bb1b4c5ae53838352222263cd3830b3d310e6218c8518f21b6c62053958c064e529e1ce55027e3aaa345c49b0d151b5e0d286d688a718a49068453083a15a432c50938cae195438c9092a76f44943a241d783ae07c29afc27b04de3cba78ac787186121be78a886f26bd3d0e1948f4286270c4c7a34fbf9f7e0c341918f449f7f3d2c18b8fbea76307ec51f532b8f4e4caa336c3ff0cd91dee2b891ce8a6b215466490490a6a1dea4e6c78f0e1e1faa4cdc71906c9262e1dc8d2492f327344c589792196266a998c7f3227200fc0ce527f8bc618b4911c70b0e8546ae1ed83f09317488c4c551a383b2468a326c2230c9a0a4a8d1c3e30d4107ce0f993b097eb1c645fa49e180da09624cdc99b13c207fc4c5519b8d26134c256c4ad10e53c2e3bc873f0e8218a43a94f0986123f4a761c1a9011e40da394c5610e1e1e3c31d87eb23361ca23d7c7af1009226644c91bc8df31be475fc6070e7d03a63a587870ef5038607080e9004d0ace1eb82b2883f107c150452ba66214ac742849f0ace45ea75cd18719061e1c6404d9b8c16107241ec50b125a20f436f4add95ba1e5c3c58c82933318b40c0c18104b601ac2aa4125824a26646cd8984933307f40ff89ce824b29b409289989d6f0ae46a14eb59d6a3afc0f081e31d8609847634eb59d6e3ad40f28f009d6f3adc0f28f0b04c23c2275bceb904c23ada75fc1e103c63afa8afc6bf05dd4466301832d006e087a49dc02f127601fa82cc0b520b203e43e58804a1bf17fc10f486d86a621b2868c263043d26be2b789af004e023c22e4b27964e2f927c4c3d1115d2c9e5938a2904122a3a593d3c3164e432c5ed4f139992215434984ad03da46aa6f7c1a7039e258c6edc15303aa07c26e8c1a9020a07c26ddc09d0ade16dc205839709de014422e8189135e037c8af4b97899643425c8c2bf1ba12dbe5b78321062a3f0a5b7cf1906123c4a0bfc16302fd2dae13282771eed2c8e5088def14a52c7e74b843f1fd510ae215846086730ce480b4afd8ada13e2382c6090e661c1256ed1a318fd2b5600a8afc95a3132c86f48539262214a4acd33b0f4924c61eb93b690a7027481b81a503522b447c4930702ae214c0e389310eca376c00a80bf018206741e28bc1058e0cd4117922112b24cec3b683a895a302740e3903703560694498856f15aa4464568939095ab24c456a8add27892b5604e81c7126240dc0d280e3033a0f149744a75926202742b78a7525ea40dc0e381a515aa038c0ce83c525d2) (ReplayFast.packedGroup 6 0x25449578f0106463c72189c3131f7e3d1a189c3131e85254643792af06360c7c782482f8cc220bc84382a292730e6c9694935828601fa487c16d032d241652989cf040e2b9a477c43b11c5232e49a88cb25ca243a465c8cb127203a408683d903ee23bc0d38904919724e4465820b11dd250e05b8ad48fd71e5c3f5455b89b6156a471c03b11c524fe16d8fc48fe300ec3f8493d8aba4f8249bc5a51e2124ce15c90b6925b09ec9ca43198632370a493c66527f1047e0a7811e924b1804496491d8f0a459a382c6c10e09246e2d48c9892331e6474c4673a4da03a2063c0c70ce5104e2db841292270b2c85685eb254d22c61de88b092074bd49c8455b8ab6447a2e2c55b0b89222e2b590c884ab1594445425184a209523dec7890f792406316828d1e7a333a47ec7170c5a4ac247dc5e30bda1c5c3238f7d0e1523a612783688e371d5c38d48e38c0a48ac10748e18ae21e8a46fc00700062f2480a48dd85b24ada3ffc6610ffe4062390cf551ea21c847a944158b6e105246dc73711af236c46b93b904d209c479f48db91b63dbc13a827d1ee9236e7968f2b05063cca46bc26104ce2aa246ac71324f5234e2b7809903912346130813b05ce203482e87f7119f40542e780588f5b07843d648c7970a2dfc3698b82918b32e46b648718bce449a299c3d9021a48ca18ac19d004e06a443e40e9862a231407481ff129903a618a88c503a621c4074871f11ba231c46781ff12ce25a44a085b50e960ebc29948cf81d221c438f83b9268d231e94f8314918b240c43888f9120e231446e831501d21c7c96d929f118e214c47648c78f2623f42b0932d10e6332442a88e303da454c48448c5862a4a7c43888f9120e240c2d380e90f261c7c46e8019004a008c00f903525f21b4c4628edf11f613349448bff10ee05cc43488ef07ae0fa48ce83b911d24dfc47848c5a5b60c52438c315114634444a6476780b6049218ac31510e2238448188c7040e1d9c4674871918e432c4a68315918e235486583148e0715ec866431587b203a438f90310a8223441ec923310e2221c9378023003e048c074894f0bea1c7c2f487030032009418192ed126208dc18a924911ad21c61ec923301ee2314074871f11b621c49fe80e90e3e1e6a438c1d907ba234c46e83fb0a023ed457d921710e1236e818854107b2234646c894f11a12316074871f07b2231446f894f11b5237e1ec888703b2253c2fa8025060624fc3aa83bd0749236e46c856711a1231607488c50e3e23642b3890b11a30fdc00c8025032a4d7429448c591a603a446e88c511a2082448048d1910e168c10488f30e220dd426991f4918b03a438f83f707f217bc46888db2062150410588c509de117422d809f0f49236e46888df11a603a42b088dd11b64cb443a90331cfe235c485c3b911cf0f641f448d591aa231a471c8fb128623f246cc5b911fd235647c89350412505446c487181d2158446a895510e1235646e8955244a12bc211895291a703a438f927701d21e343c98783246a25b2446c3d7129d21e643c888d0d71231e47388dd1246134c074926b0ac216a42e688731992215438f92f3041224644698929181e246c53a890c81d303a44a6892f126224e23b3c94d03b20f7449c40e9918e1d9c07481d912a20f7449e40e981d2231c3b388e311ba257c26485a508d22354485871318f5242e443912d126523561e784c90b4a44b4919861d11aa03dc2b185cd151221ca471d12d126d1d9e074876711c6242c0ff88fc92171d9c07488e312163442488c8732185242e471890b03fe2422485c8dd0b82228c0ff890691c7237448e891912521704a11892691930a0c13e8e60918f4bcc0f588c711920834105858311b1232686588c7041a3bfa463c8cd1192432c46345c18b4a11a43a5928081d31d9c47180e90b82232696c88c88b8303a4011801f0b82231a471c205041a082c468858391ce432c47c44a98e261a4c25440e981d2238c48589111a2225ac2c181ab0ae204ac1fb8019004a008c2f483d5236a4bd45fa933112fe08d473392ad0e6e0fc2488c1ff11c5242e96b88e3924a257c98580e911ba239c47185711dbe44e497a891b00e2242c2af84cd251221dc423863f21fd238e10488d281d3257c46e8019004a008c00f930b01d22444269890925ee0f4438989130e96067c2af88e29227241c4518d10922307fc074d30b12be249446e8019004a008c00f88e71252244c389891912221a4c07488c110f6082485088d31dbe246a488c92911ce23741fb80190be600942f7892712424a343cc85bb16621a64488819d0d2605f479349658b6e4afa4afc5f50bd217cc4adc5ef11c92496896892511dd253e1dc83e8924b24d4865890584122352471c8fb0ac63b7c46847678ece249448289650412253c86588e28ecf4b2c4b245c18a6e5054091453392ce49ac2e0916f0a6622ec4ad8bb9206a1d9c369895e97cf1e2c5f344c78232462c26350358b6e43da788c55720693bfe10588d0862b0c54788830d062e3bfa463c8c50412231a979d2db1246232410588e69e873d1c9798f431f7d4bce7a3831f1f7d24861fb8019004a008c00f8921251a4bca985d419120616d42d7930aa833169ca0c54238be617a43cc92d50d0950662d485a312b94c2e1fb8967251a257a4aec3f700320094011801f25f2))) (q (q (ReplayFast.packedGroup 6 0x87c52285450a8e0cd46d483e903ca24046c0836719f50d066d5895f0052355c5228da51b720a0c34583410fa51a2e6d28dab1b720a0c345895f870236b46728a450052355c2a2853904460a241478dab1b72257c69781e714420cdc6e087430e4a2a9a510cd811b5615142a38da906ce0d4c54c495f9b7236046d580291aae15142a3853906820cd46e087431b520d9c392835317f50e0652280291aae151c29c838104522f240e7895e8703339465b802b1b4a050452280291aae2b546d5828117920d0419a8dc11b521f4c6d282810052355c117830516621c7c10d8dbd144236043168da505022cc438f86bf0cae10dc60787b3104201fc1c08053069e361a607c18320de01fc5ffc7b9101e0b9a5e4ccb71b4a36ac1408dad19ca29140148d570a8e14e469781cd03ce06fc4f64a219b4a288484c88669443015c6d28281060a00a46ab87b3104201ec1c081bf06a628846974b319b4a4aa45988dbd1b0242f44334b318c5a195256acda510ba0a046d5421f948a00a46ab821f045a227a10fc4ff0a0a087c0cb821f1b5a339469781e71aea36aa10fcdad19ca2b5469781e71b4a29140148d5709fe151c29c8dab039a227c5728223045e2a0c14182691b723604945862d1b62087c2858dbd0caa370439b86ad1b892b5652280291aae2aa62cb8595182929160148d5709fe14142a385391552291427f850500820672554cdad0a0a140c2ca859707520c0c1d383d5155233946d58d2f063a079c5604aa9805248046ab4a498a8e14e40e7449789fe150c29c846108c6125c8c74a458096066e0e7819a945b10dc83b4a21866a36a24afc4ff0a0a065a468c61f00b121260f18dac904b010c9104785886e02aa3bbc14900fd086e313821e805300a46d5421789fe257a01dc785215231fa014c0291b02369413a821700761fa4405821b05cd087e28185010c0e414a10dcda50436344c0a48145196e29d4672421b825604c409b813d19ca32dc6da803d00c20a346c6403b9b4a09d43bb803b0431085e6d282750eee36e42ff821b0fd2202c4128cb70076085c53a8d1302760b9a10bcda504ea1ddc10f8dad0bfe086c3f787c3042e14042828ce5058e05140f28d61130203440578088807713fc01d80331b622ebc67248259b72369413a821f042e13fc038829910ba23444af82c68fa737042a285391b721d0c3928b268d17339469792e303c24b0a10fc7771b4a09d410f884919c90f163f4880b05cd0e16318909c843f369413a87d30a8e14e43458cb7039e07040a4821f14460f1442e421f996e369413a8217053200a46c0862d005a1ddc27f8baf0c0e36c4302821f0fda1fbc41287b9070a020c38f8e6c8d17369413a87d3005236040308a751a2604ec510828d1b721acc35a8dc51b6a1dd43454a218a02141442e83c5260e269a4afc437087e11046d8938b1b692346016877704ea08643f787b90052360435487f91b7a237468947f980aa04dc03f47d38fa634bc0de87d325c61ddc0148d8111a232dc6d2827514420a3401b87f891a31f4c697877700523604281850109fe151c29c807104f606fc0e68a21148a00dc6e091190a161fbc6d887b90ff218b43058da511a217dc6728141010628b421b867726a5234627f80491b364fdc21b8db50296020a3fccdc10a8a14e46dc87430e4a29223e9c4ff0332151c29c8505033a00fc0e74777860a0c6c1918dad0ed700dc6e0429f808a43b201bc77712bd00a6014803706360c246d683871b5100de13184ff006e1fbc3dc829f0c0a180c2ff8db11b8236e45d7928b19ca32dc0198057027e01fc03d8437037e1dac697433f893613e214fc0370fde1ee414f8db100760cfc67287f914ea32dc02b87d3029236923fcc037053e36c401d8d1311a236923e9c26325990cfe01480370fce060c14f8db100761fe43f687d3067e20ac85749698b2a165c1d4433f9b5a25a46e083871b520cfc69781bd03c205fa19fc03f067e43b24b4cdad070e42fc6d44935837a078428581848ff300dc14f8db100761fbc3dc82630ff232da20cc59309fe161420c429f8fde1ee411d8ce509fe0a7c49a8cb708a212548ad49358066098c3fcc05720050a7e11d8ce50066098c6da829f0086013465b8d2f00ae050c4b4429f9b6a33943f787b9053e1fe46dc441983f210623fcc6b51b490a7e27f928b1b3632dc21b8057126908ee27f8bae806f098c10d826309fe00da014c263047213fc2a2854706d20a7c11d87f50fd200a401bc6051b622ebc95a8ce4805308ec3fc88250fea1fa42a2854704720da414f8daf06aa098c27f850521a200a401b8d2f06fe06e40cb423b8a8a151c11c8369053e36bc1aa826309fe08ec0c187e7155244fc1208db90b9e434401d802d1b624a2c65b4aa984c613fc000805721a2437c65b86051b724a2c6d8429f860a0c248d88da8847736bc1aa8263047a2aa46d68daf06aa098c2ec829f1b520bbc004823a853f187c6dc8daf053e36f42a2854704720da4281850506060f041df89269553165c2ca83ad074d29d601e85010a0a02dc9cc497f9a7a06fc662496d9a6606fc65d453b8a7214ea4b4c265005a0c840df8dbf21a1257e307857892ab178c2f2869a8f0b1c7c644878d0f0a32024a9c17323f125464a884df09ba27624a8c9d709ce323225bc5c70a8612dc2cf486f90de) (ReplayFast.packedGroup 6 0x25b483040738436180401a83f501660c14306821309f60b046e78ca91bba198400783351b921afc1518801102a4194449905505e2186c311862102ca059c32a86570e3e10dc36e86df080a1d843ae8509046d003e6e58dcf09fe151c29c81cd1a6625b428581e713f9002600080390c020fd405984ff0a8e14e410d800904be0a2c111800f00e605cc28581cd037a28ca039c28b04be000405980730676352c656882f1a5501ce145825f000202cc0cd86611a06201c0398cad19660cd410886bf197d01ce0598141258d003e6608e0f105e362a004c21b000200e4300803507ea02cc182860d042613fc2828073001e330469c8e0f0282012c19a86611a0637a440086bf102a1edc82a82f10c36002432b843700fa065a007c0390002086c039821f0166003c0ef814104760cd49638d4a847700e410d800100e6087c4b441df8b2e165460a8cac801f086c300803501660c1430684fb050209a46538cd1195a32cc66286611a060cd43168801100e200c65f8655102a4194449882b0d7e195c38f86dd07620bc400786df086e1d843ae81df02ca188c3108509080a08de23d8580843f0cec1608d39195a0a0442e4073806a0fd405984ff0a8e14e40b9850b039a087c19782c1146621740de8213198237a4707807302c61ebc681421f82e60c141db85390a8e073427f8dfd198a25fc1408a248073180400080b3060a0104147821f043600e42858237047611e423e829f1c42386c68184592422396c400871f2676224c3ad86e2853f142c01a8001016613fc0f3829f1066249421b82bf27761efc3dd87d120e6340c49a8e0e857f04ac0538d8315690a7e05987c50f5908ee01a80b3081220dc41990730f8a340c06c81e71c4108de28586cd006a373c0f3823720ce102211bc63909fe151429c847d08fe376422c921115e61d043c186bb161500e610d821f051e18041fa80010166084c01c847908fa08dc6ee8d331bb2198419a84591b92396c35f861b21360a8a11bc28f000202cc10982370cc2340c400823b1a7a386c19a84591bd6396c35f861b20a908ee00080b31a06200c415828f00820c1411d83351a8a116472d83b3267508ee00080b30196165c2c985010a0a15142a3823b0c5a018407a8ccf004e0d9416a80c88477340c40087f7100e1984109823b0bb21afc6f48d891be209a422c91eb047e04ac02980a684774154108861b1b2a116472d42378436066e2cb8595182a352a01cc21b051e01043008001007200d40598d4b1a6619841518801100a41943e1840501aa10dc0958131014e01746844039843e2aa2014c60d211100060148d570002066c01c821f8582350a01cc0291aae00040cd82371b8200e410f8db11b72369427f85450a7236ac3a182830e4a0a7c11d833b1a5e142c4bc8be3013606f452c429f8052184c6ab423b8052355c000819b0082415a11bc50309fe151429c8617067a08da01cc03919ca05146d242378e161c243b987448073066c6d28a751a2608dc09d8038846f00a46ab819b0082000415f93eb1b82087c6d88db909fe151429c829f1a5e36ac3a1850b064a1c9462540398052355c0cd804100020afc9f58dc11b72087c6d885fd09fe0c1419d832f1b5634bc6d487250a1600e435f8979107a055421d8db4843f36e40148d57033601040008da509fe15142a3853920ee18642288db5046e0afc53a91d704664fac689832f0512027c6e08743027a087a11bc4ff0052355c83b819b08a236d430c8db9008200046d285450a8e14e467281470582448411993eb065e0a2404f8dc10e86087e6d58da906ce360439283531389066e6d582370052355c000819b058244820cdccb7046e087c6dc80291aae00040cd8d2f037e14e42a381cd0a8636c4230843f14860c943b54237843e36e465b80291aae00040cd8d2f037e14e42a381cd1b4a0a042a2833d1b821d0c3928a29044628da10fccb70052355c000819b1a5e06fc29c8547039a369414085030a0213fc306821f19ca08dc145862d144a17dc11d833d1b82142c6d88241a31e19dc831423b800200a46ab82c120e9066e27f85050a8e14e4025833b033508de6c08057005636940a08281000206fc03d87b3046e08ec6d4830b10d908ee28185050a8a151c9188302846f369414080010052355c182832f10da36a210fc0291aae183465b80010a8a151c29c8047057e2e4411b881105160cbc69781cd1b020d9c6d48217837e0d4c51740018052355c5228aa90001061623c918e800334bc0148d57043e291427f85470a7236ac00083371b82061410b823b1b62142c30082c320b609040e68a328483097c10f8a45060a00a46ab8a751a860a246898db91b021c9446893f10dc508ee11d821e830b37046d581bd043e00a46ab84ff175e36c4285884900721d6c5228305030a1f54419840908f24cca000cd2f0002085e0de8daa80030e0412f83411a5e36a40b18dab148a0c1410b8d8106a60dfc41088232132060c3e782ef02fe17640008240842f0e041a0821f0052355c2a3853905120a2c65b81cd092e36e410b89f8870300a46ab905b043d0d064248d2e843f0e0410f8da51b560d0434582691b0224041f4468b870213fc1a0928b1b62257c6728a451b5a00a46ab85970b2a1a2c69781e71516142c67f8dc08d1700a46ab8dad19ca0e044af8dab0682)) (q (ReplayFast.packedGroup 6 0x14048ed40398526235c42e400f8772227a004c07d00a600e40048305001e0cbc0b281750a720ccc2a2821b0e86199419780b3060a140c28082211af635cc0df86b305061c946be8775032e060c318869d0bee342c308813123d6431c6b585dd101a142c44986de8307359c2a2854706d20a4c6a9835517a505d60598d2902ce004696287e6801f01f401c80090a8a14e40078d3d00220cdc6a6821b0e86351c141872502ea088c593417583ca2a9a008c0090536032c1a682c7182600446a7400f819601f4004829b060a003c1a682c70306304c0b387ed1056423471280118cca183c3b88682801f01f402980390012140c28084ff066e003c111822f0cca086c2fb86310022079c0c28e3d1b3209a4545850b02ea38aa0c2c28325c64b0a008c5390a8a1d0c27f8e23030a387470c8725050649ca007c039066e01f40298009053613fc2a285390022388c0c28e190a16003c3a18e1d0e4a302a0c2c4ff02eb12548c7401181660a6c109801101d70fa444f401189fe079c55188eb0062032c2cb85930a02141449f814525c603249dd898113de1efc0ab8175008203ac008418381960a6c6b182c703ce4b8c4f5407d807201f40c1832f1abd060e69c8305076e37f203ec033001202cc182821b1a7201f47054165806600c469440538072014c197800901660c1410d81850062060c0b28e308307086c05984ff0a8614e40a386b51ae6382c0b387ef0f86035423c847d030638aa0efc2831abd06fe2ff85fb1af5065e1f3879c830b06146a240538012014c6a2821b030b1ad46a34183a4424d44021846280a700e400480b3060a151429c821b00a6386c71881e703060cdc70387431c6a0a0c3928aa704462a3a0c1c03102cb35bc03ec1652709014e004821b046e1ad470e4039807234dc00480531bd602cc0a293bb0f86203c10d8df31bd20a0c1734053806202cc14d80531aba059418281671bd1014e27f85450a720cf46f48df700a637b4007850b0e8637cc141872517c6088c6054053806213fc8c7907708f210dc02980d50f7e1edc03e8cbf050206fc041407d89fe4a2c2288df30d6a37c2029c147028237c42288cbe801300e4059818300120cbc0294009807202cc00480539bea065c69b4009830601f4059829b060a13fc19b8229044608b411d80091a72383c6c58e110062079c6818801100a1fdc3e1886701b2330423c829f231e380a004c07d030608ec1828009076e352a004c07d030608ec19b80b3053613fc68188050f861aa40298d2b1b3e366401881e70012061406c405380fa060c11d80b31a061aa440087f7045208b4111829b060a09a443392c7259204ac0a38053076e351c0ef8d8d1a8908ee19b80b3053613fc6c78e211c4637f4134823b105e3874662800925163862114c18300fa02cc1148d8f1c4237f4134823b10ba20bc70e828f198908a603e80b3060a0edc6a58d391a561984134814523d5087e708850b1c05060e05981831a5235dc0cbc031032d060e03e83050066060c3f38167045208620c1c0b3258901f601c80b3060a01f40c18d3d1a6e352c69c832f1a060afc6944183807201f40c180b3060a087c12082ed0666390c70882eb1af50bb60598e211bfa358c175cd03057f2fc40b34241866e0cbc711421f807201f40c1829b0a06140427f821f057e0cbc70e862d0516183400485f70482386215fc03900fa087c01880b3060a065c05985030a02383c6bb8e3902ce18b43f390730546197487d421f8062060c059830504760cbc3548e0f043e35da11dc6a91c41060e059829b060a37d46f58d03100241746f481671aba060c3548df283070cf46fb828b001237b4160906280fb060c316823700fa352a11bc305076d060e18283b7075a02cc6a58d0320e6202401c8d370536165c2ca83a705e608dc1eb825d04ae019c0c14237807234dc179829b0b2e16541d380cb113e4f2c111825704b634e416a80611a1232b414090c680730a6c2cb859505d200e41d683a8845309846c5422181660c1410fc16702cb05943f742118a0614048ea4185830a364a0cdc26d1ae5065e0cd8d02807300e469c80b30062065c0b1803101660c1417885dd0546066e0b28804807302cc96287bb007200c43d64039860a02cc01c92c50fce059c69e8d29067a066c40b880320bd066e6a686bf060a02cc9628809217e0bb43d88d2b069e34fc2ed8d230307342412f90c6807300e405983051a9638840b1819b1aee059c3f3907303060a8c2ee82f0833700c4059833d1c860c640cbc81902cb1f0c3d6403981660a6c18284ff1a062004839905d102a20240b280391a7a059c694833d1a9a002485f8d411a564a2c145821e82cf00cc13a82188073205482e80b304260c14018816306320bac178834f06a60d442e985df04420044029803904be361c6c78d9f067a354a01cd0c70072342c6a98d6705aa0a720b2c0b31a061aa4400881520ba0c140b28d471c3a38f40188163067a0bc46b985d304ea40520b2c31900fb1aa46a340738a0613fc304877319d500e601c828b044608a46c793eb1b3d00e642e8d87045a363c8c98d9e801f18342cb859500720024039828b0446003c4088c14801f372c27f85450a8e14e40e6800f1a6625b4197850b1b0a0d9c5264073801200e4000860d00e608cc02585390a8e073427f8dcb1a66) (q (ReplayFast.packedGroup 6 0x188c30b8ccf0c9a3eac1308f808c9b098c7bb46239eaa3d0414082691cd6333c79a46218c2e3d547a082811cd5185e30b8e8f04ea3a0a30bc27b2395182607c87cb101d12ee1fc83fb097603a22fdc1fb173917e62dc87510dd61de22efc1fb148d177627f93d68bb327f453882031615175610485d383fe284a2c0cb9f1c75149650d81ff0a49070e0e290ed0385156e00e8013033914961018a048a13044481d45018ad611ea27dce9b0e81121626d83ff090913ce3c78118892f15842e6447f8082350c1c1873e88f716e4890924b2839102633290c0843f2dbc10f8f0687eb0054930432d9e520cb419183251e0d0cb678c832d1ea90f9e2b890788783052c09b8eb28773183432a43b78c5a03d40d59139206e19621d9cbe7164d0e26548878715250e062f690b886ff1d2c4ab92ce86af0e8490e83a686ab237c94c403180622eea1a9c35304f60a0479f43539f4e09dc7a843518ade44ca1a4c4dd0d710d068cc855a867b471c1b3430d86120c347b642019646339c106820117010cee0cc890f06890cce2b8910c82470b4c02e84b302a60304091432f94462f3c1ba8bda863317fc13f901485f713744ff42f18bc636da177d39d16f10bb637286ca85d715a420e42bf85f61b2a159c5b70a490a7e76e813f1d450a6e2b6845c84930a2c46e4237a4a23a5a115c237142908a611582288483004c8b9423b83f608de0ff81fd12f508ae0fd81ff148d08a6506820916bd0886103899c843f3d541858f48842f07f44df417782fa05dc5284213802a2112108c1ff1705077e0d38dd1225d06fe1018a70837b08044c6419b82f62b920c2c20314ed05d60ff8a1882cf0b1c6094165a14a399a0b1ce7b04e63eba08bc3e3022d003e1df800e80e715142a3836480130c140b3816302ca00242fc821880632f141e88b1c8013058c0188d7700121aa46b9400982c600c46bb8d2902ce0024000866b02ea358c0f3818500e60a9453e40739a5235dc3358073030a05d431685030a0219340cd86ad1af9066e27f90070ee20d320c2c60709fe304c2ea8aa31afa1a0c3b886af1af635bc28584951ad505d6303866b0576304c6be87750d05058e0cd82230b2e032c0b18031001200042a185450a8e05d431b941f05124c040f8814502ae06144c8419b82ce002400082b910b906160ab924682c7002400081750c5a3adc15c85450a8e058c0cd83ad030a304c19b93011b42335c7098d4f1bf20d9c10b419b82c60024000893300620f0471286ad1c41058e004800117c211e449981750c5a3adc0b3803109fe1dd43b881851b1e331469e8e211c460504015886700ae1fd43fd88390f7210240b14185801200040ba862d0c363adc15c866b02ce140c28084ff10ba193c9809077033634ac0c280c1113e0acc1f4419b89fe079c55189ed037a087a0b3c0090002097c0b3826904d606fc15c819a837f059c13082691abd066e3e68cc0832f051406d4167832e059c695825f0012000427f82b920c6304c6c98da112660f043b88d8f1b4e367a0cbc1671aa609d46c54167801200040b3862d00e7140c280807282cf059c0cb81df1ae5065e13a82791c15060e54c8aab07a2299a0b3c0090002059c0bac5030a0219ac30985f682cf18b40b38281050a382a0b3c62d02ce33341418cc082cf097c00480010bc6010411985010a0a0184155802680e719ac87d4053859a03d2018c053006234e2029c0310012000403989b3077e37f403981e700a6002400089b3077e086c01881650306059c0cb8305076205d4414419784c2066a0b3c30502ce354c8368218830718c4108834c82cf097c46e819680e701cc1d681e702ce060c029821b069a084431881979aa609e46cc418380a6059401883051a36209c3df8175a0ba4ad46af41678062014c0b2816704c20c1410c87e91016431c68d41679a16209c3df87f7043635cc03ec26d11a101ce0398031077e37f2039c031001200040398dfd1b160e3403e407380a600c40048001047237f41c68c1300720d240398e1282c701fc5168e1881d709b49b788d080a70024000867100a600c41828d391c16059c70080eb1bfa0ad41c6833d136601f46f48e111a36362c0b1835704da2344838915e81d7059c0048001075a0ae407541678012000433880530062382c69c85030a020b441c48dfd03ce059c111822f0bee18c46c5826d14f9059e1688a9480a7140c28086270c1a17da018c0530012000401882b5001d01f62a28547030500c60298009000219c42818501006218c42fb822b0c2e428c933403180a6002400086710a06140401885f7045608bc306807d10b900c6029800900020c140b38d8f1a5605d40f38031105a1f0c4138d0f057226ca0b3c62700fa186c0298009000219c4182850102ce26cc42e81850062065c0f383b1113e20a412487f7153213cc02c83531a3e0e4c68c41979a3a02c409880590fea45fc3708bf2830b342409890bd00b1059e00482b9000101f613482831b31014e00480010ce201f41a680530422186c318829311ae0d0c0048001060a0bcc1c9818502ce358c6948d531ace079c1aa8a80830b1f9c3f69099105605d42798e17211a34fa0bacd8f211a34aa03ec3bf0012000433885450a8e05d41c6834900fa060e835838906c905d600480010ce20d0c1a682f320d601f601c80538a06) (ReplayFast.packedGroup 6 0x291c5388a4e876f089454583b7154607f49e283cb18320f2c61788a3079630741e5875507760dbc6ff89bb10a615cc36f809b003600840ee918d0187030c2ee45738cb22e8c7e743cb8eaa0eec1eb82a5079617d451043cb8eaa16e42b583bb14490ede1128931147d0896545889f14a62cc41e585710e8e07ac1e182250e3206ac09293310fe64bd43d790dd0a0a05b45ec8c6706ce25b431f83b71c3d08963a383cb187e31dc2b88c8303d63144092867f18da15cc5ec93e9233a06940ce9259044a297c481457383d605f4092871307a216bc0e98c23166e319c04e857318e62e5c26580f71e26055c3eb88aa966f1c4c1e88f8923f2136c31f920907fe31cc2418071021e39c21e5c74703d60494750818f03121bcc94685b90ae225343aa867f0cf619d48dc8e9b013a305c5ec90a5184648dc52f8a59260e1b5c8a18cc307952cc6545876718fd1d1e6418c3f03d632045938c5103561d1c63b91e1024a156498747479902320c61f876718fe2c9c62881ab0ae225340f5812522724bd443e90dd0e8e308a593c5b50dc51d9e0f5876688870dbc2214b23945a1172587c09d02ad2c368d481e895e71a4c60f4a8b95162bcc5868b3912622d3a586cb03040e26dc8968bee96070eec4734af3951606e45c08905225a308a572c169247d2b563cc92d4956b19641bc8fce944b0a941eb91c50d42367451085e70d8e1bac33f8e85283a063c5128a3095172a2c44f940b146929361bc8a4c95172a2c4988b81282a294a551c3bb1a49033e06789bc9517308c51f90cb169d0dfe36a85b506fd29c61b78a4c94bf0f0c66d46eda48a087a17cc6ed05f1297661583ff18511b7e04d91370dbe4672086c0e9021a19ca52dca13072d10b693e93ae879713fc21693050aa907e600a81f885f30be41e54a59a712057a52bc3cf0c3907e623881f8949b16bc0be90ea945328a45d44a45897648ea18cc02d06310bb638a82ec94870cdc98b493d8b5e24f251ec5ff254528de3f68ae4882b15ac20a4a3380924fda517c5ed24fd114e2f18452824f170c09344a98f1e12a2516c3f724a91b5e2a686d6898f157c2634a298e3e2d720bdc17b1c5928969ba87a68ddf1d5c3774a238312420a45bc5c70e3a22da50ac1a723651eb61fc83fb0f591d1e38c853307be0da412787470f3e1bcc50a928c923f15c437d8191282e247c0e391251429251e07485c7128d286e37d8a1a8823435c2084415831e1052510c3a1243e0e9a50dd0f514350a6e214829a80d307642e48068822f076408b4a1b8df6064448f9417212249e439f4a15a4f21d0a034c71900d1284e0c4818f022111be38b8e9b207a11ba4dfc4ff2756100a207c6f30b7213fc2e481d90eaa26fc3bc83c3076a103a4f6c6450e8527864f0802693d725ac43e49e183124bfa4e2c4bd01d126fe2e481d90eaa4f7a4cec4ef273d266e2aa806d052126365f6865692f703a491b407385e62ed41b0933900e60ab41988cca92c712ec74d4069a1ce01a42aa433d821a14da0eac1a70b9215c44b1833d03aa47fa4b6c93506cd25a60d48087039d257e5c791f917110f2e1e5914c92af16ec73b493f8e32427a49ac55506622782499c3bf0446336a487c11d097d24060ec83e323d91f3e08e883c867b069c2b887190f9e1fcc998885f0a0a05b419e47478e821d1c3a24635910e231207ac7a703560bcc88e8367004e03d4155863528420ea2475d1f70a21234631f8446912719f4678486da06647e23bac7750f4521262ae8a14908b1b341f340938026089404991e6907b069c9ed48338fda06fc63b482d8fda31da415c2611ead1be62b7809d25f90d4631c835085e315c43cc929d1782442417886f90f9614fa411d37902bd2086048938c9033088c48148178c7a0c5a40ac09d0ae5204602082c6900f4c5427a48058b0e16643bc46798cfe304a1e3c3c70b761bd433c8f0a90071cfc38a870a8fdb06fc61681bf126230222fdc1bf14ae2c2c2fd8207185a44b44bc45fb837e17ea3eac3db133517ee52b85fb16151f4e081902a8f9f17244b593d48f9b16242cc84a28f97027452f47c58f3246aa0dfc1bf15ca06fc55a893115451ec630b88d68a67037c23881dd020246920dfc1bf0a6607fc610941516fd1ebe1ef85d88f5b130c07445338a6606fa3cec3d524dd17660d58bf51679175631f91168a67432c0ff8b4d12622cda1eec4ef013a4dea0fac0df220506fe0df879d07ba17545868ae50b4e158c2ec820d03b20f644bc81f50a6603dc58184d30b9a21cc8c28b0e8bab08241eec9fd14a2175410581d912f20f7451e41bf837e2b940df820914a1174e349929a837f06fc1de88e6837f174c2ea81be8ba7174c4fe479d8f3a1eb452e8209161d1eb63c48b0d0412296a3cec79d14a20824572479d8ee61e0c91a47738f1e14923b5c2a507ae48f41d087550f321de48b686a086a302741a8476185aa42b23aec0c712711b8e3a5871303460f445f488bb117a2ee440e87630ed2477491646df831e0c52034c0690a86167c25b8ba08d7f15b405246bb8b920c0c8d886c922c9066e023920a82ef05dc0cd89f68d733a341398f7e8d172f1c620467181d2171c86c43178e2247ca079c4ff247203ca186c30d1f863d241918fcc861b0c347aa83171fc9197668a8d0d02ad19363aa83a88c470a2c31693b28c2f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22ac02380af27de2e3c7f540479f6603447f8804701df1ad47fb404781a23fc47d98047015a01ee3578ff8808f3a5c03d80471db603447f881c11f6605040158613057203bc5d08f990f763fac059907307ee463c6818ff90c4e4a4c2fc9020838341ec7f5847d087a2bba068ce971f66011c76d8141005601ec0e08437043a3fdc5f08f99016603445d487be846f033478f421d886e131476d88ab0c72113c5f08feb1f3202cc06887bf0f764194839921b1a06174420388792185070674b8fb3008e3b6c0a0802b00f6184c83d80bb1fee2c7c5d487bf01de06ee8c18be681df0ae406880b31f3102ee76d8be109e23e6405980d10f7641cc6818ff91cba12cc12f828b1569011e7d9807b043a0b0c023888120b64804309918326663fe43548ff70516433c1708ab080f73a5c11b807b01de3ecc4558ff1086e3d7413b802d01763fac0dd92a50432180c7fd80cd127506ee09587ef0f72070404140bb84ee02ea077c43702563ecc7ae8277005a03bc76d8b9d1fd6113c7fb8a3d17521fbc3df8be281df3ecc7ae8277005a054477b87f90f6a1fa407783191fed03be7d98f5d04ee28cc1078fea80f701ec7f888ab01de138445540ef89ba2bba03dc23702563a5c7d98f5d04ee00b42358edb01de3fdc51e87ef0f861ee4068800700f601fc58f81bb0c2228c478f40ef846e11ac76d8e971f663d7413b802d0c0e03bc10782191fd628c449dcf1f06423f4a077c12b0fde1f0c3dc80d1000e03ba235c12b1d2e2d740a88ef708d624ec7fb446b80aa2d747f58fb31eba09dc5fa84f1057a12941078f990fce02d46d942379d2e3ecc7ae88ab046e3b6c0a0898908d610dc5ce8feb130e13747f84987886e113c5f9446b915626244c384d909f23fc211bcfb31d2e22ac5a6843708d63fc411b84dd131111ae7ae8fb308d62fce7fb8bf306312d367d98e9709f23fc411b8b4d130d198e227907a81df070403d40bb89ba238a057cf5d1f6600f406584c502aa50147fb8279181202ec0778f99015e30147fc918309f2184421b866298130554a028ff704f2131406582bd1f3230147fc922709f23bdc21b8451016a198e7f592030fe2238c3f385a3218641cc43a82a31082198c2434c05a80a2fee3548ff692773d7474b80551f6609dc7f58b1f12752fd67ae8fb30c0e28cc34291831fd619ac7fc86051f3235549754bf384ee00b43f787b90ff21aa477b92271ff111ae7ae8fb314663fac30284f9086e131413b802d01964a943f888e30fce1fbc2d190c3213241cc3dc88750ff2210477b8487244e11ac7fc8d0310ce3e647c382cb1bbd2fae01e81551b19275e27389d6964f00ac59387310ff12f8e3dc80d1000e01fa5e2cf9917c62f125f3c6a91ff12f8e01a882723e21eea5e9cfb31db63fc45e0c47d028e00d45e080db0ba217f43dd8ff720e63adc5e7d21b1f312f2651e87ef0f86209c5e2c6a91dee3fe40a99226978300d40a3847d23a2036a5ddc03520ce10125d4c2850f6e1aa403f87f91ff2015c77b869d1f0d2e8621b8e97028200d47f8847d01b61efc3dd906520e610142e8921b17c23e625cecedb1f66050401a8f5d04ee083c49d87ef000e2faa5c8cf990166340a59ecf5d041e09d47e940d3816600d40a38b3d01a61eec7fb90731712340c7fc4b8f9db600d47d98f5d171e1fbc3e188271dee2cf49488ff0967b051c59e80da971f083c51e825f04c23fdc7c3860721112e26313828f22352dbe76d802b1f6605047ae82770c0a495c06d49d789ba275a069c43b08fa17f406949d789c2275a5aec61122f52d36220843d1fee4fd47f54b3d88fa4fbc7f54b3787e62b82598c2811fa52c9e058812d01a12ad677b82a11f0d2a2e259904094b331b463b83ff18cd28fe4e782e517b1289664183d118a107060e08fd293c700f499a49c3a7022bb24b6d295191e136c64b48e989b6277211bc147027a052c11b48ab87e62b9a369cae90da628da451c5b11ddd08de77b82371db508ae83e8d028443088411546838bce17c434147d7899e45723d7cd6516f51da6590837316cd1d1e0818a588e573c247e346df832a1df49a246418a3e0ed2110c1fb044117761358f348bb333d449a4573a71e46522b2c14f05210f2e2b5912124964fca1bfc71d11d109363aa83d90e5a40c45d885410dd648fa112ca0d23c2286206fc0df10fa06940d481f4842f2a2c0fd8a8b044a085c1bf8c11146a0f2c0d58719125e0f541b2836905fa2fbc49f824d10ba159451c85b50e961fcc2ec818f004e0abca04931d020214cc60082e3180a18fc34684db216a1da22b2c1ab0e320f541b4824f049a24fc1b282fd0eaa0ef43cc91691fa6496c9f18f5d013209ec74b43cb842e08941bf8bf718222a2c5fc92df164e28e21dbc2a705c6356c16e437f844a2a8c11283bb06fe4ba460c437f844a0eec10b8a8b06fe4ba41f98799183a2c9c618437f87764ba46194217844a2a2c10b8c11146a30345fb837f07aa502498e8c010aca0edc97a856b07d21fb41de91e114710ede2b2885d0e56190451c83bd156a21721bfcc0d17ee07ac5fc83d106fe28e41de92e91eb50d061a091f8842f089454583b70fda2a8c1dd821725d230ba10bc217077631841e5885325d2306463085af02fa29c436c85c50c76316210bc21703fa278a10bcc61042e29c40fe89c28797) (ReplayFast.packedGroup 6 0x25fa076c0ed0cf319e475c46ab8d561adc7d8497f9f5a1ab47f740ed9152059c44480b701d925de4f48795119d25464a8878f1e2925466198795186924ee3728882900f19a440348a987e622a2477c60f1d7d233e4f3878713c922ae3788f0a91531e2c0b38265110220aa444c2e10f7522066c187ba905711041328beb01e320ac35b80f11ee120ae7d6882b1f0521e63789160826b203482e92ea80d718340358dcc817702ec7d78fa3050e39ea029c053026a39ea036c55b235d01ae3168cd500da01aa433d2ab0e8903ae07583e6907344ec47e825c904f0f644c942a1854242ea3fbc40b209901fe03f941a892308244bb413f827e39ea09ac4911f5901fe03f81351dd51fbe80d890480bf017c44447e780824ca209fc13f1d8d09b613682691f9d03ae399873901d503c63f38f3a81d72ecc07840d981d603620b1c16304da09ac74a426f9f0a0a0c7bc40d99ee2036473740eb81d639ec1378fa281d709ac07547e784c609847d1412f825e3abc09a8e4e8f87429437f918e82ef05dc52047bb984e1e3c61147b3838e23123c8c9d113aa1e344e7478b97b21e3c5ef472b841607fc4c946a38416269a035c06b212502ae47e87450ada02aa301c603194a32843c38c9e8c071e2c3cb8791194517f64bf8dfc89cb13944a8426584ca4ffc7bc42658bfa09949af8f4a8bfb39941318e86894f17241004441894e17f47e782631eb110f67a582651ef110ee21d8fe908823a4221dc43b087a3a52185c6011e8a0c2c780460186120c8478745fda4e2129a13dc27b1eb239941438f4a84f717f413d827d1d290dde5e3837714a917f67e7827f1d0d04be097813f1cad129e7c28f2f04fa3de2138cfaf1f460fac13882d71ee1124609c8eea88d72b9c3c78aec81db11ac076447d8dce0f4a10ec319043911ae01e829088370fcc56e440787e63ae2202c60d11290fde2e493e48633052c0a08ed680a7014c749813d1cad09261498631278108ce0208dd681b706d41b340d781ae000c06d422b801233ba10ece4f028e002a0cbc53d0985048e3788e9b0e8a14f431b40f1814e02ac2b8938281df0a141358f8481d709a474340d985023de2069ce231c32142c69e40bb81763a541408fce81770a141418e8680ff0524a08407d886e106a029c14b026e3bd2023c2c907d500d6378871a80573ecc01a8ff101de011c03f80351fe200ac7d98d43051e0b0c72e8edb086e115c5e08fea808f3d747d980531fee09e401a8ff1008e11e403e40539eba3ecc023802b00fe02ec7c38261006a3fc423c80531f32034c76d8033028e036c3df87bb20ba41cc80a85d12435034e7d980bb1f0e09847f88479093e3fac10788e30fce1fa421b82a110163bdc20482db07d63c5c17340bb8c4e19941468e5d11ba06ea029c07f006a3fc40158fb3008e11e405d8edb0066051c06d87bf20ba1fdc0688ef700a63e1c13088ce80a7189c146805281a30b4c20440bb9c4a389c24884a1057a02ea03fc0351fe201ec7d9407d80fe3b6c24f88ef1fd500d6068802b008e126c76d84951fd600d47d9847901a63fe433280af1fee17f40758f99016603645dd87bf086e1fdc0788f8700fa3bdc0a991e281e3010403082890c62029c275869881d700ac06880d31ff202bc7fb86130082011c24d8edb092a3fac01a8fb30572048c1198ef70512209c0758f8681a70344023849b1db612547f580350932123423c8e251c4e034c7cc82b9017724e405d40d3816608ac06c40d1808e126c76d84951fd600d47d98479167a1fbc3e18196815f11645c4407f828e00cc4548a3c805702bc74b8fb301a63fc40778047015e3ecc74b80d300fe3b6c01584791fe2052c06d87bf0fee1eec83980f101a23e6490d85d7043a3e1c02b826b047d0876313866504920a2c72e81bba0561a62068c047015e3ecc74b80d300fe3b6c01584791fe2052c06d87bf0fee1eec83980f10f8e0ae44d98ef702b6034402a80b11f0e09ac4db8b27099a03e2078cedb1d2e3ecc7fc88671f0e2e447fc8fb31d2e3fc40a582b9283e3bdc0ad84bf094e26d203fce9701a63fc40a5804708f2127c161905b1fd610f403f845f153901fe017825f05163e1c02b807f0f661ed484c8839080a173c11f40d3808e11e424a849b1fd63b6c017814101b61efc3dd87c30fee4194839880f20a23fdc0788f8700ae09ac4338ff901a63e6490d85d7047d03c624d8edb092a3fac23c862d0516396c3d2843709d2101407485d10c02486c7fd8f990cd61ba484740d38282189c54580d11f0e09ac17340d18c4e1834821828b2056195a05dc3eb113d02be74b8fb3008e11e47ae802d04ee02bc76d8b6f02823fac06d84950c221efc3dd8ff120ba1fdc8398a3d254a4ad47fb85cf0ba2180c7fd80bb0d5e3fe44938bcf1c4a26cc3518ef700b23e1a05dc4951fe20fdc7d98f5d0d5e3fe431388930d8a1caa057cfb31eba09dc23c849b093e3fc47f5843d11c5011e06880bb1fee02bc3098fb30376011c05792a11fd6034c76d80bb1fee3ecc15c8bc481a70b0c0aa80f0817702bc7d980471d6e350c93c8f9905863fac76d80bb1fe22f4c21b80d2817702bc0238d4305863b6c93c8feb006a501422c812b017507067d980ef1fe102be05780d19fe222ac26e8b36815f3d747d98047115602bc76d803301a211645e48ff681a3)) (q (ReplayFast.packedGroup 6 0x199413880af00a60364097905b04f61162097c089059a18c4332805301b204bc0b386130bee114c1c182d3127502be02980890e7e091c1f982d10f5a3ae437280ae85a323bc33282ed1d71014e168808900a60ccc3d68eb905ae227a199c62d0f4a181c332895b04da3ae2029c2d1011203648f28ccf07d6014c199838287d7022430382d123ca0fac66780d9080e0e0c097849b100e1a02203d1e506670fac31683330f490fae6c3801f0c5a1e9430386570ada199410d8d711d360602168c3f315ba022414680d90ca2114c097833f00a50876378880482c7199430382d102c5036611a8c13080e087404480d90f5a1a9416bc6750cf609b46c840d98cea19ec06c80e3043a416c044863105ae1a6416883eb07de2b721f5c0890c6219d433d82d312b61e2c88a827b00c24aaa169c7c522121daa168c63125520b4c72e4047808e059a136c62d0cae15b413640d987e61eec1f9821d0f163ae456e82d10f5a022447783330e7e02ec37a87e702ce19ac16481f71d3623f43a2854101b10cce47787ad0c5a195c2b6826d063319d460942d1811208743fe86310cca059c30982d106322b7475c895b0b7621e218cc7fd02ce184c94986130c6219946ac8add05a63974176c46b0e7d0b4e27691630ada0fe42c388aa85a3022433283ef0c62190a138c5e912b5087610e823587e61eea10ecc130112091c122821d046a1eb498383f315ba3ae433d875320420c041764235843a0224123866505ae0fbc56e8eb90cf6256c33d82bd0112091c91e8878843b0224123821d02ce19ac16682c90f5a0fac56e8eb903ee0a340ab421d81120a240ab41f78de21cfa0b1c66527a2039c49340d983ee2312057d0211825022604480ef07e63ae404480af052e0a4c20d873f0dea11fc33f80d90cca23bc37288e502c6027c27886970f7502261f9821d01b210240b186650c4e1a6408780af0836181c11a809b051e059c168888911ca0a9c2fa84c3011108d610e80d902c6199431393610d31087675c80d90812058c33286270d32043c20d80af043a055460982bd05ba08d42a78733100a481a11ac41b1d72036433286270812058c34c810f05ba0fe430388790de2161c3a0853d240d087675c860705220b0c356416382c6254406c8163081202bc20d82970526199434d862f2566442423f867f09f203ba0b1c3f3083602bc06c86651d72114c0b182d3046a059c309821d00ba0104147873f0dca2394317874525621afa10ec665043a12cc913869909ee1254313856d085508d60b18eb9182619fc9288c130586233a0b1c4531d72106c06c866502c604bc11a82710cf619fca028afd09ea1a5c258427188a6058c097841b015e036475c88ef04e20a4c39f86f508fd09c63138651171222240b341639d72106c05780d90cca23bc0b186270ca2304c33f82c309f20a441fc93d90ae209b637884fa82c722a4149411b944a2e02076c0ed0fdd02be1f980ae81e33fb4749843f1fcd02be057827101b23ae43c5826d01e2416c3098eb90cca10243138699021e046c259845306324c4402080a302c60cca136c78b08820994204805d05a620ac0b340af815e0fcc3c540ef8b321adc3588fae815f02bc13880d90882184c07786b3221209b44a846b3a2123ae2301c7530d9640822cccfad0d663fb22b2cc8b12d902be057827101b2199430384090c4e397434c8e9f09da458c34083f90b0e21e2258c1630e7a11ae37288e4815f0fcc057445980fe26aa057c2711d721e2c057844101e3184c88480ee815f114c06c80f120b604bc057823481e3036433286270d323974815878b04ca5014078427181b24aa41d984410c26180c07790cf15b908d62358459096103be22080ef008208d2136c26d04e1130e81388c487f715a4373873c87f30fe41fd89c488d711ac75744b19dd604cc7d640d981b21a92235cec7027a3b5a229d3a1139d04fe09f88670ac9065e25880c681b303640cb82b91825106622b80430cae10649478452832f0fcc0cb4459828e04c477a4197919e181c06c866b15ba3ae4609867f12c6116432886470d5613c40a9819688b3258c4678eb9182619fc06c82bd15ba181c3c58d170d56116427881530cae1c5c31584c30b0e164c2cc87790e7243f49478eb508d5258e4678eb9182619fca0286aa919f0fcc467495b8bea2392467c26505221e2a444ceb90cd61ab649d88e486331ab44448fad06323a4a444c143028e39ea433c145027d1ab676383191c9d1a9635686a4870725dc3c788ce832f1eb43a986f11d361de43a08587032d058e38a88e481b30fcc06c41238082219a076c20d1209036675c841b01da184c06c816300821cfc37a86e5070619d44ad812291030104884933e82c7036407782970f1503be0b180ef1ee1036620d8889182619fc06c86511102258c278810f0f75258e076841b18260364147865111020b0c0b048818cfe13e435540d9982619d407688890836184c4b180d900822204988815325561bd425d84fa92c7304c33a867f1112106c076861301b201049889335280a258c19940d981b21e2a454d10924011a967d886a51f5d08ae1158dce8d5b1ab43598ff281df058c0778e6e84df3aec76a850b1db109b6136826e843b087473d8ec702863eb22b2c1491c9d03b61f980ed02ce22a42b2888881db0fcc07646ab8d56) (ReplayFast.packedGroup 6 0x8363958a69040a260a0fbc2fb13f507062ab8c6483771bec2b488a6830b25c4106820912f905d60c2817514050616104818482ef082410185cd09c229ba0b3c0ed092226120b1c1ff1709052627e85ad109905164438124827f500c533413b841a2a9209ac71114e104be3c388a28247254c0e340f98a0e05e40bb40f1a2a6464462940ef830e4bfa075c3b7004d036616284a281ab305c32880cd25c10346525901c816b06e478d837118a5016e5ed805b164102be5648b1706de2b6a056c0ad27924f0a056c1490276051472540ab95e6309a017cbb9005d0296917850881130f441b790d280f716b44754057827a051c725405582863aaa029cf1b065d011e4e989790e96454c41f802f8b5a4da2016c4dd139100ae00c8e971f66052401680191f6600bc0158f8711ba3fe45fd8019005e00b40158f8711ba3fe40338fb307e63a5c66a8b31134e2f7c08792e680570fcc00c802d1d2e3ecc135802f003200ac4d38bd903fe2c840858bbc805f00b400c8fb31d2e3bdc02a802f008e3fdc14286a91ff219943fe863101b2416c76d8699094a02d2023c0191f663a5c5988019008e3fc4017802d1f660fcc5ec89a70d5e134c0ad8ff902c62f52023c02d0c0e00bc316865700323bdc7d98e97166200b400c8fb31d2e014c06a87b920b6203c8638eda805f006474b8ef700aa3ecc7c3826b015e006474b8fb31f0e09ac0168ef70c0e03ac33286272552397404480a50d3100b600c8fb31d2e0524016802f00320702016c019005e3fc4023825f1f66015c1458fd3005a0b2c1c2807a805b00647ae8fb307e63a5c9e583c5005a00641078219125a3fac1908ffb093e08da02bc019005e3fc4023825f1f660fcc74b8f870d5e3fe444f805701a23e6202bc05700320b9c055880d1012173c2eb905d20e64bac90d8f5d05863b6a017c04700323ecc056869d1ff22fec02380ad07e600bc165829d003200ac6118887168900be056828b0032011c34e8ff904be3ecc1f98e971f324f2c96382e702a2126c003880d0f6e00ba056c25f00323ecc74b8f8700ae02b4057c0ef1fed02b600c8e971f0e015c023825f1f6602bc0568ff8815f199431384b30d31011e00c80471fee3ecc5f380f100323a5c77b87fd0c62199400c8fb3026e015412f80af094a1a62078c019008e3fdc7d98e971dee04dc02a825f1f0e03be30f80aa808f006477b825f1f663a5c0238ff901d60a2c06a86af1fe1035600c80d90cd6181c06a849b057a1a1206ac0191eba00b47d9813700aa3b6c05890c7016a203440584a50f6e1b840298cf701a903ae00c8fb31dee3fe474b813700aa3e1c056c6250155011e00c8fb31d2e3bdc09b825f07e6011c7c3828b015a3fc406c82cd2086377c0ad89cf212a137481589c881b33d747d981371f324b0417385d1026902b600c87fd1eba3ecc9e58a3305ce3fac9fd880c808f189c332860700323ecc74b8ef7026e015412f80d907f2011c07585f7124e02b4441893b0376408a023c019008e3eca06cc0191f66189c33286071d2e04dc02a825f07e6022432980d901d6249c05685bb0936125443c80e912ae2332075c019057a0ae405582e71db63d742e790a71019036600c8fb304be011a05dc2b920c502d60588609218d02be00c8fb31f3202d407c87c7217502ae85e823e814b0fe4332902b085212f410e9292811304dc135801917fe014a017c01909f210dc2278feb005e1dda029c437089e1fe40178fea808f0a847cc401981120064023805307e6019c66a8d1515ba44ec31a405380a60224023801905960fcc052816715ba053c4f18a75007a338c05581ab01d644ea055c14f13c623f49d940a587e63ae400c805300824cfc044804707e6019c56e88812556443c31140538112006402380a500ce335402940a587e63ae41f98add011202ac1278019014a416c1f9878b04f6181c32b856d0e321d04372831911c902ae00c80a520b6022402383f300ce361c13d878a814b022402382cb07e6059c052824f1d72184c05585f50be62392055c3f30032022456e878b0c2602ec13686570cea15b4887925a814b011c044801900ce361c029c3f3003202ec3c540198032106a01ac43b01e100661f98eb9011200d414680a500a6006435240a5811200d4146804702a603ba01ac053008e02ac9ac91cf0112092c14c80a507e623bc204803502ce0cfc35540ab87e63ae4044828b014a0fcc454813f08a50296029804701564d64044824b05320fcc4778409014a00d675c866b11ca256c01a40ab8112014c14583850d49014e023808905b2014c14686a480a7014c56e8089008e014c05582cb015e0a640b38651067e114c78b8e9302923eb2057c0890516011c16c86a480a7022402980468157022402380ab00a62b72055c089008e014c75c8089008e0b5408780e9048e090c16588ef0ea602ac39f86e50dea2882055c24305b20b2c31180a582ce0544355405385aa0fba00cc061051a20e439f82890cca18c412486f1239e00640524047846a106c02980471d71014e04480d900a602bc0978061015644a489d88fd04b502ae04480d900a602bc097888102461eb40b3866b11de07dc74d80aa824701841668d5b227644a41198166808f02240978061015e014c06c91e504b618cc95881232252011a097c12f00a61a92097c0890c62))) (q (q (ReplayFast.packedGroup 6 0x754500422587aa49bc112931d154607a411987ed0aae00b42d48a29070605f4288903310ea10248f08b3e881342845c54383805a2cb2112c1e90f3a08921abc02d0451089611981990fda00b43838209141a28648e183bb141107a696f82330fda155c01685a906ae08940f48b65175a05f41d786db20fd07a601685a907062d8c5ba817d0e262d4c97483ad03d215f42bf9281173220545c590a1234e21cc5c98cc922fa3ff20f4c02d0b5207a45cc810f102a2e2c85091a710ea2e4c3ec84eb161907a601685a9078a134c07b90c310e621d442a8cc90fb212a40f48b8b01962c3a1c1c557005a47845a0893116590d5e11987ed004a08962ab802d0412089429242d3933e1e344d1423384660b4a19ec18d06ae071a119c0db04660cf401681ff0f2e2eaa19ec23301b607fc1c1800f0fda00b419e919d02e64d1c2048b8d10a62cfa204d1a7172a19fc59f433d87064474410898b0fda155c01685a908122ddc38889291652441c1b9863d114a47cc220887b098a2e3419e8a2d135d10260168baa870700b450b42338f1e07fc1194357808200fc18c423381b6262c00787ed005a16a411992e9223a2d0c4108b510e260d5c4108b1d013646744a78173079e0e0c2ab8409168e3b0c013914110462d2c2628693241d10262ab84e1234e483c5a4869310d62d2a1c1c01f0bde03a407884ed208d0d5e38983730c7a11048f984c509a613740788b4b16921f4c5a342f18f1e268a06dc0db05a707fc016888d1325036e0ff80da85630f5c54d88ad261a0d1c12787fd23b2244c15887ad0dd1036e01682d30f2a0bc42b8878f01b50bc6016877285a7003c3f6802d131608cc97482d305e1036e49480db17590bc62b88b531196036a169c571279a003c974802d05a60bc45aa433da14217345c684d322822e6a178c9691042155c389874b005a16a44658027129e0f3c0cf927b09a62d1c8a08b4a85a700b45a142a18412282a119c02d0412223450541df935a1f9c0e341d5941a04d450741178c7a0dcc7f040db85420bc2028cb5b026a2da2023c42922822c8a012c57112d24bd40d593310e321fcc0108017004a05b43ea80db05120962017c94b1d3e0e0c34d402d86ae00b422c9415184d00b61ab8459005a011c0ea820b0f06103c3c89277142900b610581d506ae00bc2b784590b52011c86285b900a223641198479022e06245118ea122263a144e089d1137a1b34389836f005a47d208bc1d9034e077c08b89b88467236450a89b91392296c41e41d5841608ca017c20b005d03c62f785f30d3612ea017c45906ae03c401740698f42402a017c233005e16e43aa83570ad613fc22c842501d2069c19e928d1d4201340c482d3022e271c03481d4867b15ac27f80e9034e17243d08a1524ca271c27b89d126b64d22119c45906ae03c411941d583aa2702119c35708b214dca0a80f7081a0f1460f40f1867a03c20eac45906ae16a4850887310aa332425489cb01e31f3c4dc4047841600be1ab941508b210241ab802f142a26e2017c357282a11640ea803b06ae069c204802f190e275463e81d9143a221c6e88c57026a311488e90d7008d00be017845906ae1034078885f13a503c622c835701e222ec8198bb90465103622c8c2084671d2c22c840d06ad00be22c835704660cf44e9845906ae0cf44e8897908b20d5c017861d03c60f3c9a1423388b2309422c83570e9603c411981be81e3187444383cf01e108ce45d88c120662ee443d90c3219a08ca206d0cd08d508d626c928483ab082c1ab941508b210244dc81d908b20d5c0ea85370c3a0cf46e880f7079e11bc61383a306ae069c50e84590f3e461c57987130f0222fc42c82350a5e155c2e5900b095e10342168c70846b1c4c22c8af306ae069c50e91870b52483c212809d085a08d2237c459183504362b890f1282a0432235c85f13a100b6273802c853b1cd45d941d5834e28742e4829d12d6075222cd0cb06ad114e009801d05ad10fe4d690a50096497a215c1e303ca3af21f7c71722690d5e1f7816704120d5a159c4ff05650d5e10588870e5a0fbc1ec81d9085625d44b983bb054a0d5a1f7c20907dd0a6e276829a87df10fc1f7843f14751106270863b23e510fe581912d145510ee3c78c6e8857082448583ef1475106e48e87e10d221a3c36886cf20a9102608688cc880f1e7c3a243fb8b163a721f7d12d02cd0fae485889e879b132c29a43c78b5619b2035c28b00d50dde12f8376878b1e3c25643bf82561392076c12b01d90ede18d8600870b003c10b43838ada26721b8c7ed16fd0d5638a83fa869b053c4f1434ba18a14021a4c71508f90d1e0078bb4868b003c58d4343801e422a19fc00f06950cce00783468633003c1a64315801e0d1217dc00f06850bb600783cc85b3127c5ae4037801e00da07ac8ad01e901ce1df807285af0c540ca4069836601a2169c8ff233d0b462a2846e85431e641e3426784ce0d5214ec1ab13d5070e01f81c285131c5c5174271801e42ca136c7950691047647d91be82230474074811084931d648e640198f06006211fc5570ac627f211bc78f170d08d66138c21095a307a0f9c1a703e5011e9c68026805f1d2c3c4861d110e0f3c02380f1041622ec574802f146d08ce63484cd18e9087673a8e6b04c63a3a023c04713a108663d88d3b0c41) (ReplayFast.packedGroup 6 0x7fc150402f841a0fa41eb93470ad2247c8ce9397038e072c4b4802f013a069408f91b90a521bdc0ef818a81b70fa41ea83d700420f3c1f9878301b608ec2d38149033e158c4f841498f060e5c2d385250e9605242b1820302ee394c0ea414993ea23544fc40db841a0fa41ea83d7268e00842b483f3123e46749cb81c7039625a4017809d1a1a069444c811f0b424c8c8dc8361055614a49a788da80430fa41e7934707e60f5c1ea802102e2052406d846e82eb4ec45a740db8f06083409580db047e2bec0ba819f957a29a43a582f104061c4c0fb819e829305c41069347004216f41f983e907aa0f5c3f683cf0f0615c49e691ad1042467453d81c725c625a40d08551023e06dc55b8c331862170c1e7874b0a1a2d3c0e98005079e22ec46081490fc6119c0f7893901ee0b1c339822f0f4e100a0dbc0710fda04ac06d8afb0aae2af40db90c310ee211c1448a9115ee2bfc46842898fda155c3a5819f0e262aba0dbc4c5191603c48a490d682e34d1c01085bd07e60fa40b883d7053a1e0c0db805105f507e62b6809f0ca20a5c144846526ed05c610683e907ae15c48ce9397038e072c4b481a5023e4c8c155839b073219c486b402187d20f541eb83cf268e00840b881f9078a0a7614e847c878b0f14237cb4f27622ada1e2c20d0256036c4f88203042b1fb42d6846f0e9612620fcc1710042083407383e907aa0f5c1e7934707e61e0c0958571279a208453d81c7224a25a40d08071037a03dc0a980f121ae1e9c08182ab03f20b1c2c483a9066e1d0c31c83c508fa2aec06d81d31926326c6518c5f0846133c10a43c58fda16b41e2846f0e9612645a743c58fda0f1455b81d303de1f7c3f28847118612ec286d191183912ee64a8c9d0ab24e9a1e2c7ed0b5a036c2ab8abd04420f1456942218e961c4c110819e837b039c33990d70f4e0aac872417180420fa41ea83cf268e0fcc3c1802f02e21fb423e846f0b5a1d2c0de849980a20fbe53588d514dd05c69a3802f07d20f541f98783053a1fb42d683ef02e22b1458a86e315ad0fbe3f685ad00a2080c4f98a050dc627d214ec175097506f60b88a72836f2adc0b8c1bd042d00be10680e707d20f5c2b8919d272e071c0e59323034a0aac1cd839921ae19c424c80f08043083407383e907aa0f5c3f683cf268e0fcc3c1856d081a4d343b284ef0cba022c04e80f102ba1e9c07b802f0042040c4a582f702e21a3419981a10d9a1cdc45083fd036e0a7423e846f0b5a1d2c3bf88bb2066318c424850c836f1f740db903318c62c4c49e8a60853b07bc2bf81d3156e1494631883b0efd06de2d687dd0fca40cc4618c630a1a14c42ae915114c5008633e800502520e8c0108471036e19dc74d829d0b0a150c5e68948853b3a6c2b6829d07de374a017c4ef01e2039c04587a72646250c156839b004e287c09485050ebe00ba1dfc71106e6110455943b7877e275c47489d8860f3c341db831d060e3bf229ac78325a914ae2dc918082cb15ac0b245118e1e15848f98575117114261af89348a034c0c43744fb85560322272c2831d49133635c8fde829b1b542d3871106de0532261c4c306f20dac5b944c396ae0dcc5b0447f88fe31341b58c5c829b3ea40a691f48977331c589428985260a249e044b38bda191c38b92228963191c98c44af90061d12256c08d1e9d12a63d3903f05562782252c5b502fa1b6ca00445996be04d45b8443d887a3a1a1f7c56d07dd0fc638b856d25750d461f883e8841b0eec106835107d108364988459041a432c5a781fd1375116610684590e550a7614e8dda841b24c4865820c87e30fc41d68783070908361068ab689230eb41c2447f86f24d520b2c1df02c911f65d2805114ed11be5d3805114f111ae33a90211d364eb21ecc59b0b160b0c25143b38fda0ecc1ec805103762f92216c0e3032a14aa206c09502ae05842768de287f319fc44543ed809a46e21ecca7f151a2a3c543931f15090d461ec8184843b08741a88b6b0bb90e262ef8b5e870746c417182dd0c62356c0c0801d27d90d865498a65152229fc54083890dc50d467418b6b1e810d1e408932285a70b4c1a2c019042d0bee534820313e10bc610189f485a7328c1d78c4e847708ec53b42b1875e085a11dc2031405008e011801b002a4caa110c4e1156506ee5e58bd1026a2a320c2c1bb030906f61d78228837725bc11d81bd13fd06160c2822114e5064e3668728823f047c0aa83f9260d062e16382ad0d0101ce179836100e6007c9ab4073868e0ab415582f30dde01cc17d83150326062c380909680e70d1c1558345045a08bc0da807280d70f541798361068a13fc37d81bb056201ac18a423383561f52112c75523dd07a69e993bc80a3082c02841d5a3222d0a028c1d500a208cc3f681ff005a26544cf82d3026a265c551899083ab07fc3f68233005a01444ca89a30aae0bc48f089a1077a1e641f683d7104d01460288e3f00a200b40ff87950f1e2eb2028c1ff03d208cc3f6802d0b5208940ea838302fa103421686d9026a451c5bb84d309c21c3c5b6805106a21712216c02d077a4ba45a8440d8fda0e0c0be823303d208942ab802d0b5228a42889033113a4f1459d91bb165d0e0e11981e9044a00b41c183bd25d22d021c1c02d249a2d843f681d50b5228a43f5805110a62cb20eac02d0412)) (q (ReplayFast.packedGroup 6 0x42844c8931d1665030600285808127024c0028a9481270014533806b0182024c08f80052805047e0d589470dee0f6c1bf86e70bee1c641b48243000a08c4119856909fe0fa498e81cb10fa0e341c783910cae147c299810108ea26942cf856509e24ab47148d2103da2992049c00514ce03040d587190ad21d0c00289470466024ca0140f188262632049c63907b606ac00283e910fa0eb41c6853302020b8c3468a9f012622cc13640c1800a299c0028e0c81272aac0978a9e803f007c55f837915b1007e1b58373158d00160028ad5000a14d4551811f003e00141e488e7018224c40ba401f800a03041e492e9185e024c00f80050792083408f90c50fda4ba442980c118c23244078401f841a00141e492e9003d03c632c8ba301e230741b98bc281e316bc3978fcf113a07940f190331da2148c0738a5c8127001429a8aa3012600141e488e71402047c06080050792239c04980f11066049c5af8149169d049e08f80c1000a024c1e488e701e220cc11480c1000a047c0a493b081e331841c485af026a05ec5274093800a03041e492e9185e047c07887ed000a0f2447380c101261162078c20d000a214c07892d48127047c3f680c1000a083463083c925d20fa41e78853024e467404d809302e6156c0ce91e703b605b432682b70cfe45ac07b81291872316c4278c58825304d40b88c47189221b43ee41278376293460c411f818200141e492e9156d03064988127000a0f2447380c1023d049e00283c911ce049c060c005041a4b543cc88530252001496a879907924ba455c8177041a001496a879910a60f241f483cf0182064c3f685a30315064e86283f903262b0a0c5c20d000a4b543cc885307921e0c9748aa301822ab40c5801f8446026c0cf801f23cd067e106800505f2088c04d8299052218b4810418b955e0efc53e4177841a001496a879910a61e0c0608acb16322be486284e10fda430c43a88772066211c33f8341160105263aa83050792083433f822507ae0a940ed92fb02ed03060608149005a08240ff8931141505de3aa85b9060a140421686df249e297a0a4c20d000a4b543cc8853018204a60788050818300141e488e70182049e49882fa81d348fc92081af06c90306074820d12622a8c00292d50f32214c18283c9233a026c049812707f215ac0c4833912d2411c2f787a7231a0b5c060864c824f08348ce8173154624c4049809b25aa1e643c1830507921fb42ad819d23ce076c0b6864d056e05842629147157103a610689311546001496a879910a61e0c33f80e901e31dc41fc40e9860a1fb41d98ab309c2215c55c40058776001206dc5b727e500164738004805f20c40c4937c800b0fa41eb80db005e00140ba40db805e001408f402f956e001417d4021821e25ea002d3470ae208344b4802107d20f3c1f9878307ae0f5400281910312063c01780f105a603a448d80db124625044a286e312cd03a616984ff0ae225a407385b70826062c0a484eb02a603a409481cf0f4e11c44a1854d0b3e1d248ef86cd186216d44b0850c81e3063c0c481910a0e08341f483d507ae4d1c2b88969079e0fcc3c1819f01b603a407884ed024e07fc0bb8920833f16a407383dd029203dc0938177031613ac0ff8b99233610220c5c0f102c2009c04d82ab068d05de0ff85a903aa230443d90a1168d049e0ff8b54805f0084002820d07d20f541eb93470ae225a41f98127005e2ada093c1910a0e1e0c10680db26162574484858311e21b8c47940db831e06240c88027260e0aac1639323044e4cec9979017095100be0108005031e06240c8820d07d20f541eb93470ae225a41e783f30f060f740a480f7157a00bc53b890715b62bdc08187130346157c5848423024d00be10683dd07d20f3c2d3874b07de2abc07b820d07ba039c1f483cf07e61e0c8c881a3117e230442c887b0fc607bc2be802f0136058426284eb250a174c578402f928624ac013400587d20f5c0178051186208349a383f30ae225a41f483d707aa00bc02880db279a30cc41087ed004205cc1e787830a1a22ec819818b0b7a00144af850d11821f8c45d874b0b8616bc27e81d3109a119c0cf80f702ee316c2878c58833f19cc01393070f4e13ea0c5c8c10fc6052407b8c1d02ef2d3c0b8c1d32735052607381bd02ad036e017805107d20f5c1f9878318620ac460c402f87d20f5c55b83e907ae2aec10683f30f064d1c2b8896907d20f5c01793cd10421fb42d18abd07aa0f3c06d85bd000a0a242628c8b01e21d1a002c00521ba1be42a380e90eba4c1c3d382c7045e100a06dc20d07e61e0c1f483d70fda168c55e855707aa0f3c1ee828904420522017c7ed07d20f541f98783005e2c545898a73158a2b5c2d686e2805f0fa41eb8abb0fda155c2d184fd041a0fa41ea83d7004205cc1e7934707e61e0c01780db0b7a05c410a8289029246448e088bb2066148c442843882e30fd42b8809d145a07e486e92e1034a192c21f92590315036e10683f30f064d1c01081730fda00bc2ab85a307ea13f41f483d507ae15c44b483cf01ce0f7414484c502c2057404d8347143e04a415680db084205248e082148293138456740db81e2070c38689551d3500be2ab85a31596221481988750232428458083dd15f1008601083e907ae00bc2378021005e0fa41eb80db023f) (ReplayFast.packedGroup 6 0x97c46b93b504ad05ee6ea88b51a6505de7c88f9b0d5e3e720bacd7d1e823da42cf86b5091a3d920a4c3d3277a06620a3d22f070e45120a2ca4706ae27ca09fc51f0b7904ee4ef813b09a6135c4ee413b93be276c2738c9682530c1c18541099ec61dc47b240f38cfe0092078c0f1187d01be218810900dd03c6016934081cb021c0e380890036114a044c0510111037e8d180248113253447c802d1a6101460028024805f3d341948fd4804b00940178bf701be227a017c025182600bc248830501c9009609d802f113e02240288919005a051459f802501e103960728089113e1e647bd40df911a2fba012c02f005a243451c8b2b004a037c3434025805e227c044802d004a2cbc48685b5025229ec0e39397034a03cc86b4129921a063c0c4841101e703cc389874b1826055c04e8b33214249ec43983cf19922cac8b882af106903ce48692371655039651c8175005d02260178c13011204fc07281491471039609f808917ee30340a3802f113e304c0bb8bf9026a04a40fd85b9146a0f2c2b580e5095a0d441eb91e701365022072c02f113e051c09f8c0d01122fdc6098217182205dc5fc836f07a207ec51a8135025216e41e5856b03461d543878491125e07ac42e81fd03ca26dc31e8f5b07ae03941ac881f103620743f1889b117a05c48d0878101ee300434686930d3e301a072c2e9061e0e947608f5f1ad203cc072865882ef00bc44f813f07aa0d420a3c147027e2ce409f888717f1051e0a3802f011204fc51c8175982605261588bf6828f04fc044802f113e304c6068bf7167204d409484910b72432c126413f811200bc44f8c13005a014401285a9027e05145978b2d0e220dbc0a385b9167e0ef40a486cd08822ccc2b38bed08f63a14989831282930dbc388802d0b52227c0288209141203c44e69269166636ec59a4147805e227c012802d165e0dbc38885610b52304c51c83af0daa0d8a0a2c1ff005d04fe017802d24b902261f580890b0104ee017802d0b01022644f90cb111a3d6a017c13b005e503c533402f9c6600bc44f8a5703060094552402f913e2a94044813b028a2a740178a39281e1e6453381751c1900be552802f029227ba017caa50b4e04fc0948aab113e009454c8089027623b4609802f123e299c3718a96827f02240a28a9d0ada227c552802515322aac389813b1826168c2ab814714ce080c4f7809d21ba071c2a8817302ea1e6451c90d5027e22ec262848082eb227c044813b013a14fc0e390dd154a0094609877b07e243d442e904f0431051644f8aa5004a2a6455587130112304c2af84e1027e28e43cc8f73152902265528aa7113e304c01285611532051c53381a31556022442e83730c7a441c45c8511113615fc26984dd09c21f6c0f78aa1153e1ea454e4089954e227c0128a99029227bc09d8c13233a026c0b980891472051454b91fd02520ef42b5834b25d215ca0a2c89f129e0f5c54a4089913e2a9c0a38a671556009454c85610eb602243cd81448293080c5338147a81e04ea0a2d407152d04fe2d3931a8277260409d89ef154a0814a068a6682531fb444f41278f3e3ae479b40c7a35a0492062c4eb024902f63538fbb201e1ad48054003800606ac2b590c50b7213fc05e8331049618b40b292ad0786217205ec003035600e638e8369070e0d9a001c1ab0ad613fc001834b017a03149068038818b1c740d584ff0ad602f41b488b71a92304c42e80390522191c324809b09aa13dc71b87a1004a45e205ec71d049e092c2ec885c80d701ac098813d1d9d01ae77881471d59000e002856b09fe06ac30d90c50b7219fc001816517c20b0c12581290de61dc4035920d052e020604d814480d7097c002834f15ba341c6e38da301664e1a001c67f000a1c7403581ab0ad616e427f800327e6049c8dc4003818a19fc38e85ef00d606ac2b581b90b7213fc37987710ede000c05e93730aaa46f42198189260e404a001c2bd000a186c1a78add1afe379c6e380c71c8a198409f862d1b46098411e841f0fea1fec69387e9210a1ee4671820f054633647178003000e46e421b8080827f39142a4871d22ee18dc720824f04f22c92063cd7f0c3635c43188e411956368c2ff88df270d031633f806b0b720b1c094876f018a031c1528bbe818f16e4035867f058e04a43b780c50ee21bcc002856b09fe06ac45b81b90a0e031c27a84f115ba04ac04e84371afe341c6f38cd904ee020c3f887b51c5e1fa48a18a3d1c8104a633f80050e3a06ac2b585b909fe149c9f983ed024f4dcc2c7877913da1e82063c06b0b721bcc3b8876f15ba03146f38e450d5e38da062c56b09fe06ac45b80c70e3a17bc9b985550b3e46f421980c521b50306016821680d716e40d58fd0804b1e740028a390f2a262c44380050eb601ac0288a67018200940938b9e804b014400280251c19049e98e8126823f008417140c1910e01ac0288005027d01ae44380c100d61d6c002856b023e4c7497a90e30cb22174601879b024e3f840ff8b3b06f22cb208fc005023e04fa093c5a7152e2a9c5558a9d0daa273208fc00501e3082c82540939eda40447c78f9f0bfe099a035c887012607fc0358005165501ae0358093018207fc1ea81ab06fe24fc2b487190b4e00145968b3f075e047c43a8bb9025e1ef459a86cd01e21d0a08fc0050416)))) (q (q (q (ReplayFast.packedGroup 6 0x87a040c03709fe004402882ed05823ae43cf821f071e0e4404089650ebe38546bf83211aa10206028879f1d7201ec307801105da0b0499d8081012602bc06382c1043e0e3c89e40af89f20edc7904093843e003c04940819d721e7c10f800f0102024e4628147110e4a5a040c21f001e4edc3e581cd034a06ac94b407b8022014417682c11d721e7c196403982ce241201bc01100a20bb4160800f1d721e7c196821f0c1e4e92008c05105da0b04007807b006e066400888e10ae2071401d87070532188418683870c3a4af2008c03700f6014417682c10576003c0088eb90f3e00e447784ae8073003c383830d0d8e405c1a7835f1886024a008c05105da0b0403d80370102003c0cc8eb90f3e1d14383830d071e0e4400885ed202e06ac01c863106623f8c2c28593035d00460288eb905da0b043cf8037001e01ec3a28707061a05b40ce803f0c420a641c8838f070e067c04082bb058a0eb4057871b002203645ec80c1135102be04482c1001e1d14383830d02da067401f8299033e0fd40cc855b05760b1480b8893035616f41b48259002206bc2c986690aaa11dc25b84b505c50206007854b1d721e7c3a28707018900de03d8051010215a401b854b080d00de0448037010215a403d805105da0b0415d82c5001e02bc38c87150e2e405c4498eb90f3e074c0a480cd027e26fc4778fe11eaa07649498279024102be2b48051080d00de028879f011202042b4807b00a20bb416082bb058a003c39f835511de1d14290854b0e323a6c80b8665006e3ae40a481d9024e0482040c08900f6014417682c105760b14007803b0eea02bc99d932f266e0c340cf8387071e405c17e80810cca4a4c4aa86990c2200440a6818f27e604542c3898f05b900467f08f551f2a3b4c51e80b30021020601d830d05fa0e1c0748fe30076031418682fd033e13fc007814d031e06ac093811f01020a62093c27505063da208fc2fd070e047c51f86a31505047e1a7812b023e049c1918509012505360ca8377007e0a6408ecbc717b503a6007854120d215ac1208195007e0a643108259203e4af2062c1a11c2902be04480510eea00ec03d82ed0582003c2db80af1126490c1868387071e0e4480b82fd0e3a031412582530c6203a406d92f1035e3f8a074cbed0b6e06540749275009a14ec2468fe30d4e2f1c7538c68818b003c01c906903564902057c05105da0b14160803b0eea19dc3ab80af0bda16dc03d8699018a04743628521036e128c2cd8fe30d4e05d41848fca823b17b402882ed0cee0b14160803b0eea19f43ab80af0d3216dc03d800f0e360c341c7811d25e206f47f1411d81121d5c2f68949035e3852062c5ed00a20bb433b82c5058200ec3ba8757015e1a642db807b0576003c2468495018a1c6c18680db02da1aec46240c58eae17b427f86c10d8a14640db859f03b202240a48591071604843108183007e223c3d340af8b6e003c23682b3071e076c0ec81d30d7a0314251407b8112014417682c50c0e02bc3138665252617dc3cf869908da01ec2db83490fee128c274936a80f7022405786270cca1a64028879f1d72003c30385f725260bb4160819900f61c6c186816d0d8e06749de803f10e24dac14885db205501ee04480af0c4e199434c800f0c0e17dc1c0805103321f3c3cf8eb9252605cc17682c1058a1b34382870700f605340c940d995060dac56640af823a02bc362932f00a21d5c2f6860705da0b0415d82c5001e0eb475c80d903760f8c0608ab08377003c02882ed058a0b0408e932f015e1c1475c879f029a1b342f68173032601ec811934d024901ee00783ad069219440dd821716262c545858af50ab201ea0ddc1bb146e0704576807b15d506ee0df81ff03822e148f08b868327014475c83ad03ed05362f6860704be188432b87a50b1a11341a481c30331036675c879f02920bb400783ab0b16166c0ed81d90d7a0364090825f197a18820a4cf411f560c247d041218f3e3ae40908f551f2a3b4c7eb80b320be2fc490141218f3e3ae4092812b024e0c247e587ff1f2502be08e932f08f217b402882ed05820aec00783ad0e36064c12f8eb90f3e074c0cf838702da1b1c0a4936b086e252c5f6855b03320fd40ce80a1009a479c81481d5037604ac09080c115ce02bc574814d159907567aa88e31fad06ee3cf8eb9024e0c8c4719004824f1e7c75c81270ffe3daa0c9c5ed0c0e014432b87a50ada1c543cf8740823b014417682c1001e064c80b81bb03a6022402882ed001e224c31682c105760eb41a1811d1d72185c0ea81ed07c607de54189a9070907b600783ad07ca030454141d585be2ef20ddc089001e064c80b860700a20bb416082bb267640f40dd83ab0b2207640e9924323f61ccc39c81df031e07543d393750cad077e02888c483ab02242c88597031e1e9c0d493831335074e75c879f061906f69f98e670ad203420ddc00f0326405c02882ed05820e2c0dd4037801e00dc32091fa837701440078eb90f3e0c3492191fb0e72147c4df81b79c2a35fc1848dfa835f06842cf8e47064635f20d0cd7f064639220cfcf411f560c8c7de419380a21e7c17688870326067c462933b07ce06ac4ac93cf26d5067e99d8051110e181c00793370e72049446287cb2369064e0448887112618b401c81ab1189062e2b887428307) (ReplayFast.packedGroup 6 0x28404f8038819f480402580510392010407084ff267e028404f85fb01a60ad45608c3b01f2033c66e42b79a9a34040f38e228393014400885390a861184306850309fe0adc0259201260213fc0e482b51582290461e817903ca337215bc5790e12191401342b5856a353418e8e10856b0c7c1958d38839313fc06985fd056904162cb85950a0614141d383a907c20c0a070c0e10096038402885470a7204140e488d301424cfa070c0e103da004407980510a8e2aa401d8a7b020900ee01d87a31bca002468240e18a0a0384761814d80a204162cb85950b26151c2c28039118a13bc50e81f1020a053215ac7ed14a1012e02590ec856735f46bf859e85631c841588f6d0e4e3d9a158c7250e463da2151c2a302490aae2f585e305550a1e14388c8855f0c644378274855b0c1418989b110dd0aae2b481b48147017c05142a9805a30fa13ac05101e22b02124c4c9226108668fc91590909065699f81c080df021c037416787be00bc1d2824905fe007a09ec25f043104e60e281948267152c0b340b5837e0b82029c053065e02d452a406b860a0ac202ac06b1d8a3ba40998fa4801701540058275027a395202bc055001a04f402b8e5480ab04e402a411d823a1a2a153c02d150502de05b806700250a9606383a884eb015c1e0800a84232ba463f82750421015e1e080568547273c0168984823b0c141bb811c84eb31fc0168ae8849b182c20c40a9886e02a20dec5c90379052e13a8e80827b04f40998e4c827304e412640559d66052c02a42a180a2049214eccd3202909fe26d8c66849f0d4c127827f1e710a2685582e6850b099c0ef424f850a0d4a008c24f11620042133d12b02160144133427989ba137c4e7423b805a08ea136c05104da14b4636427384e631cc26b89ce84e7139c26989ca84db13742698c6a826b2d9c53681351705099ea0a803884bb06240094047813a15c42768046849f003c127825980a230fa127c051049d094e0289340849f003c129824f005a2b0212bc78f09a63c4c488425383d6003c9a0424f80a2003c5ac424d87823acc0968eca848727dc560836d159908f611e8aea84832c543498b04847f18dc00f423d805a32020a6c5c92452004c0a6804f094508ee0ff8b7a82c73204016816283431c5438b8026804b0684012408981120092119c3d90049038607080248047008c012419f833e0092039c073004906760ce802481d703ac0124195832a0092118cd2d004908be499802481eb03d4012417582ea0092116c901004908a640c8024844f44140124225a64a0092111ccdb004908868e28024842b22b4012411f823e0092074c0e90049083e6ce8024841b1a8401242058cee00920fcc675004907de161802483eb08b401241f3857a00920f6c2b9004907a615a802483af0aa401241d5854e00920e9c2230049073633e8024838b19ec01241c1858e00920dfc2a50049037606e802481c7038c01241a18ea21dbc0d041bd83664dca013c0270049039e0738024837700647e941a18cf606820dbc1d7002506d60a48742835f18b41dc4089811214aa0d0c08908d50456044811481c3022407041138112044a0cfc08903d106760449392833302240f940a581120292075c08901d506560448602832702241fb41838112284a07ac08901e905d6044889282cf0224168414d811207d20a4c0891d35040e0448102828f02248aa413f81121b5a093c08922d104860448dee823f022424440e981124c1a06dc089036903660449286818f02243d340c5811240ea057c0890c9d01ee044875280b70224374403f8112435a018c08921d100be044903c804f0224810401f811217da009c089004d0016002801111620016182831310de405c002804d0026069c0cc8541283a399c2db932e802721bc1828313202e17c42f380130d0a03cc3414013800a21bc009921500a204942a08045060a336c4818313202e17b42f38553003e1d0c2068656803f00144378013242a01440928541008a0c1466d89030626405c2f6825d005e1e0c01f87a5003d00be03d85530a821d04028886f000a01141828313202e17b4017803101a2069c092802519b6240c10c805a805f01ec2a0805110de001401f804500260c1418990170bf206640d38305024a21bc18990170eae1de42dd85f9033217b490c8cdb07ca0974481802e80f701442a985410e822b72018c5530a821d0401d8fd31eaa0ca47f2401f80b601ec00f84c303fe11fa017c02b043a00c40174005860a21bc189816d000a065203dc0af1ce5001643783050626405c2f885e702da150403d80c5000a0674a0e80db0d1103160d481a70a82022401385f10bce0674a0e80db0d12049415593a281270aac0124081886e195a03dc86f060a0c4c80b8757010215342a3875f24264cbc43781a7060a0c4c049807a815f10f426683291e5a09cc7314093800a4c4a040c089072a1e9c0d486de80f70c14437831302da405c3ab85b90a825074026806500f61e842fc4065811215342a380650f4e4114013407b811221bc1828313202e15042a987431622507402685b90eae15342a392410dae06a43d3875f024a450c0ac402f805e0c7c18d8f60806f109463384cf18e5004601b80110ad20202008c07b0022014417682c1001e00ec3ba86ec8103004402882ed058202041c38eb90f3e)) (q (ReplayFast.packedGroup 6 0xc10892b916cd086e02890c3063a451c43a83fd0422210414d8b7d08d2121a0b1c0cf00a20a0c2af84792612469c43b8b7f10d2071444586cd0de60c4c10d821080330144059847904ea006417a802d03fe2e1c18f828302c60954108928d07da3a8212ac019261221dc434870f04aa00ec04d802a863f0274015416385a60dc2097c09d050502ce13a80c1075e02ca060c05102c502ce02880cf016600ac06081ff013a2e1c5c282830abe04ba18ec55722ad0c6e05082828627014400187a1011101a602880cf074601a2188d1b705050c3e46b803a861b196c88b423d80a208f20d7c051035d0c2e309868085df0144558428380a20c2c14182ee8617014463342d3886e11e41ff935105a50c26028817a85070144141403b80a200ea076c05101d90c1e7e483111e490bfe0d49080806f014401b42fd80a21d9a17dc0510f650be61f88026847708ec570405b80a23ae201ac05b277900460088034837700440dd4025802200920b3c01102cd0ab600882ac854b0044152422d802208b2044c0110111008e008802285eb00441a242f180220fea015c011005509ee008827a80ff004403f426f802209ba07ac01101e90bb6008833a832b00440ca42e780220c4a113c011044d049e008812684470044111400f8022003a107c011041d0b760088bb085af004478142d380223faa168c0111b9d0b1e0088e26858b004478f42c380220e9a160c0111fd90af60088fae857700447fa42b980223cea15bc0111f590ad60088f82855f00447ab42a980220ea2153c01107410a8e0088f96853b00447d1428b80223b6a141cc67005a2b7a13fc01103b20f8c1d341c180220702062d22f016e0312138cae906fa27da135c0e7054109961548ac084bb115c945927927ba1962127c01104c908fe0d281ca8033004400c416f82de05a419941e98a8a07a211bc011055d012e00883130095033e02880ce83cf093c0f3422b8ebe488210dd1bb16cd08460288210842f051c8a7403380660a72097c12f102613ca09fc05b05ea0c5207ecaed159a0f4453640fb827e0742003c0fb000e03f2100c6eb0dfa007a0f4c5430a0608fa0f3ce8b1cf2398a0e4c4dd04fd070e69a8a68835f27dc0168a52831f4dd40bc417b984600b45584179831e09720b8c05115b904a609490a481cb039453d816d01d105ae5c084dd16f50566574837b13ed053691788c48253194483b4115851606ba01dcbd9150600ec4d4410580a21e8a070c8c716f62de45bf8937170102ce0598216819f033c3c780b315d9033e57380b381c23ae405980cf170200443b7822d184502ee2b884b081673ae456e8783033e03840678b811d722b743c1840f18ee02cc00880ba804b00943bc40b39d722b743c180b30ada07e40e281490e8102ce0708a5302f219e4059821918cd03e6008880481c3033c0168236819f07fc0678eb915ba1e0c63b86f30b721d54069c8b10ef1033e75c8add0a0e07ec33c80b303fe294c06786cd0dea30fc0be80e118e6034c6338a5909b647e443088511162400400c40d38b8e30fc0be842901a606ac38c87f302d6070c52440d38b5e141c5128c5101a607f43ee82a32066027428983fd053503860ff8eb915ba033c37a8c3f02fa1b346418679016616bc23484cb116200640f280e10a5e4812069c1eb02e2049407b80d281c311a434984cb10fe4122069c09d09da1be414d804902b1033e0ff81fb14a62b7475c8783033d02ee0f28018816710ec63640af822a2912025c31504e900ee1538bd8801f04a4786400980a20a8a000c04b0b2e165405790a5001e02ec60a804b015e42940078597017616541d4854509fe012c057800108ae2ebc852805100121d6c29c83370e8600ea000c0af009602ec00084ff231e140c0ba8495175e429402880090eb6150c2a3853908c6086c3168645016603e481c827105e6014a057c05100121d6c02584ff231e18642818539092a074c10281750e1602bc2598c431bc238f435a8e348013004402584ff231e03cc00484ff0b2e4ea406940098a8614e4004804b09fe463c24a846300a207b407081d3019e0284082820081c313fc025918f01e6014429c8009175e15143a180e1214a0cd401d40098012038402584ff231e140c17990a5040a02ba004c0e123620cd400484ff0096151c9459039009613fc0a6918e819f150c29c84ef26c500262a285390e8603848d884ff0096463c02880f303a632140048c5506e62f72004c04b01c246c419a8dcb09fe00245d78cec8097012c0f680008097012c06780f9866a03e2059cced1b96362c6608e0f016609ac41740f98b2a165c00790ee819f012c0678337001e03862cb80d38b2a07b41d440cf83ee012c07084370a8614e4067846101a605ec07c8cdd19e6249410d8be1106e33f40009073112d03e607c80091a66079c0f4417b9a0200246f040cf809607240f4817b019e002468041e989fe28da0e4c04b01f2014400785970b2a13fc15b80cf03a607b45eb83a905e6072467481e71a6507260048ced050609a467c8ccf19c103e6007822a819f05ec00480ce81a7012c07c80cf01a6012a07ccd0101a700240bd40cf99ba142c679404ba402072402085430a724c4422d80cf03d2034c02592e30071034e2cb85930a0a022c0a980c9002500e60288038819f01440e480cf0fce) (ReplayFast.packedGroup 6 0x46d47618b06807b08c401bc0670072416c01d815500ce004401e81df006e06b415780e904c2018415a403d82aa0adc01bc1df035a03740aa803d01d2051c045806303e24c8401b40678076004482d806702aa0274141814d0c0e1f2c72e862b0c5a3cc42608036829b18fc16084db01ce0062033c0110a6e0a82008d05b002200ec033834d23a649442b78205039a03cc150814f020a069c168814d0292448c107406780ce00e20a7c2e5001105360a682b680cf09ec12780671b0e44e46c8414d857201745f581b70579004682d814f02a2053414182d90022396c316823a829b053c82d814d046a08ee127803a846b053c0a8845f00ce361c6c88cd5029e44e49df81de829b053c82d8049046200ec12780671b0e364431680b70ec244e40a64231a0b609ec01d41b784fa0a72058c1ad036d00ce7c58edd1df23f747ff8f65016218141318032845306a400941f5a67a07020ccc429050504960fa819d09ce0662060c0c10249014602884a684430144138421980a209920a6c0510299056602881588237014408d40fd80a203f2107c05104e508360288ac080a70144029411d80a204720fac05104f107be028824281e3014407841e580a2308a0e4c0511385034602880d08157014405541c380a21b4a0d2c0511c09067e0288a26833b0144636419980a227220c7c05115c506060288b7c82fb0144639417b80a22b9a0b5c051159904d602889f6824b0144575411980a223da086c05111e9040e0288a6c81cb01445c040e180a22e1a06ac051142102ce0288c26812f0144641408580a23142037ce5f052a00ea01fc1d903bd008e2b682ea800313fc00090768007014400c88c5024a2e04536803f2682000c0118783008e00ec0378283010a2dfc2b592f516ce16e42b580030f060a0c984887709b2025c2218210812f46741f6928c810b05f48d3406f80a20494462803f004600ec04d8a6d0032000c0238783268215bc8f48b6702d6021409a806f16fd021604d919d0a7e0352037c0510f0629b45c085a9042215841b78711023249a418b88750d9a18e4420941d22660ff41248b7c807f01440378085007600fc462856f024a02749b38a6d019e00ac0b581e3012e2dfc0c891c901d210aa04bc051118a049404e8b81218602cc43a82112066074461b90f4810b01440378125012e2312037c05117020494462801905060384037803b233a02140b98371019e469a070c0cf00a2231448f801917020a0c26c80e1024901be0288a6d1702231410880e5218a03043c9806e81cb014414180191702136409288c5019e0382059c051013a15bc8da8b670aae44448614097813a15bc9b393cf012e06a40ce8228807f01445368b810b5200fc059821081c301441b890c310ee211c2ab82830f5e469c0b9919d007618fc8cb8446804701445368b81024a231400c80030f06011c070816b004600fc5b3828322721fcc31f855f261201c40b98877234e211c5bf844707fa4a32070c05114da00644628125016a000a01fc051024a00fc46240b580a21e82059c051118a049404e856f04be2e043c191b516ce1da40b5881680df01441088b81118a006414180e1046a21dc43491a116ce438c9a086d526fd011e028879e807f014401f80b314d900fe028809d22721e0c01f8c5117020434011823d00d6099201fc051013a44e40168b6700461e7a014c051140d008e02880b3016a35e40288019016a16cc12f834f008e1e0c0598029079e046c1e881c3007e2df434984c70506027429f80510d26131c14187550442008c107820d0b2e076c03790c316fe063c750406f841e06fc234857110e621d4544884101ee089c118838303ea0bfc128403f841a076c01f404780a2072426e84cb008e31ca014c713003202d42d9825f0f0602cc2b8802908d222bc3498ad1172e0a0c3c0842101ee027445d821b1082055c07181bf044e4f1c9e68ec301d100a602880b5016600a45be81ff18e500a60288713003202d42d9825f0f0602cc09581032682011c141863f0eaa01bc5c08915122e49ec2af93090af61d343a7920f10ea1a3434888410386100408781bf20aa089c17087c9100200a400388971dcd01be028836b04be068c69a81bf00de007400b81a5054a03940ca406f837e043c2e38713069e1e0c2b8803f05520ba48d883030d8e0d642f6881d030222f49f382e0807f043c2e385710b2e077401f853f02ae03a417f806e820715c49e686f5067a25a4081801308e6032600980c701d2024c06440b580a20d3c3c180b300321c7c3ad812b11ee23d45738aed14da03f42df85a509ba1c4c0d1817b10e621d43ed881b19923c4c4208be90f022b8c2bf85770af6197c346804703de0a0c2af840110ca02d43a6869120aa17842138ac1156220a444890590dea06fc1d886dd054502d602881a306d62ac41ad8239021e02d20bdc05109ba1e0c92993090a5e0a0c568804715c5058e0288aed005a320a059c0510ae206641f1817a8033014411d8c6c8007000c89683088007014400180b31702067c00c8211019e1d9a00cc05101660064001875503ca078c0b18c7704320a0a0cfc0511702033c3b38211033e1b9417c421b80a234d20b1c5b90de6034a001c05104ea00640f281e3016616cc01681ff0eaa058c04e80cf09ba086c5bf85b921e6034c04486cd0de6))) (q (q (ReplayFast.packedGroup 6 0x2b4442580f7084206fc031822701c603748c780b100aa066c0a88229039d050608780a3027103ee0fe816481ab04bc0ae40c5805a03cc06a40ad82be02b2028c15f00a202b60cf80ac80a3058c416816701ca0314862804714360142062c16701ca0584067825900d603042dc875503fa01140628211251a3a84026803101f605020b3c26702c1059613380e482c700b40ff816306e1050689b814100c604040094163805a035410580c582c203cc20a80cf037e039c02380c5032210ac16281e1051503160608275032a0ebc01c80c482c30c2410d415f8412081c0fd80e503ca042c0fd80e5225607920aec0bf0289056e271817c824f01240934157892a01f2040c6270101055624f81c082a7093412e4151830e08fa0a7c199014603e20a5c199014613020a2c0e70011050608380628257066426040a78256029a09ec12b0f0900260b0800882770574004413982be002205fc0bf0011028e0518008812b0254004409f813e0022045c08b001104be097800881cf039c004413789d60022098c1530011043e08780088217042c0044107820e002206ec0dd0011038e0718008810f021c004409181220022080c1010011049628382d2823f169412440a7886e029a08ec437082d045621b841c821310dc32c40ff88c60a0a07cc45d0505034e227828281a3114414140c388160a0a05fc4ef0505028e2768282812b025414140a188920a0a04fc09f0505026e32282828133115c141408f88aa0a0a045c08b05050226047828280ff0264141407b8ace0a0a039c56d0505019e10a807280c310bc9b840558ca20a0a014c1630051014602282108073026c004402780fe009c09b81411d61009e72881311cb1009683d8039004a1f0c324918f0dd6009a012c039004a013c852917520f618648c78649016a0222012d18f009e18649319303007241ec19a802500a206843228138804b009483d80390c3201ec32280b4804b074c8c7907b0ace00ec01c8663009e1864931802501f2045420280cf236e09b47db8fdd04d23e2a01cc039231e41ec2b3804f0c32498c018805500c2022405080d30b1e028c0e98211007605c431e8fe100ce3ee2051d18f20f6159c00090a5052e028c19840a1a0f618648c780610112159c02a803900621f0c37f8297049618c406881711fc501863b8876d00c1002e005809d82b60022030d18f009e1864931907b0ace014402ac6f303421d0a01cc031038e463c862804f0c32498c0b2907b0ace12b401c4051816a034a01cd18f02f241ec01890370a9a07dc3aa8063017e030a018c043006200e430c918f20f6498c86280a102c900e6018927900860144366914b013a0284228803b0ee2033c092803902110146018927903f2071441293ef0ad602740508451007604ec10880cf024a02d415880399fba09f48044031904a4fbc02881a50896114493c8031023e1eac0d981de8063159c0e281f9027608443e08039013e022c01d8053006218f48a0826d1fb101469f78043038a498c41281f900a201543b880cd0de6080406780ff01a2018207fc0cf0ace13fc0de8185013e0474030c1bb1eaa3c64193827480ab159c92082e7041a0514104825880a349e402186190002463c83d92a124c6159c22581f901fe018402a80510276034408f87ab0366061209dc6f30369015602a85c70276382202ac56700aa1eac0518771019e04947ee40a395ca4c0a02ac1f9029200240fb805502e204947ec8fdd1f4a1db43b886a926063f6c3be84b880c300240fb81a503a6028c99a806100a903fe0f681f720f6463c021861924c64a8404f808b0f860654981803102ba03fc0ef40e9809e031c11540e1805a0352022c0cf05f900360eb800c805300a4070402182560a8200ec56f050500360a7866503820074006934b01d100360a78021003a19a433285f10bd617940e0803b019e011432b92ef02ea009c074826d008e360c0068fb704ee3d92022c0cf0cca17c42f580bd004e011a010c5f10bd6009c0a7866503820544170801d029617ac07482450076016c09e401d8042199c33485f10bd6007400b8505004e016c13f82a5018e0bdc02283b5008e354415982c7064e094a022c66704fe07042f585f1004e053c0228155038212842de814da26e077a022c14f0cd2199499381c1003a12842f585f1004e053c095814b0cca0114170825b04be016c023826d019305dc7db87ff201501160e084a10bd617c4013814d0b7a44dc14240218cce07040228021003a05b415240218be217ac0138665038201140a7802105c219a406482450076016c0a585eb027b011c09e414f8cce09fc150414b829619940e0814d07be0b8a0a6c20524a1052e2f5812d26da05340a5866e829b19942f585e50382059c1ef81db05be0b8c05b8045046d052e096803b0e6e033c310412d853200ec090c1e7050e0d4c0a58e6881b70a4c18740d583fe000a02ccefb1dc63e3402c936f01ad0316023802a8163118414140ad835e035203fce7d1d9204b4776406785021392031c157015a0022030c1490616047c029403d8a82036c4cc4037834e02c2008d05b002200dc03f800902be00f403085c90076093c6c8873b0e6e1cd409082ad04320c6418a804505da031427f835d13310186008803700fe00240af803d1466416c01d824f1b2218b439d8e5b03be) (ReplayFast.packedGroup 6 0x3e015800f0002005e02481c0801f00fc0008495006e185403e811d002e1bec373800f073e4a5c06287f303bd00de01f801b800208da007c00f04ea1bec19f4015802a006c07680370041013e10180e4807f0134015c61102ad002e03e804903e900060128047019e00fc00090a5009e1864005802b051e12540288fdd1fc21ad47d5405184ea048c09a8023221500ae00080ed0016039c24a8008801700fc852800101da0094060825f009e18641fe807d0016033c086801909ba07b494980c88017033c26280a30206043400c80ad0ac64a0c968811e8003015424a800100aa11e401f82750c32013c01290a503ee081400581150056052402d402b819e030410881050daa4034270810c8017033c06081b904be0c6c0058211020a1b540718ea91dca020c39880d68017052402840018c32013c065803f004a429400081f700561c1c08a812900da4d9418d80ff0d86002c2a490f901b208aa015c055040a186401f8025214a00ac373801f008e02ea015c52100aa030c067803f04ea00941088a43237e04143fb863b00c20c1c0154055807e429430c804f00fa0c6c0659189007e429430c804f00fa016418d80550a7e025c0c5402581e60092030c03f214a00e40108619009e00fc852831b00fa0454046828f0072032c0d380370396060c29081890226037c1028495015606d4034403f807e019402cc059042100fe03081a7007e463c0c88619009e01f403d81ca80cb00fc8c7891f00c300fc8c7804f03a6077c076806100ca0332033c089021603740d681390116004a032c3e3203e042c91781b101d501861f0806680bb26b419b914480a71d0c0508554807f00fc88e8001034a014c02e81dd0ebd017630c804f0196004c0d481cf00c2438408a403f81da00fc02981a5009e186400080b1017e124c2458075022a167c0ec80c703be013c30c80cb035240b201fc05d00a600fc0a2911d0c32013c06580bf09260454032902c807f014c0d2800100ee124c245803f0b3d01de02e814480eb013c0008493091604c45fe807680bb014c0d2804f000201d42db8bfd00ba122c09880778b3e085c063808703bd01760278077018e01740584077834a0004029875e80eb014c0d2804f0c32000408a808b01d1014e03a805302ba04bc14280cc80eb1254029875503a61864067804700f201d401d808f00ed01e63aa8047092a014c0e98099019e00ec03bc2e503ee038414f40758eaa011c06781d300ea00ec10882e5220101d62ce858902661d12029c0a703a618640278115005e1d54029862902121bec02dc04707a5014e0e9875500b600ec31f8053005e011c0e9803b08f20c147528fc900ee01d403c80e71dc2035c3df87d102223c944d681911fc20aac0a040538eaa162419b833505e63f047448053008e04247f040a783a618640278115007600bc3aa81a50002016c0a1813d014e505c2b581090422041402f81170e3a041a0a1c4950eaa074c07381a502a600ec31f805b008e0434270900880b30114072401180220162019c011006505060088220826b00440ac40fd802203f2092c0110481048e00881ee823700440e441198022070a088c01102fd035e00880d6821b00440bd4107802205aa081c011026903ee008811881e3004408640e58022040a071cee51d52050c80640e19d9a050c74140df89a2056a06ac2cd01b5033600882ee819700742b58114818b0e4c16e40ad8022063a03fc2d705763c8c1938f66800b06ac002406180fe018204bc0cd038d0226085813a80d7037c06040618112004a016c1d5195d00460b380110059014602a818a805b00b4056806103fa04bc17d401180220304067805101e2059c03081ff00d50146056802d003a05840c6818700a201840889189011200da028c097005a02b40fe812f006a0144042409784220584022826700c300b405680e50006082c06a405182c2040406e8062806b06a404381d0805b01442ac8011018202b40b080cf005a03dc01a8101021e041c0308211012e05f40428275094a218c42d857b10aa1f5a04bc061042205840168035020e043c080810b0022030405680510b5e033c0ff8181251221d481984a501e202169e68013031a02440e3406182c200b401a810f021603dc00880c100a216bc067804501ca0604944887310ea21548198bb90e0612aa01ac161041603ea016c16104ce00b40728045042207f40428019002203040568161019e025c0be846d026e018425f84bd00d6011c34a854f006a03c204bc02d01ca07f40428019012e039c03140978846133c01680e503fa01442ac80ad019e01c401c803b0c7e11144218f13012d02c6073813a805b082c0ff8085003202b401680510b5e033c8508877108e039c031813b00e200e409b803b0baa0602042c47901c2025c02880110182033c3a5850e80230584062816501620314079819d012e02b40b080cf008a07f410880112272032c042810f1f1205f2008c0b1018a03cc0ce84db03fa02b402880cf00e200e4018803b0c7e0f1c5db86cd02e6078c0f08125002209ba065c0b1018a03cc0ce80450422136c0f5805107fe025c05685af019e44e403180850236032c3898483024502c606280f3033a025c05680510b5e141c0b080cf003a059c072804503fa08440979139010a046c389814102fa09b47898469172e)) (q (ReplayFast.packedGroup 5 0x19a008c01d025e03e2006c0e7001a00e4004400d84be03cc005810501ce181c23c8009051e027c1468e6d0c36189c31580030e1a0034067803300221384092400d8216077a005c0e70446039c00580410011002e07381ed000208cc00680170c0e002c0398571010200246c180a8801b0404872400b81ce181c102814903da06540d28001003e002c3e682330026003419b805d01de077a00fc5850b26128a006c0e7032a0694005800c802f039c1478008801b065400982bf02ea05bc906400b80be409404e400380160034001800f002b033c02380bc8007003400180010241003e0798030801b0034001825f02120034001825f0c22195404c8001001a033c001862d016a0872006c001005a003c3088023000600040069279216201f427f809b002a052400f86e7046e026c12f8001001a32c40298999007a04fc0d58212802b003c005861100fa42c427f92790046033c0018001196a087439a87371e62014c11b8169015e09b2007c0cf0006002c0008043009a00bc10e80b50e6e08da001c015044a000c00a800100760a443088001001e009c018801703e9009e27f80430b92002c3088001001a055448781d5028e009c015920d086a007c0c986c10d8e012a013c00101b5003e02185c90c220004006800f251642c40f4849d091e24e2001c0150016000401d803700060554167826b004d000e0008037001600fc03781c1009245d41088045000500fe0f982cf004d00de00082230002005c016c1bf02a900ae28a8517046d005e021861100fa494404f802d05c100560058611000200bc01582d5059207040aa807d002e00ec04f8015195d005e000800b005e00ac00b82d50016000401782c9001600040e080370042037201bc1551b2e0702017c0490086070416580268057005c000802b005e06fc00782e3029a02da017c49f03e64944171402b8002088a013c0570139005e017800b0c220004006803b048e007c01382c90382055401b80dd002e1b0c01f401785aa0b240e080490c22055403e812b001e091c00f85030b92005c015403f848e007c364804a806f012403e800b195e019a013c00b00020294024804303820b2c013809c805f00bc123803a805f0f3c3088001001a007c01d8245037e0a9c0178301024e0702015c049195e02e463c40178a36147411b400f975e0702005c00b01a60344000812c8017003c108803f000218ec005849500fa450c30a801680171254005401780fe00da005ccdf0b8e010c0248017001e00fc06780010c220474005806309fe1d542dc8197073a167c01586ff0ee2087c13a402b816a0bc200bc001002e00aa01bc31904e9) (q (ReplayFast.packedGroup 4 0x114108928d0de6003c012800503a1000600a875b019a002ca0a80e50e961e1c2d8810d008e001c26e85c1015a0024000928510e621d46648bb917d21d8c42281068017002c0814001825e0002005c011002a033c08684dd0ac6494c43980cd0026504c1e680ac800301cc0518001029d001e0868211008a084407280070b62137424b887517721d8c3a487e1045a02ca003c2110daa09d436680e50eb6041408c8007002e03b2003c0fb01e203342d884dd092e21d45dc88731992042c41e90e70052002c2e0841b1de61f240034017a5ba064400d40018c224bc4188800125250056000801880271d2c0354011809e0432006c0010e32006489c8039010e04bc04887f30ae205cc07a91a7106605e406e80930329002e0818375020d000606680010013099c010400181e6000405f8009007618fc06080cf026e131407380ad021a002c942807110e6018c07b8a890051002e06780ad021a0c349424009819a000402380e704be04dc08d8009040a1a64317822f0182033c13a828504ce0434014909f01ca169c371810680130004067847909363eec771828901ad000e01a8084800303340798003002a039c001800101aa0702000c0e703da000411987cd05860b6c09d40038c0e039c005800d0f4a042444a862b0006004400481df012a) (ReplayFast.packedGroup 2 0x520054066800b282a170c07281bf000220cc27e85ab019e0434004804509ba430c12b8557042221cc056800d1036043c08380fd0e26068c90788650d1a108481782e10296000c11c8937234e09d4192835a8003033400080c10016505407290c504ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30763 : (runProg 6 (evenMask 217) (s30763,get4 s30763 0) p30763).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [40, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [40, 46] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h23 h32 h56 h78 h81 h88 h92 h93 h112 h118 h120 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s30763 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3521,Z7826,(R u1 Z3 1)⟩,⟨(R u16 Z782 16),(R Z4918 u78 78),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1743,(R (R Z5476 u22 22) u112 112),Z1743,Z1743⟩,⟨(R u49 Z2530 49),(R Z6538 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z165,Z3767,Z165,Z165⟩,⟨Z1006,(R Z5076 u78 78),Z1006,Z1006⟩,⟨(R Z1964 u54 54),(R (R Z5781 u32 32) u112 112),(R Z1964 u54 54),(R Z1964 u54 54)⟩,⟨(R (R u118 Z2781 118) u120 120),(R Z6824 u88 88),(R (R u118 Z2781 118) u120 120),(R (R u118 Z2781 118) u120 120)⟩⟩,⟨⟨Z329,(R Z4168 u78 78),Z329,Z329⟩,⟨(R u93 Z1299 93),(R (R Z5171 u78 78) u127 127),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6094,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2992,Z7193,Z2992,Z2992⟩⟩,⟨⟨Z483,(R (R Z4753 u22 22) u78 78),Z483,Z483⟩,⟨(R Z1435 u32 32),(R (R Z5272 u32 32) u112 112),(R Z1435 u32 32),(R Z1435 u32 32)⟩,⟨(R u45 Z2312 45),Z6350,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3236,(R Z7530 u92 92),Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3581,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z908 u22 22),Z4939,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1784,(R (R Z5545 u23 23) u32 32),Z1784,Z1784⟩,⟨(R u49 Z2586 49),Z6590,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z187,Z3861,Z187,Z187⟩,⟨(R (R Z1065 u22 22) u23 23),(R (R Z5095 u22 22) u78 78),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R u118 Z1989 118),(R (R Z5867 u112 112) u127 127),(R u118 Z1989 118),(R u118 Z1989 118)⟩,⟨(R (R Z2838 u120 120) u127 127),Z6872,(R (R Z2838 u120 120) u127 127),(R (R Z2838 u120 120) u127 127)⟩⟩,⟨⟨Z348,Z4232,Z348,Z348⟩,⟨Z1321,(R Z5198 u32 32),Z1321,Z1321⟩,⟨Z2201,Z6148,Z2201,Z2201⟩,⟨Z3063,Z7282,Z3063,Z3063⟩⟩,⟨⟨Z512,Z4782,Z512,Z512⟩,⟨(R u93 Z1513 93),Z5301,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨Z2329,Z6398,Z2329,Z2329⟩,⟨(R (R (R Z3315 u112 112) u120 120) u127 127),(R Z7642 u88 88),(R (R (R Z3315 u112 112) u120 120) u127 127),(R (R (R Z3315 u112 112) u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3641,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z960,(R Z4981 u32 32),Z960,Z960⟩,⟨Z1856,(R Z5614 u32 32),Z1856,Z1856⟩,⟨Z2648,Z6688,Z2648,Z2648⟩⟩,⟨⟨(R u65 Z232 65),Z3885,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u118 Z1139 118),(R (R Z5117 u32 32) u78 78),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z2047,(R Z5990 u92 92),Z2047,Z2047⟩,⟨(R u113 Z2921 113),Z6938,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z365,(R Z4452 u112 112),Z365,Z365⟩,⟨Z1353,(R Z5222 u23 23),Z1353,Z1353⟩,⟨(R u107 Z2230 107),Z6206,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3101 u92 92),(R Z7433 u88 88),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨(R u16 Z582 16),(R Z4839 u32 32),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1552 93),(R Z5333 u23 23),(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6442,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3376,(R Z7695 u92 92),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3712,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z990,(R Z5049 u112 112),Z990,Z990⟩,⟨Z1887,(R (R Z5701 u112 112) u127 127),Z1887,Z1887⟩,⟨(R u49 Z2694 49),(R Z6781 u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z283,(R Z4104 u112 112),Z283,Z283⟩,⟨(R Z1197 u88 88),(R (R Z5149 u32 32) u78 78),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u56 Z2066 56),Z6046,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨Z2971,Z7030,Z2971,Z2971⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4684,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R Z1407 u92 92),Z5244,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2248 43),(R Z6312 u92 92),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3177,Z7466,Z3177,Z3177⟩⟩,⟨⟨(R u16 Z682 16),(R Z4889 u112 112),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1610 93),(R Z5385 u112 112),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u49 Z2505 49),(R Z6486 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3464,(R Z7762 u92 92),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3545,Z7836,(R u1 Z9 1)⟩,⟨(R u16 Z790 16),(R Z4922 u22 22),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1756,(R (R Z5494 u22 22) u112 112),Z1756,Z1756⟩,⟨(R u113 Z2550 113),(R Z6548 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z173,Z3823,Z173,Z173⟩,⟨Z1018,(R Z5081 u78 78),Z1018,Z1018⟩,⟨(R Z1969 u54 54),(R (R Z5788 u32 32) u127 127),(R Z1969 u54 54),(R Z1969 u54 54)⟩,⟨(R u118 Z2785 118),(R Z6842 u92 92),(R u118 Z2785 118),(R u118 Z2785 118)⟩⟩,⟨⟨Z333,(R (R Z4188 u78 78) u127 127),Z333,Z333⟩,⟨Z1309,(R Z5176 u78 78),Z1309,Z1309⟩,⟨Z2169,Z6102,Z2169,Z2169⟩,⟨Z2996,Z7206,Z2996,Z2996⟩⟩,⟨⟨Z489,(R Z4760 u78 78),Z489,Z489⟩,⟨(R u93 Z1494 93),(R Z5280 u112 112),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2316 109),Z6358,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3267,Z7552,Z3267,Z3267⟩⟩⟩,⟨⟨⟨Z35,Z3601,Z35,Z35⟩,⟨Z923,Z4949,Z923,Z923⟩,⟨(R u107 Z1815 107),(R (R Z5554 u23 23) u112 112),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2603 113),Z6608,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z191,Z3868,Z191,Z191⟩,⟨Z1072,(R (R Z5100 u22 22) u78 78),Z1072,Z1072⟩,⟨Z2017,(R Z5907 u88 88),Z2017,Z2017⟩,⟨(R u56 Z2847 56),Z6883,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z352,(R Z4252 u127 127),Z352,Z352⟩,⟨Z1325,(R Z5207 u127 127),Z1325,Z1325⟩,⟨Z2205,Z6174,Z2205,Z2205⟩,⟨Z3073,Z7292,Z3073,Z3073⟩⟩,⟨⟨(R u107 Z547 107),Z4792,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u93 Z1517 93),Z5310,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u45 Z2333 45),Z6406,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3321,(R (R Z7650 u88 88) u92 92),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3656,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z970,Z4988,Z970,Z970⟩,⟨Z1866,(R Z5627 u112 112),Z1866,Z1866⟩,⟨Z2664,Z6712,Z2664,Z2664⟩⟩,⟨⟨Z244,Z3984,Z244,Z244⟩,⟨Z1185,(R Z5125 u78 78),Z1185,Z1185⟩,⟨Z2051,Z6006,Z2051,Z2051⟩,⟨(R u113 Z2937 113),(R Z6974 u88 88),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u16 Z370 16),(R (R Z4569 u32 32) u112 112),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R Z1357 u92 92),(R Z5227 u23 23),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u107 Z2235 107),Z6216,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3105,Z7443,Z3105,Z3105⟩⟩,⟨⟨(R Z613 u80 80),(R Z4860 u32 32),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1560,Z5346,Z1560,Z1560⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6450 u88 88),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3385,Z7726,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3719,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z994,(R (R Z5059 u23 23) u78 78),Z994,Z994⟩,⟨(R u45 Z1892 45),(R Z5758 u32 32),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u118 (R u113 Z2713 113) 118),Z6788,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨Z292,(R Z4128 u78 78),Z292,Z292⟩,⟨Z1254,(R (R Z5154 u32 32) u78 78),Z1254,Z1254⟩,⟨Z2076,(R Z6054 u88 88),Z2076,Z2076⟩,⟨Z2976,(R (R Z7108 u88 88) u92 92),Z2976,Z2976⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4708 u112 112) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1411 u92 92),Z5249,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2271 107),Z6320,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z3182 u54 54),Z7482,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z696,(R Z4903 u127 127),Z696,Z696⟩,⟨(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R Z5418 u22 22) u23 23),(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R (R Z1672 u80 80) u88 88) u92 92)⟩,⟨(R u113 Z2509 113),(R Z6494 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3489,Z7777,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3553,Z7848,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4927 u32 32),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1772,(R (R (R Z5502 u22 22) u112 112) u127 127),Z1772,Z1772⟩,⟨(R u118 (R u113 Z2554 113) 118),(R Z6562 u92 92),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨Z178,Z3842,Z178,Z178⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z5086 u78 78),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u118 Z1979 118),(R Z5802 u112 112),(R u118 Z1979 118),(R u118 Z1979 118)⟩,⟨(R u56 Z2792 56),Z6849,(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z340,Z4204,Z340,Z340⟩,⟨Z1313,(R (R Z5184 u78 78) u112 112),Z1313,Z1313⟩,⟨Z2178,Z6116,Z2178,Z2178⟩,⟨(R u43 Z3009 43),Z7246,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z501,(R Z4769 u22 22),Z501,Z501⟩,⟨(R u93 Z1499 93),Z5289,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2321 109),Z6368,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u56 Z3275 56),(R Z7577 u88 88),(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3606,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z931 u81 81),(R (R Z4956 u22 22) u32 32),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u107 Z1828 107),(R (R Z5579 u23 23) u112 112),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2614 113),Z6654,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3876,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1083 93),(R (R (R Z5105 u23 23) u32 32) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2026,Z5972,Z2026,Z2026⟩,⟨(R u56 Z2857 56),Z6893,(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨Z356,(R Z4372 u23 23),Z356,Z356⟩,⟨Z1339,(R (R Z5212 u22 22) u32 32),Z1339,Z1339⟩,⟨(R u43 Z2213 43),Z6184,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3078,Z7405,Z3078,Z3078⟩⟩,⟨⟨(R u107 Z556 107),(R Z4800 u22 22),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R (R Z1540 u22 22) u29 29) u32 32),(R (R Z5317 u22 22) u32 32),(R (R (R Z1540 u22 22) u29 29) u32 32),(R (R (R Z1540 u22 22) u29 29) u32 32)⟩,⟨(R u45 Z2337 45),Z6422,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3328,(R Z7657 u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z87,Z3675,Z87,Z87⟩,⟨Z981,(R Z5015 u32 32),Z981,Z981⟩,⟨Z1876,(R (R Z5667 u32 32) u112 112),Z1876,Z1876⟩,⟨Z2674,Z6723,Z2674,Z2674⟩⟩,⟨⟨(R Z268 u22 22),(R Z4052 u78 78),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1189,(R Z5130 u78 78),Z1189,Z1189⟩,⟨Z2056,Z6018,Z2056,Z2056⟩,⟨Z2957,(R Z6996 u92 92),Z2957,Z2957⟩⟩,⟨⟨Z383,(R (R Z4588 u32 32) u127 127),Z383,Z383⟩,⟨Z1361,(R Z5232 u23 23),Z1361,Z1361⟩,⟨(R u107 Z2239 107),Z6232,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u109 Z3137 109),(R Z7448 u92 92),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R Z4865 u32 32),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1591,(R Z5358 u112 112),Z1591,Z1591⟩,⟨(R u49 Z2491 49),(R Z6460 u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3415,(R Z7739 u92 92),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z141,Z3756,Z141,Z141⟩,⟨Z998,(R Z5067 u78 78),Z998,Z998⟩,⟨(R u109 Z1925 109),(R Z5768 u32 32),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2720 113),Z6800,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4140 u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1279 u29 29),(R Z5158 u78 78),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R (R Z2096 u112 112) u120 120),Z6068,(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,⟨Z2983,(R Z7131 u92 92),Z2983,Z2983⟩⟩,⟨⟨Z455,Z4734,Z455,Z455⟩,⟨Z1421,(R Z5253 u112 112),Z1421,Z1421⟩,⟨(R u107 Z2278 107),Z6328,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u118 Z3195 118),(R Z7503 u88 88),(R u118 Z3195 118),(R u118 Z3195 118)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4907 u23 23) u78 78),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R Z5428 u22 22) u23 23),(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (R Z1676 u80 80) u88 88) u92 92)⟩,⟨(R u113 Z2515 113),Z6510,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3496,Z7786,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3560,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z904 u22 22),Z4935,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1779,(R (R Z5516 u23 23) u112 112),Z1779,Z1779⟩,⟨(R u113 Z2558 113),Z6574,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z182,Z3854,Z182,Z182⟩,⟨(R (R Z1041 u88 88) u92 92),(R (R Z5090 u22 22) u78 78),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u118 Z1983 118),(R Z5830 u112 112),(R u118 Z1983 118),(R u118 Z1983 118)⟩,⟨(R (R Z2834 u120 120) u127 127),Z6857,(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩⟩,⟨⟨Z344,(R Z4216 u32 32),Z344,Z344⟩,⟨Z1317,(R (R Z5191 u78 78) u127 127),Z1317,Z1317⟩,⟨Z2197,Z6126,Z2197,Z2197⟩,⟨(R u107 Z3035 107),(R Z7256 u92 92),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4774 u32 32),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u93 Z1506 93),Z5296,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u109 Z2325 109),Z6382,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3303,Z7604,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3633,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z936,(R Z4964 u22 22),Z936,Z936⟩,⟨Z1838,(R Z5593 u112 112),Z1838,Z1838⟩,⟨Z2628,Z6678,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z225 65),Z3881,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u118 Z1128 118),(R (R Z5112 u23 23) u78 78),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z2038,Z5980,Z2038,Z2038⟩,⟨(R u56 (R Z2861 u54 54) 56),(R Z6905 u88 88),(R u56 (R Z2861 u54 54) 56),(R u56 (R Z2861 u54 54) 56)⟩⟩,⟨⟨Z360,(R (R Z4404 u23 23) u112 112),Z360,Z360⟩,⟨Z1343,(R (R Z5217 u22 22) u112 112),Z1343,Z1343⟩,⟨(R u107 Z2226 107),(R Z6194 u92 92),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3092,(R (R Z7424 u88 88) u92 92),Z3092,Z3092⟩⟩,⟨⟨Z565,(R (R Z4816 u23 23) u32 32),Z565,Z565⟩,⟨(R u93 Z1546 93),(R Z5327 u23 23),(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨(R u109 Z2361 109),Z6430,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3357,(R Z7681 u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3684,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z985 u81 81),Z5044,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1882,(R Z5675 u112 112),Z1882,Z1882⟩,⟨(R Z2679 u120 120),Z6740,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R Z272 u22 22),(R Z4084 u32 32),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1193,(R Z5135 u78 78),Z1193,Z1193⟩,⟨Z2060,Z6028,Z2060,Z2060⟩,⟨Z2962,Z7007,Z2962,Z2962⟩⟩,⟨⟨(R Z401 u80 80),Z4624,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1383,(R Z5237 u32 32),Z1383,Z1383⟩,⟨(R u43 Z2244 43),Z6300,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7456,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4871 u112 112),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1601 93),(R (R Z5377 u32 32) u112 112),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u49 Z2496 49),(R Z6470 u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3452,(R Z7754 u92 92),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z161,Z3761,Z161,Z161⟩,⟨Z1002,(R (R Z5072 u78 78) u127 127),Z1002,Z1002⟩,⟨Z1943,(R Z5776 u32 32),Z1943,Z1943⟩,⟨(R u118 Z2777 118),(R (R Z6819 u88 88) u92 92),(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨(R Z323 u23 23),(R (R Z4152 u32 32) u78 78),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u93 Z1287 93),(R (R Z5164 u78 78) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2101 u112 112) u120 120),Z6082,(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,⟨Z2987,Z7162,Z2987,Z2987⟩⟩,⟨⟨Z472,Z4745,Z472,Z472⟩,⟨Z1428,(R Z5268 u32 32),Z1428,Z1428⟩,⟨(R u45 Z2308 45),Z6340,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3207,(R Z7522 u92 92),Z3207,Z3207⟩⟩,⟨⟨Z776,(R Z4912 u78 78),Z776,Z776⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5449 u22 22) u112 112),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2522,Z6530,Z2522,Z2522⟩,⟨Z3503,Z7795,Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3522,Z7831,(R u1 Z4 1)⟩,⟨(R u16 Z784 16),(R Z4919 u78 78),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1753,(R Z5478 u22 22),Z1753,Z1753⟩,⟨(R u49 Z2531 49),(R Z6542 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z166,Z3769,Z166,Z166⟩,⟨Z1007,(R (R Z5078 u32 32) u78 78),Z1007,Z1007⟩,⟨Z1965,(R (R (R Z5782 u32 32) u112 112) u127 127),Z1965,Z1965⟩,⟨(R (R u118 Z2782 118) u120 120),(R Z6828 u88 88),(R (R u118 Z2782 118) u120 120),(R (R u118 Z2782 118) u120 120)⟩⟩,⟨⟨Z330,(R (R Z4172 u78 78) u112 112),Z330,Z330⟩,⟨(R Z1304 u81 81),(R Z5172 u78 78),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6096,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2993,Z7197,Z2993,Z2993⟩⟩,⟨⟨Z484,(R (R Z4754 u23 23) u78 78),Z484,Z484⟩,⟨(R Z1438 u32 32),(R Z5274 u32 32),(R Z1438 u32 32),(R Z1438 u32 32)⟩,⟨(R u109 Z2313 109),Z6352,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3264,Z7533,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3582,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z920,(R Z4942 u32 32),Z920,Z920⟩,⟨(R u43 Z1789 43),(R (R (R Z5546 u23 23) u32 32) u112 112),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2587 49),Z6594,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z188,Z3862,Z188,Z188⟩,⟨(R (R Z1068 u23 23) u29 29),(R (R Z5096 u22 22) u78 78),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z1991,(R (R Z5868 u112 112) u127 127),Z1991,Z1991⟩,⟨(R Z2839 u127 127),Z6873,(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩,⟨⟨Z349,(R Z4236 u112 112),Z349,Z349⟩,⟨Z1322,Z5202,Z1322,Z1322⟩,⟨Z2202,Z6152,Z2202,Z2202⟩,⟨Z3065,Z7285,Z3065,Z3065⟩⟩,⟨⟨(R u43 Z531 43),(R Z4783 u127 127),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u93 Z1514 93),(R Z5304 u112 112),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u45 Z2330 45),Z6400,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3316 u112 112) u120 120),(R (R Z7643 u88 88) u92 92),(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3652,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z967,Z4982,Z967,Z967⟩,⟨Z1858,(R Z5615 u32 32),Z1858,Z1858⟩,⟨Z2652,Z6702,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z233 65),Z3886,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u118 Z1140 118),(R Z5118 u78 78),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2048,(R Z5992 u92 92),Z2048,Z2048⟩,⟨(R u113 Z2924 113),Z6950,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z366,Z4464,Z366,Z366⟩,⟨(R Z1354 u92 92),(R Z5223 u23 23),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u107 Z2232 107),Z6208,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3102 u92 92),(R Z7434 u92 92),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z593,(R Z4844 u112 112),Z593,Z593⟩,⟨(R u93 Z1554 93),(R (R Z5335 u23 23) u112 112),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6444,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3378,(R Z7696 u92 92),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3713,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z991,(R (R Z5050 u112 112) u127 127),Z991,Z991⟩,⟨Z1888,(R Z5754 u32 32),Z1888,Z1888⟩,⟨(R u49 Z2700 49),(R Z6783 u92 92),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z285,Z4112,Z285,Z285⟩,⟨(R Z1198 u88 88),(R (R Z5150 u32 32) u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2067,Z6048,Z2067,Z2067⟩,⟨Z2972,Z7035,Z2972,Z2972⟩⟩,⟨⟨(R u1 Z414 1),Z4688,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1408 u92 92),Z5245,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2249 43),Z6314,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z3179 u54 54),Z7477,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨(R u16 Z683 16),(R Z4895 u112 112),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u93 Z1612 93),Z5405,(R u93 Z1612 93),(R u93 Z1612 93)⟩,⟨(R u113 Z2506 113),(R Z6488 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3465,(R Z7767 u92 92),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3546,Z7841,(R u1 Z11 1)⟩,⟨(R u16 Z792 16),(R Z4923 u23 23),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1768,(R Z5496 u22 22),Z1768,Z1768⟩,⟨(R u113 Z2551 113),(R Z6550 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z174,Z3826,Z174,Z174⟩,⟨Z1019,(R Z5082 u78 78),Z1019,Z1019⟩,⟨Z1970,Z5789,Z1970,Z1970⟩,⟨(R (R u118 Z2786 118) u120 120),(R Z6843 u92 92),(R (R u118 Z2786 118) u120 120),(R (R u118 Z2786 118) u120 120)⟩⟩,⟨⟨Z334,Z4192,Z334,Z334⟩,⟨Z1310,(R (R Z5178 u78 78) u112 112),Z1310,Z1310⟩,⟨Z2175,Z6110,Z2175,Z2175⟩,⟨Z2997,(R Z7229 u88 88),Z2997,Z2997⟩⟩,⟨⟨Z495,(R Z4762 u78 78),Z495,Z495⟩,⟨(R u93 Z1495 93),Z5283,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2317 109),(R Z6362 u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u56 Z3269 56),Z7556,(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3602,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z924,(R (R Z4952 u22 22) u23 23),Z924,Z924⟩,⟨(R u107 Z1818 107),(R (R Z5561 u23 23) u112 112),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2604 113),Z6634,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z192,Z3873,Z192,Z192⟩,⟨(R u93 Z1076 93),(R (R (R Z5101 u22 22) u78 78) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2018,Z5960,Z2018,Z2018⟩,⟨(R u56 Z2848 56),(R Z6889 u88 88),(R u56 Z2848 56),(R u56 Z2848 56)⟩⟩,⟨⟨Z353,(R Z4296 u112 112),Z353,Z353⟩,⟨Z1326,(R (R Z5208 u22 22) u23 23),Z1326,Z1326⟩,⟨Z2206,Z6178,Z2206,Z2206⟩,⟨Z3074,(R Z7399 u88 88),Z3074,Z3074⟩⟩,⟨⟨(R u107 Z548 107),(R Z4794 u112 112),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u93 Z1518 93),(R Z5311 u127 127),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u45 Z2334 45),(R Z6410 u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3322,(R (R Z7651 u88 88) u92 92),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3671,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z971,(R Z4992 u32 32),Z971,Z971⟩,⟨Z1867,Z5640,Z1867,Z1867⟩,⟨Z2668,Z6713,Z2668,Z2668⟩⟩,⟨⟨Z247,(R Z3996 u23 23),Z247,Z247⟩,⟨Z1186,(R (R Z5126 u78 78) u127 127),Z1186,Z1186⟩,⟨(R u56 Z2052 56),Z6008,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨Z2942,(R Z6976 u88 88),Z2942,Z2942⟩⟩,⟨⟨Z372,(R (R Z4571 u32 32) u112 112),Z372,Z372⟩,⟨Z1358,(R Z5228 u23 23),Z1358,Z1358⟩,⟨(R u107 Z2236 107),Z6222,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u45 Z3108 45),(R Z7444 u92 92),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R Z4861 u32 32),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1563,(R Z5347 u112 112),Z1563,Z1563⟩,⟨(R u16 Z2453 16),(R (R Z6454 u88 88) u92 92),(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3388,Z7731,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3722,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z995,(R Z5061 u78 78),Z995,Z995⟩,⟨(R u45 Z1899 45),(R Z5761 u32 32),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u118 (R u113 Z2714 113) 118),Z6792,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4131 u22 22) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1275 u29 29),(R (R Z5155 u32 32) u78 78),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨Z2079,(R Z6056 u88 88),Z2079,Z2079⟩,⟨Z2978,(R Z7109 u88 88),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z437 65),(R Z4728 u127 127),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1415,Z5250,Z1415,Z1415⟩,⟨(R u107 Z2272 107),Z6322,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3184 u54 54),Z7487,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z724,(R Z4904 u78 78),Z724,Z724⟩,⟨(R (R Z1673 u88 88) u92 92),(R (R Z5419 u22 22) u23 23),(R (R Z1673 u88 88) u92 92),(R (R Z1673 u88 88) u92 92)⟩,⟨(R u113 Z2511 113),Z6498,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3491,Z7781,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3555,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4931,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1774,(R (R Z5508 u22 22) u127 127),Z1774,Z1774⟩,⟨(R u118 (R u113 Z2555 113) 118),(R Z6566 u92 92),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨Z179,Z3845,Z179,Z179⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R Z5087 u78 78) u127 127),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1980,(R Z5809 u112 112),Z1980,Z1980⟩,⟨(R u56 Z2795 56),Z6850,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z341,Z4208,Z341,Z341⟩,⟨Z1314,(R (R Z5185 u78 78) u112 112),Z1314,Z1314⟩,⟨Z2180,Z6118,Z2180,Z2180⟩,⟨(R u43 Z3018 43),Z7247,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z505,(R Z4770 u23 23),Z505,Z505⟩,⟨(R u93 Z1503 93),Z5290,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 Z2322 109),Z6374,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3276,Z7587,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3613,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z932 u81 81),(R Z4960 u22 22),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u107 Z1830 107),(R (R (R Z5580 u23 23) u112 112) u127 127),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2616 113),Z6664,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3877,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1091 u81 81),(R (R Z5106 u23 23) u78 78),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z2032,Z5974,Z2032,Z2032⟩,⟨(R u56 Z2858 56),Z6895,(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨Z357,(R Z4376 u23 23),Z357,Z357⟩,⟨Z1340,(R Z5213 u22 22),Z1340,Z1340⟩,⟨(R u43 Z2216 43),(R Z6186 u88 88),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3080,Z7406,Z3080,Z3080⟩⟩,⟨⟨(R u107 Z557 107),(R Z4804 u22 22),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R (R Z1541 u22 22) u29 29) u32 32),(R Z5321 u22 22),(R (R (R Z1541 u22 22) u29 29) u32 32),(R (R (R Z1541 u22 22) u29 29) u32 32)⟩,⟨(R u45 Z2338 45),Z6424,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3351,(R Z7659 u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z88,Z3677,Z88,Z88⟩,⟨Z982,(R (R Z5016 u32 32) u112 112),Z982,Z982⟩,⟨Z1877,(R Z5669 u32 32),Z1877,Z1877⟩,⟨(R Z2675 u120 120),Z6725,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z269,Z4056,Z269,Z269⟩,⟨Z1190,(R Z5131 u78 78),Z1190,Z1190⟩,⟨(R u56 Z2057 56),Z6020,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨Z2958,(R Z7000 u92 92),Z2958,Z2958⟩⟩,⟨⟨Z386,Z4592,Z386,Z386⟩,⟨Z1362,(R Z5233 u23 23),Z1362,Z1362⟩,⟨(R u107 Z2240 107),Z6294,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u109 Z3139 109),(R Z7451 u92 92),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4866 u32 32),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R (R Z1593 u23 23) u29 29) u32 32),Z5360,(R (R (R Z1593 u23 23) u29 29) u32 32),(R (R (R Z1593 u23 23) u29 29) u32 32)⟩,⟨(R u49 Z2492 49),(R Z6464 u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3417,(R Z7740 u92 92),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z149,Z3758,Z149,Z149⟩,⟨Z999,(R (R Z5068 u78 78) u112 112),Z999,Z999⟩,⟨(R u109 Z1931 109),(R (R Z5769 u32 32) u112 112),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2726 113),Z6801,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4144 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1281 93),(R Z5159 u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2097 u112 112),Z6074,(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z2984,(R Z7136 u92 92),Z2984,Z2984⟩⟩,⟨⟨Z459,(R Z4736 u22 22),Z459,Z459⟩,⟨Z1422,Z5255,Z1422,Z1422⟩,⟨(R u45 Z2299 45),Z6330,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3197,(R Z7506 u88 88),Z3197,Z3197⟩⟩,⟨⟨(R Z773 u80 80),(R Z4908 u78 78),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R (R Z1677 u80 80) u88 88) u92 92),(R Z5431 u22 22),(R (R (R Z1677 u80 80) u88 88) u92 92),(R (R (R Z1677 u80 80) u88 88) u92 92)⟩,⟨(R u113 Z2516 113),Z6514,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3498,Z7788,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3572,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z905 u22 22),(R Z4936 u127 127),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1780,(R (R Z5522 u23 23) u32 32),Z1780,Z1780⟩,⟨Z2575,Z6578,Z2575,Z2575⟩⟩,⟨⟨Z184,Z3858,Z184,Z184⟩,⟨Z1042,(R (R (R Z5092 u22 22) u32 32) u78 78),Z1042,Z1042⟩,⟨(R u118 Z1985 118),(R Z5845 u112 112),(R u118 Z1985 118),(R u118 Z1985 118)⟩,⟨(R (R Z2835 u120 120) u127 127),Z6863,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z345,Z4220,Z345,Z345⟩,⟨Z1318,(R Z5193 u22 22),Z1318,Z1318⟩,⟨Z2198,(R Z6130 u92 92),Z2198,Z2198⟩,⟨(R u107 Z3041 107),Z7260,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z509,Z4778,Z509,Z509⟩,⟨(R u93 Z1507 93),(R Z5297 u127 127),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u109 Z2326 109),Z6384,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R (R Z3311 u112 112) u120 120) u127 127),Z7622,(R (R (R Z3311 u112 112) u120 120) u127 127),(R (R (R Z3311 u112 112) u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3635,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z957 u23 23),(R (R Z4969 u23 23) u32 32),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1849,(R Z5609 u32 32),Z1849,Z1849⟩,⟨(R u56 Z2645 56),Z6680,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R u65 Z226 65),Z3882,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u118 Z1130 118),(R (R Z5113 u23 23) u78 78),(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z2043,(R Z5982 u88 88),Z2043,Z2043⟩,⟨(R u56 (R Z2866 u54 54) 56),Z6908,(R u56 (R Z2866 u54 54) 56),(R u56 (R Z2866 u54 54) 56)⟩⟩,⟨⟨(R u16 Z361 16),(R Z4412 u23 23),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1350,(R Z5219 u22 22),Z1350,Z1350⟩,⟨(R u107 Z2227 107),(R Z6196 u92 92),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3095,(R Z7425 u88 88),Z3095,Z3095⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4821 u23 23) u112 112),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1547 93),(R Z5328 u23 23),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u109 Z2363 109),Z6432,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3372,(R Z7686 u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3707,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z986 u81 81),Z5045,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1884,(R Z5682 u112 112),Z1884,Z1884⟩,⟨(R Z2680 u120 120),Z6742,(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R Z273 u22 22),Z4092,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1194,(R Z5136 u78 78),Z1194,Z1194⟩,⟨(R u56 Z2061 56),Z6032,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨Z2965,Z7008,Z2965,Z2965⟩⟩,⟨⟨(R Z402 u88 88),(R Z4632 u112 112),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1385,Z5238,Z1385,Z1385⟩,⟨(R u43 Z2245 43),(R Z6304 u88 88),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3158,Z7459,Z3158,Z3158⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4876,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1603,(R Z5379 u32 32),Z1603,Z1603⟩,⟨(R u49 Z2497 49),(R Z6476 u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3460,(R Z7756 u92 92),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z162,Z3762,Z162,Z162⟩,⟨Z1003,(R (R Z5073 u22 22) u78 78),Z1003,Z1003⟩,⟨Z1950,(R Z5777 u32 32),Z1950,Z1950⟩,⟨(R u118 Z2778 118),(R Z6820 u88 88),(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨(R Z324 u23 23),(R Z4156 u78 78),(R Z324 u23 23),(R Z324 u23 23)⟩,⟨Z1290,(R Z5166 u78 78),Z1290,Z1290⟩,⟨Z2102,Z6084,Z2102,Z2102⟩,⟨Z2988,Z7171,Z2988,Z2988⟩⟩,⟨⟨Z475,(R Z4746 u112 112),Z475,Z475⟩,⟨Z1429,(R Z5269 u32 32),Z1429,Z1429⟩,⟨(R u45 Z2309 45),Z6342,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3232,(R Z7525 u92 92),Z3232,Z3232⟩⟩,⟨⟨(R u16 Z778 16),(R Z4913 u78 78),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5451 u22 22),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2524 49),Z6532,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3505,Z7796,Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3524,Z7832,(R u1 Z5 1)⟩,⟨(R u16 Z786 16),(R (R Z4920 u78 78) u127 127),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1754,(R (R Z5483 u22 22) u112 112),Z1754,Z1754⟩,⟨(R u49 Z2532 49),(R Z6544 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z167,Z3774,Z167,Z167⟩,⟨Z1008,(R Z5079 u78 78),Z1008,Z1008⟩,⟨(R Z1966 u54 54),(R Z5786 u32 32),(R Z1966 u54 54),(R Z1966 u54 54)⟩,⟨(R (R u118 Z2783 118) u120 120),Z6833,(R (R u118 Z2783 118) u120 120),(R (R u118 Z2783 118) u120 120)⟩⟩,⟨⟨Z331,(R Z4180 u78 78),Z331,Z331⟩,⟨Z1307,(R (R Z5173 u78 78) u112 112),Z1307,Z1307⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6098,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2994,Z7200,Z2994,Z2994⟩⟩,⟨⟨Z485,(R (R Z4758 u32 32) u78 78),Z485,Z485⟩,⟨(R Z1439 u32 32),(R Z5275 u32 32),(R Z1439 u32 32),(R Z1439 u32 32)⟩,⟨(R u109 Z2314 109),(R Z6354 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3265,Z7534,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3585,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z921,Z4946,Z921,Z921⟩,⟨(R u43 Z1792 43),(R (R Z5549 u23 23) u32 32),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2588 49),Z6598,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z189,Z3863,Z189,Z189⟩,⟨(R u93 Z1070 93),(R (R (R Z5097 u22 22) u78 78) u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1996,(R Z5872 u127 127),Z1996,Z1996⟩,⟨(R u56 Z2845 56),Z6877,(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨Z350,Z4244,Z350,Z350⟩,⟨Z1323,(R Z5203 u112 112),Z1323,Z1323⟩,⟨Z2203,Z6160,Z2203,Z2203⟩,⟨Z3067,Z7286,Z3067,Z3067⟩⟩,⟨⟨(R u107 Z542 107),(R Z4785 u23 23),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u93 Z1515 93),(R Z5305 u112 112),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u45 Z2331 45),(R Z6402 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3318,(R (R Z7646 u88 88) u92 92),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3653,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z968,Z4985,Z968,Z968⟩,⟨Z1862,(R (R Z5616 u32 32) u127 127),Z1862,Z1862⟩,⟨Z2662,Z6708,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z237 65),Z3976,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u118 Z1141 118),(R (R Z5122 u78 78) u112 112),(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z2049,Z5994,Z2049,Z2049⟩,⟨(R u113 Z2928 113),(R (R Z6972 u88 88) u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 Z367 16),(R Z4496 u112 112),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R Z1355 u92 92),(R (R Z5225 u23 23) u32 32),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u107 Z2233 107),Z6210,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3103 u92 92),Z7435,(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨Z606,Z4846,Z606,Z606⟩,⟨Z1556,(R (R Z5339 u23 23) u127 127),Z1556,Z1556⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6446,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3380,Z7703,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3716,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z992,(R Z5057 u78 78),Z992,Z992⟩,⟨Z1889,(R Z5755 u32 32),Z1889,Z1889⟩,⟨(R u118 (R u113 Z2708 113) 118),Z6784,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨Z286,(R Z4120 u127 127),Z286,Z286⟩,⟨(R u56 Z1220 56),(R (R Z5151 u32 32) u78 78),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u56 Z2068 56),Z6050,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨Z2973,Z7036,Z2973,Z2973⟩⟩,⟨⟨(R u1 Z420 1),(R Z4700 u112 112),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z1409 u92 92),(R Z5246 u127 127),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2250 43),Z6316,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z3180 u54 54),Z7478,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨(R u16 Z685 16),(R Z4896 u112 112),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R Z1623 u127 127),(R Z5409 u112 112),(R Z1623 u127 127),(R Z1623 u127 127)⟩,⟨(R u113 Z2507 113),(R Z6490 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3467,(R Z7768 u92 92),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3547,Z7842,(R u1 Z14 1)⟩,⟨(R u16 Z795 16),Z4924,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1770,(R (R Z5500 u22 22) u112 112),Z1770,Z1770⟩,⟨(R u113 Z2552 113),(R Z6552 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z175,Z3829,Z175,Z175⟩,⟨Z1025,(R (R Z5083 u78 78) u112 112),Z1025,Z1025⟩,⟨(R u118 Z1972 118),(R Z5791 u112 112),(R u118 Z1972 118),(R u118 Z1972 118)⟩,⟨Z2787,(R Z6846 u92 92),Z2787,Z2787⟩⟩,⟨⟨Z335,(R Z4196 u22 22),Z335,Z335⟩,⟨Z1311,(R Z5181 u78 78),Z1311,Z1311⟩,⟨Z2176,Z6112,Z2176,Z2176⟩,⟨Z2998,(R Z7238 u92 92),Z2998,Z2998⟩⟩,⟨⟨Z499,(R (R Z4763 u78 78) u112 112),Z499,Z499⟩,⟨(R u93 Z1497 93),(R Z5284 u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2319 109),(R Z6364 u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3270,Z7565,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3603,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z926,(R Z4953 u22 22),Z926,Z926⟩,⟨(R u107 Z1819 107),(R (R Z5572 u23 23) u112 112),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2605 113),Z6648,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z193,Z3874,Z193,Z193⟩,⟨(R u93 Z1077 93),(R (R Z5102 u23 23) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2020,Z5962,Z2020,Z2020⟩,⟨(R u56 Z2849 56),(R Z6891 u92 92),(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨Z354,(R (R Z4332 u22 22) u32 32),Z354,Z354⟩,⟨Z1327,(R Z5209 u22 22),Z1327,Z1327⟩,⟨(R u43 Z2210 43),Z6180,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3075,(R Z7401 u92 92),Z3075,Z3075⟩⟩,⟨⟨(R u107 Z551 107),(R Z4798 u127 127),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1519,(R Z5312 u127 127),Z1519,Z1519⟩,⟨(R u45 Z2335 45),Z6414,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3324,(R Z7654 u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3672,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z979,Z4996,Z979,Z979⟩,⟨Z1873,(R Z5644 u112 112),Z1873,Z1873⟩,⟨Z2669,(R Z6719 u88 88),Z2669,Z2669⟩⟩,⟨⟨Z258,(R Z4012 u32 32),Z258,Z258⟩,⟨Z1187,(R (R Z5128 u32 32) u78 78),Z1187,Z1187⟩,⟨Z2054,Z6010,Z2054,Z2054⟩,⟨Z2946,(R Z6981 u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u16 Z373 16),(R (R Z4572 u32 32) u112 112),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨(R Z1359 u92 92),(R Z5229 u23 23),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u107 Z2237 107),Z6226,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u45 Z3117 45),(R Z7445 u92 92),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R Z615 u92 92),(R Z4862 u32 32),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z1571 u78 78),Z5349,(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨Z2456,(R (R Z6456 u88 88) u92 92),Z2456,Z2456⟩,⟨Z3412,Z7732,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3735,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z996,(R (R Z5063 u32 32) u78 78),Z996,Z996⟩,⟨(R u109 Z1918 109),(R (R Z5763 u32 32) u112 112),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2718 113),(R Z6794 u88 88),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4132 u22 22) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1276 u29 29),(R (R (R Z5156 u32 32) u78 78) u127 127),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨Z2082,(R Z6062 u92 92),Z2082,Z2082⟩,⟨Z2979,(R Z7110 u88 88),Z2979,Z2979⟩⟩,⟨⟨(R u65 Z440 65),(R Z4732 u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1416,Z5251,Z1416,Z1416⟩,⟨(R u107 Z2276 107),Z6324,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u118 Z3186 118),Z7488,(R u118 Z3186 118),(R u118 Z3186 118)⟩⟩,⟨⟨(R u16 Z732 16),(R Z4905 u78 78),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R (R Z1674 u80 80) u92 92),(R (R (R Z5421 u22 22) u23 23) u32 32),(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨(R u113 Z2512 113),Z6506,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3493,Z7782,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3557,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4932 u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1775,(R Z5509 u23 23),Z1775,Z1775⟩,⟨(R u113 Z2556 113),(R Z6568 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z180,Z3847,Z180,Z180⟩,⟨(R Z1038 u88 88),(R (R (R Z5088 u22 22) u23 23) u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u118 Z1981 118),(R (R Z5810 u112 112) u127 127),(R u118 Z1981 118),(R u118 Z1981 118)⟩,⟨Z2829,Z6851,Z2829,Z2829⟩⟩,⟨⟨Z342,(R Z4213 u32 32),Z342,Z342⟩,⟨Z1315,(R (R (R Z5186 u78 78) u112 112) u127 127),Z1315,Z1315⟩,⟨Z2195,Z6120,Z2195,Z2195⟩,⟨(R u107 Z3028 107),(R Z7248 u92 92),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z506 u78 78),Z4771,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u93 Z1504 93),(R Z5291 u127 127),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u109 Z2323 109),Z6378,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u56 Z3278 56),(R Z7596 u92 92),(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3620,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z933 u81 81),(R (R Z4961 u22 22) u112 112),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1833,(R (R Z5586 u23 23) u127 127),Z1833,Z1833⟩,⟨(R u113 Z2617 113),Z6666,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3878,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1126,(R (R Z5109 u23 23) u78 78),Z1126,Z1126⟩,⟨Z2034,Z5976,Z2034,Z2034⟩,⟨(R u56 Z2859 56),Z6902,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u16 Z358 16),(R (R Z4384 u23 23) u32 32),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1341,(R Z5214 u22 22),Z1341,Z1341⟩,⟨(R u43 Z2222 43),(R Z6188 u88 88),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3083,Z7410,Z3083,Z3083⟩⟩,⟨⟨(R u107 Z558 107),(R Z4806 u22 22),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R (R Z1543 u22 22) u29 29) u32 32),(R (R Z5322 u22 22) u112 112),(R (R (R Z1543 u22 22) u29 29) u32 32),(R (R (R Z1543 u22 22) u29 29) u32 32)⟩,⟨(R u45 Z2339 45),Z6426,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3352,(R Z7673 u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3680,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z983 u81 81),(R Z5018 u32 32),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1878,(R Z5670 u32 32),Z1878,Z1878⟩,⟨(R Z2676 u120 120),(R Z6736 u88 88),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨(R Z270 u22 22),(R Z4068 u23 23),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1191,(R Z5132 u78 78),Z1191,Z1191⟩,⟨Z2058,Z6024,Z2058,Z2058⟩,⟨Z2959,Z7002,Z2959,Z2959⟩⟩,⟨⟨Z392,Z4596,Z392,Z392⟩,⟨Z1365,(R (R Z5234 u23 23) u127 127),Z1365,Z1365⟩,⟨(R u107 Z2241 107),Z6296,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7452 u92 92),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4867 u32 32) u127 127),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u93 Z1599 93),(R Z5375 u32 32),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u49 Z2494 49),(R Z6466 u88 88),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3420,(R Z7746 u92 92),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z157,Z3759,Z157,Z157⟩,⟨Z1000,(R Z5070 u78 78),Z1000,Z1000⟩,⟨(R u109 Z1936 109),(R Z5771 u32 32),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u118 Z2769 118),Z6805,(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4149 u32 32) u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1284,(R (R Z5160 u78 78) u112 112),Z1284,Z1284⟩,⟨(R (R Z2099 u112 112) u120 120),Z6076,(R (R Z2099 u112 112) u120 120),(R (R Z2099 u112 112) u120 120)⟩,⟨Z2985,Z7139,Z2985,Z2985⟩⟩,⟨⟨Z463,(R Z4737 u23 23),Z463,Z463⟩,⟨Z1423,Z5256,Z1423,Z1423⟩,⟨(R u45 Z2300 45),Z6332,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u118 Z3199 118),(R Z7507 u88 88),(R u118 Z3199 118),(R u118 Z3199 118)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4909 u78 78),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5433 u22 22) u32 32),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2518 113),Z6522,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3500,Z7789,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3575,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z906 u22 22),(R Z4937 u22 22),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1781,(R (R Z5527 u23 23) u112 112),Z1781,Z1781⟩,⟨(R u49 Z2576 49),Z6582,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z185,Z3859,Z185,Z185⟩,⟨(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R Z5093 u22 22) u78 78),(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R (R Z1063 u22 22) u23 23) u29 29)⟩,⟨(R u118 Z1986 118),(R (R Z5846 u112 112) u127 127),(R u118 Z1986 118),(R u118 Z1986 118)⟩,⟨(R Z2836 u120 120),Z6869,(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨Z346,Z4224,Z346,Z346⟩,⟨Z1319,(R Z5194 u23 23),Z1319,Z1319⟩,⟨Z2199,Z6134,Z2199,Z2199⟩,⟨(R u107 Z3045 107),Z7263,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4779 u112 112),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1509 93),(R Z5298 u112 112),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u109 Z2327 109),Z6392,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R (R Z3312 u120 120) u127 127),Z7631,(R (R Z3312 u120 120) u127 127),(R (R Z3312 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3637,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z958 u23 23),(R Z4973 u23 23),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1850,(R Z5611 u32 32),Z1850,Z1850⟩,⟨(R u56 Z2646 56),Z6682,(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨(R u65 Z227 65),Z3883,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u118 Z1131 118),(R (R (R Z5114 u23 23) u78 78) u127 127),(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z2044,(R Z5984 u88 88),Z2044,Z2044⟩,⟨Z2893,Z6916,Z2893,Z2893⟩⟩,⟨⟨Z363,(R (R Z4420 u23 23) u127 127),Z363,Z363⟩,⟨Z1351,(R Z5220 u22 22),Z1351,Z1351⟩,⟨(R u107 Z2228 107),Z6198,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3099,(R Z7428 u88 88),Z3099,Z3099⟩⟩,⟨⟨(R u16 Z577 16),(R Z4828 u32 32),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1549 93),(R (R Z5330 u23 23) u32 32),(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R (R Z2381 u78 78) u112 112),Z6438,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨Z3373,(R Z7687 u88 88),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3708,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z988 u81 81),(R Z5046 u127 127),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1885,(R Z5699 u112 112),Z1885,Z1885⟩,⟨Z2681,Z6758,Z2681,Z2681⟩⟩,⟨⟨Z276,Z4096,Z276,Z276⟩,⟨(R Z1195 u88 88),(R (R Z5137 u78 78) u127 127),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u56 Z2063 56),Z6034,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨Z2968,Z7026,Z2968,Z2968⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R Z4656 u112 112),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1397,Z5241,Z1397,Z1397⟩,⟨(R u43 Z2246 43),Z6306,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3165,Z7460,Z3165,Z3165⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4878 u112 112),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1606,(R Z5380 u32 32),Z1606,Z1606⟩,⟨(R u49 Z2499 49),(R Z6482 u88 88),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3462,(R Z7758 u92 92),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z163,Z3763,Z163,Z163⟩,⟨Z1004,(R (R Z5074 u23 23) u78 78),Z1004,Z1004⟩,⟨Z1956,(R (R Z5778 u32 32) u127 127),Z1956,Z1956⟩,⟨(R u118 Z2779 118),(R Z6821 u88 88),(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨(R Z325 u23 23),(R Z4160 u78 78),(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R u93 Z1292 93),(R Z5169 u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6090,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2989,Z7191,Z2989,Z2989⟩⟩,⟨⟨Z478,(R Z4751 u78 78),Z478,Z478⟩,⟨Z1433,(R Z5270 u32 32),Z1433,Z1433⟩,⟨(R u45 Z2310 45),Z6346,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3234,(R Z7526 u92 92),Z3234,Z3234⟩⟩,⟨⟨(R u16 Z779 16),(R Z4915 u78 78),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1731,(R (R (R Z5468 u22 22) u32 32) u112 112),Z1731,Z1731⟩,⟨(R u49 Z2525 49),(R Z6534 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3517,Z7807,Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3525,Z7835,(R u1 Z8 1)⟩,⟨(R u16 Z788 16),Z4921,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1755,(R (R Z5489 u22 22) u112 112),Z1755,Z1755⟩,⟨(R u118 (R u113 Z2549 113) 118),(R Z6546 u92 92),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨Z172,Z3793,Z172,Z172⟩,⟨Z1009,(R Z5080 u78 78),Z1009,Z1009⟩,⟨(R Z1967 u54 54),(R (R Z5787 u32 32) u127 127),(R Z1967 u54 54),(R Z1967 u54 54)⟩,⟨(R (R u118 Z2784 118) u120 120),(R Z6839 u92 92),(R (R u118 Z2784 118) u120 120),(R (R u118 Z2784 118) u120 120)⟩⟩,⟨⟨Z332,(R Z4184 u78 78),Z332,Z332⟩,⟨Z1308,(R Z5175 u78 78),Z1308,Z1308⟩,⟨Z2155,Z6100,Z2155,Z2155⟩,⟨Z2995,Z7201,Z2995,Z2995⟩⟩,⟨⟨Z488,(R Z4759 u78 78),Z488,Z488⟩,⟨(R u93 Z1493 93),(R (R Z5276 u32 32) u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2315 109),(R Z6356 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u56 Z3266 56),Z7538,(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3598,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z922,(R Z4947 u112 112),Z922,Z922⟩,⟨(R u43 Z1793 43),(R (R (R Z5550 u23 23) u32 32) u127 127),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2602 113),Z6600,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z190,Z3866,Z190,Z190⟩,⟨Z1071,(R (R Z5099 u22 22) u78 78),Z1071,Z1071⟩,⟨Z2006,Z5875,Z2006,Z2006⟩,⟨(R u56 Z2846 56),Z6882,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z351,Z4248,Z351,Z351⟩,⟨Z1324,Z5205,Z1324,Z1324⟩,⟨Z2204,Z6168,Z2204,Z2204⟩,⟨Z3070,Z7291,Z3070,Z3070⟩⟩,⟨⟨(R u107 Z545 107),(R Z4789 u32 32),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u93 Z1516 93),(R (R Z5306 u112 112) u127 127),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u45 Z2332 45),(R Z6404 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3320,(R (R Z7647 u88 88) u92 92),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3654,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z969,(R Z4986 u112 112),Z969,Z969⟩,⟨Z1863,(R Z5620 u112 112),Z1863,Z1863⟩,⟨Z2663,Z6710,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z239 65),(R Z3980 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1142 u88 88),(R Z5124 u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2050,Z5996,Z2050,Z2050⟩,⟨(R u113 Z2934 113),(R Z6973 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z369,(R Z4564 u32 32),Z369,Z369⟩,⟨(R Z1356 u92 92),(R Z5226 u23 23),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u107 Z2234 107),Z6214,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3104 u92 92),Z7442,(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z4859 u32 32),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1558,(R Z5342 u32 32),Z1558,Z1558⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6448,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3382,Z7704,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3718,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z993,(R (R Z5058 u22 22) u78 78),Z993,Z993⟩,⟨Z1890,(R (R Z5756 u32 32) u112 112),Z1890,Z1890⟩,⟨(R u118 (R u113 Z2712 113) 118),Z6787,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨Z289,(R Z4124 u78 78),Z289,Z289⟩,⟨(R (R (R Z1222 u22 22) u23 23) u32 32),(R (R (R Z5152 u32 32) u78 78) u112 112),(R (R (R Z1222 u22 22) u23 23) u32 32),(R (R (R Z1222 u22 22) u23 23) u32 32)⟩,⟨(R u56 Z2069 56),Z6052,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨Z2975,Z7102,Z2975,Z2975⟩⟩,⟨⟨(R u1 Z423 1),(R Z4704 u112 112),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1410 u92 92),(R Z5248 u32 32),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2270 107),Z6318,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3181,Z7481,Z3181,Z3181⟩⟩,⟨⟨Z688,(R (R Z4897 u112 112) u127 127),Z688,Z688⟩,⟨Z1655,(R (R Z5411 u112 112) u127 127),Z1655,Z1655⟩,⟨(R u113 Z2508 113),(R Z6492 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3488,Z7776,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3550,Z7847,(R u1 Z16 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4925,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1771,(R (R Z5501 u22 22) u112 112),Z1771,Z1771⟩,⟨(R u118 (R u113 Z2553 113) 118),(R Z6558 u92 92),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨Z176,Z3830,Z176,Z176⟩,⟨Z1031,(R Z5085 u78 78),Z1031,Z1031⟩,⟨(R u118 Z1975 118),(R Z5797 u112 112),(R u118 Z1975 118),(R u118 Z1975 118)⟩,⟨(R u56 Z2789 56),(R Z6847 u92 92),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z336,(R Z4200 u23 23),Z336,Z336⟩,⟨Z1312,(R (R Z5182 u78 78) u127 127),Z1312,Z1312⟩,⟨Z2177,Z6114,Z2177,Z2177⟩,⟨(R u43 Z3005 43),Z7239,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z500,Z4768,Z500,Z500⟩,⟨(R u93 Z1498 93),(R Z5287 u112 112),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2320 109),Z6366,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u56 Z3272 56),Z7566,(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3604,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z927,(R Z4954 u22 22),Z927,Z927⟩,⟨(R u107 Z1827 107),(R (R Z5578 u23 23) u112 112),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2612 113),Z6652,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z194,Z3875,Z194,Z194⟩,⟨(R u93 Z1082 93),(R (R Z5103 u23 23) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2021,Z5964,Z2021,Z2021⟩,⟨(R u56 Z2850 56),Z6892,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u16 Z355 16),(R (R Z4352 u22 22) u112 112),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1338,(R Z5210 u22 22),Z1338,Z1338⟩,⟨(R u43 Z2212 43),Z6182,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3077,Z7402,Z3077,Z3077⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4799 u22 22) u23 23),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1538,(R (R Z5313 u22 22) u23 23),Z1538,Z1538⟩,⟨(R u45 Z2336 45),Z6418,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3325,(R Z7655 u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3674,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z980,(R Z4997 u112 112),Z980,Z980⟩,⟨Z1875,(R (R Z5646 u112 112) u127 127),Z1875,Z1875⟩,⟨Z2670,Z6722,Z2670,Z2670⟩⟩,⟨⟨Z262,(R Z4032 u112 112),Z262,Z262⟩,⟨Z1188,(R Z5129 u78 78),Z1188,Z1188⟩,⟨(R u56 Z2055 56),Z6012,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z2947,(R Z6995 u92 92),Z2947,Z2947⟩⟩,⟨⟨Z380,(R Z4580 u32 32),Z380,Z380⟩,⟨Z1360,(R (R Z5230 u23 23) u112 112),Z1360,Z1360⟩,⟨(R u107 Z2238 107),Z6230,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u45 Z3119 45),(R Z7447 u92 92),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R Z4863 u32 32) u112 112),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1572,(R Z5353 u32 32),Z1572,Z1572⟩,⟨(R u49 Z2490 49),(R Z6458 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3413,(R Z7736 u92 92),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z139,Z3737,Z139,Z139⟩,⟨Z997,(R Z5064 u78 78),Z997,Z997⟩,⟨(R u109 Z1924 109),(R (R Z5767 u32 32) u127 127),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2719 113),Z6797,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z296,(R (R Z4136 u23 23) u78 78),Z296,Z296⟩,⟨Z1278,(R Z5157 u78 78),Z1278,Z1278⟩,⟨Z2088,Z6066,Z2088,Z2088⟩,⟨Z2982,(R Z7112 u88 88),Z2982,Z2982⟩⟩,⟨⟨(R u65 Z446 65),(R Z4733 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1417,Z5252,Z1417,Z1417⟩,⟨(R u107 Z2277 107),Z6326,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u118 Z3189 118),(R (R Z7502 u88 88) u92 92),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z750,(R (R Z4906 u22 22) u78 78),Z750,Z750⟩,⟨(R (R Z1675 u80 80) u88 88),(R (R (R Z5426 u22 22) u23 23) u112 112),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨(R u113 Z2513 113),Z6508,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3495,Z7784,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3559,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z883,Z4934,Z883,Z883⟩,⟨Z1778,(R (R Z5511 u23 23) u32 32),Z1778,Z1778⟩,⟨(R u113 Z2557 113),Z6570,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z181,Z3849,Z181,Z181⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R Z5089 u22 22) u78 78),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1982,(R Z5818 u112 112),Z1982,Z1982⟩,⟨Z2832,Z6855,Z2832,Z2832⟩⟩,⟨⟨Z343,(R Z4215 u32 32),Z343,Z343⟩,⟨Z1316,(R Z5190 u78 78),Z1316,Z1316⟩,⟨Z2196,(R Z6124 u88 88),Z2196,Z2196⟩,⟨(R u107 Z3033 107),(R Z7255 u92 92),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z507 u78 78),Z4772,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u93 Z1505 93),Z5295,(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u109 Z2324 109),Z6380,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u56 Z3281 56),Z7603,(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3632,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z934 u81 81),(R Z4963 u22 22),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1837,(R Z5588 u32 32),Z1837,Z1837⟩,⟨Z2626,Z6672,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z221 65),Z3880,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1127,(R (R (R Z5110 u23 23) u78 78) u112 112),Z1127,Z1127⟩,⟨Z2035,Z5978,Z2035,Z2035⟩,⟨(R u56 Z2860 56),Z6903,(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨Z359,(R Z4392 u23 23),Z359,Z359⟩,⟨Z1342,(R Z5216 u22 22),Z1342,Z1342⟩,⟨(R u43 Z2225 43),Z6190,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3089,Z7422,Z3089,Z3089⟩⟩,⟨⟨Z559,(R (R Z4808 u22 22) u112 112),Z559,Z559⟩,⟨(R (R Z1545 u22 22) u32 32),(R Z5324 u22 22),(R (R Z1545 u22 22) u32 32),(R (R Z1545 u22 22) u32 32)⟩,⟨(R u109 Z2360 109),Z6428,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3353,(R Z7677 u88 88),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3683,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z984 u81 81),(R Z5042 u112 112),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1879,(R (R Z5671 u32 32) u127 127),Z1879,Z1879⟩,⟨(R Z2677 u120 120),Z6739,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R Z271 u22 22),Z4072,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1192,(R (R Z5133 u78 78) u112 112),Z1192,Z1192⟩,⟨(R u56 Z2059 56),Z6026,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨Z2961,Z7003,Z2961,Z2961⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4604 u112 112),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1371,Z5235,Z1371,Z1371⟩,⟨(R u43 Z2243 43),Z6298,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7455,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u109 Z659 109),Z4868,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u93 Z1600 93),(R Z5376 u32 32),(R u93 Z1600 93),(R u93 Z1600 93)⟩,⟨(R u49 Z2495 49),(R Z6468 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3451,(R Z7753 u92 92),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z160,Z3760,Z160,Z160⟩,⟨Z1001,(R Z5071 u78 78),Z1001,Z1001⟩,⟨Z1939,(R (R Z5774 u32 32) u112 112),Z1939,Z1939⟩,⟨(R u118 Z2770 118),Z6812,(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨Z300,(R (R Z4151 u32 32) u78 78),Z300,Z300⟩,⟨(R u93 Z1286 93),(R Z5163 u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2100 u112 112) u120 120),Z6080,(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,⟨Z2986,Z7144,Z2986,Z2986⟩⟩,⟨⟨Z471,(R Z4741 u32 32),Z471,Z471⟩,⟨Z1427,(R Z5257 u127 127),Z1427,Z1427⟩,⟨(R u45 Z2307 45),Z6338,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u118 Z3202 118),(R Z7511 u88 88),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨(R Z775 u80 80),(R (R Z4911 u32 32) u78 78),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5438 u22 22) u112 112),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 (R Z2521 u81 81) 113),Z6526,(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,⟨Z3501,Z7790,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3578,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z907,(R Z4938 u23 23),Z907,Z907⟩,⟨Z1782,(R (R Z5544 u23 23) u32 32),Z1782,Z1782⟩,⟨(R u49 Z2579 49),Z6584,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z186,Z3860,Z186,Z186⟩,⟨(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R Z5094 u22 22) u78 78),(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R (R Z1064 u22 22) u23 23) u29 29)⟩,⟨(R u118 Z1988 118),(R Z5866 u112 112),(R u118 Z1988 118),(R u118 Z1988 118)⟩,⟨(R (R Z2837 u120 120) u127 127),Z6871,(R (R Z2837 u120 120) u127 127),(R (R Z2837 u120 120) u127 127)⟩⟩,⟨⟨Z347,Z4228,Z347,Z347⟩,⟨Z1320,Z5195,Z1320,Z1320⟩,⟨Z2200,Z6138,Z2200,Z2200⟩,⟨Z3052,Z7264,Z3052,Z3052⟩⟩,⟨⟨(R Z511 u78 78),Z4781,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u93 Z1510 93),Z5300,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u109 Z2328 109),Z6394,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R (R Z3314 u112 112) u120 120) u127 127),Z7632,(R (R (R Z3314 u112 112) u120 120) u127 127),(R (R (R Z3314 u112 112) u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3639,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z959 u23 23),(R (R Z4974 u23 23) u112 112),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1853,(R (R Z5612 u32 32) u112 112),Z1853,Z1853⟩,⟨(R u56 Z2647 56),Z6684,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u65 Z231 65),Z3884,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1138,(R Z5115 u78 78),Z1138,Z1138⟩,⟨Z2046,Z5986,Z2046,Z2046⟩,⟨(R u49 Z2902 49),Z6937,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u16 Z364 16),Z4448,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1352,(R (R Z5221 u22 22) u127 127),Z1352,Z1352⟩,⟨(R u107 Z2229 107),Z6202,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z3100 u92 92),(R Z7429 u88 88),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z579,(R Z4833 u112 112),Z579,Z579⟩,⟨(R u93 Z1550 93),(R Z5331 u23 23),(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6440,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3375,(R Z7688 u92 92),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3710,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z989,(R Z5048 u112 112),Z989,Z989⟩,⟨Z1886,(R Z5700 u112 112),Z1886,Z1886⟩,⟨(R u49 Z2692 49),Z6779,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z277,Z4100,Z277,Z277⟩,⟨(R Z1196 u88 88),(R (R Z5148 u32 32) u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u56 Z2065 56),Z6044,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨Z2970,Z7029,Z2970,Z2970⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R Z4676 u112 112),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1401,(R Z5242 u112 112),Z1401,Z1401⟩,⟨(R u43 Z2247 43),(R Z6310 u92 92),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3171,Z7463,Z3171,Z3171⟩⟩,⟨⟨Z679,(R Z4884 u112 112),Z679,Z679⟩,⟨(R u93 Z1609 93),(R (R Z5381 u32 32) u127 127),(R u93 Z1609 93),(R u93 Z1609 93)⟩,⟨(R u49 Z2502 49),(R Z6484 u88 88),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3463,(R Z7761 u92 92),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z164,Z3765,Z164,Z164⟩,⟨Z1005,(R Z5075 u78 78),Z1005,Z1005⟩,⟨Z1961,(R (R Z5780 u32 32) u112 112),Z1961,Z1961⟩,⟨(R u118 Z2780 118),(R Z6823 u88 88),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z328,(R Z4164 u78 78),Z328,Z328⟩,⟨(R u93 Z1293 93),(R Z5170 u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6092,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2991,(R Z7192 u92 92),Z2991,Z2991⟩⟩,⟨⟨Z480,(R Z4752 u78 78),Z480,Z480⟩,⟨(R Z1434 u32 32),(R Z5271 u32 32),(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨(R u45 Z2311 45),Z6348,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3235,(R Z7529 u92 92),Z3235,Z3235⟩⟩,⟨⟨(R u16 Z781 16),(R (R Z4916 u78 78) u112 112),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1742,(R Z5474 u22 22),Z1742,Z1742⟩,⟨(R u49 Z2526 49),(R Z6536 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3519,Z7822,Z3519,Z3519⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30763 ok30763)
